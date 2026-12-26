import PureVeir.Compiler.LlvmIR
import PureVeirTest.VeirHarness

/-!
# Native comparison (the first emitter development)

`#veir_native t₁ …` compiles each program with `compileProg`, prints the module as LLVM IR
(`MModule.ll`), links it with a C stub (`pg_alloc` over `calloc`, recording the size of each
object; `pg_unsupported` exits), runs the executable, and compares its output with the same dump
of VeIR's result (`dumpWord` on VeIR's memory after `interpretSym`). The dump of a word is
`#n` for `lean_box n`, `clo(arity,num_fixed;objs)` for a closure, and
`c<tag>(fields;hex of the scalar bytes)` for a constructor object, the size of the object being
taken from the allocator (C) or the memory object (VeIR); a poison byte is printed as `00` (the
stub zeroes objects). The entry points of Lean's runtime that the module declares (`rtDeclared`) are
not linked: the stub defines each as a function that prints its name and exits, as VeIR's run fails
there (`externals` of `VeirHarness.lean`). So a program that reaches one does not agree. Needs `clang` (Ubuntu clang 18.1.3 here).
-/

open Lean Elab Command Veir PureVeir.Compiler PureVeir.Impure PureVeirTest.VeirCheck

namespace PureVeirTest.VeirNative

def hex2 (n : Nat) : String :=
  let d := Nat.toDigits 16 n
  String.ofList (if d.length < 2 then '0' :: d else d)

/-- A byte of VeIR's memory, poison as `0`. -/
def byteAt (mem : MemoryState) (a : Nat) : Nat :=
  let b := mem.byte a.toUInt64
  if b.poison != 0 then 0 else b.value.toNat

def wordAt (mem : MemoryState) (a n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + byteAt mem (a + i) * 256 ^ i) 0

partial def dumpWord (mem : MemoryState) (p : Nat) : String :=
  if p % 2 == 1 then s!"#{p / 2}" else
  let tag := byteAt mem (p + 7)
  if tag == 245 then
    let ar := wordAt mem (p + 16) 2
    let nf := wordAt mem (p + 18) 2
    let objs := (List.range nf).map fun k => dumpWord mem (wordAt mem (p + 24 + 8 * k) 8)
    s!"clo({ar},{nf};{",".intercalate objs})"
  else
    let other := byteAt mem (p + 6)
    let size := ((mem.objects.find? (·.base.toNat == p)).map (·.size)).getD (8 + 8 * other)
    let objs := (List.range other).map fun k => dumpWord mem (wordAt mem (p + 8 + 8 * k) 8)
    let bytes := (List.range (size - (8 + 8 * other))).map fun i => hex2 (byteAt mem (p + 8 + 8 * other + i))
    s!"c{tag}({",".intercalate objs};{String.join bytes})"

/-- The runtime entry points that a module declares without a body, except the two of the stub. -/
def rtDeclared (m : MModule) : List String :=
  (m.funcs.filter fun f => f.blocks.isEmpty && f.name != "pg_alloc" && f.name != "pg_unsupported").map (·.name)

def cStub (rootSym : String) (ret : MTy) (rts : List String) : String :=
  let retC := match ret with
    | .ptr => "void*"
    | .i 8 => "uint8_t"
    | .i 16 => "uint16_t"
    | .i 32 => "uint32_t"
    | _ => "uint64_t"
  let call := match ret with
    | .ptr => "dump((uintptr_t)root_fn());"
    | _ => "printf(\"%llu\", (unsigned long long)root_fn());"
  "#include <stdio.h>\n#include <stdlib.h>\n#include <stdint.h>\n#include <string.h>\n" ++
  "static uintptr_t objs[2000000]; static uint64_t sizes[2000000]; static size_t nobjs;\n" ++
  "void *pg_alloc(uint64_t n) { void *p = aligned_alloc(16, (n + 15) & ~(uint64_t)15);\n" ++
  "  if (!p) abort(); memset(p, 0, (n + 15) & ~(uint64_t)15);\n" ++
  "  if (nobjs < 2000000) { objs[nobjs] = (uintptr_t)p; sizes[nobjs++] = n; } return p; }\n" ++
  "void *pg_unsupported(void) { printf(\"pg_unsupported\"); exit(3); }\n" ++
  String.join (rts.map fun f => s!"void {f}(void) \{ printf(\"{f} is not linked\"); exit(4); }\n") ++
  "static uint64_t sizeOf(uintptr_t p) { for (size_t i = 0; i < nobjs; i++) if (objs[i] == p) return sizes[i]; return 0; }\n" ++
  "static uint64_t rd(uintptr_t a, int n) { uint64_t v = 0; for (int i = 0; i < n; i++) v |= (uint64_t)((uint8_t*)a)[i] << (8*i); return v; }\n" ++
  "static void dump(uintptr_t p) {\n" ++
  "  if (p & 1) { printf(\"#%llu\", (unsigned long long)(p >> 1)); return; }\n" ++
  "  unsigned tag = ((uint8_t*)p)[7];\n" ++
  "  if (tag == 245) { unsigned ar = rd(p+16,2), nf = rd(p+18,2); printf(\"clo(%u,%u;\", ar, nf);\n" ++
  "    for (unsigned k = 0; k < nf; k++) { if (k) printf(\",\"); dump(rd(p+24+8*k,8)); } printf(\")\"); return; }\n" ++
  "  unsigned other = ((uint8_t*)p)[6]; uint64_t size = sizeOf(p);\n" ++
  "  printf(\"c%u(\", tag); for (unsigned k = 0; k < other; k++) { if (k) printf(\",\"); dump(rd(p+8+8*k,8)); }\n" ++
  "  printf(\";\"); for (uint64_t i = 8 + 8*other; i < size; i++) printf(\"%02x\", ((uint8_t*)p)[i]); printf(\")\"); }\n" ++
  s!"extern {retC} root_fn(void) __asm__(\"{rootSym}\");\n" ++
  s!"int main(void) \{ {call} return 0; }\n"

/-- Compile, link and run one program natively; compare with VeIR. -/
def nativeCheck (P : IProg) (root : Name) (dir : System.FilePath) : IO String := do
  let C ← match compileProg P [root] with
    | .ok C => pure C
    | .error e => return s!"unsupported: {e}"
  let rootSym := mangle (nameStr root)
  let some f := C.module.funcs.find? (·.name == rootSym) | return "no root function"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "m.ll") C.module.ll
  IO.FS.writeFile (dir / "main.c") (cStub rootSym f.ret (rtDeclared C.module))
  let cc ← IO.Process.output { cmd := "/usr/bin/clang", args := #["-O1", "-w", "-o", (dir / "a.out").toString,
    (dir / "m.ll").toString, (dir / "main.c").toString] }
  if cc.exitCode != 0 then return s!"clang fails: {cc.stderr.take 400}"
  let run ← IO.Process.output { cmd := (dir / "a.out").toString }
  let native := run.stdout
  -- VeIR
  let .ok (ctx, op) := parseModule C.module.print | return "parse fails"
  let M := moduleEnv ctx op
  let mem := MemoryState.ofModule M heapLimit
  let res : Interp (MemoryState × Array RuntimeValue) := interpretSym M (sym rootSym) #[] mem
  let veir : String := match res with
    | .ok (mem, rs) => match rs[0]? with
      | some (RuntimeValue.addr (.val p)) => dumpWord mem p.address.toNat
      | some (RuntimeValue.int _ (.val bv)) => toString bv.toNat
      | _ => "no result"
    | .ub _ => "ub"
    | .fail _ => "fail"
  let short (s : String) := if s.length > 70 then (s.take 70).toString ++ " …" else s
  if native == veir then return s!"native agrees: {short native}"
  else if run.exitCode == 4 then return s!"native stops: {native}; VeIR: {short veir}"
  else return s!"native differs: native {short native}, VeIR {short veir}"

elab "#veir_native " ids:ident* : command => liftTermElabM do
  let mut lines : Array String := #[]
  for id in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let (decls, env) ← replayImpure n
    let (m, _) ← closeProgram env decls
    let dir : System.FilePath := ".lake" / "veir-native" / n.toString
    let r ← nativeCheck (progOfMap m) n dir
    lines := lines.push s!"{n.componentsRev.head!}: {r}"
  logInfo ("\n".intercalate lines.toList)

end PureVeirTest.VeirNative
