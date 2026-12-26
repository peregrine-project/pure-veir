module

public import Init

/-!
# A small syntax of VeIR's LLVM dialect, and its printer

The emitter (`PureVeir.Compiler.Emit`) produces an `MModule`; `MModule.print` gives the module in
MLIR's generic syntax, which VeIR's parser (`Veir.parseSourceString`) reads into an IR context.
Only the operations that the emitter uses are represented. All pointers are `!llvm.ptr`, all
integers `iN`.

Value names are `%`-names without the `%`; block labels are `^`-labels without the `^`; symbols
are printed as quoted strings (`@"..."`) after mangling (`mangle`).
-/

@[expose] public section

namespace PureVeir.Compiler

/-- The types of SSA values: `iN` or `!llvm.ptr`. -/
inductive MTy where
  | i (w : Nat)
  | ptr
  deriving BEq, Inhabited, Repr, DecidableEq

def MTy.print : MTy → String
  | .i w => s!"i{w}"
  | .ptr => "!llvm.ptr"

/-- A typed operand. -/
abbrev MArg := String × MTy

/-- An operation that is not a terminator. -/
inductive MOp where
  /-- `r = llvm.mlir.constant v : ty` -/
  | const (r : String) (ty : MTy) (v : Int)
  /-- `r = llvm.<op> a, b : ty` for `add`, `sub`, `mul`, `udiv`, `urem`, `and`, `or`, `xor`,
      `shl`, `lshr`, `intr.umulh`. -/
  | binop (r : String) (op : String) (ty : MTy) (a b : String)
  /-- `r = llvm.icmp pred a, b : ty` with LLVM's predicate number (`eq` 0, `ne` 1, `ult` 6,
      `ule` 7). -/
  | icmp (r : String) (pred : Nat) (ty : MTy) (a b : String)
  /-- `r = llvm.<op> a : from to to` for `zext`, `trunc`, `inttoptr`, `ptrtoint`. -/
  | cast (r : String) (op : String) (src dst : MTy) (a : String)
  /-- `r = llvm.getelementptr i8, base[off]` with a constant byte offset. -/
  | gep (r : String) (base : String) (off : Int)
  /-- `r = llvm.getelementptr i8, base[idx]` with a dynamic `i64` byte offset. -/
  | gepDyn (r : String) (base idx : String)
  | load (r : String) (ty : MTy) (p : String)
  | store (v : String) (ty : MTy) (p : String)
  /-- A direct call; `r = none` only for a callee without result (unused). -/
  | call (r : String) (rty : MTy) (callee : String) (args : List MArg)
  /-- An indirect call through the function pointer `fp`. -/
  | callInd (r : String) (rty : MTy) (fp : String) (args : List MArg)
  | addressof (r : String) (sym : String)
  /-- `r = llvm.alloca count x i8`. -/
  | alloca (r : String) (count : String)
  /-- `llvm.intr.memcpy dst, src, len` (`len : i64`, not volatile). -/
  | memcpy (dst src len : String)
  deriving Inhabited, Repr, DecidableEq

inductive MTerm where
  | ret (v : MArg)
  | br (dest : String) (args : List MArg)
  | condBr (c : String) (t : String) (targs : List MArg) (f : String) (fargs : List MArg)
  /-- `llvm.switch v : ty [default, cases]`; the targets take no arguments. -/
  | switch (v : String) (ty : MTy) (default : String) (cases : List (Nat × String))
  | unreachable
  deriving Inhabited, Repr, DecidableEq

structure MBlock where
  label : String
  args : List MArg
  ops : Array MOp
  term : MTerm
  deriving Inhabited, Repr, DecidableEq

/-- A function; without blocks, a declaration of an external. -/
structure MFunc where
  name : String
  params : List MTy
  ret : MTy
  blocks : List MBlock
  deriving Inhabited, Repr, DecidableEq

structure MModule where
  funcs : List MFunc
  deriving Inhabited, Repr

/-! ## Names -/

/-- One character of a symbol: letters, digits, `_` and `.` are kept, every other character `c`
    becomes `$` followed by its code point in hexadecimal and `$`. -/
def mangleChar (c : Char) : List Char :=
  if c.isAlphanum || c == '_' || c == '.' then [c] else '$' :: (Nat.toDigits 16 c.toNat ++ ['$'])

/-- `mangle` on lists of characters (structural, so the kernel evaluates it). -/
def mangleL : List Char → List Char
  | [] => []
  | c :: cs => mangleChar c ++ mangleL cs

/-- A Lean name as a symbol (the whole-program development: defined on the list of characters; equal to the
    former definition by `String.foldl`, `mangle_eq_foldl`). -/
@[irreducible] def mangle (s : String) : String := String.ofList (mangleL s.toList)

/-- The former definition of `mangle`. -/
def mangleFold (s : String) : String :=
  s.foldl (fun acc c =>
    if c.isAlphanum || c == '_' || c == '.' then acc.push c
    else acc ++ "$" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "$") ""

/-- A name component as `Name.toString` prints it with escaping: unchanged if it is an
    identifier (`isIdFirst` then `isIdRest`) or contains `»`, else between `«` and `»`. -/
def compEscL (l : List Char) : List Char :=
  match l with
  | c :: cs => if Lean.isIdFirst c && cs.all Lean.isIdRest then l
      else if l.contains Lean.idEndEscape then l else Lean.idBeginEscape :: (l ++ [Lean.idEndEscape])
  | [] => [Lean.idBeginEscape, Lean.idEndEscape]

/-- The components of a name joined by `.`, numbers in decimal, string components escaped by
    `comp` (structural, so the kernel evaluates it). -/
def nameWith (comp : List Char → List Char) : Lean.Name → List Char
  | .anonymous => "[anonymous]".toList
  | .str .anonymous s => comp s.toList
  | .num .anonymous v => (Nat.repr v).toList
  | .str n s => nameWith comp n ++ '.' :: comp s.toList
  | .num n v => nameWith comp n ++ '.' :: (Nat.repr v).toList

def isInaccessibleL : Lean.Name → Bool
  | .str _ s => s.toList.contains '✝' || s.toList == "_inaccessible".toList
  | .num p _ => isInaccessibleL p
  | _ => false

def hasMacroScopesL : Lean.Name → Bool
  | .str _ s => s.toList == "_hyg".toList
  | .num p _ => hasMacroScopesL p
  | _ => false

def rootStrL : Lean.Name → Option (List Char)
  | .str .anonymous s => some s.toList
  | .str n _ => rootStrL n
  | .num n _ => rootStrL n
  | .anonymous => none

def pseudoL (n : Lean.Name) : Bool :=
  (match n with | .str .anonymous s => s.toList == ['_'] | _ => false) ||
  (match rootStrL n with | some (c :: _) => c == '#' || c == '?' | _ => false)

/-- A Lean name as a list of characters, following `Name.toString` (escaping of components
    that are not identifiers, none for inaccessible names, macro scopes and pseudo-syntax), but
    structural, so the kernel evaluates it; the emitter uses it in place of `Name.toString`
    (the whole-program development). `#veir_whole` checks that it agrees with `Name.toString` on every declaration
    name of the corpus. -/
def nameL (n : Lean.Name) : List Char :=
  if !isInaccessibleL n && !hasMacroScopesL n && !pseudoL n then nameWith compEscL n
  else nameWith id n

@[irreducible] def nameStr (n : Lean.Name) : String := String.ofList (nameL n)

theorem mangle_eq_foldl (s : String) : mangle s = mangleFold s := by
  have key : ∀ (l : List Char) (acc : String), l.foldl (fun acc c =>
      if c.isAlphanum || c == '_' || c == '.' then acc.push c
      else acc ++ "$" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "$") acc =
        acc ++ String.ofList (mangleL l) := by
    intro l
    induction l with
    | nil => intro acc; simp [mangleL]
    | cons c l ih =>
      intro acc
      simp only [List.foldl_cons, mangleL, mangleChar]
      rw [ih]
      rw [← String.toList_inj]
      split <;> simp
  unfold mangle mangleFold
  rw [String.foldl_eq_foldl_toList, key]
  simp

/-! ## Printing (MLIR generic syntax) -/

/-- An integer constant in the signed range of `w` bits, as MLIR prints it. -/
def signedOf (w : Nat) (v : Int) : Int :=
  let m : Int := (2 : Int) ^ w
  let u := v % m
  if u ≥ m / 2 then u - m else u

def pv (s : String) : String := "%" ++ s

def plist (xs : List String) : String := ", ".intercalate xs

def ptys (ts : List MTy) : String := plist (ts.map MTy.print)

/-- The type of a function in the LLVM dialect: `!llvm.func<ret (params)>`. -/
def funcType (ps : List MTy) (r : MTy) : String :=
  s!"!llvm.func<{r.print} ({ptys ps})>"

/-- A reference to the symbol `s` as it is printed. -/
def symRef (s : String) : String := "@\"" ++ s ++ "\""

/-- The symbol `s` as VeIR's interpreter sees it, that is, as a key of the symbol table and as the
    argument of a call oracle: the bytes of the decoded name. -/
def sym (s : String) : ByteArray := s.toUTF8

def MOp.print : MOp → String
  | .const r ty v =>
    s!"{pv r} = \"llvm.mlir.constant\"() <\{value = {signedOf (match ty with | .i w => w | .ptr => 64) v} : {ty.print}}> : () -> {ty.print}"
  | .binop r op ty a b =>
    s!"{pv r} = \"llvm.{op}\"({pv a}, {pv b}) : ({ty.print}, {ty.print}) -> {ty.print}"
  | .icmp r pred ty a b =>
    s!"{pv r} = \"llvm.icmp\"({pv a}, {pv b}) <\{predicate = {pred} : i64}> : ({ty.print}, {ty.print}) -> i1"
  | .cast r op s d a => s!"{pv r} = \"llvm.{op}\"({pv a}) : ({s.print}) -> {d.print}"
  | .gep r b off =>
    s!"{pv r} = \"llvm.getelementptr\"({pv b}) <\{elem_type = i8, rawConstantIndices = array<i32: {off}>}> : (!llvm.ptr) -> !llvm.ptr"
  | .gepDyn r b i =>
    s!"{pv r} = \"llvm.getelementptr\"({pv b}, {pv i}) <\{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr"
  | .load r ty p =>
    s!"{pv r} = \"llvm.load\"({pv p}) <\{alignment = 1 : i64}> : (!llvm.ptr) -> {ty.print}"
  | .store v ty p =>
    s!"\"llvm.store\"({pv v}, {pv p}) <\{alignment = 1 : i64}> : ({ty.print}, !llvm.ptr) -> ()"
  | .call r rty f args =>
    s!"{pv r} = \"llvm.call\"({plist (args.map (pv ·.1))}) <\{callee = {symRef f}}> : ({ptys (args.map (·.2))}) -> {rty.print}"
  | .callInd r rty fp args =>
    s!"{pv r} = \"llvm.call\"({plist (pv fp :: args.map (pv ·.1))}) : ({ptys (.ptr :: args.map (·.2))}) -> {rty.print}"
  | .addressof r s =>
    s!"{pv r} = \"llvm.mlir.addressof\"() <\{global_name = {symRef s}}> : () -> !llvm.ptr"
  | .alloca r n => s!"{pv r} = \"llvm.alloca\"({pv n}) <\{elem_type = i8}> : (i64) -> !llvm.ptr"
  | .memcpy d s n =>
    s!"\"llvm.intr.memcpy\"({pv d}, {pv s}, {pv n}) <\{isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()"

def MTerm.print : MTerm → String
  | .ret (v, ty) => s!"\"llvm.return\"({pv v}) : ({ty.print}) -> ()"
  | .br d args =>
    s!"\"llvm.br\"({plist (args.map (pv ·.1))}) [^{d}] : ({ptys (args.map (·.2))}) -> ()"
  | .condBr c t ta f fa =>
    s!"\"llvm.cond_br\"({plist (pv c :: (ta ++ fa).map (pv ·.1))}) [^{t}, ^{f}] <\{operandSegmentSizes = array<i32: 1, {ta.length}, {fa.length}>}> : ({ptys (.i 1 :: (ta ++ fa).map (·.2))}) -> ()"
  | .switch v ty d cases =>
    let w := match ty with | .i w => w | .ptr => 64
    let vals := match cases with
      | [] => s!"dense<> : tensor<0x{ty.print}>"
      | [(k, _)] => s!"dense<{signedOf w k}> : vector<1x{ty.print}>"
      | cs => s!"dense<[{plist (cs.map fun (p : Nat × String) => toString (signedOf w p.1))}]> : vector<{cs.length}x{ty.print}>"
    let segs := if cases.isEmpty then "array<i32>"
      else s!"array<i32: {plist (cases.map fun _ => "0")}>"
    s!"\"llvm.switch\"({pv v}) [{plist (("^" ++ d) :: cases.map (fun (_, l) => "^" ++ l))}] <\{case_operand_segments = {segs}, case_values = {vals}, operandSegmentSizes = array<i32: 1, 0, 0>}> : ({ty.print}) -> ()"
  | .unreachable => "\"llvm.unreachable\"() : () -> ()"

def MBlock.print (b : MBlock) : String :=
  let hdr := s!"  ^{b.label}({plist (b.args.map fun (v, t) => s!"{pv v}: {t.print}")}):\n"
  hdr ++ String.join (b.ops.toList.map (fun o => "    " ++ o.print ++ "\n")) ++ "    " ++ b.term.print ++ "\n"

def MFunc.print (f : MFunc) : String :=
  let hdr := s!"\"llvm.func\"() <\{function_type = {funcType f.params f.ret}, linkage = #llvm.linkage<external>, sym_name = \"{f.name}\"}> (\{\n"
  hdr ++ String.join (f.blocks.map MBlock.print) ++ "}) : () -> ()\n"

def MModule.print (m : MModule) : String :=
  "\"builtin.module\"() ({\n" ++ String.join (m.funcs.map MFunc.print) ++ "}) : () -> ()\n"

end PureVeir.Compiler
