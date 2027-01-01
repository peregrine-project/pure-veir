# Pure VeIR

Pure VeIR is a verified compiler, written in Lean, from λpure to the LLVM dialect of
[VeIR](https://github.com/spitters/veir/tree/hydropus). λpure is the last intermediate language of the Lean compiler: a first-order
language with constructors, closures and calls, in which values are objects on a heap. VeIR is a formalisation of MLIR in Lean with an
interpreter for its modules.

## Main results

Every theorem starts from a λpure program whose main function returns a value in the [semantics of λpure](PureVeir/Semantics). The run of
the emitted module is described by a model, which has bounds on its steps and its call depth, and which fails when a bound or the memory
is exhausted.

* **Without reference counting.** Every run of the model fails or returns a value that represents the value of the λpure program, in a memory
  that extends the start memory. A run of the model that ends is the run of VeIR's interpreter
  ([`pure_veir_correct`](PureVeir/Proof/Main.lean)).
* **With closures and built-in operations.** The same holds for programs that apply closures to several arguments at once and that call
  built-in operations of the run-time system. The theorem assumes a specification of these operations
  ([`pure_veir_correctNSR`](PureVeir/Proof/MainApplyN.lean)).
* **With reference counting and reuse of memory.** If the program returns the number `k`, and computed checks on the program and the module
  succeed, then VeIR's run of the module returns `k` and frees every object that it allocated, or the model fails at every number of steps
  and every call depth ([`rcFrontS_interp`](PureVeir/Proof/RcRlink/FrontS.lean)). The model also fails where an object gets its `2^32`-th
  reference. The compiler inserts the instructions that count references, passes arguments that are only read without counting them, and
  uses the memory of a dead constructor for the next one.

## Parts

The [code generator](PureVeir/Compiler) has the passes for reference counts and reuse, the emitter and the printer of modules. The
[proofs](PureVeir/Proof) are simulations between λpure and the model of the module. The run-time system enters through
[models of its functions](PureVeir/RtHandlers). The [layout of objects](layout) in memory is compared with the one of a C compiler, and the
[tests](PureVeirTest) compare the values of λpure programs with those of the compiled modules.
