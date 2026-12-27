## Public API and Go semantic equivalence

The Go language specification, Go memory model, and Go standard
library contracts are normative for all supported Go operations.

Before introducing any exported ruraq API, determine whether the
operation can be expressed through existing Go language constructs,
builtins, standard library functions, contextual parameters, closures,
iterators, or compiler-managed resource lifetimes.

Prefer compiler lowering, SSA optimization, target specialization,
and automatic resource management over additional public APIs.

Kernel helpers, kfuncs, ISA instructions, verifier mechanisms, and
resource bookkeeping are implementation details.

A new kernel capability alone does not justify a new public API.

Introduce an exported API only when it represents an observable
operation or external resource that existing Go semantics cannot
express faithfully.

Preserve all observable Go behavior, including evaluation order,
aliasing, nil behavior, bounds, errors, overflow, ownership contracts,
and memory ordering.

When equivalence cannot be established, retain a correct fallback
or reject compilation.

Never silently weaken Go semantics.

Every supported operation must include appropriate tests using the
existing internal/testdata fixtures and internal/kernel_test.go
test infrastructure.

Use differential gc, VM, and kernel execution whenever the operation
has a meaningful native Go reference implementation.

Unexpected verifier rejection is a test failure.

## Public API growth budget

New ISA instructions, Go-equivalent kernel helpers or kfuncs, hooks
sharing an existing contract or BTF context projection, compiler
optimizations, and new kernel releases carry a public API budget of
zero exported symbols.

Prefer internal composition via unexported embedded structs over
duplicating identical method declarations across context types.
