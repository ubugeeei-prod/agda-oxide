# Compare constructor result heads during instance trials

`Test.Functor` calls `map₁` with an overloaded pair constructor. The
constructor waits for the result family of the instance, while instance
search sees both the product and sum witnesses as possible. Candidate
checking already retries the postponed equations that a trial wakes, but
the constructor obligation is stored separately.

During a trial, inspect a direct overloaded constructor only when the
trial solves the flexible head of its expected type. Reject a candidate
whose resulting datatype owns none of the listed constructors. Leave
the obligation pending if the datatype is still unknown or any
constructor could belong to it. A successful trial still requires the
ordinary constructor and operand checks after the instance is chosen.
Operand capture and active rewriting keep their existing path.

Constructors share the existing lazily collected trial constraints.
The search skips their collection when there are no direct overloads,
and each inspected constraint and constructor is charged to the existing
work budget.

Pinned Agda 2.8.0 checks the original `Test/Functor.agda`. Both systems
accept the isolated monomorphic and level-polymorphic witnesses
with a single compatible instance. Both reject two compatible witnesses
as ambiguous and reject a goal with only incompatible witnesses. All
four Ag2O evaluator modes check the original file with 13 definitions.
Both Ag2O executables report resource exhaustion with an eight-step
budget for the monomorphic witness. The class library umbrella
advances to the type error in `Class/Group.agda:75:46`.

[Paired process timings](../bench/history/2026_12_15_overloaded_constructor_instances/README.md)
