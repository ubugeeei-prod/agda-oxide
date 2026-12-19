# 2741. Preserve checked products through reflection

The witness macro in Cubical Mini asks for the type of a hole and
reduces the answer before inspecting a function space. If a direct
clause has a written product and no generated result view, reuse the
same checked signature substitution and conversion guard as for a
definition head. For reduction, reuse the product branch of the
restricted syntax reflector with an empty definition list. Require
available checked syntax at both steps.

Agda 2.8.0 and Ag2O expose Bool → Bool to the probe and report its
custom error on Bool → ⊤. Data.Bool.Properties now reaches a separate
limitation on parameterized instance candidates. See the
[control](../bench/history/2026_12_19_reflected_products/README.md).
