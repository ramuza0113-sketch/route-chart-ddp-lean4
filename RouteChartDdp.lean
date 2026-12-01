module

public import RouteChartDdp.Basic
public import RouteChartDdp.Obstructions
public import RouteChartDdp.InfiniteFamilies
public import RouteChartDdp.CayleySemidirect
public import RouteChartDdp.Certificates

/-!
# `RouteChartDdp` — Root Library Export

Pure-kernel `Lean 4` (`v4.35.0` + `Mathlib v4.35.0`) formal verification of Generalized
Route-Chart Lifts for the Degree-Diameter Problem (`0 sorry`, `0 native_decide`, `0 custom axioms`):

1. `RouteChartDdp.Basic`: Theorem 1 — Looplessness, rank-one perturbed symmetry (sufficiency over
   any `CommRing R` and exact necessity over any `Field K`), heterogeneous active/passive ports,
   controllable word-subset diameter bound (`W_ctrl`), and controllability matrix formula.
2. `RouteChartDdp.Obstructions`: Theorem 2 — Exact `iff` unit-determinant criterion over `CommRing R`,
   commutator non-abelianity obstruction (`s ≥ 5`), even-degree characteristic-2 zero-sum parity
   obstruction (`s ≥ 2`), and explicit order-4 rank-one quasi-involution witness over `𝔽₂³`.
3. `RouteChartDdp.InfiniteFamilies`: Theorem 3 — Functorial base-change under `R →+* R'`, integral
   route-chart reduction modulo `m` (`int_chart_controllable_zmod`), and direct-product / CRT
   controllability (`prodChart_controllable`).
4. `RouteChartDdp.CayleySemidirect`: Theorem 4 — Explicit graph isomorphism onto the right Cayley
   graph `Cay(R^s ⋊_Φ Γ, S_tilde)` for any group homomorphism `Φ : Γ →* GL_s(R)`.
5. `RouteChartDdp.Certificates`: Theorem 5 — Pure-kernel verification (`decide`) of the explicit
   hyperoctahedral chart `int_B4_rho3_D4` (`|det M_w| ∣ 32` across all 24 reduced words) and
   end-to-end infinite family of diameter-4 graphs over `ZMod m` for all odd integers `m`.
-/
