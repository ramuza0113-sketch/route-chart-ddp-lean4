module

public import RouteChartDdp.Basic
public import RouteChartDdp.Obstructions
public import RouteChartDdp.InfiniteFamilies
public import RouteChartDdp.CayleySemidirect

/-!
# Certified Explicit Integral Infinite Family (`ρ = 3, D = 4` for All Odd Moduli `m`)

This module kernel-verifies (`decide`, with **zero** `native_decide` and **zero** custom axioms)
our explicit signed-permutation hyperoctahedral chart `chartIntB4Rho3` (`A_t ∈ B_4 ≤ GL_4(ℤ)`,
`s = 4, ρ = 3, ι = ![1, 0, 2]`) and combines it with Theorem 4.1 (`int_chart_controllable_zmod`)
and Theorem 2.5 (`liftAdj_irrefl`, `liftAdj_symm`, `diameter_le_of_controllable_subset`) to prove
an unconditional infinite-family theorem (Theorem 4.2) over `ZMod m` for **every** odd natural number `m`.
-/

@[expose] public section

namespace RouteChartDdp

open Matrix

/-- Odd-degree alphabet `Fin 3` with involution `0 ↔ 1` and self-inverse fixed point `2 ↔ 2`. -/
def alphaRho3 : InvolutionAlphabet (Fin 3) where
  iota := ![1, 0, 2]
  involutive := by intro x; fin_cases x <;> rfl

/-- Explicit integral signed-permutation route chart `int_B4_rho3_D4` in `B_4 ≤ GL_4(ℤ)`. -/
def chartIntB4Rho3 : GeneralizedRouteChart (Fin 3) ℤ 4 where
  isActive := fun _ => true
  A := ![
    !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![-1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0]
  ]
  b := ![
    ![2, 1, 1, -1],
    ![-2, 1, -1, -1],
    ![0, -1, 0, 1]
  ]
  d := fun _ => 0

/-- Pure-kernel proof that `chartIntB4Rho3` satisfies `SymmetricChartData` over `ℤ`
    (with units `u_0 = 1, u_1 = 1, u_2 = 1` in `ℤˣ` and `r_t = 0`). -/
theorem chartIntB4Rho3_symmetric : SymmetricChartData alphaRho3 chartIntB4Rho3 where
  active_compat := fun _ => rfl
  active_symm := by
    intro t _
    fin_cases t
    · refine ⟨1, 0, ?_, ?_⟩ <;> decide
    · refine ⟨1, 0, ?_, ?_⟩ <;> decide
    · refine ⟨1, 0, ?_, ?_⟩ <;> decide
  passive_symm := by
    intro t h
    simp [chartIntB4Rho3] at h

/-- Predicate characterizing reduced words of length 4 over `alphaRho3`. -/
def isReducedLen4 (t₁ t₂ t₃ t₄ : Fin 3) : Bool :=
  (t₁ != alphaRho3.iota t₂) && (t₂ != alphaRho3.iota t₃) && (t₃ != alphaRho3.iota t₄)

/-- Pure-kernel verification across all `3^4 = 81` 4-tuples in `(Fin 3)^4` that **every**
    reduced word `[t₁, t₂, t₃, t₄]` has `|det M_w|` dividing `32 = 2^5`! -/
theorem chartIntB4Rho3_det_dvd_32 :
    ∀ t₁ t₂ t₃ t₄ : Fin 3,
      isReducedLen4 t₁ t₂ t₃ t₄ = true →
      (controllabilityMatrix chartIntB4Rho3 [t₁, t₂, t₃, t₄] rfl).det.natAbs ∣ 32 := by
  decide

/-- Theorem 4.2(a) (Certified Odd-Modulus Universal Chart Theorem):
    For **every** odd integer `m : ℕ` (`Nat.Coprime 2 m`), the reduction of `chartIntB4Rho3`
    modulo `m` is symmetric and universally controllable on every reduced word of length `4`! -/
theorem chartIntB4Rho3_zmod_universal (m : ℕ) (hm : Nat.Coprime 2 m) :
    let ch_m := mapChart (Int.castRingHom (ZMod m)) chartIntB4Rho3
    SymmetricChartData alphaRho3 ch_m ∧
    ∀ t₁ t₂ t₃ t₄ : Fin 3,
      isReducedLen4 t₁ t₂ t₃ t₄ = true →
      IsControllableWord ch_m [t₁, t₂, t₃, t₄] := by
  refine ⟨mapChart_symmetric _ _ chartIntB4Rho3_symmetric, ?_⟩
  intro t₁ t₂ t₃ t₄ hred
  have hdvd : (controllabilityMatrix chartIntB4Rho3 [t₁, t₂, t₃, t₄] rfl).det.natAbs ∣ 2 ^ 5 :=
    chartIntB4Rho3_det_dvd_32 t₁ t₂ t₃ t₄ hred
  have hcop32 : Nat.Coprime (2 ^ 5) m := hm.pow_left 5
  have hcop_det : Nat.Coprime
      (controllabilityMatrix chartIntB4Rho3 [t₁, t₂, t₃, t₄] rfl).det.natAbs m :=
    Nat.Coprime.coprime_dvd_left hdvd hcop32
  exact int_chart_controllable_zmod chartIntB4Rho3 [t₁, t₂, t₃, t₄] rfl
    (fun _ _ => rfl) m hcop_det

/-- Explicit non-vacuous 3-regular controller witness on `ZMod 4` (`K_4` with edges `+1, -1, +2`). -/
def controllerK4 : LabeledController (ZMod 4) (Fin 3) alphaRho3 where
  step u t := u + (![1, 3, 2] : Fin 3 → ZMod 4) t
  loopless := by decide
  step_injective := by intro u x y h; revert u x y h; decide
  reverse_consistent := by decide

theorem controllerK4_reduced_cover :
    ∀ c d : ZMod 4, ∃ t₁ t₂ t₃ t₄ : Fin 3,
      isReducedLen4 t₁ t₂ t₃ t₄ = true ∧
      evalControllerWalk controllerK4 [t₁, t₂, t₃, t₄] c = d := by
  decide

/-- Theorem 4.2(b) (End-to-End Infinite-Family Instantiation):
    For **every** 3-regular `alphaRho3`-labeled controller `C` on vertex type `V` whose
    ordered pairs are covered by reduced words of length `4`, and **every** odd integer `m`,
    the lifted graph over `ZMod m` is loopless, symmetric (undirected), and connects every
    ordered pair of vertices `(p, q)` in `V × ((Fin 4) → ZMod m)` by a walk of length `4`! -/
theorem infinite_family_odd_moduli_diameter_four {V : Type*}
    (C : LabeledController V (Fin 3) alphaRho3)
    (hC : ∀ c d : V, ∃ t₁ t₂ t₃ t₄ : Fin 3,
      isReducedLen4 t₁ t₂ t₃ t₄ = true ∧
      evalControllerWalk C [t₁, t₂, t₃, t₄] c = d)
    (m : ℕ) (hm : Nat.Coprime 2 m) :
    let ch_m := mapChart (Int.castRingHom (ZMod m)) chartIntB4Rho3
    (∀ p, ¬ LiftAdj C ch_m p p) ∧
    (∀ {p q}, LiftAdj C ch_m p q → LiftAdj C ch_m q p) ∧
    (∀ p q : V × (Fin 4 → ZMod m), LiftWalkSteps C ch_m 4 p q) := by
  intro ch_m
  obtain ⟨hsym, huniv⟩ := chartIntB4Rho3_zmod_universal m hm
  refine ⟨liftAdj_irrefl C ch_m, fun h => liftAdj_symm C ch_m hsym h, ?_⟩
  let W_red : Set (List (Fin 3)) :=
    { w | ∃ t₁ t₂ t₃ t₄, isReducedLen4 t₁ t₂ t₃ t₄ = true ∧ w = [t₁, t₂, t₃, t₄] }
  apply diameter_le_of_controllable_subset C ch_m W_red
  · rintro w ⟨t₁, t₂, t₃, t₄, _, rfl⟩; rfl
  · rintro w ⟨t₁, t₂, t₃, t₄, hred, rfl⟩; exact huniv t₁ t₂ t₃ t₄ hred
  · intro c d
    rcases hC c d with ⟨t₁, t₂, t₃, t₄, hred, hwalk⟩
    exact ⟨[t₁, t₂, t₃, t₄], ⟨t₁, t₂, t₃, t₄, hred, rfl⟩, hwalk⟩

end RouteChartDdp
