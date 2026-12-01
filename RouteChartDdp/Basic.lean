module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Generalized Affine Line-Bundle and Mixed-Port Route-Chart Lifts (Proposition 2.3 & Theorem 2.5)

This module formalizes Generalized Route-Chart Lifts over an arbitrary commutative ring `R`
(and exact necessity of rank-one quasi-involutions over any field `K`), extending Mizuno (2026)
simultaneously in four directions:
1. Arbitrary alphabet involutions `iota : S → S` (`Function.Involutive iota`), explicitly
   admitting fixed points `iota t = t` (1-factors and odd controller degrees `ρ ∈ {3, 5, ...}`).
2. Rank-one perturbed symmetry `A (iota t) * A t = 1 + vecMulVec (b (iota t)) (r t)` and
   `A (iota t) *ᵥ b t = α_t • b (iota t)` (`IsUnit α_t`), proved BOTH sufficient over every
   commutative ring `R` AND strictly necessary over every field `K`.
3. Heterogeneous (mixed-port) alphabets `S = S_act ⊔ S_pas`, realizing arbitrary non-multiple
   and prime degrees `Δ = ρ₁ |R| + ρ₂`.
4. Controllable word-subset routing (`W_ctrl`), proving `diam(G) ≤ D` whenever every ordered
   controller vertex pair `(c, d)` is joined by a walk whose step sequence induces a
   surjective affine fiber transition map `(Fin D → R) → (Fin s → R)`.
-/

@[expose] public section

namespace RouteChartDdp

open Matrix

/-- An involution-equipped label alphabet of size `ρ`, allowing fixed points `iota t = t`. -/
structure InvolutionAlphabet (S : Type*) where
  iota : S → S
  involutive : Function.Involutive iota

/-- An `iota`-consistent arc-labeled controller graph on vertex type `V`.
    Here `step u t` gives the unique neighbor reached from `u` along outgoing arc `t : S`. -/
structure LabeledController (V S : Type*) (α : InvolutionAlphabet S) where
  step : V → S → V
  loopless : ∀ u t, step u t ≠ u
  step_injective : ∀ u, Function.Injective (step u)
  reverse_consistent : ∀ u t, step (step u t) (α.iota t) = u

/-- A generalized (possibly mixed-port, rank-one perturbed) route chart of fiber dimension `s`
    over a commutative ring `R`. Active symbols (`isActive t = true`) carry `|R|` affine ports
    `x ↦ A t *ᵥ x + λ • b t` (`λ : R`); passive symbols (`isActive t = false`) carry 1 affine
    port `x ↦ A t *ᵥ x + d t`. -/
structure GeneralizedRouteChart (S R : Type*) [CommRing R] (s : ℕ) where
  isActive : S → Bool
  A : S → Matrix (Fin s) (Fin s) R
  b : S → (Fin s → R)
  d : S → (Fin s → R)

/-- Directed adjacency in the lifted graph on `V × (Fin s → R)` induced by controller `C`
    and chart `ch`. -/
def LiftAdj {V S R : Type*} [CommRing R] {s : ℕ} {α : InvolutionAlphabet S}
    (C : LabeledController V S α) (ch : GeneralizedRouteChart S R s)
    (p q : V × (Fin s → R)) : Prop :=
  ∃ t : S, q.1 = C.step p.1 t ∧
    if ch.isActive t then
      ∃ lam : R, q.2 = ch.A t *ᵥ p.2 + lam • ch.b t
    else
      q.2 = ch.A t *ᵥ p.2 + ch.d t

/-- Theorem 1.1a (Looplessness): Every lifted graph over a loopless controller is loopless. -/
theorem liftAdj_irrefl {V S R : Type*} [CommRing R] {s : ℕ} {α : InvolutionAlphabet S}
    (C : LabeledController V S α) (ch : GeneralizedRouteChart S R s)
    (p : V × (Fin s → R)) : ¬ LiftAdj C ch p p := by
  rintro ⟨t, hstep, _⟩
  exact C.loopless p.1 t hstep.symm

/-- Sufficient algebraic symmetry conditions for a generalized route chart over any `CommRing R`. -/
structure SymmetricChartData {S R : Type*} [CommRing R] {s : ℕ}
    (α : InvolutionAlphabet S) (ch : GeneralizedRouteChart S R s) : Prop where
  active_compat : ∀ t, ch.isActive (α.iota t) = ch.isActive t
  active_symm : ∀ t, ch.isActive t = true →
    ∃ (u : Rˣ) (r : Fin s → R),
      ch.A (α.iota t) *ᵥ ch.b t = (u : R) • ch.b (α.iota t) ∧
      ch.A (α.iota t) * ch.A t = 1 + vecMulVec (ch.b (α.iota t)) r
  passive_symm : ∀ t, ch.isActive t = false →
    ch.A (α.iota t) * ch.A t = 1 ∧
    ch.A (α.iota t) *ᵥ ch.d t + ch.d (α.iota t) = 0

/-- Helper identity: `(vecMulVec b r) *ᵥ x = (dotProduct r x) • b`. -/
lemma vecMulVec_mulVec_eq_smul {R : Type*} [CommRing R] {s : ℕ}
    (b r x : Fin s → R) :
    (vecMulVec b r) *ᵥ x = (dotProduct r x) • b := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (b i)]

/-- Theorem 1.1b (Sufficiency of Rank-One Perturbed Symmetry over Any Commutative Ring):
    Under `SymmetricChartData`, `LiftAdj` is symmetric (hence defines an undirected graph). -/
theorem liftAdj_symm {V S R : Type*} [CommRing R] {s : ℕ} {α : InvolutionAlphabet S}
    (C : LabeledController V S α) (ch : GeneralizedRouteChart S R s)
    (hsym : SymmetricChartData α ch) {p q : V × (Fin s → R)}
    (h : LiftAdj C ch p q) : LiftAdj C ch q p := by
  rcases h with ⟨t, hq1, hfib⟩
  refine ⟨α.iota t, ?_, ?_⟩
  · rw [hq1, C.reverse_consistent]
  · cases hact : ch.isActive t
    · -- Passive arc
      have hiact : ch.isActive (α.iota t) = false := by
        rw [hsym.active_compat t, hact]
      simp only [hiact, Bool.false_eq_true, ↓reduceIte]
      simp only [hact, Bool.false_eq_true, ↓reduceIte] at hfib
      obtain ⟨hA, hd⟩ := hsym.passive_symm t hact
      rw [hfib, mulVec_add, mulVec_mulVec, hA, one_mulVec]
      funext i
      have hdi := congr_fun hd i
      simp only [Pi.add_apply, Pi.zero_apply] at hdi ⊢
      linear_combination -hdi
    · -- Active q-port arc with rank-one quasi-involution
      have hiact : ch.isActive (α.iota t) = true := by
        rw [hsym.active_compat t, hact]
      simp only [hiact, ↓reduceIte]
      simp only [hact, ↓reduceIte] at hfib
      rcases hfib with ⟨lam, hq2⟩
      obtain ⟨u, r, hb, hA⟩ := hsym.active_symm t hact
      refine ⟨-(dotProduct r p.2 + lam * (u : R)), ?_⟩
      rw [hq2, mulVec_add, mulVec_smul, mulVec_mulVec, hA, add_mulVec, one_mulVec,
        vecMulVec_mulVec_eq_smul, hb]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- Theorem 1.1c (Exact Necessity of Rank-One Perturbed Symmetry over Any Field):
    Suppose an active line-bundle transition `y = A₁ x + λ b₁` (`b₁ ≠ 0`) is inverted by
    `x = A₂ y + μ b₂` (`b₂ ≠ 0`, `IsUnit A₂.det`) for every `x : Fin s → K` and `λ : K`.
    Then necessarily there exist a nonzero scalar `u : Kˣ` and a linear functional `r : Fin s → K`
    such that `A₂ *ᵥ b₁ = u • b₂` and `A₂ * A₁ = 1 + vecMulVec b₂ r`. -/
theorem rank_one_perturbation_of_line_bundle_symm {K : Type*} [Field K] {s : ℕ}
    (A₁ A₂ : Matrix (Fin s) (Fin s) K) (b₁ b₂ : Fin s → K)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hA₂ : IsUnit A₂.det)
    (hsym : ∀ (x : Fin s → K) (lam : K), ∃ mu : K, x = A₂ *ᵥ (A₁ *ᵥ x + lam • b₁) + mu • b₂) :
    ∃ (u : Kˣ) (r : Fin s → K),
      A₂ *ᵥ b₁ = (u : K) • b₂ ∧ A₂ * A₁ = 1 + vecMulVec b₂ r := by
  have hex : ∃ i₀ : Fin s, b₂ i₀ ≠ 0 := Function.ne_iff.mp hb₂
  rcases hex with ⟨i₀, hi₀⟩
  rcases hsym 0 1 with ⟨mu₀, h01⟩
  simp only [mulVec_zero, zero_add, one_smul] at h01
  have hb_collin : A₂ *ᵥ b₁ = (-mu₀) • b₂ := by
    funext i
    have hi := congr_fun h01 i
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  have hmu_ne : -mu₀ ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hb_collin
    have hb₁_eq : b₁ = A₂⁻¹ *ᵥ (A₂ *ᵥ b₁) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hA₂, one_mulVec]
    rw [hb_collin, mulVec_zero] at hb₁_eq
    exact hb₁ hb₁_eq
  have hx0 : ∀ x : Fin s → K, ∃ mu : K, (A₂ * A₁ - 1) *ᵥ x = (-mu) • b₂ := by
    intro x
    rcases hsym x 0 with ⟨mu, hx⟩
    refine ⟨mu, ?_⟩
    funext i
    have hi := congr_fun hx i
    simp only [zero_smul, add_zero, mulVec_mulVec, sub_mulVec, one_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  let M : Matrix (Fin s) (Fin s) K := A₂ * A₁ - 1
  let r : Fin s → K := fun j => (b₂ i₀)⁻¹ * M i₀ j
  refine ⟨Units.mk0 (-mu₀) hmu_ne, r, hb_collin, ?_⟩
  ext i j
  classical
  rcases hx0 (Pi.single j 1) with ⟨muj, hmj⟩
  have hm_col : ∀ k : Fin s, M k j = -muj * b₂ k := by
    intro k
    have hk := congr_fun hmj k
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hk
    exact hk
  have hm_i0 := hm_col i₀
  have hm_i  := hm_col i
  have hneg_muj : -muj = r j := by
    dsimp [r]
    rw [hm_i0]
    field_simp [hi₀]
  have hMij : (A₂ * A₁) i j - (1 : Matrix (Fin s) (Fin s) K) i j = b₂ i * r j := by
    change M i j = b₂ i * r j
    rw [hm_i, hneg_muj]
    ring
  simp only [Matrix.add_apply, vecMulVec_apply]
  linear_combination hMij

/-- Forward affine evolution along a word `w : List S` using control inputs `u : List R`. -/
def evalWalkFiber {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) :
    List S → List R → (Fin s → R) → (Fin s → R)
  | [], _, x => x
  | t :: ws, lam :: lams, x =>
      let x_next :=
        if ch.isActive t then ch.A t *ᵥ x + lam • ch.b t
        else ch.A t *ᵥ x + ch.d t
      evalWalkFiber ch ws lams x_next
  | t :: ws, [], x =>
      let x_next :=
        if ch.isActive t then ch.A t *ᵥ x
        else ch.A t *ᵥ x + ch.d t
      evalWalkFiber ch ws [] x_next

/-- Homogeneous linear part of `evalWalkFiber` (when all controls and passive shifts are zero). -/
def evalWalkLinear {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) : List S → (Fin s → R) → (Fin s → R)
  | [], x => x
  | t :: ws, x => evalWalkLinear ch ws (ch.A t *ᵥ x)

/-- Pure control + shift response along `w` starting from fiber origin `0`. -/
def evalWalkControl {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (w : List S) (u : List R) : (Fin s → R) :=
  evalWalkFiber ch w u 0

/-- Affine superposition principle: `evalWalkFiber w u x = evalWalkLinear w x + evalWalkControl w u`. -/
theorem evalWalkFiber_decomp {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) :
    ∀ (w : List S) (u : List R) (x₀ z : Fin s → R),
      evalWalkFiber ch w u (x₀ + z) = evalWalkLinear ch w x₀ + evalWalkFiber ch w u z
  | [], _, x₀, z => by simp [evalWalkFiber, evalWalkLinear]
  | t :: ws, [], x₀, z => by
      simp only [evalWalkFiber, evalWalkLinear]
      split_ifs
      · rw [mulVec_add, evalWalkFiber_decomp ch ws []]
      · have hsplit : ch.A t *ᵥ (x₀ + z) + ch.d t = ch.A t *ᵥ x₀ + (ch.A t *ᵥ z + ch.d t) := by
          rw [mulVec_add, add_assoc]
        rw [hsplit, evalWalkFiber_decomp ch ws []]
  | t :: ws, lam :: lams, x₀, z => by
      simp only [evalWalkFiber, evalWalkLinear]
      split_ifs
      · have hsplit : ch.A t *ᵥ (x₀ + z) + lam • ch.b t = ch.A t *ᵥ x₀ + (ch.A t *ᵥ z + lam • ch.b t) := by
          rw [mulVec_add, add_assoc]
        rw [hsplit, evalWalkFiber_decomp ch ws lams]
      · have hsplit : ch.A t *ᵥ (x₀ + z) + ch.d t = ch.A t *ᵥ x₀ + (ch.A t *ᵥ z + ch.d t) := by
          rw [mulVec_add, add_assoc]
        rw [hsplit, evalWalkFiber_decomp ch ws lams]

theorem evalWalkFiber_eq_linear_add_control {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (w : List S) (u : List R) (x : Fin s → R) :
    evalWalkFiber ch w u x = evalWalkLinear ch w x + evalWalkControl ch w u := by
  have h := evalWalkFiber_decomp ch w u x 0
  simpa [add_zero, evalWalkControl] using h

/-- Walk relation of exact length `k` in `LiftAdj`. -/
inductive LiftWalkSteps {V S R : Type*} [CommRing R] {s : ℕ} {α : InvolutionAlphabet S}
    (C : LabeledController V S α) (ch : GeneralizedRouteChart S R s) :
    ℕ → (V × (Fin s → R)) → (V × (Fin s → R)) → Prop
  | nil (p) : LiftWalkSteps C ch 0 p p
  | cons {k p q r} : LiftAdj C ch p q → LiftWalkSteps C ch k q r → LiftWalkSteps C ch (k + 1) p r

/-- Coarse controller walk endpoint from `c` along symbol list `w`. -/
def evalControllerWalk {V S : Type*} {α : InvolutionAlphabet S}
    (C : LabeledController V S α) : List S → V → V
  | [], c => c
  | t :: ws, c => evalControllerWalk C ws (C.step c t)

/-- Every word `w` and control sequence `u` of matching length realizes a valid `LiftWalkSteps`
    of length `w.length` in the lifted graph! -/
theorem liftWalkSteps_of_word_control {V S R : Type*} [CommRing R] {s : ℕ} {α : InvolutionAlphabet S}
    (C : LabeledController V S α) (ch : GeneralizedRouteChart S R s) :
    ∀ (w : List S) (u : List R), u.length = w.length →
      ∀ (c : V) (x : Fin s → R),
        LiftWalkSteps C ch w.length (c, x) (evalControllerWalk C w c, evalWalkFiber ch w u x)
  | [], [], _, c, x => LiftWalkSteps.nil (c, x)
  | t :: ws, lam :: lams, hlen, c, x => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      let x₁ := if ch.isActive t then ch.A t *ᵥ x + lam • ch.b t else ch.A t *ᵥ x + ch.d t
      have hadj : LiftAdj C ch (c, x) (C.step c t, x₁) := by
        refine ⟨t, rfl, ?_⟩
        split_ifs with hact
        · exact ⟨lam, by simp [x₁, hact]⟩
        · simp [x₁, hact]
      exact LiftWalkSteps.cons hadj (liftWalkSteps_of_word_control C ch ws lams hlen (C.step c t) x₁)

/-- A word `w : List S` is controllable for chart `ch` if `u ↦ evalWalkControl ch w u`
    (for `u.length = w.length`) surjects onto `Fin s → R`. -/
def IsControllableWord {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (w : List S) : Prop :=
  ∀ target : Fin s → R, ∃ u : List R, u.length = w.length ∧ evalWalkControl ch w u = target

/-- Theorem 1.2 (Unified Mixed-Port & Controllable-Word-Subset Diameter Bound):
    Suppose `W_ctrl` is a set of words of length `D` that are all controllable for `ch`, and
    every ordered pair `(c, d) ∈ V × V` in the controller `C` is connected by some `w ∈ W_ctrl`.
    Then every pair of vertices `(c, x), (d, y)` in the lifted graph is joined by a walk of
    length `D` (in particular, `diam(G) ≤ D`). -/
theorem diameter_le_of_controllable_subset {V S R : Type*} [CommRing R] {s D : ℕ}
    {α : InvolutionAlphabet S}
    (C : LabeledController V S α) (ch : GeneralizedRouteChart S R s)
    (W_ctrl : Set (List S))
    (hW_len : ∀ w ∈ W_ctrl, w.length = D)
    (hW_ctrl : ∀ w ∈ W_ctrl, IsControllableWord ch w)
    (hC_cov : ∀ c d : V, ∃ w ∈ W_ctrl, evalControllerWalk C w c = d)
    (p q : V × (Fin s → R)) :
    LiftWalkSteps C ch D p q := by
  rcases p with ⟨c, x⟩
  rcases q with ⟨d, y⟩
  rcases hC_cov c d with ⟨w, hw_mem, hw_end⟩
  rcases hW_ctrl w hw_mem (y - evalWalkLinear ch w x) with ⟨u, hu_len, hu_val⟩
  have hfib : evalWalkFiber ch w u x = y := by
    rw [evalWalkFiber_eq_linear_add_control, hu_val, add_sub_cancel]
  have hwalk := liftWalkSteps_of_word_control C ch w u hu_len c x
  rw [hW_len w hw_mem, hw_end, hfib] at hwalk
  exact hwalk

/-- Linearity of `evalWalkLinear` with respect to scalar multiplication. -/
lemma evalWalkLinear_smul {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) :
    ∀ (w : List S) (lam : R) (v : Fin s → R),
      evalWalkLinear ch w (lam • v) = lam • evalWalkLinear ch w v
  | [], _, _ => rfl
  | t :: ws, lam, v => by
      simp only [evalWalkLinear, mulVec_smul]
      exact evalWalkLinear_smul ch ws lam (ch.A t *ᵥ v)

/-- Columns `[A_{t_D}⋯A_{t_2} b_{t_1}, ..., A_{t_D} b_{t_{D-1}}, b_{t_D}]` of the controllability
    operator along a word `w : List S`. -/
def wordColumns {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) : List S → List (Fin s → R)
  | [] => []
  | t :: ws => evalWalkLinear ch ws (ch.b t) :: wordColumns ch ws

@[simp]
lemma wordColumns_length {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (w : List S) :
    (wordColumns ch w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [wordColumns, ih]

/-- Explicit expansion of `evalWalkControl` on an all-active word in terms of `wordColumns`. -/
theorem evalWalkControl_ofFn_eq_sum {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) :
    ∀ (w : List S), (∀ t ∈ w, ch.isActive t = true) →
      ∀ (u : Fin w.length → R),
        evalWalkControl ch w (List.ofFn u) =
          ∑ j : Fin w.length,
            u j • (wordColumns ch w).get (j.cast (wordColumns_length ch w).symm)
  | [], _, _ => by simp [evalWalkControl, evalWalkFiber]
  | t :: ws, hact, u => by
      have ht : ch.isActive t = true := hact t List.mem_cons_self
      have hws : ∀ t' ∈ ws, ch.isActive t' = true :=
        fun t' ht' => hact t' (List.mem_cons_of_mem t ht')
      let u' : Fin (ws.length + 1) → R := u
      change evalWalkControl ch (t :: ws) (List.ofFn u') =
        ∑ j : Fin (ws.length + 1),
          u' j • (wordColumns ch (t :: ws)).get (j.cast (wordColumns_length ch (t :: ws)).symm)
      rw [List.ofFn_succ]
      unfold evalWalkControl
      simp only [evalWalkFiber, ht, ↓reduceIte, mulVec_zero, zero_add]
      rw [evalWalkFiber_eq_linear_add_control, evalWalkLinear_smul]
      rw [evalWalkControl_ofFn_eq_sum ch ws hws (fun j => u' j.succ)]
      rw [Fin.sum_univ_succ]
      rfl

/-- The `s × s` controllability matrix `M_w` associated to a word `w` of length `s`. -/
def controllabilityMatrix {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (w : List S) (hw : w.length = s) :
    Matrix (Fin s) (Fin s) R :=
  fun i j => ((wordColumns ch w).get (j.cast (by rw [wordColumns_length, hw]))) i

/-- Multiplying `controllabilityMatrix ch w hw` by `v : Fin s → R` equals `evalWalkControl`. -/
theorem controllabilityMatrix_mulVec {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (w : List S) (hw : w.length = s)
    (hact : ∀ t ∈ w, ch.isActive t = true) (v : Fin s → R) :
    (controllabilityMatrix ch w hw) *ᵥ v =
      evalWalkControl ch w (List.ofFn (fun j : Fin w.length => v (j.cast hw))) := by
  rw [evalWalkControl_ofFn_eq_sum ch w hact]
  funext i
  simp only [mulVec, dotProduct, controllabilityMatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let e : Fin w.length ≃ Fin s := finCongr hw
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp [e, mul_comm]

/-- Determinant criterion over any commutative ring `R`: if `w` has length `s`, consists of
    active symbols, and `det (controllabilityMatrix ch w hw)` is a unit in `R`, then `w` is
    controllable (`IsControllableWord ch w`). -/
theorem isControllableWord_of_isUnit_det {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (w : List S) (hw : w.length = s)
    (hact : ∀ t ∈ w, ch.isActive t = true)
    (hdet : IsUnit (controllabilityMatrix ch w hw).det) :
    IsControllableWord ch w := by
  intro target
  let M := controllabilityMatrix ch w hw
  let v : Fin s → R := M⁻¹ *ᵥ target
  refine ⟨List.ofFn (fun j : Fin w.length => v (j.cast hw)), by simp, ?_⟩
  rw [← controllabilityMatrix_mulVec ch w hw hact v]
  change M *ᵥ (M⁻¹ *ᵥ target) = target
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- Outgoing port choice at a vertex: active symbols carry a field/ring parameter `lam : R`,
    passive symbols carry no parameter. -/
inductive PortChoice {S : Type*} (R : Type*) {s : ℕ} [CommRing R]
    (ch : GeneralizedRouteChart S R s) : Type _
  | active (t : S) (h : ch.isActive t = true) (lam : R) : PortChoice R ch
  | passive (t : S) (h : ch.isActive t = false) : PortChoice R ch

/-- Underlying symbol of a `PortChoice`. -/
def PortChoice.sym {S R : Type*} [CommRing R] {s : ℕ} {ch : GeneralizedRouteChart S R s} :
    PortChoice R ch → S
  | .active t _ _ => t
  | .passive t _ => t

/-- Neighbor of `p = (c, x)` reached along port `idx : PortChoice R ch`. -/
def evalPort {V S R : Type*} [CommRing R] {s : ℕ} {α : InvolutionAlphabet S}
    (C : LabeledController V S α) (ch : GeneralizedRouteChart S R s)
    (p : V × (Fin s → R)) : PortChoice R ch → V × (Fin s → R)
  | .active t _ lam => (C.step p.1 t, ch.A t *ᵥ p.2 + lam • ch.b t)
  | .passive t _    => (C.step p.1 t, ch.A t *ᵥ p.2 + ch.d t)

/-- Proposition 2.3 (Port Injectivity / Absence of Parallel Arcs):
    If `ann_R(b_t) = {0}` for every active symbol `t`, then distinct outgoing ports at `p`
    produce pairwise distinct neighbors in `V × (Fin s → R)`. -/
theorem evalPort_injective {V S R : Type*} [CommRing R] {s : ℕ} {α : InvolutionAlphabet S}
    (C : LabeledController V S α) (ch : GeneralizedRouteChart S R s)
    (hann : ∀ t, ch.isActive t = true → ∀ a : R, a • ch.b t = 0 → a = 0)
    (p : V × (Fin s → R)) :
    Function.Injective (evalPort C ch p) := by
  intro u₁ u₂ heq
  cases u₁ with
  | active t₁ h₁ lam₁ =>
      cases u₂ with
      | active t₂ h₂ lam₂ =>
          have ht : t₁ = t₂ := C.step_injective p.1 (congr_arg Prod.fst heq)
          subst ht
          have hfib := congr_arg Prod.snd heq
          dsimp [evalPort] at hfib
          have hdiff : (lam₁ - lam₂) • ch.b t₁ = 0 := by
            funext i
            have hi := congr_fun hfib i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            linear_combination hi
          have hlam : lam₁ = lam₂ := sub_eq_zero.mp (hann t₁ h₁ (lam₁ - lam₂) hdiff)
          subst hlam
          rfl
      | passive t₂ h₂ =>
          have ht : t₁ = t₂ := C.step_injective p.1 (congr_arg Prod.fst heq)
          subst ht
          rw [h₁] at h₂
          exact Bool.noConfusion h₂
  | passive t₁ h₁ =>
      cases u₂ with
      | active t₂ h₂ _ =>
          have ht : t₁ = t₂ := C.step_injective p.1 (congr_arg Prod.fst heq)
          subst ht
          rw [h₁] at h₂
          exact Bool.noConfusion h₂
      | passive t₂ h₂ =>
          have ht : t₁ = t₂ := C.step_injective p.1 (congr_arg Prod.fst heq)
          subst ht
          rfl

/-- Theorem 2.5(ii) (Controller-Level Exact Equivalence over Any Field):
    Over any field `K` and any nonempty controller `C`, for an all-active chart with nonzero
    `b_t` and invertible `A_t`, `LiftAdj C ch` is symmetric **if and only if**
    `SymmetricChartData α ch` holds. -/
theorem liftAdj_symm_iff_symmetricChartData {V S K : Type*} [Field K] [Nonempty V] {s : ℕ}
    {α : InvolutionAlphabet S}
    (C : LabeledController V S α) (ch : GeneralizedRouteChart S K s)
    (hact : ∀ t, ch.isActive t = true)
    (hb : ∀ t, ch.b t ≠ 0)
    (hdet : ∀ t, IsUnit (ch.A t).det) :
    (∀ p q, LiftAdj C ch p q → LiftAdj C ch q p) ↔ SymmetricChartData α ch := by
  constructor
  · intro hsym_adj
    obtain ⟨c₀⟩ := ‹Nonempty V›
    refine ⟨fun t => by simp [hact], ?_, fun t ht => by simp [hact] at ht⟩
    intro t _
    apply rank_one_perturbation_of_line_bundle_symm (ch.A t) (ch.A (α.iota t))
      (ch.b t) (ch.b (α.iota t)) (hb t) (hb (α.iota t)) (hdet (α.iota t))
    intro x lam
    have hfwd : LiftAdj C ch (c₀, x) (C.step c₀ t, ch.A t *ᵥ x + lam • ch.b t) := by
      refine ⟨t, rfl, ?_⟩
      simp only [hact t, ↓reduceIte]
      exact ⟨lam, rfl⟩
    rcases hsym_adj _ _ hfwd with ⟨t', hstep', hfib'⟩
    dsimp only at hstep' hfib'
    have ht' : t' = α.iota t := by
      apply C.step_injective (C.step c₀ t)
      rw [← hstep', C.reverse_consistent]
    subst ht'
    simp only [hact (α.iota t), ↓reduceIte] at hfib'
    exact hfib'
  · intro hsym p q hpq
    exact liftAdj_symm C ch hsym hpq

end RouteChartDdp
