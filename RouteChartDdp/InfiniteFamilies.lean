module

public import RouteChartDdp.Obstructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.GCD

/-!
# Ring Reduction, CRT Composition, and Explicit Infinite Families (Theorem 3)

This module formalizes the functorial behavior of generalized route charts under ring
homomorphisms and direct products, establishing how a single finite integral route chart
over `ℤ` (such as a signed-permutation hyperoctahedral chart in `B_s ≤ GL_s(ℤ)`) and a
single finite controller `C` generate an explicit infinite family of graphs of diameter
`≤ D` over `ZMod m` for all `m` coprime to the bad-determinant product.
-/

@[expose] public section

namespace RouteChartDdp

open Matrix

/-- Pushforward (base-change) of a generalized route chart along a ring homomorphism `φ : R →+* R'`. -/
def mapChart {S R R' : Type*} [CommRing R] [CommRing R'] {s : ℕ}
    (φ : R →+* R') (ch : GeneralizedRouteChart S R s) :
    GeneralizedRouteChart S R' s where
  isActive := ch.isActive
  A := fun t => (ch.A t).map φ
  b := fun t i => φ (ch.b t i)
  d := fun t i => φ (ch.d t i)

lemma map_mulVec_ringHom {R R' : Type*} [CommRing R] [CommRing R'] {s : ℕ}
    (φ : R →+* R') (M : Matrix (Fin s) (Fin s) R) (v : Fin s → R) :
    (M.map φ) *ᵥ (fun i => φ (v i)) = fun i => φ ((M *ᵥ v) i) := by
  funext i
  simp [mulVec, dotProduct, map_sum, map_mul]

/-- Base-change along `φ : R →+* R'` preserves `SymmetricChartData`. -/
theorem mapChart_symmetric {S R R' : Type*} [CommRing R] [CommRing R'] {s : ℕ}
    {α : InvolutionAlphabet S} (φ : R →+* R') (ch : GeneralizedRouteChart S R s)
    (hsym : SymmetricChartData α ch) :
    SymmetricChartData α (mapChart φ ch) where
  active_compat := hsym.active_compat
  active_symm := by
    intro t hact
    obtain ⟨u, r, hb, hA⟩ := hsym.active_symm t hact
    refine ⟨Units.map φ.toMonoidHom u, fun j => φ (r j), ?_, ?_⟩
    · change ((ch.A (α.iota t)).map φ) *ᵥ (fun i => φ (ch.b t i)) =
        (φ (u : R)) • (fun i => φ (ch.b (α.iota t) i))
      rw [map_mulVec_ringHom]
      funext i
      have hi := congr_fun hb i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [hi, map_mul]
    · ext i j
      have hij := congr_fun (congr_fun hA i) j
      have hmul : (mapChart φ ch).A (α.iota t) * (mapChart φ ch).A t =
          ((ch.A (α.iota t)) * (ch.A t)).map φ := by
        ext p q
        simp [mapChart, mul_apply, map_sum, map_mul]
      rw [hmul]
      simp only [map_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, mapChart] at hij ⊢
      rw [hij, map_add, map_mul]
      split_ifs <;> simp
  passive_symm := by
    intro t hact
    obtain ⟨hA, hd⟩ := hsym.passive_symm t hact
    constructor
    · ext i j
      have hij := congr_fun (congr_fun hA i) j
      have hmul : (mapChart φ ch).A (α.iota t) * (mapChart φ ch).A t =
          ((ch.A (α.iota t)) * (ch.A t)).map φ := by
        ext p q
        simp [mapChart, mul_apply, map_sum, map_mul]
      rw [hmul, hA]
      simp only [map_apply, Matrix.one_apply]
      split_ifs <;> simp
    · change ((ch.A (α.iota t)).map φ) *ᵥ (fun i => φ (ch.d t i)) +
        (fun i => φ (ch.d (α.iota t) i)) = 0
      rw [map_mulVec_ringHom]
      funext i
      have hi := congr_fun hd i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      rw [← map_add, hi, map_zero]

lemma evalWalkLinear_mapChart {S R R' : Type*} [CommRing R] [CommRing R'] {s : ℕ}
    (φ : R →+* R') (ch : GeneralizedRouteChart S R s) :
    ∀ (w : List S) (v : Fin s → R),
      evalWalkLinear (mapChart φ ch) w (fun i => φ (v i)) =
        fun i => φ (evalWalkLinear ch w v i)
  | [], _ => rfl
  | t :: ws, v => by
      simp only [evalWalkLinear]
      change evalWalkLinear (mapChart φ ch) ws (((ch.A t).map φ) *ᵥ (fun i => φ (v i))) = _
      rw [map_mulVec_ringHom]
      exact evalWalkLinear_mapChart φ ch ws (ch.A t *ᵥ v)

lemma wordColumns_mapChart {S R R' : Type*} [CommRing R] [CommRing R'] {s : ℕ}
    (φ : R →+* R') (ch : GeneralizedRouteChart S R s) :
    ∀ (w : List S),
      wordColumns (mapChart φ ch) w =
        (wordColumns ch w).map (fun col i => φ (col i))
  | [] => rfl
  | t :: ws => by
      simp only [wordColumns, List.map_cons]
      congr 1
      · exact evalWalkLinear_mapChart φ ch ws (ch.b t)
      · exact wordColumns_mapChart φ ch ws

lemma list_getElem_of_eq_map {α β : Type*} (l₁ : List β) (l₂ : List α) (f : α → β)
    (heq : l₁ = l₂.map f) (k : ℕ) (h₁ : k < l₁.length) (h₂ : k < l₂.length) :
    l₁[k]'h₁ = f (l₂[k]'h₂) := by
  subst heq
  simp

/-- `controllabilityMatrix` commutes with ring homomorphisms `φ : R →+* R'`. -/
theorem controllabilityMatrix_mapChart {S R R' : Type*} [CommRing R] [CommRing R'] {s : ℕ}
    (φ : R →+* R') (ch : GeneralizedRouteChart S R s) (w : List S) (hw : w.length = s) :
    controllabilityMatrix (mapChart φ ch) w hw =
      φ.mapMatrix (controllabilityMatrix ch w hw) := by
  ext i j
  simp only [controllabilityMatrix, RingHom.mapMatrix_apply, map_apply, List.get_eq_getElem,
    Fin.val_cast]
  have hcol := list_getElem_of_eq_map
    (wordColumns (mapChart φ ch) w) (wordColumns ch w) (fun col k => φ (col k))
    (wordColumns_mapChart φ ch w) j.val
    (by rw [wordColumns_length, hw]; exact j.isLt)
    (by rw [wordColumns_length, hw]; exact j.isLt)
  exact congr_fun hcol i

/-- Theorem 3.1 (Integral Route-Chart Infinite-Family Reduction):
    Let `ch` be an integral route chart over `ℤ`, and let `w` be an all-active word of length `s`.
    For **every** integer `m : ℕ` coprime to `Int.natAbs (controllabilityMatrix ch w hw).det`,
    the reduced chart `mapChart (Int.castRingHom (ZMod m)) ch` over `ZMod m` is controllable on `w`! -/
theorem int_chart_controllable_zmod {S : Type*} {s : ℕ}
    (ch : GeneralizedRouteChart S ℤ s) (w : List S) (hw : w.length = s)
    (hact : ∀ t ∈ w, ch.isActive t = true) (m : ℕ)
    (hcop : Nat.Coprime (controllabilityMatrix ch w hw).det.natAbs m) :
    IsControllableWord (mapChart (Int.castRingHom (ZMod m)) ch) w := by
  let φ := Int.castRingHom (ZMod m)
  apply isControllableWord_of_isUnit_det (mapChart φ ch) w hw hact
  rw [controllabilityMatrix_mapChart, ← RingHom.map_det]
  let d : ℤ := (controllabilityMatrix ch w hw).det
  change IsUnit (d : ZMod m)
  -- Since gcd(|d|, m) = 1, there is Bezout identity showing (d : ZMod m) is a unit!
  have hunit_abs : IsUnit ((d.natAbs : ℕ) : ZMod m) :=
    (ZMod.isUnit_iff_coprime d.natAbs m).mpr hcop
  rcases Int.natAbs_eq d with hd | hd
  · have hcast : (d : ZMod m) = ((d.natAbs : ℕ) : ZMod m) := by
      conv_lhs => rw [hd]
      simp
    rwa [hcast]
  · have hcast : (d : ZMod m) = -(((d.natAbs : ℕ) : ZMod m)) := by
      conv_lhs => rw [hd]
      simp
    rw [hcast]
    exact hunit_abs.neg

/-- Direct-product route chart over `R₁ × R₂` constructed from two charts with matching `isActive`. -/
def prodChart {S R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {s : ℕ}
    (ch₁ : GeneralizedRouteChart S R₁ s) (ch₂ : GeneralizedRouteChart S R₂ s) :
    GeneralizedRouteChart S (R₁ × R₂) s where
  isActive := ch₁.isActive
  A := fun t i j => (ch₁.A t i j, ch₂.A t i j)
  b := fun t i => (ch₁.b t i, ch₂.b t i)
  d := fun t i => (ch₁.d t i, ch₂.d t i)

lemma evalWalkControl_prodChart {S R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {s : ℕ}
    (ch₁ : GeneralizedRouteChart S R₁ s) (ch₂ : GeneralizedRouteChart S R₂ s)
    (hcompat : ∀ t, ch₂.isActive t = ch₁.isActive t) :
    ∀ (w : List S) (u₁ : List R₁) (u₂ : List R₂),
      u₁.length = w.length → u₂.length = w.length →
      ∀ (x₁ : Fin s → R₁) (x₂ : Fin s → R₂),
        evalWalkFiber (prodChart ch₁ ch₂) w (List.zip u₁ u₂) (fun i => (x₁ i, x₂ i)) =
          fun i => (evalWalkFiber ch₁ w u₁ x₁ i, evalWalkFiber ch₂ w u₂ x₂ i)
  | [], [], [], _, _, x₁, x₂ => rfl
  | t :: ws, lam₁ :: lams₁, lam₂ :: lams₂, h₁, h₂, x₁, x₂ => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
      simp only [List.zip_cons_cons, evalWalkFiber]
      have hact2 : ch₂.isActive t = (prodChart ch₁ ch₂).isActive t := hcompat t
      cases hact : (prodChart ch₁ ch₂).isActive t
      · have hact1 : ch₁.isActive t = false := hact
        rw [hact] at hact2
        simp only [hact1, hact2, Bool.false_eq_true, ↓reduceIte]
        have hstep : (prodChart ch₁ ch₂).A t *ᵥ (fun i => (x₁ i, x₂ i)) + (prodChart ch₁ ch₂).d t =
            fun i => ((ch₁.A t *ᵥ x₁ + ch₁.d t) i, (ch₂.A t *ᵥ x₂ + ch₂.d t) i) := by
          funext i
          ext <;> simp [prodChart, mulVec, dotProduct, Prod.fst_sum, Prod.snd_sum]
        rw [hstep]
        exact evalWalkControl_prodChart ch₁ ch₂ hcompat ws lams₁ lams₂ h₁ h₂ _ _
      · have hact1 : ch₁.isActive t = true := hact
        rw [hact] at hact2
        simp only [hact1, hact2, ↓reduceIte]
        have hstep : (prodChart ch₁ ch₂).A t *ᵥ (fun i => (x₁ i, x₂ i)) +
              (lam₁, lam₂) • (prodChart ch₁ ch₂).b t =
            fun i => ((ch₁.A t *ᵥ x₁ + lam₁ • ch₁.b t) i, (ch₂.A t *ᵥ x₂ + lam₂ • ch₂.b t) i) := by
          funext i
          ext <;> simp [prodChart, mulVec, dotProduct, Prod.fst_sum, Prod.snd_sum]
        rw [hstep]
        exact evalWalkControl_prodChart ch₁ ch₂ hcompat ws lams₁ lams₂ h₁ h₂ _ _

/-- Theorem 3.2 (Direct-Product & Chinese Remainder Chart Controllability):
    If `w` is controllable for `ch₁` over `R₁` and controllable for `ch₂` over `R₂`
    (with matching `isActive`), then `w` is controllable for `prodChart ch₁ ch₂` over `R₁ × R₂`! -/
theorem prodChart_controllable {S R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {s : ℕ}
    (ch₁ : GeneralizedRouteChart S R₁ s) (ch₂ : GeneralizedRouteChart S R₂ s)
    (hcompat : ∀ t, ch₂.isActive t = ch₁.isActive t)
    (w : List S) (hc₁ : IsControllableWord ch₁ w) (hc₂ : IsControllableWord ch₂ w) :
    IsControllableWord (prodChart ch₁ ch₂) w := by
  intro target
  rcases hc₁ (fun i => (target i).1) with ⟨u₁, hu₁_len, hu₁_val⟩
  rcases hc₂ (fun i => (target i).2) with ⟨u₂, hu₂_len, hu₂_val⟩
  refine ⟨List.zip u₁ u₂, by simp [hu₁_len, hu₂_len], ?_⟩
  unfold evalWalkControl at hu₁_val hu₂_val ⊢
  have hzero : (0 : Fin s → R₁ × R₂) = fun i => ((0 : Fin s → R₁) i, (0 : Fin s → R₂) i) := rfl
  rw [hzero, evalWalkControl_prodChart ch₁ ch₂ hcompat w u₁ u₂ hu₁_len hu₂_len 0 0]
  funext i
  rw [congr_fun hu₁_val i, congr_fun hu₂_val i, Prod.mk.eta]

end RouteChartDdp
