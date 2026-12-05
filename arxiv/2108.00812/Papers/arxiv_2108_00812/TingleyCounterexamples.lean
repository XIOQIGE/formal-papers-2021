module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, José Navarro
   Garmendia, "Isometries of ultrametric normed spaces", arXiv:2108.00812,
   https://arxiv.org/abs/2108.00812. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2108_00812.Fractality

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.UniformSpace.Equiv

/-!
# Counterexamples for Ultrametric Tingley Extension

This module formalizes the counterexamples accompanying Section 3.2 of Cabello Sánchez and Navarro
Garmendia (`arXiv:2108.00812v1`) under standard Lean axioms:

1. Over the nontrivially valued field $\mathbb{Q}_2$, the complete ultrametric Banach space
   $X = \mathbb{Q}_2 \times \ell^\infty(\mathbb{N}, \mathbb{Q}_2)$ equipped with the weighted norm
   $\|(a, u)\| = \max(\frac{3}{2}|a|_2, \|u\|_\infty)$ (`TingleyCounterexampleSpace`) has
   surjectively isometric spheres $S_X(\frac{3}{2}) \simeq_{\mathrm{iso}} S_X(1)$ of distinct
   positive radii, admitting no global isometric extension $X \simeq_{\mathrm{iso}} X$
   (`tingley_unequal_radius_counterexample`).
2. Over the trivially valued field $\mathbb{Z}/2\mathbb{Z}$, the two-dimensional spaces
   `TingleyZModTwoSpace12`, `TingleyZModTwoSpace13`, and `TingleyZModTwoSpace23` exhibit both
   equal-radius and unequal-radius surjective sphere isometries that fail to extend globally
   (`tingleyZModTwo_equal_radius_no_extension`, `tingleyZModTwo_unequal_radius_no_extension`).

## Main declarations

* `Papers.arxiv_2108_00812.weightedProdNormedAddCommGroup`,
  `Papers.arxiv_2108_00812.weightedProdNormedSpace`: weighted ultrametric product norm and
  normed-space constructors.
* `Papers.arxiv_2108_00812.TingleyCounterexampleSpace`: complete ultrametric Banach space
  $\mathbb{Q}_2 \times \ell^\infty(\mathbb{N}, \mathbb{Q}_2)$ with weighted norm
  $\|(a, u)\| = \max(\frac{3}{2}|a|_2, \|u\|_\infty)$.
* `tingleyCounterexample_sphere_three_halves_isometryEquiv_closedUnitBall`,
  `tingleyCounterexample_closedUnitBall_isometryEquiv_unitSphere`,
  `tingleyCounterexample_sphere_three_halves_isometryEquiv_unitSphere`: explicit surjective
  isometries $S_X(\frac{3}{2}) \simeq_{\mathrm{iso}} B_X[0, 1] \simeq_{\mathrm{iso}} S_X(1)$.
* `Papers.arxiv_2108_00812.tingley_unequal_radius_counterexample`: non-extendable surjective
  sphere isometry between $S_X(\frac{3}{2})$ and $S_X(1)$ over $\mathbb{Q}_2$.
* `Papers.arxiv_2108_00812.TingleyZModTwoSpace12`,
  `Papers.arxiv_2108_00812.TingleyZModTwoSpace13`,
  `Papers.arxiv_2108_00812.TingleyZModTwoSpace23`,
  `Papers.arxiv_2108_00812.tingleyZModTwo_equal_radius_no_extension`,
  `Papers.arxiv_2108_00812.tingleyZModTwo_unequal_radius_no_extension`: trivial-valuation
  pathologies on $(\mathbb{Z}/2\mathbb{Z})^2$.

## Source correspondence

* Section 3.2, Proposition 3.4 (``, lines 427–451):
  `TingleyCounterexampleSpace`, `tingley_unequal_radius_counterexample`.
* Section 3.2, Remark 3.5 (lines 453–467): `TingleyZModTwoSpace12`, `TingleyZModTwoSpace13`,
  `TingleyZModTwoSpace23`, `tingleyZModTwo_equal_radius_no_extension`,
  `tingleyZModTwo_unequal_radius_no_extension`.

## Formalization Notes

* In Section 3.2, Proposition 3.4 (``, lines 427–432 of `arXiv:2108.00812v1`), the
  statement asserts that for any nontrivially valued field $\mathbb{K}$ and any surjective isometry
  $\tau : S_X(r) \to S_Y(r')$ between nonempty spheres ($r, r' > 0$), one automatically has
  $r' = r$ and $\tau$ extends to a surjective isometry $X \to Y$. Over $\mathbb{Q}_2$,
  `TingleyCounterexampleSpace` satisfies all standing hypotheses of Proposition 3.4 (nontrivially
  valued ultrametric base field $\mathbb{Q}_2$, complete ultrametric normed space $X$, nonempty
  spheres of positive radii $r = \frac{3}{2}$ and $r' = 1$), yet $S_X(\frac{3}{2})$ and $S_X(1)$
  are surjectively isometric with $1 \neq \frac{3}{2}$ and admit no global isometric extension
  (`tingley_unequal_radius_counterexample`). The sharp equal-radius equivalence and automatic
  $r' = r$ regimes are established in `Papers.arxiv-2108.00812.TingleyAndIsotropy`.
-/

public section

open Function Set
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2108_00812

private def setCongrIsometryEquiv {X : Type*} [PseudoMetricSpace X] {A B : Set X} (h : A = B) :
    A ≃ᵢ B where
  toFun z := ⟨z.1, h ▸ z.2⟩
  invFun w := ⟨w.1, h.symm ▸ w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

/-! ### Section 3.2: Weighted ultrametric products and the `ℚ_[2] × (ℕ →ᵇ ℚ_[2])` counterexample -/

/-- Construct a `NormedAddCommGroup` structure on a wrapper type `E` bijecting with `A × B`,
carrying coordinatewise group operations and weighted supremum norm
`‖x‖ = max (w₁ * ‖(toProd x).1‖) (w₂ * ‖(toProd x).2‖)` for `w₁, w₂ > 0`. -/
@[instance_reducible]
noncomputable def weightedProdNormedAddCommGroup {E A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (toProd : E → A × B) (ofProd : A × B → E)
    (hleft : Function.LeftInverse ofProd toProd) (hright : ∀ p, toProd (ofProd p) = p)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    NormedAddCommGroup E :=
  let nrm : E → ℝ := fun x ↦ max (w₁ * ‖(toProd x).1‖) (w₂ * ‖(toProd x).2‖)
  have hnonneg : ∀ x : E, 0 ≤ nrm x := fun _ ↦
    le_max_of_le_left (mul_nonneg hw₁.le (norm_nonneg _))
  have hadd : ∀ p q : A × B,
      max (w₁ * ‖p.1 + q.1‖) (w₂ * ‖p.2 + q.2‖) ≤
        max (w₁ * ‖p.1‖) (w₂ * ‖p.2‖) + max (w₁ * ‖q.1‖) (w₂ * ‖q.2‖) := fun p q ↦ by
    have h1 : w₁ * ‖p.1 + q.1‖ ≤
        max (w₁ * ‖p.1‖) (w₂ * ‖p.2‖) + max (w₁ * ‖q.1‖) (w₂ * ‖q.2‖) :=
      calc w₁ * ‖p.1 + q.1‖ ≤ w₁ * (‖p.1‖ + ‖q.1‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hw₁.le
        _ = w₁ * ‖p.1‖ + w₁ * ‖q.1‖ := mul_add _ _ _
        _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
    have h2 : w₂ * ‖p.2 + q.2‖ ≤
        max (w₁ * ‖p.1‖) (w₂ * ‖p.2‖) + max (w₁ * ‖q.1‖) (w₂ * ‖q.2‖) :=
      calc w₂ * ‖p.2 + q.2‖ ≤ w₂ * (‖p.2‖ + ‖q.2‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hw₂.le
        _ = w₂ * ‖p.2‖ + w₂ * ‖q.2‖ := mul_add _ _ _
        _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)
    exact max_le h1 h2
  { zero := ofProd 0
    add := fun x y ↦ ofProd (toProd x + toProd y)
    neg := fun x ↦ ofProd (-toProd x)
    sub := fun x y ↦ ofProd (toProd x - toProd y)
    nsmul := fun n x ↦ ofProd (n • toProd x)
    zsmul := fun z x ↦ ofProd (z • toProd x)
    add_assoc := fun x y z ↦ congr_arg ofProd <| by
      change toProd (ofProd _) + _ = _ + toProd (ofProd _); rw [hright, hright, add_assoc]
    zero_add := fun x ↦ (congr_arg ofProd <| by
      change toProd (ofProd 0) + _ = _; rw [hright, zero_add]).trans (hleft x)
    add_zero := fun x ↦ (congr_arg ofProd <| by
      change _ + toProd (ofProd 0) = _; rw [hright, add_zero]).trans (hleft x)
    neg_add_cancel := fun x ↦ congr_arg ofProd (by rw [hright, neg_add_cancel])
    add_comm := fun x y ↦ congr_arg ofProd (add_comm _ _)
    sub_eq_add_neg := fun x y ↦ congr_arg ofProd (by rw [hright, sub_eq_add_neg])
    nsmul_zero := fun x ↦ congr_arg ofProd (zero_smul ℕ _)
    nsmul_succ := fun n x ↦ congr_arg ofProd <| by
      change _ = toProd (ofProd _) + _; rw [hright, succ_nsmul]
    zsmul_zero' := fun x ↦ congr_arg ofProd (zero_smul ℤ _)
    zsmul_succ' := fun n x ↦ congr_arg ofProd <| by
      change _ = toProd (ofProd _) + _; rw [hright, SubNegMonoid.zsmul_succ']
    zsmul_neg' := fun n x ↦ congr_arg ofProd <| by
      change _ = -toProd (ofProd _); rw [hright, SubNegMonoid.zsmul_neg']
    norm := nrm
    dist := fun x y ↦ nrm (ofProd (-toProd x + toProd y))
    dist_self := fun x ↦ by
      dsimp only [nrm]
      simp only [hright, neg_add_cancel, Prod.fst_zero, Prod.snd_zero, norm_zero, mul_zero,
        max_self]
    dist_comm := fun x y ↦ by
      dsimp only [nrm]
      simp only [hright, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      rw [← norm_neg (-(toProd x).1 + (toProd y).1), ← norm_neg (-(toProd x).2 + (toProd y).2)]
      congr 3 <;> abel
    dist_triangle := fun x y z ↦ by
      dsimp only [nrm]
      simp only [hright]
      have heq : -toProd x + toProd z = (-toProd x + toProd y) + (-toProd y + toProd z) := by
        abel
      rw [heq]
      exact hadd _ _
    eq_of_dist_eq_zero := fun {x y} hxy ↦ by
      dsimp only [nrm] at hxy
      rw [hright] at hxy
      have hle1 : w₁ * ‖(-(toProd x) + toProd y).1‖ ≤ 0 := (le_max_left _ _).trans hxy.le
      have hle2 : w₂ * ‖(-(toProd x) + toProd y).2‖ ≤ 0 := (le_max_right _ _).trans hxy.le
      have ha : (-(toProd x) + toProd y).1 = 0 := norm_eq_zero.mp <|
        le_antisymm (nonpos_of_mul_nonpos_right hle1 hw₁) (norm_nonneg _)
      have hb : (-(toProd x) + toProd y).2 = 0 := norm_eq_zero.mp <|
        le_antisymm (nonpos_of_mul_nonpos_right hle2 hw₂) (norm_nonneg _)
      exact hleft.injective (neg_add_eq_zero.mp (Prod.ext ha hb))
    dist_eq := fun x y ↦ by
      change nrm (ofProd (-toProd x + toProd y)) =
        nrm (ofProd (toProd (ofProd (-toProd x)) + toProd y))
      rw [hright]
    edist_dist := fun x y ↦ (ENNReal.ofReal_eq_coe_nnreal (hnonneg _)).symm }

/-- Construct a `NormedSpace K` structure compatible with `weightedProdNormedAddCommGroup`. -/
@[instance_reducible]
noncomputable def weightedProdNormedSpace {K E A B : Type*} [NormedField K] [NormedAddCommGroup A]
    [NormedSpace K A] [NormedAddCommGroup B] [NormedSpace K B]
    (toProd : E → A × B) (ofProd : A × B → E)
    (hleft : Function.LeftInverse ofProd toProd) (hright : ∀ p, toProd (ofProd p) = p)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    @NormedSpace K E _ (weightedProdNormedAddCommGroup
      toProd ofProd hleft hright hw₁ hw₂).toSeminormedAddCommGroup :=
  let _ : NormedAddCommGroup E :=
    weightedProdNormedAddCommGroup toProd ofProd hleft hright hw₁ hw₂
  { smul := fun c x ↦ ofProd (c • toProd x)
    one_smul := fun x ↦ (congr_arg ofProd (one_smul _ _)).trans (hleft x)
    mul_smul := fun a b x ↦ congr_arg ofProd <| by
      change _ = a • toProd (ofProd _); rw [hright, mul_smul]
    smul_zero := fun a ↦ congr_arg ofProd <| by
      change a • toProd (ofProd 0) = 0; rw [hright, smul_zero]
    smul_add := fun a x y ↦ congr_arg ofProd <| by
      change a • toProd (ofProd _) = toProd (ofProd _) + toProd (ofProd _)
      rw [hright, hright, hright, smul_add]
    add_smul := fun a b x ↦ congr_arg ofProd <| by
      change _ = toProd (ofProd _) + toProd (ofProd _); rw [hright, hright, add_smul]
    zero_smul := fun x ↦ congr_arg ofProd (zero_smul _ _)
    norm_smul_le := fun c x ↦ by
      change max (w₁ * ‖(toProd (ofProd (c • toProd x))).1‖)
          (w₂ * ‖(toProd (ofProd (c • toProd x))).2‖) ≤
        ‖c‖ * max (w₁ * ‖(toProd x).1‖) (w₂ * ‖(toProd x).2‖)
      rw [hright]
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul]
      rw [show w₁ * (‖c‖ * ‖(toProd x).1‖) = ‖c‖ * (w₁ * ‖(toProd x).1‖) by ring,
        show w₂ * (‖c‖ * ‖(toProd x).2‖) = ‖c‖ * (w₂ * ‖(toProd x).2‖) by ring,
        ← mul_max_of_nonneg _ _ (norm_nonneg c)] }

private theorem weightedProdIsUltrametricDist {E A B : Type*} [NormedAddCommGroup A]
    [IsUltrametricDist A] [NormedAddCommGroup B] [IsUltrametricDist B]
    (toProd : E → A × B) (ofProd : A × B → E)
    (hleft : Function.LeftInverse ofProd toProd) (hright : ∀ p, toProd (ofProd p) = p)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    @IsUltrametricDist E
      (weightedProdNormedAddCommGroup toProd ofProd hleft hright hw₁ hw₂).toMetricSpace.toDist := by
  let _ : NormedAddCommGroup E :=
    weightedProdNormedAddCommGroup toProd ofProd hleft hright hw₁ hw₂
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  change max (w₁ * ‖(toProd (ofProd (toProd x + toProd y))).1‖)
      (w₂ * ‖(toProd (ofProd (toProd x + toProd y))).2‖) ≤
    max (max (w₁ * ‖(toProd x).1‖) (w₂ * ‖(toProd x).2‖))
      (max (w₁ * ‖(toProd y).1‖) (w₂ * ‖(toProd y).2‖))
  rw [hright]
  have h1 : w₁ * ‖(toProd x).1 + (toProd y).1‖ ≤
      max (w₁ * ‖(toProd x).1‖) (w₁ * ‖(toProd y).1‖) :=
    (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hw₁.le).trans_eq
      (mul_max_of_nonneg _ _ hw₁.le)
  have h2 : w₂ * ‖(toProd x).2 + (toProd y).2‖ ≤
      max (w₂ * ‖(toProd x).2‖) (w₂ * ‖(toProd y).2‖) :=
    (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hw₂.le).trans_eq
      (mul_max_of_nonneg _ _ hw₂.le)
  exact (max_le_max h1 h2).trans_eq (max_max_max_comm _ _ _ _)

private theorem isUltrametricDist_bcf_padicTwo : IsUltrametricDist (ℕ →ᵇ ℚ_[2]) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro u v
  rw [BoundedContinuousFunction.norm_le (le_max_of_le_left (norm_nonneg u))]
  intro n
  exact (IsUltrametricDist.norm_add_le_max (u n) (v n)).trans
    (max_le_max (u.norm_coe_le_norm n) (v.norm_coe_le_norm n))

/-- The weighted ultrametric Banach space `ℚ_[2] × (ℕ →ᵇ ℚ_[2])` over `ℚ_[2]` with norm
`‖(a, u)‖ = max ((3 / 2) * ‖a‖) ‖u‖`, whose spheres of radii `3 / 2` and `1` are surjectively
isometric. -/
@[ext]
structure TingleyCounterexampleSpace where
  /-- Underlying pair `(a, u)` in `ℚ_[2] × (ℕ →ᵇ ℚ_[2])`. -/
  toProd : ℚ_[2] × (ℕ →ᵇ ℚ_[2])

/-- `NormedAddCommGroup` instance on `TingleyCounterexampleSpace`. -/
noncomputable instance instNormedAddCommGroupTingleyCounterexampleSpace :
    NormedAddCommGroup TingleyCounterexampleSpace :=
  weightedProdNormedAddCommGroup TingleyCounterexampleSpace.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 3 / 2) one_pos

/-- `IsUltrametricDist` instance on `TingleyCounterexampleSpace`. -/
instance instIsUltrametricDistTingleyCounterexampleSpace :
    IsUltrametricDist TingleyCounterexampleSpace :=
  let _ : IsUltrametricDist (ℕ →ᵇ ℚ_[2]) := isUltrametricDist_bcf_padicTwo
  weightedProdIsUltrametricDist TingleyCounterexampleSpace.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 3 / 2) one_pos

/-- `NormedSpace ℚ_[2]` instance on `TingleyCounterexampleSpace`. -/
noncomputable instance instNormedSpaceTingleyCounterexampleSpace :
    NormedSpace ℚ_[2] TingleyCounterexampleSpace :=
  weightedProdNormedSpace TingleyCounterexampleSpace.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 3 / 2) one_pos

/-- Underlying pair of `0` in `TingleyCounterexampleSpace`. -/
@[simp]
theorem TingleyCounterexampleSpace.toProd_zero :
    (0 : TingleyCounterexampleSpace).toProd = 0 := by rfl

/-- Underlying pair of a sum in `TingleyCounterexampleSpace`. -/
@[simp]
theorem TingleyCounterexampleSpace.toProd_add (x y : TingleyCounterexampleSpace) :
    (x + y).toProd = x.toProd + y.toProd := by rfl

/-- Underlying pair of a negation in `TingleyCounterexampleSpace`. -/
@[simp]
theorem TingleyCounterexampleSpace.toProd_neg (x : TingleyCounterexampleSpace) :
    (-x).toProd = -x.toProd := by rfl

/-- Underlying pair of a difference in `TingleyCounterexampleSpace`. -/
@[simp]
theorem TingleyCounterexampleSpace.toProd_sub (x y : TingleyCounterexampleSpace) :
    (x - y).toProd = x.toProd - y.toProd := by rfl

/-- Underlying pair of a scalar multiple in `TingleyCounterexampleSpace`. -/
@[simp]
theorem TingleyCounterexampleSpace.toProd_smul (c : ℚ_[2]) (x : TingleyCounterexampleSpace) :
    (c • x).toProd = c • x.toProd := by rfl

/-- Weighted norm formula `‖x‖ = max ((3 / 2) * ‖x.toProd.1‖) ‖x.toProd.2‖` on
`TingleyCounterexampleSpace`. -/
theorem TingleyCounterexampleSpace.norm_def (x : TingleyCounterexampleSpace) :
    ‖x‖ = max ((3 / 2 : ℝ) * ‖x.toProd.1‖) ‖x.toProd.2‖ := by
  change max ((3 / 2 : ℝ) * ‖x.toProd.1‖) (1 * ‖x.toProd.2‖) = _
  rw [one_mul]

/-- Simp lemma for the weighted norm of a constructed element `⟨p⟩` of
`TingleyCounterexampleSpace`. -/
@[simp]
theorem TingleyCounterexampleSpace.norm_mk (p : ℚ_[2] × (ℕ →ᵇ ℚ_[2])) :
    ‖(⟨p⟩ : TingleyCounterexampleSpace)‖ = max ((3 / 2 : ℝ) * ‖p.1‖) ‖p.2‖ :=
  TingleyCounterexampleSpace.norm_def ⟨p⟩

/-- `TingleyCounterexampleSpace` is a complete metric space (Banach space over `ℚ_[2]`). -/
instance instCompleteSpaceTingleyCounterexampleSpace :
    CompleteSpace TingleyCounterexampleSpace := by
  have hlip1 : LipschitzWith (3 / 2 : ℝ≥0)
      (fun p : ℚ_[2] × (ℕ →ᵇ ℚ_[2]) ↦ (⟨p⟩ : TingleyCounterexampleSpace)) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [dist_eq_norm, TingleyCounterexampleSpace.norm_def,
      TingleyCounterexampleSpace.toProd_sub, Prod.fst_sub, Prod.snd_sub, Prod.norm_def]
    push_cast
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact max_le_max le_rfl (by linarith [norm_nonneg (p.2 - q.2)])
  have hlip2 : LipschitzWith 1 TingleyCounterexampleSpace.toProd := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, TingleyCounterexampleSpace.norm_def,
      TingleyCounterexampleSpace.toProd_sub, Prod.fst_sub, Prod.snd_sub, Prod.norm_def]
    exact max_le_max (by linarith [norm_nonneg (x.toProd.1 - y.toProd.1)]) le_rfl
  let uequiv : TingleyCounterexampleSpace ≃ᵤ ℚ_[2] × (ℕ →ᵇ ℚ_[2]) :=
    { toFun := TingleyCounterexampleSpace.toProd
      invFun := fun p ↦ ⟨p⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      uniformContinuous_toFun := hlip2.uniformContinuous
      uniformContinuous_invFun := hlip1.uniformContinuous }
  exact uequiv.completeSpace_iff.mpr inferInstance

private theorem padicTwo_norm_mem (q : ℚ_[2]) : q = 0 ∨ ∃ n : ℤ, ‖q‖ = (2 : ℝ) ^ n := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · obtain ⟨m, hm⟩ := Padic.padicNormE.image hq
    exact Or.inr ⟨-m, by rw [hm]; push_cast; rfl⟩

private theorem padicTwo_norm_le_three_halves_iff {q : ℚ_[2]} :
    ‖q‖ ≤ 3 / 2 ↔ ‖q‖ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ by linarith⟩
  rcases padicTwo_norm_mem q with rfl | ⟨n, hn⟩
  · norm_num
  · rw [hn] at hle ⊢
    have hlt1 : (2 : ℝ) ^ n < (2 : ℝ) ^ (1 : ℤ) := by linarith [show (2 : ℝ) ^ (1 : ℤ) = 2 by simp]
    have hn0 : n ≤ 0 := Int.le_sub_one_of_lt
      ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt1)
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn0).trans_eq (by simp)

private theorem padicTwo_norm_lt_one_iff_le_half {q : ℚ_[2]} :
    ‖q‖ < 1 ↔ ‖q‖ ≤ 1 / 2 := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ by linarith⟩
  rcases padicTwo_norm_mem q with rfl | ⟨n, hn⟩
  · norm_num
  · rw [hn] at hlt ⊢
    have hlt0 : (2 : ℝ) ^ n < (2 : ℝ) ^ (0 : ℤ) := by simpa using hlt
    have hn1 : n ≤ -1 := Int.le_sub_one_of_lt
      ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt0)
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn1).trans_eq (by norm_num)

private theorem padicTwo_three_halves_mul_norm_le_one_iff {b : ℚ_[2]} :
    (3 / 2 : ℝ) * ‖b‖ ≤ 1 ↔ ‖b‖ ≤ 1 / 2 :=
  ⟨fun h ↦ padicTwo_norm_lt_one_iff_le_half.mp (by linarith), fun h ↦ by linarith⟩

private theorem padicTwo_norm_eq_one_iff_sub_one_le_half {a : ℚ_[2]} :
    ‖a‖ = 1 ↔ ‖a - 1‖ ≤ 1 / 2 := by
  refine ⟨fun ha ↦ ?_, fun hle ↦ ?_⟩
  · let z : ℤ_[2] := Padic.lift a ha.le
    have hz_norm : ‖z‖ = 1 := by
      rw [PadicInt.norm_def, PadicInt.coe_lift]
      exact ha
    have htoZMod_zero : ∀ w : ℤ_[2], PadicInt.toZMod w = 0 ↔ ‖w‖ < 1 := fun w ↦ by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
    have hzne : PadicInt.toZMod z ≠ 0 := fun h0 ↦ by
      have hlt := (htoZMod_zero z).mp h0
      linarith
    have hz1 : PadicInt.toZMod z = 1 := by
      have hcases : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      exact hcases (PadicInt.toZMod z) hzne
    have hsub0 : PadicInt.toZMod (z - 1) = 0 := by rw [map_sub, map_one, hz1, sub_self]
    have hsub_lt : ‖a - 1‖ < 1 := by
      have hlt := (htoZMod_zero (z - 1)).mp hsub0
      simpa [PadicInt.norm_def, z] using hlt
    exact padicTwo_norm_lt_one_iff_le_half.mp hsub_lt
  · have hlt : ‖a - 1‖ < ‖(1 : ℚ_[2])‖ := by rw [norm_one]; linarith
    calc ‖a‖ = ‖(1 : ℚ_[2]) + (a - 1)‖ := by ring_nf
      _ = ‖(1 : ℚ_[2])‖ := norm_add_eq_left_of_norm_lt hlt
      _ = 1 := norm_one

private theorem bcf_padicTwo_norm_le_three_halves_iff (u : ℕ →ᵇ ℚ_[2]) :
    ‖u‖ ≤ 3 / 2 ↔ ‖u‖ ≤ 1 := by
  rw [BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 3 / 2),
    BoundedContinuousFunction.norm_le zero_le_one]
  exact forall_congr' fun _ ↦ padicTwo_norm_le_three_halves_iff

private theorem bcf_padicTwo_norm_ne_three_halves (u : ℕ →ᵇ ℚ_[2]) : ‖u‖ ≠ 3 / 2 := fun h ↦ by
  have h1 : ‖u‖ ≤ 1 := (bcf_padicTwo_norm_le_three_halves_iff u).mp h.le
  linarith

private theorem tingleyCounterexample_mem_sphere_three_halves_iff
    (x : TingleyCounterexampleSpace) :
    x ∈ Metric.sphere (0 : TingleyCounterexampleSpace) (3 / 2) ↔
      ‖x.toProd.1‖ = 1 ∧ ‖x.toProd.2‖ ≤ 1 := by
  rw [mem_sphere_zero_iff_norm, TingleyCounterexampleSpace.norm_def]
  constructor
  · intro hmax
    have hu_le : ‖x.toProd.2‖ ≤ 1 :=
      (bcf_padicTwo_norm_le_three_halves_iff x.toProd.2).mp ((le_max_right _ _).trans hmax.le)
    rcases max_cases ((3 / 2 : ℝ) * ‖x.toProd.1‖) ‖x.toProd.2‖ with ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [h1] at hmax
      exact ⟨by linarith, hu_le⟩
    · rw [h2] at hmax
      exact False.elim (bcf_padicTwo_norm_ne_three_halves x.toProd.2 hmax)
  · rintro ⟨ha, hu⟩
    rw [ha, mul_one, max_eq_left (by linarith)]

private theorem tingleyCounterexample_mem_closedUnitBall_iff (x : TingleyCounterexampleSpace) :
    x ∈ Metric.closedBall (0 : TingleyCounterexampleSpace) 1 ↔
      ‖x.toProd.1‖ ≤ 1 / 2 ∧ ‖x.toProd.2‖ ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, TingleyCounterexampleSpace.norm_def, max_le_iff,
    padicTwo_three_halves_mul_norm_le_one_iff]

/-- Translating the first coordinate by `-1` restricts to a surjective isometry between the radius
`3 / 2` sphere and the closed unit ball of `TingleyCounterexampleSpace`. -/
noncomputable def tingleyCounterexample_sphere_three_halves_isometryEquiv_closedUnitBall :
    Metric.sphere (0 : TingleyCounterexampleSpace) (3 / 2) ≃ᵢ
      Metric.closedBall (0 : TingleyCounterexampleSpace) 1 where
  toFun s :=
    ⟨s.1 - ⟨(1, 0)⟩, by
      obtain ⟨ha, hu⟩ := (tingleyCounterexample_mem_sphere_three_halves_iff s.1).mp s.2
      rw [tingleyCounterexample_mem_closedUnitBall_iff]
      simpa using And.intro (padicTwo_norm_eq_one_iff_sub_one_le_half.mp ha) hu⟩
  invFun b :=
    ⟨b.1 + ⟨(1, 0)⟩, by
      obtain ⟨hb, hu⟩ := (tingleyCounterexample_mem_closedUnitBall_iff b.1).mp b.2
      rw [tingleyCounterexample_mem_sphere_three_halves_iff]
      have ha : ‖b.1.toProd.1 + 1‖ = 1 :=
        padicTwo_norm_eq_one_iff_sub_one_le_half.mpr (by simpa using hb)
      simpa using And.intro ha hu⟩
  left_inv s := Subtype.ext (sub_add_cancel s.1 _)
  right_inv b := Subtype.ext (add_sub_cancel_right b.1 _)
  isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun _ _ ↦ by
    simp only [sub_sub_sub_cancel_right]

private noncomputable def padicTwoIndicator (n : ℕ) : ℕ →ᵇ ℚ_[2] :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k : ℕ ↦ if k = n then (1 : ℚ_[2]) else 0) 1 fun k ↦ by
      split_ifs <;> simp

private theorem norm_padicTwoIndicator (n : ℕ) : ‖padicTwoIndicator n‖ = 1 := by
  refine le_antisymm
    ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ by
      dsimp only [padicTwoIndicator]
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      split_ifs <;> simp) ?_
  have heval : (padicTwoIndicator n) n = 1 := by simp [padicTwoIndicator]
  simpa [heval] using (padicTwoIndicator n).norm_coe_le_norm n

private noncomputable def tingleyIndicatorSpherePoint (n : ℕ) :
    Metric.sphere (0 : TingleyCounterexampleSpace) 1 :=
  ⟨⟨(0, padicTwoIndicator n)⟩, by simp [norm_padicTwoIndicator]⟩

private theorem injective_tingleyIndicatorQuotient :
    Function.Injective fun n : ℕ ↦
      (⟦tingleyIndicatorSpherePoint n⟧ :
        SphereBallQuotient TingleyCounterexampleSpace 1 one_pos) := by
  intro m n hmn
  by_contra hne
  have hlt : ‖(tingleyIndicatorSpherePoint n : TingleyCounterexampleSpace) -
      (tingleyIndicatorSpherePoint m : TingleyCounterexampleSpace)‖ < 1 :=
    (sphereBallQuotient_mk_eq_iff one_pos).mp hmn
  have hge : (1 : ℝ) ≤ ‖padicTwoIndicator n - padicTwoIndicator m‖ := by
    have heval : (padicTwoIndicator n - padicTwoIndicator m) n = 1 := by
      simp [padicTwoIndicator, Ne.symm hne]
    simpa [heval] using (padicTwoIndicator n - padicTwoIndicator m).norm_coe_le_norm n
  simp only [tingleyIndicatorSpherePoint, TingleyCounterexampleSpace.norm_def,
    TingleyCounterexampleSpace.toProd_sub] at hlt
  have hmax : ‖padicTwoIndicator n - padicTwoIndicator m‖ < 1 :=
    (le_max_right _ _).trans_lt hlt
  linarith

/-- The unit-sphere open-ball quotient `S_X(1) / ~_1` of `TingleyCounterexampleSpace` is
infinite. -/
instance instInfiniteTingleyCounterexampleSphereBallQuotient :
    Infinite (SphereBallQuotient TingleyCounterexampleSpace 1 one_pos) :=
  Infinite.of_injective _ injective_tingleyIndicatorQuotient

private noncomputable def optionEquivOfNatInjective {α : Type*} (ι : ℕ → α)
    (hι : Function.Injective ι) : Option α ≃ α := by
  classical
  let f : Option α → α
    | none => ι 0
    | some a => if h : ∃ n : ℕ, ι n = a then ι (Classical.choose h + 1) else a
  refine Equiv.ofBijective f ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · match x, y with
    | none, none => rfl
    | none, some b =>
      dsimp only [f] at hxy; split_ifs at hxy with hb
      · exact False.elim ((Nat.succ_ne_zero _).symm (hι hxy))
      · exact False.elim (hb ⟨0, hxy⟩)
    | some a, none =>
      dsimp only [f] at hxy; split_ifs at hxy with ha
      · exact False.elim (Nat.succ_ne_zero _ (hι hxy))
      · exact False.elim (ha ⟨0, hxy.symm⟩)
    | some a, some b =>
      dsimp only [f] at hxy; split_ifs at hxy with ha hb hb
      · rw [← Classical.choose_spec ha, ← Classical.choose_spec hb, Nat.succ.inj (hι hxy)]
      · exact False.elim (hb ⟨Classical.choose ha + 1, hxy⟩)
      · exact False.elim (ha ⟨Classical.choose hb + 1, hxy.symm⟩)
      · rw [hxy]
  · by_cases hy : ∃ n : ℕ, ι n = y
    · obtain ⟨n, rfl⟩ := hy
      rcases n with _ | k
      · exact ⟨none, rfl⟩
      · refine ⟨some (ι k), ?_⟩
        have hk : ∃ m : ℕ, ι m = ι k := ⟨k, rfl⟩
        dsimp only [f]; rw [dite_eq_left hk]
        exact congr_arg ι (congr_arg (· + 1) (hι (Classical.choose_spec hk)))
    · exact ⟨some y, dite_eq_right hy⟩

private noncomputable def tingleyOptionBall :
    Option (SphereBallQuotient TingleyCounterexampleSpace 1 one_pos) →
      Set TingleyCounterexampleSpace
  | none => Metric.ball (0 : TingleyCounterexampleSpace) 1
  | some q => quotientBall one_pos q

private theorem tingleyOptionBall_subset_closedUnitBall
    (o : Option (SphereBallQuotient TingleyCounterexampleSpace 1 one_pos)) :
    tingleyOptionBall o ⊆ Metric.closedBall (0 : TingleyCounterexampleSpace) 1 := by
  cases o with
  | none => exact Metric.ball_subset_closedBall
  | some q =>
    exact fun _ hx ↦ Metric.sphere_subset_closedBall (quotientBall_subset_sphere one_pos q hx)

private noncomputable def sigmaOptionBallEquivClosedUnitBall :
    (Σ o : Option (SphereBallQuotient TingleyCounterexampleSpace 1 one_pos),
      tingleyOptionBall o) ≃ Metric.closedBall (0 : TingleyCounterexampleSpace) 1 := by
  classical
  exact
    { toFun := fun p ↦ ⟨p.2.1, tingleyOptionBall_subset_closedUnitBall p.1 p.2.2⟩
      invFun := fun x ↦
        if hlt : ‖x.1‖ < 1 then
          ⟨none, ⟨x.1, by
            change x.1 ∈ Metric.ball (0 : TingleyCounterexampleSpace) 1
            rwa [Metric.mem_ball, dist_zero_right]⟩⟩
        else
          have hx1 : x.1 ∈ Metric.sphere (0 : TingleyCounterexampleSpace) 1 := by
            have hle : ‖x.1‖ ≤ 1 := by
              have hx := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at hx
            exact mem_sphere_zero_iff_norm.mpr (le_antisymm hle (not_lt.mp hlt))
          ⟨some ⟦⟨x.1, hx1⟩⟧, ⟨x.1, mem_quotientBall_self one_pos ⟨x.1, hx1⟩⟩⟩
      left_inv := fun ⟨o, ⟨y, hy⟩⟩ ↦ by
        cases o with
        | none =>
          have hlt : ‖y‖ < 1 := by
            change y ∈ Metric.ball (0 : TingleyCounterexampleSpace) 1 at hy
            rwa [Metric.mem_ball, dist_zero_right] at hy
          dsimp only; rw [dite_eq_left hlt]
        | some q =>
          obtain ⟨hs, hq⟩ := (mem_quotientBall_iff one_pos).mp hy
          have hnotlt : ¬ ‖y‖ < 1 := by rw [mem_sphere_zero_iff_norm.mp hs]; norm_num
          subst hq; dsimp only; rw [dite_eq_right hnotlt]
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        by_cases hlt : ‖x.1‖ < 1
        · rw [dite_eq_left hlt]
        · rw [dite_eq_right hlt] }

private theorem norm_sub_eq_one_of_sigmaOptionBall_fst_ne
    {p₁ p₂ : Σ o : Option (SphereBallQuotient TingleyCounterexampleSpace 1 one_pos),
      tingleyOptionBall o} (hne : p₁.1 ≠ p₂.1) :
    ‖p₂.2.1 - p₁.2.1‖ = 1 := by
  rcases p₁ with ⟨o₁, ⟨x₁, hx₁⟩⟩
  rcases p₂ with ⟨o₂, ⟨x₂, hx₂⟩⟩
  dsimp only at hne ⊢
  match o₁, o₂ with
  | none, none => exact False.elim (hne rfl)
  | none, some q₂ =>
    have hn₁ : ‖x₁‖ < 1 := by
      change x₁ ∈ Metric.ball (0 : TingleyCounterexampleSpace) 1 at hx₁
      rwa [Metric.mem_ball, dist_zero_right] at hx₁
    have hn₂ : ‖x₂‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (quotientBall_subset_sphere one_pos q₂ hx₂)
    rw [norm_sub_eq_left_of_norm_lt (hn₂ ▸ hn₁), hn₂]
  | some q₁, none =>
    have hn₁ : ‖x₁‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (quotientBall_subset_sphere one_pos q₁ hx₁)
    have hn₂ : ‖x₂‖ < 1 := by
      change x₂ ∈ Metric.ball (0 : TingleyCounterexampleSpace) 1 at hx₂
      rwa [Metric.mem_ball, dist_zero_right] at hx₂
    rw [norm_sub_eq_right_of_norm_lt (hn₁ ▸ hn₂), hn₁]
  | some q₁, some q₂ =>
    obtain ⟨hs₁, hq₁⟩ := (mem_quotientBall_iff one_pos).mp hx₁
    obtain ⟨hs₂, hq₂⟩ := (mem_quotientBall_iff one_pos).mp hx₂
    have hq_ne : (⟦⟨x₁, hs₁⟩⟧ : SphereBallQuotient TingleyCounterexampleSpace 1 one_pos) ≠
        ⟦⟨x₂, hs₂⟩⟧ := fun h ↦ hne (congr_arg some (hq₁.symm.trans (h.trans hq₂)))
    exact norm_sub_eq_of_sphereBallQuotient_ne one_pos hq_ne

private noncomputable def tingleyOptionBallToQuotientBallIso
    (o : Option (SphereBallQuotient TingleyCounterexampleSpace 1 one_pos))
    (q : SphereBallQuotient TingleyCounterexampleSpace 1 one_pos) :
    tingleyOptionBall o ≃ᵢ quotientBall one_pos q :=
  let s_q : Metric.sphere (0 : TingleyCounterexampleSpace) 1 := Quotient.out q
  have hq : Metric.ball s_q.1 1 = quotientBall one_pos q := by
    rw [← Quotient.out_eq q, quotientBall_mk]
  match o with
  | none =>
    (ballPointTranslationIsometry (Metric.mem_ball_self one_pos)
      (Metric.mem_ball_self one_pos)).trans (setCongrIsometryEquiv hq)
  | some q₀ =>
    let s_q₀ : Metric.sphere (0 : TingleyCounterexampleSpace) 1 := Quotient.out q₀
    have hq₀ : quotientBall one_pos q₀ = Metric.ball s_q₀.1 1 := by
      rw [← Quotient.out_eq q₀, quotientBall_mk]
    (setCongrIsometryEquiv hq₀).trans <|
      (ballPointTranslationIsometry (Metric.mem_ball_self one_pos)
        (Metric.mem_ball_self one_pos)).trans (setCongrIsometryEquiv hq)

private theorem apply_tingleyOptionBall_eq
    (e : Option (SphereBallQuotient TingleyCounterexampleSpace 1 one_pos) ≃
      SphereBallQuotient TingleyCounterexampleSpace 1 one_pos)
    {o₁ o₂ : Option (SphereBallQuotient TingleyCounterexampleSpace 1 one_pos)} (h : o₁ = o₂)
    {z : TingleyCounterexampleSpace} (hz₁ : z ∈ tingleyOptionBall o₁)
    (hz₂ : z ∈ tingleyOptionBall o₂) :
    (tingleyOptionBallToQuotientBallIso o₁ (e o₁) ⟨z, hz₁⟩ : TingleyCounterexampleSpace) =
      (tingleyOptionBallToQuotientBallIso o₂ (e o₂) ⟨z, hz₂⟩ : TingleyCounterexampleSpace) := by
  subst h; rfl

/-- Partitioning `B_X[0, 1]` into `B_X(0, 1)` together with the infinitely many radius-`1` open
balls of `S_X(1)` produces a surjective isometry `B_X[0, 1] ≃ᵢ S_X(1)` on
`TingleyCounterexampleSpace`. -/
noncomputable def tingleyCounterexample_closedUnitBall_isometryEquiv_unitSphere :
    Metric.closedBall (0 : TingleyCounterexampleSpace) 1 ≃ᵢ
      Metric.sphere (0 : TingleyCounterexampleSpace) 1 :=
  let e := optionEquivOfNatInjective _ injective_tingleyIndicatorQuotient
  let φ := fun o ↦ tingleyOptionBallToQuotientBallIso o (e o)
  { toEquiv :=
      sigmaOptionBallEquivClosedUnitBall.symm.trans <|
        (Equiv.sigmaCongr e fun o ↦ (φ o).toEquiv).trans (sigmaQuotientBallEquivSphere one_pos)
    isometry_toFun := by
      rw [isometry_subtype_iff_norm_sub]
      intro x y
      let p₁ := sigmaOptionBallEquivClosedUnitBall.symm x
      let p₂ := sigmaOptionBallEquivClosedUnitBall.symm y
      have hp₁ : p₁.2.1 = x.1 :=
        congr_arg Subtype.val (sigmaOptionBallEquivClosedUnitBall.apply_symm_apply x)
      have hp₂ : p₂.2.1 = y.1 :=
        congr_arg Subtype.val (sigmaOptionBallEquivClosedUnitBall.apply_symm_apply y)
      change ‖(sigmaQuotientBallEquivSphere one_pos ⟨e p₂.1, φ p₂.1 p₂.2⟩ :
            TingleyCounterexampleSpace) -
          (sigmaQuotientBallEquivSphere one_pos ⟨e p₁.1, φ p₁.1 p₁.2⟩ :
            TingleyCounterexampleSpace)‖ = ‖y.1 - x.1‖
      by_cases ho : p₁.1 = p₂.1
      · have hy_mem : p₂.2.1 ∈ tingleyOptionBall p₁.1 := by rw [ho]; exact p₂.2.2
        rw [sigmaQuotientBallEquivSphere_apply_coe, sigmaQuotientBallEquivSphere_apply_coe,
          apply_tingleyOptionBall_eq e ho.symm p₂.2.2 hy_mem,
          isometry_subtype_iff_norm_sub.mp (φ p₁.1).isometry p₁.2 ⟨p₂.2.1, hy_mem⟩, hp₁, hp₂]
      · have hcls : ∀ p : Σ o, tingleyOptionBall o,
            (⟦sigmaQuotientBallEquivSphere one_pos ⟨e p.1, φ p.1 p.2⟩⟧ :
              SphereBallQuotient TingleyCounterexampleSpace 1 one_pos) = e p.1 := fun p ↦ by
          obtain ⟨hs_mem, hq_eq⟩ := (mem_quotientBall_iff one_pos).mp (φ p.1 p.2).2
          have hsub : sigmaQuotientBallEquivSphere one_pos ⟨e p.1, φ p.1 p.2⟩ =
              ⟨(φ p.1 p.2 : TingleyCounterexampleSpace), hs_mem⟩ :=
            Subtype.ext (sigmaQuotientBallEquivSphere_apply_coe one_pos _)
          rw [hsub]
          exact hq_eq
        have hne_img :
            (⟦sigmaQuotientBallEquivSphere one_pos ⟨e p₁.1, φ p₁.1 p₁.2⟩⟧ :
              SphereBallQuotient TingleyCounterexampleSpace 1 one_pos) ≠
            ⟦sigmaQuotientBallEquivSphere one_pos ⟨e p₂.1, φ p₂.1 p₂.2⟩⟧ := by
          rw [hcls p₁, hcls p₂]
          exact e.injective.ne ho
        rw [norm_sub_eq_of_sphereBallQuotient_ne one_pos hne_img, ← hp₁, ← hp₂,
          norm_sub_eq_one_of_sigmaOptionBall_fst_ne ho] }

/-- Surjective sphere isometry `S_X(3 / 2) ≃ᵢ S_X(1)` between spheres of distinct positive radii
on the complete `ℚ_[2]`-Banach space `TingleyCounterexampleSpace`. -/
noncomputable def tingleyCounterexample_sphere_three_halves_isometryEquiv_unitSphere :
    Metric.sphere (0 : TingleyCounterexampleSpace) (3 / 2) ≃ᵢ
      Metric.sphere (0 : TingleyCounterexampleSpace) 1 :=
  tingleyCounterexample_sphere_three_halves_isometryEquiv_closedUnitBall.trans
    tingleyCounterexample_closedUnitBall_isometryEquiv_unitSphere

/-- Counterexample to unequal-radius Tingley extension over a nontrivially valued ultrametric field:
on the complete ultrametric `ℚ_[2]`-Banach space `X = TingleyCounterexampleSpace`, the spheres of
positive radii `r = 3 / 2` and `r' = 1` are both nonempty and surjectively isometric via `τ`, yet
`1 ≠ 3 / 2` and `τ` admits no global isometric extension `X ≃ᵢ X`. -/
theorem tingley_unequal_radius_counterexample :
    (0 : ℝ) < 3 / 2 ∧
    (0 : ℝ) < 1 ∧
    (Metric.sphere (0 : TingleyCounterexampleSpace) (3 / 2)).Nonempty ∧
    (Metric.sphere (0 : TingleyCounterexampleSpace) 1).Nonempty ∧
    ∃ τ : Metric.sphere (0 : TingleyCounterexampleSpace) (3 / 2) ≃ᵢ
        Metric.sphere (0 : TingleyCounterexampleSpace) 1,
      (1 : ℝ) ≠ 3 / 2 ∧
      ¬ ∃ f : TingleyCounterexampleSpace ≃ᵢ TingleyCounterexampleSpace,
        ∀ s : Metric.sphere (0 : TingleyCounterexampleSpace) (3 / 2),
          f (s : TingleyCounterexampleSpace) = (τ s : TingleyCounterexampleSpace) := by
  let s₀ : Metric.sphere (0 : TingleyCounterexampleSpace) (3 / 2) :=
    ⟨⟨(1, 0)⟩, by simp; norm_num⟩
  let τ := tingleyCounterexample_sphere_three_halves_isometryEquiv_unitSphere
  refine ⟨by norm_num, one_pos, ⟨s₀.1, s₀.2⟩,
    ⟨(tingleyIndicatorSpherePoint 0).1, (tingleyIndicatorSpherePoint 0).2⟩, τ, by norm_num, ?_⟩
  rintro ⟨f, hf⟩
  let z : TingleyCounterexampleSpace := f.symm 0
  have hfz : f z = 0 := f.apply_symm_apply 0
  have hdist : ‖z - s₀.1‖ = 1 := by
    rw [← isometry_iff_norm_sub.mp f.isometry s₀.1 z, hfz, hf s₀, zero_sub, norm_neg]
    exact mem_sphere_zero_iff_norm.mp (τ s₀).2
  have hz_mem : z ∈ Metric.sphere (0 : TingleyCounterexampleSpace) (3 / 2) := by
    have hs₀ : ‖s₀.1‖ = 3 / 2 := mem_sphere_zero_iff_norm.mp s₀.2
    rw [mem_sphere_zero_iff_norm, ← add_sub_cancel s₀.1 z,
      norm_add_eq_left_of_norm_lt (by linarith), hs₀]
  have h01 : ‖(0 : TingleyCounterexampleSpace)‖ = 1 := by
    rw [← hfz, hf ⟨z, hz_mem⟩]
    exact mem_sphere_zero_iff_norm.mp (τ ⟨z, hz_mem⟩).2
  rw [norm_zero] at h01
  norm_num at h01

/-! ### Section 3.2: Trivial-valuation counterexamples on $(\mathbb{Z}/2\mathbb{Z})^2$ -/

/-- Scoped `NormedField` instance on `ZMod 2` induced by the trivial ultrametric absolute value. -/
noncomputable scoped instance instTingleyNormedFieldZModTwo : NormedField (ZMod 2) :=
  trivialUltrametricNormedField (ZMod 2)

/-- Scoped `IsUltrametricDist` instance on `ZMod 2` for its trivial ultrametric norm. -/
scoped instance instTingleyIsUltrametricDistZModTwo : IsUltrametricDist (ZMod 2) :=
  isUltrametricDist_trivialUltrametricNormedField (ZMod 2)

private theorem zmodTwo_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Two-dimensional vector space `(ℤ / 2ℤ)²` equipped with the weighted ultrametric norm
`‖(a, b)‖ = max ‖a‖ (2 * ‖b‖)` over trivially valued `ℤ / 2ℤ`. -/
@[ext]
structure TingleyZModTwoSpace12 where
  /-- Underlying coordinate pair in `ZMod 2 × ZMod 2`. -/
  toProd : ZMod 2 × ZMod 2
  deriving DecidableEq

/-- Two-dimensional vector space `(ℤ / 2ℤ)²` equipped with the weighted ultrametric norm
`‖(a, b)‖ = max ‖a‖ (3 * ‖b‖)` over trivially valued `ℤ / 2ℤ`. -/
@[ext]
structure TingleyZModTwoSpace13 where
  /-- Underlying coordinate pair in `ZMod 2 × ZMod 2`. -/
  toProd : ZMod 2 × ZMod 2
  deriving DecidableEq

/-- Two-dimensional vector space `(ℤ / 2ℤ)²` equipped with the weighted ultrametric norm
`‖(a, b)‖ = max (2 * ‖a‖) (3 * ‖b‖)` over trivially valued `ℤ / 2ℤ`. -/
@[ext]
structure TingleyZModTwoSpace23 where
  /-- Underlying coordinate pair in `ZMod 2 × ZMod 2`. -/
  toProd : ZMod 2 × ZMod 2
  deriving DecidableEq

/-- `NormedAddCommGroup` instance on `TingleyZModTwoSpace12`. -/
noncomputable instance instNormedAddCommGroupTingleyZModTwoSpace12 :
    NormedAddCommGroup TingleyZModTwoSpace12 :=
  weightedProdNormedAddCommGroup TingleyZModTwoSpace12.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) one_pos two_pos

/-- `NormedAddCommGroup` instance on `TingleyZModTwoSpace13`. -/
noncomputable instance instNormedAddCommGroupTingleyZModTwoSpace13 :
    NormedAddCommGroup TingleyZModTwoSpace13 :=
  weightedProdNormedAddCommGroup TingleyZModTwoSpace13.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) one_pos (by norm_num : (0 : ℝ) < 3)

/-- `NormedAddCommGroup` instance on `TingleyZModTwoSpace23`. -/
noncomputable instance instNormedAddCommGroupTingleyZModTwoSpace23 :
    NormedAddCommGroup TingleyZModTwoSpace23 :=
  weightedProdNormedAddCommGroup TingleyZModTwoSpace23.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) two_pos (by norm_num : (0 : ℝ) < 3)

/-- `IsUltrametricDist` instance on `TingleyZModTwoSpace12`. -/
instance : IsUltrametricDist TingleyZModTwoSpace12 :=
  weightedProdIsUltrametricDist TingleyZModTwoSpace12.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) one_pos two_pos

/-- `IsUltrametricDist` instance on `TingleyZModTwoSpace13`. -/
instance : IsUltrametricDist TingleyZModTwoSpace13 :=
  weightedProdIsUltrametricDist TingleyZModTwoSpace13.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) one_pos (by norm_num : (0 : ℝ) < 3)

/-- `IsUltrametricDist` instance on `TingleyZModTwoSpace23`. -/
instance : IsUltrametricDist TingleyZModTwoSpace23 :=
  weightedProdIsUltrametricDist TingleyZModTwoSpace23.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) two_pos (by norm_num : (0 : ℝ) < 3)

/-- `NormedSpace (ZMod 2)` instance on `TingleyZModTwoSpace12`. -/
noncomputable instance : NormedSpace (ZMod 2) TingleyZModTwoSpace12 :=
  weightedProdNormedSpace TingleyZModTwoSpace12.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) one_pos two_pos

/-- `NormedSpace (ZMod 2)` instance on `TingleyZModTwoSpace13`. -/
noncomputable instance : NormedSpace (ZMod 2) TingleyZModTwoSpace13 :=
  weightedProdNormedSpace TingleyZModTwoSpace13.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) one_pos (by norm_num : (0 : ℝ) < 3)

/-- `NormedSpace (ZMod 2)` instance on `TingleyZModTwoSpace23`. -/
noncomputable instance : NormedSpace (ZMod 2) TingleyZModTwoSpace23 :=
  weightedProdNormedSpace TingleyZModTwoSpace23.toProd (⟨·⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) two_pos (by norm_num : (0 : ℝ) < 3)

/-- Norm formula `‖x‖ = max ‖x.toProd.1‖ (2 * ‖x.toProd.2‖)` on `TingleyZModTwoSpace12`. -/
theorem TingleyZModTwoSpace12.norm_def (x : TingleyZModTwoSpace12) :
    ‖x‖ = max ‖x.toProd.1‖ (2 * ‖x.toProd.2‖) := by
  change max (1 * ‖x.toProd.1‖) (2 * ‖x.toProd.2‖) = _
  rw [one_mul]

/-- Simp lemma for the norm of a constructed element of `TingleyZModTwoSpace12`. -/
@[simp]
theorem TingleyZModTwoSpace12.norm_mk (p : ZMod 2 × ZMod 2) :
    ‖(⟨p⟩ : TingleyZModTwoSpace12)‖ = max ‖p.1‖ (2 * ‖p.2‖) :=
  TingleyZModTwoSpace12.norm_def ⟨p⟩

/-- Norm formula `‖x‖ = max ‖x.toProd.1‖ (3 * ‖x.toProd.2‖)` on `TingleyZModTwoSpace13`. -/
theorem TingleyZModTwoSpace13.norm_def (x : TingleyZModTwoSpace13) :
    ‖x‖ = max ‖x.toProd.1‖ (3 * ‖x.toProd.2‖) := by
  change max (1 * ‖x.toProd.1‖) (3 * ‖x.toProd.2‖) = _
  rw [one_mul]

/-- Simp lemma for the norm of a constructed element of `TingleyZModTwoSpace13`. -/
@[simp]
theorem TingleyZModTwoSpace13.norm_mk (p : ZMod 2 × ZMod 2) :
    ‖(⟨p⟩ : TingleyZModTwoSpace13)‖ = max ‖p.1‖ (3 * ‖p.2‖) :=
  TingleyZModTwoSpace13.norm_def ⟨p⟩

/-- Norm formula `‖x‖ = max (2 * ‖x.toProd.1‖) (3 * ‖x.toProd.2‖)` on `TingleyZModTwoSpace23`. -/
theorem TingleyZModTwoSpace23.norm_def (x : TingleyZModTwoSpace23) :
    ‖x‖ = max (2 * ‖x.toProd.1‖) (3 * ‖x.toProd.2‖) := by rfl

/-- Simp lemma for the norm of a constructed element of `TingleyZModTwoSpace23`. -/
@[simp]
theorem TingleyZModTwoSpace23.norm_mk (p : ZMod 2 × ZMod 2) :
    ‖(⟨p⟩ : TingleyZModTwoSpace23)‖ = max (2 * ‖p.1‖) (3 * ‖p.2‖) :=
  TingleyZModTwoSpace23.norm_def ⟨p⟩

/-- The unit sphere of `TingleyZModTwoSpace12` is the singleton `{⟨(1, 0)⟩}`. -/
theorem tingleyZModTwo_unitSphere12_eq_singleton :
    Metric.sphere (0 : TingleyZModTwoSpace12) 1 = {⟨(1, 0)⟩} := by
  ext ⟨⟨a, b⟩⟩
  rw [mem_sphere_zero_iff_norm, Set.mem_singleton_iff, TingleyZModTwoSpace12.ext_iff]
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;> simp

/-- The unit sphere of `TingleyZModTwoSpace13` is the singleton `{⟨(1, 0)⟩}`. -/
theorem tingleyZModTwo_unitSphere13_eq_singleton :
    Metric.sphere (0 : TingleyZModTwoSpace13) 1 = {⟨(1, 0)⟩} := by
  ext ⟨⟨a, b⟩⟩
  rw [mem_sphere_zero_iff_norm, Set.mem_singleton_iff, TingleyZModTwoSpace13.ext_iff]
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;> simp

/-- The radius-`2` sphere of `TingleyZModTwoSpace23` is the singleton `{⟨(1, 0)⟩}`. -/
theorem tingleyZModTwo_sphereTwo23_eq_singleton :
    Metric.sphere (0 : TingleyZModTwoSpace23) 2 = {⟨(1, 0)⟩} := by
  ext ⟨⟨a, b⟩⟩
  rw [mem_sphere_zero_iff_norm, Set.mem_singleton_iff, TingleyZModTwoSpace23.ext_iff]
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;> simp
  norm_num

private theorem norm_tingleyZModTwoSpace12_le_two (x : TingleyZModTwoSpace12) : ‖x‖ ≤ 2 := by
  rcases x with ⟨⟨a, b⟩⟩
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;> simp

private def singletonSetIsometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {A : Set X} {B : Set Y} {x₀ : X} {y₀ : Y} (hA : A = {x₀}) (hB : B = {y₀}) : A ≃ᵢ B where
  toFun _ := ⟨y₀, hB ▸ Set.mem_singleton y₀⟩
  invFun _ := ⟨x₀, hA ▸ Set.mem_singleton x₀⟩
  left_inv a := Subtype.ext ((Set.mem_singleton_iff.mp (hA ▸ a.2)).symm)
  right_inv b := Subtype.ext ((Set.mem_singleton_iff.mp (hB ▸ b.2)).symm)
  isometry_toFun a₁ a₂ := by
    have ha₁ : a₁.1 = x₀ := Set.mem_singleton_iff.mp (hA ▸ a₁.2)
    have ha₂ : a₂.1 = x₀ := Set.mem_singleton_iff.mp (hA ▸ a₂.2)
    have hsub : a₁ = a₂ := Subtype.ext (ha₁.trans ha₂.symm)
    subst hsub; simp

/-- First trivial-valuation pathology on `(ℤ / 2ℤ)²`: with `‖(a, b)‖_X = max ‖a‖ (2 * ‖b‖)` and
`‖(a, b)‖_Y = max ‖a‖ (3 * ‖b‖)`, both unit spheres equal `{(1, 0)}` and are surjectively
isometric via `τ`, yet no surjective global isometry `X ≃ᵢ Y` exists (in particular `τ` does not
extend). -/
theorem tingleyZModTwo_equal_radius_no_extension :
    Metric.sphere (0 : TingleyZModTwoSpace12) 1 = {⟨(1, 0)⟩} ∧
    Metric.sphere (0 : TingleyZModTwoSpace13) 1 = {⟨(1, 0)⟩} ∧
    (¬ ∃ _ : TingleyZModTwoSpace12 ≃ᵢ TingleyZModTwoSpace13, True) ∧
    ∃ τ : Metric.sphere (0 : TingleyZModTwoSpace12) 1 ≃ᵢ
        Metric.sphere (0 : TingleyZModTwoSpace13) 1,
      (τ ⟨⟨(1, 0)⟩, by rw [tingleyZModTwo_unitSphere12_eq_singleton]; rfl⟩ :
          TingleyZModTwoSpace13) = ⟨(1, 0)⟩ ∧
      ¬ ∃ f : TingleyZModTwoSpace12 ≃ᵢ TingleyZModTwoSpace13,
        ∀ s : Metric.sphere (0 : TingleyZModTwoSpace12) 1,
          f (s : TingleyZModTwoSpace12) = (τ s : TingleyZModTwoSpace13) := by
  have hno_iso : ¬ ∃ _ : TingleyZModTwoSpace12 ≃ᵢ TingleyZModTwoSpace13, True := by
    rintro ⟨f, -⟩
    let y : TingleyZModTwoSpace13 := ⟨(0, 1)⟩
    have hy : ‖y - 0‖ = 3 := by
      rw [sub_zero]
      simp [y]
    have hpreserve : ‖f.symm y - f.symm 0‖ = 3 := by
      rw [isometry_iff_norm_sub.mp f.symm.isometry 0 y, hy]
    have hle : ‖f.symm y - f.symm 0‖ ≤ 2 := norm_tingleyZModTwoSpace12_le_two _
    linarith
  let τ := singletonSetIsometryEquiv tingleyZModTwo_unitSphere12_eq_singleton
    tingleyZModTwo_unitSphere13_eq_singleton
  exact ⟨tingleyZModTwo_unitSphere12_eq_singleton, tingleyZModTwo_unitSphere13_eq_singleton,
    hno_iso, τ, rfl, fun ⟨f, _⟩ ↦ hno_iso ⟨f, trivial⟩⟩

/-- Second trivial-valuation pathology on `(ℤ / 2ℤ)²`: with `‖(a, b)‖_X = max ‖a‖ (2 * ‖b‖)` and
`‖(a, b)‖_Y = max (2 * ‖a‖) (3 * ‖b‖)`, the unit sphere `S_X(1)` and the radius-`2` sphere `S_Y(2)`
are both the singleton `{(1, 0)}`, hence surjectively isometric via `τ` with `2 ≠ 1` and no global
isometric extension. -/
theorem tingleyZModTwo_unequal_radius_no_extension :
    Metric.sphere (0 : TingleyZModTwoSpace12) 1 = {⟨(1, 0)⟩} ∧
    Metric.sphere (0 : TingleyZModTwoSpace23) 2 = {⟨(1, 0)⟩} ∧
    (2 : ℝ) ≠ 1 ∧
    (¬ ∃ _ : TingleyZModTwoSpace12 ≃ᵢ TingleyZModTwoSpace23, True) ∧
    ∃ τ : Metric.sphere (0 : TingleyZModTwoSpace12) 1 ≃ᵢ
        Metric.sphere (0 : TingleyZModTwoSpace23) 2,
      (τ ⟨⟨(1, 0)⟩, by rw [tingleyZModTwo_unitSphere12_eq_singleton]; rfl⟩ :
          TingleyZModTwoSpace23) = ⟨(1, 0)⟩ ∧
      ¬ ∃ f : TingleyZModTwoSpace12 ≃ᵢ TingleyZModTwoSpace23,
        ∀ s : Metric.sphere (0 : TingleyZModTwoSpace12) 1,
          f (s : TingleyZModTwoSpace12) = (τ s : TingleyZModTwoSpace23) := by
  have hno_iso : ¬ ∃ _ : TingleyZModTwoSpace12 ≃ᵢ TingleyZModTwoSpace23, True := by
    rintro ⟨f, -⟩
    let y : TingleyZModTwoSpace23 := ⟨(0, 1)⟩
    have hy : ‖y - 0‖ = 3 := by
      rw [sub_zero]
      simp [y]
    have hpreserve : ‖f.symm y - f.symm 0‖ = 3 := by
      rw [isometry_iff_norm_sub.mp f.symm.isometry 0 y, hy]
    have hle : ‖f.symm y - f.symm 0‖ ≤ 2 := norm_tingleyZModTwoSpace12_le_two _
    linarith
  let τ := singletonSetIsometryEquiv tingleyZModTwo_unitSphere12_eq_singleton
    tingleyZModTwo_sphereTwo23_eq_singleton
  exact ⟨tingleyZModTwo_unitSphere12_eq_singleton, tingleyZModTwo_sphereTwo23_eq_singleton,
    by norm_num, hno_iso, τ, rfl, fun ⟨f, _⟩ ↦ hno_iso ⟨f, trivial⟩⟩

end Papers.arxiv_2108_00812
