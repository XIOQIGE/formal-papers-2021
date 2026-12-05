module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Zhu, "On the Polyhedrality of the
   Chvatal-Gomory Closure", arXiv:2106.00295v1, https://arxiv.org/abs/2106.00295. Original paper
   copyright (c) 2021 Haoran Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2106_00295.CuttingPlaneClosure

import Mathlib.NumberTheory.Real.Irrational

/-!
# Empty-Relaxation Counterexample for Closed-Cone Chvátal–Gomory Membership

Constructs the four-dimensional lifted round ice-cream cone
`iceCreamHalf ⊆ EuclideanSpace ℝ (Fin 4)` and proves that although finitely many Chvátal–Gomory
cuts yield an empty relaxation inside `iceCreamHalf`, there exists a vector in
`closedConeHull (cgCutSet iceCreamHalf)` outside `PointedCone.hull ℝ Λ` for every finite
`Λ ⊆ cgCutSet iceCreamHalf`. Formalized in Lean with standard axioms for `arXiv:2106.00295v1`.

## Main declarations

- `iceCreamHalf`, `isClosed_iceCreamHalf`, `convex_iceCreamHalf`, `nonempty_iceCreamHalf`: the
  closed convex set `{(x₀, x₁, x₂, 1/2) | 0 ≤ x₂, x₀² + x₁² ≤ x₂²}`.
- `iInter_cgHalfspace_iceCreamHalf_eq_empty`: the two integer normals `![0, 0, 0, 1]` and
  `![0, 0, 0, -1]` yield `(⋂ f ∈ {![0, 0, 0, 1], ![0, 0, 0, -1]}, cgHalfspace iceCreamHalf f) = ∅`.
- `not_exists_finset_cgCutSet_hull_iceCreamHalf`: `liftCut (WithLp.toLp 2 ![1, √2, -√3, 0]) 0`
  belongs to `closedConeHull (cgCutSet iceCreamHalf)` yet lies outside `PointedCone.hull ℝ Λ` for
  every finite subset `Λ ⊆ cgCutSet iceCreamHalf`.

## Source correspondence

Corresponds to `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`),
Section 3 (``, lines 495–520).

## Formalization Notes

In `arXiv:2106.00295v1` (``, lines 495–509), applying
affine Farkas duality on `P = ⋂ f ∈ F, cgHalfspace K f` requires `P.Nonempty`; `iceCreamHalf`
exhibits the failure of the conclusion when `P = ∅`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2106_00295

/-- Lifted four-dimensional round ice-cream cone
`{(x₀, x₁, x₂, 1/2) | 0 ≤ x₂, x₀² + x₁² ≤ x₂²}`. -/
def iceCreamHalf : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | 0 ≤ x.ofLp 2 ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ x.ofLp 2 ^ 2 ∧ x.ofLp 3 = 1 / 2}

/-- Definitional unfolding of `iceCreamHalf`. -/
lemma iceCreamHalf_def :
    iceCreamHalf =
      {x | 0 ≤ x.ofLp 2 ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ x.ofLp 2 ^ 2 ∧ x.ofLp 3 = 1 / 2} := by
  rfl

/-- Coordinate membership characterization for `iceCreamHalf`. -/
@[simp, grind =] lemma mem_iceCreamHalf_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ iceCreamHalf ↔
      0 ≤ x.ofLp 2 ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ x.ofLp 2 ^ 2 ∧ x.ofLp 3 = 1 / 2 := by
  rfl

/-- `iceCreamHalf` is closed in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isClosed_iceCreamHalf : IsClosed iceCreamHalf := by
  have hc (i : Fin 4) : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  exact (isClosed_le continuous_const (hc 2)).inter
    ((isClosed_le (((hc 0).pow 2).add ((hc 1).pow 2)) ((hc 2).pow 2)).inter
      (isClosed_eq (hc 3) continuous_const))

/-- `iceCreamHalf` is convex. -/
theorem convex_iceCreamHalf : Convex ℝ iceCreamHalf := by
  rintro x ⟨hx2, hxsq, hx3⟩ y ⟨hy2, hysq, hy3⟩ a b ha hb hab
  simp only [mem_iceCreamHalf_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by positivity, ?_, by rw [hx3, hy3]; linarith⟩
  have hcs : (x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1) ^ 2 ≤ (x.ofLp 2 * y.ofLp 2) ^ 2 := by
    have hdiff : (x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  have hprod_le : x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 ≤ x.ofLp 2 * y.ofLp 2 :=
    le_of_sq_le_sq hcs (mul_nonneg hx2 hy2)
  have hid : (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 + (a * x.ofLp 1 + b * y.ofLp 1) ^ 2 =
      a ^ 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) + b ^ 2 * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) +
        2 * a * b * (x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1) := by ring
  have h1 : a ^ 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ a ^ 2 * x.ofLp 2 ^ 2 :=
    mul_le_mul_of_nonneg_left hxsq (sq_nonneg a)
  have h2 : b ^ 2 * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) ≤ b ^ 2 * y.ofLp 2 ^ 2 :=
    mul_le_mul_of_nonneg_left hysq (sq_nonneg b)
  have h3 : 2 * a * b * (x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1) ≤
      2 * a * b * (x.ofLp 2 * y.ofLp 2) :=
    mul_le_mul_of_nonneg_left hprod_le (by positivity)
  linarith

private lemma base_mem_iceCreamHalf : WithLp.toLp 2 ![0, 0, 0, 1 / 2] ∈ iceCreamHalf := by
  simp [iceCreamHalf]

/-- `iceCreamHalf` is nonempty. -/
theorem nonempty_iceCreamHalf : iceCreamHalf.Nonempty := ⟨_, base_mem_iceCreamHalf⟩

private lemma inner_intVec_fin4 (c : Fin 4 → ℤ) (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪intVec c, x⟫_ℝ =
      (c 0 : ℝ) * x.ofLp 0 + (c 1 : ℝ) * x.ofLp 1 +
        (c 2 : ℝ) * x.ofLp 2 + (c 3 : ℝ) * x.ofLp 3 := by
  rw [inner_intVec_left, Fin.sum_univ_four]

/-- On `iceCreamHalf`, the two integer normals `![0, 0, 0, 1]` and `![0, 0, 0, -1]` yield an
empty Chvátal–Gomory relaxation `⋂ f ∈ {![0, 0, 0, 1], ![0, 0, 0, -1]}, cgHalfspace ... ⊆ K`. -/
theorem iInter_cgHalfspace_iceCreamHalf_eq_empty :
    (⋂ f ∈ ({![0, 0, 0, 1], ![0, 0, 0, -1]} : Finset (Fin 4 → ℤ)),
      cgHalfspace iceCreamHalf f) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hsup_pos : supportFun iceCreamHalf (intVec ![0, 0, 0, 1]) = ((1 / 2 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine supportFun_le_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [inner_intVec_fin4]; simp [hy.2.2]
    · have hinner : ⟪intVec ![0, 0, 0, 1], WithLp.toLp 2 ![0, 0, 0, (1 / 2 : ℝ)]⟫_ℝ = 1 / 2 := by
        rw [inner_intVec_fin4]; simp
      rw [← hinner]
      exact le_supportFun base_mem_iceCreamHalf
  have hsup_neg : supportFun iceCreamHalf (intVec ![0, 0, 0, -1]) = ((-1 / 2 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine supportFun_le_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [inner_intVec_fin4]; simp [hy.2.2]; norm_num
    · have hinner :
          ⟪intVec ![0, 0, 0, -1], WithLp.toLp 2 ![0, 0, 0, (1 / 2 : ℝ)]⟫_ℝ = -1 / 2 := by
        rw [inner_intVec_fin4]; simp; norm_num
      rw [← hinner]
      exact le_supportFun base_mem_iceCreamHalf
  have hx1 := Set.mem_iInter₂.mp hx ![0, 0, 0, 1] (by simp)
  have hx2 := Set.mem_iInter₂.mp hx ![0, 0, 0, -1] (by simp)
  rw [cgHalfspace_def, Set.mem_ofPred_eq, hsup_pos, erealFloor_coe] at hx1
  rw [cgHalfspace_def, Set.mem_ofPred_eq, hsup_neg, erealFloor_coe] at hx2
  have hf1 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf2 : ⌊(-1 / 2 : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hf1, Int.cast_zero, EReal.coe_le_coe_iff, inner_intVec_fin4] at hx1
  rw [hf2, Int.cast_neg, Int.cast_one, EReal.coe_le_coe_iff, inner_intVec_fin4] at hx2
  simp only [Fin.isValue, Matrix.cons_val_zero, Int.cast_zero, zero_mul, Matrix.cons_val_one,
    Matrix.cons_val, zero_add, Int.cast_one, one_mul, Int.cast_neg] at hx1 hx2
  linarith

private lemma supportFun_iceCreamHalf_triple {p q r : ℤ} (hr : 0 ≤ r)
    (hsq : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ (r : ℝ) ^ 2) :
    supportFun iceCreamHalf (intVec ![p, q, -r, 0]) = (0 : EReal) := by
  refine le_antisymm ?_ ?_
  · refine supportFun_le_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [inner_intVec_fin4]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_neg, Int.cast_zero, zero_mul, add_zero]
    have hcs : ((p : ℝ) * x.ofLp 0 + (q : ℝ) * x.ofLp 1) ^ 2 ≤ ((r : ℝ) * x.ofLp 2) ^ 2 := by
      have h1 : ((p : ℝ) * x.ofLp 0 + (q : ℝ) * x.ofLp 1) ^ 2 ≤
          ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
        nlinarith [sq_nonneg ((p : ℝ) * x.ofLp 1 - (q : ℝ) * x.ofLp 0)]
      have h2 : ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤
          (r : ℝ) ^ 2 * x.ofLp 2 ^ 2 :=
        mul_le_mul hsq hx.2.1 (by positivity) (sq_nonneg _)
      nlinarith
    have hle := le_of_sq_le_sq hcs (mul_nonneg (by exact_mod_cast hr) hx.1)
    linarith
  · have hinner :
        ⟪intVec ![p, q, -r, 0], WithLp.toLp 2 ![0, 0, 0, (1 / 2 : ℝ)]⟫_ℝ = 0 := by
      rw [inner_intVec_fin4]; simp
    rw [← EReal.coe_zero, ← hinner]
    exact le_supportFun (c := intVec ![p, q, -r, 0]) base_mem_iceCreamHalf

private lemma notMem_hull_iceCreamHalf_aux :
    let v_star : EuclideanSpace ℝ (Fin 5) :=
      liftCut (WithLp.toLp 2 ![1, Real.sqrt 2, -Real.sqrt 3, 0]) 0
    ∀ Λ : Finset (EuclideanSpace ℝ (Fin 5)),
      (Λ : Set (EuclideanSpace ℝ (Fin 5))) ⊆ cgCutSet iceCreamHalf →
      v_star ∉ PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin 5))) := by
  intro v_star Λ hΛ_sub hv_mem
  let d_star : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, Real.sqrt 2, Real.sqrt 3, 0]
  have hd_mem : ∀ t : ℝ, 0 ≤ t →
      WithLp.toLp 2 ![t, t * Real.sqrt 2, t * Real.sqrt 3, 1 / 2] ∈ iceCreamHalf := fun t ht ↦ by
    rw [mem_iceCreamHalf_iff]
    refine ⟨mul_nonneg ht (Real.sqrt_nonneg _), ?_, by simp⟩
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hv_inner : ⟪cutNormal v_star, d_star⟫_ℝ = 0 := by
    rw [cutNormal_liftCut, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial, mul_zero, add_zero, d_star]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : Real.sqrt 3 * (-Real.sqrt 3) = -3 := by
      rw [mul_neg, Real.mul_self_sqrt (by norm_num)]
    linarith
  have hw_nonpos : ∀ w ∈ cgCutSet iceCreamHalf, ⟪cutNormal w, d_star⟫_ℝ ≤ 0 := by
    rintro w (rfl | ⟨c, b, hcK, rfl⟩)
    · simp [trivialCut_def]
    · rw [cutNormal_liftCut]
      by_contra hpos; push Not at hpos
      let t : ℝ := max 0 ((b - (c 3 : ℝ) / 2 + 1) / ⟪intVec c, d_star⟫_ℝ)
      have ht_nn : 0 ≤ t := le_max_left _ _
      have ht_ge : (b - (c 3 : ℝ) / 2 + 1) / ⟪intVec c, d_star⟫_ℝ ≤ t := le_max_right _ _
      have hle := EReal.coe_le_coe_iff.mp
        ((le_supportFun (c := intVec c) (hd_mem t ht_nn)).trans_eq hcK)
      rw [inner_intVec_fin4] at hle
      have hds : ⟪intVec c, d_star⟫_ℝ =
          (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 + (c 2 : ℝ) * Real.sqrt 3 := by
        rw [inner_intVec_fin4]; simp [d_star]
      have hmul : b - (c 3 : ℝ) / 2 + 1 ≤ t * ⟪intVec c, d_star⟫_ℝ := (div_le_iff₀ hpos).mp ht_ge
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
      nlinarith
  have hw_zero_imp : ∀ w ∈ cgCutSet iceCreamHalf,
      ⟪cutNormal w, d_star⟫_ℝ = 0 → (cutNormal w).ofLp 0 = 0 := by
    rintro w (rfl | ⟨c, b, hcK, rfl⟩) hzero
    · simp [trivialCut_def]
    · rw [cutNormal_liftCut] at hzero ⊢
      let s : ℝ := Real.sqrt ((c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2)
      let d_c : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![c 0, c 1, s, 0]
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
      have hdc_mem : ∀ t : ℝ, 0 ≤ t →
          WithLp.toLp 2 ![t * c 0, t * c 1, t * s, 1 / 2] ∈ iceCreamHalf := fun t ht ↦ by
        rw [mem_iceCreamHalf_iff]
        refine ⟨mul_nonneg ht hs_nn, ?_, by simp⟩
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hsq' : (t * (c 0 : ℝ)) ^ 2 + (t * (c 1 : ℝ)) ^ 2 = (t * s) ^ 2 := by
          calc (t * (c 0 : ℝ)) ^ 2 + (t * (c 1 : ℝ)) ^ 2
              = t ^ 2 * ((c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2) := by ring
            _ = t ^ 2 * s ^ 2 := by rw [hs_sq]
            _ = (t * s) ^ 2 := by ring
        exact hsq'.le
      have hdc_nonpos : ⟪intVec c, d_c⟫_ℝ ≤ 0 := by
        by_contra hpos; push Not at hpos
        let t : ℝ := max 0 ((b - (c 3 : ℝ) / 2 + 1) / ⟪intVec c, d_c⟫_ℝ)
        have hle := EReal.coe_le_coe_iff.mp
          ((le_supportFun (c := intVec c) (hdc_mem t (le_max_left _ _))).trans_eq hcK)
        rw [inner_intVec_fin4] at hle
        have hdc_eq : ⟪intVec c, d_c⟫_ℝ =
            (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 + (c 2 : ℝ) * s := by
          rw [inner_intVec_fin4]; simp [d_c]; ring
        have hmul : b - (c 3 : ℝ) / 2 + 1 ≤ t * ⟪intVec c, d_c⟫_ℝ :=
          (div_le_iff₀ hpos).mp (le_max_right _ _)
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
        have hlin : (c 0 : ℝ) * (t * (c 0 : ℝ)) + (c 1 : ℝ) * (t * (c 1 : ℝ)) +
            (c 2 : ℝ) * (t * s) = t * ⟪intVec c, d_c⟫_ℝ := by
          rw [hdc_eq]; ring
        linarith
      rw [inner_intVec_fin4] at hdc_nonpos hzero
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, add_zero, d_c, d_star, mul_one] at hdc_nonpos hzero
      by_cases hs0 : s = 0
      · have hc0_sq : (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 = 0 := by
          rw [← hs_sq, hs0, zero_pow two_ne_zero]
        have hc0 : (c 0 : ℝ) = 0 := by nlinarith [sq_nonneg (c 1 : ℝ)]
        simpa using hc0
      · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
        have hc2_le : s ≤ -(c 2 : ℝ) := by nlinarith
        have hc2_sq : (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 ≤ (c 2 : ℝ) ^ 2 := by nlinarith
        have hlin : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 = -(c 2 : ℝ) * Real.sqrt 3 := by linarith
        have hsq_eq : ((c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2) ^ 2 = 3 * (c 2 : ℝ) ^ 2 := by
          calc ((c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2) ^ 2
              = (-(c 2 : ℝ) * Real.sqrt 3) ^ 2 := by rw [hlin]
            _ = (c 2 : ℝ) ^ 2 * Real.sqrt 3 ^ 2 := by ring
            _ = 3 * (c 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
        have hid : (Real.sqrt 2 * (c 0 : ℝ) - (c 1 : ℝ)) ^ 2 =
            3 * ((c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2) - ((c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2) ^ 2 := by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith
        have hdiff_le : (Real.sqrt 2 * (c 0 : ℝ) - (c 1 : ℝ)) ^ 2 ≤ 0 := by nlinarith
        have hsqrt_eq : Real.sqrt 2 * (c 0 : ℝ) = (c 1 : ℝ) := by nlinarith
        by_contra hne0
        have hc0_ne : c 0 ≠ 0 := by simpa using hne0
        exact irrational_sqrt_two.ne_rational (c 1) (c 0) (by
          rw [eq_div_iff (Int.cast_ne_zero.mpr hc0_ne)]; exact hsqrt_eq)
  obtain ⟨μ, hμ_supp, hμ_nn, hμ_sum⟩ := PointedCone.mem_hull_set.mp hv_mem
  have hv_sum : ∑ w ∈ Λ, μ w • w = v_star := by
    rw [← hμ_sum, Finsupp.sum, eq_comm]
    exact Finset.sum_subset (Finset.coe_subset.mp hμ_supp) fun w _ hw ↦ by
      simp [Finsupp.notMem_support_iff.mp hw]
  have hsum_inner : ∑ w ∈ Λ, μ w * ⟪cutNormal w, d_star⟫_ℝ = 0 := by
    have h1 := congrArg (fun u ↦ ⟪cutNormal u, d_star⟫_ℝ) hv_sum
    have hcn : cutNormal (∑ w ∈ Λ, μ w • w) = ∑ w ∈ Λ, μ w • cutNormal w :=
      (map_sum (cutNormalCLM 4) (fun w ↦ μ w • w) Λ).trans
        (Finset.sum_congr rfl fun w _ ↦ (map_smul (cutNormalCLM 4) (μ w) w).trans rfl)
    rw [hcn, sum_inner] at h1
    simpa only [real_inner_smul_left, hv_inner] using h1
  have hterm_zero : ∀ w ∈ Λ, μ w * ⟪cutNormal w, d_star⟫_ℝ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos fun w hw ↦
      mul_nonpos_of_nonneg_of_nonpos (hμ_nn w) (hw_nonpos w (hΛ_sub hw))).mp hsum_inner
  have hzero_coord : (cutNormal v_star).ofLp 0 = 0 := by
    have hv0 := congrArg (fun u ↦ (cutNormal u).ofLp 0) hv_sum.symm
    have hcn : (cutNormal (∑ w ∈ Λ, μ w • w)).ofLp 0 =
        ∑ w ∈ Λ, μ w * (cutNormal w).ofLp 0 := by
      have h1 : cutNormal (∑ w ∈ Λ, μ w • w) = ∑ w ∈ Λ, μ w • cutNormal w :=
        (map_sum (cutNormalCLM 4) (fun w ↦ μ w • w) Λ).trans
          (Finset.sum_congr rfl fun w _ ↦ (map_smul (cutNormalCLM 4) (μ w) w).trans rfl)
      rw [h1]; simp [Finset.sum_apply]
    rw [hv0, hcn]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rcases mul_eq_zero.mp (hterm_zero w hw) with hμ0 | hd0
    · simp [hμ0]
    · simp [hw_zero_imp w (hΛ_sub hw) hd0]
  rw [cutNormal_liftCut] at hzero_coord
  simp only [Fin.isValue, Matrix.cons_val_zero] at hzero_coord
  norm_num at hzero_coord

/-- Counterexample showing that when `⋂ f ∈ F, cgHalfspace K f = ∅`, elements of
`closedConeHull (cgCutSet K)` need not lie in `PointedCone.hull ℝ Λ` for any finite
`Λ ⊆ cgCutSet K`. -/
theorem not_exists_finset_cgCutSet_hull_iceCreamHalf :
    ∃ v ∈ closedConeHull (cgCutSet iceCreamHalf),
      ∀ Λ : Finset (EuclideanSpace ℝ (Fin 5)),
        (Λ : Set (EuclideanSpace ℝ (Fin 5))) ⊆ cgCutSet iceCreamHalf →
        v ∉ PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin 5))) := by
  let v_star : EuclideanSpace ℝ (Fin 5) :=
    liftCut (WithLp.toLp 2 ![1, Real.sqrt 2, -Real.sqrt 3, 0]) 0
  refine ⟨v_star, ?_, notMem_hull_iceCreamHalf_aux⟩
  let seq : ℕ → EuclideanSpace ℝ (Fin 5) := fun k ↦
    let m : ℕ := k + 1
    let p : ℤ := m
    let q : ℤ := ⌊(m : ℝ) * Real.sqrt 2⌋
    let r : ℤ := ⌈(m : ℝ) * Real.sqrt 3⌉
    ((m : ℝ)⁻¹) • liftCut (intVec ![p, q, -r, 0]) 0
  have hseq_mem (k : ℕ) : seq k ∈ PointedCone.hull ℝ (cgCutSet iceCreamHalf) := by
    let m : ℕ := k + 1
    let p : ℤ := m
    let q : ℤ := ⌊(m : ℝ) * Real.sqrt 2⌋
    let r : ℤ := ⌈(m : ℝ) * Real.sqrt 3⌉
    have hr_nn : 0 ≤ r := Int.ceil_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _))
    have hq_nn : (0 : ℝ) ≤ q := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _))
    have hq_le : (q : ℝ) ≤ (m : ℝ) * Real.sqrt 2 := Int.floor_le _
    have hr_ge : (m : ℝ) * Real.sqrt 3 ≤ (r : ℝ) := Int.le_ceil _
    have hsq : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
      have hp_eq : (p : ℝ) = (m : ℝ) := by dsimp only [p]; norm_cast
      have hq_sq : (q : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by
        have hm := pow_le_pow_left₀ hq_nn hq_le 2
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at hm; linarith
      have hr_sq : 3 * (m : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
        have hm := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _)) hr_ge 2
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at hm; linarith
      rw [hp_eq]; linarith
    have hsup := supportFun_iceCreamHalf_triple hr_nn hsq
    have hcut : liftCut (intVec ![p, q, -r, 0]) 0 ∈ cgCutSet iceCreamHalf :=
      Or.inr ⟨![p, q, -r, 0], 0, hsup, by simp⟩
    exact PointedCone.smul_mem _ (inv_nonneg.mpr (Nat.cast_nonneg m)) (PointedCone.subset_hull hcut)
  have hseq_tend : Tendsto seq atTop (𝓝 v_star) := by
    have hinv : Tendsto (fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ)⁻¹) (fun k ↦ ?_) hinv)
    let m : ℕ := k + 1
    let p : ℤ := m
    let q : ℤ := ⌊(m : ℝ) * Real.sqrt 2⌋
    let r : ℤ := ⌈(m : ℝ) * Real.sqrt 3⌉
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hinv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
    have hseq_lift : seq k = liftCut (((m : ℝ)⁻¹) • intVec ![p, q, -r, 0]) 0 := by
      dsimp only [seq]; rw [← liftCut_smul, mul_zero]
    let dvec : EuclideanSpace ℝ (Fin 4) :=
      ((m : ℝ)⁻¹) • intVec ![p, q, -r, 0] - WithLp.toLp 2 ![1, Real.sqrt 2, -Real.sqrt 3, 0]
    have hdiff_lift : seq k - v_star = liftCut dvec 0 := by
      rw [hseq_lift]; dsimp only [v_star, dvec]; rw [← liftCut_sub, sub_zero]
    refine (hdiff_lift ▸ norm_liftCut_le _ 0).trans ?_
    rw [abs_zero, add_zero, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp only [dvec, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec_ofLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, mul_zero,
      sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
    have h0 : (m : ℝ)⁻¹ * (p : ℝ) - 1 = 0 := by
      have hp_eq : (p : ℝ) = (m : ℝ) := by dsimp only [p]; norm_cast
      rw [hp_eq, inv_mul_cancel₀ hm_ne, sub_self]
    have h1_abs : |(m : ℝ)⁻¹ * (q : ℝ) - Real.sqrt 2| ≤ (m : ℝ)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left (Int.sub_one_lt_floor ((m : ℝ) * Real.sqrt 2)).le hinv_nn
      have h2 := mul_le_mul_of_nonneg_left (Int.floor_le ((m : ℝ) * Real.sqrt 2)) hinv_nn
      have hlo : (m : ℝ)⁻¹ * ((m : ℝ) * Real.sqrt 2 - 1) = Real.sqrt 2 - (m : ℝ)⁻¹ := by
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul, mul_one]
      have hhi : (m : ℝ)⁻¹ * ((m : ℝ) * Real.sqrt 2) = Real.sqrt 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
      rw [abs_le]; constructor <;> linarith
    have h2_abs : |(m : ℝ)⁻¹ * (-r : ℤ) - -Real.sqrt 3| ≤ (m : ℝ)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((m : ℝ) * Real.sqrt 3)) hinv_nn
      have h2 := mul_le_mul_of_nonneg_left
        (Int.ceil_lt_add_one ((m : ℝ) * Real.sqrt 3)).le hinv_nn
      have hlo : (m : ℝ)⁻¹ * ((m : ℝ) * Real.sqrt 3) = Real.sqrt 3 := by
        rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
      have hhi : (m : ℝ)⁻¹ * ((m : ℝ) * Real.sqrt 3 + 1) = Real.sqrt 3 + (m : ℝ)⁻¹ := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul, mul_one]
      rw [abs_le]; push_cast; constructor <;> linarith
    have hsq1 : ((m : ℝ)⁻¹ * (q : ℝ) - Real.sqrt 2) ^ 2 ≤ ((m : ℝ)⁻¹) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hinv_nn]; exact h1_abs)
    have hsq2 : ((m : ℝ)⁻¹ * (-r : ℤ) - -Real.sqrt 3) ^ 2 ≤ ((m : ℝ)⁻¹) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hinv_nn]; exact h2_abs)
    rw [h0, zero_pow two_ne_zero, zero_add]
    calc Real.sqrt (((m : ℝ)⁻¹ * (q : ℝ) - Real.sqrt 2) ^ 2 +
          ((m : ℝ)⁻¹ * (-r : ℤ) - -Real.sqrt 3) ^ 2)
        ≤ Real.sqrt ((2 * (m : ℝ)⁻¹) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * ((k + 1 : ℕ) : ℝ)⁻¹ := Real.sqrt_sq (by positivity)
  exact mem_closure_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)

end Papers.arxiv_2106_00295
