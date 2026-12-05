module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.Defs

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.TracialRank
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.TFAE

/-!
# Cut-Down Calculus and Approximate-Orthogonality Additivity in $\mathrm{W}(A)$

Functional cut-down perturbation theory, the TFAE characterization of Cuntz subequivalence via
$\delta$-cut-downs, level-$1$ and matrix cut-down criteria in $\mathrm{W}(A)$, subadditivity,
orthogonal additivity, diagonal matrix cut-downs, and Kirchberg--Rørdam approximate-orthogonality
superadditivity for Fan and Fang's study of comparison properties in $\mathrm{ATA}\mathcal{P}$
(`arXiv:2101.09881v1`), formalized in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».cuntzSubequiv_cutDown_of_norm_sub_le`,
  `Papers.«arxiv-2101.09881».cuntzSubequiv_cutDown_of_norm_sub_lt`,
  `Papers.«arxiv-2101.09881».cuntzSubequiv_cutDown_tfae`,
  `Papers.«arxiv-2101.09881».CuntzSemigroup.ofMatrixPos_le_of_forall_cutDown`,
  `Papers.«arxiv-2101.09881».CuntzSemigroup.ofLevelOne_le_of_forall_cutDown`,
  `Papers.«arxiv-2101.09881».cuntzSubequiv_cfcₙ_of_nonneg`: Kirchberg--Rørdam cut-down
  perturbation, TFAE characterization of $a \precsim_{\mathrm{Cu}} b$, and cut-down criteria in
  $\mathrm{W}(A)$.
- `Papers.«arxiv-2101.09881».singleDiagHom`,
  `Papers.«arxiv-2101.09881».norm_ofMatrix_single_le`,
  `Papers.«arxiv-2101.09881».norm_cstarMatrix_rect_le_sum_entry`,
  `Papers.«arxiv-2101.09881».cstarMatrix_conjugate_nonneg`,
  `Papers.«arxiv-2101.09881».cutDown_ofMatrix_diagonal`: single-entry diagonal $*$-homomorphism,
  rectangular `CStarMatrix` norm bounds, congruence positivity, and diagonal cut-down formula.
- `Papers.«arxiv-2101.09881».CuntzSemigroup.ofLevelOne_add_le`,
  `Papers.«arxiv-2101.09881».CuntzSemigroup.ofLevelOne_add_eq_of_mul_eq_zero`,
  `Papers.«arxiv-2101.09881».CuntzSemigroup.ofLevelOne_cutDown_add_le`,
  `Papers.«arxiv-2101.09881».CuntzSemigroup.ofLevelOne_cutDown_le_add_of_norm_sub_le`,
  `Papers.«arxiv-2101.09881».CuntzSemigroup.ofLevelOne_cutDown_add_le_of_norm_mul_le`:
  subadditivity, orthogonal additivity, and approximate-orthogonality superadditivity in
  $\mathrm{W}(A)$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 2, Theorem 2.3 (1) and (3) (`\label{thm:2.1}`, lines 159--168).
-/

public section
noncomputable section

open Unitization
open scoped CStarAlgebra ComplexOrder Matrix

namespace Papers.arxiv_2101_09881

/-! ### Part 1: Cut-Down Perturbation and TFAE Characterization -/

section CutDownPerturbation
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma cfcₙ_cube_eq_mul_three {y : A} (hy : 0 ≤ y) :
    cfcₙ (fun t : ℝ ↦ max t 0 ^ (3 : ℝ)) y = y * y * y := by
  have hid : y = cfcₙ (fun t : ℝ ↦ t) y := (cfcₙ_id' ℝ y hy.isSelfAdjoint).symm
  calc cfcₙ (fun t : ℝ ↦ max t 0 ^ (3 : ℝ)) y
      = cfcₙ (fun t : ℝ ↦ (t * t) * t) y := cfcₙ_congr fun t ht ↦ by
          rw [max_eq_left (quasispectrum_nonneg_of_nonneg y hy t ht),
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    _ = (cfcₙ (fun t : ℝ ↦ t) y * cfcₙ (fun t : ℝ ↦ t) y) * cfcₙ (fun t : ℝ ↦ t) y := by
        rw [cfcₙ_mul (fun t : ℝ ↦ t * t) (fun t : ℝ ↦ t) y
            (continuousOn_id.mul continuousOn_id) (by simp) continuousOn_id rfl,
          cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) y continuousOn_id rfl continuousOn_id rfl]
    _ = y * y * y := by rw [← hid]

/-- Kirchberg--Rørdam cut-down perturbation: if $a, b \in A_+$ and $\|a - b\| \le \delta$ with
$\delta \ge 0$, then $(a - \delta)_+ \precsim_{\mathrm{Cu}} b$. -/
theorem cuntzSubequiv_cutDown_of_norm_sub_le {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {δ : ℝ} (hδ : 0 ≤ δ) (hab : ‖a - b‖ ≤ δ) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown δ a) b := by
  let y : A := CStarAlgebra.cutDown δ a
  have hy_nn : 0 ≤ y := CStarAlgebra.cutDown_nonneg δ a
  have hy_sa : IsSelfAdjoint y := hy_nn.isSelfAdjoint
  have ha_sa : IsSelfAdjoint (a : A⁺¹) := ha.isSelfAdjoint.inr ℂ
  let g₁ : ℝ → ℝ := CStarAlgebra.cutFun δ; let g₂ : ℝ → ℝ := fun t ↦ max (δ - t) 0
  have hg₁_c : Continuous g₁ := CStarAlgebra.continuous_cutFun δ
  have hg₂_c : Continuous g₂ := (continuous_const.sub continuous_id).max continuous_const
  have hg₁0 : g₁ 0 = 0 := CStarAlgebra.cutFun_zero_of_nonneg hδ
  have hy_inr : (y : A⁺¹) = cfc g₁ (a : A⁺¹) := Unitization.real_cfcₙ_eq_cfc_inr a g₁ hg₁0
  let x₂ : A⁺¹ := cfc g₂ (a : A⁺¹)
  have hdiff_eq : (y : A⁺¹) - x₂ = (a : A⁺¹) - δ • (1 : A⁺¹) := by
    rw [hy_inr, ← cfc_sub g₁ g₂ (a : A⁺¹) hg₁_c.continuousOn hg₂_c.continuousOn]
    conv_rhs => enter [1]; rw [← cfc_id' ℝ (a : A⁺¹) ha_sa]
    rw [show δ • (1 : A⁺¹) = cfc (fun _ : ℝ ↦ δ) (a : A⁺¹) by
      rw [cfc_const δ (a : A⁺¹) ha_sa, Algebra.algebraMap_eq_smul_one],
      ← cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ δ) (a : A⁺¹) continuousOn_id continuousOn_const]
    refine cfc_congr fun t _ ↦ ?_; change max (t - δ) 0 - max (δ - t) 0 = t - δ
    by_cases ht : t ≤ δ
    · rw [max_eq_right (a := t - δ) (by linarith), max_eq_left (a := δ - t) (by linarith)]; ring
    · push Not at ht
      rw [max_eq_left (a := t - δ) (by linarith), max_eq_right (a := δ - t) (by linarith)]; ring
  have hy_x₂ : (y : A⁺¹) * x₂ = 0 := by
    rw [hy_inr, ← cfc_mul g₁ g₂ (a : A⁺¹) hg₁_c.continuousOn hg₂_c.continuousOn]
    have hmul0 : (fun t ↦ g₁ t * g₂ t) = (0 : ℝ → ℝ) := funext fun t ↦ by
      change max (t - δ) 0 * max (δ - t) 0 = 0
      by_cases ht : t ≤ δ
      · rw [max_eq_right (a := t - δ) (by linarith), zero_mul]
      · push Not at ht; rw [max_eq_right (a := δ - t) (by linarith), mul_zero]
    rw [hmul0, cfc_zero ℝ (a : A⁺¹)]
  have hle_inr : (y : A⁺¹) - x₂ ≤ (b : A⁺¹) := by
    rw [hdiff_eq, sub_le_iff_le_add]
    have hnorm : ((a - b : A) : A⁺¹) ≤ δ • (1 : A⁺¹) :=
      (((ha.isSelfAdjoint.sub hb.isSelfAdjoint).inr ℂ).le_algebraMap_norm_self).trans
        (by rw [Unitization.norm_inr, Algebra.algebraMap_eq_smul_one]
            exact smul_le_smul_of_nonneg_right hab zero_le_one)
    rw [Unitization.inr_sub] at hnorm; exact sub_le_iff_le_add'.mp hnorm
  have hconj := (hy_sa.inr ℂ).conjugate_le_conjugate hle_inr
  rw [mul_sub, hy_x₂, sub_zero, ← Unitization.inr_mul, ← Unitization.inr_mul,
    ← Unitization.inr_mul, ← Unitization.inr_mul, Unitization.inr_le_inr_iff] at hconj
  have hy3_nn : 0 ≤ y * y * y := by
    rw [← cfcₙ_cube_eq_mul_three hy_nn]
    exact cfcₙ_nonneg fun t _ ↦ Real.rpow_nonneg (le_max_right t 0) 3
  have hy_equiv : CStarAlgebra.CuntzEquiv y (y * y * y) := by
    rw [← cfcₙ_cube_eq_mul_three hy_nn]; exact CStarAlgebra.cuntzEquiv_rpow hy_nn (by norm_num)
  exact hy_equiv.subequiv_left.trans ((CStarAlgebra.CuntzSubequiv.of_le hy3_nn hconj).trans
    (by simpa only [hy_sa.star_eq] using CStarAlgebra.cuntzSubequiv_star_mul_mul b y))

/-- Strict-inequality cut-down perturbation: $\|a - b\| < \delta \implies (a - \delta)_+
\precsim_{\mathrm{Cu}} b$. -/
theorem cuntzSubequiv_cutDown_of_norm_sub_lt {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {δ : ℝ} (hδ : 0 < δ) (hab : ‖a - b‖ < δ) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown δ a) b :=
  cuntzSubequiv_cutDown_of_norm_sub_le ha hb hδ.le hab.le

/-- TFAE characterization of $a \precsim_{\mathrm{Cu}} b$ on $A_+$ via $\delta$-cut-downs. -/
theorem cuntzSubequiv_cutDown_tfae {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    List.TFAE [CStarAlgebra.CuntzSubequiv a b,
      ∀ δ : ℝ, 0 < δ → CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown δ a) b,
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
        CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown δ a) (CStarAlgebra.cutDown ε b)] := by
  tfae_have 1 → 3 := fun hab δ hδ ↦ by
    obtain ⟨d, hd⟩ := hab (δ / 2) (half_pos hδ)
    let ε : ℝ := δ / (4 * (‖d‖ ^ 2 + 1))
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hrem : ‖star d * CStarAlgebra.cutDown ε b * d - star d * b * d‖ ≤ δ / 4 := by
      rw [show star d * CStarAlgebra.cutDown ε b * d - star d * b * d =
        star d * (CStarAlgebra.cutDown ε b - b) * d by simp [mul_sub, sub_mul]]
      calc ‖star d * (CStarAlgebra.cutDown ε b - b) * d‖
          ≤ ‖star d‖ * ‖CStarAlgebra.cutDown ε b - b‖ * ‖d‖ :=
            (norm_mul_le (star d * (CStarAlgebra.cutDown ε b - b)) d).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le (star d) _) (norm_nonneg d))
        _ = ‖d‖ ^ 2 * ‖CStarAlgebra.cutDown ε b - b‖ := by rw [norm_star]; ring
        _ ≤ (‖d‖ ^ 2 + 1) * ε := mul_le_mul (by linarith)
            (CStarAlgebra.norm_cutDown_sub_self_le hb hε.le) (norm_nonneg _) (by positivity)
        _ = δ / 4 := by dsimp [ε]; field_simp
    have htot : ‖a - star d * CStarAlgebra.cutDown ε b * d‖ < δ := by
      rw [show a - star d * CStarAlgebra.cutDown ε b * d =
        -(star d * b * d - a) - (star d * CStarAlgebra.cutDown ε b * d - star d * b * d) by abel]
      have htri : ‖-(star d * b * d - a) -
            (star d * CStarAlgebra.cutDown ε b * d - star d * b * d)‖ ≤
          ‖star d * b * d - a‖ + ‖star d * CStarAlgebra.cutDown ε b * d - star d * b * d‖ := by
        simpa only [norm_neg] using norm_sub_le (-(star d * b * d - a))
          (star d * CStarAlgebra.cutDown ε b * d - star d * b * d)
      exact (htri.trans_lt (add_lt_add_of_lt_of_le hd hrem)).trans (by linarith)
    exact ⟨ε, hε, (cuntzSubequiv_cutDown_of_norm_sub_lt ha
      (star_left_conjugate_nonneg (CStarAlgebra.cutDown_nonneg ε b) d) hδ htot).trans
      (CStarAlgebra.cuntzSubequiv_star_mul_mul (CStarAlgebra.cutDown ε b) d)⟩
  tfae_have 3 → 2 := fun h3 δ hδ ↦ by
    obtain ⟨ε, hε, hsub⟩ := h3 δ hδ; exact hsub.trans (CStarAlgebra.cuntzSubequiv_cutDown hb hε.le)
  tfae_have 2 → 1 := CStarAlgebra.cuntzSubequiv_of_forall_cutDown ha
  tfae_finish

/-- Cut-down criterion in `CuntzSemigroup A` for matrix representatives. -/
theorem CuntzSemigroup.ofMatrixPos_le_of_forall_cutDown {n : ℕ}
    {a : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) {y : CuntzSemigroup A}
    (h : ∀ ε : ℝ, 0 < ε → CuntzSemigroup.ofMatrixPos (CStarAlgebra.cutDown ε a)
      (CStarAlgebra.cutDown_nonneg ε a) ≤ y) :
    CuntzSemigroup.ofMatrixPos a ha ≤ y := by
  obtain ⟨Y, rfl⟩ := CuntzSemigroup.mk_surjective y
  rw [CuntzSemigroup.ofMatrixPos_def, CuntzSemigroup.mk_le_mk_iff]; intro η hη
  have hstep : CuntzSemigroup.mk (MatrixPositive.mk (CStarAlgebra.cutDown (η / 2) a)
      (CStarAlgebra.cutDown_nonneg (η / 2) a)) ≤ CuntzSemigroup.mk Y := h (η / 2) (half_pos hη)
  obtain ⟨V, hV⟩ := (CuntzSemigroup.mk_le_mk_iff.mp hstep) (η / 2) (half_pos hη)
  let V' : CStarMatrix (Fin n) (Fin Y.size) A := V
  have hV' : ‖V' * Y.mat * V'.conjTranspose - CStarAlgebra.cutDown (η / 2) a‖ < η / 2 := hV
  refine ⟨V', ?_⟩; change ‖V' * Y.mat * V'.conjTranspose - a‖ < η
  rw [show V' * Y.mat * V'.conjTranspose - a =
    (V' * Y.mat * V'.conjTranspose - CStarAlgebra.cutDown (η / 2) a) +
    (CStarAlgebra.cutDown (η / 2) a - a) by abel]
  exact ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hV'
    (CStarAlgebra.norm_cutDown_sub_self_le ha (half_pos hη).le))).trans_eq (add_halves η)

/-- Functional-calculus subequivalence $\mathrm{cfc}_n(h, a) \precsim_{\mathrm{Cu}} a$ for
continuous $h \ge 0$ on $\sigma_{\mathbb{R}}'(a)$ with $h(0) = 0$. -/
theorem cuntzSubequiv_cfcₙ_of_nonneg {a : A} (ha : 0 ≤ a) {h : ℝ → ℝ}
    (hh_c : Continuous h) (hh0 : h 0 = 0) (hh_nn : ∀ t ∈ quasispectrum ℝ a, 0 ≤ h t) :
    CStarAlgebra.CuntzSubequiv (cfcₙ h a) a := by
  have ha_sa : IsSelfAdjoint a := ha.isSelfAdjoint; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh_c.continuousAt (ε / 2) (half_pos hε)
  let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (max (h t - ε / 2) 0 / max t δ)
  have hden (t : ℝ) : 0 < max t δ := lt_of_lt_of_le hδ_pos (le_max_right t δ)
  have hψ_c : Continuous ψ := Real.continuous_sqrt.comp <|
    Continuous.div ((hh_c.sub continuous_const).max continuous_const)
      (continuous_id.max continuous_const) fun t ↦ (hden t).ne'
  have hψ0 : ψ 0 = 0 := by dsimp [ψ]; rw [hh0, max_eq_right (by linarith), zero_div, Real.sqrt_zero]
  have hc_sa : IsSelfAdjoint (cfcₙ ψ a) := .cfcₙ
  refine ⟨cfcₙ ψ a, ?_⟩
  have hmid : star (cfcₙ ψ a) * a * cfcₙ ψ a = cfcₙ (fun t ↦ ψ t * t * ψ t) a := by
    rw [hc_sa.star_eq]; have hid : a = cfcₙ (fun t : ℝ ↦ t) a := (cfcₙ_id' ℝ a ha_sa).symm
    calc cfcₙ ψ a * a * cfcₙ ψ a
        = cfcₙ ψ a * cfcₙ (fun t : ℝ ↦ t) a * cfcₙ ψ a := by nth_rw 2 [hid]
      _ = cfcₙ (fun t ↦ ψ t * t * ψ t) a := by
          rw [← cfcₙ_mul ψ (fun t : ℝ ↦ t) a hψ_c.continuousOn hψ0 continuousOn_id rfl,
            ← cfcₙ_mul (fun t ↦ ψ t * t) ψ a (hψ_c.mul continuous_id).continuousOn
              (by simp [hψ0]) hψ_c.continuousOn hψ0]
  rw [hmid, ← cfcₙ_sub (fun t ↦ ψ t * t * ψ t) h a
    ((hψ_c.mul continuous_id).mul hψ_c).continuousOn (by simp [hψ0]) hh_c.continuousOn hh0]
  refine norm_cfcₙ_lt fun t ht ↦ ?_
  have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha t ht
  have hht0 : 0 ≤ h t := hh_nn t ht
  rw [show ψ t * t * ψ t = (ψ t * ψ t) * t by ring,
    Real.mul_self_sqrt (div_nonneg (le_max_right _ _) (hden t).le)]
  by_cases htδ : t < δ
  · have hd := hδ (x := t) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact htδ)
    rw [hh0, Real.dist_eq, sub_zero] at hd
    have hlt_ε : h t < ε / 2 := (le_abs_self _).trans_lt hd
    rw [max_eq_right (by linarith), zero_div, zero_mul, zero_sub, norm_neg,
      Real.norm_of_nonneg hht0]; linarith
  · push Not at htδ
    rw [max_eq_left htδ, div_mul_cancel₀ _ (lt_of_lt_of_le hδ_pos htδ).ne', Real.norm_eq_abs]
    by_cases hhe : h t ≤ ε / 2
    · rw [max_eq_right (by linarith), zero_sub, abs_neg, abs_of_nonneg hht0]; linarith
    · push Not at hhe; rw [max_eq_left (by linarith)]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hε)

end CutDownPerturbation

/-! ### Part 2: Subadditivity, Orthogonal Sums, and Approximate-Orthogonality Superadditivity -/

section SingleDiag
variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Embed $A$ into the $(j, j)$ diagonal entry of $\mathrm{M}_m(A)$ as a non-unital $*$-algebra
homomorphism. -/
@[expose] def singleDiagHom {m : ℕ} (j : Fin m) :
    A →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) A where
  toFun a := CStarMatrix.ofMatrix (Matrix.single j j a)
  map_smul' _ _ := by ext r s; simp [Matrix.single_apply]
  map_zero' := by ext r s; simp
  map_add' _ _ := by ext r s; simp [Matrix.single_apply, ite_add_zero]
  map_mul' a b := by
    ext r s; simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases hjr : j = r <;> by_cases hjs : j = s <;> simp [hjr, hjs]
  map_star' _ := by
    ext r s; simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
    by_cases hjr : j = r <;> by_cases hjs : j = s
    · subst hjr; subst hjs; simp
    · subst hjr; simp [hjs]
    · subst hjs; simp [hjr]
    · simp [hjr, hjs]

/-- Evaluation of `singleDiagHom j a` at matrix entry `(r, s)`. -/
@[simp] lemma singleDiagHom_apply {m : ℕ} (j r s : Fin m) (a : A) :
    singleDiagHom j a r s = Matrix.single j j a r s := rfl

end SingleDiag

section SubadditivityNonUnital
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Norm bound for a single-entry matrix `CStarMatrix.ofMatrix (Matrix.single i j x)` in
$\mathrm{M}_{m,n}(A)$. -/
theorem norm_ofMatrix_single_le {m n : ℕ} (i : Fin m) (j : Fin n) (x : A) :
    ‖(CStarMatrix.ofMatrix (Matrix.single i j x) : CStarMatrix (Fin m) (Fin n) A)‖ ≤ ‖x‖ := by
  let S : CStarMatrix (Fin m) (Fin n) A := CStarMatrix.ofMatrix (Matrix.single i j x)
  have hprod : S.conjTranspose * S = singleDiagHom j (star x * x) := by
    ext r s; change (∑ k : Fin m, star (Matrix.single i j x k r) * Matrix.single i j x k s) =
      Matrix.single j j (star x * x) r s
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases hjr : j = r <;> by_cases hjs : j = s
    · subst hjr; subst hjs; simp
    · subst hjr; simp [hjs]
    · subst hjs; simp [hjr]
    · simp [hjr, hjs]
  have hsq : ‖S‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← CStarMatrix.norm_conjTranspose_mul S, hprod, sq ‖x‖, ← CStarRing.norm_star_mul_self]
    exact NonUnitalStarAlgHom.norm_apply_le (singleDiagHom j) (star x * x)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg x))

/-- Cut-down criterion in `CuntzSemigroup A` for level-$1$ elements. -/
theorem CuntzSemigroup.ofLevelOne_le_of_forall_cutDown {a : A} (ha : 0 ≤ a)
    {y : CuntzSemigroup A}
    (h : ∀ ε : ℝ, 0 < ε → CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε a)
      (CStarAlgebra.cutDown_nonneg ε a) ≤ y) :
    CuntzSemigroup.ofLevelOne a ha ≤ y := by
  obtain ⟨Y, rfl⟩ := CuntzSemigroup.mk_surjective y
  rw [CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.mk_le_mk_iff]; intro η hη
  have hstep := h (η / 2) (half_pos hη)
  rw [CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.mk_le_mk_iff] at hstep
  obtain ⟨V, hV⟩ := hstep (η / 2) (half_pos hη)
  let V' : CStarMatrix (Fin 1) (Fin Y.size) A := V
  let M_cut : CStarMatrix (Fin 1) (Fin 1) A :=
    CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ CStarAlgebra.cutDown (η / 2) a)
  let M_a : CStarMatrix (Fin 1) (Fin 1) A := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ a)
  have hV' : ‖V' * Y.mat * V'.conjTranspose - M_cut‖ < η / 2 := hV
  have hnorm_mat : ‖M_cut - M_a‖ ≤ η / 2 := by
    rw [show M_cut - M_a = CStarMatrix.ofMatrix
      (Matrix.single 0 0 (CStarAlgebra.cutDown (η / 2) a - a)) by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [M_cut, M_a]]
    exact (norm_ofMatrix_single_le 0 0 _).trans
      (CStarAlgebra.norm_cutDown_sub_self_le ha (half_pos hη).le)
  refine ⟨V', ?_⟩; change ‖V' * Y.mat * V'.conjTranspose - M_a‖ < η
  rw [show V' * Y.mat * V'.conjTranspose - M_a =
    (V' * Y.mat * V'.conjTranspose - M_cut) + (M_cut - M_a) by abel]
  exact ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hV' hnorm_mat)).trans_eq (add_halves η)

/-- Upper bound for the operator norm of a rectangular `CStarMatrix` by the sum of entry norms. -/
theorem norm_cstarMatrix_rect_le_sum_entry {m n : ℕ} (M : CStarMatrix (Fin m) (Fin n) A) :
    ‖M‖ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ := by
  have hdecomp : M = ∑ i : Fin m, ∑ j : Fin n,
      (CStarMatrix.ofMatrix (Matrix.single i j (M i j)) : CStarMatrix (Fin m) (Fin n) A) := by
    ext r s; simp only [CStarMatrix.sum_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single r (fun i _ hir ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hir]) (by simp),
      Finset.sum_eq_single s (fun j _ hjs ↦ by simp [hjs]) (by simp)]; simp
  calc ‖M‖ = ‖∑ i : Fin m, ∑ j : Fin n,
          (CStarMatrix.ofMatrix (Matrix.single i j (M i j)) :
            CStarMatrix (Fin m) (Fin n) A)‖ := by nth_rw 1 [hdecomp]
    _ ≤ ∑ i : Fin m, ∑ j : Fin n,
          ‖(CStarMatrix.ofMatrix (Matrix.single i j (M i j)) :
            CStarMatrix (Fin m) (Fin n) A)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ norm_ofMatrix_single_le i j (M i j)

/-- Rectangular congruence $W D W^*$ preserves positivity for positive `CStarMatrix` $D$. -/
theorem cstarMatrix_conjugate_nonneg {r s : ℕ} {D : CStarMatrix (Fin s) (Fin s) A} (hD : 0 ≤ D)
    (W : CStarMatrix (Fin r) (Fin s) A) : 0 ≤ W * D * W.conjTranspose := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro z
  let u : Fin s → A := fun j ↦ ∑ i : Fin r, W.conjTranspose j i * z i
  refine (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hD u).trans_eq ?_
  calc (∑ j : Fin s, ∑ j' : Fin s, star (u j) * D j j' * u j')
      = ∑ j : Fin s, ∑ j' : Fin s, ∑ i : Fin r, ∑ i' : Fin r,
          star (z i) * W i j * D j j' * star (W i' j') * z i' :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
          dsimp [u]; rw [star_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
          simp only [star_mul, star_star, mul_assoc]
    _ = ∑ j : Fin s, ∑ i : Fin r, ∑ j' : Fin s, ∑ i' : Fin r,
          star (z i) * W i j * D j j' * star (W i' j') * z i' :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ i : Fin r, ∑ j : Fin s, ∑ i' : Fin r, ∑ j' : Fin s,
          star (z i) * W i j * D j j' * star (W i' j') * z i' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ i : Fin r, ∑ i' : Fin r, star (z i) * (W * D * W.conjTranspose) i i' * z i' := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
          simp only [mul_assoc]

/-- Subadditivity of level-$1$ Cuntz classes: $\langle x + y \rangle \le \langle x \rangle +
\langle y \rangle$ for all $x, y \in A_+$. -/
theorem CuntzSemigroup.ofLevelOne_add_le {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    CuntzSemigroup.ofLevelOne (x + y) (add_nonneg hx hy) ≤
      CuntzSemigroup.ofLevelOne x hx + CuntzSemigroup.ofLevelOne y hy := by
  rw [CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.ofLevelOne_def,
    ← CuntzSemigroup.mk_blockSum, CuntzSemigroup.mk_le_mk_iff]; intro ε hε
  obtain ⟨u, hu⟩ := CStarAlgebra.CuntzSubequiv.refl hx (ε / 2) (half_pos hε)
  obtain ⟨v, hv⟩ := CStarAlgebra.CuntzSubequiv.refl hy (ε / 2) (half_pos hε)
  let V : CStarMatrix (Fin 1) (Fin (1 + 1)) A :=
    CStarMatrix.ofMatrix (Matrix.of fun _ j ↦ if j.1 = 0 then star u else star v)
  let Bmat : CStarMatrix (Fin (1 + 1)) (Fin (1 + 1)) A :=
    CStarMatrix.ofMatrix (Matrix.finBlockDiag (Matrix.of fun _ _ : Fin 1 ↦ x)
      (Matrix.of fun _ _ : Fin 1 ↦ y))
  let Smat : CStarMatrix (Fin 1) (Fin 1) A := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ x + y)
  have hb00 : Bmat 0 0 = x := rfl; have hb01 : Bmat 0 1 = 0 := rfl
  have hb10 : Bmat 1 0 = 0 := rfl; have hb11 : Bmat 1 1 = y := rfl
  have hentry : V * Bmat * V.conjTranspose - Smat =
      CStarMatrix.ofMatrix (Matrix.single 0 0 ((star u * x * u - x) + (star v * y * v - y))) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    change (∑ k : Fin (1 + 1), (∑ l : Fin (1 + 1), V 0 l * Bmat l k) * star (V 0 k)) - (x + y) =
      (star u * x * u - x) + (star v * y * v - y)
    simp only [Fin.sum_univ_add, Fin.sum_univ_one]
    change (V 0 0 * Bmat 0 0 + V 0 1 * Bmat 1 0) * star (V 0 0) +
        (V 0 0 * Bmat 0 1 + V 0 1 * Bmat 1 1) * star (V 0 1) - (x + y) = _
    rw [hb00, hb01, hb10, hb11]
    simp only [V, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero, star_star, mul_zero, add_zero, zero_add]; abel
  let V' : CStarMatrix (Fin (MatrixPositive.ofLevelOne (x + y) (add_nonneg hx hy)).size)
    (Fin ((MatrixPositive.ofLevelOne x hx).blockSum (MatrixPositive.ofLevelOne y hy)).size) A := V
  refine ⟨V', ?_⟩; change ‖V * Bmat * V.conjTranspose - Smat‖ < ε; rw [hentry]
  exact (norm_ofMatrix_single_le 0 0 _).trans_lt
    ((norm_add_le _ _).trans_lt ((add_lt_add hu hv).trans_eq (add_halves ε)))

/-- Orthogonal additivity of level-$1$ Cuntz classes: $x y = 0 \implies \langle x + y \rangle =
\langle x \rangle + \langle y \rangle$. -/
theorem CuntzSemigroup.ofLevelOne_add_eq_of_mul_eq_zero {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x * y = 0) :
    CuntzSemigroup.ofLevelOne (x + y) (add_nonneg hx hy) =
      CuntzSemigroup.ofLevelOne x hx + CuntzSemigroup.ofLevelOne y hy := by
  refine le_antisymm (CuntzSemigroup.ofLevelOne_add_le hx hy) ?_
  have hx_sa : star x = x := hx.isSelfAdjoint.star_eq
  have hy_sa : star y = y := hy.isSelfAdjoint.star_eq
  have hyx : y * x = 0 := by simpa only [star_mul, star_zero, hx_sa, hy_sa] using congrArg star hxy
  have hx2 : 0 ≤ x * x := by simpa only [hx_sa] using star_mul_self_nonneg x
  have hy2 : 0 ≤ y * y := by simpa only [hy_sa] using star_mul_self_nonneg y
  have hx4 : 0 ≤ (x * x) * (x * x) := by
    simpa only [hx2.isSelfAdjoint.star_eq] using star_mul_self_nonneg (x * x)
  have hy4 : 0 ≤ (y * y) * (y * y) := by
    simpa only [hy2.isSelfAdjoint.star_eq] using star_mul_self_nonneg (y * y)
  have hsum_nn : 0 ≤ x + y := add_nonneg hx hy
  have hsum_sq : 0 ≤ (x + y) * (x + y) := by
    simpa only [hsum_nn.isSelfAdjoint.star_eq] using star_mul_self_nonneg (x + y)
  rw [(CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff hx hx4).mpr
        ((CStarAlgebra.cuntzEquiv_mul_self hx).trans (CStarAlgebra.cuntzEquiv_mul_self hx2)),
    (CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff hy hy4).mpr
      ((CStarAlgebra.cuntzEquiv_mul_self hy).trans (CStarAlgebra.cuntzEquiv_mul_self hy2)),
    (CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff hsum_nn hsum_sq).mpr
      (CStarAlgebra.cuntzEquiv_mul_self hsum_nn),
    CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.ofLevelOne_def, ← CuntzSemigroup.mk_blockSum,
    CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.mk_le_mk_iff]; intro ε hε
  let V : CStarMatrix (Fin 2) (Fin 1) A :=
    CStarMatrix.ofMatrix (Matrix.of fun i _ ↦ if i.1 = 0 then x else y)
  let Smat : CStarMatrix (Fin 1) (Fin 1) A :=
    CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ (x + y) * (x + y))
  let Bmat : CStarMatrix (Fin 2) (Fin 2) A :=
    CStarMatrix.ofMatrix (Matrix.finBlockDiag (Matrix.of fun _ _ : Fin 1 ↦ (x * x) * (x * x))
      (Matrix.of fun _ _ : Fin 1 ↦ (y * y) * (y * y)))
  have hb00 : Bmat 0 0 = (x * x) * (x * x) := rfl; have hb01 : Bmat 0 1 = 0 := rfl
  have hb10 : Bmat 1 0 = 0 := rfl; have hb11 : Bmat 1 1 = (y * y) * (y * y) := rfl
  have hprod : V * Smat * V.conjTranspose - Bmat = 0 := by
    have hsq_sum : (x + y) * (x + y) = x * x + y * y := by
      rw [add_mul, mul_add, mul_add, hxy, hyx, add_zero, zero_add]
    have hxy3 : x * (y * (y * y)) = 0 := by rw [← mul_assoc x y, hxy, zero_mul]
    have hyx3 : y * (x * (x * x)) = 0 := by rw [← mul_assoc y x, hyx, zero_mul]
    have hxyx : x * (y * (y * x)) = 0 := by rw [← mul_assoc x y, hxy, zero_mul]
    have hyxy : y * (x * (x * y)) = 0 := by rw [← mul_assoc y x, hyx, zero_mul]
    have hxxxy : x * (x * (x * y)) = 0 := by rw [hxy, mul_zero, mul_zero]
    have hyyyx : y * (y * (y * x)) = 0 := by rw [hyx, mul_zero, mul_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
        CStarMatrix.zero_apply, Fin.sum_univ_one, Fin.zero_eta, Fin.mk_one, hb00, hb01, hb10, hb11]
      simp only [V, Smat, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        ↓reduceIte, one_ne_zero, hsq_sum, hx_sa, hy_sa]
      simp [mul_add, add_mul, mul_assoc, hxy3, hyx3, hxyx, hyxy, hxxxy, hyyyx]
  let V' : CStarMatrix
    (Fin ((MatrixPositive.ofLevelOne ((x * x) * (x * x)) hx4).blockSum
      (MatrixPositive.ofLevelOne ((y * y) * (y * y)) hy4)).size)
    (Fin (MatrixPositive.ofLevelOne ((x + y) * (x + y)) hsum_sq).size) A := V
  refine ⟨V', ?_⟩; change ‖V * Smat * V.conjTranspose - Bmat‖ < ε; rw [hprod, norm_zero]; exact hε

/-- Cut-down subadditivity $\langle (a + b - (\varepsilon_1 + \varepsilon_2))_+ \rangle \le
\langle (a - \varepsilon_1)_+ \rangle + \langle (b - \varepsilon_2)_+ \rangle$. -/
theorem CuntzSemigroup.ofLevelOne_cutDown_add_le {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (ε₁ + ε₂) (a + b))
        (CStarAlgebra.cutDown_nonneg (ε₁ + ε₂) (a + b)) ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε₁ a) (CStarAlgebra.cutDown_nonneg ε₁ a) +
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε₂ b) (CStarAlgebra.cutDown_nonneg ε₂ b) := by
  have hnorm : ‖(a + b) - (CStarAlgebra.cutDown ε₁ a + CStarAlgebra.cutDown ε₂ b)‖ ≤ ε₁ + ε₂ := by
    rw [show (a + b) - (CStarAlgebra.cutDown ε₁ a + CStarAlgebra.cutDown ε₂ b) =
      -(CStarAlgebra.cutDown ε₁ a - a) - (CStarAlgebra.cutDown ε₂ b - b) by abel]
    have htri : ‖-(CStarAlgebra.cutDown ε₁ a - a) - (CStarAlgebra.cutDown ε₂ b - b)‖ ≤
        ‖CStarAlgebra.cutDown ε₁ a - a‖ + ‖CStarAlgebra.cutDown ε₂ b - b‖ := by
      simpa only [norm_neg] using
        norm_sub_le (-(CStarAlgebra.cutDown ε₁ a - a)) (CStarAlgebra.cutDown ε₂ b - b)
    exact htri.trans (add_le_add (CStarAlgebra.norm_cutDown_sub_self_le ha hε₁)
      (CStarAlgebra.norm_cutDown_sub_self_le hb hε₂))
  exact ((CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ _).mpr
    (cuntzSubequiv_cutDown_of_norm_sub_le (add_nonneg ha hb)
      (add_nonneg (CStarAlgebra.cutDown_nonneg ε₁ a) (CStarAlgebra.cutDown_nonneg ε₂ b))
      (add_nonneg hε₁ hε₂) hnorm)).trans (CuntzSemigroup.ofLevelOne_add_le _ _)

/-- Perturbed cut-down subadditivity under $\|c - (a + b)\| \le \delta$. -/
theorem CuntzSemigroup.ofLevelOne_cutDown_le_add_of_norm_sub_le {c a b : A}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) {δ ε₁ ε₂ : ℝ}
    (hδ : 0 ≤ δ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hcab : ‖c - (a + b)‖ ≤ δ) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (δ + ε₁ + ε₂) c)
        (CStarAlgebra.cutDown_nonneg (δ + ε₁ + ε₂) c) ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε₁ a) (CStarAlgebra.cutDown_nonneg ε₁ a) +
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε₂ b) (CStarAlgebra.cutDown_nonneg ε₂ b) := by
  have hnorm : ‖c - (CStarAlgebra.cutDown ε₁ a + CStarAlgebra.cutDown ε₂ b)‖ ≤ δ + ε₁ + ε₂ := by
    rw [show c - (CStarAlgebra.cutDown ε₁ a + CStarAlgebra.cutDown ε₂ b) =
      (c - (a + b)) - (CStarAlgebra.cutDown ε₁ a - a) - (CStarAlgebra.cutDown ε₂ b - b) by abel]
    exact ((norm_sub_le ((c - (a + b)) - (CStarAlgebra.cutDown ε₁ a - a))
      (CStarAlgebra.cutDown ε₂ b - b)).trans
        (add_le_add (norm_sub_le (c - (a + b)) (CStarAlgebra.cutDown ε₁ a - a)) le_rfl)).trans
      (add_le_add (add_le_add hcab (CStarAlgebra.norm_cutDown_sub_self_le ha hε₁))
        (CStarAlgebra.norm_cutDown_sub_self_le hb hε₂))
  exact ((CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ _).mpr
    (cuntzSubequiv_cutDown_of_norm_sub_le hc
      (add_nonneg (CStarAlgebra.cutDown_nonneg ε₁ a) (CStarAlgebra.cutDown_nonneg ε₂ b))
      (add_nonneg (add_nonneg hδ hε₁) hε₂) hnorm)).trans (CuntzSemigroup.ofLevelOne_add_le _ _)

private lemma cuntzSubequiv_cutDown_cube {x : A} (hx : 0 ≤ x) {θ τ : ℝ} (hθ : 0 < θ)
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ ^ 3) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown θ x)
      (CStarAlgebra.cutDown τ (x * x * x)) := by
  have hx_sa : IsSelfAdjoint x := hx.isSelfAdjoint
  let g : ℝ → ℝ := fun t ↦ CStarAlgebra.cutFun τ (max t 0 ^ (3 : ℝ))
  have hg_c : Continuous g := (CStarAlgebra.continuous_cutFun τ).comp
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ .inr (by norm_num))
  have hg0 : g 0 = 0 := by simp [g, CStarAlgebra.cutFun_zero_of_nonneg hτ]
  have hcube_cut : CStarAlgebra.cutDown τ (x * x * x) = cfcₙ g x := by
    rw [CStarAlgebra.cutDown_def, ← cfcₙ_cube_eq_mul_three hx,
      ← cfcₙ_comp (CStarAlgebra.cutFun τ) (fun t : ℝ ↦ max t 0 ^ (3 : ℝ)) x
        (CStarAlgebra.continuous_cutFun τ).continuousOn (CStarAlgebra.cutFun_zero_of_nonneg hτ)
        ((continuous_id.max continuous_const).rpow_const fun _ ↦ .inr (by norm_num)).continuousOn
        (by simp) hx_sa]; rfl
  intro ε hε
  let ψ : ℝ → ℝ :=
    fun t ↦ Real.sqrt (max (CStarAlgebra.cutFun θ t - ε / 2) 0 / max (g t) ((ε / 2) ^ 3))
  have hden (t : ℝ) : 0 < max (g t) ((ε / 2) ^ 3) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hψ_c : Continuous ψ := Real.continuous_sqrt.comp <|
    Continuous.div (((CStarAlgebra.continuous_cutFun θ).sub continuous_const).max continuous_const)
      (hg_c.max continuous_const) fun t ↦ (hden t).ne'
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]; rw [CStarAlgebra.cutFun_zero_of_nonneg hθ.le, max_eq_right (by linarith), zero_div,
      Real.sqrt_zero]
  have hd_sa : IsSelfAdjoint (cfcₙ ψ x) := .cfcₙ
  refine ⟨cfcₙ ψ x, ?_⟩
  rw [hd_sa.star_eq, hcube_cut, CStarAlgebra.cutDown_def,
    ← cfcₙ_mul ψ g x hψ_c.continuousOn hψ0 hg_c.continuousOn hg0,
    ← cfcₙ_mul (fun t ↦ ψ t * g t) ψ x (hψ_c.mul hg_c).continuousOn (by simp [hψ0])
      hψ_c.continuousOn hψ0,
    ← cfcₙ_sub (fun t ↦ ψ t * g t * ψ t) (CStarAlgebra.cutFun θ) x
      ((hψ_c.mul hg_c).mul hψ_c).continuousOn (by simp [hψ0])
      (CStarAlgebra.continuous_cutFun θ).continuousOn (CStarAlgebra.cutFun_zero_of_nonneg hθ.le)]
  refine norm_cfcₙ_lt fun t ht ↦ ?_
  have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg x hx t ht
  rw [show ψ t * g t * ψ t = (ψ t * ψ t) * g t by ring,
    Real.mul_self_sqrt (div_nonneg (le_max_right _ _) (hden t).le)]
  by_cases ht_cut : CStarAlgebra.cutFun θ t ≤ ε / 2
  · rw [max_eq_right (by linarith), zero_div, zero_mul, zero_sub, norm_neg,
      Real.norm_of_nonneg (CStarAlgebra.cutFun_nonneg θ t)]; linarith
  · push Not at ht_cut
    have ht_gt : θ + ε / 2 < t := by
      rw [CStarAlgebra.cutFun_apply] at ht_cut
      by_cases h1 : t ≤ θ
      · rw [max_eq_right (by linarith)] at ht_cut; linarith
      · push Not at h1; rw [max_eq_left (by linarith)] at ht_cut; linarith
    have hg_ge : (ε / 2) ^ 3 ≤ g t := by
      have hg_eq : g t = max (t ^ 3 - τ) 0 := by
        dsimp [g]; rw [CStarAlgebra.cutFun_apply, max_eq_left ht0,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hg_eq]; refine le_trans ?_ (le_max_left _ _)
      have hcube : (θ + ε / 2) ^ 3 < t ^ 3 := pow_lt_pow_left₀ ht_gt (by positivity) (by norm_num)
      have hexp : (θ + ε / 2) ^ 3 =
          θ ^ 3 + 3 * θ ^ 2 * (ε / 2) + 3 * θ * (ε / 2) ^ 2 + (ε / 2) ^ 3 := by ring
      have hpos1 : 0 ≤ 3 * θ ^ 2 * (ε / 2) + 3 * θ * (ε / 2) ^ 2 := by positivity
      linarith
    rw [max_eq_left (by linarith : 0 ≤ CStarAlgebra.cutFun θ t - ε / 2), max_eq_left hg_ge,
      div_mul_cancel₀ _ (lt_of_lt_of_le (by positivity) hg_ge).ne', Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hε)

/-- Functional cut-down commutes with forming diagonal `CStarMatrix` elements. -/
theorem cutDown_ofMatrix_diagonal {r : ℕ} (f : Fin r → A) (hf : ∀ i, 0 ≤ f i)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    CStarAlgebra.cutDown τ (CStarMatrix.ofMatrix (Matrix.diagonal f)) =
      CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ CStarAlgebra.cutDown τ (f i)) := by
  classical
  have horth {i j : Fin r} (hij : i ≠ j) : singleDiagHom i (f i) * singleDiagHom j (f j) = 0 := by
    ext p q; simp only [singleDiagHom, NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk,
      CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply,
      CStarMatrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hij.symm]
    · simp [hik]
  have hsa (i : Fin r) : IsSelfAdjoint (singleDiagHom i (f i)) :=
    (hf i).isSelfAdjoint.map (singleDiagHom i)
  have hsum : ∀ s : Finset (Fin r),
      cfcₙ (CStarAlgebra.cutFun τ) (∑ i ∈ s, singleDiagHom i (f i)) =
        ∑ i ∈ s, singleDiagHom i (cfcₙ (CStarAlgebra.cutFun τ) (f i)) := fun s ↦
    Finset.induction_on s (by simp) fun i s his ih ↦ by
      have hsa_s : IsSelfAdjoint (∑ j ∈ s, singleDiagHom j (f j)) :=
        Finset.sum_induction _ IsSelfAdjoint (fun _ _ ha hb ↦ ha.add hb) (.zero _) fun j _ ↦ hsa j
      have hmul0 : singleDiagHom i (f i) * ∑ j ∈ s, singleDiagHom j (f j) = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j hj ↦ horth (fun h ↦ his (h ▸ hj))
      rw [Finset.sum_insert his, Finset.sum_insert his]
      exact (CStarAlgebra.cfcₙ_add_of_mul_eq_zero (hsa i) hsa_s hmul0
        (CStarAlgebra.continuous_cutFun τ) (CStarAlgebra.cutFun_zero_of_nonneg hτ)).trans
        (congrArg₂ (· + ·) (NonUnitalStarAlgHom.map_cfcₙ (singleDiagHom i)
          (CStarAlgebra.cutFun τ) (f i) (hf₀ := CStarAlgebra.cutFun_zero_of_nonneg hτ)).symm ih)
  have hdiag_eq (h : Fin r → A) :
      (CStarMatrix.ofMatrix (Matrix.diagonal h) : CStarMatrix (Fin r) (Fin r) A) =
        ∑ i : Fin r, singleDiagHom i (h i) := by
    ext p q; simp only [CStarMatrix.ofMatrix_apply, CStarMatrix.sum_apply, singleDiagHom,
      NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk, Matrix.single_apply]
    rw [Finset.sum_eq_single p (fun i _ hip ↦ by simp [hip]) (by simp)]
    by_cases hpq : p = q <;> simp [hpq]
  rw [CStarAlgebra.cutDown_def, hdiag_eq f, hsum Finset.univ, hdiag_eq]; rfl

/-- Quantitative approximate-orthogonality superadditivity in $\mathrm{W}(A)$: if $x_1, x_2 \in A_+$
satisfy $\|x_i\| \le 1$ and $8 \|x_1 x_2\| + 2 \mu \le \theta^3$, then
$\langle (x_1 - \theta)_+ \rangle + \langle (x_2 - \theta)_+ \rangle \le
\langle ((x_1 + x_2) - \mu)_+ \rangle$. -/
theorem CuntzSemigroup.ofLevelOne_cutDown_add_le_of_norm_mul_le {x₁ x₂ : A}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (h1 : ‖x₁‖ ≤ 1) (h2 : ‖x₂‖ ≤ 1)
    {μ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 0 < θ) (hbound : 8 * ‖x₁ * x₂‖ + 2 * μ ≤ θ ^ 3) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ x₁) (CStarAlgebra.cutDown_nonneg θ x₁) +
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ x₂) (CStarAlgebra.cutDown_nonneg θ x₂) ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown μ (x₁ + x₂))
        (CStarAlgebra.cutDown_nonneg μ (x₁ + x₂)) := by
  let τ : ℝ := 8 * ‖x₁ * x₂‖ + 2 * μ
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hx₁_sa : star x₁ = x₁ := hx₁.isSelfAdjoint.star_eq
  have hx₂_sa : star x₂ = x₂ := hx₂.isSelfAdjoint.star_eq
  have hx₁_3 : 0 ≤ x₁ * x₁ * x₁ := by
    rw [← cfcₙ_cube_eq_mul_three hx₁]
    exact cfcₙ_nonneg fun t _ ↦ Real.rpow_nonneg (le_max_right t 0) 3
  have hx₂_3 : 0 ≤ x₂ * x₂ * x₂ := by
    rw [← cfcₙ_cube_eq_mul_three hx₂]
    exact cfcₙ_nonneg fun t _ ↦ Real.rpow_nonneg (le_max_right t 0) 3
  let f3 : Fin 2 → A := ![x₁ * x₁ * x₁, x₂ * x₂ * x₂]
  have hf3 (i : Fin 2) : 0 ≤ f3 i := by fin_cases i <;> assumption
  let D3 : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.ofMatrix (Matrix.diagonal f3)
  let V : CStarMatrix (Fin 2) (Fin 1) A :=
    CStarMatrix.ofMatrix (Matrix.of fun i _ ↦ if i.1 = 0 then x₁ else x₂)
  have hV_sq : ‖V‖ ^ 2 ≤ 2 := by
    rw [← CStarMatrix.norm_conjTranspose_mul V, show V.conjTranspose * V =
      CStarMatrix.ofMatrix (Matrix.single 0 0 (x₁ * x₁ + x₂ * x₂)) by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [V, CStarMatrix.mul_apply, Fin.sum_univ_two, hx₁_sa, hx₂_sa]]
    exact (norm_ofMatrix_single_le 0 0 _).trans
      (((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans
        (by nlinarith [norm_nonneg x₁, norm_nonneg x₂]))
  let M_sum : CStarMatrix (Fin 1) (Fin 1) A := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ x₁ + x₂)
  let M_cut : CStarMatrix (Fin 1) (Fin 1) A :=
    CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ CStarAlgebra.cutDown μ (x₁ + x₂))
  have hdiff1 : ‖D3 - V * M_sum * V.conjTranspose‖ ≤ 8 * ‖x₁ * x₂‖ := by
    have h21 : ‖x₂ * x₁‖ = ‖x₁ * x₂‖ := by rw [← norm_star (x₂ * x₁), star_mul, hx₁_sa, hx₂_sa]
    have hx₁_x₁₂ : ‖x₁ * (x₁ * x₂)‖ ≤ ‖x₁ * x₂‖ :=
      (norm_mul_le x₁ (x₁ * x₂)).trans (mul_le_of_le_one_left (norm_nonneg _) h1)
    have hx₁₂_x₂ : ‖(x₁ * x₂) * x₂‖ ≤ ‖x₁ * x₂‖ :=
      (norm_mul_le (x₁ * x₂) x₂).trans (mul_le_of_le_one_right (norm_nonneg _) h2)
    have hx₂₁_x₁ : ‖(x₂ * x₁) * x₁‖ ≤ ‖x₁ * x₂‖ :=
      (norm_mul_le (x₂ * x₁) x₁).trans
        ((mul_le_of_le_one_right (norm_nonneg _) h1).trans_eq h21)
    have hx₂_x₂₁ : ‖x₂ * (x₂ * x₁)‖ ≤ ‖x₁ * x₂‖ :=
      (norm_mul_le x₂ (x₂ * x₁)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) h2).trans_eq h21)
    have hentry (i j : Fin 2) : ‖(D3 - V * M_sum * V.conjTranspose) i j‖ ≤ 2 * ‖x₁ * x₂‖ := by
      fin_cases i <;> fin_cases j <;>
        simp only [D3, V, f3, M_sum, CStarMatrix.sub_apply, CStarMatrix.mul_apply,
          CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply,
          Matrix.of_apply, Fin.sum_univ_one, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
          ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          hx₁_sa, hx₂_sa]
      · rw [show x₁ * x₁ * x₁ - x₁ * (x₁ + x₂) * x₁ = -((x₁ * x₂) * x₁) by noncomm_ring, norm_neg]
        exact (norm_mul_le (x₁ * x₂) x₁).trans
          (mul_le_of_le_one_right (norm_nonneg _) h1 |>.trans (by linarith [norm_nonneg (x₁ * x₂)]))
      · rw [show 0 - x₁ * (x₁ + x₂) * x₂ = -(x₁ * (x₁ * x₂) + (x₁ * x₂) * x₂) by noncomm_ring,
          norm_neg]
        exact (norm_add_le _ _).trans (by linarith)
      · rw [show 0 - x₂ * (x₁ + x₂) * x₁ = -((x₂ * x₁) * x₁ + x₂ * (x₂ * x₁)) by noncomm_ring,
          norm_neg]
        exact (norm_add_le _ _).trans (by linarith)
      · rw [show x₂ * x₂ * x₂ - x₂ * (x₁ + x₂) * x₂ = -((x₂ * x₁) * x₂) by noncomm_ring, norm_neg]
        exact (norm_mul_le (x₂ * x₁) x₂).trans
          ((mul_le_of_le_one_right (norm_nonneg _) h2).trans (by
            rw [h21]; linarith [norm_nonneg (x₁ * x₂)]))
    exact (norm_cstarMatrix_rect_le_sum_entry _).trans
      ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans_eq
        (by norm_num; ring))
  have hdiff2 : ‖V * M_sum * V.conjTranspose - V * M_cut * V.conjTranspose‖ ≤ 2 * μ := by
    have hmat : ‖M_sum - M_cut‖ ≤ μ := by
      rw [show M_sum - M_cut = CStarMatrix.ofMatrix
        (Matrix.single 0 0 (-(CStarAlgebra.cutDown μ (x₁ + x₂) - (x₁ + x₂)))) by
          ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          simp [M_sum, M_cut]]
      exact (norm_ofMatrix_single_le 0 0 _).trans ((norm_neg _).trans_le
        (CStarAlgebra.norm_cutDown_sub_self_le (add_nonneg hx₁ hx₂) hμ))
    rw [show V * M_sum * V.conjTranspose - V * M_cut * V.conjTranspose =
      V * (M_sum - M_cut) * V.conjTranspose by
        ext i j; simp [CStarMatrix.sub_apply, CStarMatrix.mul_apply, mul_sub, sub_mul]]
    calc ‖V * (M_sum - M_cut) * V.conjTranspose‖
        ≤ ‖V‖ * ‖M_sum - M_cut‖ * ‖V.conjTranspose‖ :=
          (CStarMatrix.norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (CStarMatrix.norm_mul_le _ _) (norm_nonneg V.conjTranspose))
      _ = ‖V‖ ^ 2 * ‖M_sum - M_cut‖ := by rw [CStarMatrix.norm_conjTranspose]; ring
      _ ≤ 2 * μ := mul_le_mul hV_sq hmat (norm_nonneg _) (by norm_num)
  have hVC_nn : 0 ≤ V * M_cut * V.conjTranspose := cstarMatrix_conjugate_nonneg
    (MatrixPositive.nonneg_ofMatrix_finOne (CStarAlgebra.cutDown_nonneg μ (x₁ + x₂))) V
  have htot : ‖D3 - V * M_cut * V.conjTranspose‖ ≤ τ := by
    rw [show D3 - V * M_cut * V.conjTranspose = (D3 - V * M_sum * V.conjTranspose) +
      (V * M_sum * V.conjTranspose - V * M_cut * V.conjTranspose) by abel]
    exact (norm_add_le _ _).trans (add_le_add hdiff1 hdiff2)
  have hsub1 : CStarAlgebra.CuntzSubequiv
      (CStarAlgebra.cutDown τ (CStarMatrix.ofMatrix (Matrix.diagonal f3)))
      (V * M_cut * V.conjTranspose) :=
    cuntzSubequiv_cutDown_of_norm_sub_le
      (MatrixPositive.nonneg_ofMatrix_diagonal hf3) hVC_nn hτ htot
  rw [cutDown_ofMatrix_diagonal f3 hf3 hτ] at hsub1
  have hsum_theta :
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ x₁) (CStarAlgebra.cutDown_nonneg θ x₁) +
        CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ x₂) (CStarAlgebra.cutDown_nonneg θ x₂) ≤
      CuntzSemigroup.ofMatrixPos
        (CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ CStarAlgebra.cutDown τ (f3 i)))
        (MatrixPositive.nonneg_ofMatrix_diagonal fun i ↦ CStarAlgebra.cutDown_nonneg τ (f3 i)) := by
    rw [show CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ x₁)
            (CStarAlgebra.cutDown_nonneg θ x₁) +
          CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ x₂)
            (CStarAlgebra.cutDown_nonneg θ x₂) =
        ∑ i : Fin 2, CuntzSemigroup.ofLevelOne
          (![CStarAlgebra.cutDown θ x₁, CStarAlgebra.cutDown θ x₂] i)
          (by fin_cases i <;> exact CStarAlgebra.cutDown_nonneg θ _) by rw [Fin.sum_univ_two]; rfl,
      ← CuntzSemigroup.sum_ofLevelOne (fun i : Fin 2 ↦ CStarAlgebra.cutDown τ (f3 i))
          (fun i ↦ CStarAlgebra.cutDown_nonneg τ (f3 i))]
    refine Finset.sum_le_sum fun i _ ↦ (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ _).mpr ?_
    fin_cases i <;> exact cuntzSubequiv_cutDown_cube ‹_› hθ hτ hbound
  have hVC_le : CuntzSemigroup.ofMatrixPos (V * M_cut * V.conjTranspose) hVC_nn ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown μ (x₁ + x₂))
        (CStarAlgebra.cutDown_nonneg μ (x₁ + x₂)) := by
    rw [CuntzSemigroup.ofMatrixPos_def, CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.mk_le_mk_iff]
    intro ε hε; refine ⟨V, ?_⟩
    change ‖V * M_cut * V.conjTranspose - V * M_cut * V.conjTranspose‖ < ε
    rw [sub_self, norm_zero]; exact hε
  exact hsum_theta.trans (((CuntzSemigroup.ofMatrixPos_le_ofMatrixPos_iff _ hVC_nn).mpr hsub1).trans
    hVC_le)

end SubadditivityNonUnital

end Papers.arxiv_2101_09881
