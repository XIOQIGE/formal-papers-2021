module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yuanshao Zhu, James J. Q. Yu,
   "Resource-constrained Federated Edge Learning with Heterogeneous Data: Formulation and
   Analysis", arXiv:2110.07567, https://arxiv.org/abs/2110.07567. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2110_07567.Defs
public import Papers.arxiv_2110_07567.LBFGS
import CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strongly Convex Convergence Analysis: Sampling Variance & Theorem 1 (arXiv:2110.07567)

Formalizes the analytic smoothness/strong-convexity inequalities (building directly on
`CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv` and
`CslibFrontier.Foundations.Analysis.Convex.FirstOrder`), exact finite-population
sampling-without-replacement unbiasedness and variance with `β(b) = (n - b) / (b (n - 1))`,
**Theorem 1** (`main.tex:461-470`, Proof `main.tex:819-860`) in both finite-horizon and
asymptotic (`T → ∞`) forms, its end-to-end instantiation with **Lemma 1**, and the
`κ = Λ / λ` variant from `main.tex:833-847` together with a 2D sharpness witness.

## Main results

- `descent_lemma_of_isSmooth`, `polyak_lojasiewicz_of_strongConvexOn`,
  `cocoercivity_of_convex_isSmooth`
- `uniformBatchPMF`, `batchExpect_batchGrad_eq`, `batchExpect_norm_sq_sub_eq`
- `contraction_factor_mem_Ico`
- `theorem_1_strongly_convex` (Theorem 1, `main.tex:461-470`)
- `theorem_1_strongly_convex_asymptotic` (`T → ∞` limit & `limsup` bound, `main.tex:466`)
- `theorem_1_fim_lbfgs_end_to_end` (end-to-end wiring with Lemma 1)
- `theorem_1_without_component_convexity` (`κ`-factor variant, `main.tex:833-847`)
- `theorem_1_component_convexity_sharp` (2D sharpness counterexample without component convexity)
-/

public section

namespace Papers.arxiv_2110_07567

open scoped BigOperators RealInnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### 1. Analytic Smoothness, Polyak–Łojasiewicz & Co-coercivity Inequalities -/

/-- Quadratic upper descent lemma for a `Λ`-smooth function `f : ℝ^d → ℝ` (`main.tex:424-431`,
Eqs. (12)–(13) with the standard quadratic term `(Λ / 2) ‖y - x‖²`), derived directly from
`CslibFrontier`'s `image_le_of_lipschitzWith_hasFDerivAt`. -/
public theorem descent_lemma_of_isSmooth {d : ℕ} {Λ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmooth Λ f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (Λ : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  rcases isSmooth_iff.mp hf with ⟨hdiff, hlip⟩
  let f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun z ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f z)
  have hf' : ∀ z, HasFDerivAt f (f' z) z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt).mp (hdiff z).hasGradientAt
  have hlip' : LipschitzWith Λ f' := by
    have hiso : LipschitzWith 1 (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).isometry.lipschitzWith
    simpa [f'] using hiso.comp hlip
  have hdesc := image_le_of_lipschitzWith_hasFDerivAt hf' hlip' x y
  simpa [f', InnerProductSpace.toDual_apply_apply] using hdesc

/-- Polyak–Łojasiewicz inequality `2 λ (f(ω) - f(ω^*)) ≤ ‖∇ f(ω)‖²` for a differentiable
`λ`-strongly convex function `f` (`λ > 0`) with minimizer `ω^*`. -/
public theorem polyak_lojasiewicz_of_strongConvexOn {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : StrongConvexOn Set.univ lam f)
    (hdiff : Differentiable ℝ f) {wStar : EuclideanSpace ℝ (Fin d)}
    (w : EuclideanSpace ℝ (Fin d)) :
    2 * lam * (f w - f wStar) ≤ ‖gradient f w‖ ^ 2 := by
  have hsc := hconv.add_inner_add_le_of_hasGradientAt (Set.mem_univ w) (Set.mem_univ wStar)
    (hdiff w).hasGradientAt
  set g : EuclideanSpace ℝ (Fin d) := gradient f w
  set u : EuclideanSpace ℝ (Fin d) := wStar - w
  have hsq_nonneg : 0 ≤ ‖u + lam⁻¹ • g‖ ^ 2 := sq_nonneg _
  have hexp : ‖u + lam⁻¹ • g‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * lam⁻¹ * ⟪g, u⟫ + (lam⁻¹) ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam),
      real_inner_smul_right, real_inner_comm u g]
    ring
  have hquad : -(‖g‖ ^ 2 / (2 * lam)) ≤ ⟪g, u⟫ + lam / 2 * ‖u‖ ^ 2 := by
    have hmul : 0 ≤ (lam / 2) * ‖u + lam⁻¹ • g‖ ^ 2 :=
      mul_nonneg (by positivity) hsq_nonneg
    rw [hexp] at hmul
    have halg : (lam / 2) * (‖u‖ ^ 2 + 2 * lam⁻¹ * ⟪g, u⟫ + (lam⁻¹) ^ 2 * ‖g‖ ^ 2) =
        (⟪g, u⟫ + lam / 2 * ‖u‖ ^ 2) + ‖g‖ ^ 2 / (2 * lam) := by
      field_simp [ne_of_gt hlam]
      ring
    linarith
  have hdiff_le : f w - f wStar ≤ ‖g‖ ^ 2 / (2 * lam) := by linarith
  have h2lam : 0 < 2 * lam := by linarith
  have hmul := (le_div_iff₀ h2lam).mp hdiff_le
  linarith

/-- Baillon–Haddad co-coercivity at a reference point `y` for any convex `Λ`-smooth function `g`:
`‖∇ g(x) - ∇ g(y)‖² ≤ 2 Λ (g(x) - g(y) - ⟨∇ g(y), x - y⟩)`. -/
public theorem cocoercivity_of_convex_isSmooth {d : ℕ} {Λ : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : ConvexOn ℝ Set.univ g) (hsmooth : IsSmooth Λ g)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient g x - gradient g y‖ ^ 2 ≤
      2 * (Λ : ℝ) * (g x - g y - ⟪gradient g y, x - y⟫) := by
  rcases isSmooth_iff.mp hsmooth with ⟨hdiff, hlip⟩
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ g z - g y - ⟪gradient g y, z - y⟫
  let h' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun z ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient g z - gradient g y)
  have hh_nonneg : ∀ z, 0 ≤ h z := fun z ↦ by
    have hcv := hconv.add_inner_le_of_hasGradientAt (Set.mem_univ y) (Set.mem_univ z)
      (hdiff y).hasGradientAt
    dsimp only [h]
    linarith
  have hh_fderiv : ∀ z, HasFDerivAt h (h' z) z := fun z ↦ by
    have hg : HasFDerivAt g
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient g z)) z :=
      (hasGradientAt_iff_hasFDerivAt).mp (hdiff z).hasGradientAt
    have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ g y)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) z :=
      hasFDerivAt_const (g y) z
    have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪gradient g y, u - y⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient g y)) z := by
      have hid : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u - y)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
        (hasFDerivAt_id (𝕜 := ℝ) z).sub_const y
      have hdual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (gradient g y)).hasFDerivAt (x := z - y)
      convert hdual.comp z hid using 1
      · funext u
        exact (InnerProductSpace.toDual_apply_apply (x := gradient g y) (y := u - y)).symm
      · simp
    have hcomb := (hg.sub hc).sub hlin
    have hclm : h' z =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient g z) - 0) -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient g y) := by
      ext v
      simp [h']
    rw [hclm]
    exact hcomb
  have hh_lip : LipschitzWith Λ h' := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    have hdist : dist (h' u) (h' v) = dist (gradient g u) (gradient g v) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : h' u - h' v =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            (gradient g u - gradient g v) := by
        ext w
        simp [h']
      rw [hsub, LinearIsometryEquiv.norm_map]
    rw [hdist]
    exact lipschitzWith_iff_dist_le_mul.mp hlip u v
  have hbound := norm_sq_le_of_lipschitzWith_hasFDerivAt hh_fderiv hh_lip hh_nonneg x
  have hnorm : ‖h' x‖ = ‖gradient g x - gradient g y‖ :=
    LinearIsometryEquiv.norm_map _ _
  rwa [hnorm] at hbound

/-- First-order optimality: a function attaining a global minimum at `wStar`
has zero gradient `gradient f wStar = 0`. -/
public theorem gradient_eq_zero_of_isMin {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : ∀ w, f wStar ≤ f w) :
    gradient f wStar = 0 := by
  have hloc : IsLocalMin f wStar := Filter.Eventually.of_forall hmin
  have hf0 : fderiv ℝ f wStar = 0 := IsLocalMin.fderiv_eq_zero hloc
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  ext v
  rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hf0]
  simp

/-- Gradient of the finite-sum objective `fullObjective f_i` equals the average of the
component gradients. -/
public theorem gradient_fullObjective {n d : ℕ}
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hdiff : ∀ i, Differentiable ℝ (f_i i)) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (fullObjective f_i) w = ((n : ℝ))⁻¹ • ∑ i : Fin n, gradient (f_i i) w := by
  have hhas : HasGradientAt (fullObjective f_i)
      (((n : ℝ))⁻¹ • ∑ i : Fin n, gradient (f_i i) w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum : HasFDerivAt (fun u ↦ ∑ i : Fin n, f_i i u)
        (∑ i : Fin n, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (f_i i) w))
        w := by
      have h := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
        (hasGradientAt_iff_hasFDerivAt).mp (hdiff i w).hasGradientAt
      convert h using 1
      funext u
      simp [Finset.sum_apply]
    have hsmul : HasFDerivAt (fullObjective f_i)
        (((n : ℝ))⁻¹ • ∑ i : Fin n,
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (f_i i) w)) w := by
      have hfun : fullObjective f_i = fun u ↦ ((n : ℝ))⁻¹ * ∑ i : Fin n, f_i i u := by
        funext u; exact fullObjective_apply f_i u
      rw [hfun]
      exact hsum.const_mul ((n : ℝ))⁻¹
    have hclm :
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (((n : ℝ))⁻¹ • ∑ i : Fin n, gradient (f_i i) w) =
          ((n : ℝ))⁻¹ • ∑ i : Fin n,
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (f_i i) w) := by
      ext v
      simp
    rw [hclm]
    exact hsmul
  exact hhas.gradient

private lemma fullObjective_isSmooth {n d : ℕ} (hn : 1 ≤ n) {Λ : ℝ≥0}
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hcomp_smooth : ∀ i, IsSmooth Λ (f_i i)) :
    IsSmooth Λ (fullObjective f_i) := by
  have hcomp_diff : ∀ i, Differentiable ℝ (f_i i) := fun i ↦ (isSmooth_iff.mp (hcomp_smooth i)).1
  have hcomp_lip : ∀ i, LipschitzWith Λ (gradient (f_i i)) :=
    fun i ↦ (isSmooth_iff.mp (hcomp_smooth i)).2
  have hf_diff : Differentiable ℝ (fullObjective f_i) := fun w ↦ by
    have hfun : fullObjective f_i = fun u ↦ ((n : ℝ))⁻¹ * ∑ i : Fin n, f_i i u := by
      funext u; exact fullObjective_apply f_i u
    rw [hfun]
    have hsum : DifferentiableAt ℝ (fun u ↦ ∑ i : Fin n, f_i i u) w := by
      have h := DifferentiableAt.sum (u := Finset.univ) fun i _ ↦ hcomp_diff i w
      convert h using 1
      funext u
      simp [Finset.sum_apply]
    exact hsum.const_mul ((n : ℝ))⁻¹
  rw [isSmooth_iff]
  refine ⟨hf_diff, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [gradient_fullObjective f_i hcomp_diff x, gradient_fullObjective f_i hcomp_diff y,
    dist_eq_norm, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc ((n : ℝ))⁻¹ * ‖∑ i : Fin n, (gradient (f_i i) x - gradient (f_i i) y)‖
      ≤ ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) x - gradient (f_i i) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((n : ℝ))⁻¹ * ∑ _i : Fin n, (Λ : ℝ) * dist x y := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        simpa [dist_eq_norm] using lipschitzWith_iff_dist_le_mul.mp (hcomp_lip i) x y
    _ = (Λ : ℝ) * dist x y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hn_pos]

/-! ### 2. Uniform Mini-Batch Sampling Without Replacement & Exact Variance `β(b)` -/

/-- Nonemptiness of `Batch n b` whenever `b ≤ n`. -/
public theorem batch_nonempty {n b : ℕ} (hbn : b ≤ n) : Nonempty (Batch n b) := by
  have hpos : 0 < ((Finset.univ : Finset (Fin n)).powersetCard b).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hbn
  rcases Finset.card_pos.mp hpos with ⟨S, hS⟩
  exact ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩⟩

/-- Uniform probability distribution over all size-`b` mini-batches drawn without replacement
from `Fin n`, reusing `Cslib.Probability.PMF.uniformOfFintype`. -/
public noncomputable def uniformBatchPMF {n b : ℕ} (hbn : b ≤ n) : PMF (Batch n b) :=
  let : Nonempty (Batch n b) := batch_nonempty hbn
  Cslib.Probability.PMF.uniformOfFintype (Batch n b)

private lemma card_batch (n b : ℕ) : Fintype.card (Batch n b) = Nat.choose n b := by
  have heq : (Finset.univ : Finset (Batch n b)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard b).card := by
    refine Finset.card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩
    · intro S₁ _ S₂ _ h
      exact Subtype.ext h
    · intro T hT
      exact ⟨⟨T, (Finset.mem_powersetCard.mp hT).2⟩, Finset.mem_univ _, rfl⟩
  rw [← Finset.card_univ, heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma uniformBatchPMF_toReal {n b : ℕ} (hbn : b ≤ n) (S : Batch n b) :
    (uniformBatchPMF hbn S).toReal = ((Nat.choose n b : ℝ))⁻¹ := by
  unfold uniformBatchPMF
  let : Nonempty (Batch n b) := batch_nonempty hbn
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, card_batch, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

private lemma card_batch_mem_one {n b : ℕ} (hb1 : 1 ≤ b) (i : Fin n) :
    (Finset.univ.filter fun S : Batch n b ↦ i ∈ S.1).card = Nat.choose (n - 1) (b - 1) := by
  have heq : (Finset.univ.filter fun S : Batch n b ↦ i ∈ S.1).card =
      (((Finset.univ : Finset (Fin n)).erase i).powersetCard (b - 1)).card := by
    refine Finset.card_bij (fun S _ ↦ S.1.erase i) ?_ ?_ ?_
    · intro S hS
      have hi : i ∈ S.1 := (Finset.mem_filter.mp hS).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · exact Finset.erase_subset_erase i (Finset.subset_univ _)
      · rw [Finset.card_erase_of_mem hi, S.2]
    · intro S₁ hS₁ S₂ hS₂ h
      have hi₁ : i ∈ S₁.1 := (Finset.mem_filter.mp hS₁).2
      have hi₂ : i ∈ S₂.1 := (Finset.mem_filter.mp hS₂).2
      apply Subtype.ext
      rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, h]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hsub, hcard⟩
      have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
      have hcard' : (insert i T).card = b := by
        rw [Finset.card_insert_of_notMem hiT, hcard]
        omega
      refine ⟨⟨insert i T, hcard'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_self i T⟩, ?_⟩
      exact Finset.erase_insert hiT
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private lemma card_batch_mem_two {n b : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter fun S : Batch n b ↦ i ∈ S.1 ∧ j ∈ S.1).card =
      if 2 ≤ b then Nat.choose (n - 2) (b - 2) else 0 := by
  split_ifs with hb2
  · have heq : (Finset.univ.filter fun S : Batch n b ↦ i ∈ S.1 ∧ j ∈ S.1).card =
        ((((Finset.univ : Finset (Fin n)).erase i).erase j).powersetCard (b - 2)).card := by
      refine Finset.card_bij (fun S _ ↦ (S.1.erase i).erase j) ?_ ?_ ?_
      · intro S hS
        rcases (Finset.mem_filter.mp hS).2 with ⟨hi, hj⟩
        have hj' : j ∈ S.1.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · exact Finset.erase_subset_erase j (Finset.erase_subset_erase i (Finset.subset_univ _))
        · rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, S.2]
          omega
      · intro S₁ hS₁ S₂ hS₂ h
        rcases (Finset.mem_filter.mp hS₁).2 with ⟨hi₁, hj₁⟩
        rcases (Finset.mem_filter.mp hS₂).2 with ⟨hi₂, hj₂⟩
        have hj₁' : j ∈ S₁.1.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₁⟩
        have hj₂' : j ∈ S₂.1.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₂⟩
        apply Subtype.ext
        have herase : S₁.1.erase i = S₂.1.erase i := by
          rw [← Finset.insert_erase hj₁', ← Finset.insert_erase hj₂', h]
        rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, herase]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hsub, hcard⟩
        have hjT : j ∉ T := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
        have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
        have hi_ins : i ∉ insert j T := by
          rw [Finset.mem_insert]
          push Not
          exact ⟨hij, hiT⟩
        have hcard' : (insert i (insert j T)).card = b := by
          rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjT, hcard]
          omega
        refine ⟨⟨insert i (insert j T), hcard'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i _,
            Finset.mem_insert_of_mem (Finset.mem_insert_self j T)⟩, ?_⟩
        rw [Finset.erase_insert hi_ins, Finset.erase_insert hjT]
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem hj_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ hmem
    rcases hmem with ⟨hi, hj⟩
    have hsub : ({i, j} : Finset (Fin n)) ⊆ S.1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi
      · rw [Finset.mem_singleton.mp hx']
        exact hj
    have h2 : 2 ≤ S.1.card := by
      calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
        _ ≤ S.1.card := Finset.card_le_card hsub
    omega

private lemma choose_one_ratio {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    ((Nat.choose (n - 1) (b - 1) : ℝ) / (Nat.choose n b : ℝ)) = (b : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := le_trans hb1 hbn
  have hnat : n * Nat.choose (n - 1) (b - 1) = Nat.choose n b * b := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (b - 1)
    rwa [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hb1] at h
  have hchoose_pos : (0 : ℝ) < (Nat.choose n b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  rw [div_eq_div_iff (ne_of_gt hchoose_pos) (ne_of_gt hn_pos)]
  have hcast : (n : ℝ) * (Nat.choose (n - 1) (b - 1) : ℝ) =
      (Nat.choose n b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  linarith

private lemma choose_two_ratio {n b : ℕ} (hn2 : 2 ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    ((if 2 ≤ b then (Nat.choose (n - 2) (b - 2) : ℝ) else 0) / (Nat.choose n b : ℝ)) =
      ((b : ℝ) * ((b : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose n b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    linarith
  split_ifs with hb2
  · have hnat1 : (n - 1) * Nat.choose (n - 2) (b - 2) = Nat.choose (n - 1) (b - 1) * (b - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (b - 2)
      rwa [show n - 2 + 1 = n - 1 by omega, show b - 2 + 1 = b - 1 by omega] at h
    have hnat2 : n * Nat.choose (n - 1) (b - 1) = Nat.choose n b * b := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (b - 1)
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hb1] at h
    have hnat : n * (n - 1) * Nat.choose (n - 2) (b - 2) =
        Nat.choose n b * (b * (b - 1)) := by
      calc n * (n - 1) * Nat.choose (n - 2) (b - 2)
          = n * ((n - 1) * Nat.choose (n - 2) (b - 2)) := by ring
        _ = n * (Nat.choose (n - 1) (b - 1) * (b - 1)) := by rw [hnat1]
        _ = (n * Nat.choose (n - 1) (b - 1)) * (b - 1) := by ring
        _ = (Nat.choose n b * b) * (b - 1) := by rw [hnat2]
        _ = Nat.choose n b * (b * (b - 1)) := by ring
    have hcast : (n : ℝ) * ((n : ℝ) - 1) * (Nat.choose (n - 2) (b - 2) : ℝ) =
        (Nat.choose n b : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) := by
      have hc : ((n * (n - 1) * Nat.choose (n - 2) (b - 2) : ℕ) : ℝ) =
          ((Nat.choose n b * (b * (b - 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub hb1] at hc
      exact hc
    rw [div_eq_div_iff (ne_of_gt hchoose_pos) (ne_of_gt (mul_pos hn_pos hn1_pos))]
    linarith
  · have hb_eq : b = 1 := by omega
    subst hb_eq
    simp

/-- **Unbiasedness of mini-batch gradient (Assumption 2, `main.tex:442-447`)**: for uniform
sampling without replacement of size-`b` batches (`1 ≤ b ≤ n`), `𝔼_S[∇ f^S(ω)] = ∇ f(ω)`. -/
public theorem batchExpect_batchGrad_eq {n b d : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hdiff : ∀ i, Differentiable ℝ (f_i i)) (w : EuclideanSpace ℝ (Fin d)) :
    pmfExpectVec (uniformBatchPMF hbn) (fun S ↦ batchGrad f_i S w) =
      gradient (fullObjective f_i) w := by
  rw [gradient_fullObjective f_i hdiff w, pmfExpectVec_eq_sum]
  simp_rw [batchGrad_apply, uniformBatchPMF_toReal hbn, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun i : Fin n ↦ Finset.univ.filter fun S : Batch n b ↦ i ∈ S.1)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, card_batch_mem_one hb1 i, smul_smul]
    have hratio := choose_one_ratio hb1 hbn
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoef : (Nat.choose (n - 1) (b - 1) : ℝ) * (((Nat.choose n b : ℝ))⁻¹ * ((b : ℝ))⁻¹) =
        ((n : ℝ))⁻¹ := by
      have h1 : (Nat.choose (n - 1) (b - 1) : ℝ) * (((Nat.choose n b : ℝ))⁻¹ * ((b : ℝ))⁻¹) =
          ((Nat.choose (n - 1) (b - 1) : ℝ) / (Nat.choose n b : ℝ)) * ((b : ℝ))⁻¹ := by ring
      rw [h1, hratio]
      field_simp [hb_ne]
    rw [hcoef]
  · intro S i
    simp

/-- **Exact sampling-without-replacement variance identity**: for any vectors `v : Fin n → ℝ^d`
with mean `v̄ = (1 / n) ∑ i, v i`, `2 ≤ n`, and `1 ≤ b ≤ n`,
`𝔼_S[‖(1 / b) ∑_{i ∈ S} v_i - v̄‖²] = β(b) * (1 / n) ∑_{i=1}^n ‖v_i - v̄‖²`,
where `β(b) = (n - b) / (b (n - 1))` (`main.tex:469`). -/
public theorem batchExpect_norm_sq_sub_eq {n b d : ℕ} (hn2 : 2 ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    let vbar : EuclideanSpace ℝ (Fin d) := ((n : ℝ))⁻¹ • ∑ i : Fin n, v i
    pmfExpect (uniformBatchPMF hbn)
      (fun S ↦ ‖((b : ℝ))⁻¹ • ∑ i ∈ S.1, v i - vbar‖ ^ 2) =
      samplingFactor n b * (((n : ℝ))⁻¹ * ∑ i : Fin n, ‖v i - vbar‖ ^ 2) := by
  intro vbar
  let u : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ v i - vbar
  have hu_sum : ∑ i : Fin n, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, vbar, smul_smul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_inv_cancel₀ hn_ne, one_smul, sub_self]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ S : Batch n b,
      ‖((b : ℝ))⁻¹ • ∑ i ∈ S.1, v i - vbar‖ ^ 2 =
        ((b : ℝ) ^ 2)⁻¹ * ∑ i ∈ S.1, ∑ j ∈ S.1, ⟪u i, u j⟫ := fun S ↦ by
    have hdiff : ((b : ℝ))⁻¹ • ∑ i ∈ S.1, v i - vbar = ((b : ℝ))⁻¹ • ∑ i ∈ S.1, u i := by
      simp only [u, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, S.2,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos), mul_pow, inv_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [pmfExpect_eq_sum]
  simp_rw [hterm, uniformBatchPMF_toReal hbn]
  have hpull :
      (∑ S : Batch n b, ((Nat.choose n b : ℝ))⁻¹ *
        (((b : ℝ) ^ 2)⁻¹ * ∑ i ∈ S.1, ∑ j ∈ S.1, ⟪u i, u j⟫)) =
      ((b : ℝ) ^ 2)⁻¹ * (((Nat.choose n b : ℝ))⁻¹ *
        ∑ S : Batch n b, ∑ i : Fin n, ∑ j : Fin n,
          if i ∈ S.1 ∧ j ∈ S.1 then ⟪u i, u j⟫ else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hinner : (∑ i ∈ S.1, ∑ j ∈ S.1, ⟪u i, u j⟫) =
        ∑ i : Fin n, ∑ j : Fin n, if i ∈ S.1 ∧ j ∈ S.1 then ⟪u i, u j⟫ else 0 := by
      symm
      calc ∑ i : Fin n, ∑ j : Fin n, (if i ∈ S.1 ∧ j ∈ S.1 then ⟪u i, u j⟫ else 0)
          = ∑ i : Fin n, if i ∈ S.1 then ∑ j ∈ S.1, ⟪u i, u j⟫ else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hi : i ∈ S.1
              · simp [hi]
              · simp [hi]
        _ = ∑ i ∈ S.1, ∑ j ∈ S.1, ⟪u i, u j⟫ := by simp
    rw [hinner]
    ring
  rw [hpull]
  have hswap :
      (∑ S : Batch n b, ∑ i : Fin n, ∑ j : Fin n,
        if i ∈ S.1 ∧ j ∈ S.1 then ⟪u i, u j⟫ else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((Finset.univ.filter fun S : Batch n b ↦ i ∈ S.1 ∧ j ∈ S.1).card : ℝ) * ⟪u i, u j⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  have hdiag_off :
      (∑ i : Fin n, ((Nat.choose n b : ℝ))⁻¹ *
        ∑ j : Fin n,
          ((Finset.univ.filter fun S : Batch n b ↦ i ∈ S.1 ∧ j ∈ S.1).card : ℝ) * ⟪u i, u j⟫) =
      ∑ i : Fin n,
        (((b : ℝ) / (n : ℝ)) * ‖u i‖ ^ 2 +
          (((b : ℝ) * ((b : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) *
            ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), mul_add]
    congr 1
    · have hcard : (Finset.univ.filter fun S : Batch n b ↦ i ∈ S.1 ∧ i ∈ S.1).card =
          Nat.choose (n - 1) (b - 1) := by
        simpa [and_self] using card_batch_mem_one (n := n) (b := b) hb1 i
      rw [hcard, real_inner_self_eq_norm_sq, ← mul_assoc, ← div_eq_inv_mul,
        choose_one_ratio hb1 hbn]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [card_batch_mem_two hij, ← mul_assoc, ← div_eq_inv_mul]
      have hcast_ite : ((if 2 ≤ b then Nat.choose (n - 2) (b - 2) else 0 : ℕ) : ℝ) =
          if 2 ≤ b then (Nat.choose (n - 2) (b - 2) : ℝ) else 0 := by split_ifs <;> simp
      rw [hcast_ite, choose_two_ratio hn2 hb1 hbn]
  rw [hdiag_off]
  have hoff_sum : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫ = -(‖u i‖ ^ 2) := fun i ↦ by
    have h0 : ∑ j : Fin n, ⟪u i, u j⟫ = 0 := by
      rw [← inner_sum, hu_sum, inner_zero_right]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq] at h0
    linarith
  simp_rw [hoff_sum]
  have hcombine :
      (∑ i : Fin n,
        (((b : ℝ) / (n : ℝ)) * ‖u i‖ ^ 2 +
          (((b : ℝ) * ((b : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) * -(‖u i‖ ^ 2))) =
      (((b : ℝ) / (n : ℝ)) - ((b : ℝ) * ((b : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcombine, ← mul_assoc, samplingFactor_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    linarith
  have halg :
      ((b : ℝ) ^ 2)⁻¹ *
        ((b : ℝ) / (n : ℝ) - (b : ℝ) * ((b : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) =
      ((n : ℝ) - (b : ℝ)) / ((b : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ))⁻¹ := by
    field_simp [hb_ne, hn_ne, hn1_ne]
    ring
  rw [halg, mul_assoc]

/-- Bias–variance decomposition for any linear map `T` applied to a random vector `X` with
mean `g`: `𝔼[‖T(X)‖²] = ‖T(g)‖² + 𝔼[‖T(X - g)‖²]`. -/
public theorem pmfExpect_norm_sq_linear_eq {Ω : Type*} [Fintype Ω] {d : ℕ} (μ : PMF Ω)
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    let g := pmfExpectVec μ X
    pmfExpect μ (fun ω ↦ ‖T (X ω)‖ ^ 2) =
      ‖T g‖ ^ 2 + pmfExpect μ (fun ω ↦ ‖T (X ω - g)‖ ^ 2) := by
  intro g
  have hdecomp : ∀ ω : Ω,
      ‖T (X ω)‖ ^ 2 = ‖T g‖ ^ 2 + 2 * ⟪T g, T (X ω - g)⟫ + ‖T (X ω - g)‖ ^ 2 := fun ω ↦ by
    have hsplit : T (X ω) = T g + T (X ω - g) := by
      rw [map_sub, add_sub_cancel]
    rw [hsplit, norm_add_sq_real]
  simp_rw [hdecomp]
  rw [pmfExpect_add, pmfExpect_add, pmfExpect_const, pmfExpect_const_mul]
  have hcross : pmfExpect μ (fun ω ↦ ⟪T g, T (X ω - g)⟫) = 0 := by
    have h1 := pmfExpect_inner_linear μ (T g) T (fun ω ↦ X ω - g)
    have hmean0 : pmfExpectVec μ (fun ω ↦ X ω - g) = 0 := by
      rw [pmfExpectVec_eq_sum]
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sum_pmf_toReal, one_smul,
        show g = ∑ ω : Ω, (μ ω).toReal • X ω from pmfExpectVec_eq_sum μ X, sub_self]
    rw [h1, hmean0, map_zero, inner_zero_right]
  rw [hcross]
  ring

/-! ### 3. Shared Proof Helpers for Contraction & Recurrence -/

private lemma norm_sq_le_two_mul_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  set a := x - y
  have hx : x = a + y := by simp [a]
  have h1 := norm_add_sq_real a y
  have h2 := norm_sub_sq_real a y
  have h3 : 0 ≤ ‖a - y‖ ^ 2 := sq_nonneg _
  rw [hx]
  linarith

private lemma avg_norm_sq_sub_mean_le {n d : ℕ} (hn : 1 ≤ n)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    let vbar : EuclideanSpace ℝ (Fin d) := ((n : ℝ))⁻¹ • ∑ i : Fin n, v i
    ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖v i - vbar‖ ^ 2 ≤ ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  intro vbar
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_v : ∑ i : Fin n, v i = (n : ℝ) • vbar := by
    dsimp only [vbar]
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
  have hexp :
      (∑ i : Fin n, ‖v i - vbar‖ ^ 2) = (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖vbar‖ ^ 2 := by
    calc ∑ i : Fin n, ‖v i - vbar‖ ^ 2
        = ∑ i : Fin n, (‖v i‖ ^ 2 - 2 * ⟪v i, vbar⟫ + ‖vbar‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real _ _
      _ = (∑ i : Fin n, ‖v i‖ ^ 2) - 2 * ⟪∑ i : Fin n, v i, vbar⟫ + (n : ℝ) * ‖vbar‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖vbar‖ ^ 2 := by
          rw [hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]
          ring
  rw [hexp]
  nlinarith [sq_nonneg ‖vbar‖, show (0 : ℝ) ≤ (n : ℝ) by positivity]

private lemma linear_recurrence_trajExpect {Ω : Type*} [Fintype Ω] {d : ℕ}
    (μ : PMF Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
    (w0 : EuclideanSpace ℝ (Fin d))
    (H : (k : ℕ) → (Fin k → Ω) → Matrix (Fin d) (Fin d) ℝ)
    (gradOracle : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α o c C : ℝ) (ho_pos : 0 < o) (hC : (1 - o) * C = c)
    (hstep : ∀ (k : ℕ) (pref : Fin k → Ω),
      pmfExpect μ (fun s ↦
        f (fimLBFGSIterate w0 H gradOracle α (k + 1)
          (Fin.snoc (α := fun _ ↦ Ω) pref s)) - fStar) ≤
        o * (f (fimLBFGSIterate w0 H gradOracle α k pref) - fStar) + c)
    (t : ℕ) :
    trajExpect μ (fun traj ↦ f (fimLBFGSIterate w0 H gradOracle α t traj) - fStar) ≤
      (1 - o ^ t) * C + o ^ t * (f w0 - fStar) := by
  induction t with
  | zero =>
    simp
  | succ k ih =>
    rw [trajExpect_succ]
    have hrec :
        trajExpect μ (fun pref ↦ pmfExpect μ (fun s ↦
          f (fimLBFGSIterate w0 H gradOracle α (k + 1)
            (Fin.snoc (α := fun _ ↦ Ω) pref s)) - fStar)) ≤
        o * trajExpect μ (fun pref ↦ f (fimLBFGSIterate w0 H gradOracle α k pref) - fStar) + c := by
      have hm := trajExpect_mono μ (hstep k)
      rw [trajExpect_add, trajExpect_const_mul] at hm
      have hconst : trajExpect μ (fun _ : Fin k → Ω ↦ c) = c := by
        simpa using trajExpect_prefix μ (Nat.zero_le k) (fun _ : Fin 0 → Ω ↦ c)
      rwa [hconst] at hm
    have hmul_ih := mul_le_mul_of_nonneg_left ih (le_of_lt ho_pos)
    have halg :
        o * ((1 - o ^ k) * C + o ^ k * (f w0 - fStar)) + c =
          (1 - o ^ (k + 1)) * C + o ^ (k + 1) * (f w0 - fStar) := by
      rw [pow_succ', ← hC]
      ring
    linarith

private lemma bias_descent_bound {d : ℕ} {lam Λ θ₁ θ₂ α : ℝ}
    (hlam : 0 < lam) (hΛ : 0 < Λ) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (hα_pos : 0 < α) (hstep_lt : α * θ₂ * Λ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_strong : StrongConvexOn Set.univ lam f)
    (hf_diff : Differentiable ℝ f) {wStar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ w, f wStar ≤ f w) {M : Matrix (Fin d) (Fin d) ℝ} (hM : SpectralBounds θ₁ θ₂ M)
    (w : EuclideanSpace ℝ (Fin d)) :
    -α * ⟪gradient f w, Matrix.toEuclideanLin M (gradient f w)⟫ +
      Λ * α ^ 2 / 2 * ‖Matrix.toEuclideanLin M (gradient f w)‖ ^ 2 ≤
    (-2 * α * lam * θ₁ + 2 * α ^ 2 * θ₂ ^ 2 * lam * Λ) * (f w - f wStar) := by
  have hTnorm := spectralBounds_norm_sq_le_inner (le_of_lt hθ₁) hM (gradient f w)
  have hTlo := (spectralBounds_quadForm hM (gradient f w)).1
  have hpl := polyak_lojasiewicz_of_strongConvexOn hlam hf_strong hf_diff (wStar := wStar) w
  have hcoef_pos : 0 ≤ α * (1 - α * θ₂ * Λ / 2) := by nlinarith
  have h1 :
      -α * ⟪gradient f w, Matrix.toEuclideanLin M (gradient f w)⟫ +
        Λ * α ^ 2 / 2 * ‖Matrix.toEuclideanLin M (gradient f w)‖ ^ 2 ≤
      -(α * (1 - α * θ₂ * Λ / 2)) * ⟪gradient f w, Matrix.toEuclideanLin M (gradient f w)⟫ := by
    have hmul : Λ * α ^ 2 / 2 * ‖Matrix.toEuclideanLin M (gradient f w)‖ ^ 2 ≤
        Λ * α ^ 2 / 2 * (θ₂ * ⟪gradient f w, Matrix.toEuclideanLin M (gradient f w)⟫) :=
      mul_le_mul_of_nonneg_left hTnorm (by positivity)
    linarith
  have h2 : 2 * lam * θ₁ * (f w - f wStar) ≤
      ⟪gradient f w, Matrix.toEuclideanLin M (gradient f w)⟫ := by
    have := mul_le_mul_of_nonneg_left hpl (le_of_lt hθ₁)
    linarith
  have h3 : -(α * (1 - α * θ₂ * Λ / 2)) * ⟪gradient f w, Matrix.toEuclideanLin M (gradient f w)⟫ ≤
      -(α * (1 - α * θ₂ * Λ / 2)) * (2 * lam * θ₁ * (f w - f wStar)) := by
    nlinarith
  have h4 : α ^ 2 * θ₁ * θ₂ * lam * Λ ≤ 2 * α ^ 2 * θ₂ ^ 2 * lam * Λ := by
    have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθ₁ hθ₁₂
    have hθ : θ₁ * θ₂ ≤ 2 * θ₂ ^ 2 := by nlinarith
    have hfac : 0 ≤ α ^ 2 * lam * Λ := by positivity
    calc α ^ 2 * θ₁ * θ₂ * lam * Λ
        = (α ^ 2 * lam * Λ) * (θ₁ * θ₂) := by ring
      _ ≤ (α ^ 2 * lam * Λ) * (2 * θ₂ ^ 2) := mul_le_mul_of_nonneg_left hθ hfac
      _ = 2 * α ^ 2 * θ₂ ^ 2 * lam * Λ := by ring
  have hfgap : 0 ≤ f w - f wStar := sub_nonneg.mpr (hmin w)
  have h5 : (α ^ 2 * θ₁ * θ₂ * lam * Λ) * (f w - f wStar) ≤
      (2 * α ^ 2 * θ₂ ^ 2 * lam * Λ) * (f w - f wStar) :=
    mul_le_mul_of_nonneg_right h4 hfgap
  linarith

/-! ### 4. Contraction Factor & Theorem 1 (`main.tex:461-470`, Proof `main.tex:819-860`) -/

/-- Contraction rate `o = 1 - 2 α (λ θ₁ - α μ)` in Theorem 1 (`main.tex:465, 836`). -/
public noncomputable def stronglyConvexRate (lam θ₁ μ α : ℝ) : ℝ :=
  1 - 2 * α * (lam * θ₁ - α * μ)

/-- Effective quadratic step-size coefficient `μ = θ₂² (λ + Λ β(b)) Λ` in Theorem 1
(`main.tex:462, 855`). -/
public noncomputable def stronglyConvexMu (lam Λ θ₂ : ℝ) (n b : ℕ) : ℝ :=
  θ₂ ^ 2 * (lam + Λ * samplingFactor n b) * Λ

/-- Asymptotic convergence neighborhood radius `α θ₂² Λ N / (4 (λ θ₁ - α μ))` in Theorem 1
(`main.tex:465-466`). -/
public noncomputable def stronglyConvexAsympBound (lam Λ θ₁ θ₂ μ α N : ℝ) : ℝ :=
  α * θ₂ ^ 2 * Λ * N / (4 * (lam * θ₁ - α * μ))

/-- For `0 < λ ≤ Λ`, `0 < θ₁ ≤ θ₂`, `β ≥ 0`, `μ = θ₂² (λ + Λ β) Λ`, and learning rate
`α ∈ (0, λ θ₁ / μ)`, the contraction factor `o = 1 - 2 α (λ θ₁ - α μ)` automatically satisfies
`1 / 2 ≤ o < 1` (in particular `0 < o < 1`), and `α θ₂ Λ < 1`. -/
public theorem contraction_factor_mem_Ico {lam Λ θ₁ θ₂ β α : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hβ : 0 ≤ β)
    (hα_pos : 0 < α) (hα_lt : α < lam * θ₁ / (θ₂ ^ 2 * (lam + Λ * β) * Λ)) :
    let μ := θ₂ ^ 2 * (lam + Λ * β) * Λ
    (1 : ℝ) / 2 ≤ stronglyConvexRate lam θ₁ μ α ∧
      stronglyConvexRate lam θ₁ μ α < 1 ∧
      0 < lam * θ₁ - α * μ ∧
      α * θ₂ * Λ < 1 := by
  intro μ
  have hΛ : 0 < Λ := lt_of_lt_of_le hlam hlamΛ
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθ₁ hθ₁₂
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    have hsum : 0 < lam + Λ * β := by nlinarith
    positivity
  have hdenom_pos : 0 < lam * θ₁ - α * μ := by
    have hmul := (lt_div_iff₀ hμ_pos).mp hα_lt
    linarith
  have hlt1 : stronglyConvexRate lam θ₁ μ α < 1 := by
    unfold stronglyConvexRate
    nlinarith
  have hmu_ge : (lam * θ₁) ^ 2 ≤ μ := by
    dsimp only [μ]
    have h1 : lam ^ 2 ≤ (lam + Λ * β) * Λ := by
      have hΛβ : 0 ≤ Λ * β := mul_nonneg (le_of_lt hΛ) hβ
      calc lam ^ 2 = lam * lam := sq lam
        _ ≤ (lam + Λ * β) * Λ :=
          mul_le_mul (by linarith) hlamΛ (le_of_lt hlam) (by linarith)
    have h2 : θ₁ ^ 2 ≤ θ₂ ^ 2 := by nlinarith
    calc (lam * θ₁) ^ 2 = θ₁ ^ 2 * lam ^ 2 := by ring
      _ ≤ θ₂ ^ 2 * ((lam + Λ * β) * Λ) :=
        mul_le_mul h2 h1 (sq_nonneg lam) (sq_nonneg θ₂)
      _ = θ₂ ^ 2 * (lam + Λ * β) * Λ := by ring
  have hge_half : (1 : ℝ) / 2 ≤ stronglyConvexRate lam θ₁ μ α := by
    unfold stronglyConvexRate
    have hdisc : 0 ≤ 2 * μ * (α - lam * θ₁ / (2 * μ)) ^ 2 := by positivity
    have halg : 1 - 2 * α * (lam * θ₁ - α * μ) =
        (1 - (lam * θ₁) ^ 2 / (2 * μ)) + 2 * μ * (α - lam * θ₁ / (2 * μ)) ^ 2 := by
      field_simp [ne_of_gt hμ_pos]
      ring
    have hfrac : (lam * θ₁) ^ 2 / (2 * μ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hstep_lt : α * θ₂ * Λ < 1 := by
    have hμ_ge2 : lam * θ₁ * (θ₂ * Λ) ≤ μ := by
      dsimp only [μ]
      have h1 : θ₁ * θ₂ ≤ θ₂ ^ 2 := by nlinarith
      have h2 : lam * (θ₁ * θ₂) * Λ ≤ θ₂ ^ 2 * lam * Λ := by
        have hfac : 0 ≤ lam * Λ := mul_nonneg (le_of_lt hlam) (le_of_lt hΛ)
        calc lam * (θ₁ * θ₂) * Λ = (lam * Λ) * (θ₁ * θ₂) := by ring
          _ ≤ (lam * Λ) * θ₂ ^ 2 := mul_le_mul_of_nonneg_left h1 hfac
          _ = θ₂ ^ 2 * lam * Λ := by ring
      have h3 : 0 ≤ θ₂ ^ 2 * (Λ * β) * Λ := by positivity
      linarith
    have hmul := (lt_div_iff₀ hμ_pos).mp hα_lt
    have hprod : α * (lam * θ₁ * (θ₂ * Λ)) < lam * θ₁ := by nlinarith
    have hlamθ₁ : 0 < lam * θ₁ := mul_pos hlam hθ₁
    nlinarith
  exact ⟨hge_half, hlt1, hdenom_pos, hstep_lt⟩

/-- **Theorem 1** (`main.tex:461-470`, Proof `main.tex:819-860`): Linear convergence to a
neighborhood of the optimum in the strongly convex finite-sum setting.

Given `2 ≤ n`, batch size `1 ≤ b ≤ n`, component functions `f_i : ℝ^d → ℝ` that are convex and
`Λ`-smooth whose average `f = fullObjective f_i` is `λ`-strongly convex (`0 < λ ≤ Λ`) with
minimizer `ω^*`, any adapted inverse Hessian sequence `𝐇_k` satisfying `θ₁ I ≤ 𝐇_k ≤ θ₂ I`
(`0 < θ₁ ≤ θ₂`), and constant learning rate `α ∈ (0, λ θ₁ / μ)` where
`μ = θ₂² (λ + Λ β(b)) Λ` and `β(b) = (n - b) / (b (n - 1))`, the FIM-based stochastic
L-BFGS iterates satisfy for every `t : ℕ`:
`𝔼[f(ω_t) - f^*] ≤ (1 - o^t) * (α θ₂² Λ N / (4 (λ θ₁ - α μ))) + o^t [f(ω_0) - f^*]`,
where `o = 1 - 2 α (λ θ₁ - α μ) ∈ [1/2, 1)` and `N = 2 𝔼_i[‖∇ f_i(ω^*)‖²]`. -/
public theorem theorem_1_strongly_convex {n b d : ℕ} (hn2 : 2 ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {lam : ℝ} {Λ : ℝ≥0} (hlam : 0 < lam) (hlamΛ : lam ≤ (Λ : ℝ))
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcomp_conv : ∀ i, ConvexOn ℝ Set.univ (f_i i))
    (hcomp_smooth : ∀ i, IsSmooth Λ (f_i i))
    (hf_strong : StrongConvexOn Set.univ lam (fullObjective f_i))
    (wStar : EuclideanSpace ℝ (Fin d))
    (hmin : ∀ w, fullObjective f_i wStar ≤ fullObjective f_i w)
    {θ₁ θ₂ α : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (H : (k : ℕ) → (Fin k → Batch n b) → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ k pref, SpectralBounds θ₁ θ₂ (H k pref))
    (hα_pos : 0 < α)
    (hα_lt : α < lam * θ₁ / stronglyConvexMu lam (Λ : ℝ) θ₂ n b)
    (w0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let f := fullObjective f_i
    let μ := stronglyConvexMu lam (Λ : ℝ) θ₂ n b
    let o := stronglyConvexRate lam θ₁ μ α
    let N := optGradNoise f_i wStar
    trajExpect (uniformBatchPMF hbn)
      (fun traj ↦ f (fimLBFGSIterate w0 H (batchGrad f_i) α t traj) - f wStar) ≤
      (1 - o ^ t) * stronglyConvexAsympBound lam (Λ : ℝ) θ₁ θ₂ μ α N +
        o ^ t * (f w0 - f wStar) := by
  intro f μ o N
  have hcomp_diff : ∀ i, Differentiable ℝ (f_i i) := fun i ↦ (isSmooth_iff.mp (hcomp_smooth i)).1
  have hf_smooth : IsSmooth Λ f := fullObjective_isSmooth (by omega) f_i hcomp_smooth
  have hf_diff : Differentiable ℝ f := (isSmooth_iff.mp hf_smooth).1
  have hgrad_star : gradient f wStar = 0 := gradient_eq_zero_of_isMin hmin
  have hβ_nonneg : 0 ≤ samplingFactor n b := samplingFactor_nonneg hn2 hb1 hbn
  have hβ_le_one : samplingFactor n b ≤ 1 := samplingFactor_le_one hn2 hb1
  have hμ_def : μ = θ₂ ^ 2 * (lam + (Λ : ℝ) * samplingFactor n b) * (Λ : ℝ) := rfl
  have hrate := contraction_factor_mem_Ico hlam hlamΛ hθ₁ hθ₁₂ hβ_nonneg hα_pos
    (by rwa [← hμ_def])
  have ho_pos : 0 < o := by
    have h1 := hrate.1
    rw [← hμ_def] at h1
    linarith
  have hdenom_pos : 0 < lam * θ₁ - α * μ := by
    have h1 := hrate.2.2.1
    rwa [← hμ_def] at h1
  have hstep_lt : α * θ₂ * (Λ : ℝ) < 1 := hrate.2.2.2
  have hΛ_pos : 0 < (Λ : ℝ) := lt_of_lt_of_le hlam hlamΛ
  have hC_rel :
      (1 - o) * stronglyConvexAsympBound lam (Λ : ℝ) θ₁ θ₂ μ α N =
        α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2 := by
    have h1o : 1 - o = 2 * α * (lam * θ₁ - α * μ) := by
      dsimp only [o, stronglyConvexRate]; ring
    rw [h1o]
    unfold stronglyConvexAsympBound
    field_simp [ne_of_gt hdenom_pos]
    ring
  refine linear_recurrence_trajExpect (uniformBatchPMF hbn) f (f wStar) w0 H (batchGrad f_i)
    α o (α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2)
    (stronglyConvexAsympBound lam (Λ : ℝ) θ₁ θ₂ μ α N) ho_pos hC_rel ?_ t
  intro k pref
  simp_rw [fimLBFGSIterate_snoc]
  set w := fimLBFGSIterate w0 H (batchGrad f_i) α k pref
  let M := H k pref
  have hM : SpectralBounds θ₁ θ₂ M := hH k pref
  let T := Matrix.toEuclideanLin M
  have hdesc : ∀ S : Batch n b,
      f (w - α • T (batchGrad f_i S w)) - f wStar ≤
        (f w - f wStar) - α * ⟪gradient f w, T (batchGrad f_i S w)⟫ +
          (Λ : ℝ) * α ^ 2 / 2 * ‖T (batchGrad f_i S w)‖ ^ 2 := fun S ↦ by
    have hd := descent_lemma_of_isSmooth hf_smooth w (w - α • T (batchGrad f_i S w))
    have hsub : w - α • T (batchGrad f_i S w) - w = -(α • T (batchGrad f_i S w)) := by abel
    rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hα_pos, mul_pow] at hd
    linarith
  have hexp1 :
      pmfExpect (uniformBatchPMF hbn)
        (fun S ↦ f (w - α • T (batchGrad f_i S w)) - f wStar) ≤
      (f w - f wStar) - α * ⟪gradient f w, T (gradient f w)⟫ +
        (Λ : ℝ) * α ^ 2 / 2 *
          pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖T (batchGrad f_i S w)‖ ^ 2) := by
    have hm := pmfExpect_mono (uniformBatchPMF hbn) hdesc
    have hrhs :
        pmfExpect (uniformBatchPMF hbn)
          (fun S ↦ (f w - f wStar) - α * ⟪gradient f w, T (batchGrad f_i S w)⟫ +
            (Λ : ℝ) * α ^ 2 / 2 * ‖T (batchGrad f_i S w)‖ ^ 2) =
        (f w - f wStar) - α * ⟪gradient f w, T (gradient f w)⟫ +
          (Λ : ℝ) * α ^ 2 / 2 *
            pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖T (batchGrad f_i S w)‖ ^ 2) := by
      rw [pmfExpect_add, pmfExpect_sub, pmfExpect_const, pmfExpect_const_mul, pmfExpect_const_mul,
        pmfExpect_inner_linear (uniformBatchPMF hbn) (gradient f w) T (fun S ↦ batchGrad f_i S w),
        batchExpect_batchGrad_eq hb1 hbn f_i hcomp_diff w]
    rwa [hrhs] at hm
  have hbv :
      pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖T (batchGrad f_i S w)‖ ^ 2) =
        ‖T (gradient f w)‖ ^ 2 +
          pmfExpect (uniformBatchPMF hbn)
            (fun S ↦ ‖T (batchGrad f_i S w - gradient f w)‖ ^ 2) := by
    have h := pmfExpect_norm_sq_linear_eq (uniformBatchPMF hbn) T (fun S ↦ batchGrad f_i S w)
    simpa [batchExpect_batchGrad_eq hb1 hbn f_i hcomp_diff w] using h
  have hbias := bias_descent_bound hlam hΛ_pos hθ₁ hθ₁₂ hα_pos hstep_lt hf_strong hf_diff hmin hM w
  have hv_coco :
      ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w‖ ^ 2 ≤
        4 * (Λ : ℝ) * (f w - f wStar) + N := by
    have hpt : ∀ i : Fin n,
        ‖gradient (f_i i) w‖ ^ 2 ≤
          4 * (Λ : ℝ) * (f_i i w - f_i i wStar - ⟪gradient (f_i i) wStar, w - wStar⟫) +
            2 * ‖gradient (f_i i) wStar‖ ^ 2 := fun i ↦ by
      have htri := norm_sq_le_two_mul_add (gradient (f_i i) w) (gradient (f_i i) wStar)
      have hcc := cocoercivity_of_convex_isSmooth (hcomp_conv i) (hcomp_smooth i) w wStar
      linarith
    have hsum_inner_zero :
        ((n : ℝ))⁻¹ * ∑ i : Fin n, ⟪gradient (f_i i) wStar, w - wStar⟫ = 0 := by
      rw [← sum_inner, ← real_inner_smul_left, ← gradient_fullObjective f_i hcomp_diff wStar,
        hgrad_star, inner_zero_left]
    calc ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w‖ ^ 2
        ≤ ((n : ℝ))⁻¹ * ∑ i : Fin n,
            (4 * (Λ : ℝ) * (f_i i w - f_i i wStar - ⟪gradient (f_i i) wStar, w - wStar⟫) +
              2 * ‖gradient (f_i i) wStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
      _ = 4 * (Λ : ℝ) * (f w - f wStar -
            ((n : ℝ))⁻¹ * ∑ i : Fin n, ⟪gradient (f_i i) wStar, w - wStar⟫) + N := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            f, fullObjective_apply, N, optGradNoise_eq]
          ring
      _ = 4 * (Λ : ℝ) * (f w - f wStar) + N := by rw [hsum_inner_zero, sub_zero]
  have hvar :
      pmfExpect (uniformBatchPMF hbn)
        (fun S ↦ ‖T (batchGrad f_i S w - gradient f w)‖ ^ 2) ≤
      θ₂ ^ 2 * samplingFactor n b * (4 * (Λ : ℝ) * (f w - f wStar) + N) := by
    have hv1 := pmfExpect_mono (uniformBatchPMF hbn)
      (fun S ↦ spectralBounds_norm_sq_le (le_of_lt hθ₁) hM (batchGrad f_i S w - gradient f w))
    rw [pmfExpect_const_mul] at hv1
    have hv2 :
        pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖batchGrad f_i S w - gradient f w‖ ^ 2) =
          samplingFactor n b *
            (((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w - gradient f w‖ ^ 2) := by
      have hgrad_eq : gradient f w = ((n : ℝ))⁻¹ • ∑ i : Fin n, gradient (f_i i) w :=
        gradient_fullObjective f_i hcomp_diff w
      have hvar_id := batchExpect_norm_sq_sub_eq hn2 hb1 hbn (fun i ↦ gradient (f_i i) w)
      simp_rw [batchGrad_apply, hgrad_eq]
      exact hvar_id
    have hv_drop :
        ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w - gradient f w‖ ^ 2 ≤
          ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w‖ ^ 2 := by
      have hgrad_eq : gradient f w = ((n : ℝ))⁻¹ • ∑ i : Fin n, gradient (f_i i) w :=
        gradient_fullObjective f_i hcomp_diff w
      rw [hgrad_eq]
      exact avg_norm_sq_sub_mean_le (by omega) (fun i ↦ gradient (f_i i) w)
    calc pmfExpect (uniformBatchPMF hbn)
          (fun S ↦ ‖T (batchGrad f_i S w - gradient f w)‖ ^ 2)
        ≤ θ₂ ^ 2 * (samplingFactor n b *
            (((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w - gradient f w‖ ^ 2)) := by
            rw [← hv2]; exact hv1
      _ ≤ θ₂ ^ 2 * (samplingFactor n b * (4 * (Λ : ℝ) * (f w - f wStar) + N)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_trans hv_drop hv_coco) hβ_nonneg) (sq_nonneg θ₂)
      _ = θ₂ ^ 2 * samplingFactor n b * (4 * (Λ : ℝ) * (f w - f wStar) + N) := by ring
  rw [hbv, mul_add] at hexp1
  have hvar_scaled :
      (Λ : ℝ) * α ^ 2 / 2 *
        pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖T (batchGrad f_i S w - gradient f w)‖ ^ 2) ≤
      2 * α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) ^ 2 * samplingFactor n b * (f w - f wStar) +
        α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvar (show 0 ≤ (Λ : ℝ) * α ^ 2 / 2 by positivity)
    have hN_nonneg : 0 ≤ N := optGradNoise_nonneg f_i wStar
    have hN_le : samplingFactor n b * (α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2) ≤
        1 * (α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2) :=
      mul_le_mul_of_nonneg_right hβ_le_one (by positivity)
    linarith
  have hrate_expand :
      o = 1 - 2 * α * lam * θ₁ + 2 * α ^ 2 * θ₂ ^ 2 * lam * (Λ : ℝ) +
        2 * α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) ^ 2 * samplingFactor n b := by
    dsimp only [o, μ, stronglyConvexRate, stronglyConvexMu]
    ring
  rw [hrate_expand]
  linarith

/-- **Theorem 1 asymptotic limit (`T → ∞`, `main.tex:466`)**: Under the hypotheses of
`theorem_1_strongly_convex`, the finite-horizon upper bound converges to
`α θ₂² Λ N / (4 (λ θ₁ - α μ))` as `t → ∞`, and
`limsup_{t → ∞} 𝔼[f(ω_t) - f^*] ≤ α θ₂² Λ N / (4 (λ θ₁ - α μ))`. -/
public theorem theorem_1_strongly_convex_asymptotic {n b d : ℕ}
    (hn2 : 2 ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {lam : ℝ} {Λ : ℝ≥0} (hlam : 0 < lam) (hlamΛ : lam ≤ (Λ : ℝ))
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcomp_conv : ∀ i, ConvexOn ℝ Set.univ (f_i i))
    (hcomp_smooth : ∀ i, IsSmooth Λ (f_i i))
    (hf_strong : StrongConvexOn Set.univ lam (fullObjective f_i))
    (wStar : EuclideanSpace ℝ (Fin d))
    (hmin : ∀ w, fullObjective f_i wStar ≤ fullObjective f_i w)
    {θ₁ θ₂ α : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (H : (k : ℕ) → (Fin k → Batch n b) → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ k pref, SpectralBounds θ₁ θ₂ (H k pref))
    (hα_pos : 0 < α)
    (hα_lt : α < lam * θ₁ / stronglyConvexMu lam (Λ : ℝ) θ₂ n b)
    (w0 : EuclideanSpace ℝ (Fin d)) :
    let f := fullObjective f_i
    let μ := stronglyConvexMu lam (Λ : ℝ) θ₂ n b
    let o := stronglyConvexRate lam θ₁ μ α
    let N := optGradNoise f_i wStar
    let C := stronglyConvexAsympBound lam (Λ : ℝ) θ₁ θ₂ μ α N
    Filter.Tendsto (fun t : ℕ ↦ (1 - o ^ t) * C + o ^ t * (f w0 - f wStar))
      Filter.atTop (𝓝 C) ∧
      Filter.limsup
        (fun t : ℕ ↦ trajExpect (uniformBatchPMF hbn)
          (fun traj ↦ f (fimLBFGSIterate w0 H (batchGrad f_i) α t traj) - f wStar))
        Filter.atTop ≤ C := by
  intro f μ o N C
  have hβ_nonneg : 0 ≤ samplingFactor n b := samplingFactor_nonneg hn2 hb1 hbn
  have hμ_def : μ = θ₂ ^ 2 * (lam + (Λ : ℝ) * samplingFactor n b) * (Λ : ℝ) := rfl
  have hrate := contraction_factor_mem_Ico hlam hlamΛ hθ₁ hθ₁₂ hβ_nonneg hα_pos
    (by rwa [← hμ_def])
  have ho_pos : 0 < o := by
    have h1 := hrate.1
    rw [← hμ_def] at h1
    linarith
  have ho_lt1 : o < 1 := by
    have h1 := hrate.2.1
    rwa [← hμ_def] at h1
  have hpow : Filter.Tendsto (fun t : ℕ ↦ o ^ t) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt ho_pos) ho_lt1
  have htend : Filter.Tendsto (fun t : ℕ ↦ (1 - o ^ t) * C + o ^ t * (f w0 - f wStar))
      Filter.atTop (𝓝 C) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const C
    have h2 := hpow.mul_const (f w0 - f wStar)
    simpa using h1.add h2
  refine ⟨htend, ?_⟩
  let u : ℕ → ℝ := fun t ↦ trajExpect (uniformBatchPMF hbn)
    (fun traj ↦ f (fimLBFGSIterate w0 H (batchGrad f_i) α t traj) - f wStar)
  have hu_le : ∀ t : ℕ, u t ≤ (1 - o ^ t) * C + o ^ t * (f w0 - f wStar) :=
    fun t ↦ theorem_1_strongly_convex hn2 hb1 hbn hlam hlamΛ f_i hcomp_conv hcomp_smooth
      hf_strong wStar hmin hθ₁ hθ₁₂ H hH hα_pos hα_lt w0 t
  have hu_nonneg : ∀ t : ℕ, 0 ≤ u t := fun t ↦ by
    have h0 := trajExpect_mono (uniformBatchPMF hbn) (t := t)
      (φ := fun _ ↦ (0 : ℝ))
      (ψ := fun traj ↦ f (fimLBFGSIterate w0 H (batchGrad f_i) α t traj) - f wStar)
      (fun traj ↦ sub_nonneg.mpr (hmin _))
    have hzero : trajExpect (uniformBatchPMF hbn) (fun _ : Fin t → Batch n b ↦ (0 : ℝ)) = 0 := by
      simpa using trajExpect_prefix (uniformBatchPMF hbn) (Nat.zero_le t)
        (fun _ : Fin 0 → Batch n b ↦ (0 : ℝ))
    linarith
  have hbdd_below : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun t ↦ hu_nonneg t)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ t in Filter.atTop, (1 - o ^ t) * C + o ^ t * (f w0 - f wStar) ≤ C + ε :=
    htend.eventually (Iic_mem_nhds (by linarith))
  exact Filter.limsup_le_of_le hbdd_below (hev.mono fun t ht ↦ le_trans (hu_le t) ht)

/-- **End-to-end wiring of Lemma 1 and Theorem 1**: Given an L-BFGS trajectory whose stored
curvature pairs come from symmetric matrices satisfying Assumption 1 (`λ I ≤ ℬ ≤ L I`,
`0 < λ ≤ L`), there exist explicit constants `0 < θ₁ ≤ θ₂` such that for every learning rate
`α ∈ (0, λ θ₁ / μ)`, Theorem 1's finite-horizon linear convergence bound holds for every `t`. -/
public theorem theorem_1_fim_lbfgs_end_to_end {n b d m : ℕ}
    (hd : 1 ≤ d) (hn2 : 2 ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {lam L : ℝ} {Λ : ℝ≥0} (hlam : 0 < lam) (hlamL : lam ≤ L) (hlamΛ : lam ≤ (Λ : ℝ))
    {H0 B0 : Matrix (Fin d) (Fin d) ℝ} (hH0 : SpectralBounds lam L H0) (hH0B0 : H0 * B0 = 1)
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcomp_conv : ∀ i, ConvexOn ℝ Set.univ (f_i i))
    (hcomp_smooth : ∀ i, IsSmooth Λ (f_i i))
    (hf_strong : StrongConvexOn Set.univ lam (fullObjective f_i))
    (wStar : EuclideanSpace ℝ (Fin d))
    (hmin : ∀ w, fullObjective f_i wStar ≤ fullObjective f_i w)
    (hist : (k : ℕ) → (Fin k → Batch n b) →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hhist : ∀ k pref p, p ∈ hist k pref → CurvaturePairCondition lam L p.1 p.2)
    (w0 : EuclideanSpace ℝ (Fin d)) :
    ∃ θ₁ θ₂ : ℝ, 0 < θ₁ ∧ θ₁ ≤ θ₂ ∧
      ∀ α : ℝ, 0 < α → α < lam * θ₁ / stronglyConvexMu lam (Λ : ℝ) θ₂ n b →
        ∀ t : ℕ,
          let H : (k : ℕ) → (Fin k → Batch n b) → Matrix (Fin d) (Fin d) ℝ :=
            fun k pref ↦ lbfgsInv B0 (lbfgsMemoryWindow m (hist k pref))
          let f := fullObjective f_i
          let μ := stronglyConvexMu lam (Λ : ℝ) θ₂ n b
          let o := stronglyConvexRate lam θ₁ μ α
          let N := optGradNoise f_i wStar
          trajExpect (uniformBatchPMF hbn)
            (fun traj ↦ f (fimLBFGSIterate w0 H (batchGrad f_i) α t traj) - f wStar) ≤
            (1 - o ^ t) * stronglyConvexAsympBound lam (Λ : ℝ) θ₁ θ₂ μ α N +
              o ^ t * (f w0 - f wStar) := by
  have h0 := lbfgsInv_spectralBounds_explicit (m := m) hd hlam hlamL hH0 hH0B0 []
    (Nat.zero_le m) (by simp)
  refine ⟨lbfgsThetaLower d m L, lbfgsThetaUpper d m lam L, h0.1, h0.2.1,
    fun α hα_pos hα_lt t ↦ ?_⟩
  let H : (k : ℕ) → (Fin k → Batch n b) → Matrix (Fin d) (Fin d) ℝ :=
    fun k pref ↦ lbfgsInv B0 (lbfgsMemoryWindow m (hist k pref))
  have hH : ∀ k pref,
      SpectralBounds (lbfgsThetaLower d m L) (lbfgsThetaUpper d m lam L) (H k pref) :=
    fun k pref ↦
      (lbfgsInv_spectralBounds_explicit (m := m) hd hlam hlamL hH0 hH0B0
        (lbfgsMemoryWindow m (hist k pref)) (lbfgsMemoryWindow_length_le m (hist k pref))
        (fun p hp ↦ hhist k pref p (lbfgsMemoryWindow_mem hp))).2.2
  exact theorem_1_strongly_convex hn2 hb1 hbn hlam hlamΛ f_i hcomp_conv hcomp_smooth
    hf_strong wStar hmin h0.1 h0.2.1 H hH hα_pos hα_lt w0 t

/-! ### 5. Proof Variant with Condition Number `κ = Λ / λ` & Sharpness (`main.tex:833-847`) -/

/-- Effective step-size coefficient `μ_κ = θ₂² (λ + Λ β(b) κ) Λ` with `κ = Λ / λ` as written
in the proof of Theorem 1 (`main.tex:833, 839, 847`), valid without individual component
convexity. -/
public noncomputable def stronglyConvexMuKappa (lam Λ θ₂ : ℝ) (n b : ℕ) : ℝ :=
  θ₂ ^ 2 * (lam + Λ * samplingFactor n b * (Λ / lam)) * Λ

/-- **Theorem 1 without individual component convexity (`κ`-variant, `main.tex:833-847`)**:
If component functions `f_i` are `Λ`-smooth (not necessarily individually convex) while the
global objective `f = fullObjective f_i` is `λ`-strongly convex (`0 < λ ≤ Λ`), then the
exact recurrence with `μ_κ = θ₂² (λ + Λ β(b) κ) Λ` (`κ = Λ / λ`) holds for every
`α ∈ (0, λ θ₁ / μ_κ)`. -/
public theorem theorem_1_without_component_convexity {n b d : ℕ}
    (hn2 : 2 ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {lam : ℝ} {Λ : ℝ≥0} (hlam : 0 < lam) (hlamΛ : lam ≤ (Λ : ℝ))
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcomp_smooth : ∀ i, IsSmooth Λ (f_i i))
    (hf_strong : StrongConvexOn Set.univ lam (fullObjective f_i))
    (wStar : EuclideanSpace ℝ (Fin d))
    (hmin : ∀ w, fullObjective f_i wStar ≤ fullObjective f_i w)
    {θ₁ θ₂ α : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (H : (k : ℕ) → (Fin k → Batch n b) → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ k pref, SpectralBounds θ₁ θ₂ (H k pref))
    (hα_pos : 0 < α)
    (hα_lt : α < lam * θ₁ / stronglyConvexMuKappa lam (Λ : ℝ) θ₂ n b)
    (w0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let f := fullObjective f_i
    let μκ := stronglyConvexMuKappa lam (Λ : ℝ) θ₂ n b
    let o := stronglyConvexRate lam θ₁ μκ α
    let N := optGradNoise f_i wStar
    trajExpect (uniformBatchPMF hbn)
      (fun traj ↦ f (fimLBFGSIterate w0 H (batchGrad f_i) α t traj) - f wStar) ≤
      (1 - o ^ t) * stronglyConvexAsympBound lam (Λ : ℝ) θ₁ θ₂ μκ α N +
        o ^ t * (f w0 - f wStar) := by
  intro f μκ o N
  have hcomp_diff : ∀ i, Differentiable ℝ (f_i i) := fun i ↦ (isSmooth_iff.mp (hcomp_smooth i)).1
  have hcomp_lip : ∀ i, LipschitzWith Λ (gradient (f_i i)) :=
    fun i ↦ (isSmooth_iff.mp (hcomp_smooth i)).2
  have hf_smooth : IsSmooth Λ f := fullObjective_isSmooth (by omega) f_i hcomp_smooth
  have hf_diff : Differentiable ℝ f := (isSmooth_iff.mp hf_smooth).1
  have hβ_nonneg : 0 ≤ samplingFactor n b := samplingFactor_nonneg hn2 hb1 hbn
  have hβ_le_one : samplingFactor n b ≤ 1 := samplingFactor_le_one hn2 hb1
  have hΛ_pos : 0 < (Λ : ℝ) := lt_of_lt_of_le hlam hlamΛ
  have hβκ_nonneg : 0 ≤ samplingFactor n b * ((Λ : ℝ) / lam) := by positivity
  have hμκ_eq : μκ = θ₂ ^ 2 * (lam + (Λ : ℝ) * (samplingFactor n b * ((Λ : ℝ) / lam))) *
      (Λ : ℝ) := by
    dsimp only [μκ, stronglyConvexMuKappa]
    ring
  have hrate := contraction_factor_mem_Ico hlam hlamΛ hθ₁ hθ₁₂ hβκ_nonneg hα_pos
    (by simpa [← hμκ_eq] using hα_lt)
  have ho_pos : 0 < o := by
    have h1 := hrate.1
    rw [← hμκ_eq] at h1
    linarith
  have hdenom_pos : 0 < lam * θ₁ - α * μκ := by
    have h1 := hrate.2.2.1
    rwa [← hμκ_eq] at h1
  have hstep_lt : α * θ₂ * (Λ : ℝ) < 1 := hrate.2.2.2
  have hC_rel :
      (1 - o) * stronglyConvexAsympBound lam (Λ : ℝ) θ₁ θ₂ μκ α N =
        α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2 := by
    have h1o : 1 - o = 2 * α * (lam * θ₁ - α * μκ) := by
      dsimp only [o, stronglyConvexRate]; ring
    rw [h1o]
    unfold stronglyConvexAsympBound
    field_simp [ne_of_gt hdenom_pos]
    ring
  refine linear_recurrence_trajExpect (uniformBatchPMF hbn) f (f wStar) w0 H (batchGrad f_i)
    α o (α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2)
    (stronglyConvexAsympBound lam (Λ : ℝ) θ₁ θ₂ μκ α N) ho_pos hC_rel ?_ t
  intro k pref
  simp_rw [fimLBFGSIterate_snoc]
  set w := fimLBFGSIterate w0 H (batchGrad f_i) α k pref
  let M := H k pref
  have hM : SpectralBounds θ₁ θ₂ M := hH k pref
  let T := Matrix.toEuclideanLin M
  have hdesc : ∀ S : Batch n b,
      f (w - α • T (batchGrad f_i S w)) - f wStar ≤
        (f w - f wStar) - α * ⟪gradient f w, T (batchGrad f_i S w)⟫ +
          (Λ : ℝ) * α ^ 2 / 2 * ‖T (batchGrad f_i S w)‖ ^ 2 := fun S ↦ by
    have hd := descent_lemma_of_isSmooth hf_smooth w (w - α • T (batchGrad f_i S w))
    have hsub : w - α • T (batchGrad f_i S w) - w = -(α • T (batchGrad f_i S w)) := by abel
    rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hα_pos, mul_pow] at hd
    linarith
  have hexp1 :
      pmfExpect (uniformBatchPMF hbn)
        (fun S ↦ f (w - α • T (batchGrad f_i S w)) - f wStar) ≤
      (f w - f wStar) - α * ⟪gradient f w, T (gradient f w)⟫ +
        (Λ : ℝ) * α ^ 2 / 2 *
          pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖T (batchGrad f_i S w)‖ ^ 2) := by
    have hm := pmfExpect_mono (uniformBatchPMF hbn) hdesc
    have hrhs :
        pmfExpect (uniformBatchPMF hbn)
          (fun S ↦ (f w - f wStar) - α * ⟪gradient f w, T (batchGrad f_i S w)⟫ +
            (Λ : ℝ) * α ^ 2 / 2 * ‖T (batchGrad f_i S w)‖ ^ 2) =
        (f w - f wStar) - α * ⟪gradient f w, T (gradient f w)⟫ +
          (Λ : ℝ) * α ^ 2 / 2 *
            pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖T (batchGrad f_i S w)‖ ^ 2) := by
      rw [pmfExpect_add, pmfExpect_sub, pmfExpect_const, pmfExpect_const_mul, pmfExpect_const_mul,
        pmfExpect_inner_linear (uniformBatchPMF hbn) (gradient f w) T (fun S ↦ batchGrad f_i S w),
        batchExpect_batchGrad_eq hb1 hbn f_i hcomp_diff w]
    rwa [hrhs] at hm
  have hbv :
      pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖T (batchGrad f_i S w)‖ ^ 2) =
        ‖T (gradient f w)‖ ^ 2 +
          pmfExpect (uniformBatchPMF hbn)
            (fun S ↦ ‖T (batchGrad f_i S w - gradient f w)‖ ^ 2) := by
    have h := pmfExpect_norm_sq_linear_eq (uniformBatchPMF hbn) T (fun S ↦ batchGrad f_i S w)
    simpa [batchExpect_batchGrad_eq hb1 hbn f_i hcomp_diff w] using h
  have hbias := bias_descent_bound hlam hΛ_pos hθ₁ hθ₁₂ hα_pos hstep_lt hf_strong hf_diff hmin hM w
  have hquad_growth : lam / 2 * ‖w - wStar‖ ^ 2 ≤ f w - f wStar := by
    have hqg := hf_strong.add_le_of_isMinOn (Set.mem_univ wStar)
      (fun u _ ↦ hmin u) (Set.mem_univ w)
    linarith
  have hv_bound :
      ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w‖ ^ 2 ≤
        4 * (Λ : ℝ) * ((Λ : ℝ) / lam) * (f w - f wStar) + N := by
    have hpt : ∀ i : Fin n,
        ‖gradient (f_i i) w‖ ^ 2 ≤
          4 * (Λ : ℝ) * ((Λ : ℝ) / lam) * (f w - f wStar) +
            2 * ‖gradient (f_i i) wStar‖ ^ 2 := fun i ↦ by
      have htri := norm_sq_le_two_mul_add (gradient (f_i i) w) (gradient (f_i i) wStar)
      have hlip_i : ‖gradient (f_i i) w - gradient (f_i i) wStar‖ ≤ (Λ : ℝ) * ‖w - wStar‖ := by
        simpa [dist_eq_norm] using lipschitzWith_iff_dist_le_mul.mp (hcomp_lip i) w wStar
      have hlip_sq : ‖gradient (f_i i) w - gradient (f_i i) wStar‖ ^ 2 ≤
          (Λ : ℝ) ^ 2 * ‖w - wStar‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) hlip_i
        nlinarith
      have hnorm_bound : (Λ : ℝ) ^ 2 * ‖w - wStar‖ ^ 2 ≤
          2 * (Λ : ℝ) * ((Λ : ℝ) / lam) * (f w - f wStar) := by
        have hmul : (Λ : ℝ) ^ 2 * (lam / 2 * ‖w - wStar‖ ^ 2) ≤ (Λ : ℝ) ^ 2 * (f w - f wStar) :=
          mul_le_mul_of_nonneg_left hquad_growth (sq_nonneg _)
        have hdiv := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 / lam by positivity)
        have hlhs : 2 / lam * ((Λ : ℝ) ^ 2 * (lam / 2 * ‖w - wStar‖ ^ 2)) =
            (Λ : ℝ) ^ 2 * ‖w - wStar‖ ^ 2 := by field_simp [ne_of_gt hlam]
        have hrhs : 2 / lam * ((Λ : ℝ) ^ 2 * (f w - f wStar)) =
            2 * (Λ : ℝ) * ((Λ : ℝ) / lam) * (f w - f wStar) := by
          field_simp [ne_of_gt hlam]
        linarith
      linarith
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w‖ ^ 2
        ≤ ((n : ℝ))⁻¹ * ∑ i : Fin n,
            (4 * (Λ : ℝ) * ((Λ : ℝ) / lam) * (f w - f wStar) +
              2 * ‖gradient (f_i i) wStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
      _ = 4 * (Λ : ℝ) * ((Λ : ℝ) / lam) * (f w - f wStar) + N := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, show N = optGradNoise f_i wStar from rfl,
            optGradNoise_eq]
          field_simp [hn_ne]
  have hvar :
      pmfExpect (uniformBatchPMF hbn)
        (fun S ↦ ‖T (batchGrad f_i S w - gradient f w)‖ ^ 2) ≤
      θ₂ ^ 2 * samplingFactor n b * (4 * (Λ : ℝ) * ((Λ : ℝ) / lam) * (f w - f wStar) + N) := by
    have hv1 := pmfExpect_mono (uniformBatchPMF hbn)
      (fun S ↦ spectralBounds_norm_sq_le (le_of_lt hθ₁) hM (batchGrad f_i S w - gradient f w))
    rw [pmfExpect_const_mul] at hv1
    have hv2 :
        pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖batchGrad f_i S w - gradient f w‖ ^ 2) =
          samplingFactor n b *
            (((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w - gradient f w‖ ^ 2) := by
      have hgrad_eq : gradient f w = ((n : ℝ))⁻¹ • ∑ i : Fin n, gradient (f_i i) w :=
        gradient_fullObjective f_i hcomp_diff w
      have hvar_id := batchExpect_norm_sq_sub_eq hn2 hb1 hbn (fun i ↦ gradient (f_i i) w)
      simp_rw [batchGrad_apply, hgrad_eq]
      exact hvar_id
    have hv_drop :
        ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w - gradient f w‖ ^ 2 ≤
          ((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w‖ ^ 2 := by
      have hgrad_eq : gradient f w = ((n : ℝ))⁻¹ • ∑ i : Fin n, gradient (f_i i) w :=
        gradient_fullObjective f_i hcomp_diff w
      rw [hgrad_eq]
      exact avg_norm_sq_sub_mean_le (by omega) (fun i ↦ gradient (f_i i) w)
    calc pmfExpect (uniformBatchPMF hbn)
          (fun S ↦ ‖T (batchGrad f_i S w - gradient f w)‖ ^ 2)
        ≤ θ₂ ^ 2 * (samplingFactor n b *
            (((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) w - gradient f w‖ ^ 2)) := by
            rw [← hv2]; exact hv1
      _ ≤ θ₂ ^ 2 * (samplingFactor n b *
            (4 * (Λ : ℝ) * ((Λ : ℝ) / lam) * (f w - f wStar) + N)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_trans hv_drop hv_bound) hβ_nonneg) (sq_nonneg θ₂)
      _ = θ₂ ^ 2 * samplingFactor n b *
            (4 * (Λ : ℝ) * ((Λ : ℝ) / lam) * (f w - f wStar) + N) := by ring
  rw [hbv, mul_add] at hexp1
  have hvar_scaled :
      (Λ : ℝ) * α ^ 2 / 2 *
        pmfExpect (uniformBatchPMF hbn) (fun S ↦ ‖T (batchGrad f_i S w - gradient f w)‖ ^ 2) ≤
      2 * α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) ^ 2 * samplingFactor n b * ((Λ : ℝ) / lam) * (f w - f wStar) +
        α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvar (show 0 ≤ (Λ : ℝ) * α ^ 2 / 2 by positivity)
    have hN_nonneg : 0 ≤ N := optGradNoise_nonneg f_i wStar
    have hN_le : samplingFactor n b * (α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2) ≤
        1 * (α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) * N / 2) :=
      mul_le_mul_of_nonneg_right hβ_le_one (by positivity)
    linarith
  have hrate_expand :
      o = 1 - 2 * α * lam * θ₁ + 2 * α ^ 2 * θ₂ ^ 2 * lam * (Λ : ℝ) +
        2 * α ^ 2 * θ₂ ^ 2 * (Λ : ℝ) ^ 2 * samplingFactor n b * ((Λ : ℝ) / lam) := by
    dsimp only [o, μκ, stronglyConvexRate, stronglyConvexMuKappa]
    ring
  rw [hrate_expand]
  linarith

private noncomputable def sharpSign : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1

private noncomputable def sharpComp (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 200 : ℝ) * (w 0 * w 0) + (1 / 2 : ℝ) * (w 1 * w 1) + sharpSign i * (w 0 * w 1)

private lemma sharpComp_hasGradientAt (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (sharpComp i)
      (WithLp.toLp 2 (fun j : Fin 2 ↦
        if j = 0 then (1 / 100 : ℝ) * w 0 + sharpSign i * w 1
        else w 1 + sharpSign i * w 0)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hcomb := (((h0.mul h0).const_mul (1 / 200 : ℝ)).add
    ((h1.mul h1).const_mul (1 / 2 : ℝ))).add ((h0.mul h1).const_mul (sharpSign i))
  have hclm :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 (fun j : Fin 2 ↦
          if j = 0 then (1 / 100 : ℝ) * w 0 + sharpSign i * w 1
          else w 1 + sharpSign i * w 0)) =
        (1 / 200 : ℝ) •
            (w 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              w 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          (1 / 2 : ℝ) •
            (w 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
              w 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
          sharpSign i •
            (w 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
              w 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    ring
  rw [hclm]
  exact hcomb

private lemma sharpComp_isSmooth (i : Fin 2) : IsSmooth 2 (sharpComp i) := by
  rw [isSmooth_iff]
  refine ⟨fun w ↦ (sharpComp_hasGradientAt i w).differentiableAt, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [(sharpComp_hasGradientAt i x).gradient, (sharpComp_hasGradientAt i y).gradient,
    dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hle :
      (((1 / 100 : ℝ) * x 0 + sharpSign i * x 1) -
          ((1 / 100 : ℝ) * y 0 + sharpSign i * y 1)) ^ 2 +
        ((x 1 + sharpSign i * x 0) - (y 1 + sharpSign i * y 0)) ^ 2 ≤
      4 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    fin_cases i
    · simp only [sharpSign]
      nlinarith [sq_nonneg ((x 1 - y 1) - 101 / 200 * (x 0 - y 0)), sq_nonneg (x 0 - y 0)]
    · simp only [sharpSign]
      nlinarith [sq_nonneg ((x 1 - y 1) + 101 / 200 * (x 0 - y 0)), sq_nonneg (x 0 - y 0)]
  calc √((((1 / 100 : ℝ) * x 0 + sharpSign i * x 1) -
            ((1 / 100 : ℝ) * y 0 + sharpSign i * y 1)) ^ 2 +
          ((x 1 + sharpSign i * x 0) - (y 1 + sharpSign i * y 0)) ^ 2)
      ≤ √(4 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := Real.sqrt_le_sqrt hle
    _ = √4 * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = 2 * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sharpFull_apply (w : EuclideanSpace ℝ (Fin 2)) :
    fullObjective sharpComp w = (1 / 200 : ℝ) * (w 0) ^ 2 + (1 / 2 : ℝ) * (w 1) ^ 2 := by
  rw [fullObjective_apply, Fin.sum_univ_two]
  simp only [sharpComp, sharpSign]
  ring

/-- **Sharpness witness for component convexity vs. `κ` in Theorem 1** (`main.tex:462, 833`):
On `ℝ²` with `n = 2`, `b = 1` (`β(1) = 1`), `λ = 1 / 100`, `Λ = 2`, and non-convex quadratic
components `f₀(x, y) = (λ/2) x² + (1/2) y² + x y`, `f₁(x, y) = (λ/2) x² + (1/2) y² - x y`,
the global average `f(x, y) = (λ/2) x² + (1/2) y²` is `λ`-strongly convex and `2`-smooth with
minimizer `0` and `N = 0`, yet for `𝐇 = I` (`θ₁ = θ₂ = 1`), `α = 1 / 500 ∈ (0, λ / μ)`,
and `ω₀ = (1, 0)`, one stochastic L-BFGS step strictly exceeds the `κ`-free Theorem 1 upper
bound. -/
public theorem theorem_1_component_convexity_sharp :
    let lam : ℝ := 1 / 100
    let Λ : ℝ≥0 := 2
    let μ : ℝ := stronglyConvexMu lam (Λ : ℝ) 1 2 1
    let α : ℝ := 1 / 500
    let o : ℝ := stronglyConvexRate lam 1 μ α
    ∃ (f_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (w0 : EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsSmooth Λ (f_i i)) ∧
      StrongConvexOn Set.univ lam (fullObjective f_i) ∧
      (∀ w, fullObjective f_i 0 ≤ fullObjective f_i w) ∧
      optGradNoise f_i 0 = 0 ∧
      0 < α ∧ α < lam * 1 / μ ∧
      (1 - o ^ 1) * stronglyConvexAsympBound lam (Λ : ℝ) 1 1 μ α (optGradNoise f_i 0) +
          o ^ 1 * (fullObjective f_i w0 - fullObjective f_i 0) <
        trajExpect (uniformBatchPMF (n := 2) (b := 1) (by omega))
          (fun traj ↦ fullObjective f_i
            (fimLBFGSIterate w0 (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
              (batchGrad f_i) α 1 traj) - fullObjective f_i 0) := by
  dsimp only
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hstrong : StrongConvexOn Set.univ (1 / 100 : ℝ) (fullObjective sharpComp) := by
    rw [strongConvexOn_iff_convex]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        fullObjective sharpComp x - (1 / 100 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun x ↦ (99 / 200 : ℝ) * (x 1) ^ 2 := by
      funext x
      rw [sharpFull_apply x, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
    rw [hfun]
    refine convexOn_of_forall_add_inner_le convex_univ
      (g := fun x ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 0 else (99 / 100 : ℝ) * x 1))
      fun x _ y _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.succ_ne_self]
    nlinarith [sq_nonneg (y 1 - x 1)]
  have hmin : ∀ w, fullObjective sharpComp 0 ≤ fullObjective sharpComp w := fun w ↦ by
    rw [sharpFull_apply 0, sharpFull_apply w]
    simp only [PiLp.zero_apply]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hnoise : optGradNoise sharpComp 0 = 0 := by
    rw [optGradNoise_eq, Fin.sum_univ_two, (sharpComp_hasGradientAt 0 0).gradient,
      (sharpComp_hasGradientAt 1 0).gradient, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp
  let c : ℝ :=
    (1 / 200 : ℝ) * (1 - (1 / 500 : ℝ) * (1 / 100)) ^ 2 + (1 / 2 : ℝ) * (1 / 500 : ℝ) ^ 2
  have hstep_val : ∀ traj : Fin 1 → Batch 2 1,
      fullObjective sharpComp
        (fimLBFGSIterate w0 (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (batchGrad sharpComp) (1 / 500) 1 traj) - fullObjective sharpComp 0 = c := by
    intro traj
    have htraj :
        traj = Fin.snoc (α := fun _ ↦ Batch 2 1) (fun i : Fin 0 ↦ Fin.elim0 i) (traj 0) := by
      ext k
      fin_cases k
      simp [Fin.snoc]
    rw [htraj, fimLBFGSIterate_snoc, fimLBFGSIterate_zero]
    rcases Finset.card_eq_one.mp (traj 0).2 with ⟨i, hi⟩
    have hbg : batchGrad sharpComp (traj 0) w0 = gradient (sharpComp i) w0 := by
      rw [batchGrad_apply, hi, Finset.sum_singleton]
      simp
    have hid : Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) (gradient (sharpComp i) w0) =
        gradient (sharpComp i) w0 := by
      ext j
      simp [Matrix.toEuclideanLin]
    rw [hbg, hid, (sharpComp_hasGradientAt i w0).gradient, sharpFull_apply, sharpFull_apply]
    fin_cases i <;> simp [w0, sharpSign, c]
  have hexp_eq :
      trajExpect (uniformBatchPMF (n := 2) (b := 1) (by omega))
        (fun traj ↦ fullObjective sharpComp
          (fimLBFGSIterate w0 (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (batchGrad sharpComp) (1 / 500) 1 traj) - fullObjective sharpComp 0) = c := by
    simp_rw [hstep_val]
    simpa using trajExpect_prefix (uniformBatchPMF (n := 2) (b := 1) (by omega)) (Nat.zero_le 1)
      (fun _ : Fin 0 → Batch 2 1 ↦ c)
  refine ⟨sharpComp, w0, sharpComp_isSmooth, hstrong, hmin, hnoise, by norm_num, ?_, ?_⟩
  · unfold stronglyConvexMu
    rw [samplingFactor_eq]
    norm_num
  · rw [hexp_eq, hnoise, sharpFull_apply w0, sharpFull_apply 0]
    unfold stronglyConvexRate stronglyConvexMu stronglyConvexAsympBound
    rw [samplingFactor_eq]
    simp only [w0, c, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Papers.arxiv_2110_07567
