module

public import Papers.arxiv_2108_12142.Defs

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gehui Xu, Guanpu Chen, Hongsheng Qi,
   Yiguang Hong, "Efficient algorithm for approximating Nash equilibrium of distributed
   aggregative games", arXiv:2108.12142, https://arxiv.org/abs/2108.12142. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Aggregative Game Model, Standing Assumptions, and Preliminary Lemmas

Formalizes the Section 2 mathematical model and preliminary results together with the Section 4
small-gain condition of `arXiv:2108.12142`, inside `namespace Papers.arxiv_2108_12142`:

1. **Extended map chain rule and ellipsoid geometry**: `aggExtendedMap_aggConsensusVec`
   ($U(x, \mathbf{1}_N \otimes \mathcal{Q}(x)) = F(x)$), and nonemptiness, closedness, convexity,
   and compactness of `aggEllipsoid`.
2. **Analytic consequences of Assumption 1**: unilateral cost convexity
   (`convexOn_aggPayoff_update`), Lipschitz continuity of $\mathbf{1}_N \otimes \mathcal{Q}(x)$
   and $F(x)$, directional and intrinsic-interior Fréchet-derivative bounds
   (`norm_fderiv_sub_le_of_lipschitzOn_convex`, `norm_fderiv_sub_sub_le_of_lipschitzOn_convex`),
   and mean-subtraction non-expansiveness (`norm_sub_aggConsensusVec_mean_le`).
3. **Variational inequality and digraph Laplacian preliminaries,
   Nash-VI equivalence, and small-gain condition**: full VI
   characterizations, weight-balanced Laplacian properties (with the `Fin 2` counterexample
   `counterexample_lemma_p4_part2` to the converse of `\label{p4}`(2) without weight balance),
   unique Nash equilibrium selection `aggUniqueNE`, and existence/algebra of `AggGainCondition`.

## Main declarations

- `aggExtendedMap_aggConsensusVec`, `nonempty_aggEllipsoid`, `isClosed_aggEllipsoid`,
  `convex_aggEllipsoid`, `isCompact_aggEllipsoid`.
- `convexOn_of_monotone_gradient`, `differentiableAt_aggPayoff_piLpUpdate`,
  `convexOn_aggPayoff_update`, `norm_aggConsensusVec_aggTerm_sub_le`,
  `norm_aggPseudoGrad_sub_le`, `continuousOn_aggPseudoGrad`,
  `norm_fderiv_sub_le_of_lipschitzOn_convex`, `convex_subset_closure_interior`,
  `opNorm_fderiv_le_of_lipschitzOn_closure_interior`,
  `norm_fderiv_sub_sub_le_of_lipschitzOn_convex`, `norm_sub_aggConsensusVec_mean_le`.
- `vi_iff_hilbertProjection`, `vi_nonempty_and_isCompact`, `vi_subsingleton_of_stronglyMonotone`,
  `isWeightBalanced_iff_posSemidef_outLaplacian_add_transpose`,
  `rootMultiplicity_charpoly_outLaplacian_zero_of_isStronglyConnected`,
  `isStronglyConnected_iff_rootMultiplicity_outLaplacian_zero_of_balanced`,
  `counterexample_lemma_p4_part2`.
- `isAggNashEquilibrium_iff_vi`, `existsUnique_isAggNashEquilibrium`, `aggUniqueNE`,
  `aggUniqueNE_def`, `aggUniqueNE_isAggNashEquilibrium`, `aggUniqueNE_isVI`, `aggUniqueNE_eq`.
- `exists_aggGainCondition`, `smallGain_of_aggGainCondition`.

## Source correspondence

Anchored to `eps_NE.tex` (`arXiv:2108.12142`):
- `\label{s22}`: `nonempty_aggEllipsoid`, `isClosed_aggEllipsoid`, `convex_aggEllipsoid`,
  `isCompact_aggEllipsoid`.
- `\label{aaa}`: `aggExtendedMap_aggConsensusVec`.
- `\label{p1}`: `vi_iff_hilbertProjection`, `vi_nonempty_and_isCompact`,
  `vi_subsingleton_of_stronglyMonotone`.
- `\label{p4}`: `isWeightBalanced_iff_posSemidef_outLaplacian_add_transpose`,
  `rootMultiplicity_charpoly_outLaplacian_zero_of_isStronglyConnected`,
  `isStronglyConnected_iff_rootMultiplicity_outLaplacian_zero_of_balanced`,
  `counterexample_lemma_p4_part2`.
- `\label{p3}`: `isAggNashEquilibrium_iff_vi`, `existsUnique_isAggNashEquilibrium`, `aggUniqueNE`,
  `aggUniqueNE_def`, `aggUniqueNE_isAggNashEquilibrium`, `aggUniqueNE_isVI`, `aggUniqueNE_eq`.
- `\label{12}`: `exists_aggGainCondition`, `smallGain_of_aggGainCondition`.

## Formalization Notes

- Statement discrepancy in `\label{p4}`(2) (`arXiv:2108.12142`, Section 2.1): without weight
  balance, algebraic simplicity of the zero eigenvalue of the out-Laplacian $L$ does not imply
  strong connectivity, as witnessed on `Fin 2` by `counterexample_lemma_p4_part2`
  (`Matrix.unbalancedArcFin2`). The forward implication holds unconditionally
  (`rootMultiplicity_charpoly_outLaplacian_zero_of_isStronglyConnected`), and the biconditional
  holds under weight balance
  (`isStronglyConnected_iff_rootMultiplicity_outLaplacian_zero_of_balanced`), which is part of
  Standing Assumption 1.
-/

@[expose] public section

namespace Papers.arxiv_2108_12142

open Filter Set Topology
open scoped Matrix Polynomial RealInnerProductSpace

/-! ### 1. Extended Map Chain Rule and Ellipsoid Geometry -/

section ChainRuleAndEllipsoid

variable {N n M : ℕ}

private lemma hasFDerivAt_aggTerm_piLpUpdate
    {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
    {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))} {i : Fin N}
    (hq : DifferentiableAt ℝ (q i) (x i)) :
    HasFDerivAt (fun y ↦ aggTerm q (piLpUpdate x i y))
      ((N : ℝ)⁻¹ • fderiv ℝ (q i) (x i)) (x i) := by
  have hsplit : ∀ y, aggTerm q (piLpUpdate x i y) =
      (N : ℝ)⁻¹ • (q i y + ∑ j ∈ Finset.univ.erase i, q j (x j)) := fun y ↦ by
    rw [aggTerm_def]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), piLpUpdate_self]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [piLpUpdate_ne _ _ (Finset.mem_erase.mp hj).1]
  exact ((hq.hasFDerivAt.add_const _).const_smul (N : ℝ)⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall hsplit)

/-- Chain-rule identity $U(x, \mathbf{1}_N \otimes \mathcal{Q}(x)) = F(x)$. -/
theorem aggExtendedMap_aggConsensusVec
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
    {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
    {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    (hf : ∀ i, DifferentiableAt ℝ (Function.uncurry (f i)) (x i, aggTerm q x))
    (hq : ∀ i, DifferentiableAt ℝ (q i) (x i)) :
    aggExtendedMap f q x (aggConsensusVec (aggTerm q x)) = aggPseudoGrad f q x := by
  ext i k
  suffices aggExtendedMapCoord f q i (x i) (aggTerm q x) =
      gradient (fun y ↦ aggPayoff f q i (piLpUpdate x i y)) (x i) by
    simpa [aggExtendedMap_apply, aggConsensusVec_apply, aggPseudoGrad_apply] using
      congrArg (fun v ↦ v k) this
  set ζ₀ := aggTerm q x
  let L := fderiv ℝ (Function.uncurry (f i)) (x i, ζ₀)
  have hL : HasFDerivAt (Function.uncurry (f i)) L (x i, ζ₀) := (hf i).hasFDerivAt
  have hp₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, ζ₀)) (.inl ℝ _ _) (x i) :=
    (hasFDerivAt_id (x i)).prodMk (hasFDerivAt_const ζ₀ (x i))
  have hp₂ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin M) ↦ (x i, w)) (.inr ℝ _ _) ζ₀ :=
    (hasFDerivAt_const (x i) ζ₀).prodMk (hasFDerivAt_id ζ₀)
  have hfx : HasFDerivAt (fun y ↦ f i y ζ₀) (L.comp (.inl ℝ _ _)) (x i) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hL.comp (x i) hp₁
  have hfζ : HasFDerivAt (fun w ↦ f i (x i) w) (L.comp (.inr ℝ _ _)) ζ₀ := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hL.comp ζ₀ hp₂
  have hgx : gradient (fun y ↦ f i y ζ₀) (x i) =
      (InnerProductSpace.toDual ℝ _).symm (L.comp (.inl ℝ _ _)) :=
    (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hfx)).gradient
  have hgζ : gradient (fun w ↦ f i (x i) w) ζ₀ =
      (InnerProductSpace.toDual ℝ _).symm (L.comp (.inr ℝ _ _)) :=
    (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hfζ)).gradient
  have hpair : HasFDerivAt (fun y ↦ (y, aggTerm q (piLpUpdate x i y)))
      ((ContinuousLinearMap.id ℝ _).prod ((N : ℝ)⁻¹ • fderiv ℝ (q i) (x i))) (x i) :=
    (hasFDerivAt_id (x i)).prodMk (hasFDerivAt_aggTerm_piLpUpdate (hq i))
  have hpair_pt : (x i, aggTerm q (piLpUpdate x i (x i))) = (x i, ζ₀) := by
    rw [piLpUpdate_eq_self]
  have htot : HasFDerivAt (fun y ↦ aggPayoff f q i (piLpUpdate x i y))
      (L.comp ((ContinuousLinearMap.id ℝ _).prod ((N : ℝ)⁻¹ • fderiv ℝ (q i) (x i)))) (x i) :=
    ((hpair_pt ▸ hL).comp (x i) hpair).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [aggPayoff_def])
  symm; refine (hasGradientAt_iff_hasFDerivAt.mpr (htot.congr_fderiv ?_)).gradient; ext v
  rw [InnerProductSpace.toDual_apply_apply, aggExtendedMapCoord_def, inner_add_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, hgx, hgζ,
    InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [show (v, (N : ℝ)⁻¹ • (fderiv ℝ (q i) (x i)) v) =
      (v, 0) + (N : ℝ)⁻¹ • (0, (fderiv ℝ (q i) (x i)) v) by ext <;> simp,
    map_add, map_smul, smul_eq_mul]

/-- Every ellipsoid `aggEllipsoid c v` contains its center `c` and is nonempty. -/
theorem nonempty_aggEllipsoid (c v : EuclideanSpace ℝ (Fin n)) :
    (aggEllipsoid c v).Nonempty :=
  ⟨c, by simp [mem_aggEllipsoid_iff]⟩

/-- Every ellipsoid `aggEllipsoid c v` is closed. -/
theorem isClosed_aggEllipsoid (c v : EuclideanSpace ℝ (Fin n)) : IsClosed (aggEllipsoid c v) := by
  rw [aggEllipsoid_def]; exact isClosed_le (by fun_prop) continuous_const

/-- Every ellipsoid `aggEllipsoid c v` is convex over `ℝ`. -/
theorem convex_aggEllipsoid (c v : EuclideanSpace ℝ (Fin n)) : Convex ℝ (aggEllipsoid c v) := by
  intro x hx y hy a b ha hb hab
  rw [mem_aggEllipsoid_iff] at hx hy ⊢
  have hcoord : ∀ i, (((a • x + b • y) i - c i) ^ 2) / (v i) ^ 2 ≤
      a * ((x i - c i) ^ 2 / (v i) ^ 2) + b * ((y i - c i) ^ 2 / (v i) ^ 2) := fun i ↦ by
    have hlin : (a • x + b • y) i - c i = a * (x i - c i) + b * (y i - c i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc a * x i + b * y i - c i = a * x i + b * y i - (a + b) * c i := by rw [hab, one_mul]
        _ = a * (x i - c i) + b * (y i - c i) := by ring
    have hsq : (a * (x i - c i) + b * (y i - c i)) ^ 2 ≤
        a * (x i - c i) ^ 2 + b * (y i - c i) ^ 2 := by
      have hdiff : a * (x i - c i) ^ 2 + b * (y i - c i) ^ 2 -
          (a * (x i - c i) + b * (y i - c i)) ^ 2 =
          a * b * ((x i - c i) - (y i - c i)) ^ 2 := by rw [show b = 1 - a by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x i - c i) - (y i - c i)))]
    rw [hlin]; exact (div_le_div_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
  calc ∑ i, ((a • x + b • y) i - c i) ^ 2 / (v i) ^ 2
      ≤ ∑ i, (a * ((x i - c i) ^ 2 / (v i) ^ 2) + b * ((y i - c i) ^ 2 / (v i) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = a * (∑ i, (x i - c i) ^ 2 / (v i) ^ 2) + b * (∑ i, (y i - c i) ^ 2 / (v i) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- When every semiaxis entry `v i` is nonzero, `aggEllipsoid c v` is compact. -/
theorem isCompact_aggEllipsoid {c v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i, v i ≠ 0) :
    IsCompact (aggEllipsoid c v) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_aggEllipsoid c v) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖c‖ + Real.sqrt (∑ i, (v i) ^ 2), fun x hx ↦ ?_⟩
  rw [mem_aggEllipsoid_iff] at hx
  have hxc_sq : ‖x - c‖ ^ 2 ≤ ∑ i, (v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    exact (div_le_one (sq_pos_of_ne_zero (hv i))).mp <|
      le_trans (Finset.single_le_sum (f := fun j ↦ (x j - c j) ^ 2 / (v j) ^ 2)
        (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)) hx
  have hxc : ‖x - c‖ ≤ Real.sqrt (∑ i, (v i) ^ 2) := Real.le_sqrt_of_sq_le hxc_sq
  have htri : ‖x‖ ≤ ‖c‖ + ‖x - c‖ := by simpa [add_comm] using norm_add_le c (x - c)
  linarith

end ChainRuleAndEllipsoid

/-! ### 2. Analytic Consequences of Standing Assumption 1 -/

section StandingAssumptionConsequences

/-- Any differentiable function on a convex subset `S` of a complete real inner product space with
monotone gradient is convex on `S`. -/
theorem convexOn_of_monotone_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} {φ : E → ℝ}
    (hS : Convex ℝ S) (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x)
    (hmono : GameTheory.IsMonotoneOperatorOn S (gradient φ)) : ConvexOn ℝ S φ := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let γ : ℝ → ℝ := fun t ↦ φ (z t)
  have hz_mem : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ S := fun t ht ↦
    hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt γ (inner ℝ (gradient φ (z t)) (y - x)) t := fun t ht ↦ by
    have hzd : HasDerivAt z (y - x) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
      have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t := (hasDerivAt_id t).smul_const y
      convert h1.add h2 using 1; module
    simpa only [γ, Function.comp_def, inner_gradient_left] using
      HasFDerivAt.comp_hasDerivAt t (hdiff (z t) (hz_mem t ht)).hasFDerivAt hzd
  have hγ_mono : MonotoneOn (deriv γ) (interior (Icc (0 : ℝ) 1)) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
    rw [(hγ_deriv t₁ (interior_subset ht₁)).deriv, (hγ_deriv t₂ (interior_subset ht₂)).deriv]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hm := hmono (z t₂) (hz_mem t₂ (interior_subset ht₂))
        (z t₁) (hz_mem t₁ (interior_subset ht₁))
      rw [show z t₂ - z t₁ = (t₂ - t₁) • (y - x) by dsimp only [z]; module,
        real_inner_smul_right] at hm
      have hnn := nonneg_of_mul_nonneg_right hm (sub_pos.mpr hlt)
      rw [inner_sub_left] at hnn; linarith
  have hconv_γ : ConvexOn ℝ (Icc (0 : ℝ) 1) γ :=
    hγ_mono.convexOn_of_deriv (convex_Icc 0 1)
      (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hγ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  have hstep := hconv_γ.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have hzb : z b = a • x + b • y := by dsimp only [z]; rw [show 1 - b = a by linarith]
  rw [show a • (0 : ℝ) + b • (1 : ℝ) = b by simp] at hstep
  simpa only [γ, hzb, show z 0 = x by simp [z], show z 1 = y by simp [z]] using hstep

variable {N n M : ℕ} {Ω : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ} {ς : Fin N → ℝ} {κ c₁ c₂ c₃ : ℝ}

/-- Under $C^1$ regularity of $f_i$ and $q_i$, every unilateral cost section is differentiable. -/
theorem differentiableAt_aggPayoff_piLpUpdate {i : Fin N}
    (hf_c1 : ContDiff ℝ 1 (Function.uncurry (f i))) (hq_c1 : ContDiff ℝ 1 (q i))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun w ↦ aggPayoff f q i (piLpUpdate x i w)) y := by
  have hupd : (fun w ↦ aggPayoff f q i (piLpUpdate x i w)) =
      fun w ↦ Function.uncurry (f i) (w, aggTerm q (piLpUpdate (piLpUpdate x i y) i w)) := by
    ext w; simp [aggPayoff_def, show piLpUpdate (piLpUpdate x i y) i w = piLpUpdate x i w by
      ext j k; by_cases hji : j = i <;> simp [hji]]
  rw [hupd]
  have hqy : DifferentiableAt ℝ (q i) (piLpUpdate x i y i) := by
    simpa using (hq_c1.differentiable one_ne_zero) y
  have hQ : DifferentiableAt ℝ (fun w ↦ aggTerm q (piLpUpdate (piLpUpdate x i y) i w)) y := by
    simpa only [piLpUpdate_self] using (hasFDerivAt_aggTerm_piLpUpdate hqy).differentiableAt
  exact ((hf_c1.differentiable one_ne_zero) _).comp y (differentiableAt_id.prodMk hQ)

/-- Under Assumption 1, every unilateral cost section is convex on `Ω i`. -/
theorem convexOn_aggPayoff_update (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (i : Fin N)
    {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    (hx : x ∈ GameTheory.piLpStrategySet Ω) :
    ConvexOn ℝ (Ω i) (fun y ↦ aggPayoff f q i (piLpUpdate x i y)) := by
  refine convexOn_of_monotone_gradient (h.hΩ_conv i)
    (fun y _ ↦ differentiableAt_aggPayoff_piLpUpdate (h.hf_c1 i) (h.hq_c1 i) x y)
    fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hgrad_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      gradient (fun w ↦ aggPayoff f q i (piLpUpdate x i w)) y =
        aggPseudoGrad f q (piLpUpdate x i y) i := fun y ↦ by
    have hfun : (fun w ↦ aggPayoff f q i (piLpUpdate (piLpUpdate x i y) i w)) =
        fun w ↦ aggPayoff f q i (piLpUpdate x i w) := by
      ext w; rw [show piLpUpdate (piLpUpdate x i y) i w = piLpUpdate x i w by
        ext j k; by_cases hji : j = i <;> simp [hji]]
    simp [aggPseudoGrad_apply, hfun]
  rw [hgrad_eq y₁, hgrad_eq y₂]
  have hstr := h.hF_strong (piLpUpdate x i y₁)
    ((mem_piLpStrategySet_piLpUpdate_iff hx i).mpr hy₁)
    (piLpUpdate x i y₂) ((mem_piLpStrategySet_piLpUpdate_iff hx i).mpr hy₂)
  have hinn : inner ℝ (aggPseudoGrad f q (piLpUpdate x i y₁) -
        aggPseudoGrad f q (piLpUpdate x i y₂)) (piLpUpdate x i y₁ - piLpUpdate x i y₂) =
      inner ℝ (aggPseudoGrad f q (piLpUpdate x i y₁) i -
        aggPseudoGrad f q (piLpUpdate x i y₂) i) (y₁ - y₂) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [hinn, norm_piLpUpdate_sub_piLpUpdate] at hstr
  exact le_trans (mul_nonneg h.hκ_pos.le (sq_nonneg _)) hstr

/-- Lipschitz bound on the consensus aggregation vector $\mathbf{1}_N \otimes \mathcal{Q}(x)$. -/
theorem norm_aggConsensusVec_aggTerm_sub_le (hc₃ : 0 ≤ c₃)
    (hq_lip : ∀ i, ∀ u ∈ Ω i, ∀ v ∈ Ω i, ‖q i u - q i v‖ ≤ c₃ * ‖u - v‖)
    {x₁ x₂ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    (hx₁ : x₁ ∈ GameTheory.piLpStrategySet Ω) (hx₂ : x₂ ∈ GameTheory.piLpStrategySet Ω) :
    ‖aggConsensusVec (N := N) (aggTerm q x₁) - aggConsensusVec (N := N) (aggTerm q x₂)‖ ≤
      c₃ * ‖x₁ - x₂‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Subsingleton.elim (aggConsensusVec (N := 0) (aggTerm q x₁) -
      aggConsensusVec (N := 0) (aggTerm q x₂)) 0, Subsingleton.elim (x₁ - x₂) 0]; simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsq : ‖aggConsensusVec (N := N) (aggTerm q x₁) -
          aggConsensusVec (N := N) (aggTerm q x₂)‖ ^ 2 ≤ (c₃ * ‖x₁ - x₂‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hconst : (∑ i : Fin N,
          ‖(aggConsensusVec (N := N) (aggTerm q x₁) -
            aggConsensusVec (N := N) (aggTerm q x₂)) i‖ ^ 2) =
          (N : ℝ) * ‖aggTerm q x₁ - aggTerm q x₂‖ ^ 2 := by
        simp [PiLp.sub_apply, aggConsensusVec_apply, Finset.sum_const, nsmul_eq_mul]
      have hQ : aggTerm q x₁ - aggTerm q x₂ =
          (N : ℝ)⁻¹ • ∑ i : Fin N, (q i (x₁ i) - q i (x₂ i)) := by
        rw [aggTerm_def, aggTerm_def, ← smul_sub, Finset.sum_sub_distrib]
      rw [hconst, hQ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_pow, inv_pow]
      have hcs : (∑ i : Fin N, ‖q i (x₁ i) - q i (x₂ i)‖) ^ 2 ≤
          (N : ℝ) * ∑ i : Fin N, ‖q i (x₁ i) - q i (x₂ i)‖ ^ 2 := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
            (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖q i (x₁ i) - q i (x₂ i)‖)
      have hlip_sum : ∑ i : Fin N, ‖q i (x₁ i) - q i (x₂ i)‖ ^ 2 ≤ c₃ ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [PiLp.sub_apply, mul_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (hq_lip i (x₁ i) (hx₁ i) (x₂ i) (hx₂ i)) 2
      have hnorm_sq : ‖∑ i : Fin N, (q i (x₁ i) - q i (x₂ i))‖ ^ 2 ≤
          (N : ℝ) * (c₃ ^ 2 * ‖x₁ - x₂‖ ^ 2) :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
          (hcs.trans (mul_le_mul_of_nonneg_left hlip_sum hN_pos.le))
      calc (N : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin N, (q i (x₁ i) - q i (x₂ i))‖ ^ 2)
          ≤ (N : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (c₃ ^ 2 * ‖x₁ - x₂‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sq (by positivity))
              hN_pos.le
        _ = (c₃ * ‖x₁ - x₂‖) ^ 2 := by have := hN_pos.ne'; field_simp
    have hrhs_nn : 0 ≤ c₃ * ‖x₁ - x₂‖ := mul_nonneg hc₃ (norm_nonneg _)
    nlinarith [norm_nonneg (aggConsensusVec (N := N) (aggTerm q x₁) -
      aggConsensusVec (N := N) (aggTerm q x₂))]

/-- Under Assumption 1, `aggPseudoGrad f q` is `(c₁ + c₂ * c₃)`-Lipschitz on
`GameTheory.piLpStrategySet Ω`. -/
theorem norm_aggPseudoGrad_sub_le (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    {x₁ x₂ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    (hx₁ : x₁ ∈ GameTheory.piLpStrategySet Ω) (hx₂ : x₂ ∈ GameTheory.piLpStrategySet Ω) :
    ‖aggPseudoGrad f q x₁ - aggPseudoGrad f q x₂‖ ≤ (c₁ + c₂ * c₃) * ‖x₁ - x₂‖ := by
  have h1 : aggPseudoGrad f q x₁ = aggExtendedMap f q x₁ (aggConsensusVec (aggTerm q x₁)) :=
    (aggExtendedMap_aggConsensusVec (fun i ↦ (h.hf_c1 i).differentiable one_ne_zero _)
      (fun i ↦ (h.hq_c1 i).differentiable one_ne_zero _)).symm
  have h2 : aggPseudoGrad f q x₂ = aggExtendedMap f q x₂ (aggConsensusVec (aggTerm q x₂)) :=
    (aggExtendedMap_aggConsensusVec (fun i ↦ (h.hf_c1 i).differentiable one_ne_zero _)
      (fun i ↦ (h.hq_c1 i).differentiable one_ne_zero _)).symm
  rw [h1, h2]
  set ζ₁ := aggConsensusVec (N := N) (aggTerm q x₁)
  set ζ₂ := aggConsensusVec (N := N) (aggTerm q x₂)
  have htri := norm_sub_le_norm_sub_add_norm_sub (aggExtendedMap f q x₁ ζ₁)
    (aggExtendedMap f q x₂ ζ₁) (aggExtendedMap f q x₂ ζ₂)
  have hux := h.hU_lip_x ζ₁ x₁ hx₁ x₂ hx₂
  have huζ := (h.hU_lip_ζ x₂ hx₂ ζ₁ ζ₂).trans (mul_le_mul_of_nonneg_left
    (norm_aggConsensusVec_aggTerm_sub_le h.hc₃_pos.le h.hq_lip hx₁ hx₂) h.hc₂_pos.le)
  linarith

/-- Under Assumption 1, `aggPseudoGrad f q` is continuous on `GameTheory.piLpStrategySet Ω`. -/
theorem continuousOn_aggPseudoGrad (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) :
    ContinuousOn (aggPseudoGrad f q) (GameTheory.piLpStrategySet Ω) := by
  let C : NNReal := ⟨c₁ + c₂ * c₃, add_nonneg h.hc₁_pos.le (mul_nonneg h.hc₂_pos.le h.hc₃_pos.le)⟩
  have hlip : LipschitzOnWith C (aggPseudoGrad f q) (GameTheory.piLpStrategySet Ω) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x₁ hx₁ x₂ hx₂; rw [dist_eq_norm, dist_eq_norm]
    exact norm_aggPseudoGrad_sub_le h hx₁ hx₂
  exact hlip.continuousOn

/-- Directional Fréchet-derivative bound on a Lipschitz convex domain. -/
theorem norm_fderiv_sub_le_of_lipschitzOn_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {g : E → F} {x y : E} {L : ℝ}
    (hS : Convex ℝ S) (hg : DifferentiableAt ℝ g x) (hx : x ∈ S) (hy : y ∈ S)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    ‖fderiv ℝ g x (y - x)‖ ≤ L * ‖y - x‖ := by
  have hline : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x))) (fderiv ℝ g x (y - x)) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
    have hg0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using hg.hasFDerivAt
    exact hg0.comp_hasDerivAt 0 hd
  refine le_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hline.hasDerivWithinAt).norm ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hmem : x + t • (y - x) ∈ S := by
    rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
    exact hS hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [slope_def_module, zero_smul, add_zero, sub_zero, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)]
  have hle := hlip (x + t • (y - x)) hmem x hx
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hle
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.1.le)).trans_eq
    (by field_simp [ht.1.ne'])

/-- Every convex subset `S` with nonempty interior is contained in the closure of its interior. -/
theorem convex_subset_closure_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hint : (interior S).Nonempty) : S ⊆ closure (interior S) := by
  rw [hS.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure

/-- Operator-norm bound on `fderiv ℝ g` across `S` when `g` is $C^1$, `L`-Lipschitz on `S`, and
`S ⊆ closure (interior S)`. -/
theorem opNorm_fderiv_le_of_lipschitzOn_closure_interior {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {g : E → F} {L : ℝ} (hg : ContDiff ℝ 1 g) (hL : 0 ≤ L)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hclos : S ⊆ closure (interior S)) : ∀ x ∈ S, ‖fderiv ℝ g x‖ ≤ L := by
  have hint_sub : interior S ⊆ {z : E | ‖fderiv ℝ g z‖ ≤ L} := fun z hz ↦ by
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hc_pos : 0 < (r / 2) / ‖v‖ := by positivity
      let w : E := z + ((r / 2) / ‖v‖) • v
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm, show w - z = ((r / 2) / ‖v‖) • v by simp [w],
          norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hv_pos.ne']; linarith
      have hdir := norm_fderiv_sub_le_of_lipschitzOn_convex (convex_ball z r)
        (hg.differentiable one_ne_zero z) (Metric.mem_ball_self hr_pos) hw_ball
        (fun u hu u' hu' ↦ hlip u (hball hu) u' (hball hu'))
      rw [show w - z = ((r / 2) / ‖v‖) • v by simp [w], map_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg hc_pos.le] at hdir
      nlinarith
  exact fun x hx ↦ closure_minimal hint_sub
    (isClosed_le (hg.continuous_fderiv one_ne_zero).norm continuous_const) (hclos hx)

/-- Directional Fréchet-derivative bound along chord differences `p₁ - p₂` of a convex Lipschitz
domain in finite dimensions, without requiring nonempty interior. -/
theorem norm_fderiv_sub_sub_le_of_lipschitzOn_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {g : E → F} {x p₁ p₂ : E} {L : ℝ}
    (hS : Convex ℝ S) (hg : ContDiff ℝ 1 g)
    (hx : x ∈ S) (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    ‖fderiv ℝ g x (p₁ - p₂)‖ ≤ L * ‖p₁ - p₂‖ := by
  have hint_bound : ∀ z ∈ intrinsicInterior ℝ S, ‖fderiv ℝ g z (p₁ - p₂)‖ ≤ L * ‖p₁ - p₂‖ := by
    intro z hz
    rcases mem_intrinsicInterior.mp hz with ⟨y, hy_int, hyz⟩
    have hv_dir : p₁ - p₂ ∈ (affineSpan ℝ S).direction := by
      simpa only [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hp₁) (subset_affineSpan ℝ S hp₂)
    let γ : ℝ → affineSpan ℝ S := fun t ↦
      ⟨z + t • (p₁ - p₂), by
        have hadd : (t • (p₁ - p₂)) +ᵥ (y : E) ∈ affineSpan ℝ S :=
          AffineSubspace.vadd_mem_of_mem_direction
            ((affineSpan ℝ S).direction.smul_mem t hv_dir) y.2
        simpa only [vadd_eq_add, hyz, add_comm] using hadd⟩
    have hγ_cont : ContinuousAt γ 0 :=
      (Continuous.subtype_mk (by fun_prop) _).continuousAt
    have hγ0 : γ 0 = y := Subtype.ext (by simp [γ, hyz])
    have hmem_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • (p₁ - p₂) ∈ S := by
      have h0 : γ ⁻¹' (Subtype.val ⁻¹' S) ∈ 𝓝 (0 : ℝ) :=
        hγ_cont.preimage_mem_nhds (hγ0 ▸ mem_interior_iff_mem_nhds.mp hy_int)
      filter_upwards [h0] with t ht
      exact ht
    have hline : HasDerivAt (fun t : ℝ ↦ g (z + t • (p₁ - p₂))) (fderiv ℝ g z (p₁ - p₂)) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ z + t • (p₁ - p₂)) (p₁ - p₂) 0 := by
        simpa only [one_smul] using
          ((hasDerivAt_id' (0 : ℝ)).smul_const (p₁ - p₂)).const_add z
      have hg0 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • (p₁ - p₂)) := by
        simpa only [zero_smul, add_zero] using (hg.differentiable one_ne_zero z).hasFDerivAt
      exact hg0.comp_hasDerivAt 0 hd
    refine le_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hline.hasDerivWithinAt).norm ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds hmem_nhds) self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht.2
    rw [slope_def_module, zero_smul, add_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hle := hlip (z + t • (p₁ - p₂)) ht.1 z (intrinsicInterior_subset hz)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht_pos.le)).trans_eq
      (by field_simp [ht_pos.ne'])
  have hclos : S ⊆ closure (intrinsicInterior ℝ S) := by
    rw [Convex.closure_intrinsicInterior_eq_closure hS]
    exact subset_closure
  have hclosed : IsClosed {z : E | ‖fderiv ℝ g z (p₁ - p₂)‖ ≤ L * ‖p₁ - p₂‖} :=
    isClosed_le ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
      continuous_const
  exact closure_minimal (fun z hz ↦ hint_bound z hz) hclosed (hclos hx)

/-- Orthogonal projection non-expansiveness for subtracting the consensus mean. -/
theorem norm_sub_aggConsensusVec_mean_le {N M : ℕ}
    (v : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    ‖v - aggConsensusVec ((N : ℝ)⁻¹ • ∑ i, v i)‖ ≤ ‖v‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Subsingleton.elim (v - aggConsensusVec (((0 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 0, v i)) 0,
      Subsingleton.elim v 0]
  · set m := (N : ℝ)⁻¹ • ∑ i : Fin N, v i
    set u := aggConsensusVec (N := N) m
    have horth : inner ℝ (v - u) u = 0 := by
      rw [PiLp.inner_apply]
      have hsum : (∑ i : Fin N, inner ℝ ((v - u) i) (u i)) =
          inner ℝ ((∑ i : Fin N, v i) - (N : ℝ) • m) m := by
        rw [inner_sub_left, sum_inner]
        simp [u, aggConsensusVec_apply, PiLp.sub_apply, inner_sub_left, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, real_inner_smul_left]
      have hm : (N : ℝ) • m = ∑ i : Fin N, v i := by
        dsimp only [m]; rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
      rw [hsum, hm, sub_self, inner_zero_left]
    have hpyth : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + ‖u‖ ^ 2 := by
      nth_rw 1 [show v = (v - u) + u by abel]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖u‖, norm_nonneg (v - u), norm_nonneg v]

end StandingAssumptionConsequences

/-! ### 3. Section 2 Preliminary Lemmas, Nash Uniqueness, and Gain Condition -/

section PreliminaryLemmas

/-- Projected fixed-point characterization of variational inequality solutions on a nonempty
complete convex set `D`. -/
theorem vi_iff_hilbertProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} (hne : D.Nonempty) (hcomp : IsComplete D) (hconv : Convex ℝ D)
    {F : E → E} {x : E} :
    GameTheory.IsVariationalInequalitySol D F x ↔
      ∀ θ : ℝ, 0 < θ → x = GameTheory.hilbertProjection D hne hcomp hconv (x - θ • F x) :=
  ⟨fun hvi _ hθ ↦
    ((GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
      hne hcomp hconv hθ).mp hvi).symm,
    fun hall ↦
      (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv one_pos).mpr
        (hall 1 one_pos).symm⟩

/-- On a nonempty compact convex subset `D` of a finite-dimensional real inner product space,
continuity of `F` on `D` implies that `SOL(D, F)` is nonempty and compact. -/
theorem vi_nonempty_and_isCompact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} (hne : D.Nonempty) (hcomp : IsCompact D)
    (hconv : Convex ℝ D) {F : E → E} (hF : ContinuousOn F D) :
    (GameTheory.viSolSet D F).Nonempty ∧ IsCompact (GameTheory.viSolSet D F) :=
  ⟨GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv hF,
    GameTheory.isCompact_viSolSet hcomp hF⟩

/-- If `F` is `κ`-strongly monotone on `D` with `0 < κ`, then `SOL(D, F)` has at most one
solution. -/
theorem vi_subsingleton_of_stronglyMonotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {F : E → E} {κ : ℝ} (hκ : 0 < κ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn D κ F) :
    (GameTheory.viSolSet D F).Subsingleton := fun _ hx₁ _ hx₂ ↦
  GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    (hstrong.isStrictlyMonotoneOperatorOn hκ) hx₁ hx₂

/-- For a nonnegative weight matrix `A : Matrix V V ℝ`, weight balance is equivalent to positive
semidefiniteness of `A.outLaplacian + A.outLaplacianᵀ`. -/
theorem isWeightBalanced_iff_posSemidef_outLaplacian_add_transpose {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) :
    A.IsWeightBalanced ↔ (A.outLaplacian + A.outLaplacianᵀ).PosSemidef := by
  refine ⟨fun hbal ↦ ?_, fun hpsd ↦ ?_⟩
  · rw [show A.outLaplacian + A.outLaplacianᵀ = (2 : ℝ) • A.symOutLaplacian by
      rw [Matrix.symOutLaplacian_def, smul_smul]; norm_num]
    exact (Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced
      (fun i j ↦ hA.apply_nonneg i j) hbal).smul (by positivity : (0 : ℝ) ≤ 2)
  · refine Matrix.isWeightBalanced_of_posSemidef_symOutLaplacian ?_
    rw [Matrix.symOutLaplacian_def]; exact hpsd.smul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)

/-- Unconditional forward direction: for any strongly connected nonnegative weight matrix `A` on a
nonempty finite vertex set, `0` is a simple root of `A.outLaplacian.charpoly`. -/
theorem rootMultiplicity_charpoly_outLaplacian_zero_of_isStronglyConnected {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix)
    (hconn : A.IsStronglyConnected) : A.outLaplacian.charpoly.rootMultiplicity 0 = 1 :=
  Matrix.rootMultiplicity_zero_charpoly_outLaplacian (fun i j ↦ hA.apply_nonneg i j) hconn

/-- Weight-balanced equivalence between strong connectivity and algebraic simplicity of the zero
eigenvalue of `A.outLaplacian`. -/
theorem isStronglyConnected_iff_rootMultiplicity_outLaplacian_zero_of_balanced {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix)
    (hbal : A.IsWeightBalanced) :
    A.IsStronglyConnected ↔ A.outLaplacian.charpoly.rootMultiplicity 0 = 1 :=
  Matrix.isStronglyConnected_iff_rootMultiplicity_zero_outLaplacian
    (fun i j ↦ hA.apply_nonneg i j) hbal

/-- Counterexample on `Fin 2` (`Matrix.unbalancedArcFin2`) showing that without weight balance,
algebraic simplicity of the zero eigenvalue of `A.outLaplacian` does not imply strong
connectivity. -/
theorem counterexample_lemma_p4_part2 :
    Matrix.unbalancedArcFin2.IsNonnegWeightMatrix ∧
      ¬ Matrix.unbalancedArcFin2.IsWeightBalanced ∧
      Matrix.unbalancedArcFin2.outLaplacian.charpoly.rootMultiplicity 0 = 1 ∧
      ¬ Matrix.unbalancedArcFin2.IsStronglyConnected := by
  obtain ⟨hnn, hnbal, hnconn, hmult⟩ := Matrix.unbalancedArcFin2_properties
  exact ⟨hnn, hnbal, hmult, hnconn⟩

end PreliminaryLemmas

section AggNashAndVI

variable {N n M : ℕ} {Ω K : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ} {ς : Fin N → ℝ} {κ c₁ c₂ c₃ : ℝ}

/-- Equivalence between Nash equilibrium and Stampacchia variational inequality solution on any
convex product subset `K i ⊆ Ω i` under Assumption 1 on `Ω`. -/
theorem isAggNashEquilibrium_iff_vi (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_conv : ∀ i, Convex ℝ (K i))
    {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))} :
    IsAggNashEquilibrium K f q x ↔
      GameTheory.IsVariationalInequalitySol
        (GameTheory.piLpStrategySet K) (aggPseudoGrad f q) x := by
  rw [isAggNashEquilibrium_iff, GameTheory.isVariationalInequalitySol_piLpStrategySet_iff,
    GameTheory.mem_piLpStrategySet_iff]
  refine ⟨fun ⟨hxK, hnash⟩ i ↦ ⟨hxK i, ?_⟩, fun hvi ↦ ⟨fun i ↦ (hvi i).1, fun i y hy ↦ ?_⟩⟩
  · have hxΩ : x ∈ GameTheory.piLpStrategySet Ω := fun j ↦ hK_sub j (hxK j)
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ aggPayoff f q i (piLpUpdate x i z)
    have hconvK : ConvexOn ℝ (K i) φ :=
      (convexOn_aggPayoff_update h i hxΩ).subset (hK_sub i) (hK_conv i)
    have hmin : IsMinOn φ (K i) (x i) := by
      rw [isMinOn_iff]; intro y hy; simpa only [φ, piLpUpdate_eq_self] using hnash i y hy
    have hgrad : HasGradientAt φ (gradient φ (x i)) (x i) :=
      (differentiableAt_aggPayoff_piLpUpdate (h.hf_c1 i) (h.hq_c1 i) x (x i)).hasGradientAt
    have hsol :=
      (GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn hconvK (hxK i) hgrad).mp hmin
    exact fun y hy ↦ by simpa [φ, aggPseudoGrad_apply] using hsol.2 y hy
  · have hxΩ : x ∈ GameTheory.piLpStrategySet Ω := fun j ↦ hK_sub j (hvi j).1
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ aggPayoff f q i (piLpUpdate x i z)
    have hconvK : ConvexOn ℝ (K i) φ :=
      (convexOn_aggPayoff_update h i hxΩ).subset (hK_sub i) (hK_conv i)
    have hgrad : HasGradientAt φ (gradient φ (x i)) (x i) :=
      (differentiableAt_aggPayoff_piLpUpdate (h.hf_c1 i) (h.hq_c1 i) x (x i)).hasGradientAt
    have hsol : GameTheory.IsVariationalInequalitySol (K i) (gradient φ) (x i) :=
      ⟨(hvi i).1, fun z hz ↦ by simpa [φ, aggPseudoGrad_apply] using (hvi i).2 z hz⟩
    have hmin := (GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn
      hconvK (hvi i).1 hgrad).mpr hsol
    simpa only [φ, piLpUpdate_eq_self] using isMinOn_iff.mp hmin y hy

/-- Existence and uniqueness of a Nash equilibrium on any nonempty compact convex product subset
`K i ⊆ Ω i` under Assumption 1 on `Ω`. -/
theorem existsUnique_isAggNashEquilibrium (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i)) :
    ∃! x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)), IsAggNashEquilibrium K f q x := by
  have hpi_sub : GameTheory.piLpStrategySet K ⊆ GameTheory.piLpStrategySet Ω :=
    fun x hx i ↦ hK_sub i (hx i)
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn
      (GameTheory.piLpStrategySet K) κ (aggPseudoGrad f q) :=
    fun x hx y hy ↦ h.hF_strong x (hpi_sub hx) y (hpi_sub hy)
  obtain ⟨xStar, hxStar⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    (GameTheory.nonempty_piLpStrategySet hK_ne) (GameTheory.isCompact_piLpStrategySet hK_comp)
    (GameTheory.convex_piLpStrategySet hK_conv) ((continuousOn_aggPseudoGrad h).mono hpi_sub)
  refine ⟨xStar, (isAggNashEquilibrium_iff_vi h hK_sub hK_conv).mpr hxStar, fun y hy ↦ ?_⟩
  exact vi_subsingleton_of_stronglyMonotone h.hκ_pos hstrong
    ((isAggNashEquilibrium_iff_vi h hK_sub hK_conv).mp hy) hxStar

/-- Unique Nash equilibrium profile $x^*(K)$ on a nonempty compact convex subset `K i ⊆ Ω i`. -/
noncomputable def aggUniqueNE (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hK_sub : ∀ i, K i ⊆ Ω i)
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsCompact (K i))
    (hK_conv : ∀ i, Convex ℝ (K i)) : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) :=
  (existsUnique_isAggNashEquilibrium h hK_sub hK_ne hK_comp hK_conv).choose

/-- Definitional unfolding of `aggUniqueNE`. -/
theorem aggUniqueNE_def (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hK_sub : ∀ i, K i ⊆ Ω i)
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsCompact (K i))
    (hK_conv : ∀ i, Convex ℝ (K i)) :
    aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv =
      (existsUnique_isAggNashEquilibrium h hK_sub hK_ne hK_comp hK_conv).choose := rfl

/-- `aggUniqueNE` is a Nash equilibrium of the aggregative game on `K`. -/
theorem aggUniqueNE_isAggNashEquilibrium (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i)) :
    IsAggNashEquilibrium K f q (aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv) :=
  (existsUnique_isAggNashEquilibrium h hK_sub hK_ne hK_comp hK_conv).choose_spec.1

/-- `aggUniqueNE` solves `VI(GameTheory.piLpStrategySet K, aggPseudoGrad f q)`. -/
theorem aggUniqueNE_isVI (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i)) :
    GameTheory.IsVariationalInequalitySol (GameTheory.piLpStrategySet K) (aggPseudoGrad f q)
      (aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv) :=
  (isAggNashEquilibrium_iff_vi h hK_sub hK_conv).mp
    (aggUniqueNE_isAggNashEquilibrium h hK_sub hK_ne hK_comp hK_conv)

/-- Uniqueness characterization of `aggUniqueNE`. -/
theorem aggUniqueNE_eq (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {y : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    (hy : IsAggNashEquilibrium K f q y) : y = aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv :=
  (existsUnique_isAggNashEquilibrium h hK_sub hK_ne hK_comp hK_conv).choose_spec.2 y hy

end AggNashAndVI

section GainCondition

/-- Existence of positive gains `β₁, β₂ > 0` satisfying `AggGainCondition` whenever
`κ, c₁, c₂, c₃, lam > 0`. -/
theorem exists_aggGainCondition {κ c₁ c₂ c₃ lam : ℝ}
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hlam : 0 < lam) :
    ∃ β₁ β₂ : ℝ, AggGainCondition κ c₁ c₂ c₃ lam β₁ β₂ := by
  set c := c₁ + c₂ * c₃
  have hc_pos : 0 < c := add_pos hc₁ (mul_pos hc₂ hc₃)
  let β₁ : ℝ := κ / c ^ 2
  have hβ₁_pos : 0 < β₁ := div_pos hκ (sq_pos_of_pos hc_pos)
  have hβ₁_lt : β₁ < 2 * κ / c ^ 2 := div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hc_pos)
  have hden_pos : 0 < 2 * κ - β₁ * c ^ 2 := by
    have hmul : β₁ * c ^ 2 = κ := div_mul_cancel₀ κ (pow_ne_zero 2 hc_pos.ne')
    linarith
  let rhs : ℝ := 2 * c₂ * c₃ * (2 + β₁ * κ + 2 * β₁ * c) / (lam * (2 * κ - β₁ * c ^ 2))
  have hrhs_pos : 0 < rhs := div_pos (by positivity) (mul_pos hlam hden_pos)
  exact ⟨β₁, rhs + 1, aggGainCondition_iff.mpr ⟨hβ₁_pos, hβ₁_lt, by linarith, by linarith⟩⟩

/-- Algebraic small-gain consequence of `AggGainCondition`. -/
theorem smallGain_of_aggGainCondition {κ c₁ c₂ c₃ lam β₁ β₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hlam : 0 < lam)
    (hg : AggGainCondition κ c₁ c₂ c₃ lam β₁ β₂) :
    let c := c₁ + c₂ * c₃
    let ξ₁ := (2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c)
    let b₁ := β₁ * c₂
    let ξ₂ := β₂ * lam - β₁ * c₂ * c₃
    let b₂ := c₃ * (2 + β₁ * c)
    0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ b₁ * b₂ < ξ₁ * ξ₂ := by
  rcases aggGainCondition_iff.mp hg with ⟨hβ₁_pos, hβ₁_lt, _, hβ₂_gt⟩
  set c := c₁ + c₂ * c₃
  have hc_pos : 0 < c := add_pos hc₁ (mul_pos hc₂ hc₃)
  have hden1 : 0 < 2 + β₁ * c := by positivity
  have hgap : 0 < 2 * κ - β₁ * c ^ 2 :=
    sub_pos.mpr ((lt_div_iff₀ (sq_pos_of_pos hc_pos)).mp hβ₁_lt)
  have hξ₁_num : 2 * β₁ * κ - β₁ ^ 2 * c ^ 2 = β₁ * (2 * κ - β₁ * c ^ 2) := by ring
  have hξ₁_pos : 0 < (2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c) := by
    rw [hξ₁_num]; exact div_pos (mul_pos hβ₁_pos hgap) hden1
  have hprod : 2 * c₂ * c₃ * (2 + β₁ * κ + 2 * β₁ * c) < β₂ * (lam * (2 * κ - β₁ * c ^ 2)) :=
    (div_lt_iff₀ (mul_pos hlam hgap)).mp hβ₂_gt
  have hid : 2 * c₂ * c₃ * (2 + β₁ * κ + 2 * β₁ * c) -
      β₁ * c₂ * c₃ * (2 * κ - β₁ * c ^ 2) = c₂ * c₃ * (2 + β₁ * c) ^ 2 := by ring
  have hkey : c₂ * c₃ * (2 + β₁ * c) ^ 2 <
      (2 * κ - β₁ * c ^ 2) * (β₂ * lam - β₁ * c₂ * c₃) := by linarith
  have hξ₂_pos : 0 < β₂ * lam - β₁ * c₂ * c₃ :=
    pos_of_mul_pos_right (lt_trans (by positivity) hkey) hgap.le
  have hsg : (β₁ * c₂) * (c₃ * (2 + β₁ * c)) <
      ((2 * β₁ * κ - β₁ ^ 2 * c ^ 2) / (2 + β₁ * c)) * (β₂ * lam - β₁ * c₂ * c₃) := by
    rw [hξ₁_num, div_mul_eq_mul_div, lt_div_iff₀ hden1]
    linarith [mul_lt_mul_of_pos_left hkey hβ₁_pos]
  exact ⟨hξ₁_pos, hξ₂_pos, mul_nonneg hβ₁_pos.le hc₂.le, mul_nonneg hc₃.le hden1.le, hsg⟩

end GainCondition

end Papers.arxiv_2108_12142
