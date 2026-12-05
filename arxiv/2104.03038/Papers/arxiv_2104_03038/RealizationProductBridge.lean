module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03038.OrderedComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

import Mathlib.Topology.MetricSpace.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Retraction
import TauCeti.Data.Finsupp.OrderedCoupling.Uniqueness

/-!
# Metric-to-Weak Retraction and Product Realization Bridges for Arbitrary Complexes

Unconditional (finite- or infinite-complex) realization bridges supporting Lemma 3.16
($\mathsf{TC}^\Sigma_n(|K|) \le \mathsf{SC}^{\Sigma, r}_n(K)$) of Amit Kumar Paul and Debasis Sen,
*Simplicial and combinatorial versions of higher symmetric topological complexity*
(`arXiv:2104.03038v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03038.metricToWeakRetraction`: equivariant retraction converting
  $\ell^1$-continuous maps into weakly continuous maps on `K.Realization` without `[Finite V]`.
- `Papers.arxiv_2104_03038.tendsto_l1HalfDist_invOrderedPowerRealizationMap`:
  $\ell^1$-continuity of the inverse power realization map $\Phi^{-1} : |K|^n \to |K^n|$ via
  ordered coupling stability.
- `Papers.arxiv_2104_03038.orderedPowerSplitMap`,
  `Papers.arxiv_2104_03038.continuous_straightLine_orderedPowerSplitMap`: equivariant continuous
  splitting $|K|^n \to |K^n|$ and coordinatewise straight-line homotopies to the projections.
- `Papers.arxiv_2104_03038.isActionInvariant_openSimplicialNeighborhood`,
  `Papers.arxiv_2104_03038.openSimplicialNeighborhoodRetraction_equivariant`,
  `Papers.arxiv_2104_03038.openSimplicialNeighborhoodDeformation_equivariant`: equivariance of
  simplicial neighborhood retractions and deformations.

## Source correspondence

- `main.tex` (`arXiv:2104.03038v1`), Lemma 3.16
  (lines 514–533): unconditional realization-product splitting and equivariant neighborhood
  deformation infrastructure.
-/

public section

open Finset Topology Filter TauCeti TauCeti.SetLike Finsupp
open AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace Papers.arxiv_2104_03038

private def mkRealization {V : Type*} (K : AbstractSimplicialComplex V) (x : V →₀ ℝ)
    (hsupp : x.support ∈ K) (hnn : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r ↦ r) = 1) :
    K.Realization := by
  classical
  exact ⟨x, (mem_realization_iff (K := K)).mpr ⟨x.support, hsupp, by
    rw [Finset.coe_image]
    exact mem_standardSimplex_iff.mpr ⟨hnn, hsum, Finset.Subset.rfl⟩⟩⟩

private noncomputable def mkLineRealization {V : Type*} (K : AbstractSimplicialComplex V)
    (t : unitInterval) (a b : V →₀ ℝ) (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_sum : a.sum (fun _ r ↦ r) = 1) (hb_sum : b.sum (fun _ r ↦ r) = 1)
    {τ : Finset V} (hτ : τ ∈ K) (ha_sub : a.support ⊆ τ) (hb_sub : b.support ⊆ τ) :
    K.Realization := by
  classical
  have hsum : ((1 - (t : ℝ)) • a + (t : ℝ) • b).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, ha_sum, hb_sum]
    ring
  have hsupp_sub : ((1 - (t : ℝ)) • a + (t : ℝ) • b).support ⊆ τ :=
    Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_smul.trans ha_sub) (Finsupp.support_smul.trans hb_sub))
  have hne : ((1 - (t : ℝ)) • a + (t : ℝ) • b).support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [Finsupp.sum, hemp, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  exact mkRealization K ((1 - (t : ℝ)) • a + (t : ℝ) • b)
    (K.isRelLowerSet_faces.mem_of_le hτ hsupp_sub hne)
    (fun v ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (ha_nn v))
      (mul_nonneg t.2.1 (hb_nn v))) hsum

/-! ### 1. Metric-to-Weak Retraction `metricToWeakRetraction` -/

section MetricToWeak

variable {V : Type*}

/-- Maximum barycentric coordinate of a point `x : K.Realization`. -/
noncomputable def maxCoeff (K : AbstractSimplicialComplex V) (x : K.Realization) : ℝ :=
  x.1.support.sup' (K.isRelLowerSet_faces (support_mem K x)).1 (fun w ↦ x.1 w)

theorem maxCoeff_def (K : AbstractSimplicialComplex V) (x : K.Realization) :
    maxCoeff K x =
      x.1.support.sup' (K.isRelLowerSet_faces (support_mem K x)).1 (fun w ↦ x.1 w) := by
  rfl

theorem maxCoeff_pos (K : AbstractSimplicialComplex V) (x : K.Realization) :
    0 < maxCoeff K x := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
  exact (Realization.pos_of_mem_support K x hv).trans_le
    (Finset.le_sup' (fun w ↦ x.1 w) hv)

theorem le_maxCoeff (K : AbstractSimplicialComplex V) (x : K.Realization) (w : V) :
    x.1 w ≤ maxCoeff K x := by
  by_cases hw : w ∈ x.1.support
  · exact Finset.le_sup' (fun u ↦ x.1 u) hw
  · rw [Finsupp.notMem_support_iff.mp hw]; exact (maxCoeff_pos K x).le

theorem exists_eq_maxCoeff (K : AbstractSimplicialComplex V) (x : K.Realization) :
    ∃ v ∈ x.1.support, x.1 v = maxCoeff K x := by
  obtain ⟨v, hv, hmv⟩ :=
    Finset.exists_mem_eq_sup' (K.isRelLowerSet_faces (support_mem K x)).1 (fun w ↦ x.1 w)
  exact ⟨v, hv, hmv.symm⟩

theorem abs_maxCoeff_sub_le_l1HalfDist (K : AbstractSimplicialComplex V) (x y : K.Realization) :
    |maxCoeff K x - maxCoeff K y| ≤ l1HalfDist K x y := by
  have hle (a b : K.Realization) : maxCoeff K a ≤ maxCoeff K b + l1HalfDist K a b := by
    obtain ⟨v, _, hv⟩ := exists_eq_maxCoeff K a
    have h1 := le_abs_self (a.1 v - b.1 v)
    have h2 := abs_sub_le_l1HalfDist K a b v
    have h3 := le_maxCoeff K b v
    linarith
  exact abs_le.mpr ⟨by linarith [hle y x, l1HalfDist_comm K x y], by linarith [hle x y]⟩

private noncomputable def metricRaw (K : AbstractSimplicialComplex V) (x : K.Realization) :
    V →₀ ℝ :=
  x.1.mapRange (fun r ↦ max 0 (r - (1 / 2 : ℝ) * maxCoeff K x))
    (max_eq_left (by linarith [maxCoeff_pos K x]))

private lemma metricRaw_apply (K : AbstractSimplicialComplex V) (x : K.Realization) (w : V) :
    metricRaw K x w = max 0 (x.1 w - (1 / 2 : ℝ) * maxCoeff K x) :=
  Finsupp.mapRange_apply

private lemma metricRaw_nonneg (K : AbstractSimplicialComplex V) (x : K.Realization) (w : V) :
    0 ≤ metricRaw K x w := by
  rw [metricRaw_apply]; exact le_max_left _ _

private lemma support_metricRaw_subset (K : AbstractSimplicialComplex V) (x : K.Realization) :
    (metricRaw K x).support ⊆ x.1.support :=
  Finsupp.support_mapRange

private lemma support_metricRaw_nonempty (K : AbstractSimplicialComplex V) (x : K.Realization) :
    (metricRaw K x).support.Nonempty := by
  obtain ⟨v₀, _, hmv⟩ := exists_eq_maxCoeff K x
  refine ⟨v₀, Finsupp.mem_support_iff.mpr ?_⟩
  rw [metricRaw_apply, hmv]
  exact ne_of_gt (lt_max_of_lt_right (by linarith [maxCoeff_pos K x]))

private lemma metricDenom_pos (K : AbstractSimplicialComplex V) (x : K.Realization) :
    0 < (metricRaw K x).sum (fun _ r ↦ r) := by
  obtain ⟨v₀, _, hmv⟩ := exists_eq_maxCoeff K x
  have hv₀_raw : 0 < metricRaw K x v₀ := by
    rw [metricRaw_apply, hmv]; exact lt_max_of_lt_right (by linarith [maxCoeff_pos K x])
  exact hv₀_raw.trans_le (Finset.single_le_sum (fun w _ ↦ metricRaw_nonneg K x w)
    (Finsupp.mem_support_iff.mpr hv₀_raw.ne'))

/-- Equivariant retraction on `K.Realization` thresholding small coordinates relative to the
maximum coordinate and renormalizing, turning $\ell^1$-continuous maps into weakly continuous
maps without `[Finite V]`. -/
noncomputable def metricToWeakRetraction (K : AbstractSimplicialComplex V) :
    K.Realization → K.Realization := fun x ↦
  let d := (metricRaw K x).sum (fun _ r ↦ r)
  mkRealization K (d⁻¹ • metricRaw K x)
    (K.isRelLowerSet_faces.mem_of_le (support_mem K x)
      (Finsupp.support_smul.trans (support_metricRaw_subset K x))
      (by
        rw [Finsupp.support_smul_eq (inv_ne_zero (metricDenom_pos K x).ne')]
        exact support_metricRaw_nonempty K x))
    (fun w ↦ mul_nonneg (inv_nonneg.mpr (metricDenom_pos K x).le) (metricRaw_nonneg K x w))
    (by
      rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
      simp only [smul_eq_mul, ← Finsupp.mul_sum]
      exact inv_mul_cancel₀ (metricDenom_pos K x).ne')

private lemma metricToWeakRetraction_val_eq (K : AbstractSimplicialComplex V)
    (x : K.Realization) :
    (metricToWeakRetraction K x).1 =
      ((metricRaw K x).sum (fun _ r ↦ r))⁻¹ • metricRaw K x := by
  dsimp [metricToWeakRetraction, mkRealization]

theorem metricToWeakRetraction_apply_val (K : AbstractSimplicialComplex V) (x : K.Realization)
    (w : V) :
    (metricToWeakRetraction K x).1 w =
      max 0 (x.1 w - (1 / 2 : ℝ) * maxCoeff K x) /
        ∑ u ∈ x.1.support, max 0 (x.1 u - (1 / 2 : ℝ) * maxCoeff K x) := by
  rw [metricToWeakRetraction_val_eq, Finsupp.smul_apply, smul_eq_mul, metricRaw_apply,
    inv_mul_eq_div]
  congr 1
  rw [Finsupp.sum_of_support_subset _ (support_metricRaw_subset K x) _ (fun _ _ ↦ rfl)]
  exact Finset.sum_congr rfl fun u _ ↦ metricRaw_apply K x u

theorem support_metricToWeakRetraction_subset (K : AbstractSimplicialComplex V)
    (x : K.Realization) :
    (metricToWeakRetraction K x).1.support ⊆ x.1.support := by
  rw [metricToWeakRetraction_val_eq]
  exact Finsupp.support_smul.trans (support_metricRaw_subset K x)

theorem metricToWeakRetraction_support_subset_of_l1HalfDist_lt (K : AbstractSimplicialComplex V)
    {x x₀ : K.Realization} (h : l1HalfDist K x x₀ < maxCoeff K x₀ / 4) :
    (metricToWeakRetraction K x).1.support ⊆ x₀.1.support := by
  intro w hw
  by_contra hnot
  have hw_pos : 0 < (metricToWeakRetraction K x).1 w := Realization.pos_of_mem_support K _ hw
  rw [metricToWeakRetraction_val_eq, Finsupp.smul_apply, smul_eq_mul,
    mul_pos_iff_of_pos_left (inv_pos.mpr (metricDenom_pos K x)), metricRaw_apply] at hw_pos
  have h1 : (1 / 2 : ℝ) * maxCoeff K x < x.1 w := by
    by_contra hle; push Not at hle
    have hmax : max 0 (x.1 w - (1 / 2 : ℝ) * maxCoeff K x) = 0 := max_eq_left (by linarith)
    linarith
  have hxw : x.1 w ≤ l1HalfDist K x x₀ := by
    have ha := abs_sub_le_l1HalfDist K x x₀ w
    rw [Finsupp.notMem_support_iff.mp hnot, sub_zero,
      abs_of_nonneg (Realization.nonneg K x w)] at ha
    exact ha
  have hm : maxCoeff K x₀ - l1HalfDist K x x₀ ≤ maxCoeff K x := by
    linarith [(abs_le.mp (abs_maxCoeff_sub_le_l1HalfDist K x x₀)).1]
  have hm₀ := maxCoeff_pos K x₀
  linarith

theorem continuous_comp_metricToWeakRetraction {Z : Type*} [TopologicalSpace Z]
    (K : AbstractSimplicialComplex V) (f : Z → K.Realization)
    (hf : ∀ z₀ : Z, Filter.Tendsto (fun z ↦ l1HalfDist K (f z) (f z₀)) (𝓝 z₀) (𝓝 0)) :
    Continuous (metricToWeakRetraction K ∘ f) := by
  classical
  have hcoord : ∀ w : V, Continuous (fun z : Z ↦ (f z).1 w) := fun w ↦
    continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [(hf z₀).eventually (Iio_mem_nhds hε)] with z hz
      rw [Real.dist_eq]
      exact (abs_sub_le_l1HalfDist K (f z) (f z₀) w).trans_lt hz
  have hmax : Continuous (fun z : Z ↦ maxCoeff K (f z)) :=
    continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [(hf z₀).eventually (Iio_mem_nhds hε)] with z hz
      rw [Real.dist_eq]
      exact (abs_maxCoeff_sub_le_l1HalfDist K (f z) (f z₀)).trans_lt hz
  have hraw : ∀ w : V, Continuous (fun z : Z ↦ metricRaw K (f z) w) := fun w ↦ by
    simp_rw [metricRaw_apply]
    exact continuous_const.max ((hcoord w).sub (continuous_const.mul hmax))
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  let σ : Face K := ⟨(f z₀).1.support, support_mem K (f z₀)⟩
  have hm_pos : 0 < maxCoeff K (f z₀) / 4 := div_pos (maxCoeff_pos K (f z₀)) (by norm_num)
  obtain ⟨U, hUs, hUopen, hz₀U⟩ := mem_nhds_iff.mp
    ((hf z₀).eventually (Iio_mem_nhds hm_pos))
  have hsupp_U : ∀ z : U, (metricToWeakRetraction K (f z.1)).1.support ⊆ σ.1 := fun z ↦
    metricToWeakRetraction_support_subset_of_l1HalfDist_lt K (hUs z.2)
  let g : U → StandardSimplex σ.1 := fun z ↦
    ⟨(metricToWeakRetraction K (f z.1)).1, by
      rw [Finset.coe_image]
      exact (mem_standardSimplex_iff (σ := σ.1)).mpr
        ⟨Realization.nonneg K _, Realization.sum_eq_one K _, hsupp_U z⟩⟩
  have hg_cont : Continuous g := by
    refine continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)
    have hsupp_raw (z : U) : (metricRaw K (f z.1)).support ⊆ σ.1 := fun v hv ↦ by
      refine hsupp_U z ?_
      rw [metricToWeakRetraction_val_eq,
        Finsupp.support_smul_eq (inv_ne_zero (metricDenom_pos K (f z.1)).ne')]
      exact hv
    have hdenom_eq (z : U) :
        (metricRaw K (f z.1)).sum (fun _ r ↦ r) = ∑ v ∈ σ.1, metricRaw K (f z.1) v :=
      Finsupp.sum_of_support_subset _ (hsupp_raw z) _ fun _ _ ↦ rfl
    have hdenom_cont : Continuous (fun z : U ↦ ∑ v ∈ σ.1, metricRaw K (f z.1) v) :=
      continuous_finsetSum σ.1 fun v _ ↦ (hraw v).comp continuous_subtype_val
    have hdenom_ne (z : U) : ∑ v ∈ σ.1, metricRaw K (f z.1) v ≠ 0 := by
      rw [← hdenom_eq z]; exact (metricDenom_pos K (f z.1)).ne'
    have hfun : (fun z : U ↦ ((fun x : StandardSimplex σ.1 ↦ (x.1 : V → ℝ)) ∘ g) z w) =
        fun z : U ↦ metricRaw K (f z.1) w / ∑ v ∈ σ.1, metricRaw K (f z.1) v := by
      ext z
      change (metricToWeakRetraction K (f z.1)).1 w = _
      rw [metricToWeakRetraction_val_eq, Finsupp.smul_apply, smul_eq_mul, inv_mul_eq_div,
        hdenom_eq z]
    rw [hfun]
    exact ((hraw w).comp continuous_subtype_val).div hdenom_cont hdenom_ne
  have hOn : ContinuousOn (metricToWeakRetraction K ∘ f) U :=
    continuousOn_iff_continuous_domRestrict.mpr
      (((continuous_faceInclusion K σ).comp hg_cont).congr fun z ↦
        Subtype.ext (faceInclusion_val K σ (g z)))
  exact hOn.continuousAt (hUopen.mem_nhds hz₀U)

theorem metricToWeakRetraction_actionSimplicialMap {G : Type*} [Group G] [DecidableEq V]
    {act : G → V → V} {K : AbstractSimplicialComplex V}
    (hact : IsSimplicialComplexAction G act K) (g : G) (x : K.Realization) :
    metricToWeakRetraction K ((actionSimplicialMap hact g).realizationMap x) =
      (actionSimplicialMap hact g).realizationMap (metricToWeakRetraction K x) := by
  obtain ⟨hact1, hactmul, _⟩ := (isSimplicialComplexAction_def G act K).mp hact
  have hinj := hact.injective g
  have hcoe : ⇑(actionSimplicialMap hact g) = act g :=
    funext fun v ↦ actionSimplicialMap_apply hact g v
  have hval (z : K.Realization) (v : V) :
      ((actionSimplicialMap hact g).realizationMap z).1 (act g v) = z.1 v := by
    rw [SimplicialMap.realizationMap_val, hcoe]
    exact Finsupp.mapDomain_apply_of_injective hinj z.1 v
  have hmax : maxCoeff K ((actionSimplicialMap hact g).realizationMap x) = maxCoeff K x := by
    apply le_antisymm
    · obtain ⟨w, _, hmw⟩ := exists_eq_maxCoeff K ((actionSimplicialMap hact g).realizationMap x)
      have hw : w = act g (act g⁻¹ w) := by rw [← hactmul, mul_inv_cancel, hact1]
      rw [← hmw, hw, hval x]
      exact le_maxCoeff K x _
    · obtain ⟨v, _, hmv⟩ := exists_eq_maxCoeff K x
      rw [← hmv, ← hval x v]
      exact le_maxCoeff K _ _
  have hraw : metricRaw K ((actionSimplicialMap hact g).realizationMap x) =
      Finsupp.mapDomain (act g) (metricRaw K x) := by
    ext w
    have hw : w = act g (act g⁻¹ w) := by rw [← hactmul, mul_inv_cancel, hact1]
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    rw [metricRaw_apply, hval x, hmax, Finsupp.mapDomain_apply_of_injective hinj, metricRaw_apply]
  have hden : (metricRaw K ((actionSimplicialMap hact g).realizationMap x)).sum (fun _ r ↦ r) =
      (metricRaw K x).sum (fun _ r ↦ r) := by
    rw [hraw]
    exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  apply Subtype.ext
  rw [metricToWeakRetraction_val_eq, hden, hraw, SimplicialMap.realizationMap_val, hcoe,
    metricToWeakRetraction_val_eq, Finsupp.mapDomain_smul]

end MetricToWeak

/-! ### 2. `l1HalfDist` Continuity of `Φ⁻¹` via Ordered Coupling Stability -/

section CouplingStability

/-- `x ↦ l1HalfDist K x x₀` is continuous in the weak topology for any complex `K`. -/
theorem continuous_l1HalfDist_left {V : Type*} (K : AbstractSimplicialComplex V)
    (x₀ : K.Realization) :
    Continuous (fun x ↦ l1HalfDist K x x₀) := by
  classical
  rw [continuous_iff_faceInclusion]
  intro σ
  let s : Finset V := σ.1 ∪ x₀.1.support
  have heq : ((fun x ↦ l1HalfDist K x x₀) ∘ faceInclusion K σ) =
      fun y : StandardSimplex σ.1 ↦ (1 / 2 : ℝ) * ∑ v ∈ s, |y.1 v - x₀.1 v| := by
    ext y
    have hy : (faceInclusion K σ y).1.support ⊆ s := by
      rw [faceInclusion_val]
      exact (StandardSimplex.support_subset y).trans Finset.subset_union_left
    change l1HalfDist K (faceInclusion K σ y) x₀ = _
    rw [l1HalfDist_eq_sum K hy Finset.subset_union_right]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by rw [faceInclusion_val]
  rw [heq]
  have hcoord (v : V) : Continuous (fun y : StandardSimplex σ.1 ↦ y.1 v) :=
    (continuous_apply v).comp (continuous_induced_dom (f := fun y : StandardSimplex σ.1 ↦
      (y.1 : V → ℝ)))
  exact continuous_const.mul
    (continuous_finsetSum s fun v _ ↦ ((hcoord v).sub continuous_const).abs)

theorem tendsto_l1HalfDist_self {V : Type*} (K : AbstractSimplicialComplex V)
    (x₀ : K.Realization) :
    Filter.Tendsto (fun x ↦ l1HalfDist K x x₀) (𝓝 x₀) (𝓝 0) :=
  l1HalfDist_self K x₀ ▸ (continuous_l1HalfDist_left K x₀).continuousAt.tendsto

theorem continuous_metricToWeakRetraction {V : Type*} (K : AbstractSimplicialComplex V) :
    Continuous (metricToWeakRetraction K) :=
  continuous_comp_metricToWeakRetraction K id (tendsto_l1HalfDist_self K)

private lemma abs_min_sub_min_le (x₁ x₂ y₁ y₂ : ℝ) :
    |min x₁ y₁ - min x₂ y₂| ≤ |x₁ - x₂| + |y₁ - y₂| := by
  have hx := abs_le.mp (le_refl |x₁ - x₂|)
  have hy := abs_le.mp (le_refl |y₁ - y₂|)
  rcases le_total x₁ y₁ with h1 | h1 <;> rcases le_total x₂ y₂ with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;> rw [abs_le] <;>
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma abs_sum_indicator_sub_le {γ : Type*} (u₁ u₂ : γ →₀ ℝ) (s : Set γ) :
    |u₁.sum (fun x r ↦ s.indicator (fun _ ↦ r) x) -
        u₂.sum (fun x r ↦ s.indicator (fun _ ↦ r) x)| ≤
      (u₁ - u₂).sum (fun _ r ↦ |r|) := by
  classical
  have hsub : u₁.sum (fun x r ↦ s.indicator (fun _ ↦ r) x) -
      u₂.sum (fun x r ↦ s.indicator (fun _ ↦ r) x) =
      (u₁ - u₂).sum (fun x r ↦ s.indicator (fun _ ↦ r) x) := by
    rw [← Finsupp.sum_sub_index (h := fun x (r : ℝ) ↦ s.indicator (fun _ ↦ r) x)]
    intro x r₁ r₂
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hsub, Finsupp.sum, Finsupp.sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  by_cases hx : x ∈ s <;> simp [hx]

private lemma sum_union_le_add_nonneg {γ : Type*} [DecidableEq γ] (A B : Finset γ)
    (φ : γ → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    ∑ x ∈ A ∪ B, φ x ≤ (∑ x ∈ A, φ x) + ∑ x ∈ B, φ x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := φ)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, φ x := Finset.sum_nonneg fun x _ ↦ hφ x
  linarith

private lemma sum_filter_not_mem_mapDomain_le {γ δ : Type*} [DecidableEq δ] (v : γ →₀ ℝ)
    (hv : ∀ p, 0 ≤ v p) (proj : γ → δ) (f : δ →₀ ℝ) :
    ∑ p ∈ v.support with proj p ∉ f.support, v p ≤
      (f - Finsupp.mapDomain proj v).sum (fun _ r ↦ |r|) := by
  classical
  let f' := Finsupp.mapDomain proj v
  have hf'_nn : ∀ a, 0 ≤ f' a := Finsupp.mapDomain_nonneg hv
  have hsum1 : ∑ p ∈ v.support with proj p ∉ f.support, v p =
      v.sum (fun p r ↦ if proj p ∉ f.support then r else 0) := by
    rw [Finsupp.sum, Finset.sum_filter]
  have hsum2 : v.sum (fun p r ↦ if proj p ∉ f.support then r else 0) =
      f'.sum (fun a r ↦ if a ∉ f.support then r else 0) :=
    (Finsupp.sum_mapDomain_index (f := proj) (s := v)
      (h := fun a (r : ℝ) ↦ if a ∉ f.support then r else 0)
      (fun a ↦ by split_ifs <;> rfl) (fun a r₁ r₂ ↦ by split_ifs <;> simp)).symm
  rw [hsum1, hsum2, Finsupp.sum, ← Finset.sum_filter, Finsupp.sum]
  have hsub : f'.support.filter (· ∉ f.support) ⊆ (f - f').support := fun a ha ↦ by
    rw [Finset.mem_filter] at ha
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.notMem_support_iff.mp ha.2,
      zero_sub, neg_ne_zero]
    exact Finsupp.mem_support_iff.mp ha.1
  refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ abs_nonneg _)
  rw [Finsupp.sub_apply, Finsupp.notMem_support_iff.mp (Finset.mem_filter.mp ha).2,
    zero_sub, abs_neg, abs_of_nonneg (hf'_nn a)]

/-- Quantitative 2-factor $\ell^1$ stability for nonnegative chain-supported couplings on products
of partial orders. -/
theorem orderedCoupling_l1_le {α β : Type*} [PartialOrder α] [PartialOrder β]
    (w v : (α × β) →₀ ℝ) (hw : ∀ p, 0 ≤ w p) (hv : ∀ p, 0 ≤ v p)
    (hcw : IsChain (· ≤ ·) (w.support : Set (α × β)))
    (hcv : IsChain (· ≤ ·) (v.support : Set (α × β))) :
    let f := Finsupp.mapDomain Prod.fst w
    let g := Finsupp.mapDomain Prod.snd w
    let f' := Finsupp.mapDomain Prod.fst v
    let g' := Finsupp.mapDomain Prod.snd v
    (w - v).sum (fun _ r ↦ |r|) ≤
      (4 * (f.support.card : ℝ) * (g.support.card : ℝ) + 1) *
        ((f - f').sum (fun _ r ↦ |r|) + (g - g').sum (fun _ r ↦ |r|)) := by
  classical
  intro f g f' g'
  let D : ℝ := (f - f').sum (fun _ r ↦ |r|) + (g - g').sum (fun _ r ↦ |r|)
  have hrect (s : Set α) (t : Set β) (hs : IsLowerSet s) (ht : IsLowerSet t) :
      |w.sum (fun p r ↦ (s ×ˢ t).indicator (fun _ ↦ r) p) -
        v.sum (fun p r ↦ (s ×ˢ t).indicator (fun _ ↦ r) p)| ≤ D := by
    rw [Finsupp.sum_indicator_prod_eq_inf w hw hcw hs ht,
      Finsupp.sum_indicator_prod_eq_inf v hv hcv hs ht]
    have hm1 (u : (α × β) →₀ ℝ) :
        u.sum (fun p r ↦ s.indicator (fun _ ↦ r) p.1) =
          (Finsupp.mapDomain Prod.fst u).sum (fun a r ↦ s.indicator (fun _ ↦ r) a) :=
      (Finsupp.sum_mapDomain_index (f := Prod.fst) (s := u)
        (h := fun a (r : ℝ) ↦ s.indicator (fun _ ↦ r) a)
        (by simp) (by simp [Set.indicator_add])).symm
    have hm2 (u : (α × β) →₀ ℝ) :
        u.sum (fun p r ↦ t.indicator (fun _ ↦ r) p.2) =
          (Finsupp.mapDomain Prod.snd u).sum (fun b r ↦ t.indicator (fun _ ↦ r) b) :=
      (Finsupp.sum_mapDomain_index (f := Prod.snd) (s := u)
        (h := fun b (r : ℝ) ↦ t.indicator (fun _ ↦ r) b)
        (by simp) (by simp [Set.indicator_add])).symm
    rw [hm1 w, hm1 v, hm2 w, hm2 v]
    exact (abs_min_sub_min_le _ _ _ _).trans
      (add_le_add (abs_sum_indicator_sub_le f f' s) (abs_sum_indicator_sub_le g g' t))
  have hpoint (a : α) (b : β) : |w (a, b) - v (a, b)| ≤ 4 * D := by
    have hw_eq := Finsupp.sum_indicator_Iic_prod_add_sum_indicator_Iio_prod w a b
    have hv_eq := Finsupp.sum_indicator_Iic_prod_add_sum_indicator_Iio_prod v a b
    have h1 := abs_le.mp (hrect (Set.Iic a) (Set.Iic b) (IsLowerSet.Iic a) (IsLowerSet.Iic b))
    have h2 := abs_le.mp (hrect (Set.Iio a) (Set.Iio b) (IsLowerSet.Iio a) (IsLowerSet.Iio b))
    have h3 := abs_le.mp (hrect (Set.Iio a) (Set.Iic b) (IsLowerSet.Iio a) (IsLowerSet.Iic b))
    have h4 := abs_le.mp (hrect (Set.Iic a) (Set.Iio b) (IsLowerSet.Iic a) (IsLowerSet.Iio b))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hw_supp : w.support ⊆ f.support ×ˢ g.support := fun ⟨a, b⟩ hab ↦
    Finset.mem_product.mpr
      ⟨by rw [support_mapDomain_of_nonneg hw Prod.fst]; exact Finset.mem_image_of_mem _ hab,
       by rw [support_mapDomain_of_nonneg hw Prod.snd]; exact Finset.mem_image_of_mem _ hab⟩
  have hout : ∑ p ∈ (w - v).support \ (f.support ×ˢ g.support), |(w - v) p| ≤ D := by
    have hsub_v : (w - v).support \ (f.support ×ˢ g.support) ⊆
        v.support.filter (fun p ↦ p.1 ∉ f.support) ∪
          v.support.filter (fun p ↦ p.2 ∉ g.support) := fun p hp ↦ by
      rw [Finset.mem_sdiff] at hp
      have hw0 : w p = 0 := Finsupp.notMem_support_iff.mp fun hwp ↦ hp.2 (hw_supp hwp)
      have hv_supp : p ∈ v.support := by
        have h := hp.1
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply, hw0, zero_sub, neg_ne_zero] at h
        exact Finsupp.mem_support_iff.mpr h
      rw [Finset.mem_product, not_and_or] at hp
      rcases hp.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv_supp, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv_supp, h2⟩)
    have heq_v : ∑ p ∈ (w - v).support \ (f.support ×ˢ g.support), |(w - v) p| =
        ∑ p ∈ (w - v).support \ (f.support ×ˢ g.support), v p :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hw0 : w p = 0 :=
          Finsupp.notMem_support_iff.mp fun hwp ↦ (Finset.mem_sdiff.mp hp).2 (hw_supp hwp)
        rw [Finsupp.sub_apply, hw0, zero_sub, abs_neg, abs_of_nonneg (hv p)]
    rw [heq_v]
    calc ∑ p ∈ (w - v).support \ (f.support ×ˢ g.support), v p
        ≤ ∑ p ∈ v.support.filter (fun p ↦ p.1 ∉ f.support) ∪
            v.support.filter (fun p ↦ p.2 ∉ g.support), v p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_v fun p _ _ ↦ hv p
      _ ≤ (∑ p ∈ v.support with p.1 ∉ f.support, v p) +
            (∑ p ∈ v.support with p.2 ∉ g.support, v p) :=
          sum_union_le_add_nonneg _ _ v hv
      _ ≤ D := add_le_add (sum_filter_not_mem_mapDomain_le v hv Prod.fst f)
          (sum_filter_not_mem_mapDomain_le v hv Prod.snd g)
  have hin : ∑ p ∈ f.support ×ˢ g.support, |(w - v) p| ≤
      4 * (f.support.card : ℝ) * (g.support.card : ℝ) * D := by
    calc ∑ p ∈ f.support ×ˢ g.support, |(w - v) p|
        ≤ ∑ _ ∈ f.support ×ˢ g.support, (4 * D) :=
          Finset.sum_le_sum fun p _ ↦ hpoint p.1 p.2
      _ = 4 * (f.support.card : ℝ) * (g.support.card : ℝ) * D := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]; ring
  rw [Finsupp.sum]
  have hsplit : (w - v).support ⊆ (f.support ×ˢ g.support) ∪
      ((w - v).support \ (f.support ×ˢ g.support)) := fun p hp ↦ by
    by_cases hmem : p ∈ f.support ×ˢ g.support
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hmem⟩)
  calc ∑ p ∈ (w - v).support, |(w - v) p|
      ≤ ∑ p ∈ (f.support ×ˢ g.support) ∪ ((w - v).support \ (f.support ×ˢ g.support)),
          |(w - v) p| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ ↦ abs_nonneg _
    _ ≤ (∑ p ∈ f.support ×ˢ g.support, |(w - v) p|) +
          (∑ p ∈ (w - v).support \ (f.support ×ˢ g.support), |(w - v) p|) :=
        sum_union_le_add_nonneg _ _ (fun p ↦ |(w - v) p|) fun _ ↦ abs_nonneg _
    _ ≤ 4 * (f.support.card : ℝ) * (g.support.card : ℝ) * D + D := add_le_add hin hout
    _ = (4 * (f.support.card : ℝ) * (g.support.card : ℝ) + 1) * D := by ring

private lemma sum_abs_mapDomain_equiv {γ δ : Type*} (e : γ ≃ δ) (u : γ →₀ ℝ) :
    (Finsupp.mapDomain e u).sum (fun _ r ↦ |r|) = u.sum (fun _ r ↦ |r|) := by
  classical
  rw [Finsupp.sum, Finsupp.sum,
    show Finsupp.mapDomain (⇑e) u = Finsupp.mapDomain e.toEmbedding u from rfl,
    Finsupp.support_mapDomain_embedding, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Finsupp.mapDomain_apply_of_injective e.injective]

private lemma isChain_image_mono {α β : Type*} [Preorder α] [Preorder β] [DecidableEq β]
    {s : Finset α} (hs : IsChain (· ≤ ·) (s : Set α)) {p : α → β} (hp : Monotone p) :
    IsChain (· ≤ ·) ((s.image p : Finset β) : Set β) :=
  Finset.coe_image (f := p) (s := s) ▸ hp.isChain_image hs

private lemma exists_orderedCoupling_power_l1_bound {V : Type*} [PartialOrder V] :
    ∀ (n : ℕ) (f₀ : (Fin n → V) →₀ ℝ),
      (∀ u, 0 ≤ f₀ u) → IsChain (· ≤ ·) (f₀.support : Set (Fin n → V)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (Fin n → V) →₀ ℝ),
        (∀ u, 0 ≤ f u) → IsChain (· ≤ ·) (f.support : Set (Fin n → V)) →
        f.sum (fun _ r ↦ r) = f₀.sum (fun _ r ↦ r) →
        (f₀ - f).sum (fun _ r ↦ |r|) ≤
          C * ∑ j : Fin n, (Finsupp.mapDomain (· j) f₀ - Finsupp.mapDomain (· j) f).sum
            (fun _ r ↦ |r|)
  | 0, f₀, _, _ => by
    refine ⟨0, le_rfl, fun f _ _ hsum ↦ ?_⟩
    have heq : f₀ = f := Finsupp.ext fun u ↦ by
      obtain rfl : u = Fin.elim0 := funext fun j ↦ Fin.elim0 j
      have hsub (h : (Fin 0 → V) →₀ ℝ) : h.sum (fun _ r ↦ r) = h Fin.elim0 := by
        classical
        rw [Finsupp.sum]
        have hs : h.support ⊆ {Fin.elim0} := fun v _ ↦
          Finset.mem_singleton.mpr (funext fun j ↦ Fin.elim0 j)
        simpa using Finset.sum_subset hs fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv
      rw [← hsub f₀, ← hsub f, hsum]
    simp [heq]
  | n + 1, f₀, hf₀n, hf₀c => by
    classical
    let e : V × (Fin n → V) ≃o (Fin (n + 1) → V) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := Fin.cons_self_tail
        map_rel_iff' := @fun ⟨_, _⟩ ⟨_, _⟩ ↦ Fin.cons_le_cons }
    let w : (V × (Fin n → V)) →₀ ℝ := Finsupp.mapDomain e.symm f₀
    have hwn : ∀ p, 0 ≤ w p := Finsupp.mapDomain_nonneg hf₀n
    have hwc : IsChain (· ≤ ·) (w.support : Set (V × (Fin n → V))) := by
      rw [support_mapDomain_of_nonneg hf₀n e.symm]
      exact isChain_image_mono hf₀c e.symm.monotone
    let g₀ : (Fin n → V) →₀ ℝ := Finsupp.mapDomain Prod.snd w
    have hg₀n : ∀ u, 0 ≤ g₀ u := Finsupp.mapDomain_nonneg hwn
    have hg₀c : IsChain (· ≤ ·) (g₀.support : Set (Fin n → V)) := by
      rw [support_mapDomain_of_nonneg hwn Prod.snd]
      exact isChain_image_mono hwc fun _ _ h ↦ h.2
    obtain ⟨C', hC'0, hC'⟩ := exists_orderedCoupling_power_l1_bound n g₀ hg₀n hg₀c
    let K₀ : ℝ := 4 * ((Finsupp.mapDomain Prod.fst w).support.card : ℝ) *
      (g₀.support.card : ℝ) + 1
    refine ⟨K₀ * max 1 C', by positivity, fun f hfn hfc hsum ↦ ?_⟩
    let v : (V × (Fin n → V)) →₀ ℝ := Finsupp.mapDomain e.symm f
    have hvn : ∀ p, 0 ≤ v p := Finsupp.mapDomain_nonneg hfn
    have hvc : IsChain (· ≤ ·) (v.support : Set (V × (Fin n → V))) := by
      rw [support_mapDomain_of_nonneg hfn e.symm]
      exact isChain_image_mono hfc e.symm.monotone
    let g : (Fin n → V) →₀ ℝ := Finsupp.mapDomain Prod.snd v
    have hgn : ∀ u, 0 ≤ g u := Finsupp.mapDomain_nonneg hvn
    have hgc : IsChain (· ≤ ·) (g.support : Set (Fin n → V)) := by
      rw [support_mapDomain_of_nonneg hvn Prod.snd]
      exact isChain_image_mono hvc fun _ _ h ↦ h.2
    have hg_sum : g.sum (fun _ r ↦ r) = g₀.sum (fun _ r ↦ r) := by
      have h1 : g.sum (fun _ r ↦ r) = f.sum (fun _ r ↦ r) := by
        dsimp [g, v]
        rw [← Finsupp.mapDomain_comp,
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      have h2 : g₀.sum (fun _ r ↦ r) = f₀.sum (fun _ r ↦ r) := by
        dsimp [g₀, w]
        rw [← Finsupp.mapDomain_comp,
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      rw [h1, h2, hsum]
    have h2 := orderedCoupling_l1_le w v hwn hvn hwc hvc
    have heq_wv : (f₀ - f).sum (fun _ r ↦ |r|) = (w - v).sum (fun _ r ↦ |r|) := by
      rw [← sum_abs_mapDomain_equiv e.symm.toEquiv (f₀ - f)]
      have hmap : Finsupp.mapDomain e.symm.toEquiv (f₀ - f) = w - v := by
        change Finsupp.mapDomain e.symm (f₀ - f) = _
        rw [Finsupp.mapDomain_sub]
      rw [hmap]
    have hfst0 : Finsupp.mapDomain Prod.fst w = Finsupp.mapDomain (· 0) f₀ := by
      dsimp [w]; rw [← Finsupp.mapDomain_comp]; rfl
    have hfst : Finsupp.mapDomain Prod.fst v = Finsupp.mapDomain (· 0) f := by
      dsimp [v]; rw [← Finsupp.mapDomain_comp]; rfl
    have htail0 (j : Fin n) : Finsupp.mapDomain (· j) g₀ = Finsupp.mapDomain (· j.succ) f₀ := by
      dsimp [g₀, w]; rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
    have htail (j : Fin n) : Finsupp.mapDomain (· j) g = Finsupp.mapDomain (· j.succ) f := by
      dsimp [g, v]; rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
    have hind := hC' g hgn hgc hg_sum
    simp_rw [htail0, htail] at hind
    rw [heq_wv]
    have hD0 : 0 ≤ (Finsupp.mapDomain (· 0) f₀ - Finsupp.mapDomain (· 0) f).sum
        (fun _ r ↦ |r|) := Finsupp.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hK₀ : 0 ≤ K₀ := by positivity
    have hsum_succ :
        (Finsupp.mapDomain (· 0) f₀ - Finsupp.mapDomain (· 0) f).sum (fun _ r ↦ |r|) +
          ∑ j : Fin n, (Finsupp.mapDomain (· j.succ) f₀ -
            Finsupp.mapDomain (· j.succ) f).sum (fun _ r ↦ |r|) =
        ∑ j : Fin (n + 1), (Finsupp.mapDomain (· j) f₀ - Finsupp.mapDomain (· j) f).sum
          (fun _ r ↦ |r|) :=
      (Fin.sum_univ_succ fun j : Fin (n + 1) ↦
        (Finsupp.mapDomain (· j) f₀ - Finsupp.mapDomain (· j) f).sum (fun _ r ↦ |r|)).symm
    calc (w - v).sum (fun _ r ↦ |r|)
        ≤ K₀ * ((Finsupp.mapDomain (· 0) f₀ - Finsupp.mapDomain (· 0) f).sum (fun _ r ↦ |r|) +
            (g₀ - g).sum (fun _ r ↦ |r|)) := by simpa [K₀, hfst0, hfst] using h2
      _ ≤ K₀ * ((Finsupp.mapDomain (· 0) f₀ - Finsupp.mapDomain (· 0) f).sum (fun _ r ↦ |r|) +
            C' * ∑ j : Fin n, (Finsupp.mapDomain (· j.succ) f₀ -
              Finsupp.mapDomain (· j.succ) f).sum (fun _ r ↦ |r|)) := by gcongr
      _ ≤ K₀ * (max 1 C' *
            ((Finsupp.mapDomain (· 0) f₀ - Finsupp.mapDomain (· 0) f).sum (fun _ r ↦ |r|) +
              ∑ j : Fin n, (Finsupp.mapDomain (· j.succ) f₀ -
                Finsupp.mapDomain (· j.succ) f).sum (fun _ r ↦ |r|))) := by
          gcongr
          rw [mul_add]
          exact add_le_add (le_mul_of_one_le_left hD0 (le_max_left 1 C'))
            (mul_le_mul_of_nonneg_right (le_max_right 1 C')
              (Finset.sum_nonneg fun _ _ ↦ Finsupp.sum_nonneg fun _ _ ↦ abs_nonneg _))
      _ = (K₀ * max 1 C') * ∑ j : Fin (n + 1),
            (Finsupp.mapDomain (· j) f₀ - Finsupp.mapDomain (· j) f).sum (fun _ r ↦ |r|) := by
          rw [hsum_succ, mul_assoc]

/-- Inverse of `orderedPowerRealizationMap K n` as a function `|K|^n → |K^n|`. -/
noncomputable def invOrderedPowerRealizationMap {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) :
    (Fin n → K.toComplex.Realization) → (K.orderedPower n).toComplex.Realization :=
  (Equiv.ofBijective _ (orderedPowerRealizationMap_bijective K n)).symm

@[simp]
theorem orderedPowerRealizationMap_invOrderedPowerRealizationMap {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (y : Fin n → K.toComplex.Realization) :
    orderedPowerRealizationMap K n (invOrderedPowerRealizationMap K n y) = y :=
  (Equiv.ofBijective _ (orderedPowerRealizationMap_bijective K n)).apply_symm_apply y

@[simp]
theorem invOrderedPowerRealizationMap_orderedPowerRealizationMap {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (x : (K.orderedPower n).toComplex.Realization) :
    invOrderedPowerRealizationMap K n (orderedPowerRealizationMap K n x) = x :=
  (Equiv.ofBijective _ (orderedPowerRealizationMap_bijective K n)).symm_apply_apply x

theorem invOrderedPowerRealizationMap_equivariant {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (g : Equiv.Perm (Fin n))
    (y : Fin n → K.toComplex.Realization) :
    invOrderedPowerRealizationMap K n (permActTuple g y) =
      (actionSimplicialMap
        (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial g).realizationMap
        (invOrderedPowerRealizationMap K n y) := by
  apply (orderedPowerRealizationMap_bijective K n).injective
  rw [orderedPowerRealizationMap_invOrderedPowerRealizationMap,
    orderedPowerRealizationMap_equivariant,
    orderedPowerRealizationMap_invOrderedPowerRealizationMap]

theorem tendsto_l1HalfDist_invOrderedPowerRealizationMap {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (y₀ : Fin n → K.toComplex.Realization) :
    Filter.Tendsto
      (fun y ↦ l1HalfDist (K.orderedPower n).toComplex
        (invOrderedPowerRealizationMap K n y) (invOrderedPowerRealizationMap K n y₀))
      (𝓝 y₀) (𝓝 0) := by
  let x₀ := invOrderedPowerRealizationMap K n y₀
  obtain ⟨C, _, hC⟩ := exists_orderedCoupling_power_l1_bound n x₀.1
    (Realization.nonneg _ x₀) ((K.orderedPower n).isChain_face (support_mem _ x₀))
  have hbound : ∀ y : Fin n → K.toComplex.Realization,
      l1HalfDist (K.orderedPower n).toComplex (invOrderedPowerRealizationMap K n y) x₀ ≤
        C * ∑ j : Fin n, l1HalfDist K.toComplex (y j) (y₀ j) := fun y ↦ by
    let x := invOrderedPowerRealizationMap K n y
    have hsum : x.1.sum (fun _ r ↦ r) = x₀.1.sum (fun _ r ↦ r) :=
      (Realization.sum_eq_one _ x).trans (Realization.sum_eq_one _ x₀).symm
    have hle := hC x.1 (Realization.nonneg _ x)
      ((K.orderedPower n).isChain_face (support_mem _ x)) hsum
    have hmap_x (j : Fin n) : Finsupp.mapDomain (· j) x.1 = (y j).1 := by
      rw [← orderedPowerRealizationMap_apply_val K n x j,
        orderedPowerRealizationMap_invOrderedPowerRealizationMap]
    have hmap_x₀ (j : Fin n) : Finsupp.mapDomain (· j) x₀.1 = (y₀ j).1 := by
      rw [← orderedPowerRealizationMap_apply_val K n x₀ j,
        orderedPowerRealizationMap_invOrderedPowerRealizationMap]
    simp_rw [hmap_x, hmap_x₀] at hle
    rw [l1HalfDist_comm, l1HalfDist_def]
    have h1 : (1 / 2 : ℝ) * (x₀.1 - x.1).sum (fun _ r ↦ |r|) ≤
        (1 / 2 : ℝ) * (C * ∑ j : Fin n, ((y₀ j).1 - (y j).1).sum (fun _ r ↦ |r|)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h2 : (1 / 2 : ℝ) * (C * ∑ j : Fin n, ((y₀ j).1 - (y j).1).sum (fun _ r ↦ |r|)) =
        C * ∑ j : Fin n, l1HalfDist K.toComplex (y₀ j) (y j) := by
      simp_rw [l1HalfDist_def, ← Finset.mul_sum]; ring
    simpa only [l1HalfDist_comm] using h1.trans_eq h2
  have hcoord_tendsto (j : Fin n) :
      Filter.Tendsto (fun y : Fin n → K.toComplex.Realization ↦
        l1HalfDist K.toComplex (y j) (y₀ j)) (𝓝 y₀) (𝓝 0) :=
    (tendsto_l1HalfDist_self K.toComplex (y₀ j)).comp (continuous_apply j).continuousAt.tendsto
  have hsum_tendsto : Filter.Tendsto
      (fun y : Fin n → K.toComplex.Realization ↦
        C * ∑ j : Fin n, l1HalfDist K.toComplex (y j) (y₀ j)) (𝓝 y₀) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ hcoord_tendsto j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
    (fun y ↦ l1HalfDist_nonneg _ _ _) hbound

end CouplingStability

/-! ### 3. Equivariant Splitting Map and Straight-Line Homotopy -/

section SplitMap

/-- Continuous equivariant splitting $|K|^n \to |K^n|$ for any ordered simplicial complex $K$,
with no finiteness assumption on $V$. -/
noncomputable def orderedPowerSplitMap {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) :
    C(Fin n → K.toComplex.Realization, (K.orderedPower n).toComplex.Realization) where
  toFun y := metricToWeakRetraction (K.orderedPower n).toComplex
    (invOrderedPowerRealizationMap K n y)
  continuous_toFun := continuous_comp_metricToWeakRetraction _ _
    (tendsto_l1HalfDist_invOrderedPowerRealizationMap K n)

@[simp]
theorem orderedPowerSplitMap_apply {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (y : Fin n → K.toComplex.Realization) :
    orderedPowerSplitMap K n y =
      metricToWeakRetraction (K.orderedPower n).toComplex
        (invOrderedPowerRealizationMap K n y) := by
  dsimp [orderedPowerSplitMap]

theorem orderedPowerSplitMap_equivariant {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (g : Equiv.Perm (Fin n))
    (y : Fin n → K.toComplex.Realization) :
    orderedPowerSplitMap K n (permActTuple g y) =
      (actionSimplicialMap
        (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial g).realizationMap
        (orderedPowerSplitMap K n y) := by
  rw [orderedPowerSplitMap_apply, invOrderedPowerRealizationMap_equivariant,
    metricToWeakRetraction_actionSimplicialMap, ← orderedPowerSplitMap_apply]

theorem support_orderedPowerRealizationMap_orderedPowerSplitMap_subset {V : Type*}
    [PartialOrder V] (K : OrderedSimplicialComplex V) (n : ℕ)
    (y : Fin n → K.toComplex.Realization) (j : Fin n) :
    (orderedPowerRealizationMap K n (orderedPowerSplitMap K n y) j).1.support ⊆
      (y j).1.support := by
  classical
  let x₀ := invOrderedPowerRealizationMap K n y
  have hs : (orderedPowerSplitMap K n y).1.support ⊆ x₀.1.support :=
    support_metricToWeakRetraction_subset _ x₀
  rw [orderedPowerRealizationMap_apply_val,
    support_mapDomain_of_nonneg (Realization.nonneg _ (orderedPowerSplitMap K n y))]
  refine (Finset.image_subset_image hs).trans_eq ?_
  rw [← support_mapDomain_of_nonneg (Realization.nonneg _ x₀),
    ← orderedPowerRealizationMap_apply_val K n x₀ j,
    orderedPowerRealizationMap_invOrderedPowerRealizationMap]

theorem support_orderedPowerProj_orderedPowerSplitMap_subset {V : Type*} [PartialOrder V]
    [DecidableEq V] (K : OrderedSimplicialComplex V) (n : ℕ)
    (y : Fin n → K.toComplex.Realization) (j : Fin n) :
    ((K.orderedPowerProj n j).realizationMap (orderedPowerSplitMap K n y)).1.support ⊆
      (y j).1.support := by
  rw [← orderedPowerRealizationMap_apply_proj]
  exact support_orderedPowerRealizationMap_orderedPowerSplitMap_subset K n y j

/-- Straight-line homotopy `(t, y) ↦ (1 - t) • p_j(split(y)) + t • y_j` into `|K|`. -/
noncomputable def straightLineOrderedPowerSplitMap {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (j : Fin n)
    (p : unitInterval × (Fin n → K.toComplex.Realization)) : K.toComplex.Realization :=
  mkLineRealization K.toComplex p.1
    (orderedPowerRealizationMap K n (orderedPowerSplitMap K n p.2) j).1 (p.2 j).1
    (Realization.nonneg K.toComplex _) (Realization.nonneg K.toComplex _)
    (Realization.sum_eq_one K.toComplex _) (Realization.sum_eq_one K.toComplex _)
    (support_mem K.toComplex _)
    (support_orderedPowerRealizationMap_orderedPowerSplitMap_subset K n p.2 j) Finset.Subset.rfl

@[simp]
theorem straightLineOrderedPowerSplitMap_val {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (j : Fin n)
    (t : unitInterval) (y : Fin n → K.toComplex.Realization) :
    (straightLineOrderedPowerSplitMap K n j (t, y)).1 =
      (1 - (t : ℝ)) • (orderedPowerRealizationMap K n (orderedPowerSplitMap K n y) j).1 +
        (t : ℝ) • (y j).1 := by
  dsimp [straightLineOrderedPowerSplitMap, mkLineRealization, mkRealization]

theorem straightLineOrderedPowerSplitMap_val_proj {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (j : Fin n)
    (t : unitInterval) (y : Fin n → K.toComplex.Realization) :
    (straightLineOrderedPowerSplitMap K n j (t, y)).1 =
      (1 - (t : ℝ)) •
        ((K.orderedPowerProj n j).realizationMap (orderedPowerSplitMap K n y)).1 +
        (t : ℝ) • (y j).1 := by
  rw [straightLineOrderedPowerSplitMap_val, ← orderedPowerRealizationMap_apply_proj]

@[simp]
theorem straightLineOrderedPowerSplitMap_zero {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (j : Fin n)
    (y : Fin n → K.toComplex.Realization) :
    straightLineOrderedPowerSplitMap K n j (0, y) =
      orderedPowerRealizationMap K n (orderedPowerSplitMap K n y) j := by
  apply Subtype.ext; rw [straightLineOrderedPowerSplitMap_val]; simp

theorem straightLineOrderedPowerSplitMap_zero_proj {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (j : Fin n)
    (y : Fin n → K.toComplex.Realization) :
    straightLineOrderedPowerSplitMap K n j (0, y) =
      (K.orderedPowerProj n j).realizationMap (orderedPowerSplitMap K n y) := by
  rw [straightLineOrderedPowerSplitMap_zero, orderedPowerRealizationMap_apply_proj]

@[simp]
theorem straightLineOrderedPowerSplitMap_one {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (j : Fin n)
    (y : Fin n → K.toComplex.Realization) :
    straightLineOrderedPowerSplitMap K n j (1, y) = y j := by
  apply Subtype.ext; rw [straightLineOrderedPowerSplitMap_val]; simp

theorem straightLineOrderedPowerSplitMap_equivariant {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (g : Equiv.Perm (Fin n)) (j : Fin n)
    (t : unitInterval) (y : Fin n → K.toComplex.Realization) :
    straightLineOrderedPowerSplitMap K n (g j) (t, permActTuple g y) =
      straightLineOrderedPowerSplitMap K n j (t, y) := by
  classical
  apply Subtype.ext
  rw [straightLineOrderedPowerSplitMap_val_proj, straightLineOrderedPowerSplitMap_val_proj,
    orderedPowerSplitMap_equivariant, permActTuple_apply_self,
    ← orderedPowerRealizationMap_apply_proj, ← orderedPowerRealizationMap_apply_proj,
    orderedPowerRealizationMap_equivariant, permActTuple_apply_self]

theorem continuous_straightLine_orderedPowerSplitMap {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (j : Fin n) :
    Continuous (straightLineOrderedPowerSplitMap K n j) := by
  classical
  refine continuous_iff_continuousAt.mpr fun ⟨t₀, y₀⟩ ↦ ?_
  let σ : Face K.toComplex := ⟨(y₀ j).1.support, support_mem K.toComplex (y₀ j)⟩
  let U : Set K.toComplex.Realization := ⋂ v ∈ σ.1, K.toComplex.openStarRealization v
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun v _ ↦ K.toComplex.isOpen_openStarRealization v
  have hy₀_U : y₀ j ∈ U := Set.mem_biInter fun v hv ↦
    K.toComplex.mem_openStarRealization_iff_mem_support.mpr hv
  let x₀ := invOrderedPowerRealizationMap K n y₀
  have hm_pos : 0 < maxCoeff (K.orderedPower n).toComplex x₀ / 4 :=
    div_pos (maxCoeff_pos _ x₀) (by norm_num)
  obtain ⟨W₀, hW₀_sub, hW₀_open, hy₀_W₀⟩ := mem_nhds_iff.mp
    ((tendsto_l1HalfDist_invOrderedPowerRealizationMap K n y₀).eventually (Iio_mem_nhds hm_pos))
  let V₀ : Set (Fin n → K.toComplex.Realization) := W₀ ∩ (fun y ↦ y j) ⁻¹' U
  have hV₀_open : IsOpen V₀ := hW₀_open.inter (hU_open.preimage (continuous_apply j))
  have hsupp_V₀ : ∀ y : V₀,
      (orderedPowerRealizationMap K n (orderedPowerSplitMap K n y.1) j).1.support ⊆ σ.1 :=
    fun y ↦ by
      have hsplit_sub : (orderedPowerSplitMap K n y.1).1.support ⊆ x₀.1.support :=
        metricToWeakRetraction_support_subset_of_l1HalfDist_lt _ (hW₀_sub y.2.1)
      rw [orderedPowerRealizationMap_apply_val,
        Finsupp.support_mapDomain_of_nonneg (Realization.nonneg _ (orderedPowerSplitMap K n y.1))]
      refine (Finset.image_subset_image hsplit_sub).trans_eq ?_
      rw [← Finsupp.support_mapDomain_of_nonneg (Realization.nonneg _ x₀),
        ← orderedPowerRealizationMap_apply_val K n x₀ j,
        orderedPowerRealizationMap_invOrderedPowerRealizationMap]
  let P := unitInterval × StandardSimplex σ.1
  let F : P × U → K.toComplex.Realization := fun q ↦
    mkLineRealization K.toComplex q.1.1 q.1.2.1 q.2.1.1
      (StandardSimplex.nonneg q.1.2) (Realization.nonneg K.toComplex q.2.1)
      (StandardSimplex.sum_eq_one q.1.2) (Realization.sum_eq_one K.toComplex q.2.1)
      (support_mem K.toComplex q.2.1)
      ((StandardSimplex.support_subset q.1.2).trans fun v hv ↦
        Finsupp.mem_support_iff.mpr (ne_of_gt
          (K.toComplex.mem_openStarRealization.mp (Set.mem_iInter₂.mp q.2.2 v hv))))
      Finset.Subset.rfl
  have hF_cont : Continuous F := by
    rw [continuous_prod_subtype_iff_faceInclusion_of_isOpen (K := K.toComplex) hU_open]
    intro τ
    let Y := faceInclusion K.toComplex τ ⁻¹' U
    let H : P × Y → StandardSimplex τ.1 := fun q ↦
      have hστ : σ.1 ⊆ τ.1 := fun v hv ↦ by
        have hpos : 0 < (faceInclusion K.toComplex τ q.2.1).1 v :=
          K.toComplex.mem_openStarRealization.mp (Set.mem_iInter₂.mp q.2.2 v hv)
        rw [faceInclusion_val] at hpos
        exact StandardSimplex.support_subset q.2.1 (Finsupp.mem_support_iff.mpr hpos.ne')
      ⟨(1 - (q.1.1 : ℝ)) • q.1.2.1 + (q.1.1 : ℝ) • q.2.1.1, by
        simpa only [Finset.coe_image] using (mem_standardSimplex_iff (σ := τ.1)).mpr
          ⟨fun v ↦ add_nonneg
            (mul_nonneg (sub_nonneg.mpr q.1.1.2.2) (StandardSimplex.nonneg q.1.2 v))
            (mul_nonneg q.1.1.2.1 (StandardSimplex.nonneg q.2.1 v)), by
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
              simp only [smul_eq_mul, ← Finsupp.mul_sum, StandardSimplex.sum_eq_one q.1.2,
                StandardSimplex.sum_eq_one q.2.1]
              ring,
            Finsupp.support_add.trans (Finset.union_subset
              (Finsupp.support_smul.trans ((StandardSimplex.support_subset q.1.2).trans hστ))
              (Finsupp.support_smul.trans (StandardSimplex.support_subset q.2.1)))⟩⟩
    have hH_cont : Continuous H := by
      refine continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)
      have ht : Continuous (fun q : P × Y ↦ (q.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      have ha : Continuous (fun q : P × Y ↦ q.1.2.1 v) :=
        ((continuous_apply v).comp (continuous_induced_dom
          (f := fun z : StandardSimplex σ.1 ↦ (z.1 : V → ℝ)))).comp
          (continuous_snd.comp continuous_fst)
      have hc : Continuous (fun q : P × Y ↦ q.2.1.1 v) :=
        ((continuous_apply v).comp (continuous_induced_dom
          (f := fun z : StandardSimplex τ.1 ↦ (z.1 : V → ℝ)))).comp
          (continuous_subtype_val.comp continuous_snd)
      exact (((continuous_const.sub ht).mul ha).add (ht.mul hc)).congr fun _ ↦ rfl
    exact ((continuous_faceInclusion K.toComplex τ).comp hH_cont).congr fun q ↦
      Subtype.ext (by
        dsimp [F, mkLineRealization, mkRealization, H]
        simp_rw [faceInclusion_val])
  let aMap : V₀ → StandardSimplex σ.1 := fun y ↦
    ⟨(orderedPowerRealizationMap K n (orderedPowerSplitMap K n y.1) j).1, by
      rw [Finset.coe_image]
      exact (mem_standardSimplex_iff (σ := σ.1)).mpr
        ⟨Realization.nonneg K.toComplex _, Realization.sum_eq_one K.toComplex _, hsupp_V₀ y⟩⟩
  have haMap_cont : Continuous aMap := continuous_induced_rng.mpr
    ((continuous_realization_coe K.toComplex).comp ((continuous_apply j).comp
      ((continuous_orderedPowerRealizationMap K n).comp
        ((orderedPowerSplitMap K n).continuous.comp continuous_subtype_val))))
  let argMap : (Set.univ ×ˢ V₀ : Set (unitInterval × (Fin n → K.toComplex.Realization))) →
      P × U := fun q ↦ ((q.1.1, aMap ⟨q.1.2, q.2.2⟩), ⟨q.1.2 j, q.2.2.2⟩)
  have hargMap_cont : Continuous argMap :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (haMap_cont.comp (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val)
        fun q ↦ q.2.2))).prodMk
      (Continuous.subtype_mk
        ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val))
        fun q ↦ q.2.2.2)
  have hOn : ContinuousOn (straightLineOrderedPowerSplitMap K n j) (Set.univ ×ˢ V₀) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((hF_cont.comp hargMap_cont).congr fun q ↦
        Subtype.ext (by
          dsimp [Set.domRestrict, straightLineOrderedPowerSplitMap, mkLineRealization,
            mkRealization, F, argMap, aMap]))
  exact hOn.continuousAt ((isOpen_univ.prod hV₀_open).mem_nhds ⟨trivial, ⟨hy₀_W₀, hy₀_U⟩⟩)

end SplitMap

/-! ### 4. Equivariant Neighborhood Retraction and Deformation -/

section EquivariantNeighborhood

private lemma openStar_image_mem {G W : Type*} [Group G] [DecidableEq W]
    {act : G → W → W} {K : AbstractSimplicialComplex W}
    (hact : IsSimplicialComplexAction G act K) {F : Set W}
    (hF : ∀ (g : G) (w : W), act g w ∈ F ↔ w ∈ F) (g : G)
    {x : K.Realization} (hx : x ∈ K.openStarRealizationSet F) :
    (actionSimplicialMap hact g).realizationMap x ∈ K.openStarRealizationSet F := by
  obtain ⟨w, hwF, hpos⟩ := (K.mem_openStarRealizationSet F).mp hx
  refine (K.mem_openStarRealizationSet F).mpr ⟨act g w, (hF g w).mpr hwF, ?_⟩
  rw [SimplicialMap.realizationMap_val, show ⇑(actionSimplicialMap hact g) = act g from
    funext fun v ↦ actionSimplicialMap_apply hact g v,
    Finsupp.mapDomain_apply_of_injective (hact.injective g)]
  exact hpos

private lemma actionSimplicialMap_openStarRetraction {G W : Type*} [Group G] [DecidableEq W]
    {act : G → W → W} {K : AbstractSimplicialComplex W}
    (hact : IsSimplicialComplexAction G act K) {F : Set W}
    (hF : ∀ (g : G) (w : W), act g w ∈ F ↔ w ∈ F) (g : G)
    (x : K.openStarRealizationSet F) :
    (K.openStarRetraction F ⟨(actionSimplicialMap hact g).realizationMap x.1,
        openStar_image_mem hact hF g x.2⟩ : K.Realization) =
      (actionSimplicialMap hact g).realizationMap (K.openStarRetraction F x).1 := by
  classical
  obtain ⟨hact1, hactmul, _⟩ := (isSimplicialComplexAction_def G act K).mp hact
  have hinj := hact.injective g
  have hcoe : ⇑(actionSimplicialMap hact g) = act g :=
    funext fun v ↦ actionSimplicialMap_apply hact g v
  have hfilter : ((actionSimplicialMap hact g).realizationMap x.1).1.filter (· ∈ F) =
      Finsupp.mapDomain (act g) (x.1.1.filter (· ∈ F)) := by
    ext u
    have hu : u = act g (act g⁻¹ u) := by rw [← hactmul, mul_inv_cancel, hact1]
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    rw [Finsupp.filter_apply, SimplicialMap.realizationMap_val, hcoe,
      Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapDomain_apply_of_injective hinj,
      Finsupp.filter_apply]
    simp only [hF]
  have hsum : (((actionSimplicialMap hact g).realizationMap x.1).1.filter (· ∈ F)).sum
      (fun _ r ↦ r) = (x.1.1.filter (· ∈ F)).sum (fun _ r ↦ r) := by
    rw [hfilter]; exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  apply Subtype.ext
  rw [openStarRetraction_apply_coe, hsum, hfilter, SimplicialMap.realizationMap_val,
    openStarRetraction_apply_coe, hcoe, Finsupp.mapDomain_smul]

private lemma actionSimplicialMap_openStarDeformation {G W : Type*} [Group G] [DecidableEq W]
    {act : G → W → W} {K : AbstractSimplicialComplex W}
    (hact : IsSimplicialComplexAction G act K) {F : Set W}
    (hF : ∀ (g : G) (w : W), act g w ∈ F ↔ w ∈ F) (g : G) (t : unitInterval)
    (x : K.openStarRealizationSet F) :
    (K.openStarDeformation F (t, ⟨(actionSimplicialMap hact g).realizationMap x.1,
        openStar_image_mem hact hF g x.2⟩) : K.Realization) =
      (actionSimplicialMap hact g).realizationMap (K.openStarDeformation F (t, x)).1 := by
  have hL := openStarDeformation_apply_coe K F t
    ⟨(actionSimplicialMap hact g).realizationMap x.1, openStar_image_mem hact hF g x.2⟩
  have hR := openStarDeformation_apply_coe K F t x
  have hret := congrArg Subtype.val (actionSimplicialMap_openStarRetraction hact hF g x)
  have hcoe : ⇑(actionSimplicialMap hact g) = act g :=
    funext fun v ↦ actionSimplicialMap_apply hact g v
  apply Subtype.ext
  conv_lhs =>
    rw [hL, hret, SimplicialMap.realizationMap_val,
      SimplicialMap.realizationMap_val, hcoe]
  conv_rhs => rw [SimplicialMap.realizationMap_val, hR, hcoe, Finsupp.mapDomain_add,
    Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]

theorem actionSimplicialMap_realizationMap_mem_openSimplicialNeighborhood
    {G V : Type*} [Group G] [DecidableEq V] {act : G → V → V}
    {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {P : PreAbstractSimplicialComplex V}
    (hPact : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ P → σ.image (act g) ∈ P)
    (g : G) {x : S.Realization} (hx : x ∈ S.openSimplicialNeighborhood P) :
    (actionSimplicialMap hact g).realizationMap x ∈ S.openSimplicialNeighborhood P := by
  obtain ⟨hact1, hactmul, _⟩ := (isSimplicialComplexAction_def G act S).mp hact
  have hcoe : ⇑(actionSimplicialMap hact g) = act g :=
    funext fun v ↦ actionSimplicialMap_apply hact g v
  rw [mem_openSimplicialNeighborhood_iff] at hx ⊢
  obtain ⟨σ, hσ, hmax⟩ := hx
  refine ⟨σ.image (act g), hPact g hσ, fun v ↦ ?_⟩
  have hval (u : V) : ((actionSimplicialMap hact g).realizationMap x).1 u = x.1 (act g⁻¹ u) := by
    have hu : u = act g (act g⁻¹ u) := by rw [← hactmul, mul_inv_cancel, hact1]
    conv_lhs => rw [hu]
    rw [SimplicialMap.realizationMap_val, hcoe]
    exact Finsupp.mapDomain_apply_of_injective (hact.injective g) x.1 _
  have hmem : v ∈ σ.image (act g) ↔ act g⁻¹ v ∈ σ := by
    refine ⟨fun hv ↦ ?_, fun hv ↦ Finset.mem_image.mpr ⟨act g⁻¹ v, hv, by
      rw [← hactmul, mul_inv_cancel, hact1]⟩⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    rwa [← hactmul, inv_mul_cancel, hact1]
  rw [hmem, hmax]
  refine ⟨fun h w ↦ by rw [hval w, hval v]; exact h (act g⁻¹ w), fun h w ↦ ?_⟩
  have := h (act g w)
  rw [hval (act g w), hval v, ← hactmul, inv_mul_cancel, hact1] at this
  exact this

theorem isActionInvariant_openSimplicialNeighborhood
    {G V : Type*} [Group G] [DecidableEq V] {act : G → V → V}
    {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {P : PreAbstractSimplicialComplex V}
    (hPact : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ P → σ.image (act g) ∈ P) :
    IsActionInvariant (fun g x ↦ (actionSimplicialMap hact g).realizationMap x)
      (S.openSimplicialNeighborhood P) :=
  fun g _ hx ↦ actionSimplicialMap_realizationMap_mem_openSimplicialNeighborhood hact hPact g hx

private lemma facePermAct_mem_iff {G V : Type*} [Group G] [DecidableEq V] {act : G → V → V}
    {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {P : PreAbstractSimplicialComplex V}
    (hPact : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ P → σ.image (act g) ∈ P)
    (g : G) (σ : Face S) :
    facePermAct hact g σ ∈ {τ : Face S | τ.1 ∈ P} ↔ σ ∈ {τ : Face S | τ.1 ∈ P} := by
  obtain ⟨hact1, hactmul, _⟩ := (isSimplicialComplexAction_def G act S).mp hact
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have himg : (facePermAct hact g σ).1.image (act g⁻¹) = σ.1 := by
      ext v; simp [← hactmul, hact1]
    have hmem : (facePermAct hact g σ).1.image (act g⁻¹) ∈ P := hPact g⁻¹ hm
    rwa [himg] at hmem
  · change (facePermAct hact g σ).1 ∈ P
    rw [facePermAct_coe]
    exact hPact g hm

private lemma openSimplicialNeighborhood_equivariant_aux
    {G V : Type*} [Group G] [DecidableEq V] {act : G → V → V}
    {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {P : PreAbstractSimplicialComplex V}
    (hPact : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ P → σ.image (act g) ∈ P)
    (g : G) (x : S.openSimplicialNeighborhood P)
    (Φ : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        S.toPreAbstractSimplicialComplex).openStarRealizationSet {σ : Face S | σ.1 ∈ P} →
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        S.toPreAbstractSimplicialComplex).Realization)
    (Ψ : S.openSimplicialNeighborhood P → S.Realization)
    (hΨ : ∀ u : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        S.toPreAbstractSimplicialComplex).openStarRealizationSet {σ : Face S | σ.1 ∈ P},
      Ψ ⟨barycentricSubdivisionRealizationMap S u.1,
        (barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff S P u.1).mpr
          u.2⟩ =
        barycentricSubdivisionRealizationMap S (Φ u))
    (hΦ : ∀ u : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        S.toPreAbstractSimplicialComplex).openStarRealizationSet {σ : Face S | σ.1 ∈ P},
      Φ ⟨(actionSimplicialMap
          (isSimplicialComplexAction_barycentricSubdivision hact) g).realizationMap u.1,
        openStar_image_mem (isSimplicialComplexAction_barycentricSubdivision hact)
          (facePermAct_mem_iff hact hPact) g u.2⟩ =
        (actionSimplicialMap
          (isSimplicialComplexAction_barycentricSubdivision hact) g).realizationMap (Φ u)) :
    Ψ ⟨(actionSimplicialMap hact g).realizationMap x.1,
      actionSimplicialMap_realizationMap_mem_openSimplicialNeighborhood hact hPact g x.2⟩ =
      (actionSimplicialMap hact g).realizationMap (Ψ x) := by
  classical
  let hBact := isSimplicialComplexAction_barycentricSubdivision hact
  have hF := facePermAct_mem_iff hact hPact
  let u := (barycentricSubdivisionRealizationHomeomorph S).symm x.1
  have hu_map : barycentricSubdivisionRealizationMap S u = x.1 := by
    rw [← barycentricSubdivisionRealizationHomeomorph_apply]
    exact (barycentricSubdivisionRealizationHomeomorph S).apply_symm_apply x.1
  let u' : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      S.toPreAbstractSimplicialComplex).openStarRealizationSet {σ : Face S | σ.1 ∈ P} :=
    ⟨u, (barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff S P u).mp
      (hu_map.symm ▸ x.2)⟩
  let gu' : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      S.toPreAbstractSimplicialComplex).openStarRealizationSet {σ : Face S | σ.1 ∈ P} :=
    ⟨(actionSimplicialMap hBact g).realizationMap u'.1, openStar_image_mem hBact hF g u'.2⟩
  have hx_eq : x = ⟨barycentricSubdivisionRealizationMap S u'.1,
      (barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff S P u'.1).mpr
        u'.2⟩ := Subtype.ext hu_map.symm
  have hgu_map : barycentricSubdivisionRealizationMap S gu'.1 =
      (actionSimplicialMap hact g).realizationMap x.1 := by
    change barycentricSubdivisionRealizationMap S
      ((actionSimplicialMap hBact g).realizationMap u'.1) = _
    rw [← barycentricSubdivisionRealizationHomeomorph_apply,
      barycentricSubdivisionRealizationHomeomorph_actionSimplicialMap,
      barycentricSubdivisionRealizationHomeomorph_apply, hu_map]
  have hgx_eq : (⟨(actionSimplicialMap hact g).realizationMap x.1,
      actionSimplicialMap_realizationMap_mem_openSimplicialNeighborhood
        hact hPact g x.2⟩ : S.openSimplicialNeighborhood P) =
      ⟨barycentricSubdivisionRealizationMap S gu'.1,
        (barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff S P gu'.1).mpr
          gu'.2⟩ := Subtype.ext hgu_map.symm
  rw [hgx_eq, hx_eq, hΨ gu', hΨ u', hΦ u',
    ← barycentricSubdivisionRealizationHomeomorph_apply,
    ← barycentricSubdivisionRealizationHomeomorph_apply,
    barycentricSubdivisionRealizationHomeomorph_actionSimplicialMap]

theorem openSimplicialNeighborhoodRetraction_equivariant
    {G V : Type*} [Group G] [DecidableEq V] {act : G → V → V}
    {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {P : PreAbstractSimplicialComplex V}
    (hPact : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ P → σ.image (act g) ∈ P)
    (g : G) (x : S.openSimplicialNeighborhood P) :
    (S.openSimplicialNeighborhoodRetraction P
        ⟨(actionSimplicialMap hact g).realizationMap x.1,
          actionSimplicialMap_realizationMap_mem_openSimplicialNeighborhood
            hact hPact g x.2⟩ : S.Realization) =
      (actionSimplicialMap hact g).realizationMap
        (S.openSimplicialNeighborhoodRetraction P x).1 :=
  openSimplicialNeighborhood_equivariant_aux hact hPact g x
    (fun u ↦ ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      S.toPreAbstractSimplicialComplex).openStarRetraction {σ : Face S | σ.1 ∈ P} u).1)
    (fun y ↦ (S.openSimplicialNeighborhoodRetraction P y).1)
    (fun u ↦ openSimplicialNeighborhoodRetraction_barycentricSubdivisionRealizationMap S P u)
    (fun u ↦ actionSimplicialMap_openStarRetraction
      (isSimplicialComplexAction_barycentricSubdivision hact)
      (facePermAct_mem_iff hact hPact) g u)

theorem openSimplicialNeighborhoodDeformation_equivariant
    {G V : Type*} [Group G] [DecidableEq V] {act : G → V → V}
    {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {P : PreAbstractSimplicialComplex V}
    (hPact : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ P → σ.image (act g) ∈ P)
    (g : G) (t : unitInterval) (x : S.openSimplicialNeighborhood P) :
    (S.openSimplicialNeighborhoodDeformation P
        (t, ⟨(actionSimplicialMap hact g).realizationMap x.1,
          actionSimplicialMap_realizationMap_mem_openSimplicialNeighborhood
            hact hPact g x.2⟩) : S.Realization) =
      (actionSimplicialMap hact g).realizationMap
        (S.openSimplicialNeighborhoodDeformation P (t, x)).1 :=
  openSimplicialNeighborhood_equivariant_aux hact hPact g x
    (fun u ↦ ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      S.toPreAbstractSimplicialComplex).openStarDeformation {σ : Face S | σ.1 ∈ P} (t, u)).1)
    (fun y ↦ (S.openSimplicialNeighborhoodDeformation P (t, y)).1)
    (fun u ↦ openSimplicialNeighborhoodDeformation_barycentricSubdivisionRealizationMap S P t u)
    (fun u ↦ actionSimplicialMap_openStarDeformation
      (isSimplicialComplexAction_barycentricSubdivision hact)
      (facePermAct_mem_iff hact hPact) g t u)

end EquivariantNeighborhood

end Papers.arxiv_2104_03038
