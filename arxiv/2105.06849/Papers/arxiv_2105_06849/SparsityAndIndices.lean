module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Shai Dekel, "Sparsity-Probe:
   Analysis tool for Deep Learning Models", arXiv:2105.06849 (v1),
   https://arxiv.org/abs/2105.06849. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Papers.arxiv_2105_06849.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Tree and Forest τ-Sparsity, Transition Index, and Critical α-Score

This module establishes the analytical properties of geometric-wavelet $\tau$-sparsity on binary
space-partition trees and forests, the transition $\tau$-index $\tau^*$, the derivative-angle
numerical estimator, and the critical $\alpha$-score from Ben-Shaul and Dekel
(`arXiv:2105.06849v1`).

## Main declarations

* `Papers.arxiv_2105_06849.tsum_rpow_inv_antitone`: general $\ell_\tau$-quasinorm monotonicity
  `(∑' i, a i ^ τ₂) ^ (1 / τ₂) ≤ (∑' i, a i ^ τ₁) ^ (1 / τ₁)` in `ℝ≥0∞` for `0 < τ₁ ≤ τ₂`.
* `Papers.arxiv_2105_06849.tendsto_treeTauSparsity_rpow_nhdsWithin_zero` and
  `Papers.arxiv_2105_06849.tendsto_treeTauSparsity_rpow_toReal_nhdsWithin_zero`: the
  $\tau \to 0^+$ $\ell_0$-sparsity limit of `N_τ(f, T)^τ` in `ℝ≥0∞` (for arbitrary support) and
  in `ℝ` (for finite support).
* `Papers.arxiv_2105_06849.forestTauSparsity_eq_double_sum`,
  `Papers.arxiv_2105_06849.forestTauSparsity_singleton`, and
  `Papers.arxiv_2105_06849.forestTauSparsity_lt_top_iff`: equivalence of the tree-aggregated
  and double-sum forms of forest $\tau$-sparsity, single-tree specialization, and finiteness.
* `Papers.arxiv_2105_06849.treeTauSparsity_anti` and
  `Papers.arxiv_2105_06849.forestTauSparsity_anti`: monotonicity of tree and forest
  $\tau$-sparsity in `τ > 0`.
* `Papers.arxiv_2105_06849.forestTauSparsity_eq_top_of_lt_transitionIndex`,
  `Papers.arxiv_2105_06849.forestTauSparsity_lt_top_of_transitionIndex_lt`, and
  `Papers.arxiv_2105_06849.transitionIndex_eq_of_cutoff`: threshold dichotomy and uniqueness
  characterization of the transition index `τ*`.
* `Papers.arxiv_2105_06849.alphaScore_pos`, `Papers.arxiv_2105_06849.strictAntiOn_alphaScore`,
  and `Papers.arxiv_2105_06849.bijOn_alphaScore`: positivity, strict antitonicity, and bijection
  properties of the critical $\alpha$-score on `(0, 2)`.
* `Papers.arxiv_2105_06849.tauSparsityDeriv_nonpos`,
  `Papers.arxiv_2105_06849.tauSparsityAngle_mem_Ioc`, and
  `Papers.arxiv_2105_06849.estimatedTransitionIndex_mem_Ioo`: nonpositivity of the
  $\tau$-sparsity derivative, derivative-angle bounds, and interval preservation for the numerical
  transition-index estimator.

## Source correspondence

* `SIMODS_main.tex`, Section 3.1.2, lines 287–310: `\eqref{eq12}` tree $\tau$-sparsity,
  `\eqref{limit_sparsity}` $\ell_0$-sparsity limit as $\tau \to 0^+$, `\eqref{eq1}` forest
  $\tau$-sparsity double-sum identity, and monotonicity of the $\ell_\tau$-quasinorm in $\tau$.
* `SIMODS_main.tex`, Section 3.2, lines 325–331: `` transition $\tau$-index
  and threshold dichotomy induced by $\tau$-monotonicity.
* `SIMODS_main.tex`, Section 3.3, lines 336–350: derivative `N'_τ(τ_k)`, angle
  `θ(τ_k) = arctan(N'_τ(τ_k))`, angle-filtered sample set `S`, and sample-mean estimator.
* `SIMODS_main.tex`, Section 4.2, lines 405–414: `` critical $\alpha$-score
  `\eqref{alpha-score}` and inverse relation with `τ* ∈ (0, 2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06849

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### General `ℓ_τ`-Quasinorm Monotonicity in `ℝ≥0∞` -/

section QuasinormMonotonicity

/-- For any `ℝ≥0∞`-valued family `a` and exponents `0 < τ₁ ≤ τ₂`, the `ℓ_τ`-quasinorm
`(∑' i, a i ^ τ) ^ (1 / τ)` is monotonically non-increasing in `τ`. -/
theorem tsum_rpow_inv_antitone {α : Type*} (a : α → ℝ≥0∞) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hle : τ₁ ≤ τ₂) :
    (∑' i, a i ^ τ₂) ^ (1 / τ₂) ≤ (∑' i, a i ^ τ₁) ^ (1 / τ₁) := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hle
  set S₁ : ℝ≥0∞ := ∑' i, a i ^ τ₁
  by_cases hS₁_top : S₁ = ⊤
  · rw [hS₁_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hτ₁)]
    exact le_top
  by_cases hS₁_zero : S₁ = 0
  · have ha_zero : ∀ i, a i = 0 := fun i ↦
      (ENNReal.rpow_eq_zero_iff_of_pos hτ₁).mp ((tsum_eq_zero_iff.mp hS₁_zero) i)
    simp only [ha_zero, ENNReal.zero_rpow_of_pos hτ₂, tsum_zero]
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hτ₂)]
    exact zero_le
  set M : ℝ≥0∞ := S₁ ^ (1 / τ₁)
  have hM_zero : M ≠ 0 :=
    (ENNReal.rpow_eq_zero_iff_of_pos (one_div_pos.mpr hτ₁)).not.mpr hS₁_zero
  have hM_top : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hτ₁.le) hS₁_top
  have hM_rpow : M ^ τ₁ = S₁ := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hτ₁.ne', ENNReal.rpow_one]
  have ha_le : ∀ i, a i ≤ M := fun i ↦ by
    rw [← ENNReal.rpow_le_rpow_iff hτ₁, hM_rpow]
    exact le_tsum (fun j ↦ a j ^ τ₁) i
  let b : α → ℝ≥0∞ := fun i ↦ a i * M⁻¹
  have hb_mul : ∀ i, b i * M = a i := fun i ↦ by
    rw [mul_assoc, ENNReal.inv_mul_cancel hM_zero hM_top, mul_one]
  have hb_le_one : ∀ i, b i ≤ 1 := fun i ↦ by
    calc a i * M⁻¹ ≤ M * M⁻¹ := by gcongr; exact ha_le i
      _ = 1 := ENNReal.mul_inv_cancel hM_zero hM_top
  have hb_rpow_le : ∀ i, b i ^ τ₂ ≤ b i ^ τ₁ := fun i ↦
    ENNReal.rpow_le_rpow_of_exponent_ge (hb_le_one i) hle
  have hsum_b_tau1 : ∑' i, b i ^ τ₁ = 1 := by
    have hmul : (∑' i, b i ^ τ₁) * S₁ = S₁ := by
      calc (∑' i, b i ^ τ₁) * S₁ = (∑' i, b i ^ τ₁) * M ^ τ₁ := by rw [hM_rpow]
        _ = ∑' i, b i ^ τ₁ * M ^ τ₁ := ENNReal.tsum_mul_right.symm
        _ = ∑' i, (b i * M) ^ τ₁ := by simp_rw [← ENNReal.mul_rpow_of_nonneg _ _ hτ₁.le]
        _ = S₁ := by simp_rw [hb_mul]; rfl
    calc ∑' i, b i ^ τ₁ = ((∑' i, b i ^ τ₁) * S₁) * S₁⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hS₁_zero hS₁_top, mul_one]
      _ = S₁ * S₁⁻¹ := by rw [hmul]
      _ = 1 := ENNReal.mul_inv_cancel hS₁_zero hS₁_top
  have hsum_b_tau2 : ∑' i, b i ^ τ₂ ≤ 1 := (tsum_le_tsum hb_rpow_le).trans_eq hsum_b_tau1
  have hsum_a_tau2 : ∑' i, a i ^ τ₂ ≤ M ^ τ₂ := by
    calc ∑' i, a i ^ τ₂ = ∑' i, (b i * M) ^ τ₂ := by simp_rw [hb_mul]
      _ = ∑' i, b i ^ τ₂ * M ^ τ₂ := by simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hτ₂.le]
      _ = (∑' i, b i ^ τ₂) * M ^ τ₂ := ENNReal.tsum_mul_right
      _ ≤ 1 * M ^ τ₂ := by gcongr
      _ = M ^ τ₂ := one_mul _
  calc (∑' i, a i ^ τ₂) ^ (1 / τ₂) ≤ (M ^ τ₂) ^ (1 / τ₂) :=
        ENNReal.rpow_le_rpow hsum_a_tau2 (one_div_nonneg.mpr hτ₂.le)
    _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hτ₂.ne', ENNReal.rpow_one]

end QuasinormMonotonicity

/-! ### Section 3.1.2: Tree and Forest `τ`-Sparsity -/

section TauSparsity

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every geometric wavelet `L²` norm is nonnegative. -/
theorem waveletL2Norm_nonneg (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) (u : List Bool) : 0 ≤ waveletL2Norm f T u := by
  cases u with
  | nil => simp
  | cons b v => rw [waveletL2Norm_cons]; positivity

/-- Raising `treeTauSparsity f T τ` to the power `τ > 0` recovers the `ℝ≥0∞` wavelet series. -/
theorem treeTauSparsity_rpow_tau {f : EuclideanSpace ℝ (Fin n) → E}
    {T : BinaryPartitionTree n} {τ : ℝ} (hτ : 0 < τ) :
    treeTauSparsity f T τ ^ τ =
      ∑' u : {u : List Bool // u ≠ []}, ENNReal.ofReal (waveletL2Norm f T u.1) ^ τ := by
  rw [treeTauSparsity_def, ← ENNReal.rpow_mul, one_div_mul_cancel hτ.ne', ENNReal.rpow_one]

/-- For `0 < τ`, the tree `τ`-sparsity `N_τ(f, T)` is finite if and only if the real `τ`-power
series of geometric wavelet `L²` norms over non-root nodes is summable. -/
theorem treeTauSparsity_lt_top_iff {f : EuclideanSpace ℝ (Fin n) → E}
    {T : BinaryPartitionTree n} {τ : ℝ} (hτ : 0 < τ) :
    treeTauSparsity f T τ < ⊤ ↔
      Summable (fun u : {u : List Bool // u ≠ []} ↦ waveletL2Norm f T u.1 ^ τ) := by
  rw [treeTauSparsity_def, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hτ)]
  simp_rw [fun u : {u : List Bool // u ≠ []} ↦
    ENNReal.ofReal_rpow_of_nonneg (waveletL2Norm_nonneg f T u.1) hτ.le]
  refine ⟨fun hlt ↦ (ENNReal.summable_toReal hlt.ne).congr fun u ↦
    ENNReal.toReal_ofReal (Real.rpow_nonneg (waveletL2Norm_nonneg f T u.1) τ),
    fun hsum ↦ hsum.tsum_ofReal_lt_top⟩

/-- For `0 < τ`, `treeTauSparsity f T τ = ⊤` if and only if the real `τ`-power wavelet norm
series fails to be summable. -/
theorem treeTauSparsity_eq_top_iff {f : EuclideanSpace ℝ (Fin n) → E}
    {T : BinaryPartitionTree n} {τ : ℝ} (hτ : 0 < τ) :
    treeTauSparsity f T τ = ⊤ ↔
      ¬ Summable (fun u : {u : List Bool // u ≠ []} ↦ waveletL2Norm f T u.1 ^ τ) := by
  rw [← not_lt_top_iff, treeTauSparsity_lt_top_iff hτ]

/-- When all nonzero detail wavelet norms lie in a finite set `s`, `treeTauSparsity` reduces for
`0 < τ` to a finite sum over `s`. -/
theorem treeTauSparsity_eq_sum_of_support_subset {f : EuclideanSpace ℝ (Fin n) → E}
    {T : BinaryPartitionTree n} {τ : ℝ} (hτ : 0 < τ) (s : Finset {u : List Bool // u ≠ []})
    (hs : ∀ u : {u : List Bool // u ≠ []}, u ∉ s → waveletL2Norm f T u.1 = 0) :
    treeTauSparsity f T τ =
      (∑ u ∈ s, ENNReal.ofReal (waveletL2Norm f T u.1) ^ τ) ^ (1 / τ) := by
  rw [treeTauSparsity_def]; congr 1
  exact tsum_eq_sum fun u hu ↦ by
    rw [hs u hu, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hτ]

/-- If only finitely many non-root nodes of `T` have nonzero wavelet `L²` norm, then
`treeTauSparsity f T τ < ⊤` for every `τ > 0`. -/
theorem treeTauSparsity_lt_top_of_finite_support {f : EuclideanSpace ℝ (Fin n) → E}
    {T : BinaryPartitionTree n}
    (hS : {u : {u : List Bool // u ≠ []} | waveletL2Norm f T u.1 ≠ 0}.Finite)
    {τ : ℝ} (hτ : 0 < τ) : treeTauSparsity f T τ < ⊤ := by
  rw [treeTauSparsity_lt_top_iff hτ]
  refine summable_of_ne_finset_zero (s := hS.toFinset) fun u hu ↦ ?_
  rw [by_contra fun hne ↦ hu (hS.mem_toFinset.mpr hne), Real.zero_rpow hτ.ne']

private lemma tendsto_ofReal_rpow_nhdsWithin_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℝ ↦ ENNReal.ofReal c ^ τ) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hcont : Continuous (fun τ : ℝ ↦ ENNReal.ofReal (c ^ τ)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_const_rpow hc.ne')
  have h0 : ENNReal.ofReal (c ^ (0 : ℝ)) = 1 := by simp
  have htend : Tendsto (fun τ : ℝ ↦ ENNReal.ofReal (c ^ τ)) (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
    h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr fun _ ↦ (ENNReal.ofReal_rpow_of_pos hc).symm

private lemma tendsto_finset_sum_ennreal {ι β : Type*} {l : Filter β} (s : Finset ι)
    {g : ι → β → ℝ≥0∞} {b : ι → ℝ≥0∞}
    (hg : ∀ i ∈ s, Tendsto (g i) l (nhds (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, g i x) l (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- As `τ → 0⁺`, `N_τ(f, T)^τ` converges in `ℝ≥0∞` to the extended cardinality `encard` of the
set of non-root tree nodes with nonzero wavelet `L²` norm (covering both finite and infinite
support). -/
theorem tendsto_treeTauSparsity_rpow_nhdsWithin_zero (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) :
    Tendsto (fun τ : ℝ ↦ treeTauSparsity f T τ ^ τ)
      (nhdsWithin 0 (Ioi 0))
      (nhds (({u : {u : List Bool // u ≠ []} | waveletL2Norm f T u.1 ≠ 0}.encard : ℝ≥0∞))) := by
  let S : Set {u : List Bool // u ≠ []} :=
    {u : {u : List Bool // u ≠ []} | waveletL2Norm f T u.1 ≠ 0}
  have heq : (fun τ : ℝ ↦ ∑' u : {u : List Bool // u ≠ []},
        ENNReal.ofReal (waveletL2Norm f T u.1) ^ τ) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun τ : ℝ ↦ treeTauSparsity f T τ ^ τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ using (treeTauSparsity_rpow_tau hτ).symm
  refine Tendsto.congr' heq ?_
  by_cases hS : S.Finite
  · have hsum_eq : (fun τ : ℝ ↦ ∑ u ∈ hS.toFinset,
          ENNReal.ofReal (waveletL2Norm f T u.1) ^ τ) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun τ : ℝ ↦ ∑' u : {u : List Bool // u ≠ []},
          ENNReal.ofReal (waveletL2Norm f T u.1) ^ τ) := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      symm
      refine tsum_eq_sum fun u hu ↦ ?_
      have hz : waveletL2Norm f T u.1 = 0 := by_contra fun hne ↦ hu (hS.mem_toFinset.mpr hne)
      rw [hz, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hτ]
    refine Tendsto.congr' hsum_eq ?_
    rw [show (S.encard : ℝ≥0∞) = ∑ _u ∈ hS.toFinset, (1 : ℝ≥0∞) by
      rw [hS.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, Finset.sum_const, nsmul_one]]
    refine tendsto_finset_sum_ennreal hS.toFinset fun u hu ↦ ?_
    exact tendsto_ofReal_rpow_nhdsWithin_zero
      (lt_of_le_of_ne (waveletL2Norm_nonneg f T u.1) (hS.mem_toFinset.mp hu).symm)
  · have hInf : S.Infinite := Set.not_finite.mp hS
    rw [show (S.encard : ℝ≥0∞) = ⊤ by rw [hInf.encard_eq, ENat.toENNReal_top]]
    refine ENNReal.tendsto_nhds_top fun N ↦ ?_
    obtain ⟨F, hFS, hFcard⟩ := hInf.exists_subset_card_eq (N + 1)
    have hF_tendsto :
        Tendsto (fun τ : ℝ ↦ ∑ u ∈ F, ENNReal.ofReal (waveletL2Norm f T u.1) ^ τ)
          (nhdsWithin 0 (Ioi 0)) (nhds ((N + 1 : ℕ) : ℝ≥0∞)) := by
      rw [show ((N + 1 : ℕ) : ℝ≥0∞) = ∑ _u ∈ F, (1 : ℝ≥0∞) by
        rw [Finset.sum_const, nsmul_one, hFcard]]
      refine tendsto_finset_sum_ennreal F fun u hu ↦ ?_
      exact tendsto_ofReal_rpow_nhdsWithin_zero
        (lt_of_le_of_ne (waveletL2Norm_nonneg f T u.1) (hFS hu).symm)
    have hlt_card : (N : ℝ≥0∞) < ((N + 1 : ℕ) : ℝ≥0∞) := by norm_cast; omega
    filter_upwards [hF_tendsto.eventually (Ioi_mem_nhds hlt_card)] with τ hτ
    exact lt_of_lt_of_le hτ (sum_le_tsum F)

/-- Real-valued `ℓ_0`-sparsity limit for trees with finitely many nonzero detail wavelets: as
`τ → 0⁺`, `(treeTauSparsity f T τ ^ τ).toReal` converges to the finite support cardinality
`ncard`. -/
theorem tendsto_treeTauSparsity_rpow_toReal_nhdsWithin_zero
    {f : EuclideanSpace ℝ (Fin n) → E} {T : BinaryPartitionTree n}
    (hS : {u : {u : List Bool // u ≠ []} | waveletL2Norm f T u.1 ≠ 0}.Finite) :
    Tendsto (fun τ : ℝ ↦ (treeTauSparsity f T τ ^ τ).toReal)
      (nhdsWithin 0 (Ioi 0))
      (nhds (({u : {u : List Bool // u ≠ []} | waveletL2Norm f T u.1 ≠ 0}.ncard : ℝ))) := by
  let S : Set {u : List Bool // u ≠ []} :=
    {u : {u : List Bool // u ≠ []} | waveletL2Norm f T u.1 ≠ 0}
  have hencard : (S.encard : ℝ≥0∞) = (S.ncard : ℝ≥0∞) := by
    rw [← hS.cast_ncard_eq, ENat.toENNReal_coe]
  have hne_top : (S.encard : ℝ≥0∞) ≠ ⊤ := hencard ▸ ENNReal.natCast_ne_top S.ncard
  have ht :=
    (ENNReal.tendsto_toReal hne_top).comp (tendsto_treeTauSparsity_rpow_nhdsWithin_zero f T)
  simpa [Function.comp_def, hencard] using ht

/-- Equivalence of the tree-aggregated definition of forest `τ`-sparsity and the double sum over
all `J` trees and all non-root nodes when `0 < τ`. -/
theorem forestTauSparsity_eq_double_sum {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n} {τ : ℝ} (hτ : 0 < τ) :
    forestTauSparsity f F τ =
      (ENNReal.ofReal (J : ℝ))⁻¹ *
        (∑ j : Fin J, ∑' u : {u : List Bool // u ≠ []},
          ENNReal.ofReal (waveletL2Norm f (F j) u.1) ^ τ) ^ (1 / τ) := by
  rw [forestTauSparsity_def]
  simp_rw [treeTauSparsity_rpow_tau hτ]

/-- On a single-tree forest (`J = 1`), `forestTauSparsity` agrees identically with
`treeTauSparsity`. -/
@[simp]
theorem forestTauSparsity_singleton (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) (τ : ℝ) :
    forestTauSparsity f (fun _ : Fin 1 ↦ T) τ = treeTauSparsity f T τ := by
  rw [forestTauSparsity_def]
  simp only [Nat.cast_one, ENNReal.ofReal_one, inv_one, one_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, one_div]
  by_cases hτ : τ = 0
  · subst hτ; rw [treeTauSparsity_def]; simp
  · exact ENNReal.rpow_rpow_inv hτ (treeTauSparsity f T τ)

/-- For a nonempty forest (`0 < J`) and `0 < τ`, the forest `τ`-sparsity is finite if and only if
every constituent tree `F j` has finite `τ`-sparsity. -/
theorem forestTauSparsity_lt_top_iff {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n} (hJ : 0 < J) {τ : ℝ} (hτ : 0 < τ) :
    forestTauSparsity f F τ < ⊤ ↔ ∀ j : Fin J, treeTauSparsity f (F j) τ < ⊤ := by
  rw [forestTauSparsity_def]
  have hJ_ofReal_pos : 0 < ENNReal.ofReal (J : ℝ) :=
    ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hJ)
  have hinv_ne_zero : (ENNReal.ofReal (J : ℝ))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hinv_ne_top : (ENNReal.ofReal (J : ℝ))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr hJ_ofReal_pos.ne'
  have hmul :
      (ENNReal.ofReal (J : ℝ))⁻¹ *
          (∑ j : Fin J, treeTauSparsity f (F j) τ ^ τ) ^ (1 / τ) < ⊤ ↔
        (∑ j : Fin J, treeTauSparsity f (F j) τ ^ τ) ^ (1 / τ) < ⊤ := by
    refine ⟨fun hlt ↦ lt_top_iff_ne_top.mpr fun htop ↦ ?_,
      fun hlt ↦ ENNReal.mul_lt_top hinv_ne_top.lt_top hlt⟩
    rw [htop, ENNReal.mul_top hinv_ne_zero] at hlt
    exact lt_irrefl ⊤ hlt
  rw [hmul, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hτ), ENNReal.sum_lt_top]
  simp [ENNReal.rpow_lt_top_iff_of_pos hτ]

/-- If every constituent tree in a forest `F` has finitely many nonzero detail wavelets, then
`forestTauSparsity f F τ < ⊤` for all `τ > 0`. -/
theorem forestTauSparsity_lt_top_of_finite_support {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hS : ∀ j : Fin J, {u : {u : List Bool // u ≠ []} | waveletL2Norm f (F j) u.1 ≠ 0}.Finite)
    {τ : ℝ} (hτ : 0 < τ) :
    forestTauSparsity f F τ < ⊤ := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · rw [forestTauSparsity_def]
    simp only [Nat.cast_zero, ENNReal.ofReal_zero, ENNReal.inv_zero, Finset.univ_eq_empty,
      Finset.sum_empty]
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hτ), mul_zero]
    exact ENNReal.zero_lt_top
  · rw [forestTauSparsity_lt_top_iff hJ hτ]
    exact fun j ↦ treeTauSparsity_lt_top_of_finite_support (hS j) hτ

/-- Tree `τ`-sparsity `N_τ(f, T)` is monotonically non-increasing for `0 < τ₁ ≤ τ₂`. -/
theorem treeTauSparsity_anti {f : EuclideanSpace ℝ (Fin n) → E}
    {T : BinaryPartitionTree n} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hle : τ₁ ≤ τ₂) :
    treeTauSparsity f T τ₂ ≤ treeTauSparsity f T τ₁ := by
  rw [treeTauSparsity_def, treeTauSparsity_def]
  exact tsum_rpow_inv_antitone _ hτ₁ hle

/-- Forest `τ`-sparsity `N_τ(f, F)` is monotonically non-increasing for `0 < τ₁ ≤ τ₂`. -/
theorem forestTauSparsity_anti {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hle : τ₁ ≤ τ₂) :
    forestTauSparsity f F τ₂ ≤ forestTauSparsity f F τ₁ := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hle
  rw [forestTauSparsity_eq_double_sum hτ₂, forestTauSparsity_eq_double_sum hτ₁]
  gcongr
  have hprod : ∀ τ : ℝ,
      (∑ j : Fin J, ∑' u : {u : List Bool // u ≠ []},
          ENNReal.ofReal (waveletL2Norm f (F j) u.1) ^ τ) =
        ∑' p : Fin J × {u : List Bool // u ≠ []},
          ENNReal.ofReal (waveletL2Norm f (F p.1) p.2.1) ^ τ := fun τ ↦ by
    rw [← tsum_fintype (L := .unconditional _)]
    exact (tsum_prod (f := fun j (u : {u : List Bool // u ≠ []}) ↦
      ENNReal.ofReal (waveletL2Norm f (F j) u.1) ^ τ)).symm
  rw [hprod τ₂, hprod τ₁]
  exact tsum_rpow_inv_antitone (fun p : Fin J × {u : List Bool // u ≠ []} ↦
    ENNReal.ofReal (waveletL2Norm f (F p.1) p.2.1)) hτ₁ hle

end TauSparsity

/-! ### Section 3.2: Transition `τ`-Index `τ*` and Threshold Dichotomy -/

section TransitionIndex

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `finiteSparsityTauSet f F` of finite-sparsity exponents in `(0, 2)` is bounded below
by `0`. -/
theorem bddBelow_finiteSparsityTauSet (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) : BddBelow (finiteSparsityTauSet f F) :=
  ⟨0, fun _ hτ ↦ (mem_finiteSparsityTauSet.mp hτ).1.1.le⟩

/-- The transition `τ`-index satisfies `0 ≤ transitionIndex f F`. -/
theorem transitionIndex_nonneg (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) : 0 ≤ transitionIndex f F := by
  by_cases hne : (finiteSparsityTauSet f F).Nonempty
  · rw [transitionIndex_eq_sInf hne]
    exact le_csInf hne fun _ hτ ↦ (mem_finiteSparsityTauSet.mp hτ).1.1.le
  · rw [transitionIndex_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)]; norm_num

/-- The transition `τ`-index satisfies `transitionIndex f F ≤ 2`. -/
theorem transitionIndex_le_two (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) : transitionIndex f F ≤ 2 := by
  by_cases hne : (finiteSparsityTauSet f F).Nonempty
  · rw [transitionIndex_eq_sInf hne]
    obtain ⟨τ, hτ⟩ := hne
    exact (csInf_le (bddBelow_finiteSparsityTauSet f F) hτ).trans
      (mem_finiteSparsityTauSet.mp hτ).1.2.le
  · rw [transitionIndex_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)]

/-- The transition `τ`-index lies strictly below `2` if and only if `forestTauSparsity f F τ < ⊤`
for at least one `τ ∈ (0, 2)`. -/
theorem transitionIndex_lt_two_iff {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n} :
    transitionIndex f F < 2 ↔ (finiteSparsityTauSet f F).Nonempty := by
  refine ⟨fun hlt ↦ by_contra fun hne ↦ ?_, fun hne ↦ ?_⟩
  · rw [transitionIndex_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)] at hlt
    exact lt_irrefl (2 : ℝ) hlt
  · rw [transitionIndex_eq_sInf hne]
    obtain ⟨τ, hτ⟩ := hne
    exact (csInf_le (bddBelow_finiteSparsityTauSet f F) hτ).trans_lt
      (mem_finiteSparsityTauSet.mp hτ).1.2

/-- Every positive exponent `τ` strictly below `transitionIndex f F` has infinite forest
`τ`-sparsity. -/
theorem forestTauSparsity_eq_top_of_lt_transitionIndex
    {f : EuclideanSpace ℝ (Fin n) → E} {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    {τ : ℝ} (h0 : 0 < τ) (hlt : τ < transitionIndex f F) : forestTauSparsity f F τ = ⊤ := by
  by_contra hne_top
  have hmem : τ ∈ finiteSparsityTauSet f F := mem_finiteSparsityTauSet.mpr
    ⟨⟨h0, hlt.trans_le (transitionIndex_le_two f F)⟩, lt_top_iff_ne_top.mpr hne_top⟩
  have hle : transitionIndex f F ≤ τ :=
    transitionIndex_eq_sInf ⟨τ, hmem⟩ ▸ csInf_le (bddBelow_finiteSparsityTauSet f F) hmem
  exact (hlt.trans_le hle).false

/-- Every exponent `τ` strictly between `transitionIndex f F` and `2` has finite forest
`τ`-sparsity, by monotonicity of `N_τ(f, F)`. -/
theorem forestTauSparsity_lt_top_of_transitionIndex_lt
    {f : EuclideanSpace ℝ (Fin n) → E} {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    {τ : ℝ} (hlt : transitionIndex f F < τ) (h2 : τ < 2) : forestTauSparsity f F τ < ⊤ := by
  have hne : (finiteSparsityTauSet f F).Nonempty := transitionIndex_lt_two_iff.mp (hlt.trans h2)
  rw [transitionIndex_eq_sInf hne] at hlt
  obtain ⟨τ₀, hτ₀_mem, hτ₀_lt⟩ := (csInf_lt_iff (bddBelow_finiteSparsityTauSet f F) hne).mp hlt
  obtain ⟨⟨hτ₀_pos, _⟩, hτ₀_fin⟩ := mem_finiteSparsityTauSet.mp hτ₀_mem
  exact (forestTauSparsity_anti hτ₀_pos hτ₀_lt.le).trans_lt hτ₀_fin

/-- Cutoff uniqueness of the transition `τ`-index: if `s ∈ [0, 2]` separates the infinite-sparsity
regime `(0, s)` from the finite-sparsity regime `(s, 2)`, then `transitionIndex f F = s`. -/
theorem transitionIndex_eq_of_cutoff
    {f : EuclideanSpace ℝ (Fin n) → E} {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (htop : ∀ τ ∈ Ioo (0 : ℝ) s, forestTauSparsity f F τ = ⊤)
    (hfin : ∀ τ ∈ Ioo s 2, forestTauSparsity f F τ < ⊤) : transitionIndex f F = s := by
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    let τ : ℝ := (s + transitionIndex f F) / 2
    have hτ_gt_s : s < τ := by dsimp [τ]; linarith
    have hτ_lt_idx : τ < transitionIndex f F := by dsimp [τ]; linarith
    exact (hfin τ ⟨hτ_gt_s, hτ_lt_idx.trans_le (transitionIndex_le_two f F)⟩).ne
      (forestTauSparsity_eq_top_of_lt_transitionIndex (lt_of_le_of_lt hs.1 hτ_gt_s) hτ_lt_idx)
  · by_contra! hlt
    let τ : ℝ := (transitionIndex f F + s) / 2
    have hτ_gt_idx : transitionIndex f F < τ := by dsimp [τ]; linarith
    have hτ_lt_s : τ < s := by dsimp [τ]; linarith
    exact (forestTauSparsity_lt_top_of_transitionIndex_lt hτ_gt_idx
      (hτ_lt_s.trans_le hs.2)).ne
      (htop τ ⟨lt_of_le_of_lt (transitionIndex_nonneg f F) hτ_gt_idx, hτ_lt_s⟩)

/-- If `forestTauSparsity f F τ < ⊤` for every `τ ∈ (0, 2)`, then `transitionIndex f F = 0`. -/
theorem transitionIndex_eq_zero_of_forall_lt_top
    {f : EuclideanSpace ℝ (Fin n) → E} {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hfin : ∀ τ ∈ Ioo (0 : ℝ) 2, forestTauSparsity f F τ < ⊤) : transitionIndex f F = 0 :=
  transitionIndex_eq_of_cutoff ⟨le_rfl, by norm_num⟩ (by simp) hfin

/-- Any forest whose trees each have finitely many nonzero detail wavelets has transition index
`transitionIndex f F = 0`. -/
theorem transitionIndex_eq_zero_of_finite_support
    {f : EuclideanSpace ℝ (Fin n) → E} {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hS : ∀ j : Fin J, {u : {u : List Bool // u ≠ []} | waveletL2Norm f (F j) u.1 ≠ 0}.Finite) :
    transitionIndex f F = 0 :=
  transitionIndex_eq_zero_of_forall_lt_top fun _ hτ ↦
    forestTauSparsity_lt_top_of_finite_support hS hτ.1

/-- Single-tree specialization of `transitionIndex_eq_of_cutoff` for `(fun _ : Fin 1 ↦ T)`. -/
theorem transitionIndex_singleton_eq_of_cutoff
    {f : EuclideanSpace ℝ (Fin n) → E} {T : BinaryPartitionTree n} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2)
    (htop : ∀ τ ∈ Ioo (0 : ℝ) s, treeTauSparsity f T τ = ⊤)
    (hfin : ∀ τ ∈ Ioo s 2, treeTauSparsity f T τ < ⊤) :
    transitionIndex f (fun _ : Fin 1 ↦ T) = s :=
  transitionIndex_eq_of_cutoff hs (fun τ hτ ↦ by simpa using htop τ hτ)
    (fun τ hτ ↦ by simpa using hfin τ hτ)

end TransitionIndex

/-! ### Section 4.2: Critical `α`-Score -/

section AlphaScore

/-- For any critical transition index `0 < τStar < 2`, the `α`-score `1 / τStar - 1 / 2` is
strictly positive. -/
theorem alphaScore_pos {τStar : ℝ} (h0 : 0 < τStar) (h2 : τStar < 2) : 0 < alphaScore τStar := by
  rw [alphaScore_def, sub_pos]; exact one_div_lt_one_div_of_lt h0 h2

/-- The `α`-score `τ ↦ 1 / τ - 1 / 2` is strictly decreasing on `(0, 2)`. -/
theorem strictAntiOn_alphaScore : StrictAntiOn alphaScore (Ioo (0 : ℝ) 2) := by
  intro x hx y _ hxy; rw [alphaScore_def, alphaScore_def]
  exact sub_lt_sub_right (one_div_lt_one_div_of_lt hx.1 hxy) (1 / 2)

/-- Explicit two-sided inverse relation between `alphaScore` on `(0, 2)` and
`α ↦ 1 / (α + 1 / 2)` on `(0, ∞)`. -/
theorem invOn_alphaScore :
    InvOn (fun α : ℝ ↦ 1 / (α + 1 / 2)) alphaScore (Ioo (0 : ℝ) 2) (Ioi (0 : ℝ)) := by
  constructor
  · intro τ hτ; have hne : τ ≠ 0 := hτ.1.ne'; rw [alphaScore_def]; field_simp; ring
  · intro α hα
    have hpos : 0 < α + 1 / 2 := by have : (0 : ℝ) < α := hα; linarith
    have hne : α + 1 / 2 ≠ 0 := hpos.ne'; rw [alphaScore_def]; field_simp; ring

/-- The critical `α`-score defines an order-reversing bijection from `(0, 2)` onto `(0, ∞)`. -/
theorem bijOn_alphaScore : BijOn alphaScore (Ioo (0 : ℝ) 2) (Ioi (0 : ℝ)) := by
  refine invOn_alphaScore.bijOn (fun τ hτ ↦ alphaScore_pos hτ.1 hτ.2) fun α hα ↦ ?_
  have hden_pos : 0 < α + 1 / 2 := by have : (0 : ℝ) < α := hα; linarith
  exact ⟨one_div_pos.mpr hden_pos,
    (div_lt_iff₀ hden_pos).mpr (by have : (0 : ℝ) < α := hα; linarith)⟩

/-- The image of `(0, 2)` under `alphaScore` is `(0, ∞)`. -/
@[simp]
theorem image_alphaScore_Ioo : alphaScore '' Ioo (0 : ℝ) 2 = Ioi (0 : ℝ) :=
  bijOn_alphaScore.image_eq

end AlphaScore

/-! ### Section 3.3: Derivative-Angle Numerical Estimator of `τ*` -/

section NumericalEstimator

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Whenever `forestTauSparsity f F τ < ⊤` for all `τ > 0` (such as on finite-depth empirical
forests), the real-valued curve `forestTauSparsityReal f F` is antitone on `(0, ∞)`. -/
theorem forestTauSparsityReal_anti_of_lt_top {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hfin : ∀ τ : ℝ, 0 < τ → forestTauSparsity f F τ < ⊤) :
    AntitoneOn (forestTauSparsityReal f F) (Ioi (0 : ℝ)) := by
  intro τ₁ hτ₁ τ₂ _ hle; rw [forestTauSparsityReal_def, forestTauSparsityReal_def]
  exact ENNReal.toReal_mono (hfin τ₁ hτ₁).ne (forestTauSparsity_anti hτ₁ hle)

/-- When `forestTauSparsity f F` is finite on `(0, ∞)`, its derivative `tauSparsityDeriv f F τ` is
nonpositive at every `τ > 0`. -/
theorem tauSparsityDeriv_nonpos {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hfin : ∀ τ : ℝ, 0 < τ → forestTauSparsity f F τ < ⊤) {τ : ℝ} (hτ : 0 < τ) :
    tauSparsityDeriv f F τ ≤ 0 := by
  rw [tauSparsityDeriv_def, ← derivWithin_of_isOpen isOpen_Ioi hτ]
  exact (forestTauSparsityReal_anti_of_lt_top hfin).derivWithin_nonpos

/-- Every derivative angle `tauSparsityAngle f F τ` lies strictly inside `(-π / 2, π / 2)`. -/
theorem tauSparsityAngle_mem_Ioo (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) (τ : ℝ) :
    tauSparsityAngle f F τ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
  rw [tauSparsityAngle_def, mem_Ioo]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (tauSparsityDeriv f F τ)],
    Real.arctan_lt_pi_div_two _⟩

/-- When `forestTauSparsity f F` is finite on `(0, ∞)`, the derivative angle
`θ(τ) = arctan(N'_τ(τ))` lies in `(-π / 2, 0]` for all `τ > 0`. -/
theorem tauSparsityAngle_mem_Ioc {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hfin : ∀ τ : ℝ, 0 < τ → forestTauSparsity f F τ < ⊤) {τ : ℝ} (hτ : 0 < τ) :
    tauSparsityAngle f F τ ∈ Ioc (-Real.pi / 2) 0 :=
  ⟨(tauSparsityAngle_mem_Ioo f F τ).1,
    tauSparsityAngle_def f F τ ▸ Real.arctan_le_zero.mpr (tauSparsityDeriv_nonpos hfin hτ)⟩

/-- When all sample grid points belong to `(0, 2)` and `angleFilteredSamples` is nonempty, the
numerical estimator `estimatedTransitionIndex` belongs to `(0, 2)`. -/
theorem estimatedTransitionIndex_mem_Ioo {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    {εLow εHigh : ℝ} {samples : Finset ℝ}
    (hsamples : ∀ τ ∈ samples, τ ∈ Ioo (0 : ℝ) 2)
    (hne : (angleFilteredSamples f F εLow εHigh samples).Nonempty) :
    estimatedTransitionIndex f F εLow εHigh samples ∈ Ioo (0 : ℝ) 2 := by
  rw [estimatedTransitionIndex_def, mem_Ioo]
  set S := angleFilteredSamples f F εLow εHigh samples
  have hcard_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hS_Ioo : ∀ τ ∈ S, 0 < τ ∧ τ < 2 := fun τ hτ ↦
    hsamples τ (mem_angleFilteredSamples.mp hτ).1
  refine ⟨?_, ?_⟩
  · have hsum_pos : 0 < ∑ τ ∈ S, τ := Finset.sum_pos (fun τ hτ ↦ (hS_Ioo τ hτ).1) hne
    positivity
  · have hsum_lt : ∑ τ ∈ S, τ < (S.card : ℝ) * 2 :=
      (Finset.sum_lt_sum_of_nonempty hne fun τ hτ ↦ (hS_Ioo τ hτ).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    calc (S.card : ℝ)⁻¹ * ∑ τ ∈ S, τ < (S.card : ℝ)⁻¹ * ((S.card : ℝ) * 2) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
      _ = 2 := by field_simp

/-- When all sample grid points belong to `(0, 2)` and `angleFilteredSamples` is nonempty, the
critical `α`-score evaluated at `estimatedTransitionIndex` is strictly positive. -/
theorem alphaScore_estimatedTransitionIndex_pos {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    {εLow εHigh : ℝ} {samples : Finset ℝ}
    (hsamples : ∀ τ ∈ samples, τ ∈ Ioo (0 : ℝ) 2)
    (hne : (angleFilteredSamples f F εLow εHigh samples).Nonempty) :
    0 < alphaScore (estimatedTransitionIndex f F εLow εHigh samples) :=
  let ⟨h0, h2⟩ := estimatedTransitionIndex_mem_Ioo hsamples hne
  alphaScore_pos h0 h2

end NumericalEstimator

end Papers.arxiv_2105_06849
