module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.Probability.ConvexOrder.CallOption
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile

/-!
# Definitions for MISO Optical Intensity Channels With Per-Antenna Intensity Constraints

This module defines the channel models, feasibility constraints, capacities, stop-loss transforms,
comonotonicity, `(h, α)`-decomposability, maximally convex distributions, greedily-constructed
quantile functions, and dual variational functionals for:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `IsGainVector`, `IsIntensityVector`, `IsOrderedIntensity`, `IsStrictOrderedIntensity`
* `sisoAwgnKernel`, `misoAwgnKernel`, `ecCapacity`, `bcCapacity`, `btaCapacity`
* `stopLossIntegral`, `IsComonotonicSet`, `IsComonotonicLaw`
* `partialGainSum`, `residualMean`, `IsDecomposable`, `IsComonotoneDecomposable`
* `maxConvexMeasure`, `greedyMap`, `greedyQuantile`, `zetaFun`, `gammaE`, `gammaB`

## Source correspondence

* Section II (`sec:model`) of `revised_version_black.tex` (`arXiv:2111.11637v2`)
* Section III (`sec:preliminaries`) of `revised_version_black.tex`
* Section V (`sec:cap-res-ecmc`) and Section VI (`sec:main_proof`) of `revised_version_black.tex`

See `README.md#formalization-notes` for discrepancies discovered in Theorem 6
(`eq:maxvar_bcmc`), Theorem 9, and Proposition 10 (`eq:65`).
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory InformationTheory Set

/-! ### Channel Model and Feasibility Constraints -/

/-- A normalized channel gain vector `h : Fin n → ℝ` with strictly positive entries summing to `1`
(`sec:model`, `revised_version_black.tex:278-279`). -/
def IsGainVector {n : ℕ} (h : Fin n → ℝ) : Prop :=
  (∀ i, 0 < h i) ∧ ∑ i, h i = 1

lemma isGainVector_def {n : ℕ} (h : Fin n → ℝ) :
    IsGainVector h = ((∀ i, 0 < h i) ∧ ∑ i, h i = 1) := by rfl

@[simp]
lemma isGainVector_iff {n : ℕ} {h : Fin n → ℝ} :
    IsGainVector h ↔ (∀ i, 0 < h i) ∧ ∑ i, h i = 1 := by exact Iff.rfl

/-- An intensity ratio vector `α : Fin n → ℝ` with entries in `[0, 1]`
(`eqn:ecc`, `eqn:bcc`, `revised_version_black.tex:293,301`). -/
def IsIntensityVector {n : ℕ} (α : Fin n → ℝ) : Prop :=
  ∀ i, α i ∈ Set.Icc (0 : ℝ) 1

lemma isIntensityVector_def {n : ℕ} (α : Fin n → ℝ) :
    IsIntensityVector α = ∀ i, α i ∈ Set.Icc (0 : ℝ) 1 := by rfl

@[simp]
lemma isIntensityVector_iff {n : ℕ} {α : Fin n → ℝ} :
    IsIntensityVector α ↔ ∀ i, α i ∈ Set.Icc (0 : ℝ) 1 := by exact Iff.rfl

/-- A nonincreasing ordered intensity vector `α₀ ≥ α₁ ≥ ⋯ ≥ α_{n-1}` in `[0, 1]ⁿ`
(`revised_version_black.tex:303`). -/
def IsOrderedIntensity {n : ℕ} (α : Fin n → ℝ) : Prop :=
  IsIntensityVector α ∧ Antitone α

lemma isOrderedIntensity_def {n : ℕ} (α : Fin n → ℝ) :
    IsOrderedIntensity α = (IsIntensityVector α ∧ Antitone α) := by rfl

@[simp]
lemma isOrderedIntensity_iff {n : ℕ} {α : Fin n → ℝ} :
    IsOrderedIntensity α ↔ IsIntensityVector α ∧ Antitone α := by exact Iff.rfl

/-- A strictly decreasing positive intensity vector `1 ≥ α₀ > α₁ > ⋯ > α_{n-1} > 0`
(`revised_version_black.tex:350,377`). -/
def IsStrictOrderedIntensity {n : ℕ} (α : Fin n → ℝ) : Prop :=
  (∀ i, 0 < α i ∧ α i ≤ 1) ∧ StrictAnti α

lemma isStrictOrderedIntensity_def {n : ℕ} (α : Fin n → ℝ) :
    IsStrictOrderedIntensity α = ((∀ i, 0 < α i ∧ α i ≤ 1) ∧ StrictAnti α) := by rfl

@[simp]
lemma isStrictOrderedIntensity_iff {n : ℕ} {α : Fin n → ℝ} :
    IsStrictOrderedIntensity α ↔ (∀ i, 0 < α i ∧ α i ≤ 1) ∧ StrictAnti α := by exact Iff.rfl

/-- Reduced `(n - 1)`-antenna gain vector obtained by merging coordinates `i` and `i + 1`
(`lemma:mergeability`, `revised_version_black.tex:356`). -/
def mergeGain {n : ℕ} (h : Fin (n + 1) → ℝ) (i : Fin n) (j : Fin n) : ℝ :=
  if j < i then h j.castSucc else if j = i then h i.castSucc + h i.succ else h j.succ

lemma mergeGain_def {n : ℕ} (h : Fin (n + 1) → ℝ) (i : Fin n) :
    mergeGain h i = fun j ↦
      if j < i then h j.castSucc else if j = i then h i.castSucc + h i.succ else h j.succ := by
  rfl

@[simp]
lemma mergeGain_apply {n : ℕ} (h : Fin (n + 1) → ℝ) (i j : Fin n) :
    mergeGain h i j =
      if j < i then h j.castSucc else if j = i then h i.castSucc + h i.succ else h j.succ := by
  rfl

/-- Reduced `(n - 1)`-antenna average intensity vector dropping coordinate `i`
(`lemma:mergeability`, `revised_version_black.tex:358`). -/
def dropCoord {n : ℕ} (α : Fin (n + 1) → ℝ) (i j : Fin n) : ℝ :=
  α (i.castSucc.succAbove j)

lemma dropCoord_def {n : ℕ} (α : Fin (n + 1) → ℝ) (i : Fin n) :
    dropCoord α i = fun j ↦ α (i.castSucc.succAbove j) := by rfl

@[simp]
lemma dropCoord_apply {n : ℕ} (α : Fin (n + 1) → ℝ) (i j : Fin n) :
    dropCoord α i j = α (i.castSucc.succAbove j) := by rfl

/-- Scalar AWGN Markov kernel `s ↦ N(s, σ²)` (`model:siso`, `revised_version_black.tex:307`). -/
noncomputable def sisoAwgnKernel (σ : ℝ) : Kernel ℝ ℝ :=
  Kernel.mk (fun s ↦ gaussianReal s (σ ^ 2).toNNReal)
    (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))

lemma sisoAwgnKernel_def (σ : ℝ) :
    (sisoAwgnKernel σ : ℝ → Measure ℝ) = fun s ↦ gaussianReal s (σ ^ 2).toNNReal := by rfl

@[simp]
lemma sisoAwgnKernel_apply (σ s : ℝ) :
    sisoAwgnKernel σ s = gaussianReal s (σ ^ 2).toNNReal := by rfl

instance instIsMarkovKernel_sisoAwgnKernel (σ : ℝ) : IsMarkovKernel (sisoAwgnKernel σ) :=
  ⟨fun s ↦ by rw [sisoAwgnKernel_apply]; infer_instance⟩

/-- MISO AWGN Markov kernel `x ↦ N(hᵀ x, σ²)` (`eqn:model1`, `revised_version_black.tex:274`). -/
noncomputable def misoAwgnKernel {n : ℕ} (h : Fin n → ℝ) (σ : ℝ) : Kernel (Fin n → ℝ) ℝ :=
  (sisoAwgnKernel σ).comap (fun x ↦ ∑ i, h i * x i)
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))

lemma misoAwgnKernel_def {n : ℕ} (h : Fin n → ℝ) (σ : ℝ) :
    (misoAwgnKernel h σ : (Fin n → ℝ) → Measure ℝ) =
      fun x ↦ gaussianReal (∑ i, h i * x i) (σ ^ 2).toNNReal := by rfl

@[simp]
lemma misoAwgnKernel_apply {n : ℕ} (h : Fin n → ℝ) (σ : ℝ) (x : Fin n → ℝ) :
    misoAwgnKernel h σ x = gaussianReal (∑ i, h i * x i) (σ ^ 2).toNNReal := by rfl

instance instIsMarkovKernel_misoAwgnKernel {n : ℕ} (h : Fin n → ℝ) (σ : ℝ) :
    IsMarkovKernel (misoAwgnKernel h σ) :=
  ⟨fun x ↦ by rw [misoAwgnKernel_apply]; infer_instance⟩

/-- A scalar probability law `ν` supported a.e. in `[0, 1]`
(`revised_version_black.tex:317,417`). -/
def IsUnitSupportLaw (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ᵐ s ∂ν, s ∈ Set.Icc (0 : ℝ) 1

lemma isUnitSupportLaw_def (ν : Measure ℝ) :
    IsUnitSupportLaw ν = (IsProbabilityMeasure ν ∧ ∀ᵐ s ∂ν, s ∈ Set.Icc (0 : ℝ) 1) := by rfl

@[simp]
lemma isUnitSupportLaw_iff {ν : Measure ℝ} :
    IsUnitSupportLaw ν ↔ IsProbabilityMeasure ν ∧ ∀ᵐ s ∂ν, s ∈ Set.Icc (0 : ℝ) 1 := by
  exact Iff.rfl

/-- An equal-cost feasible input law `μ` on `ℝⁿ` (`eqn:ecc`, `revised_version_black.tex:287-292`):
`0 ≤ X_k ≤ 1` a.e. and `E[X_k] = α_k`. -/
def IsEqualCostLaw {n : ℕ} (α : Fin n → ℝ) (μ : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ k, ∫ x, x k ∂μ = α k

lemma isEqualCostLaw_def {n : ℕ} (α : Fin n → ℝ) (μ : Measure (Fin n → ℝ)) :
    IsEqualCostLaw α μ = (IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ k, ∫ x, x k ∂μ = α k) := by rfl

@[simp]
lemma isEqualCostLaw_iff {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)} :
    IsEqualCostLaw α μ ↔ IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ k, ∫ x, x k ∂μ = α k := by
  exact Iff.rfl

/-- A bounded-cost feasible input law `μ` on `ℝⁿ` (`eqn:bcc`, `revised_version_black.tex:295-300`):
`0 ≤ X_k ≤ 1` a.e. and `E[X_k] ≤ α_k`. -/
def IsBoundedCostLaw {n : ℕ} (α : Fin n → ℝ) (μ : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ k, ∫ x, x k ∂μ ≤ α k

lemma isBoundedCostLaw_def {n : ℕ} (α : Fin n → ℝ) (μ : Measure (Fin n → ℝ)) :
    IsBoundedCostLaw α μ = (IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ k, ∫ x, x k ∂μ ≤ α k) := by rfl

@[simp]
lemma isBoundedCostLaw_iff {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)} :
    IsBoundedCostLaw α μ ↔ IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ k, ∫ x, x k ∂μ ≤ α k := by
  exact Iff.rfl

/-- A bounded total-average feasible input law (`B-TA-OIC`, `revised_version_black.tex:946`):
`0 ≤ X_k ≤ 1` a.e. and `E[∑ k, X_k] ≤ αTot`. -/
def IsTotalAverageLaw (n : ℕ) (αTot : ℝ) (μ : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    ∫ x, ∑ k, x k ∂μ ≤ αTot

lemma isTotalAverageLaw_def (n : ℕ) (αTot : ℝ) (μ : Measure (Fin n → ℝ)) :
    IsTotalAverageLaw n αTot μ = (IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧ ∫ x, ∑ k, x k ∂μ ≤ αTot) := by rfl

@[simp]
lemma isTotalAverageLaw_iff {n : ℕ} {αTot : ℝ} {μ : Measure (Fin n → ℝ)} :
    IsTotalAverageLaw n αTot μ ↔ IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧ ∫ x, ∑ k, x k ∂μ ≤ αTot := by
  exact Iff.rfl

/-- Channel capacity `C_E(h, α, σ)` of the MISO EC-OIC in nats
(`revised_version_black.tex:331-333`). -/
noncomputable def ecCapacity {n : ℕ} (h α : Fin n → ℝ) (σ : ℝ) : ℝ :=
  sSup ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
    {μ | IsEqualCostLaw α μ})

lemma ecCapacity_def {n : ℕ} (h α : Fin n → ℝ) (σ : ℝ) :
    ecCapacity h α σ = sSup ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
      {μ | IsEqualCostLaw α μ}) := by rfl

/-- Channel capacity `C_B(h, α, σ)` of the MISO BC-OIC in nats
(`revised_version_black.tex:335-337`). -/
noncomputable def bcCapacity {n : ℕ} (h α : Fin n → ℝ) (σ : ℝ) : ℝ :=
  sSup ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
    {μ | IsBoundedCostLaw α μ})

lemma bcCapacity_def {n : ℕ} (h α : Fin n → ℝ) (σ : ℝ) :
    bcCapacity h α σ = sSup ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
      {μ | IsBoundedCostLaw α μ}) := by rfl

/-- Channel capacity `C_{B-TA}(h, αTot, σ)` of the MISO OIC under per-antenna peak and total
average intensity constraint `αTot` (`revised_version_black.tex:946`). -/
noncomputable def btaCapacity {n : ℕ} (h : Fin n → ℝ) (αTot σ : ℝ) : ℝ :=
  sSup ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
    {μ | IsTotalAverageLaw n αTot μ})

lemma btaCapacity_def {n : ℕ} (h : Fin n → ℝ) (αTot σ : ℝ) :
    btaCapacity h αTot σ = sSup ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
      {μ | IsTotalAverageLaw n αTot μ}) := by rfl

/-! ### Stop-Loss Transform and Comonotonicity -/

/-- Stop-loss transform `π_X(t) = ∫ x in t..1, (1 - F_X(x))` (`Def1`,
`revised_version_black.tex:500-506`), proved equal to `ProbabilityTheory.callPriceMeasure μ t` on
`[0, 1]` in `Prelims.lean`. -/
noncomputable def stopLossIntegral (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x in t..1, (1 - cdf μ x)

lemma stopLossIntegral_def (μ : Measure ℝ) (t : ℝ) :
    stopLossIntegral μ t = ∫ x in t..1, (1 - cdf μ x) := by rfl

/-- Region `R_t^X = { (p, y) ∈ ℝ² : t ≤ y < Q_X(p), p ∈ (0, 1] }`
(`prop:area`, `revised_version_black.tex:548`). -/
noncomputable def quantileAreaRegion (μ : Measure ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 1 ∧ t ≤ q.2 ∧ q.2 < μ.quantile q.1}

lemma quantileAreaRegion_def (μ : Measure ℝ) (t : ℝ) :
    quantileAreaRegion μ t =
      {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 1 ∧ t ≤ q.2 ∧ q.2 < μ.quantile q.1} := by rfl

@[simp]
lemma mem_quantileAreaRegion_iff {μ : Measure ℝ} {t : ℝ} {q : ℝ × ℝ} :
    q ∈ quantileAreaRegion μ t ↔
      q.1 ∈ Set.Ioc 0 1 ∧ t ≤ q.2 ∧ q.2 < μ.quantile q.1 := by exact Iff.rfl

/-- Comonotonic set in `ℝⁿ`: every pair of elements is comparable under componentwise `≤`
(`Def1`, `revised_version_black.tex:603-605`). -/
def IsComonotonicSet {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x

lemma isComonotonicSet_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsComonotonicSet S = ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x := by rfl

@[simp]
lemma isComonotonicSet_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsComonotonicSet S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x := by exact Iff.rfl

/-- Comonotonic probability law on `ℝⁿ`: concentrated on a measurable comonotonic set
(`Def1`, `revised_version_black.tex:609-616`). -/
def IsComonotonicLaw {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧ IsComonotonicSet S ∧ μ Sᶜ = 0

lemma isComonotonicLaw_def {n : ℕ} (μ : Measure (Fin n → ℝ)) :
    IsComonotonicLaw μ =
      (∃ S : Set (Fin n → ℝ), MeasurableSet S ∧ IsComonotonicSet S ∧ μ Sᶜ = 0) := by rfl

@[simp]
lemma isComonotonicLaw_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsComonotonicLaw μ ↔
      ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧ IsComonotonicSet S ∧ μ Sᶜ = 0 := by
  exact Iff.rfl

/-! ### Partial Gain Sums, Decomposability, and Maximally Convex Distribution -/

/-- Partial sum of channel gains `H_J = ∑_{k ∈ J} h_k` (`revised_version_black.tex:624`). -/
def gainSubsetSum {n : ℕ} (h : Fin n → ℝ) (J : Finset (Fin n)) : ℝ :=
  ∑ k ∈ J, h k

lemma gainSubsetSum_def {n : ℕ} (h : Fin n → ℝ) (J : Finset (Fin n)) :
    gainSubsetSum h J = ∑ k ∈ J, h k := by rfl

/-- Cumulative sum of the first `k` channel gains `H_{[k]} = ∑_{i < k} h_i`
(`revised_version_black.tex:628-630`), with `H_{[0]} = 0` and `H_{[n]} = ∑ i, h i = 1`. -/
def partialGainSum {n : ℕ} (h : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < k then h i else 0

lemma partialGainSum_def {n : ℕ} (h : Fin n → ℝ) (k : ℕ) :
    partialGainSum h k = ∑ i : Fin n, if (i : ℕ) < k then h i else 0 := by rfl

/-- Weighted residual average intensity `ᾱ_k = (∑_{i ≥ k} h_i α_i) / (1 - H_{[k]})` for `k < n`,
and `ᾱ_n = 0` (`eqn:constraint3`, `revised_version_black.tex:633-636`). -/
noncomputable def residualMean {n : ℕ} (h α : Fin n → ℝ) (k : ℕ) : ℝ :=
  if k < n then (∑ i : Fin n, if k ≤ (i : ℕ) then h i * α i else 0) /
    (1 - partialGainSum h k) else 0

lemma residualMean_def {n : ℕ} (h α : Fin n → ℝ) (k : ℕ) :
    residualMean h α k =
      if k < n then (∑ i : Fin n, if k ≤ (i : ℕ) then h i * α i else 0) /
        (1 - partialGainSum h k) else 0 := by rfl

/-- Truncated intensity vector `α̂^{(i)}` taking `α_k` for `k < i` and `0` for `k ≥ i`
(`revised_version_black.tex:1332`). -/
def truncIntensity {n : ℕ} (α : Fin n → ℝ) (i : ℕ) (k : Fin n) : ℝ :=
  if (k : ℕ) < i then α k else 0

lemma truncIntensity_def {n : ℕ} (α : Fin n → ℝ) (i : ℕ) :
    truncIntensity α i = fun k : Fin n ↦ if (k : ℕ) < i then α k else 0 := by rfl

@[simp]
lemma truncIntensity_apply {n : ℕ} (α : Fin n → ℝ) (i : ℕ) (k : Fin n) :
    truncIntensity α i k = if (k : ℕ) < i then α k else 0 := by rfl

/-- A probability law `ν` on `ℝ` is `(h, α)`-decomposable if it is the pushforward `hᵀ W`
of an equal-cost feasible law on `[0, 1]ⁿ` with marginal means `α`
(`def:decomposable`, `revised_version_black.tex:640-643`). -/
def IsDecomposable {n : ℕ} (h α : Fin n → ℝ) (ν : Measure ℝ) : Prop :=
  ∃ μ : Measure (Fin n → ℝ), IsEqualCostLaw α μ ∧ μ.map (fun w ↦ ∑ k, h k * w k) = ν

lemma isDecomposable_def {n : ℕ} (h α : Fin n → ℝ) (ν : Measure ℝ) :
    IsDecomposable h α ν = (∃ μ : Measure (Fin n → ℝ),
      IsEqualCostLaw α μ ∧ μ.map (fun w ↦ ∑ k, h k * w k) = ν) := by rfl

@[simp]
lemma isDecomposable_iff {n : ℕ} {h α : Fin n → ℝ} {ν : Measure ℝ} :
    IsDecomposable h α ν ↔
      ∃ μ : Measure (Fin n → ℝ), IsEqualCostLaw α μ ∧ μ.map (fun w ↦ ∑ k, h k * w k) = ν := by
  exact Iff.rfl

/-- A probability law `ν` on `ℝ` is comonotonically `(h, α)`-decomposable if `ν` is the law of
`∑ k, h_k Q_{X_k}(U)` for `U ~ Unif(0, 1]` and unit-interval laws `X_k` with `E[X_k] = α_k`
(`def:comonotonic_decom`, `revised_version_black.tex:651-657`). -/
def IsComonotoneDecomposable {n : ℕ} (h α : Fin n → ℝ) (ν : Measure ℝ) : Prop :=
  ∃ marginals : Fin n → Measure ℝ,
    (∀ k, IsUnitSupportLaw (marginals k) ∧ ∫ x, x ∂(marginals k) = α k) ∧
    ν = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (fun u ↦ ∑ k, h k * (marginals k).quantile u)

lemma isComonotoneDecomposable_def {n : ℕ} (h α : Fin n → ℝ) (ν : Measure ℝ) :
    IsComonotoneDecomposable h α ν = (∃ marginals : Fin n → Measure ℝ,
      (∀ k, IsUnitSupportLaw (marginals k) ∧ ∫ x, x ∂(marginals k) = α k) ∧
      ν = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        (fun u ↦ ∑ k, h k * (marginals k).quantile u)) := by rfl

@[simp]
lemma isComonotoneDecomposable_iff {n : ℕ} {h α : Fin n → ℝ} {ν : Measure ℝ} :
    IsComonotoneDecomposable h α ν ↔ ∃ marginals : Fin n → Measure ℝ,
      (∀ k, IsUnitSupportLaw (marginals k) ∧ ∫ x, x ∂(marginals k) = α k) ∧
      ν = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        (fun u ↦ ∑ k, h k * (marginals k).quantile u) := by
  exact Iff.rfl

/-- Point masses of the maximally convex distribution `S̄_{h, α}` at index `k ∈ Fin (n + 1)`
(`1 - α₀`, `α_{k-1} - α_k`, ..., `α_{n-1}`) (`revised_version_black.tex:665`). -/
def maxConvexMass {n : ℕ} (α : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  (if hk0 : (k : ℕ) = 0 then (1 : ℝ) else α ⟨(k : ℕ) - 1, by omega⟩) -
    (if hkn : (k : ℕ) < n then α ⟨(k : ℕ), hkn⟩ else 0)

lemma maxConvexMass_def {n : ℕ} (α : Fin n → ℝ) (k : Fin (n + 1)) :
    maxConvexMass α k =
      (if hk0 : (k : ℕ) = 0 then (1 : ℝ) else α ⟨(k : ℕ) - 1, by omega⟩) -
        (if hkn : (k : ℕ) < n then α ⟨(k : ℕ), hkn⟩ else 0) := by rfl

/-- Maximally convex distribution `S̄_{h, α}` supported on `{0, H_{[1]}, ..., H_{[n-1]}, 1}` with
masses `{1 - α₀, α₀ - α₁, ..., α_{n-2} - α_{n-1}, α_{n-1}}`
(`revised_version_black.tex:662-666`). -/
noncomputable def maxConvexMeasure {n : ℕ} (h α : Fin n → ℝ) : Measure ℝ :=
  ∑ k : Fin (n + 1), ENNReal.ofReal (maxConvexMass α k) • Measure.dirac (partialGainSum h k)

lemma maxConvexMeasure_def {n : ℕ} (h α : Fin n → ℝ) :
    maxConvexMeasure h α =
      ∑ k : Fin (n + 1),
        ENNReal.ofReal (maxConvexMass α k) • Measure.dirac (partialGainSum h k) := by rfl

/-- Piecewise-linear upper envelope `π̄_{h, α}` joining breakpoints `(H_{[i]}, (1 - H_{[i]}) ᾱ_i)`
(`revised_version_black.tex:669-671`). Note its value equals
`callPriceMeasure (maxConvexMeasure h α)`. -/
noncomputable def maxConvexSLT {n : ℕ} (h α : Fin n → ℝ) (t : ℝ) : ℝ :=
  callPriceMeasure (maxConvexMeasure h α) t

lemma maxConvexSLT_def {n : ℕ} (h α : Fin n → ℝ) (t : ℝ) :
    maxConvexSLT h α t = callPriceMeasure (maxConvexMeasure h α) t := by rfl

/-! ### Greedy Quantile Construction and Variational Lower/Upper Functionals -/

/-- Greedily-constructed map `φ(s; v, z)` flattening `[v, v + z]` to `v`
(`eq:parametric2`, `prop:SLT`, `revised_version_black.tex:1220-1226`). -/
noncomputable def greedyMap (v z s : ℝ) : ℝ :=
  if s ≤ v then s else if s ≤ v + z then v else s - z

lemma greedyMap_def (v z : ℝ) :
    greedyMap v z = fun s ↦ if s ≤ v then s else if s ≤ v + z then v else s - z := by rfl

@[simp]
lemma greedyMap_apply (v z s : ℝ) :
    greedyMap v z s = if s ≤ v then s else if s ≤ v + z then v else s - z := by rfl

/-- Greedily-constructed quantile `ψ_ν(p; v, z)` (`eq:parametric1`, `prop:SLT`,
`revised_version_black.tex:1210-1216`). -/
noncomputable def greedyQuantile (ν : Measure ℝ) (v z p : ℝ) : ℝ :=
  if p ≤ cdf ν v then ν.quantile p else if p ≤ cdf ν (v + z) then v else ν.quantile p - z

lemma greedyQuantile_def (ν : Measure ℝ) (v z : ℝ) :
    greedyQuantile ν v z = fun p ↦
      if p ≤ cdf ν v then ν.quantile p else if p ≤ cdf ν (v + z) then v else ν.quantile p - z := by
  rfl

@[simp]
lemma greedyQuantile_apply (ν : Measure ℝ) (v z p : ℝ) :
    greedyQuantile ν v z p =
      if p ≤ cdf ν v then ν.quantile p else if p ≤ cdf ν (v + z) then v else ν.quantile p - z := by
  rfl

/-- Smooth positive convex function `ζ(x) = (e^x - 1) / x` with `ζ(0) = 1`
(`ecmc:lbd`, `revised_version_black.tex:893`). -/
noncomputable def zetaFun (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

lemma zetaFun_def : zetaFun = fun x ↦ if x = 0 then 1 else (Real.exp x - 1) / x := by rfl

@[simp]
lemma zetaFun_zero : zetaFun 0 = 1 := by simp [zetaFun]

lemma zetaFun_of_ne_zero {x : ℝ} (hx : x ≠ 0) : zetaFun x = (Real.exp x - 1) / x := by
  simp [zetaFun, hx]

/-- Dual Lagrangian objective minimized in `γ_E` and `γ_B`
(`eq:gammaE`, `eq:gammaB`, `revised_version_black.tex:890-892,909-911`). -/
noncomputable def dualEntropyObj {n : ℕ} (h α : Fin n → ℝ) (ν₀ : ℝ)
    (lam : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) - 1 - ν₀ +
    Real.exp ν₀ * ∑ k : Fin n, h k * Real.exp
      (-(if hn : 0 < n then lam ⟨0, hn⟩ else 0) * partialGainSum h k +
        ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < (k : ℕ) then
          lam i * (partialGainSum h i - partialGainSum h k) else 0) *
      zetaFun (-(∑ i : Fin n, if (i : ℕ) ≤ (k : ℕ) then lam i else 0) * h k)

lemma dualEntropyObj_def {n : ℕ} (h α : Fin n → ℝ) (ν₀ : ℝ) (lam : Fin n → ℝ) :
    dualEntropyObj h α ν₀ lam =
      (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) - 1 - ν₀ +
      Real.exp ν₀ * ∑ k : Fin n, h k * Real.exp
        (-(if hn : 0 < n then lam ⟨0, hn⟩ else 0) * partialGainSum h k +
          ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < (k : ℕ) then
            lam i * (partialGainSum h i - partialGainSum h k) else 0) *
        zetaFun (-(∑ i : Fin n, if (i : ℕ) ≤ (k : ℕ) then lam i else 0) * h k) := by rfl

/-- Optimal dual entropy value `γ_E(h, α)` for the EC-OIC
(`eq:gammaE`, `revised_version_black.tex:890-892`). -/
noncomputable def gammaE {n : ℕ} (h α : Fin n → ℝ) : ℝ :=
  sInf {dualEntropyObj h α ν₀ lam |
    (ν₀ : ℝ) (lam : Fin n → ℝ) (_ : ∀ i : Fin n, 0 < i.val → 0 ≤ lam i)}

lemma gammaE_def {n : ℕ} (h α : Fin n → ℝ) :
    gammaE h α = sInf {dualEntropyObj h α ν₀ lam |
      (ν₀ : ℝ) (lam : Fin n → ℝ) (_ : ∀ i : Fin n, 0 < i.val → 0 ≤ lam i)} := by rfl

/-- Optimal dual entropy value `γ_B(h, α)` for the BC-OIC
(`eq:gammaB`, `revised_version_black.tex:909-911`). -/
noncomputable def gammaB {n : ℕ} (h α : Fin n → ℝ) : ℝ :=
  sInf {dualEntropyObj h α ν₀ lam | (ν₀ : ℝ) (lam : Fin n → ℝ) (_ : ∀ i : Fin n, 0 ≤ lam i)}

lemma gammaB_def {n : ℕ} (h α : Fin n → ℝ) :
    gammaB h α = sInf {dualEntropyObj h α ν₀ lam |
      (ν₀ : ℝ) (lam : Fin n → ℝ) (_ : ∀ i : Fin n, 0 ≤ lam i)} := by rfl

/-- Auxiliary normalization constant `P(h, λ, δ)` in the duality upper bounds
(`eq:P`, `revised_version_black.tex:1028-1030`). -/
noncomputable def dualNormConst {n : ℕ} (h : Fin n → ℝ) (lam : Fin n → ℝ) (δ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(1 + δ), Real.exp
    (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
      ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0)

lemma dualNormConst_def {n : ℕ} (h : Fin n → ℝ) (lam : Fin n → ℝ) (δ : ℝ) :
    dualNormConst h lam δ = ∫ y in (0 : ℝ)..(1 + δ), Real.exp
      (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0) := by
  rfl

/-- Closed-form maximum variance `V_max^E(h, α)` for the EC-OIC
(`eq:maxvar_ecmc`, `revised_version_black.tex:978`). -/
def maxVarE {n : ℕ} (h α : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, h i * h j * (min (α i) (α j) - α i * α j)

lemma maxVarE_def {n : ℕ} (h α : Fin n → ℝ) :
    maxVarE h α =
      ∑ i : Fin n, ∑ j : Fin n, h i * h j * (min (α i) (α j) - α i * α j) := by rfl

/-- Threshold index count `k_β = |{k : α_k ≥ β}|` (`revised_version_black.tex:998`,
written as the set `{k ∈ [nT] : α_k ≥ β}` in the source text and resolved as cardinality
so `H_{[k_β]}` is a partial gain index). -/
noncomputable def thresholdCard {n : ℕ} (α : Fin n → ℝ) (β : ℝ) : ℕ :=
  Finset.card (Finset.univ.filter fun k : Fin n ↦ β ≤ α k)

lemma thresholdCard_def {n : ℕ} (α : Fin n → ℝ) (β : ℝ) :
    thresholdCard α β = Finset.card (Finset.univ.filter fun k : Fin n ↦ β ≤ α k) := by rfl

/-- Repaired BC-OIC threshold `β*` (`eq:opt-beta`, `revised_version_black.tex:998`):
takes the infimum over
`{α_0} ∪ {β ∈ (α_{n-1}, α_0] | H_{[k_β]}(1 - 2β) - 2(1 - H_{[k_β]})ᾱ_{k_β} ≤ 0}`
so `β* = α_0` when the open-ended candidate set is empty (see `README.md#formalization-notes`). -/
noncomputable def optThresholdB {n : ℕ} (hn : 0 < n) (h α : Fin n → ℝ) : ℝ :=
  sInf (insert (α ⟨0, hn⟩)
    {β : ℝ | α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < β ∧ β ≤ α ⟨0, hn⟩ ∧
      partialGainSum h (thresholdCard α β) * (1 - 2 * β) -
        2 * (1 - partialGainSum h (thresholdCard α β)) *
          residualMean h α (thresholdCard α β) ≤ 0})

lemma optThresholdB_def {n : ℕ} (hn : 0 < n) (h α : Fin n → ℝ) :
    optThresholdB hn h α = sInf (insert (α ⟨0, hn⟩)
      {β : ℝ | α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < β ∧ β ≤ α ⟨0, hn⟩ ∧
        partialGainSum h (thresholdCard α β) * (1 - 2 * β) -
          2 * (1 - partialGainSum h (thresholdCard α β)) *
            residualMean h α (thresholdCard α β) ≤ 0}) := by rfl

/-- Unrepaired literal formula for `β*` from `bcmc:max-var-bnd` (`revised_version_black.tex:998`),
used in `UpperBounds.lean` and `Asymptotics.lean` to formalize the counterexample in
`README.md#formalization-notes`. -/
noncomputable def rawOptThresholdB {n : ℕ} (hn : 0 < n) (h α : Fin n → ℝ) : ℝ :=
  sInf {β : ℝ | α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < β ∧ β ≤ α ⟨0, hn⟩ ∧
    partialGainSum h (thresholdCard α β) * (1 - 2 * β) -
      2 * (1 - partialGainSum h (thresholdCard α β)) *
        residualMean h α (thresholdCard α β) ≤ 0}

lemma rawOptThresholdB_def {n : ℕ} (hn : 0 < n) (h α : Fin n → ℝ) :
    rawOptThresholdB hn h α = sInf {β : ℝ | α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < β ∧
      β ≤ α ⟨0, hn⟩ ∧
      partialGainSum h (thresholdCard α β) * (1 - 2 * β) -
        2 * (1 - partialGainSum h (thresholdCard α β)) *
          residualMean h α (thresholdCard α β) ≤ 0} := by rfl

/-- Closed-form variance formula `V(h, α, β)` evaluated at a threshold `β`
(`eq:maxvar_bcmc`, `revised_version_black.tex:995-996`). -/
noncomputable def branchVarB {n : ℕ} (h α : Fin n → ℝ) (β : ℝ) : ℝ :=
  (partialGainSum h (thresholdCard α β)) ^ 2 * β * (1 - β) +
    2 * partialGainSum h (thresholdCard α β) * (1 - partialGainSum h (thresholdCard α β)) *
      residualMean h α (thresholdCard α β) * (1 - β) +
    ∑ i : Fin n, ∑ j : Fin n,
      if thresholdCard α β ≤ (i : ℕ) ∧ thresholdCard α β ≤ (j : ℕ) then
        h i * h j * (min (α i) (α j) - α i * α j) else 0

lemma branchVarB_def {n : ℕ} (h α : Fin n → ℝ) (β : ℝ) :
    branchVarB h α β =
      (partialGainSum h (thresholdCard α β)) ^ 2 * β * (1 - β) +
        2 * partialGainSum h (thresholdCard α β) * (1 - partialGainSum h (thresholdCard α β)) *
          residualMean h α (thresholdCard α β) * (1 - β) +
        ∑ i : Fin n, ∑ j : Fin n,
          if thresholdCard α β ≤ (i : ℕ) ∧ thresholdCard α β ≤ (j : ℕ) then
            h i * h j * (min (α i) (α j) - α i * α j) else 0 := by rfl

/-- Repaired maximum variance `V_max^B(h, α)` for the BC-OIC (`eq:maxvar_bcmc`,
handling both `α_{n-1} ≥ 1/2` via `1/4` and `α_{n-1} < 1/2` via `optThresholdB`). -/
noncomputable def maxVarB {n : ℕ} (hn : 0 < n) (h α : Fin n → ℝ) : ℝ :=
  if 1 / 2 ≤ α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then 1 / 4
  else branchVarB h α (optThresholdB hn h α)

lemma maxVarB_def {n : ℕ} (hn : 0 < n) (h α : Fin n → ℝ) :
    maxVarB hn h α =
      if 1 / 2 ≤ α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then 1 / 4
      else branchVarB h α (optThresholdB hn h α) := by rfl

/-! ### Projection API for Channel Predicates -/

lemma IsGainVector.pos {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (i : Fin n) : 0 < h i :=
  hh.1 i

lemma IsGainVector.sum_eq_one {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) : ∑ i, h i = 1 :=
  hh.2

lemma IsIntensityVector.mem_Icc {n : ℕ} {α : Fin n → ℝ} (hα : IsIntensityVector α) (i : Fin n) :
    α i ∈ Set.Icc (0 : ℝ) 1 := hα i

lemma IsOrderedIntensity.isIntensityVector {n : ℕ} {α : Fin n → ℝ}
    (hα : IsOrderedIntensity α) : IsIntensityVector α := hα.1

lemma IsOrderedIntensity.antitone {n : ℕ} {α : Fin n → ℝ}
    (hα : IsOrderedIntensity α) : Antitone α := hα.2

lemma IsStrictOrderedIntensity.pos {n : ℕ} {α : Fin n → ℝ}
    (hα : IsStrictOrderedIntensity α) (i : Fin n) : 0 < α i := (hα.1 i).1

lemma IsStrictOrderedIntensity.le_one {n : ℕ} {α : Fin n → ℝ}
    (hα : IsStrictOrderedIntensity α) (i : Fin n) : α i ≤ 1 := (hα.1 i).2

lemma IsStrictOrderedIntensity.strictAnti {n : ℕ} {α : Fin n → ℝ}
    (hα : IsStrictOrderedIntensity α) : StrictAnti α := hα.2

lemma IsStrictOrderedIntensity.isOrderedIntensity {n : ℕ} {α : Fin n → ℝ}
    (hα : IsStrictOrderedIntensity α) : IsOrderedIntensity α :=
  ⟨fun i ↦ ⟨(hα.1 i).1.le, (hα.1 i).2⟩, hα.2.antitone⟩

lemma IsUnitSupportLaw.isProbabilityMeasure {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    IsProbabilityMeasure ν := hν.1

lemma IsUnitSupportLaw.ae_mem_Icc {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    ∀ᵐ s ∂ν, s ∈ Set.Icc (0 : ℝ) 1 := hν.2

lemma IsEqualCostLaw.isProbabilityMeasure {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsEqualCostLaw α μ) : IsProbabilityMeasure μ := hμ.1

lemma IsEqualCostLaw.ae_mem_Icc {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsEqualCostLaw α μ) : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := hμ.2.1

lemma IsEqualCostLaw.integral_eq {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsEqualCostLaw α μ) (k : Fin n) : ∫ x, x k ∂μ = α k := hμ.2.2 k

lemma IsBoundedCostLaw.isProbabilityMeasure {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBoundedCostLaw α μ) : IsProbabilityMeasure μ := hμ.1

lemma IsBoundedCostLaw.ae_mem_Icc {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBoundedCostLaw α μ) : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := hμ.2.1

lemma IsBoundedCostLaw.integral_le {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBoundedCostLaw α μ) (k : Fin n) : ∫ x, x k ∂μ ≤ α k := hμ.2.2 k

lemma IsTotalAverageLaw.isProbabilityMeasure {n : ℕ} {αTot : ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsTotalAverageLaw n αTot μ) : IsProbabilityMeasure μ := hμ.1

lemma IsTotalAverageLaw.ae_mem_Icc {n : ℕ} {αTot : ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsTotalAverageLaw n αTot μ) : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := hμ.2.1

lemma IsTotalAverageLaw.integral_sum_le {n : ℕ} {αTot : ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsTotalAverageLaw n αTot μ) : ∫ x, ∑ k, x k ∂μ ≤ αTot := hμ.2.2

end Papers.arxiv_2111_11637

end
