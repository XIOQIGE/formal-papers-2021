module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling
   Cheng, "A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations",
   arXiv:2104.09925 (v1), https://arxiv.org/abs/2104.09925. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import PaperLib.InformationTheory.Entropy.MarkovChain
public import Papers.arxiv_2104_09925.PrefixRateBounds
public import Papers.arxiv_2104_09925.RateRegion

/-!
# Single-Grouping Slepian–Wolf Bounds: Ideal Sequential and Markov Chain Cases

Formalization of Theorem 1 (``, eq. `\ref{eq:total_rate_SW}`), the
dominant-face corner-point remark (Section IV, line 111), and Lemma 1
(``, eq. `\ref{eq:markov-bound}`, Fig. 3) in Section IV
(``) of Rosen, Abu-Mahfouz, and Cheng (`arXiv:2104.09925v1`).

## Main declarations

- Ideal sequential bound (Theorem 1):
  `Papers.arxiv_2104_09925.idealTotalRateBound`,
  `Papers.arxiv_2104_09925.shannonEntropyRVReal_eq_idealTotalRateBound`,
  `Papers.arxiv_2104_09925.idealTotalRateBound_le_totalRate`,
  `Papers.arxiv_2104_09925.idealCornerPoint`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_idealCornerPoint`,
  `Papers.arxiv_2104_09925.totalRate_idealCornerPoint`,
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_of_idealTotalRateBound_le`,
  `Papers.arxiv_2104_09925.idealTotalRateBoundBits`,
  `Papers.arxiv_2104_09925.idealTotalRateBoundBits_le_totalRate`,
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_bits_of_idealTotalRateBoundBits_le`.
- Dominant-face hyperplane and permuted corner points (Section IV, line 111):
  `Papers.arxiv_2104_09925.slepianWolfDominantFace`,
  `Papers.arxiv_2104_09925.convex_slepianWolfDominantFace`,
  `Papers.arxiv_2104_09925.idealCornerPointPerm`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_idealCornerPointPerm`,
  `Papers.arxiv_2104_09925.totalRate_idealCornerPointPerm`,
  `Papers.arxiv_2104_09925.idealCornerPointPerm_mem_slepianWolfDominantFace`.
- Markov-chain bound (Lemma 1):
  `Papers.arxiv_2104_09925.condEntropyRVReal_Iio_le_pred`,
  `Papers.arxiv_2104_09925.markovTotalRateBound`,
  `Papers.arxiv_2104_09925.idealTotalRateBound_le_markovTotalRateBound`,
  `Papers.arxiv_2104_09925.markovTotalRateBound_eq_idealTotalRateBound`,
  `Papers.arxiv_2104_09925.markovTotalRateBound_le_totalRate`,
  `Papers.arxiv_2104_09925.markovCornerPoint`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_markovCornerPoint`,
  `Papers.arxiv_2104_09925.totalRate_markovCornerPoint`,
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_of_markovTotalRateBound_le`,
  `Papers.arxiv_2104_09925.markovTotalRateBoundBits`,
  `Papers.arxiv_2104_09925.markovTotalRateBoundBits_le_totalRate`,
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_bits_of_markovTotalRateBoundBits_le`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`), Section IV
(``):
- Theorem 1 (``, eq. `\ref{eq:total_rate_SW}`): `idealTotalRateBound`,
  `shannonEntropyRVReal_eq_idealTotalRateBound`, `idealTotalRateBound_le_totalRate`,
  `idealCornerPoint`, `isSlepianWolfAdmissible_idealCornerPoint`, `totalRate_idealCornerPoint`,
  `exists_isSlepianWolfAdmissible_of_idealTotalRateBound_le`, `idealTotalRateBoundBits`,
  `idealTotalRateBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_idealTotalRateBoundBits_le`.
- Dominant-face hyperplane and permuted corner points (line 111):
  `slepianWolfDominantFace`, `convex_slepianWolfDominantFace`, `idealCornerPointPerm`,
  `isSlepianWolfAdmissible_idealCornerPointPerm`, `totalRate_idealCornerPointPerm`,
  `idealCornerPointPerm_mem_slepianWolfDominantFace`.
- Lemma 1 (``, eq. `\ref{eq:markov-bound}`, Fig. 3
  ``): `markovTotalRateBound`,
  `idealTotalRateBound_le_markovTotalRateBound`, `markovTotalRateBound_eq_idealTotalRateBound`,
  `markovTotalRateBound_le_totalRate`, `markovCornerPoint`,
  `isSlepianWolfAdmissible_markovCornerPoint`, `totalRate_markovCornerPoint`,
  `exists_isSlepianWolfAdmissible_of_markovTotalRateBound_le`, `markovTotalRateBoundBits`,
  `markovTotalRateBoundBits_le_totalRate`,
  `exists_isSlepianWolfAdmissible_bits_of_markovTotalRateBoundBits_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2104_09925

/-! ### Ideal sequential total rate bound (Theorem 1) -/

/-- Ideal sequential Slepian–Wolf total rate bound
$H_{P,\mathbb{R}}(X_0) + \sum_{i \ne 0} H_{P,\mathbb{R}}(X_i \mid X_{< i})$. -/
def idealTotalRateBound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal (X 0) P +
    ∑ i ∈ Finset.univ.erase (0 : Fin N),
      condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P

/-- Definitional unfolding of `idealTotalRateBound`. -/
lemma idealTotalRateBound_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    idealTotalRateBound X P =
      shannonEntropyRVReal (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P := by rfl

/-- Evaluation of `idealTotalRateBound` as a finite sum over `Fin N`. -/
@[simp, grind =] theorem idealTotalRateBound_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    idealTotalRateBound X P =
      shannonEntropyRVReal (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P := by rfl

/-- Chain-rule decomposition of joint Shannon entropy into `idealTotalRateBound`. -/
theorem shannonEntropyRVReal_eq_idealTotalRateBound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    shannonEntropyRVReal (fun ω i ↦ X i ω) P = idealTotalRateBound X P := by
  rw [idealTotalRateBound_apply]
  exact shannonEntropyRVReal_eq_add_sum_erase_zero X P hX

/-- **Ideal single-grouping total rate lower bound**: any Slepian–Wolf admissible rate allocation
`R` satisfies `idealTotalRateBound X P ≤ totalRate R`. -/
theorem idealTotalRateBound_le_totalRate {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (R : Fin N → ℝ)
    (hR : IsSlepianWolfAdmissible X P R) :
    idealTotalRateBound X P ≤ totalRate R := by
  rw [← shannonEntropyRVReal_eq_idealTotalRateBound X P hX]
  exact shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible X P hX R hR

/-- Sequential corner-point rate allocation achieving `idealTotalRateBound X P`. -/
def idealCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (i : Fin N) : ℝ :=
  if i = 0 then shannonEntropyRVReal (X 0) P
  else condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P

/-- Definitional unfolding of `idealCornerPoint`. -/
lemma idealCornerPoint_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (i : Fin N) :
    idealCornerPoint X P i =
      if i = 0 then shannonEntropyRVReal (X 0) P
      else condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P := by rfl

/-- Pointwise evaluation of `idealCornerPoint`. -/
@[simp, grind =] theorem idealCornerPoint_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (i : Fin N) :
    idealCornerPoint X P i =
      if i = 0 then shannonEntropyRVReal (X 0) P
      else condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P := by rfl

/-- The sequential corner point `idealCornerPoint X P` is Slepian–Wolf admissible. -/
theorem isSlepianWolfAdmissible_idealCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    IsSlepianWolfAdmissible X P (idealCornerPoint X P) := by
  refine isSlepianWolfAdmissible_of_subset_prefix_le X P hX (fun i ↦ Finset.Iio i)
    (fun _ ↦ Finset.Subset.rfl) (idealCornerPoint X P) fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simp only [idealCornerPoint_apply, ↓reduceIte]
    exact (condEntropyRVReal_coordBlock_Iio_zero X P (hX 0)).le
  · simp only [idealCornerPoint_apply, hi, ↓reduceIte, le_rfl]

/-- Total rate of `idealCornerPoint X P` equals `idealTotalRateBound X P`. -/
theorem totalRate_idealCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    totalRate (idealCornerPoint X P) = idealTotalRateBound X P := by
  rw [totalRate_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N)),
    idealTotalRateBound_apply]
  have h0 : idealCornerPoint X P 0 = shannonEntropyRVReal (X 0) P := by
    simp [idealCornerPoint_apply]
  have hsum :
      (∑ i ∈ Finset.univ.erase (0 : Fin N), idealCornerPoint X P i) =
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [idealCornerPoint_apply, Finset.ne_of_mem_erase hi]
  rw [h0, hsum]

/-- Any total rate `R_T ≥ idealTotalRateBound X P` is achieved by a Slepian–Wolf admissible rate
allocation. -/
theorem exists_isSlepianWolfAdmissible_of_idealTotalRateBound_le {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (R_T : ℝ)
    (hRT : idealTotalRateBound X P ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P R ∧ totalRate R = R_T := by
  refine exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le X P hX
    (fun i ↦ Finset.Iio i) (fun _ ↦ Finset.Subset.rfl) R_T ?_
  simpa [idealTotalRateBound_apply] using hRT

/-- Base-2 (bits/symbol) ideal sequential total rate bound. -/
def idealTotalRateBoundBits {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) : ℝ :=
  shannonEntropyRVBits (X 0) P +
    ∑ i ∈ Finset.univ.erase (0 : Fin N),
      condEntropyRVBits (X i) (coordBlock X (Finset.Iio i)) P

/-- Definitional unfolding of `idealTotalRateBoundBits`. -/
lemma idealTotalRateBoundBits_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    idealTotalRateBoundBits X P =
      shannonEntropyRVBits (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVBits (X i) (coordBlock X (Finset.Iio i)) P := by rfl

/-- Evaluation of `idealTotalRateBoundBits`. -/
@[simp, grind =] theorem idealTotalRateBoundBits_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    idealTotalRateBoundBits X P =
      shannonEntropyRVBits (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVBits (X i) (coordBlock X (Finset.Iio i)) P := by rfl

/-- Scaling relation between `idealTotalRateBoundBits` and `idealTotalRateBound`. -/
theorem idealTotalRateBoundBits_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    idealTotalRateBoundBits X P = (Real.log 2)⁻¹ * idealTotalRateBound X P := by
  simp only [idealTotalRateBoundBits_apply, idealTotalRateBound_apply, shannonEntropyRVBits_apply,
    condEntropyRVBits_apply, Finset.mul_sum, mul_add]

/-- Base-2 (bits/symbol) ideal sequential total rate lower bound for Slepian–Wolf admissible
bit-rate allocations. -/
theorem idealTotalRateBoundBits_le_totalRate {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (R : Fin N → ℝ)
    (hR : IsSlepianWolfAdmissible X P (Real.log 2 • R)) :
    idealTotalRateBoundBits X P ≤ totalRate R := by
  have h := idealTotalRateBound_le_totalRate X P hX (Real.log 2 • R) hR
  rw [totalRate_smul] at h
  rw [idealTotalRateBoundBits_eq, inv_mul_le_iff₀ (Real.log_pos one_lt_two)]
  exact h

/-- Any base-2 bit total rate `R_T ≥ idealTotalRateBoundBits X P` is achieved by a base-2
Slepian–Wolf admissible rate allocation. -/
theorem exists_isSlepianWolfAdmissible_bits_of_idealTotalRateBoundBits_le {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (R_T : ℝ)
    (hRT : idealTotalRateBoundBits X P ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) ∧ totalRate R = R_T := by
  refine exists_isSlepianWolfAdmissible_bits_of_subset_prefix_bound_le X P hX
    (fun i ↦ Finset.Iio i) (fun _ ↦ Finset.Subset.rfl) R_T ?_
  simpa [idealTotalRateBoundBits_apply] using hRT

/-! ### Dominant-face hyperplane and permuted corner points (Section IV, line 111) -/

private lemma measurable_cast_perm {N : ℕ} {α : Fin N → Type*} [∀ i, MeasurableSpace (α i)]
    {a b : Fin N} (h : a = b) : Measurable (cast (congrArg α h)) := by
  subst h
  exact measurable_id

private lemma cast_sub_apply_perm {N : ℕ} {α : Fin N → Type*} {S : Finset (Fin N)}
    (f : ∀ j : ↥S, α j.1) {a b : Fin N} (ha : a ∈ S) (hb : b ∈ S) (h : a = b) :
    cast (congrArg α h) (f ⟨a, ha⟩) = f ⟨b, hb⟩ := by
  subst h
  rfl

private lemma cast_comp_perm_apply {N : ℕ} {α : Fin N → Type*} (σ : Equiv.Perm (Fin N))
    {B : Finset (Fin N)} (g : ∀ r : ↥B, α (σ r.1)) {r₁ r₂ : Fin N} (hr₁ : r₁ ∈ B)
    (hr₂ : r₂ ∈ B) (h : σ r₁ = σ r₂) :
    cast (congrArg α h) (g ⟨r₁, hr₁⟩) = g ⟨r₂, hr₂⟩ := by
  have heq : r₁ = r₂ := σ.injective h
  subst heq
  rfl

private lemma cast_perm_pi_apply {N : ℕ} {α : Fin N → Type*} (σ : Equiv.Perm (Fin N))
    (g : ∀ k : Fin N, α (σ k)) {k₁ k₂ : Fin N} (h : σ k₁ = σ k₂) :
    cast (congrArg α h) (g k₁) = g k₂ := by
  have heq : k₁ = k₂ := σ.injective h
  subst heq
  rfl

private lemma cast_pi_apply_perm {N : ℕ} {α : Fin N → Type*} (f : ∀ i : Fin N, α i)
    {a b : Fin N} (h : a = b) : cast (congrArg α h) (f a) = f b := by
  subst h
  rfl

private def permImageEquiv {N : ℕ} (α : Fin N → Type*) [∀ i, MeasurableSpace (α i)]
    (σ : Equiv.Perm (Fin N)) (B : Finset (Fin N)) :
    (∀ j : ↥(B.image σ), α j.1) ≃ᵐ (∀ r : ↥B, α (σ r.1)) where
  toEquiv :=
    { toFun := fun f r ↦ f ⟨σ r.1, Finset.mem_image_of_mem σ r.2⟩
      invFun := fun g j ↦
        have hr : σ.symm j.1 ∈ B := by
          obtain ⟨r, hr, hrj⟩ := Finset.mem_image.mp j.2
          simpa [← hrj] using hr
        cast (congrArg α (σ.apply_symm_apply j.1)) (g ⟨σ.symm j.1, hr⟩)
      left_inv := fun f ↦ by
        ext ⟨j, hj⟩
        have hr : σ.symm j ∈ B := by
          obtain ⟨r, hr, hrj⟩ := Finset.mem_image.mp hj
          simpa [← hrj] using hr
        exact cast_sub_apply_perm f (Finset.mem_image_of_mem σ hr) hj (σ.apply_symm_apply j)
      right_inv := fun g ↦ by
        ext ⟨r, hr⟩
        have hr' : σ.symm (σ r) ∈ B := by simpa using hr
        exact cast_comp_perm_apply σ g hr' hr (σ.apply_symm_apply (σ r)) }
  measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun j ↦
    (measurable_cast_perm (σ.apply_symm_apply j.1)).comp (measurable_pi_apply _)

private def permUnivEquiv {N : ℕ} (α : Fin N → Type*) [∀ i, MeasurableSpace (α i)]
    (σ : Equiv.Perm (Fin N)) :
    (∀ i : Fin N, α i) ≃ᵐ (∀ k : Fin N, α (σ k)) where
  toEquiv :=
    { toFun := fun f k ↦ f (σ k)
      invFun := fun g i ↦ cast (congrArg α (σ.apply_symm_apply i)) (g (σ.symm i))
      left_inv := fun f ↦ by
        ext i
        exact cast_pi_apply_perm f (σ.apply_symm_apply i)
      right_inv := fun g ↦ by
        ext k
        exact cast_perm_pi_apply σ g (σ.apply_symm_apply (σ k)) }
  measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    (measurable_cast_perm (σ.apply_symm_apply i)).comp (measurable_pi_apply (σ.symm i))

private lemma permFilter_eq_image_Iio {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ σ.symm j < k) = (Finset.Iio k).image σ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
  constructor
  · intro h
    exact ⟨σ.symm j, h, σ.apply_symm_apply j⟩
  · rintro ⟨r, hr, rfl⟩
    simpa using hr

private lemma image_symm_perm_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) (A : Finset (Fin N)) :
    (A.image σ.symm).image σ = A := by
  ext j
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨j', hj', rfl⟩, rfl⟩
    simpa using hj'
  · intro hj
    exact ⟨σ.symm j, ⟨j, hj, rfl⟩, σ.apply_symm_apply j⟩

private lemma image_symm_compl_perm_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) (A : Finset (Fin N)) :
    (A.image σ.symm)ᶜ.image σ = Aᶜ := by
  ext j
  simp only [Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro ⟨r, hr, rfl⟩ hmem
    exact hr ⟨σ r, hmem, σ.symm_apply_apply r⟩
  · intro hj
    refine ⟨σ.symm j, fun ⟨j', hj', heq⟩ ↦ ?_, σ.apply_symm_apply j⟩
    have : j' = j := σ.symm.injective heq
    subst this
    exact hj hj'

/-- The dominant face (total-rate boundary hyperplane) of the Slepian–Wolf admissible rate
region, consisting of admissible allocations with `totalRate R = shannonEntropyRVReal X P`. -/
def slepianWolfDominantFace {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) : Set (Fin N → ℝ) :=
  {R | IsSlepianWolfAdmissible X P R ∧ totalRate R = shannonEntropyRVReal (fun ω i ↦ X i ω) P}

/-- Definitional unfolding of `slepianWolfDominantFace`. -/
lemma slepianWolfDominantFace_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    slepianWolfDominantFace X P =
      {R | IsSlepianWolfAdmissible X P R ∧
        totalRate R = shannonEntropyRVReal (fun ω i ↦ X i ω) P} := by rfl

/-- Membership characterization of `slepianWolfDominantFace`. -/
@[simp, grind =] theorem mem_slepianWolfDominantFace_iff {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (R : Fin N → ℝ) :
    R ∈ slepianWolfDominantFace X P ↔
      IsSlepianWolfAdmissible X P R ∧
        totalRate R = shannonEntropyRVReal (fun ω i ↦ X i ω) P := Iff.rfl

/-- Any convex combination of points on `slepianWolfDominantFace X P` lies on
`slepianWolfDominantFace X P`, preserving both Slepian–Wolf admissibility and minimal total rate. -/
theorem convex_slepianWolfDominantFace {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    Convex ℝ (slepianWolfDominantFace X P) := by
  intro R₁ hR₁ R₂ hR₂ a b ha hb hab
  rw [mem_slepianWolfDominantFace_iff] at hR₁ hR₂ ⊢
  refine ⟨?_, ?_⟩
  · have hmem : a • R₁ + b • R₂ ∈ slepianWolfRegion X P :=
      convex_slepianWolfRegion X P ((mem_slepianWolfRegion_iff X P R₁).mpr hR₁.1)
        ((mem_slepianWolfRegion_iff X P R₂).mpr hR₂.1) ha hb hab
    exact (mem_slepianWolfRegion_iff X P _).mp hmem
  · rw [totalRate_add, totalRate_smul, totalRate_smul, hR₁.2, hR₂.2, ← add_mul, hab, one_mul]

/-- Permuted sequential corner-point rate allocation
$R_i = H_{P,\mathbb{R}}(X_i \mid \{X_j : \sigma^{-1}(j) < \sigma^{-1}(i)\})$ associated with a
source ordering permutation `σ : Equiv.Perm (Fin N)`. -/
def idealCornerPointPerm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  condEntropyRVReal (X i)
    (coordBlock X (Finset.univ.filter fun j : Fin N ↦ σ.symm j < σ.symm i)) P

/-- Definitional unfolding of `idealCornerPointPerm`. -/
lemma idealCornerPointPerm_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    idealCornerPointPerm X P σ i =
      condEntropyRVReal (X i)
        (coordBlock X (Finset.univ.filter fun j : Fin N ↦ σ.symm j < σ.symm i)) P := by rfl

/-- Pointwise evaluation of `idealCornerPointPerm`. -/
@[simp, grind =] theorem idealCornerPointPerm_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    idealCornerPointPerm X P σ i =
      condEntropyRVReal (X i)
        (coordBlock X (Finset.univ.filter fun j : Fin N ↦ σ.symm j < σ.symm i)) P := by rfl

private lemma condEntropyRVReal_perm_Iio {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    (hX : ∀ i, AEMeasurable (X i) P) (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    condEntropyRVReal (X (σ k)) (coordBlock (fun r : Fin N ↦ X (σ r)) (Finset.Iio k)) P =
      idealCornerPointPerm X P σ (σ k) := by
  have hS : (Finset.univ.filter fun j : Fin N ↦ σ.symm j < σ.symm (σ k)) =
      (Finset.Iio k).image σ := by
    simpa using permFilter_eq_image_Iio σ k
  have hcomp : (permImageEquiv α σ (Finset.Iio k)) ∘ coordBlock X ((Finset.Iio k).image σ) =
      coordBlock (fun r : Fin N ↦ X (σ r)) (Finset.Iio k) := by
    funext ω ⟨r, hr⟩
    simp [permImageEquiv, coordBlock_apply]
  rw [idealCornerPointPerm_apply, condEntropyRVReal_coordBlock_congr X P (hX (σ k)) hX hS,
    ← hcomp]
  exact condEntropyRVReal_comp_equiv_right (permImageEquiv α σ (Finset.Iio k)) (hX (σ k))
    (aemeasurable_coordBlock hX ((Finset.Iio k).image σ))

/-- Every permuted sequential corner point `idealCornerPointPerm X P σ` is Slepian–Wolf
admissible. -/
theorem isSlepianWolfAdmissible_idealCornerPointPerm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (σ : Equiv.Perm (Fin N)) :
    IsSlepianWolfAdmissible X P (idealCornerPointPerm X P σ) := by
  let Y : ∀ k : Fin N, Ω → α (σ k) := fun k ↦ X (σ k)
  have hY : ∀ k, AEMeasurable (Y k) P := fun k ↦ hX (σ k)
  let R' : Fin N → ℝ := fun k ↦ idealCornerPointPerm X P σ (σ k)
  have hterm : ∀ k : Fin N, condEntropyRVReal (Y k) (coordBlock Y (Finset.Iio k)) P = R' k :=
    fun k ↦ condEntropyRVReal_perm_Iio X P hX σ k
  have hY_adm : IsSlepianWolfAdmissible Y P R' :=
    isSlepianWolfAdmissible_of_subset_prefix_le Y P hY (fun k ↦ Finset.Iio k)
      (fun _ ↦ Finset.Subset.rfl) R' fun k ↦ (hterm k).le
  rw [isSlepianWolfAdmissible_iff] at hY_adm ⊢
  intro A hA
  let B : Finset (Fin N) := A.image σ.symm
  have hB_ne : B.Nonempty := hA.image σ.symm
  have hAB : B.image σ = A := image_symm_perm_eq σ A
  have hAcBc : Bᶜ.image σ = Aᶜ := image_symm_compl_perm_eq σ A
  have hcompL : (permImageEquiv α σ B) ∘ coordBlock X (B.image σ) = coordBlock Y B := by
    funext ω ⟨r, hr⟩
    simp [permImageEquiv, coordBlock_apply, Y]
  have hcompR : (permImageEquiv α σ Bᶜ) ∘ coordBlock X (Bᶜ.image σ) = coordBlock Y Bᶜ := by
    funext ω ⟨r, hr⟩
    simp [permImageEquiv, coordBlock_apply, Y]
  have hce :
      condEntropyRVReal (coordBlock X (B.image σ)) (coordBlock X (Bᶜ.image σ)) P =
        condEntropyRVReal (coordBlock Y B) (coordBlock Y Bᶜ) P := by
    calc
      condEntropyRVReal (coordBlock X (B.image σ)) (coordBlock X (Bᶜ.image σ)) P
        = condEntropyRVReal ((permImageEquiv α σ B) ∘ coordBlock X (B.image σ))
            (coordBlock X (Bᶜ.image σ)) P :=
            (condEntropyRVReal_comp_equiv_left (permImageEquiv α σ B)
              (aemeasurable_coordBlock hX (B.image σ))
              (aemeasurable_coordBlock hX (Bᶜ.image σ))).symm
      _ = condEntropyRVReal (coordBlock Y B)
            ((permImageEquiv α σ Bᶜ) ∘ coordBlock X (Bᶜ.image σ)) P := by
            rw [hcompL]
            exact (condEntropyRVReal_comp_equiv_right (permImageEquiv α σ Bᶜ)
              (aemeasurable_coordBlock hY B)
              (aemeasurable_coordBlock hX (Bᶜ.image σ))).symm
      _ = condEntropyRVReal (coordBlock Y B) (coordBlock Y Bᶜ) P := by
            rw [hcompR]
  rw [hAB, hAcBc] at hce
  have hsum : ∑ k ∈ B, R' k = ∑ i ∈ A, idealCornerPointPerm X P σ i := by
    dsimp only [B, R']
    rw [Finset.sum_image fun a _ b _ hab ↦ σ.symm.injective hab]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hce, ← hsum]
  exact hY_adm B hB_ne

/-- Total rate of every permuted corner point `idealCornerPointPerm X P σ` equals the joint Shannon
entropy `shannonEntropyRVReal (fun ω i ↦ X i ω) P` (and hence `idealTotalRateBound X P`). -/
theorem totalRate_idealCornerPointPerm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (σ : Equiv.Perm (Fin N)) :
    totalRate (idealCornerPointPerm X P σ) = shannonEntropyRVReal (fun ω i ↦ X i ω) P := by
  let Y : ∀ k : Fin N, Ω → α (σ k) := fun k ↦ X (σ k)
  have hY : ∀ k, AEMeasurable (Y k) P := fun k ↦ hX (σ k)
  have hcomp_univ : (permUnivEquiv α σ) ∘ (fun ω i ↦ X i ω) = fun ω k ↦ Y k ω := rfl
  have hjoint : shannonEntropyRVReal (fun ω k ↦ Y k ω) P =
      shannonEntropyRVReal (fun ω i ↦ X i ω) P := by
    rw [← hcomp_univ]
    exact shannonEntropyRVReal_comp_equiv (permUnivEquiv α σ) (AEMeasurable.of_eval hX)
  have hterm : ∀ k : Fin N,
      condEntropyRVReal (Y k) (coordBlock Y (Finset.Iio k)) P =
        idealCornerPointPerm X P σ (σ k) :=
    fun k ↦ condEntropyRVReal_perm_Iio X P hX σ k
  rw [← hjoint, shannonEntropyRVReal_eq_add_sum_erase_zero Y P hY,
    ← condEntropyRVReal_coordBlock_Iio_zero Y P (hY 0), hterm 0]
  have hsum_erase :
      (∑ k ∈ Finset.univ.erase (0 : Fin N),
        condEntropyRVReal (Y k) (coordBlock Y (Finset.Iio k)) P) =
        ∑ k ∈ Finset.univ.erase (0 : Fin N), idealCornerPointPerm X P σ (σ k) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum_erase,
    Finset.add_sum_erase Finset.univ (fun k ↦ idealCornerPointPerm X P σ (σ k)) (Finset.mem_univ 0),
    totalRate_apply]
  exact (Equiv.sum_comp σ fun i ↦ idealCornerPointPerm X P σ i).symm

/-- Every permuted sequential corner point `idealCornerPointPerm X P σ` lies on the dominant face
`slepianWolfDominantFace X P`. -/
theorem idealCornerPointPerm_mem_slepianWolfDominantFace {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (σ : Equiv.Perm (Fin N)) :
    idealCornerPointPerm X P σ ∈ slepianWolfDominantFace X P :=
  ⟨isSlepianWolfAdmissible_idealCornerPointPerm X P hX σ,
    totalRate_idealCornerPointPerm X P hX σ⟩

/-! ### Markov chain total rate bound (Lemma 1) -/

/-- Markov-chain Slepian–Wolf total rate bound
$H_{P,\mathbb{R}}(X_0) + \sum_{i \ne 0} H_{P,\mathbb{R}}(X_i \mid X_{i-1})$. -/
def markovTotalRateBound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal (X 0) P +
    ∑ i ∈ Finset.univ.erase (0 : Fin N),
      condEntropyRVReal (X i)
        (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P

/-- Definitional unfolding of `markovTotalRateBound`. -/
lemma markovTotalRateBound_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    markovTotalRateBound X P =
      shannonEntropyRVReal (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVReal (X i)
            (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by rfl

/-- Evaluation of `markovTotalRateBound`. -/
@[simp, grind =] theorem markovTotalRateBound_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    markovTotalRateBound X P =
      shannonEntropyRVReal (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVReal (X i)
            (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by rfl

/-- Conditioning on full history `{j < i}` cannot exceed conditioning on the immediate predecessor
`i - 1`. -/
theorem condEntropyRVReal_Iio_le_pred {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) {i : Fin N} (hi : i ≠ 0) :
    condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P ≤
      condEntropyRVReal (X i)
        (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by
  let iPred : Fin N := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_zero N ▸ Fin.val_ne_of_ne hi)
  have hmem : iPred ∈ Finset.Iio i :=
    Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Nat.sub_lt hi_pos one_pos))
  have hle := condEntropyRVReal_coordBlock_mono_right (hX i) hX
    (Finset.singleton_subset_iff.mpr hmem)
  rwa [condEntropyRVReal_coordBlock_singleton X iPred (hX i) (hX iPred)] at hle

/-- Conditioning on full history cannot exceed conditioning on the immediate predecessor:
`idealTotalRateBound X P ≤ markovTotalRateBound X P` unconditionally. -/
theorem idealTotalRateBound_le_markovTotalRateBound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    idealTotalRateBound X P ≤ markovTotalRateBound X P := by
  rw [idealTotalRateBound_apply, markovTotalRateBound_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_)
  exact condEntropyRVReal_Iio_le_pred X P hX (Finset.ne_of_mem_erase hi)

/-- For a discrete Markov chain `IsDiscreteMarkovChain X P`, `markovTotalRateBound X P` equals
`idealTotalRateBound X P`. -/
theorem markovTotalRateBound_eq_idealTotalRateBound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (hMC : IsDiscreteMarkovChain X P) :
    markovTotalRateBound X P = idealTotalRateBound X P := by
  rw [← shannonEntropyRVReal_eq_idealTotalRateBound X P (fun i ↦ (hX i).aemeasurable),
    shannonEntropyRVReal_eq_of_isDiscreteMarkovChain_erase_zero hX hMC, markovTotalRateBound_apply]

/-- **Markov-chain Slepian–Wolf total rate lower bound**: for a discrete Markov chain `X`, every
Slepian–Wolf admissible rate allocation `R` satisfies `markovTotalRateBound X P ≤ totalRate R`. -/
theorem markovTotalRateBound_le_totalRate {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (hMC : IsDiscreteMarkovChain X P)
    (R : Fin N → ℝ) (hR : IsSlepianWolfAdmissible X P R) :
    markovTotalRateBound X P ≤ totalRate R := by
  rw [markovTotalRateBound_eq_idealTotalRateBound X P hX hMC]
  exact idealTotalRateBound_le_totalRate X P (fun i ↦ (hX i).aemeasurable) R hR

/-- First-order Markov corner-point rate allocation achieving `markovTotalRateBound X P`. -/
def markovCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (i : Fin N) : ℝ :=
  if i = 0 then shannonEntropyRVReal (X 0) P
  else condEntropyRVReal (X i)
    (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P

/-- Definitional unfolding of `markovCornerPoint`. -/
lemma markovCornerPoint_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (i : Fin N) :
    markovCornerPoint X P i =
      if i = 0 then shannonEntropyRVReal (X 0) P
      else condEntropyRVReal (X i)
        (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by rfl

/-- Pointwise evaluation of `markovCornerPoint`. -/
@[simp, grind =] theorem markovCornerPoint_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (i : Fin N) :
    markovCornerPoint X P i =
      if i = 0 then shannonEntropyRVReal (X 0) P
      else condEntropyRVReal (X i)
        (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by rfl

private def markovPrefixSubset (N : ℕ) [NeZero N] (i : Fin N) : Finset (Fin N) :=
  if i = 0 then ∅
  else {⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩}

private lemma markovPrefixSubset_def (N : ℕ) [NeZero N] (i : Fin N) :
    markovPrefixSubset N i =
      if i = 0 then (∅ : Finset (Fin N))
      else {⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩} := by rfl

private lemma markovPrefixSubset_zero (N : ℕ) [NeZero N] :
    markovPrefixSubset N 0 = ∅ := by
  rw [markovPrefixSubset_def, ite_eq_left_iff]
  intro h
  exact False.elim (h rfl)

private lemma markovPrefixSubset_ne_zero {N : ℕ} [NeZero N] {i : Fin N} (hi : i ≠ 0) :
    markovPrefixSubset N i =
      {⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩} := by
  rw [markovPrefixSubset_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h))]

private lemma markovPrefixSubset_subset_Iio (N : ℕ) [NeZero N] (i : Fin N) :
    markovPrefixSubset N i ⊆ Finset.Iio i := by
  rw [markovPrefixSubset_def]
  by_cases hi : i = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte, Finset.singleton_subset_iff, Finset.mem_Iio, Fin.lt_def]
    exact Nat.sub_lt (Nat.pos_of_ne_zero (Fin.val_zero N ▸ Fin.val_ne_of_ne hi)) one_pos

/-- Unconditional Slepian–Wolf admissibility of `markovCornerPoint X P`. -/
theorem isSlepianWolfAdmissible_markovCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    IsSlepianWolfAdmissible X P (markovCornerPoint X P) := by
  refine isSlepianWolfAdmissible_of_subset_prefix_le X P hX (markovPrefixSubset N)
    (markovPrefixSubset_subset_Iio N) (markovCornerPoint X P) fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    rw [markovPrefixSubset_zero, markovCornerPoint_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      condEntropyRVReal_coordBlock_empty X (hX 0)]
  · rw [markovPrefixSubset_ne_zero hi, markovCornerPoint_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h)),
      condEntropyRVReal_coordBlock_singleton X _ (hX i) (hX _)]

/-- Total rate of `markovCornerPoint X P` equals `markovTotalRateBound X P`. -/
theorem totalRate_markovCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    totalRate (markovCornerPoint X P) = markovTotalRateBound X P := by
  rw [totalRate_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N)),
    markovTotalRateBound_apply]
  have h0 : markovCornerPoint X P 0 = shannonEntropyRVReal (X 0) P := by
    simp [markovCornerPoint_apply]
  have hsum :
      (∑ i ∈ Finset.univ.erase (0 : Fin N), markovCornerPoint X P i) =
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVReal (X i)
            (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [markovCornerPoint_apply, Finset.ne_of_mem_erase hi]
  rw [h0, hsum]

/-- Unconditional achievability of any total rate `R_T ≥ markovTotalRateBound X P`. -/
theorem exists_isSlepianWolfAdmissible_of_markovTotalRateBound_le {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (R_T : ℝ)
    (hRT : markovTotalRateBound X P ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P R ∧ totalRate R = R_T := by
  refine exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le X P hX
    (markovPrefixSubset N) (markovPrefixSubset_subset_Iio N) R_T ?_
  have hsum :
      (∑ i ∈ Finset.univ.erase (0 : Fin N),
        condEntropyRVReal (X i) (coordBlock X (markovPrefixSubset N i)) P) =
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVReal (X i)
            (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [markovPrefixSubset_ne_zero (Finset.ne_of_mem_erase hi),
      condEntropyRVReal_coordBlock_singleton X _ (hX i) (hX _)]
  rw [hsum]
  simpa [markovTotalRateBound_apply] using hRT

/-- Base-2 (bits/symbol) Markov-chain total rate bound. -/
def markovTotalRateBoundBits {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) : ℝ :=
  shannonEntropyRVBits (X 0) P +
    ∑ i ∈ Finset.univ.erase (0 : Fin N),
      condEntropyRVBits (X i)
        (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P

/-- Definitional unfolding of `markovTotalRateBoundBits`. -/
lemma markovTotalRateBoundBits_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    markovTotalRateBoundBits X P =
      shannonEntropyRVBits (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVBits (X i)
            (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by rfl

/-- Evaluation of `markovTotalRateBoundBits`. -/
@[simp, grind =] theorem markovTotalRateBoundBits_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    markovTotalRateBoundBits X P =
      shannonEntropyRVBits (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVBits (X i)
            (X ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) P := by rfl

/-- Scaling relation between `markovTotalRateBoundBits` and `markovTotalRateBound`. -/
theorem markovTotalRateBoundBits_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    markovTotalRateBoundBits X P = (Real.log 2)⁻¹ * markovTotalRateBound X P := by
  simp only [markovTotalRateBoundBits_apply, markovTotalRateBound_apply, shannonEntropyRVBits_apply,
    condEntropyRVBits_apply, Finset.mul_sum, mul_add]

/-- Base-2 (bits/symbol) Markov-chain total rate lower bound for Slepian–Wolf admissible
bit-rate allocations. -/
theorem markovTotalRateBoundBits_le_totalRate {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (hMC : IsDiscreteMarkovChain X P)
    (R : Fin N → ℝ) (hR : IsSlepianWolfAdmissible X P (Real.log 2 • R)) :
    markovTotalRateBoundBits X P ≤ totalRate R := by
  have h := markovTotalRateBound_le_totalRate X P hX hMC (Real.log 2 • R) hR
  rw [totalRate_smul] at h
  rw [markovTotalRateBoundBits_eq, inv_mul_le_iff₀ (Real.log_pos one_lt_two)]
  exact h

/-- Unconditional achievability of any base-2 bit total rate `R_T ≥ markovTotalRateBoundBits X P`.
-/
theorem exists_isSlepianWolfAdmissible_bits_of_markovTotalRateBoundBits_le {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (R_T : ℝ)
    (hRT : markovTotalRateBoundBits X P ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) ∧ totalRate R = R_T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [markovTotalRateBoundBits_eq, inv_mul_le_iff₀ hlog2] at hRT
  obtain ⟨R', hR', htot'⟩ :=
    exists_isSlepianWolfAdmissible_of_markovTotalRateBound_le X P hX (Real.log 2 * R_T) hRT
  refine ⟨(Real.log 2)⁻¹ • R', ?_, ?_⟩
  · have hsmul : Real.log 2 • ((Real.log 2)⁻¹ • R') = R' := by
      ext i; simp [smul_eq_mul, mul_inv_cancel_left₀ hlog2.ne']
    rwa [hsmul]
  · rw [totalRate_smul, htot', inv_mul_cancel_left₀ hlog2.ne']

end Papers.arxiv_2104_09925

end
