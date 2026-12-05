module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Bai, Zhiyuan Yan, "A Novel Key
   Generation Scheme Using Quaternary PUF Responses and Wiretap Polar Coding", arXiv:2102.10433,
   https://arxiv.org/abs/2102.10433. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Matrix

import CslibFrontier.Probability.Divergence
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.InformationTheory.Hamming

/-!
# Core definitions for quaternary PUF key generation and wiretap polar coding

This module formalizes the mathematical objects from Sections III–IV and the Appendix of
Yonghong Bai and Zhiyuan Yan, *A Novel Key Generation Scheme Using Quaternary PUF Responses
and Wiretap Polar Coding* (`arXiv:2102.10433`):

- Quaternary PUF response extraction from one-frequencies (`extractQuaternary`, `main.tex:297-304`);
- Additive wiretap channel transition matrices, stochastic degradation under uniform PUF responses,
  and the maximum-entropy characterization of quaternary PUF responses (`main.tex:340-352, 445`);
- The symmetric channel weight function `channelErrorProb` and average coset error probability
  `cosetErrorProb` (`\Fc_{\mathcal{C}}(p_0)`, Eq. `(pc)`, `main.tex:541-543`);
- The wiretap polar coding key generation scheme `WiretapPolarCode`, its nested linear codes
  `codeC2 ≤ codeC1`, the joint secret-seed and wiretap-output distribution
  `jointSecretWiretapPMF`, and its secrecy leakage `secrecyLeakage` (`main.tex:379-384, 513-538`).

All definitions and results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building directly on `TauCeti.LinearCode`,
`Mathlib.InformationTheory.Hamming`, and `Cslib.Probability.PMF.{entropy,mutualInfo,pi}`.
-/

public section

namespace Papers.arxiv_2102_10433

open Finset Matrix TauCeti
open Cslib.Probability.PMF

/-! ### Quaternary PUF response extraction (Section III.A) -/

/-- Extraction of a quaternary PUF response in `Fin 4` from a cell's one-frequency `f` with
ordered thresholds `a < b < c` (`main.tex:297-303`). -/
noncomputable def extractQuaternary (a b c f : ℝ) : Fin 4 :=
  if f < a then 0 else if f < b then 1 else if f < c then 2 else 3

/-- On `[0, 1]` with `0 ≤ a < b < c ≤ 1`, response `0` occurs exactly on `[0, a)`. -/
theorem extractQuaternary_eq_zero_iff {a b c f : ℝ} (hf0 : 0 ≤ f) :
    extractQuaternary a b c f = 0 ↔ f ∈ Set.Ico 0 a := by
  unfold extractQuaternary
  split_ifs with h1 h2 h3
  · simp [Set.mem_Ico, hf0, h1]
  · simp [Set.mem_Ico, h1]
  · simp [Set.mem_Ico, h1]
  · simp [Set.mem_Ico, h1]

/-- On `[0, 1]` with `a < b < c`, response `1` occurs exactly on `[a, b)`. -/
theorem extractQuaternary_eq_one_iff {a b c f : ℝ} :
    extractQuaternary a b c f = 1 ↔ f ∈ Set.Ico a b := by
  unfold extractQuaternary
  split_ifs with h1 h2 h3
  · simp [Set.mem_Ico, not_le.mpr h1]
  · simp [Set.mem_Ico, le_of_not_gt h1, h2]
  · simp [Set.mem_Ico, h2]
  · simp [Set.mem_Ico, h2]

/-- On `[0, 1]` with `a < b < c`, response `2` occurs exactly on `[b, c)`. -/
theorem extractQuaternary_eq_two_iff {a b c f : ℝ} (hab : a ≤ b) :
    extractQuaternary a b c f = 2 ↔ f ∈ Set.Ico b c := by
  unfold extractQuaternary
  split_ifs with h1 h2 h3
  · simp [Set.mem_Ico, not_le.mpr (lt_of_lt_of_le h1 hab)]
  · simp [Set.mem_Ico, not_le.mpr h2]
  · simp [Set.mem_Ico, le_of_not_gt h2, h3]
  · simp [Set.mem_Ico, h3]

/-- On `[0, 1]` with `a ≤ b ≤ c`, response `3` occurs exactly on `[c, 1]` when `f ≤ 1`. -/
theorem extractQuaternary_eq_three_iff {a b c f : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hf1 : f ≤ 1) :
    extractQuaternary a b c f = 3 ↔ f ∈ Set.Icc c 1 := by
  unfold extractQuaternary
  split_ifs with h1 h2 h3
  · simp [Set.mem_Icc, not_le.mpr (lt_of_lt_of_le h1 (hab.trans hbc))]
  · simp [Set.mem_Icc, not_le.mpr (lt_of_lt_of_le h2 hbc)]
  · simp [Set.mem_Icc, not_le.mpr h3]
  · simp [Set.mem_Icc, le_of_not_gt h3, hf1]

/-- Choosing thresholds `a, b, c` as the quartiles `F a = 1/4`, `F b = 1/2`, `F c = 3/4` of a
cumulative distribution function `F` on `[0, 1]` yields equal interval masses `1/4`
(`main.tex:304`). -/
theorem uniform_probabilities_of_quartiles {F : ℝ → ℝ} {a b c : ℝ}
    (h0 : F 0 = 0) (h1 : F 1 = 1)
    (ha : F a = 1 / 4) (hb : F b = 1 / 2) (hc : F c = 3 / 4) :
    F a - F 0 = 1 / 4 ∧ F b - F a = 1 / 4 ∧ F c - F b = 1 / 4 ∧ F 1 - F c = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Wiretap channel transition matrix, degradation, and PUF entropy (Sections III.B & V) -/

/-- Additive-noise wiretap channel transition matrix `(W_w)_{j, k} = Pr(q = k - j)` over an
additive group `F` (`main.tex:343-350`; over `GF(4)` of characteristic 2, `k - j = k + j`). -/
noncomputable def wiretapTransitionMatrix {F : Type*} [AddCommGroup F] (p : PMF F) :
    Matrix F F ℝ :=
  Matrix.of fun j k ↦ (p (k - j)).toReal

/-- Entry formula for the additive-noise wiretap channel transition matrix. -/
theorem wiretapTransitionMatrix_apply {F : Type*} [AddCommGroup F] (p : PMF F) (j k : F) :
    wiretapTransitionMatrix p j k = (p (k - j)).toReal := by
  rfl

/-- Every entry of `wiretapTransitionMatrix p` is nonnegative. -/
theorem wiretapTransitionMatrix_nonneg {F : Type*} [AddCommGroup F] (p : PMF F) (j k : F) :
    0 ≤ wiretapTransitionMatrix p j k :=
  ENNReal.toReal_nonneg

/-- Each row of `wiretapTransitionMatrix p` sums to `1`. -/
theorem wiretapTransitionMatrix_row_sum {F : Type*} [AddCommGroup F] [Fintype F]
    (p : PMF F) (j : F) :
    ∑ k : F, wiretapTransitionMatrix p j k = 1 := by
  simp only [wiretapTransitionMatrix_apply]
  rw [Fintype.sum_equiv (Equiv.subRight j) (fun k ↦ (p (k - j)).toReal) (fun k ↦ (p k).toReal)
    (fun _ ↦ rfl)]
  exact sum_toReal p

/-- Each column of `wiretapTransitionMatrix p` sums to `1` (the matrix is doubly stochastic). -/
theorem wiretapTransitionMatrix_col_sum {F : Type*} [AddCommGroup F] [Fintype F]
    (p : PMF F) (k : F) :
    ∑ j : F, wiretapTransitionMatrix p j k = 1 := by
  simp only [wiretapTransitionMatrix_apply]
  rw [Fintype.sum_equiv (Equiv.subLeft k) (fun j ↦ (p (k - j)).toReal) (fun j ↦ (p j).toReal)
    (fun _ ↦ rfl)]
  exact sum_toReal p

/-- The completely noisy (uniform) channel transition matrix with every entry equal to `(|F|)⁻¹`. -/
noncomputable def uniformChannelMatrix (F : Type*) [Fintype F] : Matrix F F ℝ :=
  Matrix.of fun _ _ ↦ (Fintype.card F : ℝ)⁻¹

/-- When the additive PUF noise is uniform on `F`, the wiretap transition matrix is the completely
noisy uniform matrix (`main.tex:352`). -/
theorem wiretapTransitionMatrix_uniform {F : Type*} [AddCommGroup F] [Fintype F] [Nonempty F] :
    wiretapTransitionMatrix (uniformOfFintype F) = uniformChannelMatrix F := by
  ext j k
  simp [wiretapTransitionMatrix, uniformChannelMatrix, uniformOfFintype_apply]

/-- Stochastic degradation of the uniform wiretap channel with respect to any row-stochastic main
channel (`W_m * W_3 = W_w`, expressing `W_w(z | x) = ∑_y W_m(y | x) W_3(z | y)`). -/
theorem mul_uniformChannelMatrix_eq_wiretap {F : Type*} [AddCommGroup F] [Fintype F] [Nonempty F]
    (W_m : Matrix F F ℝ) (hrow : ∀ j, ∑ y, W_m j y = 1) :
    W_m * uniformChannelMatrix F = wiretapTransitionMatrix (uniformOfFintype F) := by
  rw [wiretapTransitionMatrix_uniform]
  ext j k
  simp only [Matrix.mul_apply, uniformChannelMatrix, Matrix.of_apply, ← Finset.sum_mul, hrow,
    one_mul]

/-- Stochastic degradation in matrix product order `W_3 * W_m = W_w` (`main.tex:352`) for any
column-stochastic (in particular, any doubly stochastic additive-noise) main channel `W_m`. -/
theorem uniformChannelMatrix_mul_eq_wiretap {F : Type*} [AddCommGroup F] [Fintype F] [Nonempty F]
    (W_m : Matrix F F ℝ) (hcol : ∀ k, ∑ y, W_m y k = 1) :
    uniformChannelMatrix F * W_m = wiretapTransitionMatrix (uniformOfFintype F) := by
  rw [wiretapTransitionMatrix_uniform]
  ext j k
  simp only [Matrix.mul_apply, uniformChannelMatrix, Matrix.of_apply, ← Finset.mul_sum, hcol,
    mul_one]

/-- The Shannon entropy of any quaternary PUF response distribution is at most `2` bits
(`main.tex:445`). -/
theorem quaternary_entropy_le_two {F : Type*} [Fintype F] (hF : Fintype.card F = 4)
    (p : PMF F) : entropy p ≤ 2 := by
  have h := entropy_le_log_card p
  rw [hF] at h
  have hlog : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    simp
  simpa [hlog] using h

/-- A quaternary PUF response achieves entropy `2` bits if and only if its distribution is
uniform (`p₀ = p₁ = p₂ = p₃ = 1/4`, `main.tex:445`). -/
theorem quaternary_entropy_eq_two_iff {F : Type*} [Fintype F] [Nonempty F]
    (hF : Fintype.card F = 4) (p : PMF F) : entropy p = 2 ↔ p = uniformOfFintype F := by
  let _ : MeasurableSpace F := ⊤
  have _ : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  have hlog : Real.logb 2 (Fintype.card F : ℝ) = 2 := by
    rw [hF]
    norm_cast
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    simp
  have hdiv := entropy_eq_logb_card_sub_klDiv p
  rw [hlog] at hdiv
  constructor
  · intro heq
    have hkl0 : (InformationTheory.klDiv p.toMeasure
        (uniformOfFintype F).toMeasure).toReal = 0 := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hq : (InformationTheory.klDiv p.toMeasure
          (uniformOfFintype F).toMeasure).toReal / Real.log 2 = 0 := by linarith
      exact (div_eq_zero_iff.mp hq).resolve_right hlog2.ne'
    have hne_top : InformationTheory.klDiv p.toMeasure
        (uniformOfFintype F).toMeasure ≠ ⊤ :=
      klDiv_toMeasure_ne_top_iff.mpr fun _ _ ↦ by simp [PMF.mem_support_iff]
    rw [ENNReal.toReal_eq_zero_iff] at hkl0
    exact PMF.toMeasure_injective
      (InformationTheory.klDiv_eq_zero_iff.mp (hkl0.resolve_right hne_top))
  · rintro rfl
    rw [entropy_uniform, hlog]

/-! ### Channel error probability and coset weight function `F_C(p₀)` (Appendix Eq. (pc)) -/

/-- The `q`-ary symmetric channel error probability of a noise vector `v : ι → F` with
no-error symbol probability `p₀`: `p₀^(N - w(v)) * ((1 - p₀) / (q - 1))^w(v)`.
When `|F| = 4`, this is `p₀^(N - w(v)) * ((1 - p₀) / 3)^w(v)`. -/
noncomputable def channelErrorProb (F : Type*) [Fintype F] [Zero F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (p₀ : ℝ) (v : ι → F) : ℝ :=
  p₀ ^ (Fintype.card ι - hammingNorm v) *
    ((1 - p₀) / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm v

/-- Formula expressing `channelErrorProb` as `p₀^(N - w(v)) * ((1 - p₀) / (q - 1))^w(v)`. -/
theorem channelErrorProb_eq_pow_mul {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F]
    [Fintype ι] (p₀ : ℝ) (v : ι → F) :
    channelErrorProb F p₀ v =
      p₀ ^ (Fintype.card ι - hammingNorm v) *
        ((1 - p₀) / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm v := by
  rfl

/-- For a quaternary alphabet (`|F| = 4`), `channelErrorProb` has denominator `3`. -/
theorem channelErrorProb_quaternary {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F]
    [Fintype ι] (hF : Fintype.card F = 4) (p₀ : ℝ) (v : ι → F) :
    channelErrorProb F p₀ v =
      p₀ ^ (Fintype.card ι - hammingNorm v) * ((1 - p₀) / 3) ^ hammingNorm v := by
  unfold channelErrorProb
  rw [hF]
  norm_num

/-- `channelErrorProb` is nonnegative for `p₀ ∈ [0, 1]` when `|F| ≥ 2`. -/
theorem channelErrorProb_nonneg {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F] [Nontrivial F]
    [Fintype ι] {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (v : ι → F) :
    0 ≤ channelErrorProb F p₀ v := by
  unfold channelErrorProb
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (1 : ℕ) < Fintype.card F := Fintype.one_lt_card
    have : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast this
    linarith
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (div_nonneg (sub_nonneg.mpr hp1) hq.le) _)

/-- At `v = 0`, `channelErrorProb F p₀ 0 = p₀^N`. -/
@[simp]
theorem channelErrorProb_zero {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F] [Fintype ι]
    (p₀ : ℝ) : channelErrorProb F p₀ (0 : ι → F) = p₀ ^ Fintype.card ι := by
  simp [channelErrorProb]

/-- Scaling by a nonzero field element preserves `channelErrorProb`. -/
theorem channelErrorProb_smul {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {a : F} (ha : a ≠ 0) (p₀ : ℝ) (v : ι → F) :
    channelErrorProb F p₀ (a • v) = channelErrorProb F p₀ v := by
  have hnorm : hammingNorm (a • v) = hammingNorm v := by
    simp only [hammingNorm]
    congr 1
    ext i
    simp [ha]
  simp only [channelErrorProb, hnorm]

/-- Negation preserves `channelErrorProb`. -/
@[simp]
theorem channelErrorProb_neg {F ι : Type*} [AddGroup F] [Fintype F] [DecidableEq F] [Fintype ι]
    (p₀ : ℝ) (v : ι → F) : channelErrorProb F p₀ (-v) = channelErrorProb F p₀ v := by
  simp [channelErrorProb, TauCeti.hammingNorm_neg]

/-- Product factorization of `channelErrorProb` across coordinates. -/
theorem channelErrorProb_eq_prod {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F] [Fintype ι]
    (p₀ : ℝ) (v : ι → F) :
    channelErrorProb F p₀ v =
      ∏ i : ι, if v i = 0 then p₀ else (1 - p₀) / ((Fintype.card F : ℝ) - 1) := by
  rw [TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm, channelErrorProb]

/-- The shifted coset `z - C = {z - c | c ∈ C}` of a linear code `C`. -/
def cosetShift {F ι : Type*} [Ring F] (z : ι → F) (C : LinearCode F ι) : Set (ι → F) :=
  (fun c ↦ z - c) '' (C : Set (ι → F))

/-- Membership characterization of `cosetShift z C`: `v ∈ z - C ↔ z - v ∈ C`. -/
theorem mem_cosetShift_iff {F ι : Type*} [Ring F] {z v : ι → F} {C : LinearCode F ι} :
    v ∈ cosetShift z C ↔ z - v ∈ C := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    simpa only [sub_sub_cancel] using SetLike.mem_coe.mp hc
  · intro h
    exact ⟨z - v, h, sub_sub_cancel z v⟩

/-- `0 - C = C` as sets. -/
@[simp]
theorem cosetShift_zero {F ι : Type*} [Ring F] (C : LinearCode F ι) :
    cosetShift 0 C = (C : Set (ι → F)) := by
  ext v
  simp only [mem_cosetShift_iff, zero_sub, SetLike.mem_coe, Submodule.neg_mem_iff]

/-- If `z ∈ C`, then `z - C = C`. -/
theorem cosetShift_of_mem {F ι : Type*} [Ring F] {z : ι → F} {C : LinearCode F ι} (hz : z ∈ C) :
    cosetShift z C = (C : Set (ι → F)) := by
  ext v
  simp only [mem_cosetShift_iff, SetLike.mem_coe]
  constructor
  · intro h
    have := C.sub_mem hz h
    simpa only [sub_sub_cancel] using this
  · intro hv
    exact C.sub_mem hz hv

/-- `z - C` coincides with the additive coset `z + C`. -/
theorem cosetShift_eq_add_image {F ι : Type*} [Ring F] (z : ι → F) (C : LinearCode F ι) :
    cosetShift z C = (fun c ↦ z + c) '' (C : Set (ι → F)) := by
  ext v
  simp only [mem_cosetShift_iff, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro h
    exact ⟨-(z - v), C.neg_mem h, by abel⟩
  · rintro ⟨c, hc, rfl⟩
    simpa only [sub_add_cancel_left, Submodule.neg_mem_iff] using hc

/-- Every shifted coset `z - C` has the same cardinality as `C`. -/
theorem natCard_cosetShift {F ι : Type*} [Ring F] (z : ι → F) (C : LinearCode F ι) :
    Nat.card (cosetShift z C) = Nat.card C := by
  have hinj : Function.Injective (fun c : ι → F ↦ z - c) := sub_right_injective
  exact Nat.card_image_of_injective hinj (C : Set (ι → F))

/-- The average channel error probability over a finite subset `S ⊆ F^ι`, corresponding to
`\Fc_S(p₀) = |S|⁻¹ ∑_{v ∈ S} p₀^(N - w(v)) ((1 - p₀) / (q - 1))^w(v)` (Eq. `(pc)`,
`main.tex:541-543`). -/
noncomputable def cosetErrorProb {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F] [Fintype ι]
    (S : Set (ι → F)) (p₀ : ℝ) : ℝ :=
  (Nat.card S : ℝ)⁻¹ * ∑ v ∈ S.toFinite.toFinset, channelErrorProb F p₀ v

/-- Sum formula for `cosetErrorProb` over a finite set `S`. -/
theorem cosetErrorProb_eq_inv_card_mul_sum {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F]
    [Fintype ι] (S : Set (ι → F)) (p₀ : ℝ) :
    cosetErrorProb S p₀ =
      (Nat.card S : ℝ)⁻¹ * ∑ v ∈ S.toFinite.toFinset, channelErrorProb F p₀ v := by
  rfl

/-- Explicit quaternary formula for `cosetErrorProb` when `|F| = 4` (Eq. `(pc)`,
`main.tex:541-543`). -/
theorem cosetErrorProb_quaternary {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F]
    [Fintype ι] (hF : Fintype.card F = 4) (S : Set (ι → F)) (p₀ : ℝ) :
    cosetErrorProb S p₀ =
      (Nat.card S : ℝ)⁻¹ * ∑ v ∈ S.toFinite.toFinset,
        p₀ ^ (Fintype.card ι - hammingNorm v) * ((1 - p₀) / 3) ^ hammingNorm v := by
  rw [cosetErrorProb_eq_inv_card_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ channelErrorProb_quaternary hF p₀ v

/-- Sum formula for `cosetErrorProb` on a shifted coset `z - C`. -/
theorem cosetErrorProb_cosetShift {F ι : Type*} [Ring F] [Fintype F] [DecidableEq F] [Fintype ι]
    (z : ι → F) (C : LinearCode F ι) (p₀ : ℝ) :
    cosetErrorProb (cosetShift z C) p₀ =
      (Nat.card C : ℝ)⁻¹ * ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset,
        channelErrorProb F p₀ (z - c) := by
  classical
  unfold cosetErrorProb
  rw [natCard_cosetShift]
  congr 1
  have himg : (cosetShift z C).toFinite.toFinset =
      (C : Set (ι → F)).toFinite.toFinset.image (fun c ↦ z - c) := by
    ext v
    simp [cosetShift]
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ sub_right_injective h)]

/-- `cosetErrorProb S p₀` is nonnegative for `p₀ ∈ [0, 1]` when `|F| ≥ 2`. -/
theorem cosetErrorProb_nonneg {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F] [Nontrivial F]
    [Fintype ι] (S : Set (ι → F)) {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) :
    0 ≤ cosetErrorProb S p₀ := by
  unfold cosetErrorProb
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun v _ ↦ channelErrorProb_nonneg hp0 hp1 v)

/-- For any finite subset containing `0` (such as a linear code `C`) and `p₀ ∈ (0, 1]`,
`cosetErrorProb S p₀` is strictly positive. -/
theorem cosetErrorProb_pos_of_zero_mem {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F]
    [Nontrivial F] [Fintype ι] {S : Set (ι → F)} (h0 : (0 : ι → F) ∈ S)
    {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ ≤ 1) :
    0 < cosetErrorProb S p₀ := by
  unfold cosetErrorProb
  have hcard : 0 < Nat.card S := by
    rw [Nat.card_pos_iff]
    exact ⟨⟨0, h0⟩, Set.toFinite S⟩
  have hsum : 0 < ∑ v ∈ S.toFinite.toFinset, channelErrorProb F p₀ v := by
    refine lt_of_lt_of_le (pow_pos hp0 (Fintype.card ι)) ?_
    rw [← channelErrorProb_zero (F := F) (ι := ι) p₀]
    exact Finset.single_le_sum (fun v _ ↦ channelErrorProb_nonneg hp0.le hp1 v)
      (Set.Finite.mem_toFinset _ |>.mpr h0)
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hcard)) hsum

/-- Scaling a shifted coset by a nonzero scalar preserves `cosetErrorProb`. -/
theorem cosetErrorProb_cosetShift_smul {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {a : F} (ha : a ≠ 0) (z : ι → F) (C : LinearCode F ι) (p₀ : ℝ) :
    cosetErrorProb (cosetShift (a • z) C) p₀ = cosetErrorProb (cosetShift z C) p₀ := by
  classical
  rw [cosetErrorProb_cosetShift, cosetErrorProb_cosetShift]
  congr 1
  have hbi : ∀ c ∈ (C : Set (ι → F)).toFinite.toFinset,
      a • c ∈ (C : Set (ι → F)).toFinite.toFinset := by
    intro c hc
    rw [Set.Finite.mem_toFinset] at hc ⊢
    exact C.smul_mem a hc
  have hsurj : ∀ d ∈ (C : Set (ι → F)).toFinite.toFinset,
      ∃ c ∈ (C : Set (ι → F)).toFinite.toFinset, a • c = d := by
    intro d hd
    rw [Set.Finite.mem_toFinset] at hd
    refine ⟨a⁻¹ • d, (Set.Finite.mem_toFinset _).mpr (C.smul_mem a⁻¹ hd), ?_⟩
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  symm
  refine Finset.sum_nbij (fun c ↦ a • c) hbi
    (fun c₁ _ c₂ _ h ↦ smul_right_injective (ι → F) ha h)
    (fun d hd ↦ by
      obtain ⟨c, hc, rfl⟩ := hsurj d hd
      exact ⟨c, hc, rfl⟩)
    (fun c _ ↦ ?_)
  rw [← smul_sub, channelErrorProb_smul ha]

/-! ### Wiretap polar coding key generation scheme (Sections III.B, IV, and Appendix) -/

/-- A wiretap polar coding scheme of blocklength `|ι|` over a finite field `F`
(`main.tex:272-285, 379-384`): an invertible `|ι| × |ι|` generator matrix `generator` (with
linearly independent rows) together with disjoint mask index set `maskIdx` (`\mathcal{R}`) and
secret-seed index set `secretIdx` (`\mathcal{S}`); the remaining coordinates
`(maskIdx ∪ secretIdx)ᶜ` are the frozen indices (`\mathcal{F}`). -/
@[ext]
structure WiretapPolarCode (F ι : Type*) [Field F] [Fintype ι] [DecidableEq ι] where
  /-- The `N × N` polar code generator matrix `G`. -/
  generator : Matrix ι ι F
  /-- Linear independence of the rows of `G` (invertibility of the polar transform). -/
  row_linearIndependent : LinearIndependent F generator.row
  /-- Index set `\mathcal{R}` of mask symbols (good for both Bob and Eve). -/
  maskIdx : Finset ι
  /-- Index set `\mathcal{S}` of secret seed symbols (good for Bob, bad for Eve). -/
  secretIdx : Finset ι
  /-- Disjointness of the mask and secret-seed coordinate sets. -/
  disjoint_mask_secret : Disjoint maskIdx secretIdx

namespace WiretapPolarCode

/-- Independent identically distributed wiretap channel noise vector `q : ι → F` with per-cell
distribution `p : PMF F`. -/
noncomputable def wiretapNoisePMF {F : Type*} [Finite F] (ι : Type*) [Fintype ι] (p : PMF F) :
    PMF (ι → F) :=
  Cslib.Probability.PMF.pi (fun _ : ι ↦ p)

/-- Mass of the i.i.d. wiretap channel noise vector `q : ι → F`. -/
theorem wiretapNoisePMF_apply {F : Type*} [Finite F] (ι : Type*) [Fintype ι] (p : PMF F)
    (v : ι → F) :
    wiretapNoisePMF ι p v = ∏ i : ι, p (v i) := by
  simp [wiretapNoisePMF]

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Index set `\mathcal{F}` of frozen symbols, complementary to `\mathcal{R} ∪ \mathcal{S}`. -/
def frozenIdx (W : WiretapPolarCode F ι) : Finset ι :=
  (W.maskIdx ∪ W.secretIdx)ᶜ

/-- Submatrix `G_{\mathcal{R}}` consisting of the mask-indexed rows of `G`. -/
def maskGenerator (W : WiretapPolarCode F ι) : Matrix W.maskIdx ι F :=
  W.generator.submatrix ((↑) : W.maskIdx → ι) id

/-- Submatrix `G_{\mathcal{S}}` consisting of the secret-indexed rows of `G`. -/
def secretGenerator (W : WiretapPolarCode F ι) : Matrix W.secretIdx ι F :=
  W.generator.submatrix ((↑) : W.secretIdx → ι) id

/-- Submatrix `G_{\mathcal{F}}` consisting of the frozen-indexed rows of `G`. -/
def frozenGenerator (W : WiretapPolarCode F ι) : Matrix W.frozenIdx ι F :=
  W.generator.submatrix ((↑) : W.frozenIdx → ι) id

/-- Combined generator matrix `[G_{\mathcal{R}}; G_{\mathcal{S}}]` for the outer code
`\mathcal{C}_1`. -/
def outerGenerator (W : WiretapPolarCode F ι) : Matrix (W.maskIdx ∪ W.secretIdx : Finset ι) ι F :=
  W.generator.submatrix ((↑) : (W.maskIdx ∪ W.secretIdx : Finset ι) → ι) id

/-- The inner `(N, r)` linear code `\mathcal{C}_2` generated by `G_{\mathcal{R}}`
(`main.tex:381-383`). -/
noncomputable def codeC2 (W : WiretapPolarCode F ι) : LinearCode F ι :=
  W.maskGenerator.generatedBy

/-- The outer `(N, r + s)` linear code `\mathcal{C}_1` generated by
`[G_{\mathcal{R}}; G_{\mathcal{S}}]` (`main.tex:381-383`). -/
noncomputable def codeC1 (W : WiretapPolarCode F ι) : LinearCode F ι :=
  W.outerGenerator.generatedBy

/-- The rows of `maskGenerator` are linearly independent. -/
theorem maskGenerator_row_linearIndependent (W : WiretapPolarCode F ι) :
    LinearIndependent F W.maskGenerator.row :=
  W.row_linearIndependent.comp ((↑) : W.maskIdx → ι) Subtype.val_injective

/-- The rows of `secretGenerator` are linearly independent. -/
theorem secretGenerator_row_linearIndependent (W : WiretapPolarCode F ι) :
    LinearIndependent F W.secretGenerator.row :=
  W.row_linearIndependent.comp ((↑) : W.secretIdx → ι) Subtype.val_injective

/-- The rows of `outerGenerator` are linearly independent. -/
theorem outerGenerator_row_linearIndependent (W : WiretapPolarCode F ι) :
    LinearIndependent F W.outerGenerator.row :=
  W.row_linearIndependent.comp ((↑) : (W.maskIdx ∪ W.secretIdx : Finset ι) → ι)
    Subtype.val_injective

/-- The inner code `\mathcal{C}_2` is contained in the outer code `\mathcal{C}_1`
(`main.tex:383`). -/
theorem codeC2_le_codeC1 (W : WiretapPolarCode F ι) : W.codeC2 ≤ W.codeC1 := by
  rw [codeC2, Matrix.generatedBy_le_iff]
  intro i
  change W.generator.row i.1 ∈ W.outerGenerator.generatedBy
  have hi : i.1 ∈ W.maskIdx ∪ W.secretIdx := Finset.mem_union_left _ i.2
  exact W.outerGenerator.row_mem_generatedBy ⟨i.1, hi⟩

/-- Dimension of `\mathcal{C}_2` equals `r = |\mathcal{R}|`. -/
theorem finrank_codeC2 (W : WiretapPolarCode F ι) :
    Module.finrank F W.codeC2 = W.maskIdx.card := by
  rw [codeC2]
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy W.maskGenerator) W.maskGenerator_row_linearIndependent
  simpa only [Fintype.card_coe] using h.symm

/-- Dimension of `\mathcal{C}_1` equals `r + s = |\mathcal{R}| + |\mathcal{S}|`. -/
theorem finrank_codeC1 (W : WiretapPolarCode F ι) :
    Module.finrank F W.codeC1 = W.maskIdx.card + W.secretIdx.card := by
  rw [codeC1]
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy W.outerGenerator) W.outerGenerator_row_linearIndependent
  rw [Fintype.card_coe, Finset.card_union_of_disjoint W.disjoint_mask_secret] at h
  exact h.symm

/-- Cardinality of `\mathcal{C}_2` equals `|F|^r`. -/
theorem natCard_codeC2 [Fintype F] (W : WiretapPolarCode F ι) :
    Nat.card W.codeC2 = Fintype.card F ^ W.maskIdx.card := by
  rw [codeC2]
  have e := (Matrix.isGeneratorMatrix_generatedBy W.maskGenerator).encodingEquiv
    W.maskGenerator_row_linearIndependent
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]

/-- Cardinality of `\mathcal{C}_1` equals `|F|^(r + s)`. -/
theorem natCard_codeC1 [Fintype F] (W : WiretapPolarCode F ι) :
    Nat.card W.codeC1 = Fintype.card F ^ (W.maskIdx.card + W.secretIdx.card) := by
  rw [codeC1]
  have e := (Matrix.isGeneratorMatrix_generatedBy W.outerGenerator).encodingEquiv
    W.outerGenerator_row_linearIndependent
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
    Finset.card_union_of_disjoint W.disjoint_mask_secret]

/-- Encoding a secret seed `s : W.secretIdx → F` and mask `m : W.maskIdx → F` (with zero frozen
symbols) into a codeword `x = m G_{\mathcal{R}} + s G_{\mathcal{S}}` (`main.tex:284, 523-527`). -/
def encode (W : WiretapPolarCode F ι) (s : W.secretIdx → F) (m : W.maskIdx → F) : ι → F :=
  m ᵥ* W.maskGenerator + s ᵥ* W.secretGenerator

/-- Encoding with an explicit fixed frozen vector `f : W.frozenIdx → F`. -/
def encodeWithFrozen (W : WiretapPolarCode F ι) (f : W.frozenIdx → F)
    (s : W.secretIdx → F) (m : W.maskIdx → F) : ι → F :=
  W.encode s m + f ᵥ* W.frozenGenerator

/-- `encode` is a linear equivalence from `(secretIdx → F) × (maskIdx → F)` onto `codeC1`. -/
theorem encode_bijective_codeC1 (W : WiretapPolarCode F ι) :
    Function.Bijective (fun sm : (W.secretIdx → F) × (W.maskIdx → F) ↦
      (⟨W.encode sm.1 sm.2, by
        have hm : sm.2 ᵥ* W.maskGenerator ∈ W.codeC1 :=
          W.codeC2_le_codeC1 (Matrix.mem_generatedBy_iff.mpr ⟨sm.2, rfl⟩)
        have hs : sm.1 ᵥ* W.secretGenerator ∈ W.codeC1 := by
          rw [codeC1, Matrix.generatedBy_eq_span_rows]
          have hsub : W.secretGenerator.generatedBy ≤
              Submodule.span F (Set.range W.outerGenerator.row) := by
            rw [Matrix.generatedBy_le_iff]
            intro i
            have hi : i.1 ∈ W.maskIdx ∪ W.secretIdx := Finset.mem_union_right _ i.2
            exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
          exact hsub (Matrix.mem_generatedBy_iff.mpr ⟨sm.1, rfl⟩)
        exact W.codeC1.add_mem hm hs⟩ : W.codeC1)) := by
  let eIdx : W.maskIdx ⊕ W.secretIdx ≃ (W.maskIdx ∪ W.secretIdx : Finset ι) :=
    (Equiv.Finset.union W.maskIdx W.secretIdx W.disjoint_mask_secret)
  let enc := (Matrix.isGeneratorMatrix_generatedBy W.outerGenerator).encodingEquiv
    W.outerGenerator_row_linearIndependent
  let eProd : (W.secretIdx → F) × (W.maskIdx → F) ≃
      ((W.maskIdx ∪ W.secretIdx : Finset ι) → F) :=
    (Equiv.prodComm _ _).trans <|
      (Equiv.sumArrowEquivProdArrow _ _ F).symm.trans (Equiv.arrowCongr eIdx (Equiv.refl F))
  have hcomp : (fun sm : (W.secretIdx → F) × (W.maskIdx → F) ↦
      (⟨W.encode sm.1 sm.2, by
        have hm : sm.2 ᵥ* W.maskGenerator ∈ W.codeC1 :=
          W.codeC2_le_codeC1 (Matrix.mem_generatedBy_iff.mpr ⟨sm.2, rfl⟩)
        have hs : sm.1 ᵥ* W.secretGenerator ∈ W.codeC1 := by
          rw [codeC1, Matrix.generatedBy_eq_span_rows]
          have hsub : W.secretGenerator.generatedBy ≤
              Submodule.span F (Set.range W.outerGenerator.row) := by
            rw [Matrix.generatedBy_le_iff]
            intro i
            have hi : i.1 ∈ W.maskIdx ∪ W.secretIdx := Finset.mem_union_right _ i.2
            exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
          exact hsub (Matrix.mem_generatedBy_iff.mpr ⟨sm.1, rfl⟩)
        exact W.codeC1.add_mem hm hs⟩ : W.codeC1)) = enc ∘ eProd := by
    funext ⟨s, m⟩
    apply Subtype.ext
    change W.encode s m = (enc (eProd (s, m)) : ι → F)
    rw [LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply]
    ext j
    simp only [encode, Pi.add_apply, Matrix.vecMul, dotProduct, maskGenerator, secretGenerator,
      outerGenerator, Matrix.submatrix_apply, id_eq]
    symm
    rw [← Equiv.sum_comp eIdx, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [eProd, eIdx, Equiv.arrowCongr]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [eProd, eIdx, Equiv.arrowCongr]
  rw [hcomp]
  exact enc.bijective.comp eProd.bijective

/-- Conditional distribution of the wiretap channel output `z = x + q` given secret seed `s`,
where the mask `m` is drawn uniformly at random from `F^r` and `q` is i.i.d. noise from `p`. -/
noncomputable def wiretapGivenSecretPMF [Fintype F] (W : WiretapPolarCode F ι) (p : PMF F)
    (s : W.secretIdx → F) : PMF (ι → F) :=
  (uniformOfFintype (W.maskIdx → F)).bind fun m ↦
    (wiretapNoisePMF ι p).map fun q ↦ W.encode s m + q

/-- Joint distribution of `(s, z)` where the secret seed `s` is uniform on `F^s` and `z` is
generated through the wiretap polar coding scheme with per-cell PUF distribution `p`
(`main.tex:513-538`). -/
noncomputable def jointSecretWiretapPMF [Fintype F] (W : WiretapPolarCode F ι) (p : PMF F) :
    PMF ((W.secretIdx → F) × (ι → F)) :=
  (uniformOfFintype (W.secretIdx → F)).bind fun s ↦
    (W.wiretapGivenSecretPMF p s).map (s, ·)

/-- Joint distribution of `(s, z)` with an arbitrary fixed frozen vector `f : W.frozenIdx → F`. -/
noncomputable def jointSecretWiretapPMFWithFrozen [Fintype F] (W : WiretapPolarCode F ι)
    (f : W.frozenIdx → F) (p : PMF F) : PMF ((W.secretIdx → F) × (ι → F)) :=
  (uniformOfFintype (W.secretIdx → F)).bind fun s ↦
    ((uniformOfFintype (W.maskIdx → F)).bind fun m ↦
      (wiretapNoisePMF ι p).map fun q ↦ W.encodeWithFrozen f s m + q).map (s, ·)

/-- Secrecy leakage `SL = I(s; z)` (in bits) of the wiretap polar coding key generation scheme
(`main.tex:516`). -/
noncomputable def secrecyLeakage [Fintype F] (W : WiretapPolarCode F ι) (p : PMF F) : ℝ :=
  mutualInfo (W.jointSecretWiretapPMF p)

/-- Secrecy leakage `SL = I(s; z)` with an explicit fixed frozen vector `f`. -/
noncomputable def secrecyLeakageWithFrozen [Fintype F] (W : WiretapPolarCode F ι)
    (f : W.frozenIdx → F) (p : PMF F) : ℝ :=
  mutualInfo (W.jointSecretWiretapPMFWithFrozen f p)

/-- Entry formula for `maskGenerator`. -/
theorem maskGenerator_apply (W : WiretapPolarCode F ι) (i : W.maskIdx) (j : ι) :
    W.maskGenerator i j = W.generator i.1 j := by
  rfl

/-- Entry formula for `secretGenerator`. -/
theorem secretGenerator_apply (W : WiretapPolarCode F ι) (i : W.secretIdx) (j : ι) :
    W.secretGenerator i j = W.generator i.1 j := by
  rfl

/-- Entry formula for `frozenGenerator`. -/
theorem frozenGenerator_apply (W : WiretapPolarCode F ι) (i : W.frozenIdx) (j : ι) :
    W.frozenGenerator i j = W.generator i.1 j := by
  rfl

/-- Entry formula for `outerGenerator`. -/
theorem outerGenerator_apply (W : WiretapPolarCode F ι)
    (i : (W.maskIdx ∪ W.secretIdx : Finset ι)) (j : ι) :
    W.outerGenerator i j = W.generator i.1 j := by
  rfl

/-- `frozenIdx` is the complement of `maskIdx ∪ secretIdx`. -/
theorem frozenIdx_eq (W : WiretapPolarCode F ι) :
    W.frozenIdx = (W.maskIdx ∪ W.secretIdx)ᶜ := by
  rfl

/-- `codeC2` is generated by `maskGenerator`. -/
theorem codeC2_eq_generatedBy (W : WiretapPolarCode F ι) :
    W.codeC2 = W.maskGenerator.generatedBy := by
  rfl

/-- `codeC1` is generated by `outerGenerator`. -/
theorem codeC1_eq_generatedBy (W : WiretapPolarCode F ι) :
    W.codeC1 = W.outerGenerator.generatedBy := by
  rfl

/-- Adding a frozen coordinate `i ∈ W.frozenIdx` to the mask index set increases the mask length
by one while keeping the generator matrix and secret-seed index set unchanged (`main.tex:392`). -/
def addMaskIndex (W : WiretapPolarCode F ι) {i : ι} (hi : i ∈ W.frozenIdx) :
    WiretapPolarCode F ι where
  generator := W.generator
  row_linearIndependent := W.row_linearIndependent
  maskIdx := insert i W.maskIdx
  secretIdx := W.secretIdx
  disjoint_mask_secret := by
    rw [Finset.disjoint_insert_left]
    have hnot : i ∉ W.maskIdx ∪ W.secretIdx := by
      simpa only [frozenIdx, Finset.mem_compl] using hi
    exact ⟨fun hs ↦ hnot (Finset.mem_union_right _ hs), W.disjoint_mask_secret⟩

/-- Any frozen row of `G` lies outside `\mathcal{C}_2`. -/
theorem row_notMem_codeC2_of_mem_frozenIdx (W : WiretapPolarCode F ι) {i : ι}
    (hi : i ∈ W.frozenIdx) : W.generator.row i ∉ W.codeC2 := by
  intro hmem
  rw [codeC2, Matrix.generatedBy_eq_span_rows] at hmem
  have hnot_mask : i ∉ W.maskIdx := by
    have hnot : i ∉ W.maskIdx ∪ W.secretIdx := by
      simpa only [frozenIdx, Finset.mem_compl] using hi
    exact fun hm ↦ hnot (Finset.mem_union_left _ hm)
  have hsub : Set.range W.maskGenerator.row ⊆ W.generator.row '' ({i}ᶜ : Set ι) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨j.1, fun hji ↦ hnot_mask (hji ▸ j.2), rfl⟩
  have hmem' : W.generator.row i ∈ Submodule.span F (W.generator.row '' ({i}ᶜ : Set ι)) :=
    Submodule.span_mono hsub hmem
  have hnot_mem := (linearIndependent_iff_notMem_span.mp W.row_linearIndependent) i
  have hcompl : ({i}ᶜ : Set ι) = Set.univ \ {i} := by ext x; simp
  rw [hcompl] at hmem'
  exact hnot_mem hmem'

/-- Adding a frozen index `i` to the mask set enlarges `\mathcal{C}_2` to
`\mathcal{C}_2 ⊔ span {G.row i}` (`main.tex:392`). -/
theorem codeC2_addMaskIndex (W : WiretapPolarCode F ι) {i : ι} (hi : i ∈ W.frozenIdx) :
    (W.addMaskIndex hi).codeC2 = W.codeC2 ⊔ Submodule.span F {W.generator.row i} := by
  rw [codeC2, codeC2, Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows,
    ← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, hj⟩, rfl⟩
    change j ∈ insert i W.maskIdx at hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact Or.inr rfl
    · exact Or.inl ⟨⟨j, hj'⟩, rfl⟩
  · rintro (⟨⟨j, hj⟩, rfl⟩ | rfl)
    · exact ⟨⟨j, Finset.mem_insert_of_mem hj⟩, rfl⟩
    · exact ⟨⟨i, Finset.mem_insert_self i _⟩, rfl⟩

/-- Encoding equation `W.encode s m = m G_{\mathcal{R}} + s G_{\mathcal{S}}`. -/
theorem encode_eq (W : WiretapPolarCode F ι) (s : W.secretIdx → F) (m : W.maskIdx → F) :
    W.encode s m = m ᵥ* W.maskGenerator + s ᵥ* W.secretGenerator := by
  rfl

/-- Expanding `wiretapGivenSecretPMF` as a bind over uniform masks and mapped i.i.d. noise. -/
theorem wiretapGivenSecretPMF_eq_bind [Fintype F] (W : WiretapPolarCode F ι) (p : PMF F)
    (s : W.secretIdx → F) :
    W.wiretapGivenSecretPMF p s =
      (uniformOfFintype (W.maskIdx → F)).bind fun m ↦
        (wiretapNoisePMF ι p).map fun q ↦ W.encode s m + q := by
  rfl

/-- Shifting the secret seed `s` translates `wiretapGivenSecretPMF p 0` by `s G_{\mathcal{S}}`. -/
theorem wiretapGivenSecretPMF_eq_map_zero [Fintype F] (W : WiretapPolarCode F ι) (p : PMF F)
    (s : W.secretIdx → F) :
    W.wiretapGivenSecretPMF p s =
      (W.wiretapGivenSecretPMF p 0).map (· + s ᵥ* W.secretGenerator) := by
  simp only [wiretapGivenSecretPMF, encode, Matrix.zero_vecMul, add_zero, PMF.map_bind,
    PMF.map_comp, Function.comp_def]
  exact congrArg (uniformOfFintype (W.maskIdx → F)).bind <|
    funext fun m ↦ congrArg (fun f ↦ (wiretapNoisePMF ι p).map f) <| funext fun q ↦ by abel

/-- Expanding `jointSecretWiretapPMF` as a bind over uniform secret seeds. -/
theorem jointSecretWiretapPMF_eq_bind [Fintype F] (W : WiretapPolarCode F ι) (p : PMF F) :
    W.jointSecretWiretapPMF p =
      (uniformOfFintype (W.secretIdx → F)).bind fun s ↦
        (W.wiretapGivenSecretPMF p s).map (s, ·) := by
  rfl

/-- The wiretap-output marginal `z` of `jointSecretWiretapPMF` is obtained by drawing `(s, m)`
uniformly and adding i.i.d. channel noise `q`. -/
theorem jointSecretWiretapPMF_map_snd [Fintype F] (W : WiretapPolarCode F ι) (p : PMF F) :
    (W.jointSecretWiretapPMF p).map Prod.snd =
      (uniformOfFintype ((W.secretIdx → F) × (W.maskIdx → F))).bind fun sm ↦
        (wiretapNoisePMF ι p).map fun q ↦ W.encode sm.1 sm.2 + q := by
  rw [jointSecretWiretapPMF, PMF.map_bind, ← uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg (uniformOfFintype (W.secretIdx → F)).bind (funext fun s ↦ ?_)
  simp only [wiretapGivenSecretPMF, PMF.map_comp, Function.comp_def, PMF.bind_map]
  exact PMF.map_id _

/-- Secrecy leakage equals `H(z) - H(z | s)` (Eq. `(IL)`, `main.tex:516`). -/
theorem secrecyLeakage_eq_entropy_sub [Fintype F] (W : WiretapPolarCode F ι) (p : PMF F) :
    W.secrecyLeakage p =
      entropy ((W.jointSecretWiretapPMF p).map Prod.snd) -
        conditionalEntropy (W.jointSecretWiretapPMF p) :=
  mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (W.jointSecretWiretapPMF p)

/-- Secrecy leakage is nonnegative (`I(s; z) ≥ 0`). -/
theorem secrecyLeakage_nonneg [Fintype F] (W : WiretapPolarCode F ι) (p : PMF F) :
    0 ≤ W.secrecyLeakage p :=
  mutualInfo_nonneg (W.jointSecretWiretapPMF p)

/-- Fixing an arbitrary constant frozen vector `f` leaves the secrecy leakage invariant. -/
theorem secrecyLeakageWithFrozen_eq [Fintype F] (W : WiretapPolarCode F ι)
    (f : W.frozenIdx → F) (p : PMF F) :
    W.secrecyLeakageWithFrozen f p = W.secrecyLeakage p := by
  unfold secrecyLeakageWithFrozen secrecyLeakage
  have hlaw : W.jointSecretWiretapPMFWithFrozen f p =
      (W.jointSecretWiretapPMF p).map fun sz ↦ (sz.1, sz.2 + f ᵥ* W.frozenGenerator) := by
    simp only [jointSecretWiretapPMFWithFrozen, jointSecretWiretapPMF, wiretapGivenSecretPMF,
      encodeWithFrozen, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1 with s
    congr 1 with m
    congr 1 with q
    simp [add_comm, add_left_comm]
  rw [hlaw]
  have hcongr := mutualInfo_map_congr (W.jointSecretWiretapPMF p) Prod.fst
    (T := Prod.snd) (T' := fun sz ↦ sz.2 + f ᵥ* W.frozenGenerator)
    (e := (· + f ᵥ* W.frozenGenerator)) (add_left_injective _) (fun _ _ ↦ rfl)
  have hid : (fun ω : (W.secretIdx → F) × (ι → F) ↦ (ω.1, ω.2)) = id :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [hid, PMF.map_id] at hcongr
  exact hcongr

end WiretapPolarCode

end Papers.arxiv_2102_10433
