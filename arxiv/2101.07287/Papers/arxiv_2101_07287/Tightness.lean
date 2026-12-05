module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahia Shabara, C. Emre Koksal, Eylem Ekici,
   "How Long to Estimate Sparse MIMO Channels", arXiv:2101.07287 (v1),
   https://arxiv.org/abs/2101.07287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07287.SystemModel
public import PaperLib.InformationTheory.Coding.BinaryBCH
public import PaperLib.InformationTheory.Coding.PrimitiveBCH
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Tightness of the Sparse MIMO Measurement Bound via Binary Syndrome Source Coding

This module formalizes Section IV-B (`text/lowerBound.tex:245-342`), Appendix B
(`text/Appendix_V.tex:1-32`), Appendix C (`text/Appendix_III.tex:1-29`), and Appendix D
(`text/spark_kron.tex:1-45`) of Yahia Shabara, C. Emre Koksal, and Eylem Ekici,
*"How Long to Estimate Sparse MIMO Channels"*, `arXiv:2101.07287v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_07287.lemma_spark_kronecker`: spark lower bound for Kronecker products,
  proving `min(spark A, spark B) > k → spark(A ⊗ₖ B) > k` by fiber grouping.
- `Papers.arxiv_2101_07287.IsBinarySyndromeEncoder`,
  `Papers.arxiv_2101_07287.binaryLiftMatrix`,
  `Papers.arxiv_2101_07287.exists_mimo_precoder_combiner_hasRIP_of_syndromePair`: binary
  syndrome-source-coding MIMO precoder and combiner realization achieving `IsSymmetricRIP (2 * k)`
  and `HasRIP (2 * k)`.
- `Papers.arxiv_2101_07287.upsilonBound`,
  `Papers.arxiv_2101_07287.syndromeLowerBound`,
  `Papers.arxiv_2101_07287.syndromeLowerBound_le_mul`: binary Hamming-ball volumetric lower
  bound `syndromeLowerBound n_t n_r k ≤ m_t * m_r` using `TauCeti.hammingBallVolume`.
- `Papers.arxiv_2101_07287.div_pow_le_choose_and_choose_le_mul_exp_div_pow`,
  `Papers.arxiv_2101_07287.upsilonBound_explicit_bounds`,
  `Papers.arxiv_2101_07287.lemma_bsc_lb`: binomial sandwich bounds and asymptotic `Θ`-scaling of
  `syndromeLowerBound`.
- `Papers.arxiv_2101_07287.example_bch_syndrome_properties`,
  `Papers.arxiv_2101_07287.bchSyndromeMeasurements`,
  `Papers.arxiv_2101_07287.lemma_measurement_upperbound`: primitive and shortened binary BCH
  syndrome constructions and asymptotic `O(k² log(n_t / k) log(n_r / k))` measurement upper bound.
- `Papers.arxiv_2101_07287.syndromeAchievableSet`,
  `Papers.arxiv_2101_07287.optSyndromeMeasurements`,
  `Papers.arxiv_2101_07287.thm_optimum_solutions_theta`,
  `Papers.arxiv_2101_07287.exists_tight_mimo_syndrome_solution`: tightness of optimum binary
  syndrome-source-coding solutions at `Θ(k² log(n_t / k) log(n_r / k))` and explicit non-vacuity
  realization.

## Source correspondence

- `text/spark_kron.tex:1-45` (``, Appendix D, Lemma 9):
  `lemma_spark_kronecker`.
- `text/lowerBound.tex:251-270` (``): `IsBinarySyndromeEncoder`,
  `isBinarySyndromeEncoder_iff_lt_spark`, `binaryLiftMatrix`,
  `lt_spark_kronecker_binaryLiftMatrix`, `exists_mimo_precoder_combiner_hasRIP_of_syndromePair`,
  `upsilonBound`, `syndromeLowerBound`, `ncard_setOf_hammingNorm_le`,
  `upsilonBound_le_of_isBinarySyndromeEncoder`, `syndromeLowerBound_le_mul`.
- `text/lowerBound.tex:273-290` & `text/Appendix_V.tex:1-32` (``,
  ``, ``, Appendix B, Lemma 6):
  `choose_lt_choose_of_lt_half`, `hammingBallVolume_two_le_succ_mul_choose`,
  `div_pow_le_choose_and_choose_le_mul_exp_div_pow`, `upsilonBound_explicit_bounds`,
  `lemma_bsc_lb`.
- `text/lowerBound.tex:293-313` & `text/Appendix_III.tex:1-29`
  (``, Example 1 & Appendix C, Lemma 7):
  `example_bch_syndrome_properties`, `bchSyndromeMeasurements`,
  `isBinarySyndromeEncoder_shortenedBCHMatrix`, `log_le_one_add_inv_mul_log_div`,
  `lemma_measurement_upperbound`.
- `text/lowerBound.tex:315-342` (Theorem 8): `syndromeAchievableSet`, `optSyndromeMeasurements`,
  `optSyndromeMeasurements_mem`, `syndromeLowerBound_le_optSyndromeMeasurements`,
  `optSyndromeMeasurements_le_bchSyndromeMeasurements`, `thm_optimum_solutions_theta`,
  `exists_tight_mimo_syndrome_solution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_07287

open Finset Filter Matrix
open scoped Asymptotics Kronecker Matrix

/-! ### Appendix D: Spark of Kronecker Products -/

/-- If `min(spark A, spark B) > k` over a field `𝕜`, then the Kronecker product `A ⊗ₖ B` satisfies
`spark(A ⊗ₖ B) > k`, proved by grouping columns along first-factor fibers `r_i = B x_{i, ·}`. -/
theorem lemma_spark_kronecker {𝕜 m_a n_a m_b n_b : Type*} [Field 𝕜] [Fintype n_a] [Fintype n_b]
    (A : Matrix m_a n_a 𝕜) (B : Matrix m_b n_b 𝕜) {k : ℕ}
    (h : (k : ℕ∞) < min A.spark B.spark) :
    (k : ℕ∞) < (A ⊗ₖ B).spark := by
  obtain ⟨hA, hB⟩ := lt_min_iff.mp h
  rw [Matrix.lt_spark_iff_forall_mulVec_ne_zero] at hA hB ⊢
  intro x hx hABx
  let r : n_a → m_b → 𝕜 := fun i ↦ B *ᵥ fun j ↦ x (i, j)
  have hv_zero : ∀ q : m_b, (fun i : n_a ↦ r i q) = 0 := fun q ↦ by
    have hsub : Function.support (fun i : n_a ↦ r i q) ⊆ Prod.fst '' Function.support x := by
      intro i hi
      have hxi_ne : (fun j : n_b ↦ x (i, j)) ≠ 0 := fun h0 ↦
        hi (by change (B *ᵥ fun j ↦ x (i, j)) q = 0; rw [h0, Matrix.mulVec_zero, Pi.zero_apply])
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hxi_ne
      exact ⟨(i, j), hj, rfl⟩
    have hcard : (Function.support (fun i : n_a ↦ r i q)).ncard ≤ k :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_image_le (Set.toFinite _)).trans hx)
    have hmul : A *ᵥ (fun i : n_a ↦ r i q) = 0 := by
      ext p
      have hpq : ((A ⊗ₖ B) *ᵥ x) (p, q) = 0 := congr_fun hABx (p, q)
      rw [Pi.zero_apply, ← hpq, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      simp only [Matrix.kroneckerMap_apply, r, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hA (fun i ↦ r i q) hcard hmul
  have hr_zero : ∀ i : n_a, r i = 0 := fun i ↦ funext fun q ↦ congr_fun (hv_zero q) i
  have hfiber_zero : ∀ i : n_a, (fun j : n_b ↦ x (i, j)) = 0 := fun i ↦ by
    have hinj : Function.Injective (fun j : n_b ↦ (i, j)) := fun _ _ hEq ↦ (Prod.mk.inj hEq).2
    have hsub : (fun j : n_b ↦ (i, j)) '' Function.support (fun j ↦ x (i, j)) ⊆
        Function.support x := by rintro _ ⟨j, hj, rfl⟩; exact hj
    have hcard : (Function.support (fun j : n_b ↦ x (i, j))).ncard ≤ k := by
      rw [← Set.ncard_image_of_injective _ hinj]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hx
    exact hB (fun j ↦ x (i, j)) hcard (hr_zero i)
  ext ⟨i, j⟩
  exact congr_fun (hfiber_zero i) j

/-! ### Section IV-B: Binary Syndrome-Source-Coding MIMO Framework -/

private lemma ncard_support_eq_hammingNorm {α R : Type*} [Fintype α] [Zero R] [DecidableEq R]
    (x : α → R) : (Function.support x).ncard = hammingNorm x := by
  rw [hammingNorm, ← Set.ncard_coe_finset]; congr 1; ext i; simp

/-- A binary matrix `H : Matrix m n (ZMod 2)` is a `k`-sparse binary syndrome encoder if distinct
binary vectors of Hamming weight at most `k` have distinct syndromes `H *ᵥ x`. -/
def IsBinarySyndromeEncoder {m n : Type*} [Fintype n] (H : Matrix m n (ZMod 2)) (k : ℕ) : Prop :=
  ∀ x₁ x₂ : n → ZMod 2, hammingNorm x₁ ≤ k → hammingNorm x₂ ≤ k → H *ᵥ x₁ = H *ᵥ x₂ → x₁ = x₂

/-- Defining equation for `IsBinarySyndromeEncoder`. -/
theorem isBinarySyndromeEncoder_def {m n : Type*} [Fintype n] (H : Matrix m n (ZMod 2)) (k : ℕ) :
    IsBinarySyndromeEncoder H k =
      ∀ x₁ x₂ : n → ZMod 2,
        hammingNorm x₁ ≤ k → hammingNorm x₂ ≤ k → H *ᵥ x₁ = H *ᵥ x₂ → x₁ = x₂ := by rfl

@[simp]
theorem isBinarySyndromeEncoder_iff {m n : Type*} [Fintype n] (H : Matrix m n (ZMod 2)) (k : ℕ) :
    IsBinarySyndromeEncoder H k ↔
      ∀ x₁ x₂ : n → ZMod 2,
        hammingNorm x₁ ≤ k → hammingNorm x₂ ≤ k → H *ᵥ x₁ = H *ᵥ x₂ → x₁ = x₂ := by rfl

/-- A binary matrix `H` is a `k`-sparse syndrome encoder if and only if its spark over `ZMod 2`
strictly exceeds `2 * k`. -/
theorem isBinarySyndromeEncoder_iff_lt_spark {m n : Type*} [Fintype n] {k : ℕ}
    (H : Matrix m n (ZMod 2)) :
    IsBinarySyndromeEncoder H k ↔ ((2 * k : ℕ) : ℕ∞) < H.spark := by
  rw [isBinarySyndromeEncoder_iff, Matrix.unique_le_sparse_mulVec_iff_lt_spark]
  refine ⟨fun h y x₁ x₂ hx₁ hx₂ hy₁ hy₂ ↦ ?_, fun h x₁ x₂ hx₁ hx₂ hEq ↦ ?_⟩
  · rw [ncard_support_eq_hammingNorm] at hx₁ hx₂
    exact h x₁ x₂ hx₁ hx₂ (hy₁.trans hy₂.symm)
  · rw [← ncard_support_eq_hammingNorm] at hx₁ hx₂
    exact h (H *ᵥ x₂) x₁ x₂ hx₁ hx₂ hEq rfl

/-- Complex `{0, 1}`-lift of a binary matrix `H : Matrix m n (ZMod 2)`, mapping each residue
to its canonical representative in `{0, 1} ⊂ ℂ`. -/
noncomputable def binaryLiftMatrix {m n : Type*} (H : Matrix m n (ZMod 2)) : Matrix m n ℂ :=
  H.map fun b ↦ (b.val : ℂ)

/-- Defining equation for `binaryLiftMatrix`. -/
theorem binaryLiftMatrix_def {m n : Type*} (H : Matrix m n (ZMod 2)) :
    binaryLiftMatrix H = H.map fun b ↦ (b.val : ℂ) := by rfl

@[simp]
theorem binaryLiftMatrix_apply {m n : Type*} (H : Matrix m n (ZMod 2)) (i : m) (j : n) :
    binaryLiftMatrix H i j = ((H i j).val : ℂ) := by rfl

/-- If `H_t` and `H_r` are `k`-sparse binary syndrome encoders, then the Kronecker product
of their complex `{0, 1}`-lifts has spark strictly greater than `2 * k`. -/
theorem lt_spark_kronecker_binaryLiftMatrix {m_t n_t m_r n_r : Type*} [Fintype n_t] [Fintype n_r]
    {k : ℕ} {H_t : Matrix m_t n_t (ZMod 2)} {H_r : Matrix m_r n_r (ZMod 2)}
    (ht : IsBinarySyndromeEncoder H_t k) (hr : IsBinarySyndromeEncoder H_r k) :
    ((2 * k : ℕ) : ℕ∞) < (binaryLiftMatrix H_t ⊗ₖ binaryLiftMatrix H_r).spark := by
  have ht_spark : ((2 * k : ℕ) : ℕ∞) < (binaryLiftMatrix H_t).spark := by
    rw [binaryLiftMatrix_def]
    exact Matrix.lt_spark_zmodTwoLift H_t (2 * k) ((isBinarySyndromeEncoder_iff_lt_spark H_t).mp ht)
  have hr_spark : ((2 * k : ℕ) : ℕ∞) < (binaryLiftMatrix H_r).spark := by
    rw [binaryLiftMatrix_def]
    exact Matrix.lt_spark_zmodTwoLift H_r (2 * k) ((isBinarySyndromeEncoder_iff_lt_spark H_r).mp hr)
  exact lemma_spark_kronecker _ _ (lt_min ht_spark hr_spark)

/-- Given `k`-sparse binary syndrome encoders `H_t : Matrix (Fin m_t) (Fin n_t) (ZMod 2)` and
`H_r : Matrix (Fin m_r) (Fin n_r) (ZMod 2)` with `n_t, n_r, k ≥ 1`, choosing DFT-aligned precoder
`F = U_t (binaryLiftMatrix H_t)ᴴ` and positive-rescaled combiner
`W = c • (U_r (binaryLiftMatrix H_r)ᴴ)` realizes a vectorized MIMO sensing matrix satisfying both
`IsSymmetricRIP (2 * k)` and `HasRIP (2 * k)`. -/
theorem exists_mimo_precoder_combiner_hasRIP_of_syndromePair {m_t n_t m_r n_r k : ℕ}
    [NeZero n_t] [NeZero n_r] (hk : 1 ≤ k)
    {H_t : Matrix (Fin m_t) (Fin n_t) (ZMod 2)} {H_r : Matrix (Fin m_r) (Fin n_r) (ZMod 2)}
    (ht : IsBinarySyndromeEncoder H_t k) (hr : IsBinarySyndromeEncoder H_r k) :
    ∃ (F : Matrix (Fin n_t) (Fin m_t) ℂ) (W : Matrix (Fin n_r) (Fin m_r) ℂ),
      (mimoSensingMatrix F (Matrix.dftMatrix n_t) W (Matrix.dftMatrix n_r)).IsSymmetricRIP
        (2 * k) ∧
      (mimoSensingMatrix F (Matrix.dftMatrix n_t) W (Matrix.dftMatrix n_r)).HasRIP (2 * k) := by
  have hspark := lt_spark_kronecker_binaryLiftMatrix ht hr
  obtain ⟨c, _hc, hsym⟩ := Matrix.exists_scaled_isSymmetricRIP_of_lt_spark
    (binaryLiftMatrix H_t ⊗ₖ binaryLiftMatrix H_r) (k := 2 * k) (by omega) hspark
  let F : Matrix (Fin n_t) (Fin m_t) ℂ := Matrix.dftMatrix n_t * (binaryLiftMatrix H_t)ᴴ
  let W : Matrix (Fin n_r) (Fin m_r) ℂ :=
    (c : ℂ) • (Matrix.dftMatrix n_r * (binaryLiftMatrix H_r)ᴴ)
  have htx : txBlockMatrix F (Matrix.dftMatrix n_t) = binaryLiftMatrix H_t := by
    rw [txBlockMatrix_def]
    have hmul : Fᴴ * Matrix.dftMatrix n_t = binaryLiftMatrix H_t := by
      dsimp only [F]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        Matrix.dftMatrix_conjTranspose_mul_self n_t, Matrix.mul_one]
    rw [hmul]; ext i j; rw [Matrix.map_apply, binaryLiftMatrix_apply, star_natCast]
  have hrx : rxBlockMatrix W (Matrix.dftMatrix n_r) = (c : ℂ) • binaryLiftMatrix H_r := by
    rw [rxBlockMatrix_def]; dsimp only [W]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.dftMatrix_conjTranspose_mul_self n_r, Matrix.mul_one]
  have hGv : mimoSensingMatrix F (Matrix.dftMatrix n_t) W (Matrix.dftMatrix n_r) =
      (c : ℂ) • (binaryLiftMatrix H_t ⊗ₖ binaryLiftMatrix H_r) := by
    rw [mimoSensingMatrix_def, htx, hrx]; ext p q; simp [mul_left_comm]
  exact ⟨F, W, hGv ▸ hsym, hGv ▸ (Matrix.isSymmetricRIP_iff.mp hsym).1⟩

private lemma hammingBallVolume_two_eq_sum_choose (n k : ℕ) :
    TauCeti.hammingBallVolume 2 n k = ∑ i ∈ Finset.range (k + 1), n.choose i := by
  rw [TauCeti.hammingBallVolume_def]
  simp

/-- Single-side syndrome bit-length lower bound `⌈log₂(∑_{i=0}^k n.choose i)⌉₊`, written via
the canonical binary Hamming ball volume `TauCeti.hammingBallVolume 2 n k`. -/
noncomputable def upsilonBound (n k : ℕ) : ℕ :=
  ⌈Real.logb 2 (TauCeti.hammingBallVolume 2 n k : ℝ)⌉₊

/-- Defining equation for `upsilonBound`. -/
theorem upsilonBound_def (n k : ℕ) :
    upsilonBound n k = ⌈Real.logb 2 (TauCeti.hammingBallVolume 2 n k : ℝ)⌉₊ := by rfl

/-- Product volumetric lower bound `upsilonBound n_t k * upsilonBound n_r k` on total MIMO
measurements in the binary syndrome-source-coding framework. -/
noncomputable def syndromeLowerBound (n_t n_r k : ℕ) : ℕ :=
  upsilonBound n_t k * upsilonBound n_r k

/-- Defining equation for `syndromeLowerBound`. -/
theorem syndromeLowerBound_def (n_t n_r k : ℕ) :
    syndromeLowerBound n_t n_r k = upsilonBound n_t k * upsilonBound n_r k := by rfl

/-- The set of binary words in `Fin n → ZMod 2` of Hamming weight at most `k` has cardinality
`TauCeti.hammingBallVolume 2 n k`. -/
theorem ncard_setOf_hammingNorm_le (n k : ℕ) :
    {x : Fin n → ZMod 2 | hammingNorm x ≤ k}.ncard = TauCeti.hammingBallVolume 2 n k := by
  have hset : ({x : Fin n → ZMod 2 | hammingNorm x ≤ k} : Set (Fin n → ZMod 2)) =
      (TauCeti.hammingBall (0 : Fin n → ZMod 2) k : Set (Fin n → ZMod 2)) := by
    ext x
    simp [TauCeti.mem_hammingBall, hammingDist_zero_left]
  rw [hset, Set.ncard_coe_finset, TauCeti.card_hammingBall, ZMod.card 2, Fintype.card_fin]

/-- Any `k`-sparse binary syndrome encoder `H : Matrix (Fin m) (Fin n) (ZMod 2)` has at least
`upsilonBound n k` rows. -/
theorem upsilonBound_le_of_isBinarySyndromeEncoder {m n k : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (hH : IsBinarySyndromeEncoder H k) :
    upsilonBound n k ≤ m := by
  let B : Finset (Fin n → ZMod 2) := TauCeti.hammingBall (0 : Fin n → ZMod 2) k
  have hBcard : B.card = TauCeti.hammingBallVolume 2 n k := by
    rw [TauCeti.card_hammingBall, ZMod.card 2, Fintype.card_fin]
  have hinj : Set.InjOn (fun x : Fin n → ZMod 2 ↦ H *ᵥ x) (B : Set (Fin n → ZMod 2)) :=
    fun x₁ hx₁ x₂ hx₂ hEq ↦ hH x₁ x₂
      (by simpa [B, TauCeti.mem_hammingBall, hammingDist_zero_left] using hx₁)
      (by simpa [B, TauCeti.mem_hammingBall, hammingDist_zero_left] using hx₂) hEq
  have hle_pow : TauCeti.hammingBallVolume 2 n k ≤ 2 ^ m := calc
    TauCeti.hammingBallVolume 2 n k = B.card := hBcard.symm
    _ = (B.image fun x ↦ H *ᵥ x).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin m → ZMod 2)).card := Finset.card_le_univ _
    _ = 2 ^ m := by simp [ZMod.card]
  have hpos : (0 : ℝ) < (TauCeti.hammingBallVolume 2 n k : ℝ) := by
    exact_mod_cast TauCeti.hammingBallVolume_pos 2 n k
  have hlog : Real.logb 2 (TauCeti.hammingBallVolume 2 n k : ℝ) ≤ (m : ℝ) := calc
    Real.logb 2 (TauCeti.hammingBallVolume 2 n k : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hle_pow)
    _ = (m : ℝ) := by rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [upsilonBound_def]
  exact Nat.ceil_le.mpr hlog

/-- Any pair of `k`-sparse binary syndrome encoders `H_t` (`m_t × n_t`) and `H_r` (`m_r × n_r`)
requires at least `syndromeLowerBound n_t n_r k ≤ m_t * m_r` total MIMO measurements. -/
theorem syndromeLowerBound_le_mul {m_t n_t m_r n_r k : ℕ}
    {H_t : Matrix (Fin m_t) (Fin n_t) (ZMod 2)} {H_r : Matrix (Fin m_r) (Fin n_r) (ZMod 2)}
    (ht : IsBinarySyndromeEncoder H_t k) (hr : IsBinarySyndromeEncoder H_r k) :
    syndromeLowerBound n_t n_r k ≤ m_t * m_r := by
  rw [syndromeLowerBound_def]
  exact Nat.mul_le_mul (upsilonBound_le_of_isBinarySyndromeEncoder ht)
    (upsilonBound_le_of_isBinarySyndromeEncoder hr)

/-! ### Appendix B: Binomial Bounds and Asymptotic Scaling of `syndromeLowerBound` -/

/-- Strict unimodality of binomial coefficients below the midpoint: for `i < k` and `2 * k ≤ n`,
`n.choose i < n.choose k`. -/
theorem choose_lt_choose_of_lt_half {n k i : ℕ} (hik : i < k) (hkn : 2 * k ≤ n) :
    n.choose i < n.choose k := by
  have hstep : ∀ {j : ℕ}, 2 * (j + 1) ≤ n → n.choose j < n.choose (j + 1) := fun {j} hj ↦ by
    have hmul : n.choose j * (j + 1) < n.choose (j + 1) * (j + 1) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega : j + 1 < n - j) (Nat.choose_pos (by omega))
    exact Nat.lt_of_mul_lt_mul_right hmul
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
    · exact (ih hlt (by omega)).trans (hstep hkn)
    · exact hstep hkn

/-- When `2 * k ≤ n`, the binary Hamming-ball volume `TauCeti.hammingBallVolume 2 n k` is
bounded above by `(k + 1) * n.choose k`. -/
theorem hammingBallVolume_two_le_succ_mul_choose {n k : ℕ} (hkn : 2 * k ≤ n) :
    TauCeti.hammingBallVolume 2 n k ≤ (k + 1) * n.choose k := by
  rw [hammingBallVolume_two_eq_sum_choose]
  calc ∑ i ∈ Finset.range (k + 1), n.choose i
      ≤ ∑ _i ∈ Finset.range (k + 1), n.choose k := Finset.sum_le_sum fun i hi ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with hlt | rfl
        · exact (choose_lt_choose_of_lt_half hlt hkn).le
        · exact le_rfl
    _ = (k + 1) * n.choose k := by simp

private lemma div_pow_le_choose_aux : ∀ {k n : ℕ}, k ≤ n →
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ)
  | 0, n, _ => by simp
  | k + 1, 0, h => by omega
  | 1, m + 1, _ => by simp
  | k + 2, m + 1, h => by
    have hkm : k + 1 ≤ m := by omega
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hfrac : ((m + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ ((m : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ hk2_pos hk1_pos]
      have hkm_real : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      push_cast at hkm_real ⊢; nlinarith
    have hpow : (((m + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 1) ≤ (m.choose (k + 1) : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hfrac (k + 1)).trans (div_pow_le_choose_aux hkm)
    have hid : ((m + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
        ((m + 1).choose (k + 2) : ℝ) := by
      have hreal : ((m + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
          ((m + 1).choose (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m (k + 1)
      rw [div_mul_eq_mul_div, div_eq_iff hk2_pos.ne', hreal]
    calc (((m + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 2)
        = (((m + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) *
            (((m + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 1) := by rw [pow_succ']
      _ ≤ (((m + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * (m.choose (k + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((m + 1).choose (k + 2) : ℝ) := hid

private lemma choose_mul_factorial_le_pow : ∀ {k n : ℕ}, n.choose k * k.factorial ≤ n ^ k
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | k + 1, m + 1 => by
    rw [Nat.factorial_succ, ← Nat.mul_assoc, ← Nat.add_one_mul_choose_eq m k, Nat.mul_assoc,
      pow_succ']
    exact Nat.mul_le_mul_left (m + 1)
      (choose_mul_factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.le_succ m) k))

/-- Standard binomial bounds `(n / k)^k ≤ n.choose k ≤ (n e / k)^k` for `1 ≤ k ≤ n`. -/
theorem div_pow_le_choose_and_choose_le_mul_exp_div_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) ∧
      (n.choose k : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  refine ⟨div_pow_le_choose_aux hkn, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hexp_term : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
      (Finset.single_le_sum (fun i _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
    rwa [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]] at hsingle
  have hkpow_le : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hexp_term
  have hchoose_fac : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast choose_mul_factorial_le_pow (k := k) (n := n)
  have hprod : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ ((n : ℝ) * Real.exp 1) ^ k := calc
    (n.choose k : ℝ) * (k : ℝ) ^ k
      ≤ (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hkpow_le (Nat.cast_nonneg _)
    _ = ((n.choose k : ℝ) * (k.factorial : ℝ)) * (Real.exp 1) ^ k := by ring
    _ ≤ (n : ℝ) ^ k * (Real.exp 1) ^ k := mul_le_mul_of_nonneg_right hchoose_fac (by positivity)
    _ = ((n : ℝ) * Real.exp 1) ^ k := (mul_pow _ _ _).symm
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hk_pos k)).mpr hprod

/-- Explicit non-asymptotic upper and lower bounds on `upsilonBound n k` for `1 ≤ k` and
`2 * k ≤ n`:
`k log₂(n / k) ≤ upsilonBound n k ≤ log₂(k + 1) + k log₂(n / k) + k log₂ e + 1`. -/
theorem upsilonBound_explicit_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ (upsilonBound n k : ℝ) ∧
      (upsilonBound n k : ℝ) ≤
        Real.logb 2 ((k : ℝ) + 1) + (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          (k : ℝ) * Real.logb 2 (Real.exp 1) + 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdiv_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos hn_pos hk_pos
  obtain ⟨hchoose_lo, hchoose_hi⟩ :=
    div_pow_le_choose_and_choose_le_mul_exp_div_pow (n := n) hk (by omega)
  have hball_pos : (0 : ℝ) < (TauCeti.hammingBallVolume 2 n k : ℝ) := by
    exact_mod_cast TauCeti.hammingBallVolume_pos 2 n k
  have hball_ge_choose : (n.choose k : ℝ) ≤ (TauCeti.hammingBallVolume 2 n k : ℝ) := by
    exact_mod_cast (by
      rw [hammingBallVolume_two_eq_sum_choose]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self k)) :
      n.choose k ≤ TauCeti.hammingBallVolume 2 n k)
  have hlogb_pow : ∀ {x : ℝ}, 0 < x → Real.logb 2 (x ^ k) = (k : ℝ) * Real.logb 2 x := fun hx ↦ by
    rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hx]
  constructor
  · have hlo_log : (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤
        Real.logb 2 (TauCeti.hammingBallVolume 2 n k : ℝ) := by
      rw [← hlogb_pow hdiv_pos]
      exact Real.logb_le_logb_of_le (by norm_num) (pow_pos hdiv_pos k)
        (hchoose_lo.trans hball_ge_choose)
    rw [upsilonBound_def]
    exact hlo_log.trans (Nat.le_ceil _)
  · have hball_le : (TauCeti.hammingBallVolume 2 n k : ℝ) ≤
        ((k : ℝ) + 1) * (((n : ℝ) / (k : ℝ)) * Real.exp 1) ^ k := by
      have hnat : (TauCeti.hammingBallVolume 2 n k : ℝ) ≤ ((k : ℝ) + 1) * (n.choose k : ℝ) := by
        exact_mod_cast hammingBallVolume_two_le_succ_mul_choose hkn
      refine hnat.trans ?_
      rw [show ((n : ℝ) / (k : ℝ)) * Real.exp 1 = (n : ℝ) * Real.exp 1 / (k : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hchoose_hi (by positivity)
    have hhi_log : Real.logb 2 (TauCeti.hammingBallVolume 2 n k : ℝ) ≤
        Real.logb 2 ((k : ℝ) + 1) + (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          (k : ℝ) * Real.logb 2 (Real.exp 1) := by
      have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hball_pos hball_le
      have hexp_pos : 0 < ((n : ℝ) / (k : ℝ)) * Real.exp 1 := mul_pos hdiv_pos (Real.exp_pos 1)
      rw [Real.logb_mul (by positivity) (pow_pos hexp_pos k).ne', hlogb_pow hexp_pos,
        Real.logb_mul hdiv_pos.ne' (Real.exp_pos 1).ne'] at hle
      linarith
    have hnonneg : 0 ≤ Real.logb 2 (TauCeti.hammingBallVolume 2 n k : ℝ) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast TauCeti.hammingBallVolume_pos 2 n k)
    rw [upsilonBound_def]
    exact (Nat.ceil_lt_add_one hnonneg).le.trans (by linarith)

private lemma upsilonBound_linear_log_sandwich {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (1 / Real.log 2) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) ≤ (upsilonBound n k : ℝ) ∧
      (upsilonBound n k : ℝ) ≤
        ((3 + Real.logb 2 (Real.exp 1)) / Real.log 2) *
          ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
  obtain ⟨hlo, hhi⟩ := upsilonBound_explicit_bounds hk hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1le_logb : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      ((le_div_iff₀ hk_pos).mpr (by exact_mod_cast hkn))
  have hlogb_k1 : Real.logb 2 ((k : ℝ) + 1) ≤ (k : ℝ) := calc
    Real.logb 2 ((k : ℝ) + 1)
      ≤ Real.logb 2 ((2 : ℝ) ^ k) := Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by exact_mod_cast (Nat.lt_two_pow_self : k + 1 ≤ 2 ^ k))
    _ = (k : ℝ) := by rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  have hexp_nonneg : 0 ≤ Real.logb 2 (Real.exp 1) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (Real.one_le_exp zero_le_one)
  have hlogb_eq : Real.logb 2 ((n : ℝ) / (k : ℝ)) =
      Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2 := rfl
  refine ⟨?_, ?_⟩
  · calc (1 / Real.log 2) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))
        = (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) := by rw [hlogb_eq]; ring
      _ ≤ (upsilonBound n k : ℝ) := hlo
  · have hhi' : (upsilonBound n k : ℝ) ≤
        (3 + Real.logb 2 (Real.exp 1)) * ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ))) := by
      nlinarith
    calc (upsilonBound n k : ℝ)
        ≤ (3 + Real.logb 2 (Real.exp 1)) * ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ))) := hhi'
      _ = ((3 + Real.logb 2 (Real.exp 1)) / Real.log 2) *
            ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by rw [hlogb_eq]; ring

private lemma log_div_nonneg_of_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
  Real.log_nonneg ((one_le_div (by exact_mod_cast (show 0 < k by omega))).mpr
    (by exact_mod_cast hkn))

/-- Asymptotic scaling of the binary syndrome-source-coding volumetric lower bound: when
eventually `1 ≤ k i`, `2 * k i ≤ n_t i`, and `2 * k i ≤ n_r i`, `syndromeLowerBound` scales as
`Θ(k² log(n_t / k) log(n_r / k))`. -/
theorem lemma_bsc_lb {n_t n_r k : ℕ → ℕ}
    (hk : ∀ᶠ i in Filter.atTop, 1 ≤ k i)
    (hnt : ∀ᶠ i in Filter.atTop, 2 * k i ≤ n_t i)
    (hnr : ∀ᶠ i in Filter.atTop, 2 * k i ≤ n_r i) :
    (fun i ↦ (syndromeLowerBound (n_t i) (n_r i) (k i) : ℝ)) =Θ[Filter.atTop]
      (fun i ↦ (k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
        Real.log ((n_r i : ℝ) / (k i : ℝ))) := by
  let C : ℝ := (3 + Real.logb 2 (Real.exp 1)) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨C ^ 2, ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨(Real.log 2) ^ 2, ?_⟩⟩
  · filter_upwards [hk, hnt, hnr] with i hki hnti hnri
    obtain ⟨_, hti⟩ := upsilonBound_linear_log_sandwich hki hnti
    obtain ⟨_, hri⟩ := upsilonBound_linear_log_sandwich hki hnri
    have hnt0 := log_div_nonneg_of_le (n := n_t i) hki (by omega)
    have hnr0 := log_div_nonneg_of_le (n := n_r i) hki (by omega)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      syndromeLowerBound_def, Nat.cast_mul]
    calc (upsilonBound (n_t i) (k i) : ℝ) * (upsilonBound (n_r i) (k i) : ℝ)
        ≤ (C * ((k i : ℝ) * Real.log ((n_t i : ℝ) / (k i : ℝ)))) *
            (C * ((k i : ℝ) * Real.log ((n_r i : ℝ) / (k i : ℝ)))) :=
          mul_le_mul hti hri (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hti)
      _ = C ^ 2 * ((k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
            Real.log ((n_r i : ℝ) / (k i : ℝ))) := by ring
  · filter_upwards [hk, hnt, hnr] with i hki hnti hnri
    obtain ⟨hti, _⟩ := upsilonBound_linear_log_sandwich hki hnti
    obtain ⟨hri, _⟩ := upsilonBound_linear_log_sandwich hki hnri
    have hnt0 := log_div_nonneg_of_le (n := n_t i) hki (by omega)
    have hnr0 := log_div_nonneg_of_le (n := n_r i) hki (by omega)
    have hprod : (1 / Real.log 2) ^ 2 * ((k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
          Real.log ((n_r i : ℝ) / (k i : ℝ))) ≤
        (syndromeLowerBound (n_t i) (n_r i) (k i) : ℝ) := by
      rw [syndromeLowerBound_def, Nat.cast_mul]
      calc (1 / Real.log 2) ^ 2 * ((k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
              Real.log ((n_r i : ℝ) / (k i : ℝ)))
          = ((1 / Real.log 2) * ((k i : ℝ) * Real.log ((n_t i : ℝ) / (k i : ℝ)))) *
              ((1 / Real.log 2) * ((k i : ℝ) * Real.log ((n_r i : ℝ) / (k i : ℝ)))) := by ring
        _ ≤ (upsilonBound (n_t i) (k i) : ℝ) * (upsilonBound (n_r i) (k i) : ℝ) :=
          mul_le_mul hti hri (by positivity) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
            Real.log ((n_r i : ℝ) / (k i : ℝ))
        = (Real.log 2) ^ 2 * ((1 / Real.log 2) ^ 2 *
            ((k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
              Real.log ((n_r i : ℝ) / (k i : ℝ)))) := by field_simp [hlog2_pos.ne']
      _ ≤ (Real.log 2) ^ 2 * (syndromeLowerBound (n_t i) (n_r i) (k i) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)

/-! ### Example 1 & Appendix C: Primitive and Shortened BCH Syndrome Upper Bound -/

/-- Narrow-sense primitive binary BCH syndrome-source properties: for `3 ≤ t`, `1 ≤ k`, and
`k < 2 ^ (t - 1)`, `TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k` of block
length `2 ^ t - 1 ≥ 7` is a nontrivial proper linear code with parity-check matrix
`bchParityCheckMatrix t k`, minimum Hamming distance at least `2 * k + 1`, `k`-sparse binary
syndrome-encoder injectivity, and parity-check redundancy at most `t * k`. -/
theorem example_bch_syndrome_properties {t k : ℕ} (ht : 3 ≤ t) (hk : 1 ≤ k)
    (hkt : k < 2 ^ (t - 1)) :
    7 ≤ 2 ^ t - 1 ∧
      TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k ≠ ⊥ ∧
      TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k ≠ ⊤ ∧
      TauCeti.LinearCode.IsParityCheckMatrix
        (TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k)
        (InformationTheory.bchParityCheckMatrix t k) ∧
      2 * k + 1 ≤
        (TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k :
          Set (Fin (2 ^ t - 1) → ZMod 2)).hammingMinDist ∧
      IsBinarySyndromeEncoder (InformationTheory.bchParityCheckMatrix t k) k ∧
      2 ^ t - 1 - Module.finrank (ZMod 2)
        (TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k) ≤ t * k := by
  have hlen : 7 ≤ 2 ^ t - 1 := by
    have hpow : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    omega
  have hα := InformationTheory.orderOf_bchPrimitiveUnit (t := t) (by omega)
  have hnt : 2 * k + 1 ≤ 2 ^ t - 1 := by
    have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = t - 1 + 1 by omega, pow_succ, mul_comm]
    omega
  have hne_bot : TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k ≠ ⊥ :=
    InformationTheory.binaryBCHCode_ne_bot (by omega) hα hkt
  have hne_top : TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k ≠ ⊤ := fun htop ↦ by
    let e0 : Fin (2 ^ t - 1) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
    have he0_ne : e0 ≠ 0 := fun h0 ↦ by simpa [e0] using congr_fun h0 ⟨0, by omega⟩
    have hwt := TauCeti.two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode (by omega) hα hnt
      (htop ▸ Submodule.mem_top :
        e0 ∈ TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k) he0_ne
    have he0_wt : hammingNorm e0 = 1 := congr_arg Finset.card (show
      (Finset.univ.filter fun r : Fin (2 ^ t - 1) ↦ e0 r ≠ 0) = {⟨0, by omega⟩} by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e0]
        by_cases hr : r = ⟨0, by omega⟩
        · subst hr; simp
        · simp [hr])
    omega
  have hdim :
      2 ^ t - 1 - Module.finrank (ZMod 2)
        (TauCeti.binaryBCHCode (InformationTheory.bchPrimitiveUnit t) k) ≤ t * k := by
    have hfin := TauCeti.le_finrank_binaryBCHCode (by omega : t ≠ 0)
      (InformationTheory.bchPrimitiveUnit t) k
    omega
  exact ⟨hlen, hne_bot, hne_top,
    InformationTheory.isParityCheckMatrix_bchParityCheckMatrix t k,
    TauCeti.le_hammingMinDist_binaryBCHCode (by omega) hα hnt hne_bot,
    fun _ _ hx₁ hx₂ hEq ↦
      InformationTheory.bchParityCheckMatrix_injective_on_hammingNorm_le hx₁ hx₂ hEq,
    hdim⟩

/-- Total MIMO measurement count `shortenedBCHRows n_t k * shortenedBCHRows n_r k` achieved by
shortened binary BCH syndrome encoders of block lengths `n_t` and `n_r`. -/
def bchSyndromeMeasurements (n_t n_r k : ℕ) : ℕ :=
  InformationTheory.shortenedBCHRows n_t k * InformationTheory.shortenedBCHRows n_r k

/-- Defining equation for `bchSyndromeMeasurements`. -/
theorem bchSyndromeMeasurements_def (n_t n_r k : ℕ) :
    bchSyndromeMeasurements n_t n_r k =
      InformationTheory.shortenedBCHRows n_t k * InformationTheory.shortenedBCHRows n_r k := by rfl

/-- For every block length `n₀` and sparsity parameter `k`, `shortenedBCHMatrix n₀ k` is a
`k`-sparse binary syndrome encoder. -/
theorem isBinarySyndromeEncoder_shortenedBCHMatrix (n₀ k : ℕ) :
    IsBinarySyndromeEncoder (InformationTheory.shortenedBCHMatrix n₀ k) k :=
  fun _ _ hx₁ hx₂ hEq ↦
    InformationTheory.shortenedBCHMatrix_injective_on_hammingNorm_le hx₁ hx₂ hEq

/-- Polynomial-sparsity logarithmic comparison: if `0 < ε`, `1 ≤ k`, and `k ^ (1 + ε) ≤ n`, then
`log n ≤ (1 + 1 / ε) * log(n / k)`. -/
theorem log_le_one_add_inv_mul_log_div {n k : ℕ} {ε : ℝ} (hε : 0 < ε) (hk : 1 ≤ k)
    (hnk : (k : ℝ) ^ (1 + ε) ≤ (n : ℝ)) :
    Real.log (n : ℝ) ≤ (1 + 1 / ε) * Real.log ((n : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hk_pos (1 + ε)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hpow_pos.trans_le hnk
  have hlog_pow : (1 + ε) * Real.log (k : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_rpow hk_pos]; exact Real.log_le_log hpow_pos hnk
  have hlog_div := Real.log_div hn_pos.ne' hk_pos.ne'
  have hlog_k : Real.log (k : ℝ) ≤ (1 / ε) * Real.log ((n : ℝ) / (k : ℝ)) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hε, mul_comm]; linarith
  calc Real.log (n : ℝ)
      = Real.log (((n : ℝ) / (k : ℝ)) * (k : ℝ)) := by rw [div_mul_cancel₀ _ hk_pos.ne']
    _ = Real.log ((n : ℝ) / (k : ℝ)) + Real.log (k : ℝ) :=
        Real.log_mul (div_pos hn_pos hk_pos).ne' hk_pos.ne'
    _ ≤ Real.log ((n : ℝ) / (k : ℝ)) + (1 / ε) * Real.log ((n : ℝ) / (k : ℝ)) := by linarith
    _ = (1 + 1 / ε) * Real.log ((n : ℝ) / (k : ℝ)) := by ring

private lemma shortenedBCHRows_le_const_mul_log_div {n k : ℕ} {ε : ℝ} (hε : 0 < ε) (hn7 : 7 ≤ n)
    (hk : 1 ≤ k) (hnk : (k : ℝ) ^ (1 + ε) ≤ (n : ℝ)) :
    (InformationTheory.shortenedBCHRows n k : ℝ) ≤
      ((8 / 3 : ℝ) / Real.log 2 * (1 + 1 / ε)) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrows : (InformationTheory.shortenedBCHRows n k : ℝ) ≤
      (4 / 3 : ℝ) * (k : ℝ) * (Real.log ((n : ℝ) + 1) / Real.log 2) :=
    (InformationTheory.shortenedBCHRows_lt_four_thirds_mul_logb hn7 hk).le
  have hn1_le_sq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
    have hn7_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
    nlinarith
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := calc
    Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hn1_le_sq
    _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_n := log_le_one_add_inv_mul_log_div hε hk hnk
  calc (InformationTheory.shortenedBCHRows n k : ℝ)
      ≤ (4 / 3 : ℝ) * (k : ℝ) * (Real.log ((n : ℝ) + 1) / Real.log 2) := hrows
    _ ≤ (4 / 3 : ℝ) * (k : ℝ) * ((2 * Real.log (n : ℝ)) / Real.log 2) := by gcongr
    _ = ((8 / 3 : ℝ) / Real.log 2) * (k : ℝ) * Real.log (n : ℝ) := by ring
    _ ≤ ((8 / 3 : ℝ) / Real.log 2) * (k : ℝ) *
          ((1 + 1 / ε) * Real.log ((n : ℝ) / (k : ℝ))) := by gcongr
    _ = ((8 / 3 : ℝ) / Real.log 2 * (1 + 1 / ε)) *
          ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by ring

/-- Asymptotic measurement upper bound for shortened binary BCH syndrome encoders: if `0 < ε` and
eventually `7 ≤ n_t i`, `7 ≤ n_r i`, `1 ≤ k i`, `(k i) ^ (1 + ε) ≤ n_t i`, and
`(k i) ^ (1 + ε) ≤ n_r i`, then `bchSyndromeMeasurements` is
`O(k² log(n_t / k) log(n_r / k))`. -/
theorem lemma_measurement_upperbound {n_t n_r k : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hnt7 : ∀ᶠ i in Filter.atTop, 7 ≤ n_t i)
    (hnr7 : ∀ᶠ i in Filter.atTop, 7 ≤ n_r i)
    (hk : ∀ᶠ i in Filter.atTop, 1 ≤ k i)
    (hnt_pow : ∀ᶠ i in Filter.atTop, (k i : ℝ) ^ (1 + ε) ≤ (n_t i : ℝ))
    (hnr_pow : ∀ᶠ i in Filter.atTop, (k i : ℝ) ^ (1 + ε) ≤ (n_r i : ℝ)) :
    (fun i ↦ (bchSyndromeMeasurements (n_t i) (n_r i) (k i) : ℝ)) =O[Filter.atTop]
      (fun i ↦ (k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
        Real.log ((n_r i : ℝ) / (k i : ℝ))) := by
  let C : ℝ := (8 / 3 : ℝ) / Real.log 2 * (1 + 1 / ε)
  refine Asymptotics.isBigO_iff.mpr ⟨C ^ 2, ?_⟩
  filter_upwards [hnt7, hnr7, hk, hnt_pow, hnr_pow] with i hnti hnri hki hntp hnrp
  have hti := shortenedBCHRows_le_const_mul_log_div hε hnti hki hntp
  have hri := shortenedBCHRows_le_const_mul_log_div hε hnri hki hnrp
  have hle_of_pow : ∀ {n : ℕ}, (k i : ℝ) ^ (1 + ε) ≤ (n : ℝ) → (k i : ℝ) ≤ (n : ℝ) := fun hn ↦
    (Real.rpow_one (k i : ℝ)).symm.trans_le
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hki) (by linarith)).trans hn)
  have hnt0 : 0 ≤ Real.log ((n_t i : ℝ) / (k i : ℝ)) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast (show 0 < k i by omega))).mpr
      (hle_of_pow hntp))
  have hnr0 : 0 ≤ Real.log ((n_r i : ℝ) / (k i : ℝ)) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast (show 0 < k i by omega))).mpr
      (hle_of_pow hnrp))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
    bchSyndromeMeasurements_def, Nat.cast_mul]
  calc (InformationTheory.shortenedBCHRows (n_t i) (k i) : ℝ) *
          (InformationTheory.shortenedBCHRows (n_r i) (k i) : ℝ)
      ≤ (C * ((k i : ℝ) * Real.log ((n_t i : ℝ) / (k i : ℝ)))) *
          (C * ((k i : ℝ) * Real.log ((n_r i : ℝ) / (k i : ℝ)))) :=
        mul_le_mul hti hri (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hti)
    _ = C ^ 2 * ((k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
          Real.log ((n_r i : ℝ) / (k i : ℝ))) := by ring

/-! ### Section IV-B: Tightness of Optimum Syndrome-Source Solutions -/

/-- Set of total measurement counts `m = m_t * m_r` achievable by `k`-sparse binary syndrome
encoder pairs `(H_t, H_r)` of block lengths `n_t` and `n_r`. -/
def syndromeAchievableSet (n_t n_r k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (m_t m_r : ℕ) (H_t : Matrix (Fin m_t) (Fin n_t) (ZMod 2))
    (H_r : Matrix (Fin m_r) (Fin n_r) (ZMod 2)),
    m = m_t * m_r ∧ IsBinarySyndromeEncoder H_t k ∧ IsBinarySyndromeEncoder H_r k}

/-- Defining equation for `syndromeAchievableSet`. -/
theorem syndromeAchievableSet_def (n_t n_r k : ℕ) :
    syndromeAchievableSet n_t n_r k =
      {m : ℕ | ∃ (m_t m_r : ℕ) (H_t : Matrix (Fin m_t) (Fin n_t) (ZMod 2))
        (H_r : Matrix (Fin m_r) (Fin n_r) (ZMod 2)),
        m = m_t * m_r ∧ IsBinarySyndromeEncoder H_t k ∧ IsBinarySyndromeEncoder H_r k} := by rfl

@[simp]
theorem mem_syndromeAchievableSet_iff (n_t n_r k m : ℕ) :
    m ∈ syndromeAchievableSet n_t n_r k ↔
      ∃ (m_t m_r : ℕ) (H_t : Matrix (Fin m_t) (Fin n_t) (ZMod 2))
        (H_r : Matrix (Fin m_r) (Fin n_r) (ZMod 2)),
        m = m_t * m_r ∧ IsBinarySyndromeEncoder H_t k ∧ IsBinarySyndromeEncoder H_r k := by rfl

/-- Minimum total number of MIMO measurements achievable by `k`-sparse binary syndrome-source
solutions of dimensions `n_t` and `n_r`. -/
noncomputable def optSyndromeMeasurements (n_t n_r k : ℕ) : ℕ :=
  sInf (syndromeAchievableSet n_t n_r k)

/-- Defining equation for `optSyndromeMeasurements`. -/
theorem optSyndromeMeasurements_def (n_t n_r k : ℕ) :
    optSyndromeMeasurements n_t n_r k = sInf (syndromeAchievableSet n_t n_r k) := by rfl

private lemma bchSyndromeMeasurements_mem_syndromeAchievableSet (n_t n_r k : ℕ) :
    bchSyndromeMeasurements n_t n_r k ∈ syndromeAchievableSet n_t n_r k :=
  ⟨InformationTheory.shortenedBCHRows n_t k, InformationTheory.shortenedBCHRows n_r k,
    InformationTheory.shortenedBCHMatrix n_t k, InformationTheory.shortenedBCHMatrix n_r k,
    rfl, isBinarySyndromeEncoder_shortenedBCHMatrix n_t k,
    isBinarySyndromeEncoder_shortenedBCHMatrix n_r k⟩

/-- The minimum measurement count `optSyndromeMeasurements n_t n_r k` is attained by a pair of
`k`-sparse binary syndrome encoders. -/
theorem optSyndromeMeasurements_mem (n_t n_r k : ℕ) :
    optSyndromeMeasurements n_t n_r k ∈ syndromeAchievableSet n_t n_r k :=
  Nat.sInf_mem ⟨bchSyndromeMeasurements n_t n_r k,
    bchSyndromeMeasurements_mem_syndromeAchievableSet n_t n_r k⟩

/-- The optimum binary syndrome measurement count is bounded below by `syndromeLowerBound`. -/
theorem syndromeLowerBound_le_optSyndromeMeasurements (n_t n_r k : ℕ) :
    syndromeLowerBound n_t n_r k ≤ optSyndromeMeasurements n_t n_r k := by
  obtain ⟨m_t, m_r, H_t, H_r, hm, ht, hr⟩ := optSyndromeMeasurements_mem n_t n_r k
  exact hm ▸ syndromeLowerBound_le_mul ht hr

/-- The optimum binary syndrome measurement count is bounded above by the shortened BCH
measurement count `bchSyndromeMeasurements`. -/
theorem optSyndromeMeasurements_le_bchSyndromeMeasurements (n_t n_r k : ℕ) :
    optSyndromeMeasurements n_t n_r k ≤ bchSyndromeMeasurements n_t n_r k :=
  Nat.sInf_le (bchSyndromeMeasurements_mem_syndromeAchievableSet n_t n_r k)

/-- Tightness of optimum binary syndrome-source-coding solutions: when `0 < ε` and eventually
`7 ≤ n_t i`, `7 ≤ n_r i`, `1 ≤ k i`, `2 * k i ≤ n_t i`, `2 * k i ≤ n_r i`,
`(k i) ^ (1 + ε) ≤ n_t i`, and `(k i) ^ (1 + ε) ≤ n_r i`, the minimum achievable syndrome
measurement count `optSyndromeMeasurements` scales as `Θ(k² log(n_t / k) log(n_r / k))`. -/
theorem thm_optimum_solutions_theta {n_t n_r k : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hnt7 : ∀ᶠ i in Filter.atTop, 7 ≤ n_t i)
    (hnr7 : ∀ᶠ i in Filter.atTop, 7 ≤ n_r i)
    (hk : ∀ᶠ i in Filter.atTop, 1 ≤ k i)
    (hnt2k : ∀ᶠ i in Filter.atTop, 2 * k i ≤ n_t i)
    (hnr2k : ∀ᶠ i in Filter.atTop, 2 * k i ≤ n_r i)
    (hnt_pow : ∀ᶠ i in Filter.atTop, (k i : ℝ) ^ (1 + ε) ≤ (n_t i : ℝ))
    (hnr_pow : ∀ᶠ i in Filter.atTop, (k i : ℝ) ^ (1 + ε) ≤ (n_r i : ℝ)) :
    (fun i ↦ (optSyndromeMeasurements (n_t i) (n_r i) (k i) : ℝ)) =Θ[Filter.atTop]
      (fun i ↦ (k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
        Real.log ((n_r i : ℝ) / (k i : ℝ))) := by
  have hlb := lemma_bsc_lb hk hnt2k hnr2k
  have hub := lemma_measurement_upperbound hε hnt7 hnr7 hk hnt_pow hnr_pow
  have hmono : ∀ {f g : ℕ → ℕ}, (∀ i, f i ≤ g i) →
      (fun i ↦ (f i : ℝ)) =O[Filter.atTop] (fun i ↦ (g i : ℝ)) := fun hfg ↦
    Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun i ↦ by
      rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hfg i⟩
  exact ⟨(hmono fun i ↦ optSyndromeMeasurements_le_bchSyndromeMeasurements _ _ _).trans hub,
    hlb.2.trans (hmono fun i ↦ syndromeLowerBound_le_optSyndromeMeasurements _ _ _)⟩

/-- Explicit non-vacuity and joint asymptotic tightness realization: the polynomial-sparsity
regime `k i = i + 1`, `n_t i = (i + 3) ^ 2`, `n_r i = (i + 4) ^ 2`, `ε = 1` satisfies all
standing hypotheses together with `n_t i / k i → ∞` and `n_r i / k i → ∞`, and admits concrete
precoders `F i` and combiners `W i` of optimal measurement product
`m_t i * m_r i = optSyndromeMeasurements` whose MIMO sensing matrices satisfy
`IsSymmetricRIP (2 * k i)` and `HasRIP (2 * k i)` with
`m_t i * m_r i = Θ(k² log(n_t / k) log(n_r / k))`. -/
theorem exists_tight_mimo_syndrome_solution :
    ∃ (n_t n_r k m_t m_r : ℕ → ℕ) (ε : ℝ)
      (F : ∀ i, Matrix (Fin (n_t i)) (Fin (m_t i)) ℂ)
      (W : ∀ i, Matrix (Fin (n_r i)) (Fin (m_r i)) ℂ),
      0 < ε ∧
      (∀ i, 7 ≤ n_t i ∧ 7 ≤ n_r i ∧ 1 ≤ k i ∧ 2 * k i ≤ n_t i ∧ 2 * k i ≤ n_r i) ∧
      (∀ i, (k i : ℝ) ^ (1 + ε) ≤ (n_t i : ℝ) ∧ (k i : ℝ) ^ (1 + ε) ≤ (n_r i : ℝ)) ∧
      (Filter.Tendsto (fun i ↦ (n_t i : ℝ) / (k i : ℝ)) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun i ↦ (n_r i : ℝ) / (k i : ℝ)) Filter.atTop Filter.atTop) ∧
      (∀ i, m_t i * m_r i = optSyndromeMeasurements (n_t i) (n_r i) (k i)) ∧
      (∀ i, (mimoSensingMatrix (F i) (Matrix.dftMatrix (n_t i))
          (W i) (Matrix.dftMatrix (n_r i))).IsSymmetricRIP (2 * k i) ∧
        (mimoSensingMatrix (F i) (Matrix.dftMatrix (n_t i))
          (W i) (Matrix.dftMatrix (n_r i))).HasRIP (2 * k i)) ∧
      ((fun i ↦ ((m_t i * m_r i : ℕ) : ℝ)) =Θ[Filter.atTop]
        (fun i ↦ (k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
          Real.log ((n_r i : ℝ) / (k i : ℝ)))) := by
  let k : ℕ → ℕ := fun i ↦ i + 1
  let n_t : ℕ → ℕ := fun i ↦ (i + 3) ^ 2
  let n_r : ℕ → ℕ := fun i ↦ (i + 4) ^ 2
  choose m_t m_r H_t H_r hm ht hr using fun i ↦ optSyndromeMeasurements_mem (n_t i) (n_r i) (k i)
  have hnt_ne : ∀ i, NeZero (n_t i) := fun i ↦ ⟨by dsimp [n_t]; positivity⟩
  have hnr_ne : ∀ i, NeZero (n_r i) := fun i ↦ ⟨by dsimp [n_r]; positivity⟩
  choose F W hFW using fun i ↦
    @exists_mimo_precoder_combiner_hasRIP_of_syndromePair
      (m_t i) (n_t i) (m_r i) (n_r i) (k i) (hnt_ne i) (hnr_ne i) (by dsimp [k]; omega)
      (H_t i) (H_r i) (ht i) (hr i)
  have hbounds : ∀ i, 7 ≤ n_t i ∧ 7 ≤ n_r i ∧ 1 ≤ k i ∧ 2 * k i ≤ n_t i ∧ 2 * k i ≤ n_r i :=
    fun i ↦ by
      dsimp [n_t, n_r, k]
      have hsq3 : (i + 3) ^ 2 = i * i + 6 * i + 9 := by ring
      have hsq4 : (i + 4) ^ 2 = i * i + 8 * i + 16 := by ring
      omega
  have hpow : ∀ i, (k i : ℝ) ^ (1 + (1 : ℝ)) ≤ (n_t i : ℝ) ∧
      (k i : ℝ) ^ (1 + (1 : ℝ)) ≤ (n_r i : ℝ) := fun i ↦ by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact ⟨by exact_mod_cast Nat.pow_le_pow_left (by omega : i + 1 ≤ i + 3) 2,
      by exact_mod_cast Nat.pow_le_pow_left (by omega : i + 1 ≤ i + 4) 2⟩
  have htend : ∀ c : ℕ, 1 ≤ c →
      Filter.Tendsto (fun i : ℕ ↦ (((i + c) ^ 2 : ℕ) : ℝ) / (k i : ℝ))
        Filter.atTop Filter.atTop := fun c hc ↦
    Filter.tendsto_atTop_mono (fun i : ℕ ↦ by
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      dsimp [k]; rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith)
      tendsto_natCast_atTop_atTop
  have htheta_opt := thm_optimum_solutions_theta (n_t := n_t) (n_r := n_r) (k := k) (ε := 1)
    zero_lt_one
    (Filter.Eventually.of_forall fun i ↦ (hbounds i).1)
    (Filter.Eventually.of_forall fun i ↦ (hbounds i).2.1)
    (Filter.Eventually.of_forall fun i ↦ (hbounds i).2.2.1)
    (Filter.Eventually.of_forall fun i ↦ (hbounds i).2.2.2.1)
    (Filter.Eventually.of_forall fun i ↦ (hbounds i).2.2.2.2)
    (Filter.Eventually.of_forall fun i ↦ (hpow i).1)
    (Filter.Eventually.of_forall fun i ↦ (hpow i).2)
  have htheta : (fun i ↦ ((m_t i * m_r i : ℕ) : ℝ)) =Θ[Filter.atTop]
      (fun i ↦ (k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
        Real.log ((n_r i : ℝ) / (k i : ℝ))) := by
    rwa [show (fun i ↦ ((m_t i * m_r i : ℕ) : ℝ)) =
      (fun i ↦ (optSyndromeMeasurements (n_t i) (n_r i) (k i) : ℝ)) from
      funext fun i ↦ congr_arg Nat.cast (hm i).symm]
  exact ⟨n_t, n_r, k, m_t, m_r, 1, F, W, zero_lt_one, hbounds, hpow,
    ⟨htend 3 (by decide), htend 4 (by decide)⟩, fun i ↦ (hm i).symm, hFW, htheta⟩

end Papers.arxiv_2101_07287
