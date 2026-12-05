module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.AMS
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.CountSketch
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits
public import CslibFrontier.Probability.Freedman
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import Papers.arxiv_2109_01635.Defs
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Fintype.Grid
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming, Concentration, and Pseudorandomness Preliminaries (`arXiv:2109.01635`)

Formalizes the Section 1.2, Section 2, and Appendix A building blocks of Braverman–Wei–Zhou
(`arXiv:2109.01635`) directly on top of `CslibFrontier`:

- Concrete `k`-wise independent sign and two-universal bucket hash families from
  `Cslib.Probability.trinomialPolyHash`.
- Smoothness of the `L₂` norm (`main.tex:387-395`, `lem:count`).
- CountSketch heavy-hitters (`main.tex:363-369`, `thm:countsketch`) built on
  `Cslib.Streaming.countSketch` and `Cslib.Streaming.amsSketch`.
- Scalar two-sided Freedman's maximal martingale inequality (`main.tex:453-462`,
  `thm:scalar:freedman`) built on `Cslib.Probability.PMF.seqProcess_exists_prefix_ge_and_var_le`.
- Nisan's pseudorandom generator (`main.tex:879-884`, `thm:nisan`) built on
  `Cslib.Crypto.PRG.Nisan.secure_bitGenerator_of_le`.

## Main definitions

- `Papers.arxiv_2109_01635.signOfFin2`, `trinomialSignHash`, `trinomialBucketHash`:
  concrete `k`-wise independent sign and two-universal bucket hash families with `O(k log n)`-bit
  seeds.
- `Papers.arxiv_2109_01635.countSketchHHAlg`, `countSketchHH`: CountSketch heavy-hitter
  streaming algorithm (`thm:countsketch`).

## Main results

- `Papers.arxiv_2109_01635.l2_smooth_general`, `l2_smooth_of_approx`: smoothness of `L₂` norm
  (`lem:count`).
- `Papers.arxiv_2109_01635.dens_countSketchHH_error_le`, `solves_countSketchHH`,
  `spaceLE_countSketchHH`, `exists_injOn_iUnion_reachable_countSketchHH`: correctness and
  `O((1 / ν²) log² n)`-bit space bound for CountSketch heavy-hitters (`thm:countsketch`).
- `Papers.arxiv_2109_01635.scalar_freedman`: two-sided Freedman's inequality
  (`thm:scalar:freedman`).
- `Papers.arxiv_2109_01635.nisan_prg`: Nisan's PRG (`thm:nisan`).
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Streaming Cslib.Probability Cslib.Crypto.PRG.Nisan Cslib.BranchingPrograms
open Finset
open scoped BigOperators ENNReal NNReal

/-! ### Frequency vectors and `Cslib.Streaming.freqMoment` -/

/-- Squared Euclidean norm of `freqVec s` equals `Cslib.Streaming.freqMoment 2 s`. -/
theorem norm_freqVec_sq {n : ℕ} (s : List (Fin n)) :
    ‖freqVec s‖ ^ 2 = (freqMoment 2 s : ℝ) := by
  have hsub : s.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hfm : freqMoment 2 s = ∑ i : Fin n, s.count i ^ 2 :=
    freqMoment_eq_sum_of_subset (by norm_num) hsub
  rw [hfm, EuclideanSpace.norm_sq_eq]
  simp only [freqVec_apply, Real.norm_eq_abs, sq_abs, Nat.cast_sum, Nat.cast_pow]

/-- Euclidean norm of `freqVec s` equals `√(Cslib.Streaming.freqMoment 2 s)`. -/
theorem norm_freqVec_eq_sqrt_freqMoment {n : ℕ} (s : List (Fin n)) :
    ‖freqVec s‖ = Real.sqrt (freqMoment 2 s : ℝ) := by
  rw [← norm_freqVec_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Nonempty streams have `‖freqVec s‖ ≥ 1`. -/
theorem one_le_norm_freqVec_of_ne_nil {n : ℕ} {s : List (Fin n)} (hs : s ≠ []) :
    1 ≤ ‖freqVec s‖ := by
  rw [norm_freqVec_eq_sqrt_freqMoment]
  have hpos : 1 ≤ freqMoment 2 s := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil s hs
    have hc : 1 ≤ s.count a := List.count_pos_iff.mpr ha
    have hmem : a ∈ s.toFinset := List.mem_toFinset.mpr ha
    have h1 : s.count a ^ 2 ≤ freqMoment 2 s :=
      Finset.single_le_sum (f := fun b ↦ s.count b ^ 2) (fun _ _ ↦ Nat.zero_le _) hmem
    have h2 : 1 ≤ s.count a ^ 2 := by nlinarith
    exact h2.trans h1
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (freqMoment 2 s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hpos)

/-- Coordinatewise nonnegative vectors satisfy `‖u‖² + ‖v‖² ≤ ‖u + v‖²`. -/
theorem norm_sq_add_norm_sq_le_norm_add_sq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 : 0 ≤ 2 * u i * v i := by nlinarith [hu i, hv i]
  nlinarith

/-- Coordinatewise nonnegative vectors satisfy `‖u‖ ≤ ‖u + v‖`. -/
theorem norm_le_norm_add_of_nonneg {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ‖u‖ ≤ ‖u + v‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
    have := norm_sq_add_norm_sq_le_norm_add_sq hu hv
    nlinarith [sq_nonneg ‖v‖]
  nlinarith [norm_nonneg u, norm_nonneg (u + v)]

theorem norm_freqVec_le_append_left {n : ℕ} (s t : List (Fin n)) :
    ‖freqVec s‖ ≤ ‖freqVec (s ++ t)‖ := by
  rw [freqVec_append]
  exact norm_le_norm_add_of_nonneg (fun i ↦ by simp [freqVec_apply])
    (fun i ↦ by simp [freqVec_apply])

theorem norm_freqVec_le_append_right {n : ℕ} (s t : List (Fin n)) :
    ‖freqVec t‖ ≤ ‖freqVec (s ++ t)‖ := by
  rw [freqVec_append, add_comm]
  exact norm_le_norm_add_of_nonneg (fun i ↦ by simp [freqVec_apply])
    (fun i ↦ by simp [freqVec_apply])

/-- Upper bound `‖freqVec t‖² ≤ t.length²`. -/
theorem norm_freqVec_sq_le_len_sq {n : ℕ} (t : List (Fin n)) :
    ‖freqVec t‖ ^ 2 ≤ (t.length : ℝ) ^ 2 := by
  rw [norm_freqVec_sq]
  have h1 : freqMoment 2 t ≤ t.length ^ 2 := by
    have hsum : ∑ a ∈ t.toFinset, t.count a = t.length := by simp
    calc freqMoment 2 t = ∑ a ∈ t.toFinset, t.count a ^ 2 := rfl
      _ ≤ ∑ a ∈ t.toFinset, t.count a * t.length := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [sq]
          exact Nat.mul_le_mul_left _ List.count_le_length
      _ = (∑ a ∈ t.toFinset, t.count a) * t.length := (Finset.sum_mul _ _ _).symm
      _ = t.length ^ 2 := by rw [hsum, sq]
  exact_mod_cast h1

/-! ### Concrete `k`-wise independent sign and two-universal bucket hash families -/

/-- Map a single bit in `Fin (2 ^ 1)` to a Rademacher sign in `{-1, +1}`. -/
def signOfFin2 (y : Fin (2 ^ 1)) : ℤ :=
  if y.val = 0 then 1 else -1

theorem signOfFin2_sq (y : Fin (2 ^ 1)) : signOfFin2 y ^ 2 = 1 := by
  unfold signOfFin2
  split_ifs <;> norm_num

theorem abs_signOfFin2 (y : Fin (2 ^ 1)) : |signOfFin2 y| ≤ 1 := by
  unfold signOfFin2
  split_ifs <;> norm_num

theorem sum_signOfFin2 : ∑ y : Fin (2 ^ 1), signOfFin2 y = 0 := by
  decide

/-- Seed type for a `k`-wise independent sign hash on `Fin n`. -/
abbrev TrinomialSignSeed (n k : ℕ) : Type :=
  Fin k → Fin (2 ^ trinomialDeg n 1)

/-- Concrete `k`-wise independent hash from `Fin n` to `Fin (2 ^ 1)` via trinomial binary fields. -/
noncomputable def trinomialSignHash (n k : ℕ) : TrinomialSignSeed n k → Fin n → Fin (2 ^ 1) :=
  trinomialPolyHash (trinomialStep n 1) k n 1

theorem isKWiseIndependentHash_trinomialSignHash (n k : ℕ) :
    IsKWiseIndependentHash k (trinomialSignHash n k) :=
  isKWiseIndependentHash_trinomialPolyHash (le_two_pow_trinomialDeg n 1) (le_trinomialDeg n 1)

theorem card_trinomialSignSeed (n k : ℕ) :
    Fintype.card (TrinomialSignSeed n k) = 2 ^ (k * trinomialDeg n 1) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

theorem trinomialDeg_sign_le (n : ℕ) :
    trinomialDeg n 1 ≤ 3 * Nat.clog 2 (max n 2) := by
  have h1 : 1 ≤ Nat.clog 2 (max n 2) := by
    have h2 : 2 ≤ max n 2 := le_max_right n 2
    have hne : Nat.clog 2 (max n 2) ≠ 0 := by
      intro h0
      have hle := Nat.le_pow_clog one_lt_two (max n 2)
      rw [h0, pow_zero] at hle
      omega
    omega
  have hle := trinomialDeg_le_three_mul n 1
  have hmax : max (Nat.clog 2 (max n 2)) (max 1 1) = Nat.clog 2 (max n 2) := by
    simp [h1]
  rwa [hmax] at hle

/-- Seed type for a two-universal bucket hash from `Fin n` to `Fin (2 ^ M)`. -/
abbrev TrinomialBucketSeed (n M : ℕ) : Type :=
  Fin 2 → Fin (2 ^ trinomialDeg n M)

/-- Concrete two-universal bucket hash from `Fin n` to `Fin (2 ^ M)` via trinomial fields. -/
noncomputable def trinomialBucketHash (n M : ℕ) : TrinomialBucketSeed n M → Fin n → Fin (2 ^ M) :=
  trinomialPolyHash (trinomialStep n M) 2 n M

theorem isKWiseIndependentHash_trinomialBucketHash (n M : ℕ) :
    IsKWiseIndependentHash 2 (trinomialBucketHash n M) :=
  isKWiseIndependentHash_trinomialPolyHash (le_two_pow_trinomialDeg n M) (le_trinomialDeg n M)

theorem isTwoUniversal_trinomialBucketHash (n M : ℕ) :
    IsTwoUniversal (PMF.uniformOfFintype (TrinomialBucketSeed n M)) (trinomialBucketHash n M) :=
  ((isKWiseIndependentHash_trinomialBucketHash n M).isPairwiseIndependentHash le_rfl).isTwoUniversal

theorem card_trinomialBucketSeed (n M : ℕ) :
    Fintype.card (TrinomialBucketSeed n M) = 2 ^ (2 * trinomialDeg n M) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-! ### Smoothness of the `L₂` norm (`lem:count`, `main.tex:387-395`) -/

/-- General `(1 + δ)`-smoothness of the Euclidean `L₂` norm on nonnegative vectors: if
`‖u + v‖ ≤ (1 + δ) ‖u‖` for coordinatewise nonnegative `u, v, w`, then
`‖v‖ ≤ √(2 δ + δ²) ‖u‖` and `‖u + v + w‖ ≤ (1 + √(2 δ + δ²)) ‖u + w‖`. -/
theorem l2_smooth_general {n : ℕ} {u v w : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (huv : ‖u + v‖ ≤ (1 + δ) * ‖u‖) :
    ‖v‖ ≤ Real.sqrt (2 * δ + δ ^ 2) * ‖u‖ ∧
      ‖u + v + w‖ ≤ (1 + Real.sqrt (2 * δ + δ ^ 2)) * ‖u + w‖ := by
  have hsq1 : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2 := norm_sq_add_norm_sq_le_norm_add_sq hu hv
  have hsq2 : ‖u + v‖ ^ 2 ≤ ((1 + δ) * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) huv 2
  have hv_sq : ‖v‖ ^ 2 ≤ (2 * δ + δ ^ 2) * ‖u‖ ^ 2 := by nlinarith
  have hv_le : ‖v‖ ≤ Real.sqrt (2 * δ + δ ^ 2) * ‖u‖ := by
    have hnn : 0 ≤ 2 * δ + δ ^ 2 := by nlinarith
    have hrhs : (Real.sqrt (2 * δ + δ ^ 2) * ‖u‖) ^ 2 = (2 * δ + δ ^ 2) * ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn]
    have hmul_nn : 0 ≤ Real.sqrt (2 * δ + δ ^ 2) * ‖u‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
    nlinarith [norm_nonneg v]
  refine ⟨hv_le, ?_⟩
  have huw : ‖u‖ ≤ ‖u + w‖ := norm_le_norm_add_of_nonneg hu hw
  have htri : ‖u + v + w‖ ≤ ‖u + w‖ + ‖v‖ := by
    have heq : u + v + w = (u + w) + v := by abel
    rw [heq]
    exact norm_add_le (u + w) v
  have hv_le' : ‖v‖ ≤ Real.sqrt (2 * δ + δ ^ 2) * ‖u + w‖ :=
    hv_le.trans (mul_le_mul_of_nonneg_left huw (Real.sqrt_nonneg _))
  linarith

/-- **Lemma `lem:count` (Smoothness of `L₂` norm, `main.tex:387-395`)**:
Let `C = 17 / 16`, and split an insertion-only stream into three consecutive segments
`seg_ab` (from `a` to `b - 1`), `seg_bc` (from `b` to `c`), and `seg_cd` (from `c + 1` to `d`).
If `X_a` is a `C`-approximation to `‖freqVec (seg_ab ++ seg_bc)‖`, `X_b` is a `C`-approximation to
`‖freqVec seg_bc‖`, and `X_a ≤ C * X_b`, then
`‖freqVec (seg_ab ++ seg_bc ++ seg_cd)‖ ≤ 2 * ‖freqVec (seg_bc ++ seg_cd)‖`. -/
theorem l2_smooth_of_approx {n : ℕ} (seg_ab seg_bc seg_cd : List (Fin n)) {X_a X_b : ℝ}
    (hXa_lo : ‖freqVec (seg_ab ++ seg_bc)‖ / (17 / 16 : ℝ) ≤ X_a)
    (hXb_hi : X_b ≤ (17 / 16 : ℝ) * ‖freqVec seg_bc‖)
    (hcmp : X_a ≤ (17 / 16 : ℝ) * X_b) :
    ‖freqVec (seg_ab ++ seg_bc ++ seg_cd)‖ ≤ 2 * ‖freqVec (seg_bc ++ seg_cd)‖ := by
  set C : ℝ := 17 / 16
  have hC_pos : 0 < C := by norm_num [C]
  have hratio : ‖freqVec (seg_ab ++ seg_bc)‖ ≤ C ^ 3 * ‖freqVec seg_bc‖ := by
    have h1 : ‖freqVec (seg_ab ++ seg_bc)‖ ≤ C * X_a := by
      linarith [(div_le_iff₀ hC_pos).mp hXa_lo]
    have h2 : C * X_a ≤ C ^ 2 * X_b := by nlinarith
    have h3 : C ^ 2 * X_b ≤ C ^ 3 * ‖freqVec seg_bc‖ := by nlinarith [sq_nonneg C]
    linarith
  have hδ : 0 ≤ C ^ 3 - 1 := by norm_num [C]
  have h1 : ‖freqVec seg_bc + freqVec seg_ab‖ ≤ (1 + (C ^ 3 - 1)) * ‖freqVec seg_bc‖ := by
    rw [add_sub_cancel, add_comm, ← freqVec_append]
    exact hratio
  have hsm := (l2_smooth_general (w := freqVec seg_cd) hδ
    (fun i ↦ by simp [freqVec_apply]) (fun i ↦ by simp [freqVec_apply])
    (fun i ↦ by simp [freqVec_apply]) h1).2
  have hsqrt_le : Real.sqrt (2 * (C ^ 3 - 1) + (C ^ 3 - 1) ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num [C]
  have hrewrite1 : freqVec (seg_ab ++ seg_bc ++ seg_cd) =
      freqVec seg_bc + freqVec seg_ab + freqVec seg_cd := by
    rw [freqVec_append, freqVec_append, add_comm (freqVec seg_ab)]
  have hrewrite2 : freqVec (seg_bc ++ seg_cd) = freqVec seg_bc + freqVec seg_cd :=
    freqVec_append seg_bc seg_cd
  rw [hrewrite1, hrewrite2]
  have hmul : (1 + Real.sqrt (2 * (C ^ 3 - 1) + (C ^ 3 - 1) ^ 2)) *
      ‖freqVec seg_bc + freqVec seg_cd‖ ≤ 2 * ‖freqVec seg_bc + freqVec seg_cd‖ := by
    nlinarith [norm_nonneg (freqVec seg_bc + freqVec seg_cd)]
  exact hsm.trans hmul

/-- One-sided-approximation form of Lemma `lem:count` matching `F ≤ ‖f‖₂ ≤ (17 / 16) * F`. -/
theorem l2_smooth_of_one_sided_approx {n : ℕ} (seg_ab seg_bc seg_cd : List (Fin n)) {X_a X_b : ℝ}
    (hXa : ‖freqVec (seg_ab ++ seg_bc)‖ ≤ (17 / 16 : ℝ) * X_a)
    (hXb : X_b ≤ ‖freqVec seg_bc‖)
    (hcmp : X_a ≤ (17 / 16 : ℝ) * X_b) :
    ‖freqVec (seg_ab ++ seg_bc ++ seg_cd)‖ ≤ 2 * ‖freqVec (seg_bc ++ seg_cd)‖ :=
  l2_smooth_of_approx seg_ab seg_bc seg_cd
    ((div_le_iff₀ (by norm_num)).mpr (by linarith))
    (by linarith [norm_nonneg (freqVec seg_bc)]) hcmp

/-! ### CountSketch for heavy-hitters (`thm:countsketch`, `main.tex:363-369`) -/

/-- Bucket bit-width `M` for CountSketch heavy-hitters with threshold `ν > 0`: gives `w = 2 ^ M`
buckets with `3 ≤ w * (ν / 8) ^ 2`. -/
@[expose]
noncomputable def csBucketBits (ν : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (192 / ν ^ 2) + 1)

theorem csBucketBits_eq (ν : ℝ) : csBucketBits ν = Nat.clog 2 (Nat.ceil (192 / ν ^ 2) + 1) := rfl

theorem csBucketWidth_spec {ν : ℝ} (hν : 0 < ν) :
    3 ≤ ((2 ^ csBucketBits ν : ℕ) : ℝ) * (ν / 8) ^ 2 := by
  have h1 : (Nat.ceil (192 / ν ^ 2) + 1 : ℕ) ≤ 2 ^ csBucketBits ν :=
    Nat.le_pow_clog one_lt_two _
  have h2 : 192 / ν ^ 2 ≤ ((2 ^ csBucketBits ν : ℕ) : ℝ) := by
    have hceil : 192 / ν ^ 2 ≤ (Nat.ceil (192 / ν ^ 2) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (192 / ν ^ 2) : ℕ) : ℝ) ≤ ((2 ^ csBucketBits ν : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans h1
    exact hceil.trans hcast
  have hν2 : 0 < ν ^ 2 := pow_pos hν 2
  have h3 : 192 ≤ ((2 ^ csBucketBits ν : ℕ) : ℝ) * ν ^ 2 := (div_le_iff₀ hν2).mp h2
  nlinarith

/-- Seed type for CountSketch heavy-hitters: `2 r` rows of CountSketch seeds plus `2 r × 100`
4-wise independent AMS seeds for estimating `‖f‖₂`. -/
abbrev CountSketchHHSeed (n M r : ℕ) : Type :=
  (Fin (2 * r) → TrinomialBucketSeed n M × TrinomialSignSeed n 2) ×
    (Fin (2 * r) → Fin 100 → TrinomialSignSeed n 4)

/-- State type for CountSketch heavy-hitters. -/
abbrev CountSketchHHState (n M r : ℕ) : Type :=
  CountSketchState (TrinomialBucketSeed n M) (TrinomialSignSeed n 2) r (2 ^ M) ×
    AMSState (TrinomialSignSeed n 4) r 100

/-- Deterministic CountSketch heavy-hitters algorithm given seed `ω`: runs
`Cslib.Streaming.countSketch` and `Cslib.Streaming.amsSketch` in parallel and reports all items `i`
with `0 < est i` and `(3 / 4) * ν * √(F2est) ≤ est i`. -/
noncomputable def countSketchHHAlg (n : ℕ) (ν : ℝ) (r : ℕ)
    (ω : CountSketchHHSeed n (csBucketBits ν) r) :
    Algorithm (CountSketchHHState n (csBucketBits ν) r) (Fin n) (Finset (Fin n)) where
  init :=
    ((countSketch (trinomialBucketHash n (csBucketBits ν)) (trinomialSignHash n 2)
        signOfFin2 r ω.1).init,
     (amsSketch (trinomialSignHash n 4) signOfFin2 r 100 ω.2).init)
  update q a :=
    ((countSketch (trinomialBucketHash n (csBucketBits ν)) (trinomialSignHash n 2)
        signOfFin2 r ω.1).update q.1 a,
     (amsSketch (trinomialSignHash n 4) signOfFin2 r 100 ω.2).update q.2 a)
  output q := by
    classical
    let est := (countSketch (trinomialBucketHash n (csBucketBits ν)) (trinomialSignHash n 2)
      signOfFin2 r ω.1).output q.1
    let f2 := (amsSketch (trinomialSignHash n 4) signOfFin2 r 100 ω.2).output q.2
    exact Finset.univ.filter fun i ↦ 0 < est i ∧ (3 / 4 : ℝ) * ν * Real.sqrt f2 ≤ est i

/-- Randomized CountSketch heavy-hitters algorithm (`thm:countsketch`, `main.tex:363-369`). -/
noncomputable def countSketchHH (n : ℕ) (ν : ℝ) (r : ℕ) :
    Randomized (CountSketchHHState n (csBucketBits ν) r) (Fin n) (Finset (Fin n)) :=
  (PMF.uniformOfFintype (CountSketchHHSeed n (csBucketBits ν) r)).map (countSketchHHAlg n ν r)

/-- Heavy-hitter specification for Theorem `thm:countsketch`: on a stream `s`, `H` contains every
`i` with `f_i ≥ ν ‖f‖₂` and no `j` with `f_j ≤ (ν / 2) ‖f‖₂`. -/
def IsCountSketchHeavyHitters {n : ℕ} (ν : ℝ) (s : List (Fin n)) (H : Finset (Fin n)) : Prop :=
  (∀ i : Fin n, ν * ‖freqVec s‖ ≤ (s.count i : ℝ) → i ∈ H) ∧
    (∀ j : Fin n, (s.count j : ℝ) ≤ (ν / 2) * ‖freqVec s‖ → j ∉ H)

theorem isCountSketchHeavyHitters_iff {n : ℕ} {ν : ℝ} {s : List (Fin n)} {H : Finset (Fin n)} :
    IsCountSketchHeavyHitters ν s H ↔
      (∀ i : Fin n, ν * ‖freqVec s‖ ≤ (s.count i : ℝ) → i ∈ H) ∧
        (∀ j : Fin n, (s.count j : ℝ) ≤ (ν / 2) * ‖freqVec s‖ → j ∉ H) := by
  rfl

theorem state_countSketchHHAlg (n : ℕ) (ν : ℝ) (r : ℕ)
    (ω : CountSketchHHSeed n (csBucketBits ν) r) (s : List (Fin n)) :
    (countSketchHHAlg n ν r ω).state s =
      ((countSketch (trinomialBucketHash n (csBucketBits ν)) (trinomialSignHash n 2)
          signOfFin2 r ω.1).state s,
       (amsSketch (trinomialSignHash n 4) signOfFin2 r 100 ω.2).state s) := by
  have hgen : ∀ (q1 : CountSketchState (TrinomialBucketSeed n (csBucketBits ν))
      (TrinomialSignSeed n 2) r (2 ^ csBucketBits ν))
      (q2 : AMSState (TrinomialSignSeed n 4) r 100) (t : List (Fin n)),
      (countSketchHHAlg n ν r ω).stateFrom (q1, q2) t =
        ((countSketch (trinomialBucketHash n (csBucketBits ν)) (trinomialSignHash n 2)
            signOfFin2 r ω.1).stateFrom q1 t,
         (amsSketch (trinomialSignHash n 4) signOfFin2 r 100 ω.2).stateFrom q2 t) := by
    intro q1 q2 t
    induction t generalizing q1 q2 with
    | nil => rfl
    | cons a t ih =>
      simp only [Algorithm.stateFrom_cons, countSketchHHAlg]
      exact ih _ _
  exact hgen _ _ s

/-- Deterministic state bounds for `countSketchHHAlg`: seeds stay equal to `ω` and all counters
stay within `[-s.length, s.length]`. -/
theorem state_countSketchHHAlg_bounds (n : ℕ) (ν : ℝ) (r : ℕ)
    (ω : CountSketchHHSeed n (csBucketBits ν) r) (s : List (Fin n)) :
    let q := (countSketchHHAlg n ν r ω).state s
    q.1.1 = ω.1 ∧ q.2.1 = ω.2 ∧
      (∀ i j, q.1.2 i j ∈ Finset.Icc (-(s.length : ℤ)) s.length) ∧
      (∀ i l, q.2.2 i l ∈ Finset.Icc (-(s.length : ℤ)) s.length) := by
  dsimp only
  rw [state_countSketchHHAlg]
  refine ⟨?_, ?_,
    fun i j ↦ mem_Icc_state_countSketch_snd abs_signOfFin2 ω.1 le_rfl i j,
    fun i l ↦ mem_Icc_state_amsSketch_snd abs_signOfFin2 ω.2 le_rfl i l⟩
  · rw [state_countSketch]
  · rw [state_amsSketch]

/-- Any heavy-hitter set `H` containing no item with `f_j ≤ (ν / 2) ‖f‖₂` has size `< 4 / ν²`. -/
theorem card_lt_of_countSketchHeavyHitters {n : ℕ} {ν : ℝ} (hν : 0 < ν) {s : List (Fin n)}
    (hs : s ≠ []) {H : Finset (Fin n)} (hH : IsCountSketchHeavyHitters ν s H) :
    (H.card : ℝ) ≤ 4 / ν ^ 2 := by
  have hnorm_pos : 0 < ‖freqVec s‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_freqVec_of_ne_nil hs)
  have hsum_le : ∑ i ∈ H, ((ν / 2) * ‖freqVec s‖) ^ 2 ≤ ‖freqVec s‖ ^ 2 := by
    calc ∑ i ∈ H, ((ν / 2) * ‖freqVec s‖) ^ 2
        ≤ ∑ i ∈ H, (s.count i : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hgt : (ν / 2) * ‖freqVec s‖ < (s.count i : ℝ) :=
            lt_of_not_ge fun hle ↦ hH.2 i hle hi
          exact pow_le_pow_left₀ (by positivity) hgt.le 2
      _ ≤ ∑ i : Fin n, (s.count i : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun _ _ _ ↦ sq_nonneg _
      _ = ‖freqVec s‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [freqVec_apply]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hfac : ((ν / 2) * ‖freqVec s‖) ^ 2 = (ν ^ 2 / 4) * ‖freqVec s‖ ^ 2 := by ring
  rw [hfac, ← mul_assoc] at hsum_le
  have hnorm2 : 0 < ‖freqVec s‖ ^ 2 := pow_pos hnorm_pos 2
  have h1 : (H.card : ℝ) * (ν ^ 2 / 4) ≤ 1 := by nlinarith
  have hν2 : 0 < ν ^ 2 := pow_pos hν 2
  rw [le_div_iff₀ hν2]
  linarith

/-- On a nonempty stream `s`, `countSketchHHAlg` fails `IsCountSketchHeavyHitters` on at most an
`(n + 1) * (8 / 9) ^ r` fraction of seeds. -/
theorem dens_countSketchHH_error_le {n : ℕ} {ν : ℝ} (hν : 0 < ν) (r : ℕ)
    {s : List (Fin n)} (hs : s ≠ [])
    [DecidablePred fun ω : CountSketchHHSeed n (csBucketBits ν) r ↦
      ¬IsCountSketchHeavyHitters ν s ((countSketchHHAlg n ν r ω).run s)] :
    (dens (Finset.univ.filter fun ω : CountSketchHHSeed n (csBucketBits ν) r ↦
        ¬IsCountSketchHeavyHitters ν s ((countSketchHHAlg n ν r ω).run s)) : ℝ) ≤
      (n + 1 : ℝ) * (8 / 9 : ℝ) ^ r := by
  classical
  set M := csBucketBits ν
  set Ω₁ := Fin (2 * r) → TrinomialBucketSeed n M × TrinomialSignSeed n 2
  set Ω₂ := Fin (2 * r) → Fin 100 → TrinomialSignSeed n 4
  let csRun (ω₁ : Ω₁) (i : Fin n) : ℝ :=
    (countSketch (trinomialBucketHash n M) (trinomialSignHash n 2) signOfFin2 r ω₁).run s i
  let amsRun (ω₂ : Ω₂) : ℝ :=
    (amsSketch (trinomialSignHash n 4) signOfFin2 r 100 ω₂).run s
  let badCS (i : Fin n) : Finset Ω₁ :=
    Finset.univ.filter fun ω₁ ↦ (ν / 8) * ‖freqVec s‖ < |csRun ω₁ i - (s.count i : ℝ)|
  let badAMS : Finset Ω₂ :=
    Finset.univ.filter fun ω₂ ↦
      (1 / 4 : ℝ) * (freqMoment 2 s : ℝ) < |amsRun ω₂ - (freqMoment 2 s : ℝ)|
  have hbad_sub :
      (Finset.univ.filter fun ω : Ω₁ × Ω₂ ↦
          ¬IsCountSketchHeavyHitters ν s ((countSketchHHAlg n ν r ω).run s)) ⊆
        (Finset.univ.biUnion fun i : Fin n ↦ badCS i ×ˢ (Finset.univ : Finset Ω₂)) ∪
          ((Finset.univ : Finset Ω₁) ×ˢ badAMS) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ,
      and_true, true_and, not_or, not_exists, Finset.mem_filter, not_lt, badCS, badAMS] at hnot
    obtain ⟨hcs, hams⟩ := hnot
    have hnorm_pos : 0 < ‖freqVec s‖ :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_freqVec_of_ne_nil hs)
    have hams_bounds : (3 / 4 : ℝ) * ‖freqVec s‖ ^ 2 ≤ amsRun ω.2 ∧
        amsRun ω.2 ≤ (5 / 4 : ℝ) * ‖freqVec s‖ ^ 2 := by
      rw [norm_freqVec_sq]
      have := abs_le.mp hams
      constructor <;> linarith
    have hsqrt_lo : (Real.sqrt 3 / 2) * ‖freqVec s‖ ≤ Real.sqrt (amsRun ω.2) := by
      have hsq : ((Real.sqrt 3 / 2) * ‖freqVec s‖) ^ 2 = (3 / 4 : ℝ) * ‖freqVec s‖ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 3 / 2) * ‖freqVec s‖), hsq]
      exact Real.sqrt_le_sqrt hams_bounds.1
    have hsqrt_hi : Real.sqrt (amsRun ω.2) ≤ (Real.sqrt 5 / 2) * ‖freqVec s‖ := by
      have hsq : ((Real.sqrt 5 / 2) * ‖freqVec s‖) ^ 2 = (5 / 4 : ℝ) * ‖freqVec s‖ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 5 / 2) * ‖freqVec s‖), hsq]
      exact Real.sqrt_le_sqrt hams_bounds.2
    have hrun : (countSketchHHAlg n ν r ω).run s =
        Finset.univ.filter fun i ↦ 0 < csRun ω.1 i ∧
          (3 / 4 : ℝ) * ν * Real.sqrt (amsRun ω.2) ≤ csRun ω.1 i := by
      rw [Algorithm.run, state_countSketchHHAlg]
      rfl
    apply hω
    rw [hrun]
    refine ⟨fun i hi ↦ ?_, fun j hj hmem ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hci := (abs_le.mp (hcs i)).1
      have hlo : (7 / 8 : ℝ) * ν * ‖freqVec s‖ ≤ csRun ω.1 i := by linarith
      have hcoef : (3 / 4 : ℝ) * (Real.sqrt 5 / 2) ≤ 7 / 8 := by
        have hsq : ((3 / 4 : ℝ) * (Real.sqrt 5 / 2)) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 5]
      have hlo_pos : 0 < (7 / 8 : ℝ) * ν * ‖freqVec s‖ := by positivity
      refine ⟨by linarith, ?_⟩
      calc (3 / 4 : ℝ) * ν * Real.sqrt (amsRun ω.2)
          ≤ (3 / 4 : ℝ) * ν * ((Real.sqrt 5 / 2) * ‖freqVec s‖) :=
            mul_le_mul_of_nonneg_left hsqrt_hi (by positivity)
        _ = ((3 / 4 : ℝ) * (Real.sqrt 5 / 2)) * (ν * ‖freqVec s‖) := by ring
        _ ≤ (7 / 8 : ℝ) * (ν * ‖freqVec s‖) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ ≤ csRun ω.1 i := by linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hcj := (abs_le.mp (hcs j)).2
      have hhi : csRun ω.1 j ≤ (5 / 8 : ℝ) * ν * ‖freqVec s‖ := by linarith
      have hcoef : (5 / 8 : ℝ) < (3 / 4 : ℝ) * (Real.sqrt 3 / 2) := by
        have hsq : (5 / 8 : ℝ) ^ 2 < ((3 / 4 : ℝ) * (Real.sqrt 3 / 2)) ^ 2 := by
          rw [div_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      have hstrict : (5 / 8 : ℝ) * (ν * ‖freqVec s‖) <
          ((3 / 4 : ℝ) * (Real.sqrt 3 / 2)) * (ν * ‖freqVec s‖) :=
        mul_lt_mul_of_pos_right hcoef (by positivity)
      have hthr : ((3 / 4 : ℝ) * (Real.sqrt 3 / 2)) * (ν * ‖freqVec s‖) ≤
          (3 / 4 : ℝ) * ν * Real.sqrt (amsRun ω.2) := by
        have := mul_le_mul_of_nonneg_left hsqrt_lo (show 0 ≤ (3 / 4 : ℝ) * ν by positivity)
        linarith
      linarith [hmem.2]
  have hdens_cs : ∀ i : Fin n, (dens (badCS i) : ℝ) ≤ (8 / 9 : ℝ) ^ r := by
    intro i
    have hV : 3 * ∑ b ∈ s.toFinset.erase i, (s.count b : ℝ) ^ 2 ≤
        ((2 ^ M : ℕ) : ℝ) * ((ν / 8) * ‖freqVec s‖) ^ 2 := by
      have hsub : ∑ b ∈ s.toFinset.erase i, (s.count b : ℝ) ^ 2 ≤ ‖freqVec s‖ ^ 2 := by
        rw [norm_freqVec_sq]
        simp only [freqMoment, Nat.cast_sum, Nat.cast_pow]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun _ _ _ ↦
          sq_nonneg _
      have hw := csBucketWidth_spec hν
      calc 3 * ∑ b ∈ s.toFinset.erase i, (s.count b : ℝ) ^ 2
          ≤ 3 * ‖freqVec s‖ ^ 2 := by linarith
        _ ≤ (((2 ^ M : ℕ) : ℝ) * (ν / 8) ^ 2) * ‖freqVec s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = ((2 ^ M : ℕ) : ℝ) * ((ν / 8) * ‖freqVec s‖) ^ 2 := by ring
    exact dens_countSketch_error_gt_le (isTwoUniversal_trinomialBucketHash n M)
      (isKWiseIndependentHash_trinomialSignHash n 2) signOfFin2_sq sum_signOfFin2 s i
      (by positivity) hV
  have hdens_ams : (dens badAMS : ℝ) ≤ (8 / 9 : ℝ) ^ r :=
    dens_amsSketch_error_le (isKWiseIndependentHash_trinomialSignHash n 4) signOfFin2_sq
      sum_signOfFin2 (η := 1 / 4) (by norm_num) (by norm_num) s
  have hprod1 : ∀ i : Fin n,
      (dens (badCS i ×ˢ (Finset.univ : Finset Ω₂)) : ℝ) = (dens (badCS i) : ℝ) := by
    intro i
    simp only [Finset.nnratCast_dens, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul]
    have h2 : (Fintype.card Ω₂ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [h2]
  have hprod2 :
      (dens ((Finset.univ : Finset Ω₁) ×ˢ badAMS) : ℝ) = (dens badAMS : ℝ) := by
    simp only [Finset.nnratCast_dens, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul]
    have h1 : (Fintype.card Ω₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [h1]
  have hstep1 :
      (dens (Finset.univ.filter fun ω : Ω₁ × Ω₂ ↦
          ¬IsCountSketchHeavyHitters ν s ((countSketchHHAlg n ν r ω).run s)) : ℝ) ≤
        (dens ((Finset.univ.biUnion fun i : Fin n ↦ badCS i ×ˢ (Finset.univ : Finset Ω₂)) ∪
          ((Finset.univ : Finset Ω₁) ×ˢ badAMS)) : ℝ) :=
    NNRat.cast_le.mpr (Finset.dens_mono hbad_sub)
  have hstep2 :
      (dens ((Finset.univ.biUnion fun i : Fin n ↦ badCS i ×ˢ (Finset.univ : Finset Ω₂)) ∪
          ((Finset.univ : Finset Ω₁) ×ˢ badAMS)) : ℝ) ≤
        (∑ i : Fin n, (dens (badCS i ×ˢ (Finset.univ : Finset Ω₂)) : ℝ)) +
          (dens ((Finset.univ : Finset Ω₁) ×ˢ badAMS) : ℝ) := by
    simp only [Finset.nnratCast_dens]
    rw [← Finset.sum_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hcard_le :
        ((Finset.univ.biUnion fun i : Fin n ↦ badCS i ×ˢ (Finset.univ : Finset Ω₂)) ∪
            ((Finset.univ : Finset Ω₁) ×ˢ badAMS)).card ≤
          (∑ i : Fin n, (badCS i ×ˢ (Finset.univ : Finset Ω₂)).card) +
            ((Finset.univ : Finset Ω₁) ×ˢ badAMS).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _)
    exact_mod_cast hcard_le
  calc (dens (Finset.univ.filter fun ω : Ω₁ × Ω₂ ↦
          ¬IsCountSketchHeavyHitters ν s ((countSketchHHAlg n ν r ω).run s)) : ℝ)
      ≤ (∑ i : Fin n, (dens (badCS i) : ℝ)) + (dens badAMS : ℝ) := by
        simpa only [hprod1, hprod2] using hstep1.trans hstep2
    _ ≤ (∑ _i : Fin n, (8 / 9 : ℝ) ^ r) + (8 / 9 : ℝ) ^ r := by
        gcongr with i
        exact hdens_cs i
    _ = (n + 1 : ℝ) * (8 / 9 : ℝ) ^ r := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- **Theorem `thm:countsketch` (Correctness, `main.tex:363-369`)**:
On every nonempty stream of length at most `m`, `countSketchHH n ν r` solves
`IsCountSketchHeavyHitters ν` with error probability at most `δ` whenever
`(n + 1) * (8 / 9) ^ r ≤ δ`. -/
theorem solves_countSketchHH {n : ℕ} {ν δ : ℝ} (hν : 0 < ν) {r m : ℕ}
    (hδ : (n + 1 : ℝ) * (8 / 9 : ℝ) ^ r ≤ δ) :
    (countSketchHH n ν r).Solves δ
      (fun s H ↦ s ≠ [] → IsCountSketchHeavyHitters ν s H) m := by
  classical
  intro s _
  rw [countSketchHH, Randomized.errorProb_map_uniformOfFintype]
  by_cases hs : s = []
  · subst hs
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, filter_false, dens_empty,
      NNRat.cast_zero]
    exact le_trans (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) * (8 / 9 : ℝ) ^ r) hδ
  · have hset :
        (Finset.univ.filter fun ω : CountSketchHHSeed n (csBucketBits ν) r ↦
            ¬(s ≠ [] → IsCountSketchHeavyHitters ν s ((countSketchHHAlg n ν r ω).run s))) =
          Finset.univ.filter fun ω ↦
            ¬IsCountSketchHeavyHitters ν s ((countSketchHHAlg n ν r ω).run s) := by
      ext ω; simp [hs]
    rw [hset]
    exact (dens_countSketchHH_error_le hν r hs).trans hδ

/-- **Theorem `thm:countsketch` (Space bound, public-coin, `main.tex:368`)**:
`countSketchHH n ν r` uses at most `b` bits of memory on streams of length at most `m` whenever
`(2 m + 1) ^ (2 r (2 ^ csBucketBits ν + 100)) ≤ 2 ^ b`, i.e., `O((1 / ν²) log(n / δ) log m)`
bits (which is `O((1 / ν²) log² n)` bits for `m = poly(n)` and `δ = 1 / poly(n)`). -/
theorem spaceLE_countSketchHH {n : ℕ} {ν : ℝ} {r m b : ℕ}
    (hb : (2 * m + 1) ^ (2 * r * (2 ^ csBucketBits ν + 100)) ≤ 2 ^ b) :
    (countSketchHH n ν r).SpaceLE m b := by
  classical
  set M := csBucketBits ν
  intro A hA
  rw [countSketchHH, PMF.support_map] at hA
  obtain ⟨ω, -, rfl⟩ := hA
  let T1 : Finset (CountSketchState (TrinomialBucketSeed n M) (TrinomialSignSeed n 2) r (2 ^ M)) :=
    {ω.1} ×ˢ Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) m
  let T2 : Finset (AMSState (TrinomialSignSeed n 4) r 100) :=
    {ω.2} ×ˢ Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) m
  refine Algorithm.spaceLE_of_subset_finset (T := T1 ×ˢ T2) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    rw [state_countSketchHHAlg]
    simp only [Finset.mem_coe, Finset.mem_product, T1, T2, Finset.mem_singleton,
      Fintype.mem_piFinset]
    refine ⟨⟨?_, fun i j ↦ mem_Icc_state_countSketch_snd abs_signOfFin2 ω.1 hs i j⟩,
      ⟨?_, fun i l ↦ mem_Icc_state_amsSketch_snd abs_signOfFin2 ω.2 hs i l⟩⟩
    · rw [state_countSketch]
    · rw [state_amsSketch]
  · simp only [T1, T2, Finset.card_product, Finset.card_singleton, one_mul,
      Fintype.card_piFinset_Icc, Fintype.card_fin]
    rw [← pow_add, ← mul_add]
    exact hb

/-- Seed-inclusive bit-space bound for `countSketchHH`: storing both seeds and counters fits in
`b` bits whenever `(card_seed) * (2 m + 1) ^ (2 r (2 ^ csBucketBits ν + 100)) ≤ 2 ^ b`, still
`O((1 / ν²) log² n)` bits for `m = poly(n)` and `δ = 1 / poly(n)`. -/
theorem exists_injOn_iUnion_reachable_countSketchHH {n : ℕ} {ν : ℝ} {r m b : ℕ}
    (hb : Fintype.card (CountSketchHHSeed n (csBucketBits ν) r) *
      (2 * m + 1) ^ (2 * r * (2 ^ csBucketBits ν + 100)) ≤ 2 ^ b) :
    ∃ enc : CountSketchHHState n (csBucketBits ν) r → Cslib.BitString b,
      Set.InjOn enc (⋃ ω, (countSketchHHAlg n ν r ω).reachable m) := by
  classical
  set M := csBucketBits ν
  let T1 : Finset (CountSketchState (TrinomialBucketSeed n M) (TrinomialSignSeed n 2) r (2 ^ M)) :=
    Finset.univ ×ˢ Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) m
  let T2 : Finset (AMSState (TrinomialSignSeed n 4) r 100) :=
    Finset.univ ×ˢ Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) m
  refine Algorithm.exists_injOn_of_subset_finset (T := T1 ×ˢ T2) ?_ ?_
  · rintro _ ⟨_, ⟨ω, rfl⟩, s, hs, rfl⟩
    rw [state_countSketchHHAlg]
    simp only [Finset.mem_coe, Finset.mem_product, T1, T2, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    exact ⟨fun i j ↦ mem_Icc_state_countSketch_snd abs_signOfFin2 ω.1 hs i j,
      fun i l ↦ mem_Icc_state_amsSketch_snd abs_signOfFin2 ω.2 hs i l⟩
  · have hcard : (T1 ×ˢ T2).card =
        Fintype.card (CountSketchHHSeed n M r) * (2 * m + 1) ^ (2 * r * (2 ^ M + 100)) := by
      simp only [T1, T2, Finset.card_product, Finset.card_univ, Fintype.card_piFinset_Icc,
        Fintype.card_fin, CountSketchHHSeed, Fintype.card_prod]
      rw [mul_mul_mul_comm, ← pow_add, ← mul_add]
    exact hcard.le.trans hb

/-! ### Freedman's inequality (`thm:scalar:freedman`, `main.tex:453-462`) -/

/-- **Theorem `thm:scalar:freedman` (Freedman's inequality, `main.tex:453-462`)**:
Two-sided maximal Freedman inequality for a scalar martingale `Y` initialized at `Y 0 = 0` with
increments bounded by `R ≥ 0` and predictable quadratic variation `w_k = seqPredVar V k`:
`Pr[∃ t ≤ k, |Y_t| ≥ ε ∧ w_t ≤ σ²] ≤ 2 * exp(-(ε² / 2) / (σ² + R * ε / 3))`. -/
theorem scalar_freedman {α : Type*} (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (Y V : ∀ k : ℕ, (Fin k → α) → ℝ) {R σsq ε : ℝ} (hR : 0 ≤ R) (hσ : 0 ≤ σsq) (hε : 0 ≤ ε)
    (k : ℕ) (hY0 : Y 0 Fin.elim0 = 0)
    (hmean : ∀ j, j < k → ∀ h ∈ (PMF.seqProcess step j).support,
      ∑' x : α, (step j h x).toReal * (Y (j + 1) (Fin.snoc h x) - Y j h) = 0)
    (hbdd : ∀ j, j < k → ∀ h ∈ (PMF.seqProcess step j).support,
      ∀ x ∈ (step j h).support, |Y (j + 1) (Fin.snoc h x) - Y j h| ≤ R)
    (hvar : ∀ j, j < k → ∀ h ∈ (PMF.seqProcess step j).support,
      ∑' x : α, (step j h x).toReal * (Y (j + 1) (Fin.snoc h x) - Y j h) ^ 2 ≤ V j h) :
    ((PMF.seqProcess step k).toOuterMeasure
        {h : Fin k → α | ∃ (t : ℕ) (ht : t ≤ k),
          ε ≤ |Y t (Fin.take t ht h)| ∧ PMF.seqPredVar V t (Fin.take t ht h) ≤ σsq}).toReal ≤
      2 * Real.exp (-(ε ^ 2 / 2) / (σsq + R * ε / 3)) := by
  have hexp_eq : -(ε ^ 2 / 2) / (σsq + R * ε / 3) = -ε ^ 2 / (2 * (σsq + R * ε / 3)) := by
    rw [← neg_div, div_div]
  rw [hexp_eq]
  have hpos := PMF.seqProcess_bernstein_maximal_ge_le step Y V hR hσ hε k
    (fun j hj h hh ↦ (hmean j hj h hh).le) hbdd hvar
  have hneg := PMF.seqProcess_bernstein_maximal_ge_le step (fun j h ↦ -Y j h) V hR hσ hε k
    (fun j hj h hh ↦ by
      have h1 : ∀ x : α, (step j h x).toReal * (-Y (j + 1) (Fin.snoc h x) - -Y j h) =
          -((step j h x).toReal * (Y (j + 1) (Fin.snoc h x) - Y j h)) := fun x ↦ by ring
      simp only [h1, tsum_neg, hmean j hj h hh, neg_zero, le_rfl])
    (fun j hj h hh x hx ↦ by
      have h1 : -Y (j + 1) (Fin.snoc h x) - -Y j h = -(Y (j + 1) (Fin.snoc h x) - Y j h) := by
        ring
      rw [h1, abs_neg]
      exact hbdd j hj h hh x hx)
    (fun j hj h hh ↦ by
      have h1 : ∀ x : α, (-Y (j + 1) (Fin.snoc h x) - -Y j h) ^ 2 =
          (Y (j + 1) (Fin.snoc h x) - Y j h) ^ 2 := fun x ↦ by ring
      simpa only [h1] using hvar j hj h hh)
  set μ := PMF.seqProcess step k
  set E_pos : Set (Fin k → α) :=
    {h | ∃ (t : ℕ) (ht : t ≤ k), Y 0 Fin.elim0 + ε ≤ Y t (Fin.take t ht h) ∧
      PMF.seqPredVar V t (Fin.take t ht h) ≤ σsq}
  set E_neg : Set (Fin k → α) :=
    {h | ∃ (t : ℕ) (ht : t ≤ k), -Y 0 Fin.elim0 + ε ≤ -Y t (Fin.take t ht h) ∧
      PMF.seqPredVar V t (Fin.take t ht h) ≤ σsq}
  have hsub : {h : Fin k → α | ∃ (t : ℕ) (ht : t ≤ k),
      ε ≤ |Y t (Fin.take t ht h)| ∧ PMF.seqPredVar V t (Fin.take t ht h) ≤ σsq} ⊆
      E_pos ∪ E_neg := by
    rintro h ⟨t, ht, habs, hv⟩
    rcases le_abs.mp habs with h1 | h1
    · exact Or.inl ⟨t, ht, by linarith, hv⟩
    · exact Or.inr ⟨t, ht, by linarith, hv⟩
  have hle : μ.toOuterMeasure {h : Fin k → α | ∃ (t : ℕ) (ht : t ≤ k),
      ε ≤ |Y t (Fin.take t ht h)| ∧ PMF.seqPredVar V t (Fin.take t ht h) ≤ σsq} ≤
      μ.toOuterMeasure E_pos + μ.toOuterMeasure E_neg :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le E_pos E_neg)
  have hreal : (μ.toOuterMeasure {h : Fin k → α | ∃ (t : ℕ) (ht : t ≤ k),
      ε ≤ |Y t (Fin.take t ht h)| ∧ PMF.seqPredVar V t (Fin.take t ht h) ≤ σsq}).toReal ≤
      (μ.toOuterMeasure E_pos).toReal + (μ.toOuterMeasure E_neg).toReal :=
    ENNReal.toReal_le_add hle (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
  linarith

/-! ### Nisan's PRG (`thm:nisan`, `main.tex:879-884`) -/

/-- **Theorem `thm:nisan` (Nisan's PRG, `main.tex:879-884`)**:
For space parameter `S` (width `w ≤ 2 ^ S`), block-recursion depth `k` (output length
`2 ^ k * (2 * (k + S + d))`), and error parameter `d`, `Cslib.Crypto.PRG.Nisan.bitGenerator`
uses `2 * (k + S + d) + k * (6 * (k + S + d) - 1)` seed bits (`O((S + k + d) * k)`, i.e.
`O(S log R)` bits when `S ≥ k + d`) and fools every read-once branching program of width `w ≤ 2 ^ S`
to within `2 ^ (-d)`. -/
theorem nisan_prg (k S d w : ℕ) (hw : w ≤ 2 ^ S) :
    Fintype.card (BitSeed (2 * (k + S + d)) k) =
        2 ^ (2 * (k + S + d) + k * (3 * (2 * (k + S + d)) - 1)) ∧
      (bitGenerator (2 * (k + S + d)) k).Secure (Cslib.Crypto.PRG.IsReadOnceTest w) (2 ^ d)⁻¹ :=
  ⟨card_bitSeed (2 * (k + S + d)) k, secure_bitGenerator_of_le k S d w hw⟩

end Papers.arxiv_2109_01635
