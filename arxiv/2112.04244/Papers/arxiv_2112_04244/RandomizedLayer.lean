module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Antonopoulos, Aris Pagourtzis,
   Stavros Petsalakis, Manolis Vasilakis, "Faster Algorithms for $k$-Subset Sum and Variations",
   arXiv:2112.04244, https://arxiv.org/abs/2112.04244. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.EventBind
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2112_04244.ColorCoding
public import Papers.arxiv_2112_04244.Defs
public import Papers.arxiv_2112_04244.MultiDimFFT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_04244.Deterministic

/-!
# Randomized Layer Solver (`ColorCodingLayer`)

Formalizes Section 3.2.2 of Antonopoulos, Pagourtzis, Petsalakis, and Vasilakis,
*Faster Algorithms for $k$-Subset Sum and Variations* (`arXiv:2112.04244`, `main.tex`):

* **Algorithm 5 (`ColorCodingLayer`, `main.tex` L464–486)** and the repaired **Section 3.2.2
  Lemma (`main.tex` L513–515)**, together with the Discrepancy 2 counterexample showing that the
  binary-tree combination term `O(t^k log t)` at `main.tex` L532–534 is not dominated by
  `O(t^k log t * log^{k+2}(l/δ) / l^{k-1})` for `k ≥ 2` and large `l`.

## Main definitions

* `LayerSplitCoins`, `LayerCoins`, `layerCoinsPMF`: finite coin space and product distribution
  for Algorithm 5 (`ColorCodingLayer`).
* `combineTree`, `colorCodingLayer`, `colorCodingLayerLaw`: Algorithm 5 in `FreeM (ArithQuery ℂ)`
  and its induced output distribution.

## Main results

* `prob_pi_exists_le_sum`: coordinatewise union bound under `Cslib.Probability.PMF.pi`.
* `colorCodingLayer_complexity_not_dominated`: Discrepancy 2 counterexample (`main.tex` L532–534).
* `lemma_colorCodingLayer`: soundness, `≥ 1 - δ` success probability, and sharp query bound
  `O_k(t^k (log t + 1) (1 + (log(l/δ) + 1)^{k+2} / l^{k-1}))` for Algorithm 5.
-/

public section

namespace Papers.arxiv_2112_04244

open Finset Cslib Cslib.Query Cslib.Query.ArithQuery Cslib.Probability.PMF
open scoped ENNReal

/-! ### Reusable probability and analytic helpers -/

/-- Coordinatewise union bound under an independent finite product `Cslib.Probability.PMF.pi`. -/
theorem prob_pi_exists_le_sum {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (bad : ∀ i, Set (α i)) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {f | ∃ i, f i ∈ bad i}).toReal ≤
      ∑ i : ι, ((p i).toOuterMeasure (bad i)).toReal := by
  have hcov : {f : ∀ i, α i | ∃ i, f i ∈ bad i} =
      ⋃ i ∈ (Finset.univ : Finset ι), (fun f : ∀ j, α j ↦ f i) ⁻¹' bad i := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage, exists_prop,
      true_and]
  rw [hcov]
  refine (toOuterMeasure_biUnion_toReal_le (Cslib.Probability.PMF.pi p) Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← PMF.toOuterMeasure_map_apply, pi_map_eval]

/-- Elementary exponential bound: `exp (1 / 4) ≤ 3 / 2`. -/
private theorem exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
  have h4 : (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (3 / 2 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have h1 : (4 : ℕ) * (1 / 4 : ℝ) = 1 := by norm_num
    rw [h1]
    have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    norm_num at hexp ⊢
    linarith
  have hpos : 0 ≤ Real.exp (1 / 4 : ℝ) := (Real.exp_pos _).le
  by_contra hlt
  push Not at hlt
  have hpow : (3 / 2 : ℝ) ^ (4 : ℕ) < (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  linarith

/-- Elementary polynomial-vs-exponential bound: for `p ≥ 1` and all `n : ℕ`,
`n^p / 2^n ≤ (4 * p)^p * (3 / 4)^n`. -/
theorem pow_nat_div_two_pow_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (n : ℝ) ^ p / (2 : ℝ) ^ n ≤ (4 * (p : ℝ)) ^ p * (3 / 4 : ℝ) ^ n := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h4p : (0 : ℝ) < 4 * (p : ℝ) := by positivity
  have hbase : (n : ℝ) / (4 * (p : ℝ)) ≤ Real.exp ((n : ℝ) / (4 * (p : ℝ))) := by
    linarith [Real.add_one_le_exp ((n : ℝ) / (4 * (p : ℝ)))]
  have hpow : ((n : ℝ) / (4 * (p : ℝ))) ^ p ≤ (3 / 2 : ℝ) ^ n := by
    calc ((n : ℝ) / (4 * (p : ℝ))) ^ p
        ≤ (Real.exp ((n : ℝ) / (4 * (p : ℝ)))) ^ p :=
          pow_le_pow_left₀ (by positivity) hbase p
      _ = Real.exp ((p : ℕ) * ((n : ℝ) / (4 * (p : ℝ)))) := (Real.exp_nat_mul _ p).symm
      _ = Real.exp ((n : ℕ) * (1 / 4 : ℝ)) := by congr 1; field_simp
      _ = (Real.exp (1 / 4 : ℝ)) ^ n := Real.exp_nat_mul _ n
      _ ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le exp_quarter_le n
  rw [div_pow, div_le_iff₀ (pow_pos h4p p)] at hpow
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  calc (n : ℝ) ^ p ≤ (3 / 2 : ℝ) ^ n * (4 * (p : ℝ)) ^ p := hpow
    _ = ((3 / 4 : ℝ) * 2) ^ n * (4 * (p : ℝ)) ^ p := by norm_num
    _ = (4 * (p : ℝ)) ^ p * (3 / 4 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [mul_pow]; ring

/-- Finite geometric sum `∑_{r < d} (2^(k-1))^(r+1) ≤ 2 * (2^(k-1))^d` when `k ≥ 2`. -/
theorem sum_geom_two_pow_le {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∑ r ∈ Finset.range d, ((2 : ℝ) ^ (k - 1)) ^ (r + 1) ≤ 2 * ((2 : ℝ) ^ (k - 1)) ^ d := by
  have hbase : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    have : 1 ≤ k - 1 := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) this
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hnonneg : 0 ≤ ((2 : ℝ) ^ (k - 1)) ^ d := by positivity
    nlinarith

/-- Helper `(a + b)^p ≤ 2^p * (a^p + b^p)` for `a, b ≥ 0`. -/
private theorem add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := pow_le_pow_left₀ (by linarith) hmax p
    _ = 2 ^ p * (max a b) ^ p := mul_pow 2 _ p
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; linarith [pow_nonneg ha p]
        · rw [max_eq_left hba]; linarith [pow_nonneg hb p]

/-! ### Discrepancy 2: Counterexample to `ColorCodingLayer` dominance claim (`main.tex` L532–534) -/

/-- **Discrepancy 2 Counterexample (`main.tex` L513–515, L532–538)**:
For any `k ≥ 2` and any `δ ∈ (0, 1 / 2^(k+1)]`, the binary-tree combination cost
`t^k * log t` (`main.tex` L532) is NOT `O(t^k * log t * log^{k+2}(l/δ) / l^{k-1})`: for every
constant `C > 0`, there exist `l ≥ 1` and `t ≥ 2` such that
`t^k * log t > C * (t^k * log t * log^{k+2}(l/δ) / l^{k-1})`. -/
theorem colorCodingLayer_complexity_not_dominated {k : ℕ} (hk : 2 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) (hδle : δ ≤ 1 / (2 : ℝ) ^ (k + 1)) :
    ∀ C : ℝ, 0 < C → ∃ l ≥ 1, ∃ t ≥ 2,
      C * ((t : ℝ) ^ k * Real.log (t : ℝ) *
        (Real.log ((l : ℝ) / δ)) ^ (k + 2) / (l : ℝ) ^ (k - 1)) <
      (t : ℝ) ^ k * Real.log (t : ℝ) := by
  intro C hC
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogδ : 0 ≤ Real.log (1 / δ) := by
    have hδ1 : δ ≤ 1 := hδle.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
    exact Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  set A : ℝ := Real.log (1 / δ)
  set p : ℕ := k + 2
  set K : ℝ := 2 ^ p * ((4 * (p : ℝ)) ^ p + A ^ p)
  have hKpos : 0 < K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * C * K)
  refine ⟨2 ^ N, one_le_pow₀ (by norm_num), 2, le_rfl, ?_⟩
  have htfac : 0 < (2 : ℝ) ^ k * Real.log (2 : ℝ) := by positivity
  have hl_pos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
  have hlog_eq : Real.log (((2 ^ N : ℕ) : ℝ) / δ) = (N : ℝ) * Real.log 2 + A := by
    rw [div_eq_mul_inv, Real.log_mul hl_pos.ne' (inv_ne_zero hδ.ne'), Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, ← one_div]
  have hlog_le : Real.log (((2 ^ N : ℕ) : ℝ) / δ) ≤ (N : ℝ) + A := by
    rw [hlog_eq]
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hlog_nonneg : 0 ≤ Real.log (((2 ^ N : ℕ) : ℝ) / δ) := by
    rw [hlog_eq]; positivity
  have hpow_le : (Real.log (((2 ^ N : ℕ) : ℝ) / δ)) ^ p ≤ 2 ^ p * ((N : ℝ) ^ p + A ^ p) :=
    (pow_le_pow_left₀ hlog_nonneg hlog_le p).trans
      (add_pow_le_two_pow_mul (Nat.cast_nonneg N) hlogδ p)
  have h2N_le : (2 : ℝ) ^ N ≤ (((2 ^ N : ℕ) : ℝ)) ^ (k - 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h1 : 1 ≤ k - 1 := by omega
    calc (2 : ℝ) ^ N = ((2 : ℝ) ^ N) ^ 1 := (pow_one _).symm
      _ ≤ ((2 : ℝ) ^ N) ^ (k - 1) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) h1
  have hratio : (Real.log (((2 ^ N : ℕ) : ℝ) / δ)) ^ p / (((2 ^ N : ℕ) : ℝ)) ^ (k - 1) ≤
      K * (3 / 4 : ℝ) ^ N := by
    calc (Real.log (((2 ^ N : ℕ) : ℝ) / δ)) ^ p / (((2 ^ N : ℕ) : ℝ)) ^ (k - 1)
        ≤ (2 ^ p * ((N : ℝ) ^ p + A ^ p)) / (2 : ℝ) ^ N :=
          div_le_div₀ (by positivity) hpow_le (by positivity) h2N_le
      _ = 2 ^ p * ((N : ℝ) ^ p / (2 : ℝ) ^ N + A ^ p * (1 / 2 : ℝ) ^ N) := by
          rw [one_div, inv_pow]; ring
      _ ≤ 2 ^ p * ((4 * (p : ℝ)) ^ p * (3 / 4 : ℝ) ^ N + A ^ p * (3 / 4 : ℝ) ^ N) := by
          have h1 := pow_nat_div_two_pow_le (by omega : 1 ≤ p) N
          have h2 : (1 / 2 : ℝ) ^ N ≤ (3 / 4 : ℝ) ^ N :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) N
          gcongr
      _ = K * (3 / 4 : ℝ) ^ N := by simp only [K]; ring
  have hbern : 1 + (N : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ N := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) N
    rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at h
    linarith
  have hCK_lt : C * (K * (3 / 4 : ℝ) ^ N) < 1 := by
    have h34_inv : (3 / 4 : ℝ) ^ N = ((4 / 3 : ℝ) ^ N)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [h34_inv, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hlt1 : C * ((Real.log ((2 : ℝ) ^ N / δ)) ^ (k + 2) / ((2 : ℝ) ^ N) ^ (k - 1)) < 1 := by
    have h1 := (mul_le_mul_of_nonneg_left hratio hC.le).trans_lt hCK_lt
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
  have heq_lhs : C * ((2 : ℝ) ^ k * Real.log (2 : ℝ) *
      (Real.log ((2 : ℝ) ^ N / δ)) ^ (k + 2) / ((2 : ℝ) ^ N) ^ (k - 1)) =
      ((2 : ℝ) ^ k * Real.log (2 : ℝ)) *
        (C * ((Real.log ((2 : ℝ) ^ N / δ)) ^ (k + 2) / ((2 : ℝ) ^ N) ^ (k - 1))) := by
    ring
  change C * ((2 : ℝ) ^ k * Real.log (2 : ℝ) *
      (Real.log ((2 : ℝ) ^ N / δ)) ^ (k + 2) / ((2 : ℝ) ^ N) ^ (k - 1)) <
    (2 : ℝ) ^ k * Real.log (2 : ℝ)
  rw [heq_lhs]
  nlinarith

/-! ### Algorithm 5 (`ColorCodingLayer`, `main.tex` L464–486) -/

/-- Branch condition `l < log₂(l / δ)` of Algorithm 5 (`main.tex` L471). -/
def layerUseDirect (l : ℕ) (δ : ℝ) : Prop :=
  (l : ℝ) < Real.log ((l : ℝ) / δ) / Real.log 2

/-- Characterization of the direct-branch condition `layerUseDirect l δ`. -/
theorem layerUseDirect_iff (l : ℕ) (δ : ℝ) :
    layerUseDirect l δ ↔ (l : ℝ) < Real.log ((l : ℝ) / δ) / Real.log 2 := by
  rfl

/-- Binary-tree height `⌈log₂(⌈l / log₂(l / δ)⌉)⌉` (`main.tex` L472). -/
noncomputable def layerHeight (l : ℕ) (δ : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil ((l : ℝ) / (Real.log ((l : ℝ) / δ) / Real.log 2)))

/-- Number of random partition buckets `m = 2 ^ layerHeight l δ` (`main.tex` L472). -/
noncomputable def layerM (l : ℕ) (δ : ℝ) : ℕ :=
  2 ^ layerHeight l δ

/-- `layerM l δ` equals `2 ^ layerHeight l δ`. -/
theorem layerM_eq (l : ℕ) (δ : ℝ) : layerM l δ = 2 ^ layerHeight l δ := by
  rfl

/-- `NeZero` instance for `layerM l δ`. -/
instance instNeZeroLayerM (l : ℕ) (δ : ℝ) : NeZero (layerM l δ) :=
  ⟨by simp only [layerM]; positivity⟩

/-- Bucket cardinality threshold `γ = max 1 ⌈6 log₂(l / δ)⌉` (`main.tex` L474). -/
noncomputable def layerGamma (l : ℕ) (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (6 * (Real.log ((l : ℝ) / δ) / Real.log 2)))

/-- Formula for `layerGamma l δ`. -/
theorem layerGamma_eq (l : ℕ) (δ : ℝ) :
    layerGamma l δ = max 1 (Nat.ceil (6 * (Real.log ((l : ℝ) / δ) / Real.log 2))) := by
  rfl

/-- `layerGamma l δ` is always at least `1`. -/
theorem one_le_layerGamma (l : ℕ) (δ : ℝ) : 1 ≤ layerGamma l δ := by
  exact le_max_left 1 _

/-- Randomness for the split branch of Algorithm 5: a partition `h : Z → Fin m` together with
independent `ColorCoding` coins on each bucket `bucket Z h j`. -/
abbrev LayerSplitCoins (k : ℕ) (Z : Finset ℕ) (l : ℕ) (δ : ℝ) : Type :=
  Σ h : Z → Fin (layerM l δ),
    ∀ j : Fin (layerM l δ),
      Fin (colorCodingReps (δ / (l : ℝ))) → bucket Z h j →
        Fin (colorCodingBuckets k (layerGamma l δ))

/-- Finite coin space of Algorithm 5 (`ColorCodingLayer`). -/
abbrev LayerCoins (k : ℕ) (Z : Finset ℕ) (l : ℕ) (δ : ℝ) : Type :=
  (Fin (colorCodingReps δ) → Z → Fin (colorCodingBuckets k l)) ×
    LayerSplitCoins k Z l δ

/-- Split-branch coin distribution: draw `h` uniformly, then draw independent `ColorCoding`
coins on each bucket. -/
noncomputable def layerSplitCoinsPMF (k : ℕ) (Z : Finset ℕ) (l : ℕ) (δ : ℝ) :
    PMF (LayerSplitCoins k Z l δ) :=
  (uniformHashPMF Z (layerM l δ)).bind fun h ↦
    (Cslib.Probability.PMF.pi fun j : Fin (layerM l δ) ↦
      repeatedHashPMF (bucket Z h j) (colorCodingBuckets k (layerGamma l δ))
        (colorCodingReps (δ / (l : ℝ)))).map fun hs ↦ ⟨h, hs⟩

/-- Bind decomposition of `layerSplitCoinsPMF`. -/
theorem layerSplitCoinsPMF_eq (k : ℕ) (Z : Finset ℕ) (l : ℕ) (δ : ℝ) :
    layerSplitCoinsPMF k Z l δ =
      (uniformHashPMF Z (layerM l δ)).bind fun h ↦
        (Cslib.Probability.PMF.pi fun j : Fin (layerM l δ) ↦
          repeatedHashPMF (bucket Z h j) (colorCodingBuckets k (layerGamma l δ))
            (colorCodingReps (δ / (l : ℝ)))).map fun hs ↦ ⟨h, hs⟩ := by
  rfl

/-- Joint coin distribution for Algorithm 5 (`ColorCodingLayer`). -/
noncomputable def layerCoinsPMF (k : ℕ) (Z : Finset ℕ) (l : ℕ) (δ : ℝ) :
    PMF (LayerCoins k Z l δ) :=
  (repeatedHashPMF Z (colorCodingBuckets k l) (colorCodingReps δ)).bind fun hs₀ ↦
    (layerSplitCoinsPMF k Z l δ).map fun sc ↦ (hs₀, sc)

/-- Mapping a `PMF` along a constant function yields `PMF.pure`. -/
theorem pmf_map_const {α β : Type*} (p : PMF α) (c : β) : p.map (fun _ ↦ c) = PMF.pure c := by
  ext x
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hx : x = c
  · subst hx; simp only [↓reduceIte, p.tsum_coe]
  · simp only [hx, ↓reduceIte, tsum_zero]

/-- Mapping a `PMF` along the identity function preserves it. -/
theorem pmf_map_id {α : Type*} (p : PMF α) : p.map (fun x ↦ x) = p := by
  classical
  ext x
  rw [PMF.map_apply]
  simpa only [eq_comm] using tsum_ite_eq x (fun a ↦ p a)

/-- Exponent-splitting identity for binary-tree FFT combination at height `r + 1 ≤ d`. -/
theorem two_pow_tree_split {k d r : ℕ} (hk : 1 ≤ k) (hrd : r < d) :
    (2 : ℝ) ^ (d - 1 - r) * ((2 : ℝ) ^ (r + 1)) ^ k =
      (2 : ℝ) ^ d * ((2 : ℝ) ^ (k - 1)) ^ (r + 1) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have h1 : (r + 1) * k = (r + 1) + (k - 1) * (r + 1) := by
    rcases Nat.exists_eq_add_of_le hk with ⟨k', rfl⟩
    simp only [Nat.add_sub_cancel_left]
    ring
  omega

/-- First marginal of `layerCoinsPMF` is `repeatedHashPMF`. -/
theorem layerCoinsPMF_map_fst (k : ℕ) (Z : Finset ℕ) (l : ℕ) (δ : ℝ) :
    (layerCoinsPMF k Z l δ).map Prod.fst =
      repeatedHashPMF Z (colorCodingBuckets k l) (colorCodingReps δ) := by
  simp only [layerCoinsPMF, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const,
    PMF.bind_pure]

/-- Second marginal of `layerCoinsPMF` is `layerSplitCoinsPMF`. -/
theorem layerCoinsPMF_map_snd (k : ℕ) (Z : Finset ℕ) (l : ℕ) (δ : ℝ) :
    (layerCoinsPMF k Z l δ).map Prod.snd = layerSplitCoinsPMF k Z l δ := by
  simp only [layerCoinsPMF, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_id,
    PMF.bind_const]

/-- Binary-tree combination (`main.tex` L478–482): combines `2^d` leaf sets starting at `offset`
with sum cap `(2^(d + 1) * 2 * γ * t) / l` at height `d + 1`. -/
noncomputable def combineTree (k t l γ : ℕ)
    (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ))) :
    (d offset : ℕ) → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ))
  | 0, offset => leaves offset
  | d + 1, offset => do
    let left ← combineTree k t l γ leaves d offset
    let right ← combineTree k t l γ leaves d (offset + 2 ^ d)
    mdFftSumset (fun _ : Fin k ↦ (2 ^ (d + 1) * 2 * γ * t) / l) left right

/-- **Algorithm 5 (`ColorCodingLayer`, `main.tex` L464–486)** in `FreeM (ArithQuery ℂ)`:
on `Z = ∅`, returns `{0}` directly; if `l < log₂(l / δ)`, calls `colorCoding k Z t l δ`;
otherwise partitions `Z` into `m = 2 ^ layerHeight l δ` buckets, calls `colorCoding` on each
bucket with cap `⌊2 γ t / l⌋`, cardinality `γ`, and error `δ / l`, combines them in a binary
tree, and intersects with `[0, t]^k`. -/
noncomputable def colorCodingLayer (k : ℕ) (Z : Finset ℕ) (t l : ℕ) (δ : ℝ)
    (coins : LayerCoins k Z l δ) : FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)) := by
  classical
  exact if Z = ∅ then
    pure {0}
  else if layerUseDirect l δ then
    colorCoding k Z t l δ coins.1
  else
    let h := coins.2.1
    let hs := coins.2.2
    let γ := layerGamma l δ
    let leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)) := fun j ↦
      if hj : j < layerM l δ then
        colorCoding k (bucket Z h ⟨j, hj⟩) ((2 * γ * t) / l) γ (δ / (l : ℝ)) (hs ⟨j, hj⟩)
      else
        pure {0}
    do
      let S ← combineTree k t l γ leaves (layerHeight l δ) 0
      pure (S ∩ cube k t)

/-- Output distribution of Algorithm 5 (`ColorCodingLayer`). -/
noncomputable def colorCodingLayerLaw (k : ℕ) (Z : Finset ℕ) (t l : ℕ) (δ : ℝ) :
    PMF (Finset (Fin k → ℕ)) :=
  (layerCoinsPMF k Z l δ).map fun coins ↦ (colorCodingLayer k Z t l δ coins).eval honest

/-- Unfolding identity for `colorCodingLayerLaw`. -/
theorem colorCodingLayerLaw_eq (k : ℕ) (Z : Finset ℕ) (t l : ℕ) (δ : ℝ) :
    colorCodingLayerLaw k Z t l δ =
      (layerCoinsPMF k Z l δ).map fun coins ↦ (colorCodingLayer k Z t l δ coins).eval honest := by
  rfl

/-- Union of buckets with index in `[offset, offset + 2^d)`. -/
def bucketRange (Z : Finset ℕ) {m : ℕ} (h : Z → Fin m) (d offset : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun b : Fin m ↦ offset ≤ b.val ∧ b.val < offset + 2 ^ d).biUnion (bucket Z h)

/-- At depth `0`, `bucketRange` is a single bucket. -/
theorem bucketRange_zero (Z : Finset ℕ) {m : ℕ} (h : Z → Fin m) {offset : ℕ} (hoff : offset < m) :
    bucketRange Z h 0 offset = bucket Z h ⟨offset, hoff⟩ := by
  ext x
  simp only [bucketRange, pow_zero, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨b, ⟨h1, h2⟩, hxb⟩
    have hb : b = ⟨offset, hoff⟩ := Fin.ext (by dsimp only; omega)
    rwa [← hb]
  · intro hx
    exact ⟨⟨offset, hoff⟩, ⟨le_rfl, Nat.lt_succ_self _⟩, hx⟩

/-- Every `bucketRange` is a subset of `Z`. -/
theorem bucketRange_subset (Z : Finset ℕ) {m : ℕ} (h : Z → Fin m) (d offset : ℕ) :
    bucketRange Z h d offset ⊆ Z :=
  Finset.biUnion_subset.mpr fun b _ ↦ bucket_subset Z h b

/-- When `m ≤ 2 ^ d`, `bucketRange Z h d 0` recovers the whole set `Z`. -/
theorem bucketRange_full (Z : Finset ℕ) {m d : ℕ} (h : Z → Fin m) (hm : m ≤ 2 ^ d) :
    bucketRange Z h d 0 = Z := by
  have hf : (Finset.univ.filter fun b : Fin m ↦ 0 ≤ b.val ∧ b.val < 0 + 2 ^ d) = Finset.univ := by
    ext b
    simp only [mem_filter, mem_univ, Nat.zero_le, zero_add, true_and, iff_true]
    exact lt_of_lt_of_le b.isLt hm
  rw [bucketRange, hf, biUnion_bucket]

/-- `bucketRange` splits cleanly into disjoint left and right halves. -/
theorem bucketRange_succ (Z : Finset ℕ) {m : ℕ} (h : Z → Fin m) (d offset : ℕ) :
    bucketRange Z h (d + 1) offset =
      bucketRange Z h d offset ∪ bucketRange Z h d (offset + 2 ^ d) ∧
    Disjoint (bucketRange Z h d offset) (bucketRange Z h d (offset + 2 ^ d)) := by
  constructor
  · ext x
    simp only [bucketRange, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨b, ⟨hlo, hhi⟩, hxb⟩
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      by_cases hmid : b.val < offset + 2 ^ d
      · exact Or.inl ⟨b, ⟨hlo, hmid⟩, hxb⟩
      · exact Or.inr ⟨b, ⟨by omega, by omega⟩, hxb⟩
    · rintro (⟨b, ⟨hlo, hhi⟩, hxb⟩ | ⟨b, ⟨hlo, hhi⟩, hxb⟩)
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        exact ⟨b, ⟨hlo, by omega⟩, hxb⟩
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        exact ⟨b, ⟨by omega, by omega⟩, hxb⟩
  · rw [bucketRange, bucketRange, Finset.disjoint_biUnion_left]
    intro b₁ hb₁
    rw [Finset.disjoint_biUnion_right]
    intro b₂ hb₂
    rw [mem_filter] at hb₁ hb₂
    exact disjoint_bucket Z h (fun heq ↦ by have := congr_arg Fin.val heq; omega)

/-- Soundness of `combineTree`: every produced tuple corresponds to disjoint subsets of
`bucketRange Z h d offset`. -/
private theorem combineTree_sound (k t l γ : ℕ) (Z : Finset ℕ) {m : ℕ} (h : Z → Fin m)
    (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)))
    (hleaves : ∀ j (hj : j < m), ∀ v ∈ (leaves j).eval honest,
      HasKSubsetSum k (bucket Z h ⟨j, hj⟩) v) :
    ∀ (d offset : ℕ), offset + 2 ^ d ≤ m →
      ∀ v ∈ (combineTree k t l γ leaves d offset).eval honest,
        HasKSubsetSum k (bucketRange Z h d offset) v
  | 0, offset, hle, v, hv => by
    have hoff : offset < m := by omega
    have hK := hleaves offset hoff v hv
    have heq : bucketRange Z h 0 offset = bucket Z h ⟨offset, hoff⟩ := by
      ext x
      simp only [bucketRange, pow_zero, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨b, ⟨h1, h2⟩, hxb⟩
        have hb : b = ⟨offset, hoff⟩ := Fin.ext (by dsimp only; omega)
        rwa [← hb]
      · intro hx
        exact ⟨⟨offset, hoff⟩, ⟨le_rfl, Nat.lt_succ_self _⟩, hx⟩
    rwa [heq]
  | d + 1, offset, hle, v, hv => by
    simp only [combineTree, FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset, mem_sumset] at hv
    obtain ⟨⟨x, hx, y, hy, rfl⟩, _⟩ := hv
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hpow] at hle
    have hleL : offset + 2 ^ d ≤ m :=
      (Nat.add_le_add_left (Nat.le_add_right (2 ^ d) (2 ^ d)) offset).trans hle
    have hleR : offset + 2 ^ d + 2 ^ d ≤ m := by rwa [add_assoc]
    have hK₁ : HasKSubsetSum k (bucketRange Z h d offset) x := by
      rcases mem_insert.mp hx with rfl | hx'
      · exact hasKSubsetSum_zero k _
      · exact combineTree_sound k t l γ Z h leaves hleaves d offset hleL x hx'
    have hK₂ : HasKSubsetSum k (bucketRange Z h d (offset + 2 ^ d)) y := by
      rcases mem_insert.mp hy with rfl | hy'
      · exact hasKSubsetSum_zero k _
      · exact combineTree_sound k t l γ Z h leaves hleaves d (offset + 2 ^ d) hleR y hy'
    obtain ⟨hunion, hdisj⟩ := bucketRange_succ Z h d offset
    rw [hunion]
    exact hK₁.of_disjoint_union hdisj hK₂

/-- Completeness of `combineTree`: if each leaf captures the bucket slice of `Y` and every
bucket slice has cardinality `≤ γ` on an `l`-layer instance, the tree captures the full range. -/
private theorem combineTree_complete {k t l γ : ℕ} (hl : 1 ≤ l) (Z : Finset ℕ) {m : ℕ}
    (h : Z → Fin m) (helem : ∀ z ∈ Z, (z : ℝ) ≤ 2 * (t : ℝ) / (l : ℝ))
    (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)))
    (Y : Fin k → Finset ℕ)
    (hleaves : ∀ j (hj : j < m),
      (fun i ↦ (Y i ∩ bucket Z h ⟨j, hj⟩).sum id) ∈ (leaves j).eval honest)
    (hcard : ∀ (j : Fin m) (i : Fin k), (Y i ∩ bucket Z h j).card ≤ γ) :
    ∀ (d offset : ℕ), offset + 2 ^ d ≤ m →
      (fun i ↦ (Y i ∩ bucketRange Z h d offset).sum id) ∈
        (combineTree k t l γ leaves d offset).eval honest ∧
      ∀ i, (Y i ∩ bucketRange Z h d offset).card ≤ 2 ^ d * γ
  | 0, offset, hle => by
    have hoff : offset < m := by omega
    have heq : bucketRange Z h 0 offset = bucket Z h ⟨offset, hoff⟩ := by
      ext x
      simp only [bucketRange, pow_zero, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨b, ⟨h1, h2⟩, hxb⟩
        have hb : b = ⟨offset, hoff⟩ := Fin.ext (by dsimp only; omega)
        rwa [← hb]
      · intro hx; exact ⟨⟨offset, hoff⟩, ⟨le_rfl, Nat.lt_succ_self _⟩, hx⟩
    rw [heq, pow_zero, one_mul]
    exact ⟨hleaves offset hoff, fun i ↦ hcard ⟨offset, hoff⟩ i⟩
  | d + 1, offset, hle => by
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hpow] at hle
    have hleL : offset + 2 ^ d ≤ m :=
      (Nat.add_le_add_left (Nat.le_add_right (2 ^ d) (2 ^ d)) offset).trans hle
    have hleR : offset + 2 ^ d + 2 ^ d ≤ m := by rwa [add_assoc]
    obtain ⟨hL_mem, hL_card⟩ :=
      combineTree_complete hl Z h helem leaves Y hleaves hcard d offset hleL
    obtain ⟨hR_mem, hR_card⟩ :=
      combineTree_complete hl Z h helem leaves Y hleaves hcard d (offset + 2 ^ d) hleR
    obtain ⟨hunion, hdisj⟩ := bucketRange_succ Z h d offset
    have hadd : (fun i ↦ (Y i ∩ bucketRange Z h (d + 1) offset).sum id) =
        (fun i ↦ (Y i ∩ bucketRange Z h d offset).sum id) +
        (fun i ↦ (Y i ∩ bucketRange Z h d (offset + 2 ^ d)).sum id) := by
      ext i
      rw [hunion, inter_union_distrib_left, Pi.add_apply]
      exact sum_union (hdisj.mono inter_subset_right inter_subset_right)
    have hcard_tot : ∀ i, (Y i ∩ bucketRange Z h (d + 1) offset).card ≤ 2 ^ (d + 1) * γ := by
      intro i
      rw [hunion, inter_union_distrib_left,
        card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right)]
      have := hL_card i; have := hR_card i
      rw [hpow, add_mul]; omega
    have hsum_le : ∀ i, (Y i ∩ bucketRange Z h (d + 1) offset).sum id ≤
        (2 ^ (d + 1) * 2 * γ * t) / l := by
      intro i
      have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
      have hreal : (((Y i ∩ bucketRange Z h (d + 1) offset).sum id : ℕ) : ℝ) ≤
          (2 ^ (d + 1) * 2 * γ * t : ℝ) / (l : ℝ) := by
        calc (((Y i ∩ bucketRange Z h (d + 1) offset).sum id : ℕ) : ℝ)
            = ∑ z ∈ Y i ∩ bucketRange Z h (d + 1) offset, (z : ℝ) := by
              simp only [Nat.cast_sum, id_eq]
          _ ≤ ∑ _z ∈ Y i ∩ bucketRange Z h (d + 1) offset, (2 * (t : ℝ) / (l : ℝ)) := by
              refine Finset.sum_le_sum fun z hz ↦ helem z ?_
              have hz' := (mem_inter.mp hz).2
              rw [bucketRange, mem_biUnion] at hz'
              obtain ⟨b, _, hzb⟩ := hz'
              exact bucket_subset Z h b hzb
          _ = ((Y i ∩ bucketRange Z h (d + 1) offset).card : ℝ) * (2 * (t : ℝ) / (l : ℝ)) := by
              simp only [sum_const, nsmul_eq_mul]
          _ ≤ ((2 ^ (d + 1) * γ : ℕ) : ℝ) * (2 * (t : ℝ) / (l : ℝ)) := by
              gcongr; exact_mod_cast hcard_tot i
          _ = (2 ^ (d + 1) * 2 * γ * t : ℝ) / (l : ℝ) := by push_cast; ring
      have hmul : (((Y i ∩ bucketRange Z h (d + 1) offset).sum id : ℕ) : ℝ) * (l : ℝ) ≤
          (2 ^ (d + 1) * 2 * γ * t : ℝ) := (le_div_iff₀ hlpos).mp hreal
      have hmulN : (Y i ∩ bucketRange Z h (d + 1) offset).sum id * l ≤ 2 ^ (d + 1) * 2 * γ * t := by
        exact_mod_cast hmul
      exact (Nat.le_div_iff_mul_le hl).mpr hmulN
    refine ⟨?_, hcard_tot⟩
    simp only [combineTree, FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset]
    refine ⟨?_, hsum_le⟩
    rw [hadd]
    exact add_mem_sumset hL_mem hR_mem

/-- Exact arithmetic query count bound for `combineTree`. -/
private theorem countQueries_combineTree_le {k : ℕ} (hk : 1 ≤ k) (t l γ : ℕ)
    (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ))) :
    ∀ d offset : ℕ,
      (combineTree k t l γ leaves d offset).countQueries honest ≤
        (∑ j ∈ Finset.range (2 ^ d), (leaves (offset + j)).countQueries honest) +
        ∑ r ∈ Finset.range d, 2 ^ (d - 1 - r) *
          (9 * k * 4 ^ k * ((2 ^ (r + 1) * 2 * γ * t) / l + 1) ^ k *
            (Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) + 2))
  | 0, offset => by
    simp only [combineTree, pow_zero, Finset.range_one, Finset.sum_singleton, add_zero,
      Finset.range_zero, Finset.sum_empty, le_refl]
  | d + 1, offset => by
    simp only [combineTree, FreeM.countQueries_bind]
    have ihL := countQueries_combineTree_le hk t l γ leaves d offset
    have ihR := countQueries_combineTree_le hk t l γ leaves d (offset + 2 ^ d)
    have hfft := countQueries_mdFftSumset_uniform_le hk ((2 ^ (d + 1) * 2 * γ * t) / l)
      ((combineTree k t l γ leaves d offset).eval honest)
      ((combineTree k t l γ leaves d (offset + 2 ^ d)).eval honest)
    have hleaf_split : ∑ j ∈ Finset.range (2 ^ (d + 1)), (leaves (offset + j)).countQueries honest =
        (∑ j ∈ Finset.range (2 ^ d), (leaves (offset + j)).countQueries honest) +
        ∑ j ∈ Finset.range (2 ^ d), (leaves (offset + 2 ^ d + j)).countQueries honest := by
      rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_assoc]
    have htree_split :
        ∑ r ∈ Finset.range (d + 1), 2 ^ (d + 1 - 1 - r) *
          (9 * k * 4 ^ k * ((2 ^ (r + 1) * 2 * γ * t) / l + 1) ^ k *
            (Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) + 2)) =
        2 * (∑ r ∈ Finset.range d, 2 ^ (d - 1 - r) *
          (9 * k * 4 ^ k * ((2 ^ (r + 1) * 2 * γ * t) / l + 1) ^ k *
            (Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) + 2))) +
        9 * k * 4 ^ k * ((2 ^ (d + 1) * 2 * γ * t) / l + 1) ^ k *
          (Nat.log 2 ((2 ^ (d + 1) * 2 * γ * t) / l + 1) + 2) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hexp : d - r = (d - 1 - r) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    omega

/-- One-sided soundness of `colorCodingLayer` on every coin realization. -/
theorem colorCodingLayer_sound (k : ℕ) (Z : Finset ℕ) (t l : ℕ) (δ : ℝ)
    (coins : LayerCoins k Z l δ) {v : Fin k → ℕ}
    (hv : v ∈ (colorCodingLayer k Z t l δ coins).eval honest) :
    HasKSubsetSum k Z v ∧ ∀ i, v i ≤ t := by
  classical
  rw [colorCodingLayer] at hv
  split_ifs at hv with hZ hdir
  · simp only [FreeM.eval_pure, mem_singleton] at hv
    subst hv
    exact ⟨hasKSubsetSum_zero k Z, fun _ ↦ Nat.zero_le t⟩
  · exact colorCoding_sound k Z t l δ coins.1 hv
  · simp only [FreeM.eval_bind, FreeM.eval_pure, mem_inter, mem_cube] at hv
    obtain ⟨hv_tree, hv_le⟩ := hv
    have hleaves : ∀ j (hj : j < layerM l δ), ∀ u ∈ (if hj' : j < layerM l δ then
          colorCoding k (bucket Z coins.2.1 ⟨j, hj'⟩) ((2 * layerGamma l δ * t) / l)
            (layerGamma l δ) (δ / (l : ℝ)) (coins.2.2 ⟨j, hj'⟩) else pure {0}).eval honest,
        HasKSubsetSum k (bucket Z coins.2.1 ⟨j, hj⟩) u := by
      intro j hj u hu
      simp only [hj, ↓reduceDIte] at hu
      exact (colorCoding_sound k _ _ _ _ _ hu).1
    have hK := combineTree_sound k t l (layerGamma l δ) Z coins.2.1 _ hleaves
      (layerHeight l δ) 0 (by simp only [zero_add, layerM, le_refl]) v hv_tree
    have hsub : bucketRange Z coins.2.1 (layerHeight l δ) 0 ⊆ Z :=
      Finset.biUnion_subset.mpr fun b _ ↦ bucket_subset Z coins.2.1 b
    exact ⟨hK.mono hsub, hv_le⟩

/-- Parameter bounds in the split branch (`¬ layerUseDirect l δ`) when `1 ≤ k`, `1 ≤ l`,
`0 < δ ≤ 1 / 2^(k+1)`. -/
theorem layer_split_params {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {δ : ℝ}
    (hδ : 0 < δ) (hδle : δ ≤ 1 / (2 : ℝ) ^ (k + 1)) (hndir : ¬ layerUseDirect l δ) :
    let L := Real.log ((l : ℝ) / δ) / Real.log 2
    4 ≤ l ∧ 4 ≤ L ∧ L ≤ (l : ℝ) ∧
    (l : ℝ) / L ≤ (layerM l δ : ℝ) ∧ (layerM l δ : ℝ) ≤ 2 * (l : ℝ) / L ∧
    (layerM l δ : ℝ) ≤ (l : ℝ) / 2 ∧
    6 * L ≤ (layerGamma l δ : ℝ) ∧ (layerGamma l δ : ℝ) ≤ 7 * L := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L : ℝ := Real.log ((l : ℝ) / δ) / Real.log 2
  have hLle : L ≤ (l : ℝ) := not_lt.mp hndir
  have hratio_ge : ∀ n : ℕ, n ≤ l → (n : ℝ) * (2 : ℝ) ^ (k + 1) ≤ (l : ℝ) / δ := by
    intro n hn
    rw [le_div_iff₀ hδ]
    have h1 : (n : ℝ) * ((2 : ℝ) ^ (k + 1) * δ) ≤ (n : ℝ) * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      have := (le_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).mp
        (by simpa only [one_div] using hδle : δ ≤ 1 / (2 : ℝ) ^ (k + 1))
      linarith
    have h2 : (n : ℝ) ≤ (l : ℝ) := by exact_mod_cast hn
    linarith
  have hpow2_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hl4 : 4 ≤ l := by
    by_contra hlt
    have hcases : l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (1 : ℝ) / δ := by
        have := hratio_ge 1 le_rfl; norm_num at this ⊢; linarith
      have hL2 : 2 ≤ L := by
        rw [le_div_iff₀ hlog2]
        have := Real.log_le_log (by positivity) h4
        rw [Real.log_pow] at this; push_cast at this; linarith
      norm_num at hLle; linarith
    · have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) / δ := by
        have := hratio_ge 2 le_rfl; norm_num at this ⊢; linarith
      have hL3 : 3 ≤ L := by
        rw [le_div_iff₀ hlog2]
        have := Real.log_le_log (by positivity) h8
        rw [Real.log_pow] at this; push_cast at this; linarith
      norm_num at hLle; linarith
    · have h12 : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) / δ := by
        have := hratio_ge 3 le_rfl; norm_num at this ⊢; linarith
      have hL3 : 3 < L := by
        rw [lt_div_iff₀ hlog2]
        have := Real.log_lt_log (by positivity) h12
        rw [Real.log_pow] at this; push_cast at this; linarith
      norm_num at hLle; linarith
  have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ (l : ℝ) / δ := by
    have := hratio_ge 4 hl4
    calc (2 : ℝ) ^ (4 : ℕ) = 4 * 4 := by norm_num
      _ ≤ 4 * (2 : ℝ) ^ (k + 1) := by linarith
      _ ≤ (l : ℝ) / δ := by simpa only [Nat.cast_ofNat] using this
  have hL4 : 4 ≤ L := by
    rw [le_div_iff₀ hlog2]
    have := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hLpos : 0 < L := by linarith
  set q : ℕ := Nat.ceil ((l : ℝ) / L)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle0 : (l : ℝ) / L ≤ 0 := Nat.ceil_eq_zero.mp h0
    have hpos : 0 < (l : ℝ) / L := div_pos (by exact_mod_cast hl) hLpos
    linarith)
  have hm_ge : (l : ℝ) / L ≤ (layerM l δ : ℝ) := by
    have h1 : (l : ℝ) / L ≤ (q : ℝ) := Nat.le_ceil _
    have h2 : q ≤ layerM l δ := Nat.le_pow_clog (by norm_num) q
    exact h1.trans (by exact_mod_cast h2)
  have hm_le : (layerM l δ : ℝ) ≤ 2 * (l : ℝ) / L := by
    rcases eq_or_lt_of_le hq1 with hq_eq | hq_ge2
    · have hm1 : layerM l δ = 1 := by
        simp only [layerM, layerHeight]
        change 2 ^ Nat.clog 2 q = 1
        rw [← hq_eq, Nat.clog_one_right, pow_zero]
      rw [hm1, Nat.cast_one]
      have hdiv1 : (1 : ℝ) ≤ (l : ℝ) / L := (one_le_div hLpos).mpr hLle
      rw [mul_div_assoc]
      linarith
    · have hclog_pos : 1 ≤ Nat.clog 2 q := by
        have h0 : Nat.clog 2 1 < Nat.clog 2 q := by
          rw [Nat.clog_one_right]
          by_contra hle0
          have hc0 : Nat.clog 2 q = 0 := by omega
          have := Nat.le_pow_clog (by norm_num : 1 < 2) q
          rw [hc0, pow_zero] at this; omega
        omega
      have hpred_lt : 2 ^ (Nat.clog 2 q - 1) < q := by
        by_contra hge
        push Not at hge
        have hcle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
        omega
      have hm_nat : layerM l δ ≤ 2 * (q - 1) := by
        change 2 ^ Nat.clog 2 q ≤ 2 * (q - 1)
        have hsplit : Nat.clog 2 q = (Nat.clog 2 q - 1) + 1 := by omega
        rw [hsplit, pow_succ]
        omega
      have hqm1_lt : ((q - 1 : ℕ) : ℝ) < (l : ℝ) / L :=
        Nat.lt_ceil.mp (by omega : q - 1 < q)
      have hmR : (layerM l δ : ℝ) ≤ 2 * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hm_nat
      rw [mul_div_assoc]
      linarith
  have hm_half : (layerM l δ : ℝ) ≤ (l : ℝ) / 2 := by
    refine hm_le.trans ?_
    rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]
    have : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
    nlinarith
  have hγ_ge : 6 * L ≤ (layerGamma l δ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hγ_le : (layerGamma l δ : ℝ) ≤ 7 * L := by
    rw [layerGamma, Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith) ?_
    exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  exact ⟨hl4, hL4, hLle, hm_ge, hm_le, hm_half, hγ_ge, hγ_le⟩

/-- **Success probability of Algorithm 5 (`ColorCodingLayer`, `main.tex` L488–515)**:
for any `l`-layer instance `(Z, t)` of positive integers, `δ ∈ (0, 1 / 2^(k+1)]`, and any
disjoint `Y_1, ..., Y_k ⊆ Z` with `Σ(Y_i) ≤ t`, `ColorCodingLayer` returns
`(Σ(Y_1), ..., Σ(Y_k))` with probability at least `1 - δ`. -/
theorem colorCodingLayer_prob_ge {k : ℕ} (hk : 1 ≤ k) {Z : Finset ℕ} {t l : ℕ} {δ : ℝ}
    (hpos : ∀ z ∈ Z, 0 < z) (hlayer : IsLayerInstance Z t l)
    (hδ : 0 < δ) (hδle : δ ≤ 1 / (2 : ℝ) ^ (k + 1))
    {Y : Fin k → Finset ℕ} (hsub : ∀ i, Y i ⊆ Z)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Y i) (Y j))) (hsum : ∀ i, (Y i).sum id ≤ t) :
    1 - δ ≤ ((colorCodingLayerLaw k Z t l δ).toOuterMeasure
      {S : Finset (Fin k → ℕ) | (fun i ↦ (Y i).sum id) ∈ S}).toReal := by
  classical
  have hcardY : ∀ i, (Y i).card ≤ l := fun i ↦
    hlayer.card_le_of_sum_le hpos (hsub i) (hsum i)
  have hl1 : 1 ≤ l := (isLayerInstance_iff.mp hlayer).1
  by_cases hZ : Z = ∅
  · have hYempty : ∀ i, Y i = ∅ := fun i ↦ Finset.subset_empty.mp (hZ ▸ hsub i)
    have hv0 : (fun i ↦ (Y i).sum id) = 0 := by ext i; rw [hYempty i]; simp
    have hlaw : colorCodingLayerLaw k Z t l δ = PMF.pure {0} := by
      simp only [colorCodingLayerLaw, colorCodingLayer, hZ, ↓reduceIte, FreeM.eval_pure]
      exact pmf_map_const _ _
    rw [hlaw, hv0]
    have hmem : ({0} : Finset (Fin k → ℕ)) ∈ {S : Finset (Fin k → ℕ) | (0 : Fin k → ℕ) ∈ S} :=
      mem_singleton_self 0
    simp only [PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_one]
    linarith
  · by_cases hdir : layerUseDirect l δ
    · have hlaw : colorCodingLayerLaw k Z t l δ = colorCodingLaw k Z t l δ := by
        rw [colorCodingLayerLaw, colorCodingLaw_eq, ← layerCoinsPMF_map_fst k Z l δ, PMF.map_comp]
        simp only [colorCodingLayer, hZ, hdir, ↓reduceIte]
        rfl
      rw [hlaw]
      exact colorCoding_prob_ge Z t l hδ hsub hdisj hsum hcardY
    · obtain ⟨hl4, hL4, hLle, hm_ge, hm_le, hm_half, hγ_ge, _⟩ :=
        layer_split_params hk hl1 hδ hδle hdir
      set L : ℝ := Real.log ((l : ℝ) / δ) / Real.log 2
      set m : ℕ := layerM l δ
      set γ : ℕ := layerGamma l δ
      set target : Fin k → ℕ := fun i ↦ (Y i).sum id
      have hfail_le : ((colorCodingLayerLaw k Z t l δ).toOuterMeasure
          {S : Finset (Fin k → ℕ) | target ∈ S}ᶜ).toReal ≤ δ := by
        have hlaw : colorCodingLayerLaw k Z t l δ =
            (layerSplitCoinsPMF k Z l δ).map (fun sc ↦
              ((combineTree k t l γ (fun j ↦ if hj : j < m then
                colorCoding k (bucket Z sc.1 ⟨j, hj⟩) ((2 * γ * t) / l) γ (δ / (l : ℝ))
                  (sc.2 ⟨j, hj⟩) else pure {0}) (layerHeight l δ) 0).eval honest) ∩ cube k t) := by
          simp only [colorCodingLayerLaw, colorCodingLayer, hZ, hdir, ↓reduceIte, FreeM.eval_bind,
            FreeM.eval_pure]
          rw [← layerCoinsPMF_map_snd k Z l δ, PMF.map_comp]
          rfl
        rw [hlaw, PMF.toOuterMeasure_map_apply, layerSplitCoinsPMF]
        let pre : Set (Z → Fin m) :=
          {h | ∀ (j : Fin m) (i : Fin k), (Y i ∩ bucket Z h j).card ≤ γ}
        let failure : Set (LayerSplitCoins k Z l δ) :=
          (fun sc ↦ ((combineTree k t l γ (fun j ↦ if hj : j < m then
              colorCoding k (bucket Z sc.1 ⟨j, hj⟩) ((2 * γ * t) / l) γ (δ / (l : ℝ))
                (sc.2 ⟨j, hj⟩) else pure {0}) (layerHeight l δ) 0).eval honest) ∩ cube k t) ⁻¹'
            {S : Finset (Fin k → ℕ) | target ∈ S}ᶜ
        have hstage1 : ((uniformHashPMF Z m).toOuterMeasure preᶜ).toReal ≤ δ / 2 := by
          have hcov : preᶜ ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin m × Fin k)),
              {h : Z → Fin m | 6 * L ≤ ((Y p.2 ∩ bucket Z h p.1).card : ℝ)} := by
            intro h hh
            simp only [pre, Set.mem_compl_iff, Set.mem_ofPred_eq] at hh
            push Not at hh
            obtain ⟨j, i, hgt⟩ := hh
            simp only [Set.mem_iUnion, mem_univ, Set.mem_ofPred_eq]
            refine ⟨(j, i), trivial, hγ_ge.trans (show (γ : ℝ) ≤ ((Y i ∩ bucket Z h j).card : ℝ) by
              exact_mod_cast hgt.le)⟩
          have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top (uniformHashPMF Z m) _)
            (MeasureTheory.measure_mono hcov)
          refine hmono.trans ((toOuterMeasure_biUnion_toReal_le _ _ _).trans ?_)
          have hterm : ∀ p : Fin m × Fin k,
              ((uniformHashPMF Z m).toOuterMeasure
                {h : Z → Fin m | 6 * L ≤ ((Y p.2 ∩ bucket Z h p.1).card : ℝ)}).toReal ≤
              ((l : ℝ) / δ)⁻¹ ^ 5 := by
            intro ⟨j, i⟩
            have hmean : ((Y i).card : ℝ) / (m : ℝ) ≤ L := by
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast NeZero.pos m
              have hLpos : 0 < L := by linarith
              calc ((Y i).card : ℝ) / (m : ℝ)
                  ≤ (l : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcardY i)
                    hm_pos.le
                _ ≤ (l : ℝ) / ((l : ℝ) / L) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg l) (div_pos (by exact_mod_cast hl1)
                      hLpos) hm_ge
                _ = L := by field_simp
            have hR1 : 1 ≤ (l : ℝ) / δ := by
              rw [one_le_div hδ]
              have hδ1 : δ ≤ 1 := hδle.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
              have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
              linarith
            exact (prob_bucket_card_ge_le Z (hsub i) j hmean).trans
              (exp_neg_25_div_7_le_inv_pow_five hR1)
          have hsum_le : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin k)),
              ((uniformHashPMF Z m).toOuterMeasure
                {h : Z → Fin m | 6 * L ≤ ((Y p.2 ∩ bucket Z h p.1).card : ℝ)}).toReal ≤
              (m : ℝ) * (k : ℝ) * (δ / (l : ℝ)) ^ 5 := by
            calc _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m × Fin k)), ((l : ℝ) / δ)⁻¹ ^ 5 :=
                  Finset.sum_le_sum fun p _ ↦ hterm p
              _ = ((m : ℝ) * (k : ℝ)) * (δ / (l : ℝ)) ^ 5 := by
                  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
                    nsmul_eq_mul, Nat.cast_mul, inv_div]
          refine hsum_le.trans ?_
          have hkd : (k : ℝ) * (δ / (l : ℝ)) ^ 4 ≤ 1 := by
            have hkl2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
            have hdl : δ / (l : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
              have hl1R : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
              calc δ / (l : ℝ) ≤ δ / 1 := div_le_div_of_nonneg_left hδ.le zero_lt_one hl1R
                _ = δ := div_one δ
                _ ≤ 1 / (2 : ℝ) ^ (k + 1) := hδle
                _ ≤ 1 / (2 : ℝ) ^ k :=
                    one_div_le_one_div_of_le (by positivity)
                      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
            calc (k : ℝ) * (δ / (l : ℝ)) ^ 4
                ≤ (2 : ℝ) ^ k * (1 / (2 : ℝ) ^ k) ^ 4 := by
                  gcongr
              _ = 1 / ((2 : ℝ) ^ k) ^ 3 := by
                  rw [one_div, inv_pow]; field_simp
              _ ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (one_le_pow₀ (by norm_num)))
          calc (m : ℝ) * (k : ℝ) * (δ / (l : ℝ)) ^ 5
              ≤ ((l : ℝ) / 2) * (k : ℝ) * (δ / (l : ℝ)) ^ 5 := by gcongr
            _ = ((k : ℝ) * (δ / (l : ℝ)) ^ 4) * (δ / 2) := by
                have hlne : (l : ℝ) ≠ 0 := by positivity
                field_simp
            _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hkd (by positivity)
            _ = δ / 2 := one_mul _
        have hstage2 : ∀ h ∈ (uniformHashPMF Z m).support, h ∈ pre →
            (((Cslib.Probability.PMF.pi fun j : Fin m ↦
                repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                  (colorCodingReps (δ / (l : ℝ)))).map fun hs ↦
                    (⟨h, hs⟩ : LayerSplitCoins k Z l δ)).toOuterMeasure
                failure).toReal ≤ δ / 2 := by
          intro h _ hpre
          rw [PMF.toOuterMeasure_map_apply]
          let bad : ∀ j : Fin m, Set (Fin (colorCodingReps (δ / (l : ℝ))) → bucket Z h j →
              Fin (colorCodingBuckets k γ)) := fun j ↦
            {hs_j | (fun i ↦ (Y i ∩ bucket Z h j).sum id) ∉
              (colorCoding k (bucket Z h j) ((2 * γ * t) / l) γ (δ / (l : ℝ)) hs_j).eval honest}
          have hcov2 : (fun hs ↦ (⟨h, hs⟩ : LayerSplitCoins k Z l δ)) ⁻¹' failure ⊆
              {hs | ∃ j : Fin m, hs j ∈ bad j} := by
            intro hs hfail_hs
            by_contra hnot_bad
            simp only [Set.mem_ofPred_eq, not_exists] at hnot_bad
            have hgood_leaves : ∀ j (hj : j < m),
                (fun i ↦ (Y i ∩ bucket Z h ⟨j, hj⟩).sum id) ∈
                  (if hj' : j < m then
                    colorCoding k (bucket Z h ⟨j, hj'⟩) ((2 * γ * t) / l) γ (δ / (l : ℝ))
                      (hs ⟨j, hj'⟩) else pure {0}).eval honest := by
              intro j hj
              simp only [hj, ↓reduceDIte]
              have hnb := hnot_bad ⟨j, hj⟩
              change ¬ ((fun i ↦ (Y i ∩ bucket Z h ⟨j, hj⟩).sum id) ∉
                (colorCoding k (bucket Z h ⟨j, hj⟩) ((2 * γ * t) / l) γ (δ / (l : ℝ))
                  (hs ⟨j, hj⟩)).eval honest) at hnb
              exact not_not.mp hnb
            have htree := (combineTree_complete hl1 Z h (fun z hz ↦ hlayer.elem_le hz) _ Y
              hgood_leaves hpre (layerHeight l δ) 0 (by simp only [zero_add, m, layerM, le_refl])).1
            have hbiU : bucketRange Z h (layerHeight l δ) 0 = Z := by
              have hf : (Finset.univ.filter fun b : Fin m ↦
                  0 ≤ b.val ∧ b.val < 0 + 2 ^ layerHeight l δ) = Finset.univ := by
                ext b
                simp only [mem_filter, mem_univ, Nat.zero_le, zero_add, true_and, iff_true]
                exact b.isLt
              rw [bucketRange, hf, biUnion_bucket]
            rw [hbiU] at htree
            have hinter : (fun i ↦ (Y i ∩ Z).sum id) = target := by
              ext i; rw [inter_eq_left.mpr (hsub i)]
            rw [hinter] at htree
            have hin_out : target ∈
                ((combineTree k t l γ _ (layerHeight l δ) 0).eval honest) ∩ cube k t :=
              mem_inter.mpr ⟨htree, mem_cube.mpr hsum⟩
            exact hfail_hs hin_out
          have hmono2 := ENNReal.toReal_mono (toOuterMeasure_ne_top
              (Cslib.Probability.PMF.pi fun j : Fin m ↦
                repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                  (colorCodingReps (δ / (l : ℝ)))) _)
            (MeasureTheory.measure_mono hcov2)
          refine hmono2.trans ((prob_pi_exists_le_sum _ bad).trans ?_)
          have hper_j : ∀ j : Fin m,
              ((repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                (colorCodingReps (δ / (l : ℝ)))).toOuterMeasure (bad j)).toReal ≤ δ / (l : ℝ) := by
            intro j
            have hsub_j : ∀ i, Y i ∩ bucket Z h j ⊆ bucket Z h j := fun _ ↦ inter_subset_right
            have hdisj_j : Pairwise (fun i₁ i₂ ↦ Disjoint (Y i₁ ∩ bucket Z h j)
                (Y i₂ ∩ bucket Z h j)) := fun i₁ i₂ hne ↦
              (hdisj hne).mono inter_subset_left inter_subset_left
            have hcard_j : ∀ i, (Y i ∩ bucket Z h j).card ≤ γ := hpre j
            have hsum_j : ∀ i, (Y i ∩ bucket Z h j).sum id ≤ (2 * γ * t) / l := by
              intro i
              have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
              have hreal : (((Y i ∩ bucket Z h j).sum id : ℕ) : ℝ) ≤ (2 * γ * t : ℝ) / (l : ℝ) := by
                calc (((Y i ∩ bucket Z h j).sum id : ℕ) : ℝ)
                    = ∑ z ∈ Y i ∩ bucket Z h j, (z : ℝ) := by simp only [Nat.cast_sum, id_eq]
                  _ ≤ ∑ _z ∈ Y i ∩ bucket Z h j, (2 * (t : ℝ) / (l : ℝ)) :=
                      Finset.sum_le_sum fun z hz ↦
                        hlayer.elem_le (bucket_subset Z h j (mem_inter.mp hz).2)
                  _ = ((Y i ∩ bucket Z h j).card : ℝ) * (2 * (t : ℝ) / (l : ℝ)) := by
                      simp only [sum_const, nsmul_eq_mul]
                  _ ≤ (γ : ℝ) * (2 * (t : ℝ) / (l : ℝ)) := by
                      gcongr; exact_mod_cast hcard_j i
                  _ = (2 * γ * t : ℝ) / (l : ℝ) := by ring
              have hmulN : (Y i ∩ bucket Z h j).sum id * l ≤ 2 * γ * t := by
                exact_mod_cast (le_div_iff₀ hlpos).mp hreal
              exact (Nat.le_div_iff_mul_le hl1).mpr hmulN
            have hlposR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
            have hsucc := colorCoding_prob_ge (bucket Z h j) ((2 * γ * t) / l) γ
              (div_pos hδ hlposR) hsub_j hdisj_j hsum_j hcard_j
            have hcompl := toOuterMeasure_toReal_add_compl
              (colorCodingLaw k (bucket Z h j) ((2 * γ * t) / l) γ (δ / (l : ℝ)))
              {S | (fun i ↦ (Y i ∩ bucket Z h j).sum id) ∈ S}
            have hmap_bad : (colorCodingLaw k (bucket Z h j) ((2 * γ * t) / l) γ
                (δ / (l : ℝ))).toOuterMeasure
                  {S | (fun i ↦ (Y i ∩ bucket Z h j).sum id) ∈ S}ᶜ =
                (repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                  (colorCodingReps (δ / (l : ℝ)))).toOuterMeasure (bad j) := by
              rw [colorCodingLaw_eq, PMF.toOuterMeasure_map_apply]; rfl
            rw [hmap_bad] at hcompl
            linarith
          calc ∑ j : Fin m, ((repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                  (colorCodingReps (δ / (l : ℝ)))).toOuterMeasure (bad j)).toReal
              ≤ ∑ _j : Fin m, (δ / (l : ℝ)) := Finset.sum_le_sum fun j _ ↦ hper_j j
            _ = (m : ℝ) * (δ / (l : ℝ)) := by
                simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ((l : ℝ) / 2) * (δ / (l : ℝ)) := by gcongr
            _ = δ / 2 := by
                have hlne : (l : ℝ) ≠ 0 := by positivity
                field_simp
        have hbind := toOuterMeasure_bind_failure_toReal_le (uniformHashPMF Z m) _ pre failure
          (by positivity : 0 ≤ δ / 2) hstage2
        linarith
      have hcompl := toOuterMeasure_toReal_add_compl (colorCodingLayerLaw k Z t l δ)
        {S : Finset (Fin k → ℕ) | target ∈ S}
      linarith

/-- Binary-tree query bound helper for `lemma_colorCodingLayer` (factored to avoid `set`
unfolding overhead). -/
private theorem layer_tree_sum_bound {k t l γ d : ℕ} {δ : ℝ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hl : 1 ≤ l)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hcap0 : 1 ≤ (2 * γ * t) / l)
    (hL4 : 4 ≤ Real.log ((l : ℝ) / δ) / Real.log 2)
    (hm_le : ((2 ^ d : ℕ) : ℝ) ≤ 2 * (l : ℝ) / (Real.log ((l : ℝ) / δ) / Real.log 2))
    (hγ_le : (γ : ℝ) ≤ 7 * (Real.log ((l : ℝ) / δ) / Real.log 2)) :
    ∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
        (9 * (k : ℝ) * 4 ^ k * ((((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) + 1) ^ k *
          ((Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) + 2)) ≤
      (9 * (k : ℝ) * 4 ^ k * 2 ^ k * ((2 / Real.log 2 + 6) * (Real.log 28 + 1)) *
        (2 * 28 ^ k * (1 / Real.log 2) + 2 * 28 ^ k)) *
      (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
        (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_log2 : 0 < 1 / Real.log 2 := div_pos zero_lt_one hlog2
  have hlogt0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  have hlogld0 : 0 ≤ Real.log ((l : ℝ) / δ) := by
    refine Real.log_nonneg ((one_le_div hδ).mpr ?_)
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  let L : ℝ := Real.log ((l : ℝ) / δ) / Real.log 2
  have hLpos : 0 < L := by linarith
  have hL_le_log : L ≤ (1 / Real.log 2) * (Real.log ((l : ℝ) / δ) + 1) := by
    simp only [L]
    rw [div_eq_mul_inv, ← one_div, mul_comm]
    have : 0 ≤ 1 / Real.log 2 := hinv_log2.le
    nlinarith
  let Klog28 : ℝ := (2 / Real.log 2 + 6) * (Real.log 28 + 1)
  have hcap_r_pos : ∀ r, 1 ≤ (2 ^ (r + 1) * 2 * γ * t) / l := fun r ↦
    hcap0.trans (Nat.div_le_div_right (by
      have h2r : 1 ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
      calc 2 * γ * t = 1 * 2 * γ * t := by ring
        _ ≤ 2 ^ (r + 1) * 2 * γ * t := by gcongr))
  have hcap_r_le_28t : ∀ r < d, (2 ^ (r + 1) * 2 * γ * t) / l ≤ 28 * t := by
    intro r hr
    have h2le : (2 : ℝ) ^ (r + 1) ≤ ((2 ^ d : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : r + 1 ≤ d)
    have hreal : (((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) ≤ 28 * (t : ℝ) := by
      calc (((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ)
          ≤ (2 ^ (r + 1) * 2 * γ * t : ℝ) / (l : ℝ) := by
            exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 2 ^ (r + 1) * 2 * γ * t) (n := l)
        _ ≤ ((2 ^ d : ℕ) : ℝ) * 2 * (7 * L) * (t : ℝ) / (l : ℝ) := by gcongr
        _ ≤ (2 * (l : ℝ) / L) * 2 * (7 * L) * (t : ℝ) / (l : ℝ) := by gcongr
        _ = 28 * (t : ℝ) := by
            have hlne : (l : ℝ) ≠ 0 := by positivity
            field_simp; ring
    exact_mod_cast hreal
  have hlog_r : ∀ r < d,
      (Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) + 2 ≤
        Klog28 * (Real.log (t : ℝ) + 1) := by
    intro r hr
    have hmono : (Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) ≤
        (Nat.log 2 (28 * t + 1) : ℝ) := by
      exact_mod_cast Nat.log_mono_right (Nat.add_le_add_right (hcap_r_le_28t r hr) 1)
    have h1 := natLog_succ_add_two_le (by omega : 1 ≤ 28 * t)
    have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have h2 : Real.log ((28 * t : ℕ) : ℝ) + 1 ≤ (Real.log 28 + 1) * (Real.log (t : ℝ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) ht_ne]
      have hlog28 : 0 ≤ Real.log 28 := Real.log_nonneg (by norm_num)
      nlinarith
    have hpos2 : 0 ≤ 2 / Real.log 2 + 6 := by positivity
    calc (Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) + 2
        ≤ (Nat.log 2 (28 * t + 1) : ℝ) + 2 := by linarith
      _ ≤ (2 / Real.log 2 + 6) * (Real.log ((28 * t : ℕ) : ℝ) + 1) := h1
      _ ≤ (2 / Real.log 2 + 6) * ((Real.log 28 + 1) * (Real.log (t : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h2 hpos2
      _ = Klog28 * (Real.log (t : ℝ) + 1) := by simp only [Klog28]; ring
  have hterm_r : ∀ r ∈ Finset.range d,
      (2 : ℝ) ^ (d - 1 - r) *
        (9 * (k : ℝ) * 4 ^ k * ((((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) + 1) ^ k *
          ((Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) + 2)) ≤
      (9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog28 * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1)) *
        ((2 : ℝ) ^ d * (14 * L / (l : ℝ)) ^ k * ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) := by
    intro r hr
    have hrd : r < d := Finset.mem_range.mp hr
    have hcp1 : ((((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) + 1) ^ k ≤
        2 ^ k * ((2 : ℝ) ^ (r + 1) * (14 * L / (l : ℝ)) * (t : ℝ)) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have hge1 : (1 : ℝ) ≤ (((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) := by
        exact_mod_cast hcap_r_pos r
      have hle_r : (((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (r + 1) * (14 * L / (l : ℝ)) * (t : ℝ) := by
        calc (((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ)
            ≤ (2 ^ (r + 1) * 2 * γ * t : ℝ) / (l : ℝ) := by
              exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 2 ^ (r + 1) * 2 * γ * t) (n := l)
          _ ≤ (2 : ℝ) ^ (r + 1) * 2 * (7 * L) * (t : ℝ) / (l : ℝ) := by gcongr
          _ = (2 : ℝ) ^ (r + 1) * (14 * L / (l : ℝ)) * (t : ℝ) := by ring
      linarith
    have h2split := two_pow_tree_split hk hrd
    calc (2 : ℝ) ^ (d - 1 - r) *
          (9 * (k : ℝ) * 4 ^ k * ((((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) + 1) ^ k *
            ((Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) + 2))
        ≤ (2 : ℝ) ^ (d - 1 - r) *
          (9 * (k : ℝ) * 4 ^ k *
            (2 ^ k * ((2 : ℝ) ^ (r + 1) * (14 * L / (l : ℝ)) * (t : ℝ)) ^ k) *
            (Klog28 * (Real.log (t : ℝ) + 1))) := by
          have hlr := hlog_r r hrd
          gcongr
      _ = (9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog28 * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1)) *
            (((2 : ℝ) ^ (d - 1 - r) * ((2 : ℝ) ^ (r + 1)) ^ k) * (14 * L / (l : ℝ)) ^ k) := by
          rw [mul_pow, mul_pow]; ring
      _ = (9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog28 * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1)) *
            ((2 : ℝ) ^ d * (14 * L / (l : ℝ)) ^ k * ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) := by
          rw [h2split]; ring
  have hsum_tree : (∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
        (9 * (k : ℝ) * 4 ^ k * ((((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) + 1) ^ k *
          ((Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) + 2))) ≤
      (9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog28 * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1)) *
        ((2 : ℝ) ^ d * (14 * L / (l : ℝ)) ^ k *
          ∑ r ∈ Finset.range d, ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) := by
    calc _ ≤ ∑ r ∈ Finset.range d,
          (9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog28 * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1)) *
            ((2 : ℝ) ^ d * (14 * L / (l : ℝ)) ^ k * ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) :=
          Finset.sum_le_sum hterm_r
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine hsum_tree.trans ?_
  have h2d_le : (2 : ℝ) ^ d ≤ 2 * (l : ℝ) / L := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm_le
  have hmL : (2 : ℝ) ^ d * (14 * L / (l : ℝ)) ≤ 28 := by
    have hlne : (l : ℝ) ≠ 0 := by positivity
    calc (2 : ℝ) ^ d * (14 * L / (l : ℝ))
        ≤ (2 * (l : ℝ) / L) * (14 * L / (l : ℝ)) := by gcongr
      _ = 28 := by field_simp; ring
  have hgeom_bound : (2 : ℝ) ^ d * (14 * L / (l : ℝ)) ^ k *
        (∑ r ∈ Finset.range d, ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) ≤
      (2 * 28 ^ k * (1 / Real.log 2) + 2 * 28 ^ k) *
        (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, pow_zero, one_pow, sum_const, card_range, nsmul_eq_mul,
        mul_one, pow_one, div_one]
      have hd_le_L : (d : ℝ) ≤ L := by
        have h2d_le_l : (2 : ℝ) ^ d ≤ (l : ℝ) := by
          have h1 : 2 * (l : ℝ) / L ≤ (l : ℝ) := by
            rw [div_le_iff₀ hLpos]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
          exact h2d_le.trans h1
        have hlog_d : (d : ℝ) * Real.log 2 ≤ Real.log (l : ℝ) := by
          have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ d) h2d_le_l
          rwa [Real.log_pow] at this
        have hlogl_le : Real.log (l : ℝ) ≤ Real.log ((l : ℝ) / δ) :=
          Real.log_le_log (by exact_mod_cast hl)
            ((le_div_iff₀ hδ).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) l]))
        simp only [L]; rw [le_div_iff₀ hlog2]; linarith
      have hL_le_cube : L ≤ (1 / Real.log 2) * (Real.log ((l : ℝ) / δ) + 1) ^ 3 := by
        have h1 : (1 : ℝ) ≤ Real.log ((l : ℝ) / δ) + 1 := by linarith
        have hcube : Real.log ((l : ℝ) / δ) + 1 ≤ (Real.log ((l : ℝ) / δ) + 1) ^ 3 := by
          calc Real.log ((l : ℝ) / δ) + 1 = (Real.log ((l : ℝ) / δ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log ((l : ℝ) / δ) + 1) ^ 3 := pow_le_pow_right₀ h1 (by omega)
        exact hL_le_log.trans (mul_le_mul_of_nonneg_left hcube hinv_log2.le)
      have h28 : (2 : ℝ) ^ d * (14 * L / (l : ℝ)) * (d : ℝ) ≤
          28 * ((1 / Real.log 2) * (Real.log ((l : ℝ) / δ) + 1) ^ 3) :=
        mul_le_mul hmL (hd_le_L.trans hL_le_cube) (Nat.cast_nonneg d) (by norm_num)
      have hnonneg : 0 ≤ (Real.log ((l : ℝ) / δ) + 1) ^ 3 := by positivity
      have hpos_il : 0 ≤ 1 / Real.log 2 := hinv_log2.le
      nlinarith
    · have hgeom := sum_geom_two_pow_le hk2 d
      have hm_pow : ((2 : ℝ) ^ (k - 1)) ^ d = ((2 : ℝ) ^ d) ^ (k - 1) := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have hmul_m : (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ (k - 1) = ((2 : ℝ) ^ d) ^ k := by
        rw [← pow_succ']; congr 1; omega
      have hle2 : (2 : ℝ) ^ d * (14 * L / (l : ℝ)) ^ k *
          (∑ r ∈ Finset.range d, ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) ≤ 2 * 28 ^ k := by
        calc _ ≤ (2 : ℝ) ^ d * (14 * L / (l : ℝ)) ^ k * (2 * ((2 : ℝ) ^ d) ^ (k - 1)) := by
              rw [← hm_pow]; gcongr
          _ = 2 * ((2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ (k - 1) * (14 * L / (l : ℝ)) ^ k) := by ring
          _ = 2 * ((2 : ℝ) ^ d * (14 * L / (l : ℝ))) ^ k := by rw [hmul_m, mul_pow]
          _ ≤ 2 * 28 ^ k := by gcongr
      have hfrac0 : 0 ≤ (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1) := by positivity
      have h28pos : 0 ≤ 2 * (28 : ℝ) ^ k := by positivity
      have h1 : 2 * (28 : ℝ) ^ k ≤ 2 * 28 ^ k * (1 / Real.log 2) + 2 * 28 ^ k := by
        linarith [mul_nonneg h28pos hinv_log2.le]
      calc _ ≤ (2 * 28 ^ k) * 1 := by linarith
        _ ≤ (2 * 28 ^ k * (1 / Real.log 2) + 2 * 28 ^ k) *
              (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) :=
            mul_le_mul h1 (by linarith) zero_le_one (by linarith)
  have hK28_pos : 0 ≤ Klog28 := by
    have : 0 ≤ Real.log 28 := Real.log_nonneg (by norm_num)
    simp only [Klog28]; positivity
  calc (9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog28 * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1)) *
        ((2 : ℝ) ^ d * (14 * L / (l : ℝ)) ^ k *
          ∑ r ∈ Finset.range d, ((2 : ℝ) ^ (k - 1)) ^ (r + 1))
      ≤ (9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog28 * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1)) *
        ((2 * 28 ^ k * (1 / Real.log 2) + 2 * 28 ^ k) *
          (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1))) := by gcongr
    _ = (9 * (k : ℝ) * 4 ^ k * 2 ^ k * ((2 / Real.log 2 + 6) * (Real.log 28 + 1)) *
          (2 * 28 ^ k * (1 / Real.log 2) + 2 * 28 ^ k)) *
        (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
          (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
        simp only [Klog28]; ring

/-- **Section 3.2.2 Lemma (Repaired, `main.tex` L513–515)**:
Given an `l`-layer instance `(Z, t)` of positive integers (`1 ≤ t`) and `δ ∈ (0, 1 / 2^(k+1)]`,
Algorithm 5 (`colorCodingLayer`) is one-sided sound, captures every disjoint `k`-subset sum
`≤ t` with probability `≥ 1 - δ`, and executes
`O_k(t^k (log t + 1) (1 + (log(l/δ) + 1)^{k+2} / l^{k-1}))` arithmetic queries on every coin
realization. -/
theorem lemma_colorCodingLayer {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (t l : ℕ) (δ : ℝ),
      (∀ z ∈ Z, 0 < z) → IsLayerInstance Z t l → 1 ≤ t →
      0 < δ → δ ≤ 1 / (2 : ℝ) ^ (k + 1) →
        (∀ S ∈ (colorCodingLayerLaw k Z t l δ).support, ∀ v ∈ S,
          HasKSubsetSum k Z v ∧ ∀ i, v i ≤ t) ∧
        (∀ Y : Fin k → Finset ℕ, (∀ i, Y i ⊆ Z) →
          Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) → (∀ i, (Y i).sum id ≤ t) →
          1 - δ ≤ ((colorCodingLayerLaw k Z t l δ).toOuterMeasure
            {S | (fun i ↦ (Y i).sum id) ∈ S}).toReal) ∧
        (∀ coins, ((colorCodingLayer k Z t l δ coins).countQueries honest : ℝ) ≤
          C * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1))) := by
  classical
  obtain ⟨Ccc, hCcc_pos, hCcc⟩ := lemma_colorCoding hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_log2 : 0 < 1 / Real.log 2 := div_pos zero_lt_one hlog2
  set Klog28 : ℝ := (2 / Real.log 2 + 6) * (Real.log 28 + 1)
  set Klog14 : ℝ := Real.log 14 + 1
  set Cdir : ℝ := Ccc * (1 / Real.log 2) ^ (k + 1)
  set Cleaves : ℝ := Ccc * 2 * 49 * 2 * 14 ^ k * (1 / Real.log 2) ^ (k + 2) * Klog14
  set Ctree : ℝ := 9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog28 *
      (2 * 28 ^ k * (1 / Real.log 2) + 2 * 28 ^ k)
  set C₀ : ℝ := max Cdir (Cleaves + Ctree)
  have hC₀_pos : 0 < C₀ := by
    have : 0 < Cdir := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun Z t l δ hpos hlayer ht hδ hδle ↦ ?_⟩
  have hl1 : 1 ≤ l := (isLayerInstance_iff.mp hlayer).1
  have hδ1 : δ ≤ 1 := hδle.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
  have hlogt0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  have hlogd0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hlogld0 : 0 ≤ Real.log ((l : ℝ) / δ) := by
    refine Real.log_nonneg ((one_le_div hδ).mpr ?_)
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
    linarith
  refine ⟨fun S hS v hv ↦ ?_,
    fun Y hsub hdisj hsum ↦ colorCodingLayer_prob_ge hk hpos hlayer hδ hδle hsub hdisj hsum,
    fun coins ↦ ?_⟩
  · simp only [colorCodingLayerLaw, PMF.mem_support_map_iff] at hS
    obtain ⟨c, _, rfl⟩ := hS
    exact colorCodingLayer_sound k Z t l δ c hv
  · rw [colorCodingLayer]
    split_ifs with hZ hdir
    · simp only [FreeM.countQueries_pure, Nat.cast_zero]
      positivity
    · have hq := (hCcc Z t l δ ht hl1 hδ hδ1).2.2 coins.1
      have hl_lt : (l : ℝ) ≤ (1 / Real.log 2) * (Real.log ((l : ℝ) / δ) + 1) := by
        have h1 : (l : ℝ) < Real.log ((l : ℝ) / δ) / Real.log 2 := hdir
        rw [div_eq_mul_inv, ← one_div, mul_comm] at h1
        have : (1 / Real.log 2) * Real.log ((l : ℝ) / δ) ≤
            (1 / Real.log 2) * (Real.log ((l : ℝ) / δ) + 1) := by
          nlinarith
        linarith
      have hlog_mono : Real.log (1 / δ) + 1 ≤ Real.log ((l : ℝ) / δ) + 1 := by
        have : 1 / δ ≤ (l : ℝ) / δ := div_le_div_of_nonneg_right (by exact_mod_cast hl1) hδ.le
        linarith [Real.log_le_log (by positivity) this]
      have hlk : (l : ℝ) ^ 2 * (Real.log (1 / δ) + 1) ≤
          (1 / Real.log 2) ^ (k + 1) *
            ((Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
        have hl_pow : (l : ℝ) ^ 2 = (l : ℝ) ^ (k + 1) / (l : ℝ) ^ (k - 1) := by
          rw [eq_div_iff (by positivity : (l : ℝ) ^ (k - 1) ≠ 0), ← pow_add]
          congr 1; omega
        rw [hl_pow]
        have hpow_l : (l : ℝ) ^ (k + 1) ≤
            (1 / Real.log 2) ^ (k + 1) * (Real.log ((l : ℝ) / δ) + 1) ^ (k + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg l) hl_lt (k + 1)
        calc (l : ℝ) ^ (k + 1) / (l : ℝ) ^ (k - 1) * (Real.log (1 / δ) + 1)
            ≤ ((1 / Real.log 2) ^ (k + 1) * (Real.log ((l : ℝ) / δ) + 1) ^ (k + 1)) /
                (l : ℝ) ^ (k - 1) * (Real.log ((l : ℝ) / δ) + 1) := by gcongr
          _ = (1 / Real.log 2) ^ (k + 1) *
                ((Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
                rw [pow_succ]; ring
      have hCdir_le : Cdir ≤ C₀ := le_max_left _ _
      have hfrac0 : 0 ≤ (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1) := by
        positivity
      calc ((colorCoding k Z t l δ coins.1).countQueries honest : ℝ)
          ≤ Ccc * ((l : ℝ) ^ 2 * (Real.log (1 / δ) + 1)) * (t : ℝ) ^ k *
              (Real.log (t : ℝ) + 1) := by linarith
        _ ≤ Ccc * ((1 / Real.log 2) ^ (k + 1) *
              ((Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1))) *
              (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) := by gcongr
        _ = Cdir * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              ((Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
              simp only [Cdir]; ring
        _ ≤ C₀ * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
              gcongr; linarith
    · obtain ⟨hl4, hL4, hLle, hm_ge, hm_le, _, hγ_ge, hγ_le⟩ :=
        layer_split_params hk hl1 hδ hδle hdir
      set L : ℝ := Real.log ((l : ℝ) / δ) / Real.log 2
      set m : ℕ := layerM l δ
      set γ : ℕ := layerGamma l δ
      set d : ℕ := layerHeight l δ
      have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZ
      obtain ⟨z₀, hz₀⟩ := hZne
      have hl_le_2t : l ≤ 2 * t := by
        have h1 : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hpos z₀ hz₀
        have h2 : (z₀ : ℝ) ≤ 2 * (t : ℝ) / (l : ℝ) := hlayer.elem_le hz₀
        have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
        have : (l : ℝ) ≤ 2 * (t : ℝ) := by
          have := (le_div_iff₀ hlpos).mp (h1.trans h2); linarith
        exact_mod_cast this
      have hγ1 : 1 ≤ γ := le_max_left 1 _
      have hcap0_pos : 1 ≤ (2 * γ * t) / l := by
        refine (Nat.le_div_iff_mul_le hl1).mpr ?_
        calc 1 * l = l := one_mul l
          _ ≤ 2 * t := hl_le_2t
          _ = 2 * 1 * t := by ring
          _ ≤ 2 * γ * t := by gcongr
      have hL_le_log : L ≤ (1 / Real.log 2) * (Real.log ((l : ℝ) / δ) + 1) := by
        simp only [L]
        rw [div_eq_mul_inv, ← one_div, mul_comm]
        have : 0 ≤ 1 / Real.log 2 := hinv_log2.le
        nlinarith
      have hL_ge_half : (Real.log ((l : ℝ) / δ) + 1) ≤ 2 * L := by
        have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have h1 : Real.log ((l : ℝ) / δ) ≤ L := by
          simp only [L]
          rw [le_div_iff₀ hlog2]
          nlinarith
        linarith
      have hcap0_le : (((2 * γ * t) / l : ℕ) : ℝ) ≤ 14 * L * (t : ℝ) / (l : ℝ) := by
        calc (((2 * γ * t) / l : ℕ) : ℝ) ≤ (2 * γ * t : ℝ) / (l : ℝ) := by
              exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 2 * γ * t) (n := l)
          _ ≤ 2 * (7 * L) * (t : ℝ) / (l : ℝ) := by gcongr
          _ = 14 * L * (t : ℝ) / (l : ℝ) := by ring
      have hcap0_le_14t : (((2 * γ * t) / l : ℕ) : ℝ) ≤ 14 * (t : ℝ) := by
        refine hcap0_le.trans ?_
        rw [div_le_iff₀ (by exact_mod_cast hl1 : (0 : ℝ) < (l : ℝ))]
        have : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
        nlinarith
      simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
      let leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)) := fun j ↦
        if hj : j < m then
          colorCoding k (bucket Z coins.2.1 ⟨j, hj⟩) ((2 * γ * t) / l) γ (δ / (l : ℝ))
            (coins.2.2 ⟨j, hj⟩)
        else pure {0}
      have htree_nat := countQueries_combineTree_le hk t l γ leaves d 0
      have htreeR : ((combineTree k t l γ leaves d 0).countQueries honest : ℝ) ≤
          (∑ j ∈ Finset.range m, ((leaves j).countQueries honest : ℝ)) +
          ∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
            (9 * (k : ℝ) * 4 ^ k * ((((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) + 1) ^ k *
              ((Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) + 2)) := by
        have hcast : ((combineTree k t l γ leaves d 0).countQueries honest : ℝ) ≤
            (∑ j ∈ Finset.range (2 ^ d), ((leaves (0 + j)).countQueries honest : ℝ)) +
            ∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
              (9 * (k : ℝ) * 4 ^ k * ((((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) + 1) ^ k *
                ((Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) + 2)) := by
          exact_mod_cast htree_nat
        simpa only [zero_add, m, layerM, d] using hcast
      have hleaves_bound : (∑ j ∈ Finset.range m, ((leaves j).countQueries honest : ℝ)) ≤
          Cleaves * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            ((Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
        have hδl_pos : 0 < δ / (l : ℝ) := div_pos hδ (by exact_mod_cast hl1)
        have hδl_le1 : δ / (l : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast hl1)).mpr (hδ1.trans (by exact_mod_cast hl1))
        have hlog_cap0 : Real.log (((2 * γ * t) / l : ℕ) : ℝ) + 1 ≤
            Klog14 * (Real.log (t : ℝ) + 1) := by
          have h1 : Real.log (((2 * γ * t) / l : ℕ) : ℝ) ≤ Real.log (14 * (t : ℝ)) :=
            Real.log_le_log (by exact_mod_cast hcap0_pos) hcap0_le_14t
          have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
          rw [Real.log_mul (by norm_num) ht_ne] at h1
          have hlog14_pos : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
          simp only [Klog14]; nlinarith
        have hper_leaf : ∀ j ∈ Finset.range m, ((leaves j).countQueries honest : ℝ) ≤
            Ccc * (7 * L) ^ 2 * (2 * L) * (14 * L * (t : ℝ) / (l : ℝ)) ^ k *
              (Klog14 * (Real.log (t : ℝ) + 1)) := by
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          simp only [leaves, hjm, ↓reduceDIte]
          have hq := (hCcc (bucket Z coins.2.1 ⟨j, hjm⟩) ((2 * γ * t) / l) γ (δ / (l : ℝ))
            hcap0_pos hγ1 hδl_pos hδl_le1).2.2 (coins.2.2 ⟨j, hjm⟩)
          have h1dl : 1 / (δ / (l : ℝ)) = (l : ℝ) / δ := by field_simp
          rw [h1dl] at hq
          have hLpos : 0 ≤ L := by linarith
          refine hq.trans ?_
          gcongr
        have hsum_m : (∑ j ∈ Finset.range m, ((leaves j).countQueries honest : ℝ)) ≤
            (2 * (l : ℝ) / L) * (Ccc * (7 * L) ^ 2 * (2 * L) * (14 * L * (t : ℝ) / (l : ℝ)) ^ k *
              (Klog14 * (Real.log (t : ℝ) + 1))) := by
          calc _ ≤ ∑ _j ∈ Finset.range m, (Ccc * (7 * L) ^ 2 * (2 * L) *
                  (14 * L * (t : ℝ) / (l : ℝ)) ^ k * (Klog14 * (Real.log (t : ℝ) + 1))) :=
                Finset.sum_le_sum hper_leaf
            _ = (m : ℝ) * (Ccc * (7 * L) ^ 2 * (2 * L) * (14 * L * (t : ℝ) / (l : ℝ)) ^ k *
                  (Klog14 * (Real.log (t : ℝ) + 1))) := by
                simp only [sum_const, card_range, nsmul_eq_mul]
            _ ≤ (2 * (l : ℝ) / L) * _ := by gcongr
        refine hsum_m.trans ?_
        have hLpos : 0 < L := by linarith
        have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
        have hrew : (2 * (l : ℝ) / L) * (Ccc * (7 * L) ^ 2 * (2 * L) *
              (14 * L * (t : ℝ) / (l : ℝ)) ^ k * (Klog14 * (Real.log (t : ℝ) + 1))) =
            (Ccc * 2 * 49 * 2 * 14 ^ k * Klog14) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              (L ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
          have hl_split : (l : ℝ) / (l : ℝ) ^ k = 1 / (l : ℝ) ^ (k - 1) := by
            rw [div_eq_div_iff (pow_ne_zero k hlpos.ne') (pow_ne_zero (k - 1) hlpos.ne'), one_mul,
              ← pow_succ']
            congr 1; omega
          rw [div_pow, mul_pow, mul_pow, mul_pow]
          have hL_pow : L ^ 2 * L * L ^ k / L = L ^ (k + 2) := by
            rw [show k + 2 = 2 + k by omega, pow_add]; field_simp
          calc (2 * (l : ℝ) / L) * (Ccc * (7 ^ 2 * L ^ 2) * (2 * L) *
                (14 ^ k * L ^ k * (t : ℝ) ^ k / (l : ℝ) ^ k) * (Klog14 * (Real.log (t : ℝ) + 1)))
              = (Ccc * 2 * 49 * 2 * 14 ^ k * Klog14) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
                  ((L ^ 2 * L * L ^ k / L) * ((l : ℝ) / (l : ℝ) ^ k)) := by ring
            _ = (Ccc * 2 * 49 * 2 * 14 ^ k * Klog14) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
                  (L ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
                rw [hL_pow, hl_split, mul_one_div]
        rw [hrew]
        have hLpow_le : L ^ (k + 2) ≤
            (1 / Real.log 2) ^ (k + 2) * (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hLpos.le hL_le_log (k + 2)
        calc (Ccc * 2 * 49 * 2 * 14 ^ k * Klog14) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              (L ^ (k + 2) / (l : ℝ) ^ (k - 1))
            ≤ (Ccc * 2 * 49 * 2 * 14 ^ k * Klog14) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              (((1 / Real.log 2) ^ (k + 2) * (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2)) /
                (l : ℝ) ^ (k - 1)) := by gcongr
          _ = Cleaves * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              ((Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
              simp only [Cleaves]; ring
      have htree_bound : (∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
            (9 * (k : ℝ) * 4 ^ k * ((((2 ^ (r + 1) * 2 * γ * t) / l : ℕ) : ℝ) + 1) ^ k *
              ((Nat.log 2 ((2 ^ (r + 1) * 2 * γ * t) / l + 1) : ℝ) + 2))) ≤
          Ctree * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) :=
        layer_tree_sum_bound hk ht hl1 hδ hδ1 hcap0_pos hL4 hm_le hγ_le
      have hC_sum : Cleaves + Ctree ≤ C₀ := le_max_right _ _
      have hfactor_nonneg : 0 ≤ (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
          (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by positivity
      have hCleaves_nonneg : 0 ≤ Cleaves := by
        have : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
        simp only [Cleaves, Klog14]; positivity
      have hCleaves_le : Cleaves * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            ((Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) ≤
          Cleaves * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by
        refine mul_le_mul_of_nonneg_left (by linarith) ?_
        exact mul_nonneg (mul_nonneg hCleaves_nonneg (by positivity)) (by linarith)
      have hsum_both : ((combineTree k t l γ leaves d 0).countQueries honest : ℝ) ≤
          (Cleaves + Ctree) * ((t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1))) := by
        have h1 := htreeR.trans (add_le_add (hleaves_bound.trans hCleaves_le) htree_bound)
        linarith
      calc ((combineTree k t l γ leaves d 0).countQueries honest : ℝ)
          ≤ (Cleaves + Ctree) * ((t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1))) := hsum_both
        _ ≤ C₀ * ((t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1))) :=
            mul_le_mul_of_nonneg_right hC_sum hfactor_nonneg
        _ = C₀ * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              (1 + (Real.log ((l : ℝ) / δ) + 1) ^ (k + 2) / (l : ℝ) ^ (k - 1)) := by ring

end Papers.arxiv_2112_04244
