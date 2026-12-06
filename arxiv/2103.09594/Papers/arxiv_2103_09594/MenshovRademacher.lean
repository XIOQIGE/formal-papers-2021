module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safari Mukeru, "Some applications of the
   Menshov-Rademacher theorem", arXiv:2103.09594, https://arxiv.org/abs/2103.09594, DOI:
   https://doi.org/10.5802/crmath.225. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09594.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Generalized Menshov–Rademacher Inequality and Convergence Theorem

Formalization of Sections 2 and 3 (Lemma 1 and Theorem 1) of Safari Mukeru,
*Some applications of the Menshov–Rademacher theorem* (`arXiv:2103.09594`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.09594».maximal_sq_le_pow_two`: dyadic maximal `L²` inequality for `N = 2 ^ r`
  with constant `(r + 1) ^ 2`.
- `Papers.«arxiv-2103.09594».maximal_sq_le_pow_two_sub_one`: sharp dyadic maximal `L²` inequality
  for `N = 2 ^ r - 1` (`1 ≤ r`) with constant `r ^ 2`.
- `Papers.«arxiv-2103.09594».lemma1_maximal_sq_le`: general finite maximal `L²` inequality
  (Lemma 1) with constant `(2 + log₂ N) ^ 2`.
- `Papers.«arxiv-2103.09594».theorem1_lintegral_maximal_sq_le`: extended-nonnegative maximal
  inequality with sharp constant `8`.
- `Papers.«arxiv-2103.09594».theorem1_ae_convergent_and_maximal_bound`: almost everywhere
  convergence and `L²` maximal bound for `L²` random sequences (general form of Theorem 1).
- `Papers.«arxiv-2103.09594».theorem1_unit_second_moment`: Theorem 1 stated directly under the
  unit second-moment hypothesis `𝔼[‖X_n‖^2] = 1`.
- `Papers.«arxiv-2103.09594».theorem1_nonvacuous_witness`: explicit non-vacuity witness on
  `AddCircle (1 : ℝ)` with normalized Haar measure and Fourier characters.
-/

public section

namespace Papers.arxiv_2103_09594

open scoped BigOperators ENNReal
open MeasureTheory Filter AddCircle

/-! ### Auxiliary `L²` and dyadic decomposition lemmas -/

private lemma memLp_finset_weighted_sum {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {I : Finset ℕ}
    (hX : ∀ n ∈ I, MemLp (X n) 2 P) :
    MemLp (fun ω ↦ ∑ n ∈ I, a n * X n ω) 2 P :=
  memLp_finsetSum I fun n hn ↦ (hX n hn).const_mul (a n)

private lemma integrable_sq_norm_finset_sum {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {I : Finset ℕ}
    (hX : ∀ n ∈ I, MemLp (X n) 2 P) :
    Integrable (fun ω ↦ ‖∑ n ∈ I, a n * X n ω‖ ^ 2) P := by
  have hmem := memLp_finset_weighted_sum (a := a) hX
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

private lemma memLp_conj_two {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {f : Ω → 𝕜} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ starRingEnd 𝕜 (f ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ starRingEnd 𝕜 (f ω)) P :=
    RCLike.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine hsq.congr (Eventually.of_forall fun ω ↦ ?_)
  simp

private lemma integral_sq_norm_finset_sum_le {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {I : Finset ℕ}
    (hX : ∀ n ∈ I, MemLp (X n) 2 P) :
    ∫ ω, ‖∑ n ∈ I, a n * X n ω‖ ^ 2 ∂P ≤
      ∑ n ∈ I, ∑ m ∈ I, ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ := by
  have hmem := memLp_finset_weighted_sum (a := a) hX
  have hprod_int : Integrable
      (fun ω ↦ (∑ n ∈ I, a n * X n ω) * starRingEnd 𝕜 (∑ m ∈ I, a m * X m ω)) P :=
    hmem.integrable_mul (memLp_conj_two hmem)
  have hterm_int : ∀ n ∈ I, ∀ m ∈ I,
      Integrable (fun ω ↦ a n * starRingEnd 𝕜 (a m) * (X n ω * starRingEnd 𝕜 (X m ω))) P :=
    fun n hn m hm ↦ ((hX n hn).integrable_mul (memLp_conj_two (hX m hm))).const_mul _
  have hre : ∫ ω, ‖∑ n ∈ I, a n * X n ω‖ ^ 2 ∂P =
      RCLike.re (∫ ω, (∑ n ∈ I, a n * X n ω) * starRingEnd 𝕜 (∑ m ∈ I, a m * X m ω) ∂P) := by
    change ∫ ω, ‖∑ n ∈ I, a n * X n ω‖ ^ 2 ∂P =
      RCLike.reCLM (∫ ω, (∑ n ∈ I, a n * X n ω) * starRingEnd 𝕜 (∑ m ∈ I, a m * X m ω) ∂P)
    rw [← RCLike.reCLM.integral_comp_comm hprod_int]
    congr 1
    ext ω
    change ‖∑ n ∈ I, a n * X n ω‖ ^ 2 =
      RCLike.re ((∑ n ∈ I, a n * X n ω) * starRingEnd 𝕜 (∑ m ∈ I, a m * X m ω))
    rw [RCLike.mul_conj]
    norm_cast
  have hexpand :
      (∫ ω, (∑ n ∈ I, a n * X n ω) * starRingEnd 𝕜 (∑ m ∈ I, a m * X m ω) ∂P) =
      ∑ n ∈ I, ∑ m ∈ I, a n * starRingEnd 𝕜 (a m) * gramEntry P X n m := by
    have hpt : (fun ω ↦ (∑ n ∈ I, a n * X n ω) * starRingEnd 𝕜 (∑ m ∈ I, a m * X m ω)) =
        fun ω ↦ ∑ n ∈ I, ∑ m ∈ I,
          a n * starRingEnd 𝕜 (a m) * (X n ω * starRingEnd 𝕜 (X m ω)) := by
      ext ω
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul]
      ring
    rw [hpt, integral_finsetSum I fun n hn ↦
      integrable_finsetSum I fun m hm ↦ hterm_int n hn m hm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [integral_finsetSum I fun m hm ↦ hterm_int n hn m hm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, gramEntry_def]
  rw [hre, hexpand]
  calc RCLike.re (∑ n ∈ I, ∑ m ∈ I, a n * starRingEnd 𝕜 (a m) * gramEntry P X n m)
      ≤ ‖∑ n ∈ I, ∑ m ∈ I, a n * starRingEnd 𝕜 (a m) * gramEntry P X n m‖ :=
        RCLike.re_le_norm _
    _ ≤ ∑ n ∈ I, ‖∑ m ∈ I, a n * starRingEnd 𝕜 (a m) * gramEntry P X n m‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ I, ∑ m ∈ I, ‖a n * starRingEnd 𝕜 (a m) * gramEntry P X n m‖ :=
        Finset.sum_le_sum fun n _ ↦ norm_sum_le _ _
    _ = ∑ n ∈ I, ∑ m ∈ I, ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ := by
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        simp [norm_mul]

private def dyadicBlock (b q : ℕ) : Finset ℕ :=
  Finset.Icc (q * 2 ^ b + 1) ((q + 1) * 2 ^ b)

private lemma dyadicBlock_subset_Icc {N b q : ℕ} (hq : q < N / 2 ^ b) :
    dyadicBlock b q ⊆ Finset.Icc 1 N := by
  intro n hn
  simp only [dyadicBlock, Finset.mem_Icc] at hn ⊢
  have h1 : (q + 1) * 2 ^ b ≤ (N / 2 ^ b) * 2 ^ b :=
    Nat.mul_le_mul_right (2 ^ b) (Nat.succ_le_of_lt hq)
  have h2 : (N / 2 ^ b) * 2 ^ b ≤ N := Nat.div_mul_le_self N (2 ^ b)
  omega

private lemma dyadicBlock_disjoint {b q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
    Disjoint (dyadicBlock b q₁) (dyadicBlock b q₂) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  simp only [dyadicBlock, Finset.mem_Icc] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (q₁ + 1) * 2 ^ b ≤ q₂ * 2 ^ b := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
    omega
  · have : (q₂ + 1) * 2 ^ b ≤ q₁ * 2 ^ b := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
    omega

private lemma partialSum_sq_le_dyadic {Ω 𝕜 : Type*} [RCLike 𝕜]
    (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) {N m j : ℕ} (hj : j ≤ N) (hNm : N < 2 ^ m) (ω : Ω) :
    ‖partialSum a X j ω‖ ^ 2 ≤
      (m : ℝ) * ∑ b ∈ Finset.range m, ∑ q ∈ Finset.range (N / 2 ^ b),
        ‖∑ n ∈ dyadicBlock b q, a n * X n ω‖ ^ 2 := by
  let d : ℕ → 𝕜 := fun b ↦
    partialSum a X ((j / 2 ^ b) * 2 ^ b) ω - partialSum a X ((j / 2 ^ (b + 1)) * 2 ^ (b + 1)) ω
  have htele : ∑ b ∈ Finset.range m, d b = partialSum a X j ω := by
    have hsum := Finset.sum_range_sub'
      (fun b ↦ partialSum a X ((j / 2 ^ b) * 2 ^ b) ω) m
    have hjm : j / 2 ^ m = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt hj hNm)
    simpa [d, hjm] using hsum
  have hterm : ∀ b ∈ Finset.range m,
      ‖d b‖ ^ 2 ≤ ∑ q ∈ Finset.range (N / 2 ^ b),
        ‖∑ n ∈ dyadicBlock b q, a n * X n ω‖ ^ 2 := by
    intro b _
    have hdiv : j / 2 ^ (b + 1) = (j / 2 ^ b) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hmul : (j / 2 ^ (b + 1)) * 2 ^ (b + 1) = (2 * ((j / 2 ^ b) / 2)) * 2 ^ b := by
      rw [hdiv, pow_succ]
      ring
    set u := j / 2 ^ b
    by_cases hpar : u % 2 = 0
    · have heq : 2 * (u / 2) = u := by omega
      have hd0 : d b = 0 := by
        dsimp only [d]
        rw [hmul, heq]
        exact sub_self _
      rw [hd0, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hmod : u % 2 = 1 := Nat.mod_two_ne_zero.mp hpar
      have hdivmod : 2 * (u / 2) + u % 2 = u := Nat.div_add_mod u 2
      have hpos : 1 ≤ u := by omega
      let q := u - 1
      have hq1 : q + 1 = u := by omega
      have hq2 : 2 * (u / 2) = q := by omega
      have hq_mem : q ∈ Finset.range (N / 2 ^ b) := by
        rw [Finset.mem_range]
        have hle : u ≤ N / 2 ^ b := Nat.div_le_div_right hj
        omega
      have hdb : d b = ∑ n ∈ dyadicBlock b q, a n * X n ω := by
        change partialSum a X (u * 2 ^ b) ω -
          partialSum a X ((j / 2 ^ (b + 1)) * 2 ^ (b + 1)) ω = _
        rw [hmul, hq2, ← hq1,
          partialSum_sub_partialSum a X (Nat.mul_le_mul_right _ (Nat.le_succ q))]
        rfl
      rw [hdb]
      exact Finset.single_le_sum (f := fun r ↦ ‖∑ n ∈ dyadicBlock b r, a n * X n ω‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hq_mem
  have hcs : ‖partialSum a X j ω‖ ^ 2 ≤ (m : ℝ) * ∑ b ∈ Finset.range m, ‖d b‖ ^ 2 := by
    calc ‖partialSum a X j ω‖ ^ 2
        = ‖∑ b ∈ Finset.range m, d b‖ ^ 2 := by rw [htele]
      _ ≤ (∑ b ∈ Finset.range m, ‖d b‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ ((Finset.range m).card : ℝ) * ∑ b ∈ Finset.range m, ‖d b‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (m : ℝ) * ∑ b ∈ Finset.range m, ‖d b‖ ^ 2 := by simp
  calc ‖partialSum a X j ω‖ ^ 2
      ≤ (m : ℝ) * ∑ b ∈ Finset.range m, ‖d b‖ ^ 2 := hcs
    _ ≤ (m : ℝ) * ∑ b ∈ Finset.range m, ∑ q ∈ Finset.range (N / 2 ^ b),
        ‖∑ n ∈ dyadicBlock b q, a n * X n ω‖ ^ 2 := by
        gcongr with b hb
        exact hterm b hb

private lemma aestronglyMeasurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset α} (hs : s.Nonempty) {f : α → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) P) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have hfa : AEStronglyMeasurable (f a) P := hf a (Finset.mem_insert_self a t)
      have hft : AEStronglyMeasurable (fun ω ↦ t.sup' ht fun i ↦ f i ω) P :=
        ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfun : (fun ω ↦ (insert a t).sup' hs fun i ↦ f i ω) =
          fun ω ↦ max (f a ω) (t.sup' ht fun i ↦ f i ω) := by
        ext ω
        exact Finset.sup'_insert ht _
      rw [hfun]
      exact hfa.sup hft
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

private lemma maximal_sq_le_of_lt_pow_two {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {N m : ℕ}
    (hN : 1 ≤ N) (hNm : N < 2 ^ m)
    (hX : ∀ n ∈ Finset.Icc 1 N, MemLp (X n) 2 P) :
    Integrable
        (fun ω ↦ ((Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
          fun j ↦ ‖partialSum a X j ω‖) ^ 2) P ∧
      ∫ ω, ((Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
        fun j ↦ ‖partialSum a X j ω‖) ^ 2 ∂P ≤
      (m : ℝ) ^ 2 *
        ∑ n ∈ Finset.Icc 1 N, ∑ m' ∈ Finset.Icc 1 N,
          ‖a n‖ * ‖a m'‖ * ‖gramEntry P X n m'‖ := by
  let hne := Finset.nonempty_Icc.mpr hN
  let S : Ω → ℝ := fun ω ↦ (Finset.Icc 1 N).sup' hne fun j ↦ ‖partialSum a X j ω‖
  let F : Ω → ℝ := fun ω ↦
    (m : ℝ) * ∑ b ∈ Finset.range m, ∑ q ∈ Finset.range (N / 2 ^ b),
      ‖∑ n ∈ dyadicBlock b q, a n * X n ω‖ ^ 2
  have hS_nonneg : ∀ ω, 0 ≤ S ω := fun ω ↦
    le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun j ↦ ‖partialSum a X j ω‖) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  have hS_le : ∀ ω, (S ω) ^ 2 ≤ F ω := by
    intro ω
    obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ ‖partialSum a X j ω‖)
    change ((Finset.Icc 1 N).sup' hne fun j ↦ ‖partialSum a X j ω‖) ^ 2 ≤ F ω
    rw [hj_eq]
    exact partialSum_sq_le_dyadic a X (Finset.mem_Icc.mp hj_mem).2 hNm ω
  have hS_meas : AEStronglyMeasurable (fun ω ↦ (S ω) ^ 2) P := by
    have h1 : AEStronglyMeasurable S P :=
      aestronglyMeasurable_finset_sup' hne fun j hj ↦ by
        have hmem : MemLp (partialSum a X j) 2 P := by
          have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 N :=
            Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hj).2
          have hfun : partialSum a X j = fun ω ↦ ∑ n ∈ Finset.Icc 1 j, a n * X n ω :=
            funext fun ω ↦ partialSum_def a X j ω
          rw [hfun]
          exact memLp_finset_weighted_sum (a := a) fun n hn ↦ hX n (hsub hn)
        exact hmem.aestronglyMeasurable.norm
    exact h1.pow 2
  have hblock_int : ∀ b ∈ Finset.range m, ∀ q ∈ Finset.range (N / 2 ^ b),
      Integrable (fun ω ↦ ‖∑ n ∈ dyadicBlock b q, a n * X n ω‖ ^ 2) P := by
    intro b _ q hq
    exact integrable_sq_norm_finset_sum fun n hn ↦
      hX n (dyadicBlock_subset_Icc (Finset.mem_range.mp hq) hn)
  have hF_int : Integrable F P := by
    refine Integrable.const_mul ?_ (m : ℝ)
    exact integrable_finsetSum _ fun b hb ↦
      integrable_finsetSum _ fun q hq ↦ hblock_int b hb q hq
  have hS_int : Integrable (fun ω ↦ (S ω) ^ 2) P := by
    refine hF_int.mono' hS_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hS_le ω
  refine ⟨hS_int, ?_⟩
  have hF_bound : ∫ ω, F ω ∂P ≤
      (m : ℝ) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ∑ m' ∈ Finset.Icc 1 N,
        ‖a n‖ * ‖a m'‖ * ‖gramEntry P X n m'‖ := by
    have hF_eq : ∫ ω, F ω ∂P =
        (m : ℝ) * ∑ b ∈ Finset.range m, ∑ q ∈ Finset.range (N / 2 ^ b),
          ∫ ω, ‖∑ n ∈ dyadicBlock b q, a n * X n ω‖ ^ 2 ∂P := by
      dsimp only [F]
      rw [integral_const_mul, integral_finsetSum _ fun b hb ↦
        integrable_finsetSum _ fun q hq ↦ hblock_int b hb q hq]
      congr 1
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      exact integral_finsetSum _ fun q hq ↦ hblock_int b hb q hq
    rw [hF_eq]
    have hlevel : ∀ b ∈ Finset.range m,
        ∑ q ∈ Finset.range (N / 2 ^ b), ∫ ω, ‖∑ n ∈ dyadicBlock b q, a n * X n ω‖ ^ 2 ∂P ≤
        ∑ n ∈ Finset.Icc 1 N, ∑ m' ∈ Finset.Icc 1 N,
          ‖a n‖ * ‖a m'‖ * ‖gramEntry P X n m'‖ := by
      intro b _
      calc ∑ q ∈ Finset.range (N / 2 ^ b),
              ∫ ω, ‖∑ n ∈ dyadicBlock b q, a n * X n ω‖ ^ 2 ∂P
          ≤ ∑ q ∈ Finset.range (N / 2 ^ b),
              ∑ n ∈ dyadicBlock b q, ∑ m' ∈ dyadicBlock b q,
                ‖a n‖ * ‖a m'‖ * ‖gramEntry P X n m'‖ := by
            refine Finset.sum_le_sum fun q hq ↦ integral_sq_norm_finset_sum_le fun n hn ↦
              hX n (dyadicBlock_subset_Icc (Finset.mem_range.mp hq) hn)
        _ = ∑ q ∈ Finset.range (N / 2 ^ b),
              ∑ p ∈ dyadicBlock b q ×ˢ dyadicBlock b q,
                ‖a p.1‖ * ‖a p.2‖ * ‖gramEntry P X p.1 p.2‖ := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_product]
        _ = ∑ p ∈ (Finset.range (N / 2 ^ b)).biUnion (fun q ↦ dyadicBlock b q ×ˢ dyadicBlock b q),
              ‖a p.1‖ * ‖a p.2‖ * ‖gramEntry P X p.1 p.2‖ := by
            symm
            refine Finset.sum_biUnion fun q₁ _ q₂ _ hne ↦ ?_
            exact Finset.disjoint_product.mpr (Or.inl (dyadicBlock_disjoint hne))
        _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              ‖a p.1‖ * ‖a p.2‖ * ‖gramEntry P X p.1 p.2‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
            intro p hp
            rw [Finset.mem_biUnion] at hp
            obtain ⟨q, hq, hpq⟩ := hp
            rw [Finset.mem_product] at hpq ⊢
            exact ⟨dyadicBlock_subset_Icc (Finset.mem_range.mp hq) hpq.1,
              dyadicBlock_subset_Icc (Finset.mem_range.mp hq) hpq.2⟩
        _ = ∑ n ∈ Finset.Icc 1 N, ∑ m' ∈ Finset.Icc 1 N,
              ‖a n‖ * ‖a m'‖ * ‖gramEntry P X n m'‖ := Finset.sum_product _ _ _
    calc (m : ℝ) * ∑ b ∈ Finset.range m, ∑ q ∈ Finset.range (N / 2 ^ b),
            ∫ ω, ‖∑ n ∈ dyadicBlock b q, a n * X n ω‖ ^ 2 ∂P
        ≤ (m : ℝ) * ∑ _b ∈ Finset.range m,
            ∑ n ∈ Finset.Icc 1 N, ∑ m' ∈ Finset.Icc 1 N,
              ‖a n‖ * ‖a m'‖ * ‖gramEntry P X n m'‖ := by
          gcongr with b hb
          exact hlevel b hb
      _ = (m : ℝ) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ∑ m' ∈ Finset.Icc 1 N,
            ‖a n‖ * ‖a m'‖ * ‖gramEntry P X n m'‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
  exact le_trans (integral_mono hS_int hF_int hS_le) hF_bound

/-! ### Lemma 1: Dyadic and General Maximal `L²` Inequalities -/

/-- Dyadic maximal `L²` inequality for `N = 2 ^ r` with sharp dyadic constant `(r + 1) ^ 2`. -/
theorem maximal_sq_le_pow_two {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω}
    {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} (r : ℕ)
    (hX : ∀ n ∈ Finset.Icc 1 (2 ^ r), MemLp (X n) 2 P) :
    Integrable
        (fun ω ↦ ((Finset.Icc 1 (2 ^ r)).sup'
          (Finset.nonempty_Icc.mpr Nat.one_le_two_pow)
          fun j ↦ ‖partialSum a X j ω‖) ^ 2) P ∧
      ∫ ω, ((Finset.Icc 1 (2 ^ r)).sup'
        (Finset.nonempty_Icc.mpr Nat.one_le_two_pow)
        fun j ↦ ‖partialSum a X j ω‖) ^ 2 ∂P ≤
      ((r : ℝ) + 1) ^ 2 *
        ∑ n ∈ Finset.Icc 1 (2 ^ r), ∑ m ∈ Finset.Icc 1 (2 ^ r),
          ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ := by
  have hlt : 2 ^ r < 2 ^ (r + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ r := Nat.two_pow_pos r
    omega
  simpa [Nat.cast_add, Nat.cast_one] using
    maximal_sq_le_of_lt_pow_two (P := P) (a := a) (X := X)
      Nat.one_le_two_pow hlt hX

/-- Sharp `r`-bit dyadic maximal `L²` inequality for `N = 2 ^ r - 1` (`1 ≤ r`) with constant
`r ^ 2`. -/
theorem maximal_sq_le_pow_two_sub_one {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {r : ℕ} (hr : 1 ≤ r)
    (hX : ∀ n ∈ Finset.Icc 1 (2 ^ r - 1), MemLp (X n) 2 P) :
    Integrable
        (fun ω ↦ ((Finset.Icc 1 (2 ^ r - 1)).sup'
          (Finset.nonempty_Icc.mpr (by
            have : 2 ≤ 2 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
            omega))
          fun j ↦ ‖partialSum a X j ω‖) ^ 2) P ∧
      ∫ ω, ((Finset.Icc 1 (2 ^ r - 1)).sup'
        (Finset.nonempty_Icc.mpr (by
          have : 2 ≤ 2 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
          omega))
        fun j ↦ ‖partialSum a X j ω‖) ^ 2 ∂P ≤
      (r : ℝ) ^ 2 *
        ∑ n ∈ Finset.Icc 1 (2 ^ r - 1), ∑ m ∈ Finset.Icc 1 (2 ^ r - 1),
          ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ := by
  have h2 : 2 ≤ 2 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
  exact maximal_sq_le_of_lt_pow_two (P := P) (a := a) (X := X) (by omega) (by omega) hX

/-- **Lemma 1** (`main.tex:115-119`): general finite maximal `L²` inequality for partial sums of
dependent `L²` random variables with constant `(2 + log₂ N) ^ 2`. -/
theorem lemma1_maximal_sq_le {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω}
    {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {N : ℕ} (hN : 1 ≤ N)
    (hX : ∀ n ∈ Finset.Icc 1 N, MemLp (X n) 2 P) :
    Integrable
        (fun ω ↦ ((Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
          fun j ↦ ‖partialSum a X j ω‖) ^ 2) P ∧
      ∫ ω, ((Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
        fun j ↦ ‖partialSum a X j ω‖) ^ 2 ∂P ≤
      (2 + Real.logb 2 (N : ℝ)) ^ 2 *
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ := by
  have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  obtain ⟨hint, hbound⟩ := maximal_sq_le_of_lt_pow_two (P := P) (a := a) (X := X) hN hlt hX
  refine ⟨hint, le_trans hbound ?_⟩
  have hpow : (2 : ℝ) ^ (Nat.log 2 N : ℝ) ≤ (N : ℝ) := by
    have hnat : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 0 < N))]
    exact hpow
  have hconst : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 + Real.logb 2 (N : ℝ) := by
    push_cast
    linarith
  have hsum_nonneg :
      0 ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hconst 2) hsum_nonneg

/-! ### Dyadic blocks, fluctuations, and weight estimates for Theorem 1 -/

private noncomputable def dyadicChunk {Ω 𝕜 : Type*} [Ring 𝕜]
    (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) (k : ℕ) (ω : Ω) : 𝕜 :=
  ∑ n ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1), a n * X n ω

private noncomputable def dyadicFluctuation {Ω 𝕜 : Type*} [RCLike 𝕜]
    (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) (k : ℕ+) (ω : Ω) : ℝ :=
  (Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2)).sup'
    (Finset.nonempty_Icc.mpr (by
      have hk : 2 ≤ 2 ^ (k : ℕ) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) k.pos)
      rw [pow_succ]
      omega))
    fun j ↦ ‖∑ n ∈ Finset.Icc (2 ^ (k : ℕ)) j, a n * X n ω‖

private noncomputable def dyadicWeight (k : ℕ) : ℝ :=
  (Real.logb 2 ((2 ^ k : ℝ) + 1)) ^ 2

private def natToPNat (n : ℕ) : ℕ+ := ⟨max n 1, by omega⟩

private lemma natToPNat_coe {n : ℕ} (hn : 1 ≤ n) : (natToPNat n : ℕ) = n := by
  simp [natToPNat, max_eq_left hn]

private lemma sum_dyadicChunk_eq_partialSum {Ω 𝕜 : Type*} [Ring 𝕜]
    (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) (k : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range k, dyadicChunk a X j ω = partialSum a X (2 ^ k - 1) ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, dyadicChunk]
    have hle : 2 ^ k - 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      omega
    have hsub := partialSum_sub_partialSum a X hle ω
    have h1 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
    rw [h1] at hsub
    rw [← hsub]
    exact add_sub_cancel _ _

private lemma one_le_logb_two_pow_add_one (k : ℕ) : 1 ≤ Real.logb 2 ((2 ^ k : ℝ) + 1) := by
  have h2 : (2 : ℝ) ≤ (2 ^ k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
  simpa using h2

private lemma one_le_dyadicWeight (k : ℕ) : 1 ≤ dyadicWeight k := by
  have h := one_le_logb_two_pow_add_one k
  dsimp only [dyadicWeight]
  nlinarith

private lemma sum_inv_dyadicWeight_le_three (K : ℕ) :
    ∑ k ∈ Finset.range K, (dyadicWeight k)⁻¹ ≤ 3 := by
  have hterm0 : (dyadicWeight 0)⁻¹ ≤ 1 := by
    have h := one_le_dyadicWeight 0
    exact inv_le_one_of_one_le₀ h
  have hterm1 : (dyadicWeight 1)⁻¹ ≤ 1 := by
    have h := one_le_dyadicWeight 1
    exact inv_le_one_of_one_le₀ h
  have hterm_ge2 : ∀ k : ℕ, 2 ≤ k →
      (dyadicWeight k)⁻¹ ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlog : (k : ℝ) ≤ Real.logb 2 ((2 ^ k : ℝ) + 1) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
      rw [Real.rpow_natCast]
      linarith
    have hsq : (k : ℝ) ^ 2 ≤ dyadicWeight k := by
      dsimp only [dyadicWeight]
      exact pow_le_pow_left₀ hk_pos.le hlog 2
    have hinv : (dyadicWeight k)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hk_pos) hsq
    have htele : ((k : ℝ) ^ 2)⁻¹ ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp [hk1_pos.ne', hk_pos.ne']
        ring
      rw [hdiff, inv_eq_one_div]
      refine one_div_le_one_div_of_le (mul_pos hk1_pos hk_pos) ?_
      nlinarith
    exact le_trans hinv htele
  rcases le_or_gt K 2 with hK | hK
  · have hsub : Finset.range K ⊆ {0, 1} := by
      intro k hk
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      omega
    calc ∑ k ∈ Finset.range K, (dyadicWeight k)⁻¹
        ≤ ∑ k ∈ ({0, 1} : Finset ℕ), (dyadicWeight k)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            inv_nonneg.mpr (le_trans zero_le_one (one_le_dyadicWeight k))
      _ = (dyadicWeight 0)⁻¹ + (dyadicWeight 1)⁻¹ := by simp
      _ ≤ 3 := by linarith
  · have hsplit : Finset.range K = {0, 1} ∪ Finset.Ico 2 K := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 K) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
    have htail : ∑ k ∈ Finset.Ico 2 K, (dyadicWeight k)⁻¹ ≤ 1 := by
      calc ∑ k ∈ Finset.Ico 2 K, (dyadicWeight k)⁻¹
          ≤ ∑ k ∈ Finset.Ico 2 K, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ hterm_ge2 k (Finset.mem_Ico.mp hk).1
        _ = ∑ i ∈ Finset.range (K - 2),
              (1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
            refine Finset.sum_nbij (fun k ↦ k - 2) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
              omega
            · intro k₁ hk₁ k₂ hk₂ heq
              simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
              dsimp only at heq
              omega
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_range] at hi
              refine ⟨i + 2, ?_, by dsimp only; omega⟩
              simp only [Finset.mem_coe, Finset.mem_Ico]
              omega
            · intro k hk
              have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
              have h1 : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
                have : (k - 2 : ℕ) + 2 = k := Nat.sub_add_cancel hk2
                have hcast : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast this
                linarith
              have h2 : (((k - 2 + 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
                have : (k - 2 + 1 : ℕ) + 1 = k := by omega
                exact_mod_cast this
              rw [h1, h2]
        _ = 1 / ((0 : ℝ) + 1) - 1 / (((K - 2 : ℕ) : ℝ) + 1) := by
            simpa using Finset.sum_range_sub' (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) (K - 2)
        _ ≤ 1 := by
            have hpos : (0 : ℝ) < ((K - 2 : ℕ) : ℝ) + 1 := by positivity
            have : 0 ≤ 1 / (((K - 2 : ℕ) : ℝ) + 1) := by positivity
            linarith [show (1 : ℝ) / ((0 : ℝ) + 1) = 1 by norm_num]
    linarith

private lemma disjoint_blocks_weighted_sum_le_tsum {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜}
    (hL : Summable (menshovWeight P a X))
    (I : ι → Finset ℕ) (c : ι → ℝ)
    (hpos : ∀ i, ∀ n ∈ I i, 1 ≤ n)
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (hc_le : ∀ i, ∀ n ∈ I i, c i ≤ Real.logb 2 ((n : ℝ) + 1))
    (s : Finset ι) :
    ∑ i ∈ s, (c i) ^ 2 *
        ∑ n ∈ I i, ∑ m ∈ I i, ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ ≤
      ∑' p : ℕ+ × ℕ+, menshovWeight P a X p := by
  classical
  let J : ι → Finset (ℕ+ × ℕ+) := fun i ↦
    (I i ×ˢ I i).image fun p ↦ (natToPNat p.1, natToPNat p.2)
  have hJ_disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rw [Finset.mem_image] at hpi hpj
    obtain ⟨q₁, hq₁, rfl⟩ := hpi
    obtain ⟨q₂, hq₂, hqeq⟩ := hpj
    rw [Finset.mem_product] at hq₁ hq₂
    have h1 : q₁.1 = q₂.1 := by
      have := congrArg (fun r : ℕ+ × ℕ+ ↦ (r.1 : ℕ)) hqeq.symm
      simpa [natToPNat_coe (hpos i q₁.1 hq₁.1), natToPNat_coe (hpos j q₂.1 hq₂.1)] using this
    exact (Finset.disjoint_left.mp (hdisj i j hij) hq₁.1) (h1 ▸ hq₂.1)
  have hblock : ∀ i ∈ s,
      (c i) ^ 2 * ∑ n ∈ I i, ∑ m ∈ I i, ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ ≤
        ∑ p ∈ J i, menshovWeight P a X p := by
    intro i _
    have hsum_J : ∑ p ∈ J i, menshovWeight P a X p =
        ∑ n ∈ I i, ∑ m ∈ I i, menshovWeight P a X (natToPNat n, natToPNat m) := by
      dsimp only [J]
      rw [Finset.sum_image]
      · exact Finset.sum_product (I i) (I i)
          (fun p ↦ menshovWeight P a X (natToPNat p.1, natToPNat p.2))
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        have h1 : p₁.1 = p₂.1 := by
          have := congrArg (fun r : ℕ+ × ℕ+ ↦ (r.1 : ℕ)) heq
          simpa [natToPNat_coe (hpos i p₁.1 hp₁.1), natToPNat_coe (hpos i p₂.1 hp₂.1)] using this
        have h2 : p₁.2 = p₂.2 := by
          have := congrArg (fun r : ℕ+ × ℕ+ ↦ (r.2 : ℕ)) heq
          simpa [natToPNat_coe (hpos i p₁.2 hp₁.2), natToPNat_coe (hpos i p₂.2 hp₂.2)] using this
        exact Prod.ext h1 h2
    rw [hsum_J, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [menshovWeight_def, natToPNat_coe (hpos i n hn), natToPNat_coe (hpos i m hm)]
    have hci : (c i) ^ 2 ≤ Real.logb 2 ((n : ℝ) + 1) * Real.logb 2 ((m : ℝ) + 1) := by
      rw [sq]
      exact mul_le_mul (hc_le i n hn) (hc_le i m hm) (hc_nonneg i)
        (le_trans (hc_nonneg i) (hc_le i n hn))
    calc (c i) ^ 2 * (‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖)
        = (‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖) * (c i) ^ 2 := mul_comm _ _
      _ ≤ (‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖) *
            (Real.logb 2 ((n : ℝ) + 1) * Real.logb 2 ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hci (by positivity)
      _ = ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ *
            Real.logb 2 ((n : ℝ) + 1) * Real.logb 2 ((m : ℝ) + 1) := by ring
  calc ∑ i ∈ s, (c i) ^ 2 *
          ∑ n ∈ I i, ∑ m ∈ I i, ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖
      ≤ ∑ i ∈ s, ∑ p ∈ J i, menshovWeight P a X p := Finset.sum_le_sum hblock
    _ = ∑ p ∈ s.biUnion J, menshovWeight P a X p := (Finset.sum_biUnion hJ_disj).symm
    _ ≤ ∑' p : ℕ+ × ℕ+, menshovWeight P a X p :=
        hL.sum_le_tsum (s.biUnion J) fun p _ ↦ menshovWeight_nonneg P a X p

private lemma lintegral_tsum_dyadicChunk_sq_le {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜}
    (hX : ∀ n : ℕ+, MemLp (X n) 2 P)
    (hL : Summable (menshovWeight P a X)) :
    ∫⁻ ω, (∑' k : ℕ, ‖dyadicChunk a X k ω‖ₑ) ^ 2 ∂P ≤
      ENNReal.ofReal (3 * ∑' p : ℕ+ × ℕ+, menshovWeight P a X p) := by
  let L := ∑' p : ℕ+ × ℕ+, menshovWeight P a X p
  have hchunk_mem : ∀ k : ℕ, MemLp (dyadicChunk a X k) 2 P := fun k ↦
    memLp_finset_weighted_sum fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp hn).1
      exact hX ⟨n, hn1⟩
  have hchunk_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖dyadicChunk a X k ω‖ ^ 2) P := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hchunk_mem k).aestronglyMeasurable).mp (hchunk_mem k)
  have hK_bound : ∀ K : ℕ,
      ∫⁻ ω, (∑ k ∈ Finset.range K, ‖dyadicChunk a X k ω‖ₑ) ^ 2 ∂P ≤ ENNReal.ofReal (3 * L) := by
    intro K
    have hpt : ∀ ω : Ω, (∑ k ∈ Finset.range K, ‖dyadicChunk a X k ω‖) ^ 2 ≤
        3 * ∑ k ∈ Finset.range K, dyadicWeight k * ‖dyadicChunk a X k ω‖ ^ 2 := by
      intro ω
      have hcs : (∑ k ∈ Finset.range K, ‖dyadicChunk a X k ω‖) ^ 2 ≤
          (∑ k ∈ Finset.range K, (dyadicWeight k)⁻¹) *
            (∑ k ∈ Finset.range K, dyadicWeight k * ‖dyadicChunk a X k ω‖ ^ 2) := by
        have hrew : ∑ k ∈ Finset.range K, ‖dyadicChunk a X k ω‖ =
            ∑ k ∈ Finset.range K,
              (Real.sqrt (dyadicWeight k))⁻¹ *
                (Real.sqrt (dyadicWeight k) * ‖dyadicChunk a X k ω‖) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hw : 0 < Real.sqrt (dyadicWeight k) :=
            Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_dyadicWeight k))
          field_simp [hw.ne']
        rw [hrew]
        calc (∑ k ∈ Finset.range K,
                (Real.sqrt (dyadicWeight k))⁻¹ *
                  (Real.sqrt (dyadicWeight k) * ‖dyadicChunk a X k ω‖)) ^ 2
            ≤ (∑ k ∈ Finset.range K, ((Real.sqrt (dyadicWeight k))⁻¹) ^ 2) *
                (∑ k ∈ Finset.range K,
                  (Real.sqrt (dyadicWeight k) * ‖dyadicChunk a X k ω‖) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = (∑ k ∈ Finset.range K, (dyadicWeight k)⁻¹) *
                (∑ k ∈ Finset.range K, dyadicWeight k * ‖dyadicChunk a X k ω‖ ^ 2) := by
              congr 1
              · refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [inv_pow, Real.sq_sqrt (le_trans zero_le_one (one_le_dyadicWeight k))]
              · refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one (one_le_dyadicWeight k))]
      refine le_trans hcs ?_
      refine mul_le_mul_of_nonneg_right (sum_inv_dyadicWeight_le_three K) ?_
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (le_trans zero_le_one (one_le_dyadicWeight k)) (sq_nonneg _)
    have hrhs_int : Integrable
        (fun ω ↦ 3 * ∑ k ∈ Finset.range K, dyadicWeight k * ‖dyadicChunk a X k ω‖ ^ 2) P :=
      (integrable_finsetSum _ fun k _ ↦ (hchunk_int k).const_mul (dyadicWeight k)).const_mul 3
    have hsum_L : ∑ k ∈ Finset.range K, dyadicWeight k * ∫ ω, ‖dyadicChunk a X k ω‖ ^ 2 ∂P ≤ L := by
      calc ∑ k ∈ Finset.range K, dyadicWeight k * ∫ ω, ‖dyadicChunk a X k ω‖ ^ 2 ∂P
          ≤ ∑ k ∈ Finset.range K, (Real.logb 2 ((2 ^ k : ℝ) + 1)) ^ 2 *
              ∑ n ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1),
                ∑ m ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1),
                  ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact integral_sq_norm_finset_sum_le fun n hn ↦
              hX ⟨n, le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp hn).1⟩
        _ ≤ L := by
            refine disjoint_blocks_weighted_sum_le_tsum hL
              (fun k ↦ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1))
              (fun k ↦ Real.logb 2 ((2 ^ k : ℝ) + 1)) ?_ ?_ ?_ ?_ (Finset.range K)
            · intro k n hn
              exact le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp hn).1
            · intro k₁ k₂ hne
              rw [Finset.disjoint_left]
              intro n h1 h2
              simp only [Finset.mem_Icc] at h1 h2
              have hpos1 : 1 ≤ 2 ^ k₁ := Nat.one_le_two_pow
              have hpos2 : 1 ≤ 2 ^ k₂ := Nat.one_le_two_pow
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
                omega
              · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hlt
                omega
            · intro k
              exact le_trans zero_le_one (one_le_logb_two_pow_add_one k)
            · intro k n hn
              have hle : (2 ^ k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
                have : (2 ^ k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                linarith
              exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
    calc ∫⁻ ω, (∑ k ∈ Finset.range K, ‖dyadicChunk a X k ω‖ₑ) ^ 2 ∂P
        = ∫⁻ ω, ENNReal.ofReal ((∑ k ∈ Finset.range K, ‖dyadicChunk a X k ω‖) ^ 2) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
          simp only [ofReal_norm]
      _ ≤ ∫⁻ ω, ENNReal.ofReal
            (3 * ∑ k ∈ Finset.range K, dyadicWeight k * ‖dyadicChunk a X k ω‖ ^ 2) ∂P :=
          lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt ω)
      _ = ENNReal.ofReal
            (∫ ω, 3 * ∑ k ∈ Finset.range K, dyadicWeight k * ‖dyadicChunk a X k ω‖ ^ 2 ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hrhs_int]
          exact Eventually.of_forall fun ω ↦
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
              mul_nonneg (le_trans zero_le_one (one_le_dyadicWeight k)) (sq_nonneg _))
      _ = ENNReal.ofReal
            (3 * ∑ k ∈ Finset.range K, dyadicWeight k * ∫ ω, ‖dyadicChunk a X k ω‖ ^ 2 ∂P) := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
            (hchunk_int k).const_mul (dyadicWeight k)]
          congr 2
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ ≤ ENNReal.ofReal (3 * L) := ENNReal.ofReal_le_ofReal (by linarith)
  have hiSup : (fun ω ↦ (∑' k : ℕ, ‖dyadicChunk a X k ω‖ₑ) ^ 2) =
      fun ω ↦ ⨆ K : ℕ, (∑ k ∈ Finset.range K, ‖dyadicChunk a X k ω‖ₑ) ^ 2 := by
    ext ω
    rw [ENNReal.tsum_eq_iSup_nat]
    let f : ℕ → ℝ≥0∞ := fun K ↦ ∑ k ∈ Finset.range K, ‖dyadicChunk a X k ω‖ₑ
    have hf : Monotone f := fun K₁ K₂ hK ↦
      Finset.sum_le_sum_of_subset (Finset.range_mono hK)
    refine le_antisymm ?_ (iSup_le fun K ↦ pow_le_pow_left' (le_iSup f K) 2)
    rw [sq, ENNReal.iSup_mul]
    refine iSup_le fun K₁ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun K₂ ↦ ?_
    calc f K₁ * f K₂
        ≤ f (max K₁ K₂) * f (max K₁ K₂) :=
          mul_le_mul' (hf (le_max_left K₁ K₂)) (hf (le_max_right K₁ K₂))
      _ = f (max K₁ K₂) ^ 2 := (sq _).symm
      _ ≤ ⨆ K : ℕ, f K ^ 2 := le_iSup (fun K ↦ f K ^ 2) (max K₁ K₂)
  rw [hiSup, lintegral_iSup']
  · exact iSup_le hK_bound
  · intro K
    exact (Finset.aemeasurable_fun_sum (Finset.range K) fun k _ ↦
      (hchunk_mem k).aestronglyMeasurable.eNorm).pow_const 2
  · exact Eventually.of_forall fun ω K₁ K₂ hK ↦
      pow_le_pow_left' (Finset.sum_le_sum_of_subset (Finset.range_mono hK)) 2

private lemma dyadicFluctuation_sq_bound {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜}
    (hX : ∀ n : ℕ+, MemLp (X n) 2 P) (k : ℕ+) :
    Integrable (fun ω ↦ (dyadicFluctuation a X k ω) ^ 2) P ∧
      ∫ ω, (dyadicFluctuation a X k ω) ^ 2 ∂P ≤
        ((k : ℕ) : ℝ) ^ 2 *
          ∑ n ∈ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2),
            ∑ m ∈ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2),
              ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ := by
  let s := 2 ^ (k : ℕ) - 1
  let a' : ℕ → 𝕜 := fun n ↦ a (s + n)
  let X' : ℕ → Ω → 𝕜 := fun n ↦ X (s + n)
  have h2k : 2 ≤ 2 ^ (k : ℕ) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) k.pos)
  have hs1 : s + 1 = 2 ^ (k : ℕ) := Nat.sub_add_cancel (by omega)
  have hs_end : s + (2 ^ (k : ℕ) - 1) = 2 ^ ((k : ℕ) + 1) - 2 := by
    rw [pow_succ]; omega
  have hX' : ∀ n ∈ Finset.Icc 1 (2 ^ (k : ℕ) - 1), MemLp (X' n) 2 P := fun n hn ↦
    hX ⟨s + n, by have := (Finset.mem_Icc.mp hn).1; omega⟩
  obtain ⟨hint', hbound'⟩ := maximal_sq_le_pow_two_sub_one (P := P) (a := a') (X := X') k.pos hX'
  have hps : ∀ j : ℕ, ∀ ω : Ω,
      partialSum a' X' j ω = ∑ n ∈ Finset.Icc (2 ^ (k : ℕ)) (s + j), a n * X n ω := by
    intro j ω
    rw [partialSum_def]
    refine Finset.sum_nbij (fun n ↦ s + n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro n₁ _ n₂ _ h
      dsimp only at h
      omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_Icc] at hn
      refine ⟨n - s, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro _ _; rfl
  have hsup_eq : ∀ ω : Ω,
      ((Finset.Icc 1 (2 ^ (k : ℕ) - 1)).sup'
        (Finset.nonempty_Icc.mpr (by omega))
        fun j ↦ ‖partialSum a' X' j ω‖) = dyadicFluctuation a X k ω := by
    intro ω
    dsimp only [dyadicFluctuation]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [hps j ω]
      refine Finset.le_sup' (f := fun j' ↦ ‖∑ n ∈ Finset.Icc (2 ^ (k : ℕ)) j', a n * X n ω‖) ?_
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hj' : j - s ∈ Finset.Icc 1 (2 ^ (k : ℕ) - 1) := by
        simp only [Finset.mem_Icc]; omega
      have hrew : s + (j - s) = j := by omega
      have hle := Finset.le_sup' (f := fun r ↦ ‖partialSum a' X' r ω‖) hj'
      rwa [hps (j - s) ω, hrew] at hle
  have hfun_eq : (fun ω ↦ ((Finset.Icc 1 (2 ^ (k : ℕ) - 1)).sup'
      (Finset.nonempty_Icc.mpr (by omega)) fun j ↦ ‖partialSum a' X' j ω‖) ^ 2) =
      fun ω ↦ (dyadicFluctuation a X k ω) ^ 2 := by
    ext ω
    rw [hsup_eq ω]
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 (2 ^ (k : ℕ) - 1), ∑ m ∈ Finset.Icc 1 (2 ^ (k : ℕ) - 1),
          ‖a' n‖ * ‖a' m‖ * ‖gramEntry P X' n m‖ =
      ∑ n ∈ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2),
        ∑ m ∈ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2),
          ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ := by
    refine Finset.sum_nbij (fun n ↦ s + n) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro _ _ _ _ h; dsimp only at h; omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_Icc] at hn
      exact ⟨n - s, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro n _
      refine Finset.sum_nbij (fun m ↦ s + m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro _ _ _ _ h; dsimp only at h; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m - s, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro m _; simp only [a', X', gramEntry_def]
  rw [hfun_eq] at hint' hbound'
  rw [hsum_eq] at hbound'
  exact ⟨hint', hbound'⟩

private lemma lintegral_tsum_dyadicFluctuation_sq_le {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜}
    (hX : ∀ n : ℕ+, MemLp (X n) 2 P)
    (hL : Summable (menshovWeight P a X)) :
    ∫⁻ ω, ∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (∑' p : ℕ+ × ℕ+, menshovWeight P a X p) := by
  let L := ∑' p : ℕ+ × ℕ+, menshovWeight P a X p
  have hfluct_nonneg : ∀ k : ℕ+, ∀ ω : Ω, 0 ≤ dyadicFluctuation a X k ω := fun k ω ↦ by
    dsimp only [dyadicFluctuation]
    have hmem : 2 ^ (k : ℕ) ∈ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2) := by
      have hk : 2 ≤ 2 ^ (k : ℕ) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) k.pos)
      rw [Finset.mem_Icc, pow_succ]
      omega
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun j ↦ ‖∑ n ∈ Finset.Icc (2 ^ (k : ℕ)) j, a n * X n ω‖) hmem)
  have hfluct_int : ∀ k : ℕ+, Integrable (fun ω ↦ (dyadicFluctuation a X k ω) ^ 2) P :=
    fun k ↦ (dyadicFluctuation_sq_bound hX k).1
  have hfluct_meas : ∀ k : ℕ+, AEMeasurable (fun ω ↦ ‖dyadicFluctuation a X k ω‖ₑ ^ 2) P := by
    intro k
    have hsq_eq : (fun ω ↦ ‖dyadicFluctuation a X k ω‖ₑ ^ 2) =
        fun ω ↦ ENNReal.ofReal ((dyadicFluctuation a X k ω) ^ 2) := by
      ext ω
      rw [ENNReal.ofReal_pow (hfluct_nonneg k ω), ← Real.eNorm_eq_ofReal (hfluct_nonneg k ω)]
    rw [hsq_eq]
    exact (hfluct_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_tsum hfluct_meas]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hterm : ∀ k : ℕ+,
      ∫⁻ ω, ‖dyadicFluctuation a X k ω‖ₑ ^ 2 ∂P =
        ENNReal.ofReal (∫ ω, (dyadicFluctuation a X k ω) ^ 2 ∂P) := by
    intro k
    rw [ofReal_integral_eq_lintegral_ofReal (hfluct_int k)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_pow (hfluct_nonneg k ω), ← Real.eNorm_eq_ofReal (hfluct_nonneg k ω)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ k ∈ s, ∫ ω, (dyadicFluctuation a X k ω) ^ 2 ∂P
      ≤ ∑ k ∈ s, ((k : ℕ) : ℝ) ^ 2 *
          ∑ n ∈ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2),
            ∑ m ∈ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2),
              ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ :=
        Finset.sum_le_sum fun k _ ↦ (dyadicFluctuation_sq_bound hX k).2
    _ ≤ L := by
        refine disjoint_blocks_weighted_sum_le_tsum hL
          (fun k : ℕ+ ↦ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2))
          (fun k : ℕ+ ↦ ((k : ℕ) : ℝ)) ?_ ?_ ?_ ?_ s
        · intro k n hn
          exact le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp hn).1
        · intro k₁ k₂ hne
          rw [Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_Icc] at h1 h2
          have hne' : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun h ↦ hne (Subtype.ext h)
          have hpos1 : 1 ≤ 2 ^ (k₁ : ℕ) := Nat.one_le_two_pow
          have hpos2 : 1 ≤ 2 ^ (k₂ : ℕ) := Nat.one_le_two_pow
          rcases lt_or_gt_of_ne hne' with hlt | hlt
          · have : 2 ^ ((k₁ : ℕ) + 1) ≤ 2 ^ (k₂ : ℕ) := Nat.pow_le_pow_right (by norm_num) hlt
            omega
          · have : 2 ^ ((k₂ : ℕ) + 1) ≤ 2 ^ (k₁ : ℕ) := Nat.pow_le_pow_right (by norm_num) hlt
            omega
        · intro k; exact Nat.cast_nonneg _
        · intro k n hn
          rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
          rw [Real.rpow_natCast]
          have hle : (2 ^ (k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          linarith

private lemma ennreal_add_sq_le (u v : ℝ≥0∞) :
    (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  by_cases hu : u = ⊤
  · subst hu; simp [ENNReal.top_pow two_ne_zero]
  by_cases hv : v = ⊤
  · subst hv; simp [ENNReal.top_pow two_ne_zero]
  lift u to NNReal using hu
  lift v to NNReal using hv
  norm_cast
  change ((u + v : NNReal) ^ 2 : ℝ) ≤ (2 * u ^ 2 + 2 * v ^ 2 : ℝ)
  push_cast
  nlinarith [sq_nonneg ((u : ℝ) - (v : ℝ))]

private lemma partialSum_enorm_le_dyadic {Ω 𝕜 : Type*} [RCLike 𝕜]
    (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) (n : ℕ+) (ω : Ω) :
    ‖partialSum a X n ω‖ₑ ≤
      (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) + ⨆ k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ := by
  let k := Nat.log 2 (n : ℕ)
  have hk_le : 2 ^ k ≤ (n : ℕ) := Nat.pow_log_le_self 2 n.pos.ne'
  have hk_lt : (n : ℕ) < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n : ℕ)
  by_cases heq : (n : ℕ) = 2 ^ (k + 1) - 1
  · have hps : partialSum a X n ω = ∑ j ∈ Finset.range (k + 1), dyadicChunk a X j ω := by
      rw [sum_dyadicChunk_eq_partialSum, heq]
    rw [hps]
    calc ‖∑ j ∈ Finset.range (k + 1), dyadicChunk a X j ω‖ₑ
        ≤ ∑ j ∈ Finset.range (k + 1), ‖dyadicChunk a X j ω‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ := sum_le_tsum _
      _ ≤ (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) + ⨆ m : ℕ+, ‖dyadicFluctuation a X m ω‖ₑ :=
          le_self_add
  · have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have h1 : (n : ℕ) = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp (by simpa [hk0] using hk_lt)) (by simpa [hk0] using hk_le)
      exact heq (by simp [hk0, h1])
    let kp : ℕ+ := ⟨k, hk_pos⟩
    have hsplit : partialSum a X n ω =
        (∑ j ∈ Finset.range k, dyadicChunk a X j ω) +
          ∑ m ∈ Finset.Icc (2 ^ k) (n : ℕ), a m * X m ω := by
      rw [sum_dyadicChunk_eq_partialSum]
      have hle : 2 ^ k - 1 ≤ (n : ℕ) := by omega
      have hsub := partialSum_sub_partialSum a X hle ω
      have h1 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
      rw [h1] at hsub
      rw [← hsub]
      ring
    have hfluct : ‖∑ m ∈ Finset.Icc (2 ^ k) (n : ℕ), a m * X m ω‖ ≤
        dyadicFluctuation a X kp ω := by
      dsimp only [dyadicFluctuation]
      refine Finset.le_sup' (f := fun j ↦ ‖∑ m ∈ Finset.Icc (2 ^ k) j, a m * X m ω‖) ?_
      have hkp : (kp : ℕ) = k := rfl
      rw [Finset.mem_Icc, hkp]
      omega
    rw [hsplit]
    calc ‖(∑ j ∈ Finset.range k, dyadicChunk a X j ω) +
            ∑ m ∈ Finset.Icc (2 ^ k) (n : ℕ), a m * X m ω‖ₑ
        ≤ ‖∑ j ∈ Finset.range k, dyadicChunk a X j ω‖ₑ +
            ‖∑ m ∈ Finset.Icc (2 ^ k) (n : ℕ), a m * X m ω‖ₑ := eNorm_add_le _ _
      _ ≤ (∑ j ∈ Finset.range k, ‖dyadicChunk a X j ω‖ₑ) + ‖dyadicFluctuation a X kp ω‖ₑ := by
          gcongr
          · exact eNorm_sum_le _ _
          · rw [← ofReal_norm, Real.eNorm_eq_ofReal (le_trans (norm_nonneg _) hfluct)]
            exact ENNReal.ofReal_le_ofReal hfluct
      _ ≤ (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) + ⨆ m : ℕ+, ‖dyadicFluctuation a X m ω‖ₑ := by
          gcongr
          · exact sum_le_tsum _
          · exact le_iSup (fun m : ℕ+ ↦ ‖dyadicFluctuation a X m ω‖ₑ) kp

/-! ### Theorem 1: Almost Sure Convergence and Sharp Maximal Inequality -/

/-- **Theorem 1** (`main.tex:106-111`, label: `Nderhe`): extended-nonnegative maximal inequality for
partial sums of dependent `L²` random variables with sharp constant `8`. -/
theorem theorem1_lintegral_maximal_sq_le {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜}
    (hX : ∀ n : ℕ+, MemLp (X n) 2 P)
    (hL : Summable (menshovWeight P a X)) :
    ∫⁻ ω, (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ^ 2 ∂P ≤
      ENNReal.ofReal (8 * ∑' p : ℕ+ × ℕ+, menshovWeight P a X p) := by
  let L := ∑' p : ℕ+ × ℕ+, menshovWeight P a X p
  have hL_nonneg : 0 ≤ L := tsum_nonneg fun p ↦ menshovWeight_nonneg P a X p
  have hpt : ∀ ω : Ω, (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ^ 2 ≤
      2 * (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) ^ 2 +
        2 * (∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2) := by
    intro ω
    have hsup : ⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ ≤
        (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) + ⨆ k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ :=
      iSup_le fun n ↦ partialSum_enorm_le_dyadic a X n ω
    have hfluct_sq : (⨆ k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ) ^ 2 ≤
        ∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2 := by
      have h1 : ⨆ k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ≤
          (∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        refine iSup_le fun k ↦ ?_
        have hk : ‖dyadicFluctuation a X k ω‖ₑ ^ 2 ≤
            ∑' m : ℕ+, ‖dyadicFluctuation a X m ω‖ₑ ^ 2 :=
          le_tsum (fun m : ℕ+ ↦ ‖dyadicFluctuation a X m ω‖ₑ ^ 2) k
        calc ‖dyadicFluctuation a X k ω‖ₑ
            = (‖dyadicFluctuation a X k ω‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← ENNReal.rpow_mul]; norm_num
          _ = (‖dyadicFluctuation a X k ω‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
              rw [ENNReal.rpow_two]
          _ ≤ (∑' m : ℕ+, ‖dyadicFluctuation a X m ω‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow hk (by norm_num)
      calc (⨆ k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ) ^ 2
          ≤ ((∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left' h1 2
        _ = ∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2 := by
            rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
            norm_num
    calc (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ^ 2
        ≤ ((∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) +
            ⨆ k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ) ^ 2 := pow_le_pow_left' hsup 2
      _ ≤ 2 * (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) ^ 2 +
            2 * (⨆ k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ) ^ 2 := ennreal_add_sq_le _ _
      _ ≤ 2 * (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) ^ 2 +
            2 * ∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2 := by gcongr
  have hmeas_chunk : AEMeasurable (fun ω ↦ (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) ^ 2) P := by
    refine (AEMeasurable.tsum fun j ↦ ?_).pow_const 2
    exact (memLp_finset_weighted_sum (a := a) fun n hn ↦
      hX ⟨n, le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp hn).1⟩).aestronglyMeasurable.eNorm
  calc ∫⁻ ω, (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) ^ 2 +
          2 * ∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2) ∂P := lintegral_mono hpt
    _ = ∫⁻ ω, 2 * (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) ^ 2 ∂P +
          ∫⁻ ω, 2 * ∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2 ∂P :=
        lintegral_add_left' (hmeas_chunk.const_mul 2) _
    _ = 2 * ∫⁻ ω, (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) ^ 2 ∂P +
          2 * ∫⁻ ω, ∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2 * ENNReal.ofReal (3 * L) + 2 * ENNReal.ofReal L := by
        gcongr
        · exact lintegral_tsum_dyadicChunk_sq_le hX hL
        · exact lintegral_tsum_dyadicFluctuation_sq_le hX hL
    _ = ENNReal.ofReal (8 * L) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

private lemma summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f := by
  have hnn : Summable fun i ↦ (f i).toNNReal :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp h
  simpa [Real.coe_toNNReal _ (hf _)] using NNReal.summable_coe.mpr hnn

/-- **Theorem 1** (`main.tex:106-111`, label: `Nderhe`): generalized Menshov–Rademacher theorem for
`L²` random sequences; finiteness of the weighted Gram sum implies almost sure convergence of
`∑_{n=1}^∞ a_n X_n` and the maximal `L²` bound with constant `8`. -/
theorem theorem1_ae_convergent_and_maximal_bound {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜}
    (hX : ∀ n : ℕ+, MemLp (X n) 2 P)
    (hL : Summable (menshovWeight P a X)) :
    (∀ᵐ ω ∂P, ∃ S : 𝕜, Tendsto (fun N : ℕ ↦ partialSum a X N ω) atTop (nhds S)) ∧
      (∀ᵐ ω ∂P, BddAbove (Set.range fun n : ℕ+ ↦ ‖partialSum a X n ω‖)) ∧
      Integrable (fun ω ↦ (⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2) P ∧
      ∫ ω, (⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2 ∂P ≤
        8 * ∑' p : ℕ+ × ℕ+, menshovWeight P a X p := by
  let L := ∑' p : ℕ+ × ℕ+, menshovWeight P a X p
  have hL_nonneg : 0 ≤ L := tsum_nonneg fun p ↦ menshovWeight_nonneg P a X p
  have hchunk_fin : ∀ᵐ ω ∂P, (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) ^ 2 < ⊤ := by
    have hmeas : AEMeasurable (fun ω ↦ (∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ) ^ 2) P :=
      (AEMeasurable.tsum fun j ↦ (memLp_finset_weighted_sum (a := a) fun n hn ↦
        hX ⟨n, le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp hn).1⟩).aestronglyMeasurable.eNorm
        ).pow_const 2
    exact ae_lt_top' hmeas
      ((lt_of_le_of_lt (lintegral_tsum_dyadicChunk_sq_le hX hL) ENNReal.ofReal_lt_top).ne)
  have hfluct_fin : ∀ᵐ ω ∂P, ∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2 < ⊤ := by
    have hmeas : AEMeasurable (fun ω ↦ ∑' k : ℕ+, ‖dyadicFluctuation a X k ω‖ₑ ^ 2) P := by
      refine AEMeasurable.tsum fun k ↦ ?_
      have hint := (dyadicFluctuation_sq_bound (a := a) hX k).1
      have hfluct_nonneg : ∀ ω, 0 ≤ dyadicFluctuation a X k ω := fun ω ↦ by
        dsimp only [dyadicFluctuation]
        have hmem : 2 ^ (k : ℕ) ∈ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2) := by
          have hk : 2 ≤ 2 ^ (k : ℕ) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) k.pos)
          rw [Finset.mem_Icc, pow_succ]
          omega
        exact le_trans (norm_nonneg _)
          (Finset.le_sup' (f := fun j ↦ ‖∑ n ∈ Finset.Icc (2 ^ (k : ℕ)) j, a n * X n ω‖) hmem)
      have hsq_eq : (fun ω ↦ ‖dyadicFluctuation a X k ω‖ₑ ^ 2) =
          fun ω ↦ ENNReal.ofReal ((dyadicFluctuation a X k ω) ^ 2) := by
        ext ω
        rw [ENNReal.ofReal_pow (hfluct_nonneg ω), ← Real.eNorm_eq_ofReal (hfluct_nonneg ω)]
      rw [hsq_eq]
      exact hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    exact ae_lt_top' hmeas
      ((lt_of_le_of_lt (lintegral_tsum_dyadicFluctuation_sq_le hX hL) ENNReal.ofReal_lt_top).ne)
  have hsup_meas : AEMeasurable (fun ω ↦ ⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) P :=
    AEMeasurable.iSup fun n ↦ by
      have hmem : MemLp (partialSum a X n) 2 P := by
        have hfun : partialSum a X n = fun ω ↦ ∑ m ∈ Finset.Icc 1 (n : ℕ), a m * X m ω :=
          funext fun ω ↦ partialSum_def a X n ω
        rw [hfun]
        exact memLp_finset_weighted_sum (a := a) fun m hm ↦ hX ⟨m, (Finset.mem_Icc.mp hm).1⟩
      exact hmem.aestronglyMeasurable.eNorm
  have hlint := theorem1_lintegral_maximal_sq_le hX hL
  have hsup_fin : ∀ᵐ ω ∂P, (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ^ 2 < ⊤ :=
    ae_lt_top' (hsup_meas.pow_const 2) ((lt_of_le_of_lt hlint ENNReal.ofReal_lt_top).ne)
  have hconv : ∀ᵐ ω ∂P, ∃ S : 𝕜, Tendsto (fun N : ℕ ↦ partialSum a X N ω) atTop (nhds S) := by
    filter_upwards [hchunk_fin, hfluct_fin] with ω hcf hff
    have hcf' : ∑' j : ℕ, ‖dyadicChunk a X j ω‖ₑ ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.top_pow two_ne_zero] at hcf
      exact lt_irrefl _ hcf
    have hsum_norm : Summable (fun j : ℕ ↦ ‖dyadicChunk a X j ω‖) :=
      summable_of_tsum_ofReal_ne_top (fun _ ↦ norm_nonneg _)
        (by simpa only [ofReal_norm] using hcf')
    have hsum_chunk : Summable (fun j : ℕ ↦ dyadicChunk a X j ω) := hsum_norm.of_norm
    let S : 𝕜 := ∑' j : ℕ, dyadicChunk a X j ω
    have hsub_tendsto : Tendsto (fun k : ℕ ↦ partialSum a X (2 ^ k - 1) ω) atTop (nhds S) := by
      have h := hsum_chunk.hasSum.tendsto_sum_nat
      exact h.congr fun k ↦ sum_dyadicChunk_eq_partialSum a X k ω
    have hfluct_sq_sum : Summable (fun k : ℕ+ ↦ (dyadicFluctuation a X k ω) ^ 2) := by
      have hnonneg : ∀ k : ℕ+, 0 ≤ dyadicFluctuation a X k ω := fun k ↦ by
        dsimp only [dyadicFluctuation]
        have hmem : 2 ^ (k : ℕ) ∈ Finset.Icc (2 ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1) - 2) := by
          have hk : 2 ≤ 2 ^ (k : ℕ) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) k.pos)
          rw [Finset.mem_Icc, pow_succ]
          omega
        exact le_trans (norm_nonneg _)
          (Finset.le_sup' (f := fun j ↦ ‖∑ n ∈ Finset.Icc (2 ^ (k : ℕ)) j, a n * X n ω‖) hmem)
      refine summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) ?_
      have hrew : (fun k : ℕ+ ↦ ENNReal.ofReal ((dyadicFluctuation a X k ω) ^ 2)) =
          fun k : ℕ+ ↦ ‖dyadicFluctuation a X k ω‖ₑ ^ 2 := by
        ext k
        rw [ENNReal.ofReal_pow (hnonneg k), ← Real.eNorm_eq_ofReal (hnonneg k)]
      rw [hrew]
      exact hff.ne
    have hfluct_tendsto : Tendsto
        (fun k : ℕ ↦ if hk : 0 < k then dyadicFluctuation a X ⟨k, hk⟩ ω else 0)
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hsq_ev : ∀ᶠ k : ℕ+ in cofinite, (dyadicFluctuation a X k ω) ^ 2 < ε ^ 2 := by
        have ht := hfluct_sq_sum.tendsto_cofinite_zero
        exact (Metric.tendsto_nhds.mp ht (ε ^ 2) (sq_pos_of_pos hε)).mono fun k hk ↦ by
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk
      rw [Filter.eventually_cofinite] at hsq_ev
      let bad : Finset ℕ := hsq_ev.toFinset.image Subtype.val
      refine ⟨bad.sup id + 1, fun k hk ↦ ?_⟩
      have hk_pos : 0 < k := by omega
      simp only [hk_pos, dite_true, Real.dist_eq, sub_zero]
      have hnonneg : 0 ≤ dyadicFluctuation a X ⟨k, hk_pos⟩ ω := by
        dsimp only [dyadicFluctuation]
        have hmem : 2 ^ k ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 2) := by
          have h2k : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk_pos)
          rw [Finset.mem_Icc, pow_succ]
          omega
        exact le_trans (norm_nonneg _)
          (Finset.le_sup' (f := fun j ↦ ‖∑ n ∈ Finset.Icc (2 ^ k) j, a n * X n ω‖) hmem)
      rw [abs_of_nonneg hnonneg]
      have hnot : (⟨k, hk_pos⟩ : ℕ+) ∉ hsq_ev.toFinset := by
        intro hmem
        have hkbad : k ∈ bad := Finset.mem_image.mpr ⟨⟨k, hk_pos⟩, hmem, rfl⟩
        have hle := Finset.le_sup (f := id) hkbad
        simp only [id_eq] at hle
        omega
      have hsq_lt : (dyadicFluctuation a X ⟨k, hk_pos⟩ ω) ^ 2 < ε ^ 2 := by
        by_contra hge
        exact hnot (hsq_ev.mem_toFinset.mpr hge)
      nlinarith
    refine ⟨S, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hsub_tendsto (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hfluct_tendsto (ε / 2) (half_pos hε)
    refine ⟨2 ^ (max K₁ (max K₂ 1)), fun N hN ↦ ?_⟩
    let k := Nat.log 2 N
    have hK_le : max K₁ (max K₂ 1) ≤ k := by
      exact Nat.le_log_of_pow_le (by norm_num) hN
    have hk_pos : 0 < k := by omega
    have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hK_le
    have hk2 : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK_le
    have hNk_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by
      have : 1 ≤ 2 ^ (max K₁ (max K₂ 1)) := Nat.one_le_two_pow
      omega)
    have hNk_lt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    rw [dist_eq_norm]
    by_cases heq : N = 2 ^ (k + 1) - 1
    · rw [heq]
      have h1 := hK₁ (k + 1) (by omega)
      rw [dist_eq_norm] at h1
      linarith
    · have hsplit : partialSum a X N ω - S =
          (partialSum a X (2 ^ k - 1) ω - S) + ∑ m ∈ Finset.Icc (2 ^ k) N, a m * X m ω := by
        have hsub := partialSum_sub_partialSum a X (show 2 ^ k - 1 ≤ N by omega) ω
        have h1 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
        rw [h1] at hsub
        rw [← hsub]
        ring
      have hfl : ‖∑ m ∈ Finset.Icc (2 ^ k) N, a m * X m ω‖ ≤
          dyadicFluctuation a X ⟨k, hk_pos⟩ ω := by
        dsimp only [dyadicFluctuation]
        refine Finset.le_sup' (f := fun j ↦ ‖∑ m ∈ Finset.Icc (2 ^ k) j, a m * X m ω‖) ?_
        rw [Finset.mem_Icc]
        change 2 ^ k ≤ N ∧ N ≤ 2 ^ (k + 1) - 2
        omega
      have h1 : ‖partialSum a X (2 ^ k - 1) ω - S‖ < ε / 2 := by
        simpa [dist_eq_norm] using hK₁ k hk1
      have h2 : dyadicFluctuation a X ⟨k, hk_pos⟩ ω < ε / 2 := by
        have hk2' := hK₂ k hk2
        simp only [hk_pos, dite_true, Real.dist_eq, sub_zero] at hk2'
        have hnonneg : 0 ≤ dyadicFluctuation a X ⟨k, hk_pos⟩ ω := le_trans (norm_nonneg _) hfl
        rwa [abs_of_nonneg hnonneg] at hk2'
      rw [hsplit]
      calc ‖(partialSum a X (2 ^ k - 1) ω - S) + ∑ m ∈ Finset.Icc (2 ^ k) N, a m * X m ω‖
          ≤ ‖partialSum a X (2 ^ k - 1) ω - S‖ + ‖∑ m ∈ Finset.Icc (2 ^ k) N, a m * X m ω‖ :=
            norm_add_le _ _
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
  have hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun n : ℕ+ ↦ ‖partialSum a X n ω‖) := by
    filter_upwards [hsup_fin] with ω hω
    have htop : (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ≠ ⊤ := by
      intro h
      rw [h, ENNReal.top_pow two_ne_zero] at hω
      exact lt_irrefl _ hω
    refine ⟨(⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal htop, ofReal_norm]
    exact le_iSup (fun m : ℕ+ ↦ ‖partialSum a X m ω‖ₑ) n
  have hciSup_ae : ∀ᵐ ω ∂P,
      ⨆ n : ℕ+, ‖partialSum a X n ω‖ = (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ).toReal := by
    filter_upwards [hsup_fin] with ω hω
    have htop : (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ≠ ⊤ := by
      intro h
      rw [h, ENNReal.top_pow two_ne_zero] at hω
      exact lt_irrefl _ hω
    have hbdd_ω : BddAbove (Set.range fun n : ℕ+ ↦ ‖partialSum a X n ω‖) := by
      refine ⟨(⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ).toReal, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [← ENNReal.ofReal_le_iff_le_toReal htop, ofReal_norm]
      exact le_iSup (fun m : ℕ+ ↦ ‖partialSum a X m ω‖ₑ) n
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun n ↦ ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal htop, ofReal_norm]
      exact le_iSup (fun m : ℕ+ ↦ ‖partialSum a X m ω‖ₑ) n
    · rw [← ENNReal.le_ofReal_iff_toReal_le htop
        (le_trans (norm_nonneg _) (le_ciSup hbdd_ω 1))]
      refine iSup_le fun n ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd_ω n)
  have hsq_meas : AEStronglyMeasurable (fun ω ↦ (⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2) P := by
    refine (hsup_meas.ennreal_toReal.pow_const 2).aestronglyMeasurable.congr ?_
    filter_upwards [hciSup_ae] with ω hω
    rw [hω]
  have hsq_enorm_ae : ∀ᵐ ω ∂P,
      ‖(⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2‖ₑ = (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ^ 2 := by
    filter_upwards [hciSup_ae, hsup_fin] with ω hω hfin
    have htop : (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ≠ ⊤ := by
      intro h
      rw [h, ENNReal.top_pow two_ne_zero] at hfin
      exact lt_irrefl _ hfin
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), hω, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal htop]
  have hfin_int : HasFiniteIntegral (fun ω ↦ (⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2) P := by
    rw [HasFiniteIntegral, lintegral_congr_ae hsq_enorm_ae]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ (⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2) P :=
    ⟨hsq_meas, hfin_int⟩
  have hbound : ∫ ω, (⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2 ∂P ≤ 8 * L := by
    have h1 : ENNReal.ofReal (∫ ω, (⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2 ∂P) ≤
        ENNReal.ofReal (8 * L) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      calc ∫⁻ ω, ENNReal.ofReal ((⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2) ∂P
          = ∫⁻ ω, ‖(⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2‖ₑ ∂P :=
            lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal (sq_nonneg _)).symm
        _ = ∫⁻ ω, (⨆ n : ℕ+, ‖partialSum a X n ω‖ₑ) ^ 2 ∂P := lintegral_congr_ae hsq_enorm_ae
        _ ≤ ENNReal.ofReal (8 * L) := hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  exact ⟨hconv, hbdd, hint, hbound⟩

/-- **Theorem 1** (`main.tex:106-111`, label: `Nderhe`): generalized Menshov–Rademacher theorem
under the unit second-moment condition `𝔼[‖X_n‖^2] = 1`. -/
theorem theorem1_unit_second_moment {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜}
    (hX_meas : ∀ n : ℕ+, AEStronglyMeasurable (X n) P)
    (hX_sq : ∀ n : ℕ+, ∫ ω, ‖X n ω‖ ^ 2 ∂P = 1)
    (hL : Summable (menshovWeight P a X)) :
    (∀ᵐ ω ∂P, ∃ S : 𝕜, Tendsto (fun N : ℕ ↦ partialSum a X N ω) atTop (nhds S)) ∧
      (∀ᵐ ω ∂P, BddAbove (Set.range fun n : ℕ+ ↦ ‖partialSum a X n ω‖)) ∧
      Integrable (fun ω ↦ (⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2) P ∧
      ∫ ω, (⨆ n : ℕ+, ‖partialSum a X n ω‖) ^ 2 ∂P ≤
        8 * ∑' p : ℕ+ × ℕ+, menshovWeight P a X p := by
  have hX : ∀ n : ℕ+, MemLp (X n) 2 P := fun n ↦ by
    rw [memLp_two_iff_integrable_sq_norm (hX_meas n)]
    by_contra hnot
    have h0 : ∫ ω, ‖X n ω‖ ^ 2 ∂P = 0 := integral_undef hnot
    linarith [hX_sq n]
  exact theorem1_ae_convergent_and_maximal_bound hX hL

/-- Explicit non-vacuity witness for `theorem1_unit_second_moment` on `AddCircle (1 : ℝ)` with
normalized Haar measure and Fourier characters. -/
theorem theorem1_nonvacuous_witness :
    ∃ (a : ℕ → ℂ) (X : ℕ → AddCircle (1 : ℝ) → ℂ),
      a 1 ≠ 0 ∧ a 2 ≠ 0 ∧
      (∀ n : ℕ+, AEStronglyMeasurable (X n) haarAddCircle) ∧
      (∀ n : ℕ+, ∫ t, ‖X n t‖ ^ 2 ∂haarAddCircle = 1) ∧
      Summable (menshovWeight haarAddCircle a X) ∧
      (∀ᵐ t ∂haarAddCircle, ∃ S : ℂ, Tendsto (fun N : ℕ ↦ partialSum a X N t) atTop (nhds S)) ∧
      Integrable (fun t ↦ (⨆ n : ℕ+, ‖partialSum a X n t‖) ^ 2) haarAddCircle ∧
      ∫ t, (⨆ n : ℕ+, ‖partialSum a X n t‖) ^ 2 ∂haarAddCircle ≤
        8 * ∑' p : ℕ+ × ℕ+, menshovWeight haarAddCircle a X p := by
  let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else if n = 2 then (1 / 2 : ℂ) else 0
  let X : ℕ → AddCircle (1 : ℝ) → ℂ := fun n t ↦ (fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ)
  have hX_meas : ∀ n : ℕ+, AEStronglyMeasurable (X n) haarAddCircle := fun n ↦
    (fourier (T := (1 : ℝ)) (n : ℤ)).continuous.aestronglyMeasurable
  have hX_sq : ∀ n : ℕ+, ∫ t, ‖X n t‖ ^ 2 ∂haarAddCircle = 1 := fun n ↦ by
    have hpt : (fun t : AddCircle (1 : ℝ) ↦ ‖X n t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext t
      simp [X, Circle.norm_coe]
    rw [hpt]
    simp
  have hL : Summable (menshovWeight haarAddCircle a X) := by
    let F : Finset (ℕ+ × ℕ+) :=
      ({(1 : ℕ+), (2 : ℕ+)} : Finset ℕ+) ×ˢ ({(1 : ℕ+), (2 : ℕ+)} : Finset ℕ+)
    refine summable_of_ne_finset_zero (s := F) fun p hp ↦ ?_
    rw [menshovWeight_def]
    have hnot : (p.1 : ℕ) ≠ 1 ∧ (p.1 : ℕ) ≠ 2 ∨ (p.2 : ℕ) ≠ 1 ∧ (p.2 : ℕ) ≠ 2 := by
      by_contra h
      push Not at h
      apply hp
      simp only [F, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · by_cases h1 : (p.1 : ℕ) = 1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext (h.1 h1))
      · by_cases h2 : (p.2 : ℕ) = 1
        · exact Or.inl (Subtype.ext h2)
        · exact Or.inr (Subtype.ext (h.2 h2))
    rcases hnot with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [a, h1, h2]
    · simp [a, h1, h2]
  obtain ⟨hconv, _, hint, hbound⟩ := theorem1_unit_second_moment hX_meas hX_sq hL
  refine ⟨a, X, ?_, ?_, hX_meas, hX_sq, hL, hconv, hint, hbound⟩
  · simp [a]
  · simp [a]

end Papers.arxiv_2103_09594
