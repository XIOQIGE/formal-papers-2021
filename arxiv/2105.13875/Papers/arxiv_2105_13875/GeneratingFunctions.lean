module

/- Source paper attribution (adapted work):
   Adapted from: Prabh Simrat Kaur, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji,
   "Minimal excludant over partitions into distinct parts", arXiv:2105.13875,
   https://arxiv.org/abs/2105.13875. Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2105_13875.ExcludantBijections
public import Papers.arxiv_2105_13875.Excludants
public import Papers.arxiv_2105_13875.QSeriesIdentities

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import PaperLib.Combinatorics.Overpartition.GeneratingSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Functions and Positivity for Distinct-Part Excludants

This module establishes the four generating-function theorems and the positivity corollary of
Kaur--Bhoria--Eyyunni--Maji (`arXiv:2105.13875`) over any complete normed field $\mathbb{K}$ for
$\lVert q \rVert < 1$ (specializing to $\mathbb{R}$ and $\mathbb{C}$), together with the formal
power-series identification $U(n) = a_d(n)$:

- **Theorem `\ref{sigma_d_mex}`**:
  $\sum_{n=0}^{\infty} \sigma_d\mathrm{mex}(n) q^n = (-q; q)_\infty\,\sigma(q)$,
  along with `\eqref{sigma_d mexgfn}`:
  $\sum_{n=0}^{\infty} \sigma_d\mathrm{mex}(n) q^n =
   (-q; q)_\infty \sum_{m=1}^{\infty} \frac{m q^{\binom{m}{2}}}{(-q; q)_m}$.
- **Theorem `\ref{a_d(n)}` and Uncu's theorem**:
  $\sum_{n=0}^{\infty} U(n) q^n = \sum_{n=0}^{\infty} a_d(n) q^n =
   (-q; q)_\infty \sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n+1}{2}}}{(-q; q)_n}$,
  and $U(n) = a_d(n) \ge 0$ for all $n \ge 0$.
- **Corollary `\ref{gen_uncu}`**:
  $U(n) > 0$ for all $n \ne 1$, with $U(1) = 0$.
- **Theorem `\ref{Sigma_d_MOEX}`**:
  $\sum_{n=0}^{\infty} \sigma_d\mathrm{moex}(n) q^n =
   (-q; q)_\infty\left(1 + 2\sum_{n=1}^{\infty} \frac{q^{n^2}}{(-q; q^2)_n}\right) =
   (-q; q)_\infty\left(1 + 2\sum_{n=1}^{\infty} (-1)^{n-1} q^n (q^2; q^2)_{n-1}\right) =
   (-q; q)_\infty (1 + \sigma^*(-q))$.
- **Theorem `\ref{MAEX_D(N)}`**:
  $\sum_{n=0}^{\infty} \sigma_d\mathrm{maex}(n) q^n =
   \sum_{k=1}^{\infty} k (-q; q)_{k-1} \sum_{m=1}^{\infty} q^{m(m+1)/2 + k m}$.

## Main declarations

- `Papers.arxiv_2105_13875.tsum_distinctCountMinPartGt_mul_pow`:
  $\sum_{m=0}^{\infty} p_d(m, i) q^m = (-q^{i+1}; q)_\infty$.
- `Papers.arxiv_2105_13875.tsum_sigmaDMex_mul_pow`: Theorem `\ref{sigma_d_mex}`.
- `Papers.arxiv_2105_13875.tsum_sigmaDMex_mul_pow_eq_weighted`: `\eqref{sigma_d mexgfn}`.
- `Papers.arxiv_2105_13875.tsum_oddMexDistinctCount_mul_pow`,
  `Papers.arxiv_2105_13875.tsum_uncuCoeff_mul_pow`: Theorem `\ref{a_d(n)}`.
- `Papers.arxiv_2105_13875.uncuCoeff_eq_oddMexDistinctCount`,
  `Papers.arxiv_2105_13875.uncuCoeff_nonneg`,
  `Papers.arxiv_2105_13875.uncuCoeff_pos_of_ne_one`, `Papers.arxiv_2105_13875.uncuCoeff_one`:
  Uncu's theorem, Theorem `\ref{a_d(n)}`, and Corollary `\ref{gen_uncu}`.
- `Papers.arxiv_2105_13875.tsum_sigmaDMoex_mul_pow`,
  `Papers.arxiv_2105_13875.tsum_sigmaDMoex_mul_pow_eq_chern`,
  `Papers.arxiv_2105_13875.tsum_sigmaDMoex_mul_pow_eq_sigmaStar`: Theorem `\ref{Sigma_d_MOEX}`.
- `Papers.arxiv_2105_13875.tsum_sigmaDMaex_mul_pow`: Theorem `\ref{MAEX_D(N)}`.

## Source correspondence

Corresponds to Sections 2 and 4 of `main.tex`
(`arXiv:2105.13875`):
- Theorem `\ref{sigma_d_mex}`: `Papers.arxiv_2105_13875.tsum_sigmaDMex_mul_pow`.
- Theorem 2.3 (Uncu): `Papers.arxiv_2105_13875.uncuCoeff_nonneg`.
- Theorem `\ref{a_d(n)}`: `Papers.arxiv_2105_13875.tsum_oddMexDistinctCount_mul_pow`,
  `Papers.arxiv_2105_13875.uncuCoeff_eq_oddMexDistinctCount`,
  `Papers.arxiv_2105_13875.tsum_uncuCoeff_mul_pow`.
- Corollary `\ref{gen_uncu}`: `Papers.arxiv_2105_13875.uncuCoeff_pos_of_ne_one`,
  `Papers.arxiv_2105_13875.uncuCoeff_one`.
- Theorem `\ref{Sigma_d_MOEX}`: `Papers.arxiv_2105_13875.tsum_sigmaDMoex_mul_pow`,
  `Papers.arxiv_2105_13875.tsum_sigmaDMoex_mul_pow_eq_chern`,
  `Papers.arxiv_2105_13875.tsum_sigmaDMoex_mul_pow_eq_sigmaStar`.
- Theorem `\ref{MAEX_D(N)}`: `Papers.arxiv_2105_13875.tsum_sigmaDMaex_mul_pow`.

## Formalization Notes

None.
-/

public section

open Filter Nat.Partition
open scoped Topology BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2105_13875

/-! ### Private Helpers -/

private lemma norm_natCast_le_real {𝕜 : Type*} [NormedField 𝕜] (m : ℕ) :
    ‖(m : 𝕜)‖ ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

private lemma sum_Icc_one_id (k : ℕ) : (Finset.Icc 1 k).sum id = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos r), ih, id_eq]
    have h1 : 2 ∣ r * (r + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
    have h2 : 2 ∣ (r + 1) * (r + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1))
    have h3 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
    have h4 : (r + 1) * (r + 1 + 1) = (r + 1) * (r + 2) := rfl
    omega

private lemma finset_Ico_zero (n : ℕ) : Finset.Ico 0 n = Finset.range n := by
  ext x; simp

/-! ### Finite Subset-Product Generating Functions on Distinct-Part Partitions -/

section SubsetProducts

private lemma prod_one_add_pow_eq_sum_powerset {R : Type*} [CommRing R] (S : Finset ℕ) (q : R) :
    ∏ a ∈ S, (1 + q ^ a) = ∑ T ∈ S.powerset, q ^ (T.sum id) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_powerset_insert ha, add_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
    rw [Finset.sum_insert haT, id_eq, pow_add]

private lemma card_powerset_filter_sum_eq {S : Finset ℕ} (hS : ∀ a ∈ S, 0 < a) (n : ℕ) :
    #{T ∈ S.powerset | T.sum id = n} = #{p ∈ distincts n | ∀ a ∈ p.parts, a ∈ S} := by
  refine Finset.card_bij
    (fun T hT ↦
      ⟨T.val,
        fun ha ↦ hS _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 ha),
        by
          have hs : T.sum id = n := (Finset.mem_filter.mp hT).2
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id] at hs
          exact hs⟩) ?_ ?_ ?_
  · intro T hT
    have hmem := Finset.mem_filter.mp hT
    rw [Finset.mem_filter, mem_distincts_iff]
    exact ⟨T.nodup, fun a ha ↦ Finset.mem_powerset.mp hmem.1 ha⟩
  · intro T₁ _ T₂ _ heq
    exact Finset.val_injective (congrArg Nat.Partition.parts heq)
  · intro p hp
    have hmem := Finset.mem_filter.mp hp
    let T : Finset ℕ := ⟨p.parts, mem_distincts_iff.mp hmem.1⟩
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hmem.2, ?_⟩, Nat.Partition.ext rfl⟩
    change (Finset.mk p.parts _).sum id = n
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id]
    exact p.parts_sum

private lemma prod_one_add_pow_eq_sum_distincts {R : Type*} [CommRing R] {S : Finset ℕ}
    (hS : ∀ a ∈ S, 0 < a) (M : ℕ) (hM : S.sum id ≤ M) (q : R) :
    ∏ a ∈ S, (1 + q ^ a) =
      ∑ n ∈ Finset.range (M + 1),
        (#{p ∈ distincts n | ∀ a ∈ p.parts, a ∈ S} : R) * q ^ n := by
  rw [prod_one_add_pow_eq_sum_powerset]
  have hfiber := (Finset.sum_fiberwise_of_maps_to (s := S.powerset) (t := Finset.range (M + 1))
    (g := fun T : Finset ℕ ↦ T.sum id) (f := fun T : Finset ℕ ↦ q ^ (T.sum id)) fun T hT ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hT)).trans hM))).symm
  rw [hfiber]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_congr rfl (fun T hT ↦ congrArg (q ^ ·) (Finset.mem_filter.mp hT).2),
    Finset.sum_const, nsmul_eq_mul, card_powerset_filter_sum_eq hS n]

/-- Exact finite-product generating function for `distinctCountPartLt n (k + 1)`:
$(-q; q)_k = \sum_{n=0}^{\binom{k + 1}{2}} p_d^{(< k + 1)}(n) q^n$. -/
theorem qPochhammer_neg_eq_sum_distinctCountPartLt {R : Type*} [CommRing R] (k : ℕ) (q : R) :
    TauCeti.qPochhammer (-q) q k =
      ∑ n ∈ Finset.range (k * (k + 1) / 2 + 1), (distinctCountPartLt n (k + 1) : R) * q ^ n := by
  have hqp : TauCeti.qPochhammer (-q) q k = ∏ a ∈ Finset.Icc 1 k, (1 + q ^ a) := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun a ha ↦ ⟨a - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ha; omega),
        by rw [Finset.mem_Icc] at ha; omega⟩)
      (fun j _ ↦ by rw [neg_mul, sub_neg_eq_add]; ring)
  rw [hqp, prod_one_add_pow_eq_sum_distincts (fun a ha ↦ (Finset.mem_Icc.mp ha).1) _
    (sum_Icc_one_id k).le]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  rw [distinctCountPartLt_def]
  congr 1; ext p
  simp only [mem_distinctsPartLt_iff, Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  intro _
  exact ⟨fun h a ha ↦ Nat.lt_succ_of_le (h a ha).2,
    fun h a ha ↦ ⟨p.parts_pos ha, Nat.le_of_lt_succ (h a ha)⟩⟩

end SubsetProducts

/-! ### Analytic Infinite-Product Generating Functions on $\lVert q \rVert < 1$ -/

section AnalyticGF

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma tendsto_prod_one_add_pow_of_subset {P : ℕ → Prop} [DecidablePred P]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦
      (#{p ∈ distincts n | ∀ a ∈ p.parts, P a} : 𝕜) * q ^ n) ∧
    Tendsto (fun N : ℕ ↦ ∏ a ∈ (Finset.Icc 1 N).filter P, (1 + q ^ a)) atTop
      (𝓝 (∑' n : ℕ, (#{p ∈ distincts n | ∀ a ∈ p.parts, P a} : 𝕜) * q ^ n)) := by
  let c : ℕ → ℕ := fun n ↦ #{p ∈ distincts n | ∀ a ∈ p.parts, P a}
  let cN : ℕ → ℕ → ℕ := fun N n ↦ #{p ∈ distincts n | ∀ a ∈ p.parts, a ∈ (Finset.Icc 1 N).filter P}
  have hc_le : ∀ N n, cN N n ≤ c n := fun N n ↦
    Finset.card_le_card fun p hp ↦ by
      have h := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h.1, fun a ha ↦ (Finset.mem_filter.mp (h.2 a ha)).2⟩
  have hc_eq : ∀ N n, n ≤ N → cN N n = c n := fun N n hn ↦ by
    dsimp only [cN, c]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
    intro _
    exact ⟨fun h a ha ↦ (h a ha).2,
      fun h a ha ↦ ⟨⟨p.parts_pos ha, (p.le_of_mem_parts ha).trans hn⟩, h a ha⟩⟩
  have hnorm_sum : Summable (fun n : ℕ ↦ (c n : ℝ) * ‖q‖ ^ n) := by
    refine summable_of_sum_range_le (fun _ ↦ by positivity) (c := Real.exp (‖q‖ / (1 - ‖q‖)))
      fun N ↦ ?_
    have hS_pos : ∀ a ∈ (Finset.Icc 1 N).filter P, 0 < a := fun a ha ↦
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hM : ((Finset.Icc 1 N).filter P).sum id ≤ max N (((Finset.Icc 1 N).filter P).sum id) :=
      le_max_right _ _
    have hprod_eq := prod_one_add_pow_eq_sum_distincts (R := ℝ) hS_pos
      (max N (((Finset.Icc 1 N).filter P).sum id)) hM ‖q‖
    have hle1 : ∑ n ∈ Finset.range N, (c n : ℝ) * ‖q‖ ^ n ≤
        ∑ n ∈ Finset.range (max N (((Finset.Icc 1 N).filter P).sum id) + 1),
          (cN N n : ℝ) * ‖q‖ ^ n := by
      have hsub : Finset.range N ⊆
          Finset.range (max N (((Finset.Icc 1 N).filter P).sum id) + 1) :=
        Finset.range_mono (by omega)
      calc ∑ n ∈ Finset.range N, (c n : ℝ) * ‖q‖ ^ n
          = ∑ n ∈ Finset.range N, (cN N n : ℝ) * ‖q‖ ^ n := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [hc_eq N n (Finset.mem_range.mp hn).le]
        _ ≤ ∑ n ∈ Finset.range (max N (((Finset.Icc 1 N).filter P).sum id) + 1),
              (cN N n : ℝ) * ‖q‖ ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hprod_le : ∏ a ∈ (Finset.Icc 1 N).filter P, (1 + ‖q‖ ^ a) ≤
        Real.exp (‖q‖ / (1 - ‖q‖)) := by
      have h1 : ∏ a ∈ (Finset.Icc 1 N).filter P, (1 + ‖q‖ ^ a) ≤
          ∏ a ∈ Finset.Icc 1 N, (1 + ‖q‖ ^ a) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
          (fun a _ ↦ by positivity) fun a _ _ ↦ by
            have : 0 ≤ ‖q‖ ^ a := pow_nonneg (norm_nonneg q) a; linarith
      have h2 : ∏ a ∈ Finset.Icc 1 N, (1 + ‖q‖ ^ a) =
          TauCeti.qPochhammer (-‖q‖) ‖q‖ N := by
        rw [TauCeti.qPochhammer_def]
        refine Finset.prod_bij (fun a _ ↦ a - 1)
          (fun a ha ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ha; omega))
          (fun a₁ ha₁ a₂ ha₂ h ↦ by rw [Finset.mem_Icc] at ha₁ ha₂; omega)
          (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos k,
            by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
          (fun a ha ↦ by
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ha1
            rw [Nat.add_sub_cancel, neg_mul, sub_neg_eq_add]; ring)
      have h3 : TauCeti.qPochhammer (-‖q‖) ‖q‖ N ≤ Real.exp (‖q‖ / (1 - ‖q‖)) := by
        have hbd := QCalculus.norm_qPochhammer_le_exp (-‖q‖)
          (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]; exact hq) N
        have hpos : 0 ≤ TauCeti.qPochhammer (-‖q‖) ‖q‖ N := by
          rw [TauCeti.qPochhammer_def]
          exact Finset.prod_nonneg fun k _ ↦ by rw [neg_mul, sub_neg_eq_add]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hpos, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (norm_nonneg q), Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] at hbd
        exact hbd
      exact h1.trans (h2 ▸ h3)
    exact hle1.trans (hprod_eq.symm.trans_le hprod_le)
  have hsum : Summable (fun n : ℕ ↦ (c n : 𝕜) * q ^ n) :=
    Summable.of_norm_bounded hnorm_sum fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (norm_natCast_le_real (c n)) (pow_nonneg (norm_nonneg q) n)
  refine ⟨hsum, ?_⟩
  have hprod_tsum : ∀ N : ℕ,
      ∏ a ∈ (Finset.Icc 1 N).filter P, (1 + q ^ a) = ∑' n : ℕ, (cN N n : 𝕜) * q ^ n := fun N ↦ by
    have hS_pos : ∀ a ∈ (Finset.Icc 1 N).filter P, 0 < a := fun a ha ↦
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    set M := ((Finset.Icc 1 N).filter P).sum id
    rw [prod_one_add_pow_eq_sum_distincts hS_pos M le_rfl q]
    symm
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have h0 : cN N n = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      let pS : Finset ℕ := ⟨p.parts, mem_distincts_iff.mp hmem.1⟩
      have hsub : pS ⊆ (Finset.Icc 1 N).filter P := hmem.2
      have hsum_le : pS.sum id ≤ M := Finset.sum_le_sum_of_subset hsub
      have hp_sum : pS.sum id = n := by
        change (Finset.mk p.parts _).sum id = n
        rw [Finset.sum_eq_multiset_sum, Multiset.map_id]; exact p.parts_sum
      omega
    simp [h0]
  simp_rw [hprod_tsum]
  refine tendsto_tsum_of_dominated_convergence hnorm_sum (fun n ↦ ?_)
    (Eventually.of_forall fun N n ↦ ?_)
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun N hN ↦ ?_⟩)
    change (c n : 𝕜) * q ^ n = (cN N n : 𝕜) * q ^ n
    rw [hc_eq N n hN]
  · rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      ((norm_natCast_le_real (cN N n)).trans (Nat.cast_le.mpr (hc_le N n)))
      (pow_nonneg (norm_nonneg q) n)

/-- **Analytic generating function for $p_d(m, i)$**: for $\lVert q \rVert < 1$,
$$\sum_{m=0}^{\infty} p_d(m, i) q^m = (-q^{i + 1}; q)_\infty.$$ -/
theorem tsum_distinctCountMinPartGt_mul_pow (i : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (distinctCountMinPartGt m i : 𝕜) * q ^ m) =
      TauCeti.qPochhammerInf (-q ^ (i + 1)) q := by
  have ⟨_, htend⟩ := tendsto_prod_one_add_pow_of_subset (P := fun a ↦ i < a) hq
  have hprod_eq : ∀ N : ℕ,
      ∏ a ∈ (Finset.Icc 1 (N + i)).filter (i < ·), (1 + q ^ a) =
        TauCeti.qPochhammer (-q ^ (i + 1)) q N := fun N ↦ by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_bij (fun a _ ↦ a - (i + 1))
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha
        exact Finset.mem_range.mpr (by omega))
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂; omega)
      (fun k hk ↦ ⟨k + (i + 1), by
        rw [Finset.mem_range] at hk
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩)
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha
        rw [neg_mul, sub_neg_eq_add, ← pow_add]
        congr 2; omega)
  have htend1 : Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (-q ^ (i + 1)) q N) atTop
      (𝓝 (∑' m : ℕ, (distinctCountMinPartGt m i : 𝕜) * q ^ m)) :=
    (htend.comp (tendsto_add_atTop_nat i)).congr hprod_eq
  exact tendsto_nhds_unique htend1 (TauCeti.tendsto_qPochhammer hq (-q ^ (i + 1)))

/-- Summability of $\sum_{m=0}^{\infty} p_d(m, i) q^m$ for $\lVert q \rVert < 1$. -/
theorem summable_distinctCountMinPartGt_mul_pow (i : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ (distinctCountMinPartGt m i : 𝕜) * q ^ m :=
  (tendsto_prod_one_add_pow_of_subset (P := fun a ↦ i < a) hq).1

/-- **Analytic generating function for distinct-part partitions**: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} |\mathcal{D}(n)| q^n = (-q; q)_\infty.$$ -/
theorem tsum_card_distincts_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (#(distincts n) : 𝕜) * q ^ n) = TauCeti.qPochhammerInf (-q) q := by
  simpa only [distinctCountMinPartGt_zero_right, zero_add, pow_one] using
    tsum_distinctCountMinPartGt_mul_pow 0 hq

/-- Summability of $\sum_{n=0}^{\infty} |\mathcal{D}(n)| q^n$ for $\lVert q \rVert < 1$. -/
theorem summable_card_distincts_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (#(distincts n) : 𝕜) * q ^ n := by
  simpa only [distinctCountMinPartGt_zero_right] using
    summable_distinctCountMinPartGt_mul_pow 0 hq

/-- **Analytic generating function for odd distinct-part partitions with parts $> 2k + 1$**:
for $\lVert q \rVert < 1$,
$$\sum_{m=0}^{\infty} p_{d,\mathrm{odd}}(m, 2k + 1) q^m = (-q^{2k + 3}; q^2)_\infty.$$ -/
theorem tsum_oddDistinctCountMinPartGt_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (oddDistinctCountMinPartGt m k : 𝕜) * q ^ m) =
      TauCeti.qPochhammerInf (-q ^ (2 * k + 3)) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have ⟨_, htend⟩ := tendsto_prod_one_add_pow_of_subset
    (P := fun a ↦ Odd a ∧ 2 * k + 1 < a) hq
  have hprod_eq : ∀ N : ℕ,
      ∏ a ∈ (Finset.Icc 1 (2 * (N + k) + 1)).filter (fun a ↦ Odd a ∧ 2 * k + 1 < a), (1 + q ^ a) =
        TauCeti.qPochhammer (-q ^ (2 * k + 3)) (q ^ 2) N := fun N ↦ by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_bij (fun a _ ↦ (a - (2 * k + 3)) / 2)
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha
        obtain ⟨⟨_, _⟩, ⟨r, rfl⟩, _⟩ := ha
        exact Finset.mem_range.mpr (by omega))
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
        obtain ⟨_, ⟨r₁, rfl⟩, _⟩ := ha₁
        obtain ⟨_, ⟨r₂, rfl⟩, _⟩ := ha₂
        omega)
      (fun j hj ↦ ⟨2 * j + (2 * k + 3), by
        rw [Finset.mem_range] at hj
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨j + k + 1, by ring⟩, by omega⟩⟩, by omega⟩)
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha
        obtain ⟨_, ⟨r, rfl⟩, _⟩ := ha
        rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]
        congr 2; omega)
  have htend1 : Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (-q ^ (2 * k + 3)) (q ^ 2) N) atTop
      (𝓝 (∑' m : ℕ, (oddDistinctCountMinPartGt m k : 𝕜) * q ^ m)) :=
    (htend.comp (tendsto_atTop_atTop_of_monotone (fun a b h ↦ by omega) fun b ↦ ⟨b, by omega⟩ :
      Tendsto (fun N : ℕ ↦ 2 * (N + k) + 1) atTop atTop)).congr hprod_eq
  exact tendsto_nhds_unique htend1 (TauCeti.tendsto_qPochhammer hq2 (-q ^ (2 * k + 3)))

/-- Summability of $\sum_{m=0}^{\infty} p_{d,\mathrm{odd}}(m, 2k + 1) q^m$ for
$\lVert q \rVert < 1$. -/
theorem summable_oddDistinctCountMinPartGt_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ (oddDistinctCountMinPartGt m k : 𝕜) * q ^ m :=
  (tendsto_prod_one_add_pow_of_subset (P := fun a ↦ Odd a ∧ 2 * k + 1 < a) hq).1

/-! ### Theorem `\ref{sigma_d_mex}`: Generating Function for $\sigma_d\mathrm{mex}(n)$ -/

/-- Summability of $\sum_{n=0}^{\infty} \sigma_d\mathrm{mex}(n) q^n$ for $\lVert q \rVert < 1$. -/
theorem summable_sigmaDMex_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (sigmaDMex n : 𝕜) * q ^ n := by
  have hnorm_d : Summable fun n : ℕ ↦ (#(distincts n) : ℝ) * ‖q‖ ^ n := by
    have h := (tendsto_prod_one_add_pow_of_subset (𝕜 := ℝ) (P := fun _ ↦ True) (q := ‖q‖)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]; exact hq)).1
    refine h.congr fun n ↦ ?_; simp
  have hbound : ∀ n : ℕ, sigmaDMex n ≤ 2 * #(distincts n) + 1 := fun n ↦ by
    have htail := sum_tail_distinctCountMexGt_mul_pow_le 0 n
    rw [pow_zero, mul_one, finset_Ico_zero, ← sigmaDMex_eq_sum_distinctCountMexGt] at htail
    exact htail
  refine Summable.of_norm_bounded
    ((hnorm_d.mul_left 2).add (summable_geometric_of_lt_one (norm_nonneg q) hq)) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  have hcast : ‖(sigmaDMex n : 𝕜)‖ ≤ (2 * #(distincts n) + 1 : ℝ) :=
    (norm_natCast_le_real (sigmaDMex n)).trans (by exact_mod_cast hbound n)
  calc ‖(sigmaDMex n : 𝕜)‖ * ‖q‖ ^ n
      ≤ (2 * #(distincts n) + 1 : ℝ) * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right hcast (pow_nonneg (norm_nonneg q) n)
    _ = 2 * ((#(distincts n) : ℝ) * ‖q‖ ^ n) + ‖q‖ ^ n := by ring

/-- Generating function for $\mathcal{D}_i(n)$: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} \mathcal{D}_i(n) q^n =
  (-q; q)_\infty \frac{q^{i(i+1)/2}}{(-q; q)_i}.$$ -/
theorem tsum_distinctCountMexGt_mul_pow (i : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (distinctCountMexGt n i : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q * (q ^ (i * (i + 1) / 2) / TauCeti.qPochhammer (-q) q i) := by
  let t := i * (i + 1) / 2
  have hshift : (∑' n : ℕ, (distinctCountMexGt n i : 𝕜) * q ^ n) =
      q ^ t * ∑' m : ℕ, (distinctCountMinPartGt m i : 𝕜) * q ^ m := by
    have hsum_m := summable_distinctCountMinPartGt_mul_pow i hq
    have hsum_n : Summable fun n : ℕ ↦ (distinctCountMexGt n i : 𝕜) * q ^ n := by
      rw [← summable_nat_add_iff t]
      refine (hsum_m.mul_left (q ^ t)).congr fun m ↦ ?_
      rw [distinctCountMexGt_eq_of_le (Nat.le_add_left t m), Nat.add_sub_cancel, pow_add]; ring
    rw [← hsum_n.sum_add_tsum_nat_add t]
    have hzero : ∑ n ∈ Finset.range t, (distinctCountMexGt n i : 𝕜) * q ^ n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [distinctCountMexGt_eq_zero_of_lt (Finset.mem_range.mp hn)]; simp
    rw [hzero, zero_add, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [distinctCountMexGt_eq_of_le (Nat.le_add_left t m), Nat.add_sub_cancel, pow_add]; ring
  rw [hshift, tsum_distinctCountMinPartGt_mul_pow i hq]
  have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) i
  rw [show -q * q ^ i = -q ^ (i + 1) by ring] at hsplit
  have hqp_ne : TauCeti.qPochhammer (-q) q i ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro k _ h1
    have hlt : ‖-q * q ^ k‖ < 1 := by
      rw [neg_mul, norm_neg, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg q)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hq
    have : ‖-q * q ^ k‖ = 1 := by rw [h1, norm_one]
    linarith
  rw [hsplit, mul_div_assoc', show TauCeti.qPochhammer (-q) q i *
        TauCeti.qPochhammerInf (-q ^ (i + 1)) q * q ^ (i * (i + 1) / 2) =
      TauCeti.qPochhammer (-q) q i * (q ^ t * TauCeti.qPochhammerInf (-q ^ (i + 1)) q) by
    dsimp only [t]; ring, mul_div_cancel_left₀ _ hqp_ne]

/-- **Theorem `\ref{sigma_d_mex}`**: for $\lVert q \rVert < 1$ over any complete normed field `𝕜`,
$$\sum_{n=0}^{\infty} \sigma_d\mathrm{mex}(n) q^n = (-q; q)_\infty\,\sigma(q).$$ -/
theorem tsum_sigmaDMex_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sigmaDMex n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q * ramanujanSigma q := by
  let F : ℕ → ℕ → 𝕜 := fun n i ↦ (distinctCountMexGt n i : 𝕜) * q ^ n
  have hF_sum : Summable (Function.uncurry F) := by
    have hnorm_row : ∀ n : ℕ, Summable (fun i : ℕ ↦ ‖F n i‖) := fun n ↦
      summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun i hi ↦ by
        rw [Finset.mem_range, not_lt] at hi
        have htri : n < i * (i + 1) / 2 := by
          have h1 : 2 * (i * (i + 1) / 2) = i * (i + 1) :=
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self i))
          nlinarith
        simp [F, distinctCountMexGt_eq_zero_of_lt htri]
    have hsum_rows : Summable (fun n : ℕ ↦ ∑' i : ℕ, ‖F n i‖) := by
      have hbd := summable_sigmaDMex_mul_pow (𝕜 := ℝ) (q := ‖q‖)
        (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]; exact hq)
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbd
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun i hi ↦ by
        rw [Finset.mem_range, not_lt] at hi
        have htri : n < i * (i + 1) / 2 := by
          have h1 : 2 * (i * (i + 1) / 2) = i * (i + 1) :=
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self i))
          nlinarith
        simp [F, distinctCountMexGt_eq_zero_of_lt htri]]
      have hterm : ∀ i ∈ Finset.range (n + 1), ‖F n i‖ ≤ (distinctCountMexGt n i : ℝ) * ‖q‖ ^ n :=
        fun i _ ↦ by
          dsimp only [F]; rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (norm_natCast_le_real _) (pow_nonneg (norm_nonneg q) n)
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← sigmaDMex_eq_sum_distinctCountMexGt]
    exact Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨hnorm_row, hsum_rows⟩)
  have hrow : ∀ n : ℕ, (∑' i : ℕ, F n i) = (sigmaDMex n : 𝕜) * q ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi
      have htri : n < i * (i + 1) / 2 := by
        have h1 : 2 * (i * (i + 1) / 2) = i * (i + 1) :=
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self i))
        nlinarith
      simp [F, distinctCountMexGt_eq_zero_of_lt htri]]
    dsimp only [F]
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← sigmaDMex_eq_sum_distinctCountMexGt]
  calc (∑' n : ℕ, (sigmaDMex n : 𝕜) * q ^ n)
      = ∑' n : ℕ, ∑' i : ℕ, F n i := tsum_congr fun n ↦ (hrow n).symm
    _ = ∑' i : ℕ, ∑' n : ℕ, F n i := hF_sum.tsum_comm.symm
    _ = ∑' i : ℕ, TauCeti.qPochhammerInf (-q) q *
          (q ^ (i * (i + 1) / 2) / TauCeti.qPochhammer (-q) q i) :=
        tsum_congr fun i ↦ tsum_distinctCountMexGt_mul_pow i hq
    _ = TauCeti.qPochhammerInf (-q) q * ramanujanSigma q := by
        rw [tsum_mul_left, ramanujanSigma_def]

/-- Equation `\eqref{sigma_d mexgfn}` from the first proof of Theorem `\ref{sigma_d_mex}`:
$$\sum_{n=0}^{\infty} \sigma_d\mathrm{mex}(n) q^n =
  (-q; q)_\infty \sum_{m=1}^{\infty} \frac{m q^{\binom{m}{2}}}{(-q; q)_m}.$$ -/
theorem tsum_sigmaDMex_mul_pow_eq_weighted {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sigmaDMex n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q *
        ∑' m : ℕ, ((m + 1 : ℕ) : 𝕜) * q ^ (m * (m + 1) / 2) /
          TauCeti.qPochhammer (-q) q (m + 1) := by
  rw [tsum_sigmaDMex_mul_pow hq,
    tsum_succ_mul_pow_tri_div_qPochhammer_eq_ramanujanSigma hq]

/-! ### Theorem `\ref{a_d(n)}`, Uncu's Theorem, and Corollary `\ref{gen_uncu}` -/

/-- Generating function for $p_d^{\mathrm{mex}}(m + 1, n)$: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} p_d^{\mathrm{mex}}(m + 1, n) q^n =
  (-q; q)_\infty \frac{q^{m(m+1)/2}}{(-q; q)_{m+1}}.$$ -/
theorem tsum_distinctCountMexEq_succ_mul_pow (m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (distinctCountMexEq (m + 1) n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q *
        (q ^ (m * (m + 1) / 2) / TauCeti.qPochhammer (-q) q (m + 1)) := by
  let t := m * (m + 1) / 2
  have htri : (m + 1) * (m + 1 - 1) / 2 = t := by rw [Nat.add_sub_cancel, mul_comm]
  have hshift : (∑' n : ℕ, (distinctCountMexEq (m + 1) n : 𝕜) * q ^ n) =
      q ^ t * ∑' r : ℕ, (distinctCountMinPartGt r (m + 1) : 𝕜) * q ^ r := by
    have hsum_r := summable_distinctCountMinPartGt_mul_pow (m + 1) hq
    have hsum_n : Summable fun n : ℕ ↦ (distinctCountMexEq (m + 1) n : 𝕜) * q ^ n := by
      rw [← summable_nat_add_iff t]
      refine (hsum_r.mul_left (q ^ t)).congr fun r ↦ ?_
      rw [distinctCountMexEq_eq_of_pos (Nat.succ_pos m), htri,
        ite_eq_left (Nat.le_add_left t r), Nat.add_sub_cancel, pow_add]; ring
    rw [← hsum_n.sum_add_tsum_nat_add t]
    have hzero : ∑ n ∈ Finset.range t, (distinctCountMexEq (m + 1) n : 𝕜) * q ^ n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [distinctCountMexEq_eq_of_pos (Nat.succ_pos m), htri,
          ite_eq_right (not_le_of_gt (Finset.mem_range.mp hn))]; simp
    rw [hzero, zero_add, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [distinctCountMexEq_eq_of_pos (Nat.succ_pos m), htri,
      ite_eq_left (Nat.le_add_left t r), Nat.add_sub_cancel, pow_add]; ring
  rw [hshift, tsum_distinctCountMinPartGt_mul_pow (m + 1) hq]
  have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) (m + 1)
  rw [show -q * q ^ (m + 1) = -q ^ (m + 1 + 1) by ring] at hsplit
  have hqp_ne : TauCeti.qPochhammer (-q) q (m + 1) ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro k _ h1
    have hlt : ‖-q * q ^ k‖ < 1 := by
      rw [neg_mul, norm_neg, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg q)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hq
    have : ‖-q * q ^ k‖ = 1 := by rw [h1, norm_one]
    linarith
  rw [hsplit, mul_div_assoc', show TauCeti.qPochhammer (-q) q (m + 1) *
        TauCeti.qPochhammerInf (-q ^ (m + 1 + 1)) q * q ^ (m * (m + 1) / 2) =
      TauCeti.qPochhammer (-q) q (m + 1) * (q ^ t * TauCeti.qPochhammerInf (-q ^ (m + 1 + 1)) q) by
    dsimp only [t]; ring, mul_div_cancel_left₀ _ hqp_ne]

/-- Summability of $\sum_{n=0}^{\infty} a_d(n) q^n$ for $\lVert q \rVert < 1$. -/
theorem summable_oddMexDistinctCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (oddMexDistinctCount n : 𝕜) * q ^ n := by
  have hnorm_d : Summable fun n : ℕ ↦ (#(distincts n) : ℝ) * ‖q‖ ^ n := by
    have h := (tendsto_prod_one_add_pow_of_subset (𝕜 := ℝ) (P := fun _ ↦ True) (q := ‖q‖)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]; exact hq)).1
    refine h.congr fun n ↦ ?_; simp
  refine Summable.of_norm_bounded hnorm_d fun n ↦ ?_
  rw [norm_mul, norm_pow]
  have hle : oddMexDistinctCount n ≤ #(distincts n) :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact mul_le_mul_of_nonneg_right
    ((norm_natCast_le_real _).trans (Nat.cast_le.mpr hle)) (pow_nonneg (norm_nonneg q) n)

/-- **Theorem `\ref{a_d(n)}` (analytic form)**: for $\lVert q \rVert < 1$ over any complete normed
field `𝕜`,
$$\sum_{n=0}^{\infty} a_d(n) q^n =
  (-q; q)_\infty \sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n+1}{2}}}{(-q; q)_n}.$$ -/
theorem tsum_oddMexDistinctCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddMexDistinctCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q *
        ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
  let F : ℕ → ℕ → 𝕜 := fun n k ↦ (distinctCountMexEq (2 * k + 1) n : 𝕜) * q ^ n
  have hrow_zero : ∀ n k : ℕ, n + 1 ≤ k → distinctCountMexEq (2 * k + 1) n = 0 := fun n k hk ↦ by
    rw [distinctCountMexEq_eq_of_pos (Nat.succ_pos _), ite_eq_right]
    have h1 : 2 * ((2 * k + 1) * (2 * k + 1 - 1) / 2) = (2 * k + 1) * (2 * k) := by
      rw [Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp ⟨(2 * k + 1) * k, by ring⟩)
    nlinarith
  have hF_sum : Summable (Function.uncurry F) := by
    have hnorm_row : ∀ n : ℕ, Summable (fun k : ℕ ↦ ‖F n k‖) := fun n ↦
      summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [F, hrow_zero n k hk]
    have hsum_rows : Summable (fun n : ℕ ↦ ∑' k : ℕ, ‖F n k‖) := by
      have hbd := summable_oddMexDistinctCount_mul_pow (𝕜 := ℝ) (q := ‖q‖)
        (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]; exact hq)
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbd
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [F, hrow_zero n k hk]]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ‖F n k‖ ≤ (distinctCountMexEq (2 * k + 1) n : ℝ) * ‖q‖ ^ n := fun k _ ↦ by
        dsimp only [F]; rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_natCast_le_real _) (pow_nonneg (norm_nonneg q) n)
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← oddMexDistinctCount_eq_sum]
    exact Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨hnorm_row, hsum_rows⟩)
  have hrow : ∀ n : ℕ, (∑' k : ℕ, F n k) = (oddMexDistinctCount n : 𝕜) * q ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [F, hrow_zero n k hk]]
    dsimp only [F]
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← oddMexDistinctCount_eq_sum]
  calc (∑' n : ℕ, (oddMexDistinctCount n : 𝕜) * q ^ n)
      = ∑' n : ℕ, ∑' k : ℕ, F n k := tsum_congr fun n ↦ (hrow n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, F n k := hF_sum.tsum_comm.symm
    _ = ∑' k : ℕ, TauCeti.qPochhammerInf (-q) q *
          (q ^ ((2 * k) * (2 * k + 1) / 2) / TauCeti.qPochhammer (-q) q (2 * k + 1)) :=
        tsum_congr fun k ↦ tsum_distinctCountMexEq_succ_mul_pow (2 * k) hq
    _ = TauCeti.qPochhammerInf (-q) q *
          ∑' k : ℕ, q ^ ((2 * k) * (2 * k + 1) / 2) / TauCeti.qPochhammer (-q) q (2 * k + 1) :=
        tsum_mul_left
    _ = TauCeti.qPochhammerInf (-q) q *
          ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
        rw [tsum_pow_tri_two_mul_div_qPochhammer_eq_alternating hq]

/-! ### Theorem `\ref{Sigma_d_MOEX}`: Generating Function for $\sigma_d\mathrm{moex}(n)$ -/

/-- Generating function for $p_d^{\mathrm{moex}}(2k + 1, n)$: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} p_d^{\mathrm{moex}}(2k + 1, n) q^n =
  (-q; q)_\infty \frac{q^{k^2}}{(-q; q^2)_{k+1}}.$$ -/
theorem tsum_distinctCountMoexEq_odd_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (distinctCountMoexEq (2 * k + 1) n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q * (q ^ (k ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (k + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  let G : ℕ → ℕ → 𝕜 := fun m r ↦
    if 2 * r ≤ m then
      ((#(distincts r) * oddDistinctCountMinPartGt (m - 2 * r) k : ℕ) : 𝕜) * q ^ m
    else 0
  have h1_real : Summable fun r : ℕ ↦ (#(distincts r) : ℝ) * ‖q ^ 2‖ ^ r := by
    have h := (tendsto_prod_one_add_pow_of_subset (𝕜 := ℝ) (P := fun _ ↦ True) (q := ‖q ^ 2‖)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hq2)).1
    exact h.congr fun r ↦ by simp
  have h2_real : Summable fun s : ℕ ↦ (oddDistinctCountMinPartGt s k : ℝ) * ‖q‖ ^ s :=
    (tendsto_prod_one_add_pow_of_subset (𝕜 := ℝ)
      (P := fun a ↦ Odd a ∧ 2 * k + 1 < a) (q := ‖q‖)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hq)).1
  have hG_sum : Summable (Function.uncurry G) := by
    have hnorm_col : ∀ r : ℕ, Summable fun m : ℕ ↦ ‖G m r‖ := fun r ↦ by
      rw [← summable_nat_add_iff (2 * r)]
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
        (h2_real.mul_left ((#(distincts r) : ℝ) * ‖q ^ 2‖ ^ r))
      dsimp only [G]
      rw [ite_eq_left (Nat.le_add_left (2 * r) s), Nat.add_sub_cancel, norm_mul, norm_pow,
        pow_add, pow_mul, ← norm_pow q 2]
      have hcast : ‖((#(distincts r) * oddDistinctCountMinPartGt s k : ℕ) : 𝕜)‖ ≤
          (#(distincts r) : ℝ) * (oddDistinctCountMinPartGt s k : ℝ) :=
        (norm_natCast_le_real _).trans_eq (Nat.cast_mul _ _)
      calc ‖((#(distincts r) * oddDistinctCountMinPartGt s k : ℕ) : 𝕜)‖ * (‖q‖ ^ s * ‖q ^ 2‖ ^ r)
          ≤ ((#(distincts r) : ℝ) * (oddDistinctCountMinPartGt s k : ℝ)) *
              (‖q‖ ^ s * ‖q ^ 2‖ ^ r) :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = (#(distincts r) : ℝ) * ‖q ^ 2‖ ^ r *
              ((oddDistinctCountMinPartGt s k : ℝ) * ‖q‖ ^ s) := by ring
    have hsum_cols : Summable fun r : ℕ ↦ ∑' m : ℕ, ‖G m r‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (h1_real.mul_right (∑' s : ℕ, (oddDistinctCountMinPartGt s k : ℝ) * ‖q‖ ^ s))
      have hrow_r := hnorm_col r
      rw [← hrow_r.sum_add_tsum_nat_add (2 * r)]
      have hz : ∑ m ∈ Finset.range (2 * r), ‖G m r‖ = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          dsimp only [G]; rw [ite_eq_right (not_le_of_gt (Finset.mem_range.mp hm)), norm_zero]
      rw [hz, zero_add]
      have hsum_s : Summable fun s : ℕ ↦
          ((#(distincts r) : ℝ) * ‖q ^ 2‖ ^ r) * ((oddDistinctCountMinPartGt s k : ℝ) * ‖q‖ ^ s) :=
        h2_real.mul_left _
      have hle_s : ∀ s : ℕ, ‖G (s + 2 * r) r‖ ≤
          ((#(distincts r) : ℝ) * ‖q ^ 2‖ ^ r) * ((oddDistinctCountMinPartGt s k : ℝ) * ‖q‖ ^ s) :=
        fun s ↦ by
          dsimp only [G]
          rw [ite_eq_left (Nat.le_add_left (2 * r) s), Nat.add_sub_cancel, norm_mul, norm_pow,
            pow_add, pow_mul, ← norm_pow q 2]
          have hcast : ‖((#(distincts r) * oddDistinctCountMinPartGt s k : ℕ) : 𝕜)‖ ≤
              (#(distincts r) : ℝ) * (oddDistinctCountMinPartGt s k : ℝ) :=
            (norm_natCast_le_real _).trans_eq (Nat.cast_mul _ _)
          calc ‖((#(distincts r) * oddDistinctCountMinPartGt s k : ℕ) : 𝕜)‖ *
                (‖q‖ ^ s * ‖q ^ 2‖ ^ r)
              ≤ ((#(distincts r) : ℝ) * (oddDistinctCountMinPartGt s k : ℝ)) *
                  (‖q‖ ^ s * ‖q ^ 2‖ ^ r) :=
                mul_le_mul_of_nonneg_right hcast (by positivity)
            _ = (#(distincts r) : ℝ) * ‖q ^ 2‖ ^ r *
                  ((oddDistinctCountMinPartGt s k : ℝ) * ‖q‖ ^ s) := by ring
      have htsum_le := ((summable_nat_add_iff (2 * r)).mpr hrow_r).tsum_le_tsum hle_s hsum_s
      refine htsum_le.trans_eq ?_
      rw [tsum_mul_left]
    have hflip : Summable (fun p : ℕ × ℕ ↦ ‖G p.2 p.1‖) :=
      (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hnorm_col, hsum_cols⟩
    exact Summable.of_norm ((Equiv.prodComm ℕ ℕ).summable_iff.mp hflip)
  have hcol_eval : ∀ r : ℕ, (∑' m : ℕ, G m r) =
      (#(distincts r) : 𝕜) * (q ^ 2) ^ r * TauCeti.qPochhammerInf (-q ^ (2 * k + 3)) (q ^ 2) :=
    fun r ↦ by
      have hsum_r : Summable fun m : ℕ ↦ G m r :=
        hG_sum.comp_injective fun a b hab ↦ (Prod.mk.inj hab).1
      rw [← hsum_r.sum_add_tsum_nat_add (2 * r)]
      have hz : ∑ m ∈ Finset.range (2 * r), G m r = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          dsimp only [G]; rw [ite_eq_right (not_le_of_gt (Finset.mem_range.mp hm))]
      rw [hz, zero_add, ← tsum_oddDistinctCountMinPartGt_mul_pow k hq, ← tsum_mul_left]
      refine tsum_congr fun s ↦ ?_
      dsimp only [G]
      rw [ite_eq_left (Nat.le_add_left (2 * r) s), Nat.add_sub_cancel, Nat.cast_mul, pow_add,
        ← pow_mul]
      ring
  have hrow_eval : ∀ m : ℕ, (∑' r : ℕ, G m r) =
      (∑ r ∈ Finset.range (m / 2 + 1),
        ((#(distincts r) * oddDistinctCountMinPartGt (m - 2 * r) k : ℕ) : 𝕜)) * q ^ m :=
    fun m ↦ by
      rw [tsum_eq_sum (s := Finset.range (m / 2 + 1)) fun r hr ↦ by
        rw [Finset.mem_range, not_lt] at hr
        dsimp only [G]; rw [ite_eq_right (by omega)]]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      dsimp only [G]; rw [ite_eq_left (by omega)]
  have hconv : (∑' m : ℕ, (∑ r ∈ Finset.range (m / 2 + 1),
        ((#(distincts r) * oddDistinctCountMinPartGt (m - 2 * r) k : ℕ) : 𝕜)) * q ^ m) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (-q ^ (2 * k + 3)) (q ^ 2) := by
    calc (∑' m : ℕ, (∑ r ∈ Finset.range (m / 2 + 1),
            ((#(distincts r) * oddDistinctCountMinPartGt (m - 2 * r) k : ℕ) : 𝕜)) * q ^ m)
        = ∑' m : ℕ, ∑' r : ℕ, G m r := tsum_congr fun m ↦ (hrow_eval m).symm
      _ = ∑' r : ℕ, ∑' m : ℕ, G m r := hG_sum.tsum_comm.symm
      _ = ∑' r : ℕ, (#(distincts r) : 𝕜) * (q ^ 2) ^ r *
            TauCeti.qPochhammerInf (-q ^ (2 * k + 3)) (q ^ 2) := tsum_congr hcol_eval
      _ = TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ (2 * k + 3)) (q ^ 2) := by
          rw [tsum_mul_right, tsum_card_distincts_mul_pow hq2]
  have hsum_m : Summable fun m : ℕ ↦
      (∑ r ∈ Finset.range (m / 2 + 1),
        ((#(distincts r) * oddDistinctCountMinPartGt (m - 2 * r) k : ℕ) : 𝕜)) * q ^ m :=
    (hG_sum.prod).congr hrow_eval
  have hshift : (∑' n : ℕ, (distinctCountMoexEq (2 * k + 1) n : 𝕜) * q ^ n) =
      q ^ (k ^ 2) * ∑' m : ℕ,
        (∑ r ∈ Finset.range (m / 2 + 1),
          ((#(distincts r) * oddDistinctCountMinPartGt (m - 2 * r) k : ℕ) : 𝕜)) * q ^ m := by
    have hsum_n : Summable fun n : ℕ ↦ (distinctCountMoexEq (2 * k + 1) n : 𝕜) * q ^ n := by
      rw [← summable_nat_add_iff (k ^ 2)]
      refine (hsum_m.mul_left (q ^ (k ^ 2))).congr fun m ↦ ?_
      rw [distinctCountMoexEq_odd, ite_eq_left (Nat.le_add_left (k ^ 2) m), Nat.add_sub_cancel,
        Nat.cast_sum, pow_add]; ring
    rw [← hsum_n.sum_add_tsum_nat_add (k ^ 2)]
    have hzero : ∑ n ∈ Finset.range (k ^ 2), (distinctCountMoexEq (2 * k + 1) n : 𝕜) * q ^ n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [distinctCountMoexEq_odd, ite_eq_right (not_le_of_gt (Finset.mem_range.mp hn))]; simp
    rw [hzero, zero_add, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [distinctCountMoexEq_odd, ite_eq_left (Nat.le_add_left (k ^ 2) m), Nat.add_sub_cancel,
      Nat.cast_sum, pow_add]; ring
  rw [hshift, hconv]
  have heven_odd : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
    rwa [show -q * q = -q ^ 2 by ring] at h
  have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-q) (k + 1)
  rw [show -q * (q ^ 2) ^ (k + 1) = -q ^ (2 * k + 3) by ring] at hsplit
  have hqp_ne : TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ h1
    have hlt : ‖-q * (q ^ 2) ^ j‖ < 1 := by
      rw [neg_mul, norm_neg, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg q)
        (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt hq
    have : ‖-q * (q ^ 2) ^ j‖ = 1 := by rw [h1, norm_one]
    linarith
  rw [heven_odd, hsplit, mul_div_assoc',
    show TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) *
        TauCeti.qPochhammerInf (-q ^ (2 * k + 3)) (q ^ 2) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * q ^ k ^ 2 =
      TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) * (q ^ k ^ 2 *
        (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ (2 * k + 3)) (q ^ 2))) by ring,
    mul_div_cancel_left₀ _ hqp_ne]

/-- Summability of $\sum_{n=0}^{\infty} \sigma_d\mathrm{moex}(n) q^n$ for $\lVert q \rVert < 1$. -/
theorem summable_sigmaDMoex_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (sigmaDMoex n : 𝕜) * q ^ n := by
  have hle : ∀ n : ℕ, sigmaDMoex n ≤ (2 * n + 1) * #(distincts n) := fun n ↦ by
    rw [sigmaDMoex_def]
    calc ∑ p ∈ distincts n, moex p
        ≤ ∑ _p ∈ distincts n, (2 * n + 1) := Finset.sum_le_sum fun p _ ↦ moex_le p
      _ = (2 * n + 1) * #(distincts n) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  set r : ℝ := (1 + ‖q‖) / 2
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hqr : ‖q‖ < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := (norm_nonneg q).trans_lt hqr
  have hnorm_d : Summable fun n : ℕ ↦ (#(distincts n) : ℝ) * r ^ n := by
    have h := (tendsto_prod_one_add_pow_of_subset (𝕜 := ℝ) (P := fun _ ↦ True) (q := r)
      (by rw [Real.norm_eq_abs, abs_of_pos hr_pos]; exact hr_lt)).1
    refine h.congr fun n ↦ ?_; simp
  have hratio_lt : ‖q‖ / r < 1 := (div_lt_one hr_pos).mpr hqr
  have hsum_ratio : Summable fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) * (‖q‖ / r) ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖q‖ / r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg q) hr_pos.le)]
          exact hratio_lt)
    have h0 := summable_geometric_of_lt_one (div_nonneg (norm_nonneg q) hr_pos.le) hratio_lt
    simpa [pow_one, add_mul, mul_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using (h1.mul_left 2).add h0
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_ratio.tendsto_atTop_zero) 1 one_pos
  let f : ℕ → ℝ := fun n ↦ ((2 * n + 1 : ℕ) : ℝ) * (‖q‖ / r) ^ n
  let B : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f)
  have hB_le : ∀ n : ℕ, f n ≤ B := fun n ↦ by
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' f (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have hdist := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist.le.trans (le_max_left _ _)
  refine Summable.of_norm_bounded (hnorm_d.mul_left B) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  have hcast : ‖(sigmaDMoex n : 𝕜)‖ ≤ ((2 * n + 1 : ℕ) : ℝ) * (#(distincts n) : ℝ) :=
    (norm_natCast_le_real _).trans (by exact_mod_cast hle n)
  have hpow : ‖q‖ ^ n = (‖q‖ / r) ^ n * r ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr_pos.ne')]
  calc ‖(sigmaDMoex n : 𝕜)‖ * ‖q‖ ^ n
      ≤ (((2 * n + 1 : ℕ) : ℝ) * (#(distincts n) : ℝ)) * ((‖q‖ / r) ^ n * r ^ n) := by
        rw [← hpow]; exact mul_le_mul_of_nonneg_right hcast (pow_nonneg (norm_nonneg q) n)
    _ = f n * ((#(distincts n) : ℝ) * r ^ n) := by dsimp only [f]; ring
    _ ≤ B * ((#(distincts n) : ℝ) * r ^ n) :=
        mul_le_mul_of_nonneg_right (hB_le n) (by positivity)

/-- **Theorem `\ref{Sigma_d_MOEX}` (first identity)**: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} \sigma_d\mathrm{moex}(n) q^n =
  (-q; q)_\infty\left(1 + 2 \sum_{n=1}^{\infty} \frac{q^{n^2}}{(-q; q^2)_n}\right).$$ -/
theorem tsum_sigmaDMoex_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sigmaDMoex n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q *
        (1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) := by
  let F : ℕ → ℕ → 𝕜 := fun n k ↦
    ((2 * k + 1 : ℕ) : 𝕜) * (distinctCountMoexEq (2 * k + 1) n : 𝕜) * q ^ n
  have hrow_zero : ∀ n k : ℕ, n + 1 ≤ k → distinctCountMoexEq (2 * k + 1) n = 0 := fun n k hk ↦ by
    rw [distinctCountMoexEq_odd, ite_eq_right (by nlinarith)]
  have hF_sum : Summable (Function.uncurry F) := by
    have hnorm_row : ∀ n : ℕ, Summable (fun k : ℕ ↦ ‖F n k‖) := fun n ↦
      summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [F, hrow_zero n k hk]
    have hsum_rows : Summable (fun n : ℕ ↦ ∑' k : ℕ, ‖F n k‖) := by
      have hbd := summable_sigmaDMoex_mul_pow (𝕜 := ℝ) (q := ‖q‖)
        (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]; exact hq)
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbd
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [F, hrow_zero n k hk]]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ‖F n k‖ ≤ (((2 * k + 1) * distinctCountMoexEq (2 * k + 1) n : ℕ) : ℝ) * ‖q‖ ^ n :=
        fun k _ ↦ by
          dsimp only [F]; rw [← Nat.cast_mul, norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (norm_natCast_le_real _) (pow_nonneg (norm_nonneg q) n)
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← sigmaDMoex_eq_sum_distinctCountMoexEq]
    exact Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨hnorm_row, hsum_rows⟩)
  have hrow : ∀ n : ℕ, (∑' k : ℕ, F n k) = (sigmaDMoex n : 𝕜) * q ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [F, hrow_zero n k hk]]
    dsimp only [F]
    have hmul : ∀ k ∈ Finset.range (n + 1),
        ((2 * k + 1 : ℕ) : 𝕜) * (distinctCountMoexEq (2 * k + 1) n : 𝕜) * q ^ n =
          (((2 * k + 1) * distinctCountMoexEq (2 * k + 1) n : ℕ) : 𝕜) * q ^ n := fun k _ ↦ by
      rw [Nat.cast_mul]
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul, ← Nat.cast_sum,
      ← sigmaDMoex_eq_sum_distinctCountMoexEq]
  calc (∑' n : ℕ, (sigmaDMoex n : 𝕜) * q ^ n)
      = ∑' n : ℕ, ∑' k : ℕ, F n k := tsum_congr fun n ↦ (hrow n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, F n k := hF_sum.tsum_comm.symm
    _ = ∑' k : ℕ, ((2 * k + 1 : ℕ) : 𝕜) *
          (TauCeti.qPochhammerInf (-q) q *
            (q ^ (k ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (k + 1))) := by
        refine tsum_congr fun k ↦ ?_
        have hcol : (∑' n : ℕ, F n k) = ((2 * k + 1 : ℕ) : 𝕜) *
            ∑' n : ℕ, (distinctCountMoexEq (2 * k + 1) n : 𝕜) * q ^ n := by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp only [F]; ring
        rw [hcol, tsum_distinctCountMoexEq_odd_mul_pow k hq]
    _ = TauCeti.qPochhammerInf (-q) q *
          ∑' k : ℕ, ((2 * k + 1 : ℕ) : 𝕜) * q ^ (k ^ 2) /
            TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ by ring
    _ = TauCeti.qPochhammerInf (-q) q *
          (1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) := by
        rw [tsum_odd_mul_pow_sq_div_qPochhammer_eq hq]

/-- **Theorem `\ref{Sigma_d_MOEX}` (second identity, Chern form)**: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} \sigma_d\mathrm{moex}(n) q^n =
  (-q; q)_\infty\left(1 + 2 \sum_{n=1}^{\infty} (-1)^{n-1} q^n (q^2; q^2)_{n-1}\right).$$ -/
theorem tsum_sigmaDMoex_mul_pow_eq_chern {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sigmaDMoex n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q *
        (1 + 2 * ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) := by
  rw [tsum_sigmaDMoex_mul_pow hq,
    tsum_pow_sq_div_qPochhammer_eq_tsum_neg_one_pow_mul_qPochhammer hq]

/-- **Theorem `\ref{Sigma_d_MOEX}` ($\sigma^*$ form)**: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} \sigma_d\mathrm{moex}(n) q^n = (-q; q)_\infty (1 + \sigma^*(-q)).$$ -/
theorem tsum_sigmaDMoex_mul_pow_eq_sigmaStar {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sigmaDMoex n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q * (1 + ramanujanSigmaStar (-q)) := by
  rw [tsum_sigmaDMoex_mul_pow hq, ramanujanSigmaStar_neg]

/-! ### Theorem `\ref{MAEX_D(N)}`: Generating Function for $\sigma_d\mathrm{maex}(n)$ -/

private lemma distinctCountPartLt_eq_zero_of_lt (k r : ℕ) (hr : k * (k + 1) / 2 < r) :
    distinctCountPartLt r (k + 1) = 0 := by
  rw [distinctCountPartLt_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hmem := Finset.mem_filter.mp hp
  let pS : Finset ℕ := ⟨p.parts, mem_distincts_iff.mp hmem.1⟩
  have hsub : pS ⊆ Finset.Icc 1 k := fun a ha ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos ha, Nat.le_of_lt_succ (hmem.2 a ha)⟩
  have hsum_le : pS.sum id ≤ (Finset.Icc 1 k).sum id := Finset.sum_le_sum_of_subset hsub
  have hp_sum : pS.sum id = r := by
    change (Finset.mk p.parts _).sum id = r
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id]; exact p.parts_sum
  rw [hp_sum, sum_Icc_one_id] at hsum_le
  omega

private lemma maexExp_ge (k m : ℕ) :
    m + 1 ≤ (m + 1) * (m + 2) / 2 + (k + 1) * (m + 1) := by
  have h1 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
  nlinarith

/-- Generating function for $p_{d, k + 1}(n)$: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} p_{d, k + 1}(n) q^n =
  (-q; q)_k \sum_{m=1}^{\infty} q^{\frac{m(m+1)}{2} + (k + 1) m}.$$ -/
theorem tsum_distinctCountMaexEq_succ_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (distinctCountMaexEq (k + 1) n : 𝕜) * q ^ n) =
      TauCeti.qPochhammer (-q) q k *
        ∑' m : ℕ, q ^ ((m + 1) * (m + 2) / 2 + (k + 1) * (m + 1)) := by
  let e : ℕ → ℕ := fun m ↦ (m + 1) * (m + 2) / 2 + (k + 1) * (m + 1)
  let M0 : ℕ := k * (k + 1) / 2
  let H : ℕ → ℕ → 𝕜 := fun n m ↦
    if e m ≤ n then (distinctCountPartLt (n - e m) (k + 1) : 𝕜) * q ^ n else 0
  have hH_zero : ∀ m r : ℕ, M0 < r → H (r + e m) m = 0 := fun m r hr ↦ by
    dsimp only [H]
    rw [ite_eq_left (Nat.le_add_left (e m) r), Nat.add_sub_cancel,
      distinctCountPartLt_eq_zero_of_lt k r hr, Nat.cast_zero, zero_mul]
  have hnorm_col : ∀ m : ℕ, Summable fun n : ℕ ↦ ‖H n m‖ := fun m ↦
    summable_of_ne_finset_zero (s := Finset.range (e m + M0 + 1)) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      dsimp only [H]
      split_ifs with hle
      · rw [distinctCountPartLt_eq_zero_of_lt k (n - e m) (by omega), Nat.cast_zero, zero_mul,
          norm_zero]
      · exact norm_zero
  let C : ℝ := ∑ r ∈ Finset.range (M0 + 1), (distinctCountPartLt r (k + 1) : ℝ) * ‖q‖ ^ r
  have hsum_cols : Summable fun m : ℕ ↦ ∑' n : ℕ, ‖H n m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    rw [← (hnorm_col m).sum_add_tsum_nat_add (e m)]
    have hz : ∑ n ∈ Finset.range (e m), ‖H n m‖ = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        dsimp only [H]; rw [ite_eq_right (not_le_of_gt (Finset.mem_range.mp hn)), norm_zero]
    rw [hz, zero_add, tsum_eq_sum (s := Finset.range (M0 + 1)) fun r hr ↦ by
      rw [Finset.mem_range, not_lt] at hr; rw [hH_zero m r hr, norm_zero]]
    have hterm : ∀ r ∈ Finset.range (M0 + 1),
        ‖H (r + e m) m‖ ≤ ((distinctCountPartLt r (k + 1) : ℝ) * ‖q‖ ^ r) * ‖q‖ ^ m :=
      fun r _ ↦ by
        dsimp only [H]
        rw [ite_eq_left (Nat.le_add_left (e m) r), Nat.add_sub_cancel, norm_mul, norm_pow,
          pow_add]
        have hqem : ‖q‖ ^ e m ≤ ‖q‖ ^ m :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le
            (Nat.le_of_succ_le (maexExp_ge k m))
        calc ‖(distinctCountPartLt r (k + 1) : 𝕜)‖ * (‖q‖ ^ r * ‖q‖ ^ e m)
            ≤ (distinctCountPartLt r (k + 1) : ℝ) * (‖q‖ ^ r * ‖q‖ ^ m) :=
              mul_le_mul (norm_natCast_le_real _)
                (mul_le_mul_of_nonneg_left hqem (pow_nonneg (norm_nonneg q) r))
                (by positivity) (Nat.cast_nonneg _)
          _ = (distinctCountPartLt r (k + 1) : ℝ) * ‖q‖ ^ r * ‖q‖ ^ m := by ring
    exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm
  have hH_sum : Summable (Function.uncurry H) :=
    Summable.of_norm ((Equiv.prodComm ℕ ℕ).summable_iff.mp
      ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hnorm_col, hsum_cols⟩))
  have hrow_eval : ∀ n : ℕ, (∑' m : ℕ, H n m) = (distinctCountMaexEq (k + 1) n : 𝕜) * q ^ n :=
    fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range n) fun m hm ↦ by
        rw [Finset.mem_range, not_lt] at hm
        have he : m + 1 ≤ e m := maexExp_ge k m
        dsimp only [H]; rw [ite_eq_right (by omega)]]
      rw [distinctCountMaexEq_eq (Nat.succ_pos k), Nat.cast_sum, Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun m _ ↦ m - 1)
        (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
        (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos m,
          by rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
        (fun m hm ↦ ?_)
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      have hj1 : j + 1 - 1 = j := Nat.add_sub_cancel j 1
      have hj2 : (j + 1) * (j + 1 + 1) / 2 + (k + 1) * (j + 1) = e j := rfl
      rw [hj1, hj2]
      dsimp only [H]
      split_ifs <;> simp
  have hcol_eval : ∀ m : ℕ, (∑' n : ℕ, H n m) = TauCeti.qPochhammer (-q) q k * q ^ e m :=
    fun m ↦ by
      have hsum_m : Summable fun n : ℕ ↦ H n m := Summable.of_norm (hnorm_col m)
      rw [← hsum_m.sum_add_tsum_nat_add (e m)]
      have hz : ∑ n ∈ Finset.range (e m), H n m = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          dsimp only [H]; rw [ite_eq_right (not_le_of_gt (Finset.mem_range.mp hn))]
      rw [hz, zero_add, tsum_eq_sum (s := Finset.range (M0 + 1)) fun r hr ↦ by
        rw [Finset.mem_range, not_lt] at hr; exact hH_zero m r hr]
      have hqp := qPochhammer_neg_eq_sum_distinctCountPartLt (R := 𝕜) k q
      rw [hqp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [H]
      rw [ite_eq_left (Nat.le_add_left (e m) r), Nat.add_sub_cancel, pow_add, mul_assoc]
  calc (∑' n : ℕ, (distinctCountMaexEq (k + 1) n : 𝕜) * q ^ n)
      = ∑' n : ℕ, ∑' m : ℕ, H n m := tsum_congr fun n ↦ (hrow_eval n).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, H n m := hH_sum.tsum_comm.symm
    _ = ∑' m : ℕ, TauCeti.qPochhammer (-q) q k * q ^ e m := tsum_congr hcol_eval
    _ = TauCeti.qPochhammer (-q) q k * ∑' m : ℕ, q ^ e m := tsum_mul_left

/-- **Theorem `\ref{MAEX_D(N)}`**: for $\lVert q \rVert < 1$ over any complete normed field `𝕜`,
$$\sum_{n=0}^{\infty} \sigma_d\mathrm{maex}(n) q^n =
  \sum_{k=1}^{\infty} k (-q; q)_{k - 1} \sum_{m=1}^{\infty} q^{\frac{m(m+1)}{2} + k m}.$$ -/
theorem tsum_sigmaDMaex_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sigmaDMaex n : 𝕜) * q ^ n) =
      ∑' k : ℕ, ((k + 1 : ℕ) : 𝕜) * TauCeti.qPochhammer (-q) q k *
        ∑' m : ℕ, q ^ ((m + 1) * (m + 2) / 2 + (k + 1) * (m + 1)) := by
  let F : ℕ → ℕ → 𝕜 := fun n k ↦
    ((k + 1 : ℕ) : 𝕜) * (distinctCountMaexEq (k + 1) n : 𝕜) * q ^ n
  have hrow_zero : ∀ n k : ℕ, n ≤ k → distinctCountMaexEq (k + 1) n = 0 := fun n k hk ↦ by
    rw [distinctCountMaexEq_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hle := maex_le p
    have heq := (Finset.mem_filter.mp hp).2
    omega
  have hsum_maex_real : Summable fun n : ℕ ↦ (sigmaDMaex n : ℝ) * ‖q‖ ^ n := by
    have hle : ∀ n : ℕ, sigmaDMaex n ≤ n * #(distincts n) := fun n ↦ by
      rw [sigmaDMaex_def]
      calc ∑ p ∈ distincts n, maex p
          ≤ ∑ _p ∈ distincts n, n := Finset.sum_le_sum fun p _ ↦ maex_le p
        _ = n * #(distincts n) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    set r : ℝ := (1 + ‖q‖) / 2
    have hr_lt : r < 1 := by dsimp only [r]; linarith
    have hqr : ‖q‖ < r := by dsimp only [r]; linarith
    have hr_pos : 0 < r := (norm_nonneg q).trans_lt hqr
    have hnorm_d : Summable fun n : ℕ ↦ (#(distincts n) : ℝ) * r ^ n := by
      have h := (tendsto_prod_one_add_pow_of_subset (𝕜 := ℝ) (P := fun _ ↦ True) (q := r)
        (by rw [Real.norm_eq_abs, abs_of_pos hr_pos]; exact hr_lt)).1
      refine h.congr fun n ↦ ?_; simp
    have hratio_lt : ‖q‖ / r < 1 := (div_lt_one hr_pos).mpr hqr
    have hsum_ratio := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖q‖ / r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg q) hr_pos.le)]
          exact hratio_lt)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_ratio.tendsto_atTop_zero) 1 one_pos
    let f : ℕ → ℝ := fun n ↦ (n : ℝ) * (‖q‖ / r) ^ n
    let B : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f)
    have hB_le : ∀ n : ℕ, f n ≤ B := fun n ↦ by
      by_cases hn : n < N + 1
      · exact (Finset.le_sup' f (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · have hdist := hN n (by omega)
        rw [pow_one, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        exact hdist.le.trans (le_max_left _ _)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hnorm_d.mul_left B)
    have hpow : ‖q‖ ^ n = (‖q‖ / r) ^ n * r ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr_pos.ne')]
    have hleR : (sigmaDMaex n : ℝ) ≤ (n : ℝ) * (#(distincts n) : ℝ) := by exact_mod_cast hle n
    calc (sigmaDMaex n : ℝ) * ‖q‖ ^ n
        ≤ ((n : ℝ) * (#(distincts n) : ℝ)) * ((‖q‖ / r) ^ n * r ^ n) := by
          rw [← hpow]; exact mul_le_mul_of_nonneg_right hleR (pow_nonneg (norm_nonneg q) n)
      _ = f n * ((#(distincts n) : ℝ) * r ^ n) := by dsimp only [f]; ring
      _ ≤ B * ((#(distincts n) : ℝ) * r ^ n) :=
          mul_le_mul_of_nonneg_right (hB_le n) (by positivity)
  have hF_sum : Summable (Function.uncurry F) := by
    have hnorm_row : ∀ n : ℕ, Summable (fun k : ℕ ↦ ‖F n k‖) := fun n ↦
      summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [F, hrow_zero n k hk]
    have hsum_rows : Summable (fun n : ℕ ↦ ∑' k : ℕ, ‖F n k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        hsum_maex_real
      rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [F, hrow_zero n k hk]]
      have hterm : ∀ k ∈ Finset.range n,
          ‖F n k‖ ≤ (((k + 1) * distinctCountMaexEq (k + 1) n : ℕ) : ℝ) * ‖q‖ ^ n := fun k _ ↦ by
        dsimp only [F]; rw [← Nat.cast_mul, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_natCast_le_real _) (pow_nonneg (norm_nonneg q) n)
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      congr 2
      rw [sigmaDMaex_eq_sum_distinctCountMaexEq]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun _ _ ↦ rfl)
    exact Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨hnorm_row, hsum_rows⟩)
  have hrow : ∀ n : ℕ, (∑' k : ℕ, F n k) = (sigmaDMaex n : 𝕜) * q ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [F, hrow_zero n k hk]]
    dsimp only [F]
    have hmul : ∀ k ∈ Finset.range n,
        ((k + 1 : ℕ) : 𝕜) * (distinctCountMaexEq (k + 1) n : 𝕜) * q ^ n =
          (((k + 1) * distinctCountMaexEq (k + 1) n : ℕ) : 𝕜) * q ^ n := fun k _ ↦ by
      rw [Nat.cast_mul]
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul, ← Nat.cast_sum]
    congr 2
    rw [sigmaDMaex_eq_sum_distinctCountMaexEq]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  calc (∑' n : ℕ, (sigmaDMaex n : 𝕜) * q ^ n)
      = ∑' n : ℕ, ∑' k : ℕ, F n k := tsum_congr fun n ↦ (hrow n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, F n k := hF_sum.tsum_comm.symm
    _ = ∑' k : ℕ, ((k + 1 : ℕ) : 𝕜) * TauCeti.qPochhammer (-q) q k *
          ∑' m : ℕ, q ^ ((m + 1) * (m + 2) / 2 + (k + 1) * (m + 1)) := by
        refine tsum_congr fun k ↦ ?_
        have hcol : (∑' n : ℕ, F n k) = ((k + 1 : ℕ) : 𝕜) *
            ∑' n : ℕ, (distinctCountMaexEq (k + 1) n : 𝕜) * q ^ n := by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp only [F]; ring
        rw [hcol, tsum_distinctCountMaexEq_succ_mul_pow k hq, mul_assoc]

end AnalyticGF

/-! ### Formal Power Series Identification of Uncu's Sequence $U(n) = a_d(n)$ -/

section UncuFormal

/-- **Theorem `\ref{a_d(n)}` (coefficient equality)**: Uncu's coefficient $U(n)$ equals the
odd-minimal-excludant count $a_d(n)$ for every $n \in \mathbb{N}$. -/
theorem uncuCoeff_eq_oddMexDistinctCount (n : ℕ) :
    uncuCoeff n = (oddMexDistinctCount n : ℤ) := by
  have hcc : ∀ k : ℕ,
      PowerSeries.constantCoeff (TauCeti.qPochhammer (-(PowerSeries.X : ℤ⟦X⟧)) PowerSeries.X k) =
        1 := fun k ↦ by
    rw [TauCeti.qPochhammer_def, map_prod]
    exact Finset.prod_eq_one fun j _ ↦ by simp
  have hunit : ∀ k : ℕ,
      TauCeti.qPochhammer (-(PowerSeries.X : ℤ⟦X⟧)) PowerSeries.X k *
        PowerSeries.invOfUnit (TauCeti.qPochhammer (-PowerSeries.X) PowerSeries.X k) 1 = 1 :=
    fun k ↦ PowerSeries.mul_invOfUnit _ 1 (hcc k)
  have htri_ge : ∀ k : ℕ, k ≤ k * (k + 1) / 2 := fun k ↦ by
    have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    rcases k with _ | m
    · simp
    · nlinarith
  have hterm_dvd : ∀ d k : ℕ, d + 1 ≤ k →
      (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣
        (-1 : ℤ⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
          PowerSeries.invOfUnit (TauCeti.qPochhammer (-PowerSeries.X) PowerSeries.X k) 1 :=
    fun d k hk ↦
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (hk.trans (htri_ge k))) _) _
  have hsum_alt : Summable fun k : ℕ ↦
      (-1 : ℤ⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
        PowerSeries.invOfUnit (TauCeti.qPochhammer (-PowerSeries.X) PowerSeries.X k) 1 := by
    rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
    intro d
    refine summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact PowerSeries.X_pow_dvd_iff.mp (hterm_dvd d k hk) d (Nat.lt_succ_self d)
  have htail_series : ∀ k : ℕ,
      (∏' j : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))) *
        PowerSeries.invOfUnit (TauCeti.qPochhammer (-PowerSeries.X) PowerSeries.X k) 1 =
      PowerSeries.mk (fun m ↦ (distinctCountMinPartGt m k : ℤ)) := by
    intro k
    have hu : IsUnit (TauCeti.qPochhammer (-(PowerSeries.X : ℤ⟦X⟧)) PowerSeries.X k) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hcc]; exact isUnit_one
    refine hu.mul_left_cancel ?_
    rw [← mul_assoc, mul_comm (TauCeti.qPochhammer _ _ k), mul_assoc, hunit k, mul_one,
      ← distinctsSeries_eq_tprod ℤ]
    clear hu
    induction k with
    | zero =>
      ext m
      simp [coeff_distinctsSeries]
    | succ r ih =>
      rw [TauCeti.qPochhammer_succ, show (1 : ℤ⟦X⟧) - -PowerSeries.X * PowerSeries.X ^ r =
          1 + PowerSeries.X ^ (r + 1) by ring, mul_assoc]
      refine ih.trans ?_
      congr 1
      ext m
      rw [PowerSeries.coeff_mk, add_mul, one_mul, map_add, PowerSeries.coeff_mk,
        PowerSeries.coeff_X_pow_mul']
      have hrec := distinctCountMinPartGt_eq_add m r
      split_ifs with hle
      · rw [ite_eq_left hle] at hrec
        rw [PowerSeries.coeff_mk]; exact_mod_cast hrec
      · rw [ite_eq_right hle, add_zero] at hrec
        exact_mod_cast hrec
  have huncu_eq : uncuSeries ℤ =
      ∑' k : ℕ, (-1 : ℤ⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
        PowerSeries.mk (fun m ↦ (distinctCountMinPartGt m k : ℤ)) := by
    rw [uncuSeries_def, ← hsum_alt.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    calc (∏' j : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))) *
            ((-1 : ℤ⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
              PowerSeries.invOfUnit (TauCeti.qPochhammer (-PowerSeries.X) PowerSeries.X k) 1)
        = (-1 : ℤ⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
            ((∏' j : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))) *
              PowerSeries.invOfUnit (TauCeti.qPochhammer (-PowerSeries.X) PowerSeries.X k) 1) := by
          ring
      _ = (-1 : ℤ⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
            PowerSeries.mk (fun m ↦ (distinctCountMinPartGt m k : ℤ)) := by
          rw [htail_series k]
  have hsum_rhs : Summable fun k : ℕ ↦
      (-1 : ℤ⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
        PowerSeries.mk (fun m ↦ (distinctCountMinPartGt m k : ℤ)) := by
    rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
    intro d
    refine summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣
        (-1 : ℤ⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
          PowerSeries.mk (fun m ↦ (distinctCountMinPartGt m k : ℤ)) :=
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (hk.trans (htri_ge k))) _) _
    exact PowerSeries.X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
  rw [uncuCoeff_def, huncu_eq]
  have hcoeff_tsum :=
    ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hsum_rhs.hasSum n).tsum_eq
  rw [← hcoeff_tsum]
  have hterm_coeff : ∀ k : ℕ,
      PowerSeries.coeff n ((-1 : ℤ⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
        PowerSeries.mk (fun m ↦ (distinctCountMinPartGt m k : ℤ))) =
      (-1 : ℤ) ^ k * (distinctCountMexGt n k : ℤ) := fun k ↦ by
    rw [show (-1 : ℤ⟦X⟧) ^ k = PowerSeries.C ((-1 : ℤ) ^ k) by simp, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', distinctCountMexGt_eq]
    split_ifs with hle
    · rw [PowerSeries.coeff_mk]
    · simp
  simp_rw [hterm_coeff]
  have hzero_tail : ∀ k : ℕ, k ∉ Finset.range (2 * (n + 1)) →
      (-1 : ℤ) ^ k * (distinctCountMexGt n k : ℤ) = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    have hlt : n < k * (k + 1) / 2 := by have := htri_ge k; omega
    simp [distinctCountMexGt_eq_zero_of_lt hlt]
  rw [tsum_eq_sum hzero_tail]
  have hpair_sum : ∀ M : ℕ,
      (∑ k ∈ Finset.range (2 * M), (-1 : ℤ) ^ k * (distinctCountMexGt n k : ℤ)) =
        ∑ j ∈ Finset.range M,
          ((distinctCountMexGt n (2 * j) : ℤ) - (distinctCountMexGt n (2 * j + 1) : ℤ)) := by
    intro M
    induction M with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
      congr 1
      have hev : (-1 : ℤ) ^ (2 * r) = 1 := Even.neg_one_pow ⟨r, by ring⟩
      have hod : (-1 : ℤ) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
      rw [hev, hod]; ring
  rw [hpair_sum (n + 1), oddMexDistinctCount_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit := distinctCountMexGt_eq_add_succ n (2 * j)
  have hsplitZ : (distinctCountMexGt n (2 * j) : ℤ) =
      (distinctCountMexEq (2 * j + 1) n : ℤ) + (distinctCountMexGt n (2 * j + 1) : ℤ) := by
    exact_mod_cast hsplit
  omega

/-- **Theorem `\ref{a_d(n)}` (Uncu analytic form)**: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} U(n) q^n = \sum_{n=0}^{\infty} a_d(n) q^n =
  (-q; q)_\infty \sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n+1}{2}}}{(-q; q)_n}.$$ -/
theorem tsum_uncuCoeff_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uncuCoeff n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q *
        ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
  have hcongr : (fun n : ℕ ↦ (uncuCoeff n : 𝕜) * q ^ n) =
      fun n : ℕ ↦ (oddMexDistinctCount n : 𝕜) * q ^ n := funext fun n ↦ by
    rw [uncuCoeff_eq_oddMexDistinctCount n, Int.cast_natCast]
  rw [hcongr, tsum_oddMexDistinctCount_mul_pow hq]

/-- **Uncu's Theorem (Theorem 2.3)**: $U(n) \ge 0$ for all $n \ge 0$. -/
theorem uncuCoeff_nonneg (n : ℕ) : 0 ≤ uncuCoeff n := by
  rw [uncuCoeff_eq_oddMexDistinctCount]
  exact Nat.cast_nonneg _

/-- Exact value $U(1) = 0$ (the unique exception in Corollary `\ref{gen_uncu}`). -/
@[simp]
theorem uncuCoeff_one : uncuCoeff 1 = 0 := by
  rw [uncuCoeff_eq_oddMexDistinctCount, oddMexDistinctCount_one, Nat.cast_zero]

/-- **Corollary `\ref{gen_uncu}`**: $U(n) > 0$ for every $n \ne 1$. -/
theorem uncuCoeff_pos_of_ne_one {n : ℕ} (hn : n ≠ 1) : 0 < uncuCoeff n := by
  rw [uncuCoeff_eq_oddMexDistinctCount]
  exact_mod_cast oddMexDistinctCount_pos_of_ne_one hn

end UncuFormal

end Papers.arxiv_2105_13875
