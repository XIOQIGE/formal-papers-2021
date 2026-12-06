module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bochkov, R. Romanov, "On zeroes and
   poles of Helson zeta functions", arXiv:2106.15949, https://arxiv.org/abs/2106.15949, DOI:
   https://doi.org/10.1016/j.jfa.2022.109398. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2106_15949.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Combinatorial and Analytic Engine for Prime Approximation

This module provides the paper-local combinatorial and Abel-summation primitives supporting the
proof of Lemma 1 in `Papers/arxiv_2106_15949/PrimeApproximation.lean`, strictly under standard
Lean axioms:

- Finite greedy subset approximation (`exists_subset_abs_sub_sum_le`).
- Zero-based unused-prime rank (`unusedRank`) and Seip's alternating log-sum bound
  (`norm_sum_unused_primes_le`).
- Integrability of `x ^ γ * (log x + 1) ^ m` (`integrableOn_Ioi_rpow_mul_log_add_one_pow`) and
  analyticity of Mellin transforms under polynomial-logarithmic bounds
  (`analyticOnNhd_mellin_of_bound`).
- Abel summation identities on $\Re s > 1$ for both the integral term (`abel_integral_part`) and
  the prime logarithmic Dirichlet series (`abel_prime_part`).

## Main declarations

- `Papers.arxiv_2106_15949.exists_subset_abs_sub_sum_le`
- `Papers.arxiv_2106_15949.unusedRank`
- `Papers.arxiv_2106_15949.norm_sum_unused_primes_le`
- `Papers.arxiv_2106_15949.integrableOn_Ioi_rpow_mul_log_add_one_pow`
- `Papers.arxiv_2106_15949.analyticOnNhd_mellin_of_bound`
- `Papers.arxiv_2106_15949.abel_integral_part`
- `Papers.arxiv_2106_15949.abel_prime_part`

## Source correspondence

- `main.tex` (`arXiv:2106.15949`), lines 94--124 (Lemma 1).

## Formalization notes

None.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2106_15949

section CombinatorialTools

/-- Greedy subset approximation: given nonnegative weights `a i ≤ B` on a finite set `S` with
`0 ≤ B` and a target `T ∈ [0, ∑_{i ∈ S} a i]`, there is a subset `S' ⊆ S` with
`|T - ∑_{i ∈ S'} a i| ≤ B`. -/
theorem exists_subset_abs_sub_sum_le (S : Finset ℕ) (a : ℕ → ℝ) (B T : ℝ)
    (hB : 0 ≤ B) (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ B) (hT0 : 0 ≤ T) (hTS : T ≤ ∑ i ∈ S, a i) :
    ∃ S' ⊆ S, |T - ∑ i ∈ S', a i| ≤ B := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.sum_empty] at hTS
    refine ⟨∅, Finset.Subset.refl _, ?_⟩
    have hT : T = 0 := le_antisymm hTS hT0
    simp [hT, hB]
  | insert x s hx ih =>
    have hx_bounds : 0 ≤ a x ∧ a x ≤ B := ha x (Finset.mem_insert_self x s)
    have hs_bounds : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ B :=
      fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx] at hTS
    by_cases hle : T ≤ ∑ i ∈ s, a i
    · obtain ⟨S', hS's, hS'⟩ := ih T hs_bounds hT0 hle
      exact ⟨S', hS's.trans (Finset.subset_insert x s), hS'⟩
    · by_cases hax : a x ≤ T
      · obtain ⟨S', hS's, hS'⟩ := ih (T - a x) hs_bounds (by linarith) (by linarith)
        refine ⟨insert x S', Finset.insert_subset_insert x hS's, ?_⟩
        rw [Finset.sum_insert (fun h ↦ hx (hS's h))]
        simpa [sub_sub] using hS'
      · refine ⟨∅, Finset.empty_subset _, ?_⟩
        rw [Finset.sum_empty, sub_zero, abs_of_nonneg hT0]
        linarith

/-- Parity-signed bounds on alternating partial sums of a nonnegative nondecreasing sequence. -/
private theorem alternating_sum_bounds (g : ℕ → ℝ) {M : ℕ}
    (hg0 : ∀ k < M, 0 ≤ g k) (hg_mono : ∀ ⦃i j⦄, i ≤ j → j < M → g i ≤ g j) :
    (Even M → -(if M = 0 then 0 else g (M - 1)) ≤ ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * g k ∧
      ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * g k ≤ 0) ∧
    (Odd M → 0 ≤ ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * g k ∧
      ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * g k ≤ g (M - 1)) := by
  induction M with
  | zero =>
    refine ⟨fun _ ↦ by simp, fun h ↦ absurd h (by simp)⟩
  | succ m ih =>
    have ihm := ih (fun k hk ↦ hg0 k (Nat.lt_succ_of_lt hk))
      (fun i j hij hj ↦ hg_mono hij (Nat.lt_succ_of_lt hj))
    rw [Finset.sum_range_succ]
    constructor
    · intro heven
      have hodd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      obtain ⟨hlo, hhi⟩ := ihm.2 hodd
      have hpow : (-1 : ℝ) ^ m = -1 := Odd.neg_one_pow hodd
      rw [hpow, neg_one_mul]
      have hm_pos : 0 < m := by rcases hodd with ⟨k, rfl⟩; omega
      have hgm : g (m - 1) ≤ g m := hg_mono (by omega) (Nat.lt_succ_self m)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      constructor <;> linarith
    · intro hodd
      have heven : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      obtain ⟨hlo, hhi⟩ := ihm.1 heven
      have hpow : (-1 : ℝ) ^ m = 1 := Even.neg_one_pow heven
      rw [hpow, one_mul, Nat.add_sub_cancel]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        exact ⟨hg0 0 (Nat.zero_lt_succ 0), le_rfl⟩
      · simp only [hm0, ↓reduceIte] at hlo
        have hgm : g (m - 1) ≤ g m := hg_mono (by omega) (Nat.lt_succ_self m)
        constructor <;> linarith

/-- Norm bound for a complex alternating sum of a nonnegative nondecreasing real sequence. -/
private theorem norm_sum_alternating_le (g : ℕ → ℝ) (M : ℕ)
    (hg0 : ∀ k < M, 0 ≤ g k) (hg_mono : ∀ ⦃i j⦄, i ≤ j → j < M → g i ≤ g j) :
    ‖∑ k ∈ Finset.range M, (-1 : ℂ) ^ k * (g k : ℂ)‖ ≤ if M = 0 then 0 else g (M - 1) := by
  have hcast :
      (∑ k ∈ Finset.range M, (-1 : ℂ) ^ k * (g k : ℂ)) =
        ((∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * g k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hb := alternating_sum_bounds g hg0 hg_mono
  rcases Nat.even_or_odd M with he | ho
  · obtain ⟨hlo, hhi⟩ := hb.1 he
    rw [abs_le]
    have hnn : 0 ≤ if M = 0 then 0 else g (M - 1) := by
      split_ifs with hM
      · exact le_rfl
      · exact hg0 (M - 1) (by omega)
    exact ⟨hlo, hhi.trans hnn⟩
  · obtain ⟨hlo, hhi⟩ := hb.2 ho
    have hM0 : M ≠ 0 := by rcases ho with ⟨k, rfl⟩; omega
    simp only [hM0, ↓reduceIte]
    rw [abs_of_nonneg hlo]
    exact hhi

/-- Zero-based rank of `p` among primes not belonging to `S`. -/
noncomputable def unusedRank (S : Set ℕ) (p : ℕ) : ℕ :=
  Set.ncard {r : ℕ | r < p ∧ r.Prime ∧ r ∉ S}

/-- Evaluation of `unusedRank`. -/
@[simp]
theorem unusedRank_apply (S : Set ℕ) (p : ℕ) :
    unusedRank S p = Set.ncard {r : ℕ | r < p ∧ r.Prime ∧ r ∉ S} := by
  rfl

/-- Alternating prime log-sum over unused primes up to `N` is bounded by `log (max N 2)`. -/
theorem norm_sum_unused_primes_le (S : Set ℕ) (N : ℕ) :
    ‖∑ p ∈ (Finset.Iic N).filter Nat.Prime,
        Set.indicator Sᶜ (fun p ↦ (-1 : ℂ) ^ (unusedRank S p) * (Real.log (p : ℝ) : ℂ)) p‖ ≤
      Real.log (max (N : ℝ) 2) := by
  classical
  set U : Finset ℕ := (Finset.Iic N).filter (fun p ↦ p.Prime ∧ p ∉ S)
  have hind_eq :
      ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
          Set.indicator Sᶜ (fun p ↦ (-1 : ℂ) ^ (unusedRank S p) * (Real.log (p : ℝ) : ℂ)) p =
        ∑ p ∈ U, (-1 : ℂ) ^ (unusedRank S p) * (Real.log (p : ℝ) : ℂ) := by
    have hU : U = ((Finset.Iic N).filter Nat.Prime).filter (fun p ↦ p ∉ S) := by
      ext p; simp [U, and_assoc]
    symm
    rw [hU, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hpS : p ∈ S
    · simp [Set.indicator, hpS]
    · simp [Set.indicator, hpS]
  rw [hind_eq]
  set e : Fin U.card ↪o ℕ := U.orderEmbOfFin rfl
  have hrank : ∀ i : Fin U.card, unusedRank S (e i) = i.1 := by
    intro i
    have hei_mem : e i ∈ U := Finset.orderEmbOfFin_mem U rfl i
    have hei_le : e i ≤ N := Finset.mem_Iic.mp (Finset.mem_filter.mp hei_mem).1
    have hfilt :
        (Finset.range (e i)).filter (fun r ↦ r.Prime ∧ r ∉ S) =
          (Finset.univ.filter (fun j : Fin U.card ↦ j < i)).map e.toEmbedding := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
        true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hrlt, hrp, hrS⟩
        have hrU : r ∈ U :=
          Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (le_trans hrlt.le hei_le), hrp, hrS⟩
        have hr_rng : r ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin U rfl]; exact hrU
        obtain ⟨j, rfl⟩ := hr_rng
        exact ⟨j, e.lt_iff_lt.mp hrlt, rfl⟩
      · rintro ⟨j, hji, rfl⟩
        have hjU : e j ∈ U := Finset.orderEmbOfFin_mem U rfl j
        exact ⟨e.lt_iff_lt.mpr hji, (Finset.mem_filter.mp hjU).2⟩
    have hset : {r : ℕ | r < e i ∧ r.Prime ∧ r ∉ S} =
        (((Finset.range (e i)).filter (fun r ↦ r.Prime ∧ r ∉ S) : Finset ℕ) : Set ℕ) := by
      ext r
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    rw [unusedRank_apply, hset, Set.ncard_coe_finset, hfilt, Finset.card_map]
    have hbij :
        Finset.univ.filter (fun j : Fin U.card ↦ j < i) =
          (Finset.range i.1).attach.image
            (fun k ↦ ⟨k.1, lt_trans (Finset.mem_range.mp k.2) i.2⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      constructor
      · intro h; exact ⟨j.1, h, rfl⟩
      · rintro ⟨k, hk, hkj⟩; exact show j.1 < i.1 by omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab; ext; simpa [Fin.ext_iff] using hab
  set g : ℕ → ℝ := fun k ↦ if h : k < U.card then Real.log (e ⟨k, h⟩ : ℝ) else 0
  have hsum_eq :
      ∑ p ∈ U, (-1 : ℂ) ^ (unusedRank S p) * (Real.log (p : ℝ) : ℂ) =
        ∑ k ∈ Finset.range U.card, (-1 : ℂ) ^ k * (g k : ℂ) := by
    have h1 :
        ∑ i : Fin U.card, (-1 : ℂ) ^ (unusedRank S (e i)) * (Real.log (e i : ℝ) : ℂ) =
          ∑ p ∈ U, (-1 : ℂ) ^ (unusedRank S p) * (Real.log (p : ℝ) : ℂ) := by
      refine Finset.sum_bij (fun (i : Fin U.card) _ ↦ e i)
        (fun i _ ↦ Finset.orderEmbOfFin_mem U rfl i) (fun _ _ _ _ h ↦ e.injective h)
        (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨i, rfl⟩ : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin U rfl]; exact hp
      exact ⟨i, Finset.mem_univ i, rfl⟩
    rw [← h1, ← Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : ℂ) ^ k * (g k : ℂ))]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hrank i]; simp [g, i.2]
  rw [hsum_eq]
  have hg0 : ∀ k < U.card, 0 ≤ g k := fun k hk ↦ by
    simp only [g, hk, ↓reduceDIte]
    have hp : (e ⟨k, hk⟩).Prime :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem U rfl ⟨k, hk⟩)).2.1
    exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hg_mono : ∀ ⦃i j⦄, i ≤ j → j < U.card → g i ≤ g j := fun i j hij hj ↦ by
    have hi : i < U.card := lt_of_le_of_lt hij hj
    simp only [g, hi, hj, ↓reduceDIte]
    have hp : (e ⟨i, hi⟩).Prime :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem U rfl ⟨i, hi⟩)).2.1
    exact Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast e.monotone (show (⟨i, hi⟩ : Fin U.card) ≤ ⟨j, hj⟩ from hij))
  refine (norm_sum_alternating_le g U.card hg0 hg_mono).trans ?_
  split_ifs with h0
  · exact Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  · have hlt : U.card - 1 < U.card := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
    simp only [g, hlt, ↓reduceDIte]
    have hmem : e ⟨U.card - 1, hlt⟩ ∈ U := Finset.orderEmbOfFin_mem U rfl ⟨U.card - 1, hlt⟩
    have hp : (e ⟨U.card - 1, hlt⟩).Prime := (Finset.mem_filter.mp hmem).2.1
    have hle : (e ⟨U.card - 1, hlt⟩ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1
    exact Real.log_le_log (by exact_mod_cast hp.pos) (hle.trans (le_max_left _ _))

end CombinatorialTools

section AnalyticTools

/-- For every `γ < -1` and `m : ℕ`, `x ↦ x ^ γ * (log x + 1) ^ m` is integrable on `(1, ∞)`. -/
theorem integrableOn_Ioi_rpow_mul_log_add_one_pow {γ : ℝ} (hγ : γ < -1) (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ γ * (Real.log x + 1) ^ m) (Ioi (1 : ℝ)) volume := by
  set ε : ℝ := (-1 - γ) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  set C : ℝ := (δ⁻¹ + 1) ^ m
  have hint_dom : IntegrableOn (fun x : ℝ ↦ C * x ^ (γ + ε)) (Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by dsimp only [ε]; linarith) zero_lt_one).const_mul C
  refine hint_dom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
    have hxne : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    exact ((Real.continuousAt_rpow_const x γ (Or.inl hxne)).mul
      (((Real.continuousAt_log hxne).add continuousAt_const).pow m)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog_le : Real.log x ≤ δ⁻¹ * x ^ δ := by
      have h1 : Real.log (x ^ δ) ≤ x ^ δ :=
        le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ)) (by linarith)
      rw [Real.log_rpow hx0] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at h2
    have h1_le : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow hx1 hδ.le
    have hbase : Real.log x + 1 ≤ (δ⁻¹ + 1) * x ^ δ := by linarith
    have hpow : (Real.log x + 1) ^ m ≤ C * x ^ ((m : ℝ) * δ) := by
      calc (Real.log x + 1) ^ m ≤ ((δ⁻¹ + 1) * x ^ δ) ^ m :=
            pow_le_pow_left₀ (by linarith) hbase m
        _ = C * (x ^ δ) ^ m := by rw [mul_pow]
        _ = C * x ^ ((m : ℝ) * δ) := by
            rw [← Real.rpow_natCast (x ^ δ) m, ← Real.rpow_mul hx0.le, mul_comm δ (m : ℝ)]
    have hmd_le : (m : ℝ) * δ ≤ ε := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hpow2 : x ^ ((m : ℝ) * δ) ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx1 hmd_le
    rw [Real.norm_of_nonneg (by positivity)]
    calc x ^ γ * (Real.log x + 1) ^ m
        ≤ x ^ γ * (C * x ^ ε) := by
          gcongr
          exact hpow.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      _ = C * (x ^ γ * x ^ ε) := by ring
      _ = C * x ^ (γ + ε) := by rw [Real.rpow_add hx0]

/-- Tail integral `∫_{x > a} x ^ (-s - 1) dx = a ^ (-s) / s` for `a > 0` and `Re s > 0`. -/
private theorem integral_Ioi_cpow_neg_sub_one {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Ioi a, (x : ℂ) ^ (-s - 1) = (a : ℂ) ^ (-s) / s := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hderiv : ∀ x ∈ Ici a,
      HasDerivAt (fun t : ℝ ↦ -((t : ℂ) ^ (-s) / s)) ((x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
    have hcp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-s - 1)) x := by
      have hev : (fun t : ℝ ↦ (t : ℂ) ^ (-s)) =ᶠ[𝓝 x]
          fun t : ℝ ↦ Complex.exp (-s * (Real.log t : ℂ)) := by
        filter_upwards [eventually_gt_nhds hxpos] with t ht
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
          Complex.ofReal_log ht.le, mul_comm]
      have hlog : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ)) (((x⁻¹ : ℝ) : ℂ)) x :=
        (Real.hasDerivAt_log hxpos.ne').ofReal_comp
      have hexp := (hlog.const_mul (-s)).cexp
      refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
      have h1 : Complex.exp (-s * (Real.log x : ℂ)) = (x : ℂ) ^ (-s) := by
        rw [Complex.cpow_def_of_ne_zero hxC, Complex.ofReal_log hxpos.le, mul_comm]
      have h2 : (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s) * (x : ℂ)⁻¹ := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ hxC]
        congr 1
        rw [Complex.cpow_neg, Complex.cpow_one]
      rw [h1, h2, Complex.ofReal_inv]
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) ^ (-s) / s))
        (-((-s * (x : ℂ) ^ (-s - 1)) / s)) x := (hcp.div_const s).neg
    convert h2 using 1
    field_simp [hs0]
  have hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1)) (Ioi a) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) ha).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x (hx : a < x)
      exact (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
        (Or.inr (ne_of_gt (lt_trans ha hx)))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans ha hx)]
      simp
  have htend : Tendsto (fun t : ℝ ↦ -((t : ℂ) ^ (-s) / s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (-s.re) / ‖s‖) atTop (𝓝 (0 / ‖s‖)) :=
      (tendsto_rpow_neg_atTop hs).div_const ‖s‖
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re]
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

/-- Derivative of `s ↦ (x : ℂ) ^ (-s - 1)` with respect to `s` for `x > 0`. -/
private theorem hasDerivAt_cpow_neg_sub_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (-z - 1))
      (-(Real.log x : ℂ) * (x : ℂ) ^ (-s - 1)) s := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hfun : (fun z : ℂ ↦ (x : ℂ) ^ (-z - 1)) =
      fun z : ℂ ↦ Complex.exp ((-z - 1) * (Real.log x : ℂ)) := by
    ext z
    rw [Complex.cpow_def_of_ne_zero hxC, Complex.ofReal_log hx.le, mul_comm]
  rw [hfun]
  have h1 : HasDerivAt (fun z : ℂ ↦ (-z - 1) * (Real.log x : ℂ)) (-1 * (Real.log x : ℂ)) s :=
    ((hasDerivAt_id s).neg.sub_const 1).mul_const (Real.log x : ℂ)
  refine h1.cexp.congr_deriv ?_
  have hexp : Complex.exp ((-s - 1) * (Real.log x : ℂ)) = (x : ℂ) ^ (-s - 1) := by
    rw [Complex.cpow_def_of_ne_zero hxC, Complex.ofReal_log hx.le, mul_comm]
  rw [hexp]
  ring

/-- Analyticity on `rightHalfPlane α` of `s ↦ s * ∫_{1}^∞ R(x) x^{-s-1} dx` under polynomial-log
growth `‖R x‖ ≤ K * x ^ α * (log x + 1) ^ m`. -/
theorem analyticOnNhd_mellin_of_bound {R : ℝ → ℂ} {α K : ℝ} {m : ℕ}
    (hK : 0 ≤ K)
    (hR_meas : AEStronglyMeasurable R (volume.restrict (Ioi (1 : ℝ))))
    (hR_bound : ∀ x : ℝ, 1 ≤ x → ‖R x‖ ≤ K * x ^ α * (Real.log x + 1) ^ m) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ s * ∫ x in Ioi (1 : ℝ), R x * (x : ℂ) ^ (-s - 1))
      (rightHalfPlane α) := by
  have hdiff : DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ x in Ioi (1 : ℝ), R x * (x : ℂ) ^ (-s - 1)) (rightHalfPlane α) := by
    intro s₀ hs₀
    rw [mem_rightHalfPlane_iff] at hs₀
    set σ₀ : ℝ := (α + s₀.re) / 2
    set r : ℝ := (s₀.re - α) / 2
    have hr : 0 < r := by dsimp only [r]; linarith
    have hα_lt : α < σ₀ := by dsimp only [σ₀]; linarith
    have hre_ball : ∀ s ∈ Metric.ball s₀ r, σ₀ < s.re := by
      intro s hs
      have hdist : |s.re - s₀.re| < r :=
        lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀))
          (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs)
      have := (abs_lt.mp hdist).1
      dsimp only [σ₀, r] at *; linarith
    set F : ℂ → ℝ → ℂ := fun s x ↦ R x * (x : ℂ) ^ (-s - 1)
    set F' : ℂ → ℝ → ℂ := fun s x ↦ -(R x * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 1))
    set bound : ℝ → ℝ := fun x ↦ K * (x ^ (α - σ₀ - 1) * (Real.log x + 1) ^ (m + 1))
    have hcpow_meas : ∀ s : ℂ,
        AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1)) (volume.restrict (Ioi (1 : ℝ))) :=
      fun s ↦ ContinuousOn.aestronglyMeasurable
        (fun x (hx : 1 < x) ↦ (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
          (Or.inr (ne_of_gt (lt_trans zero_lt_one hx)))).continuousWithinAt) measurableSet_Ioi
    have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi (1 : ℝ))) :=
      Eventually.of_forall fun s ↦ hR_meas.mul (hcpow_meas s)
    have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (1 : ℝ))) := by
      have hlog_meas :
          AEStronglyMeasurable (fun x : ℝ ↦ (Real.log x : ℂ)) (volume.restrict (Ioi (1 : ℝ))) :=
        ContinuousOn.aestronglyMeasurable (fun x (hx : 1 < x) ↦
          (Complex.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_log (ne_of_gt (lt_trans zero_lt_one hx)))).continuousWithinAt)
          measurableSet_Ioi
      exact ((hR_meas.mul hlog_meas).mul (hcpow_meas s₀)).neg
    have hbound_int : Integrable bound (volume.restrict (Ioi (1 : ℝ))) :=
      (integrableOn_Ioi_rpow_mul_log_add_one_pow (by linarith) (m + 1)).const_mul K
    have hF_int : Integrable (F s₀) (volume.restrict (Ioi (1 : ℝ))) := by
      have hdom : Integrable (fun x : ℝ ↦ K * (x ^ (α - σ₀ - 1) * (Real.log x + 1) ^ m))
          (volume.restrict (Ioi (1 : ℝ))) :=
        (integrableOn_Ioi_rpow_mul_log_add_one_pow (by linarith) m).const_mul K
      refine hdom.mono' (hR_meas.mul (hcpow_meas s₀)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      have hre0 : σ₀ < s₀.re := hre_ball s₀ (Metric.mem_ball_self hr)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      have hrpow : x ^ (-s₀.re - 1) ≤ x ^ (-σ₀ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      have hexp : x ^ α * x ^ (-σ₀ - 1) = x ^ (α - σ₀ - 1) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      calc ‖R x‖ * x ^ (-s₀.re - 1)
          ≤ (K * x ^ α * (Real.log x + 1) ^ m) * x ^ (-σ₀ - 1) :=
            mul_le_mul (hR_bound x hx.le) hrpow (Real.rpow_nonneg hx0.le _) (by positivity)
        _ = K * ((x ^ α * x ^ (-σ₀ - 1)) * (Real.log x + 1) ^ m) := by ring
        _ = K * (x ^ (α - σ₀ - 1) * (Real.log x + 1) ^ m) := by rw [hexp]
    have hF'_bound : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)),
        ∀ s ∈ Metric.ball s₀ r, ‖F' s x‖ ≤ bound x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hre : σ₀ < s.re := hre_ball s hs
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      dsimp only [F', bound]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      have hrpow : x ^ (-s.re - 1) ≤ x ^ (-σ₀ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      have hexp : x ^ α * x ^ (-σ₀ - 1) = x ^ (α - σ₀ - 1) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have h1 : ‖R x‖ * Real.log x ≤ K * x ^ α * (Real.log x + 1) ^ (m + 1) := by
        calc ‖R x‖ * Real.log x
            ≤ (K * x ^ α * (Real.log x + 1) ^ m) * (Real.log x + 1) :=
              mul_le_mul (hR_bound x hx.le) (by linarith) hlog_nn (by positivity)
          _ = K * x ^ α * (Real.log x + 1) ^ (m + 1) := by rw [pow_succ]; ring
      calc ‖R x‖ * Real.log x * x ^ (-s.re - 1)
          ≤ (K * x ^ α * (Real.log x + 1) ^ (m + 1)) * x ^ (-σ₀ - 1) :=
            mul_le_mul h1 hrpow (Real.rpow_nonneg hx0.le _) (by positivity)
        _ = K * ((x ^ α * x ^ (-σ₀ - 1)) * (Real.log x + 1) ^ (m + 1)) := by ring
        _ = K * (x ^ (α - σ₀ - 1) * (Real.log x + 1) ^ (m + 1)) := by rw [hexp]
    have hF_deriv : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)),
        ∀ s ∈ Metric.ball s₀ r, HasDerivAt (fun z ↦ F z x) (F' s x) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have h := (hasDerivAt_cpow_neg_sub_one (lt_trans zero_lt_one hx) s).const_mul (R x)
      convert h using 1
      dsimp only [F']; ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr)
      hF_meas hF_int hF'_meas hF'_bound hbound_int hF_deriv).2
    exact hd.differentiableAt.differentiableWithinAt
  exact analyticOnNhd_id.mul (hdiff.analyticOnNhd (isOpen_rightHalfPlane α))

/-- Summability of `p ↦ log p * p ^ (-σ)` over `Nat.Primes` for `σ > 1`. -/
private theorem summable_prime_log_mul_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes ↦ Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-σ)) := by
  set ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hnat : Summable (fun n : ℕ ↦ ε⁻¹ * ((n : ℝ) ^ (1 + ε))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left ε⁻¹
  have hsub : Summable (fun p : Nat.Primes ↦ ε⁻¹ * (((p : ℕ) : ℝ) ^ (1 + ε))⁻¹) :=
    hnat.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun p ↦ by
    have hp : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
    exact mul_nonneg (Real.log_nonneg hp) (Real.rpow_nonneg (by linarith) _)) (fun p ↦ ?_) hsub
  have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have hlog : Real.log ((p : ℕ) : ℝ) ≤ ε⁻¹ * ((p : ℕ) : ℝ) ^ ε := by
    have h1 : Real.log (((p : ℕ) : ℝ) ^ ε) ≤ ((p : ℕ) : ℝ) ^ ε :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp0 ε)) (by linarith)
    rw [Real.log_rpow hp0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h2
  calc Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-σ)
      ≤ (ε⁻¹ * ((p : ℕ) : ℝ) ^ ε) * ((p : ℕ) : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hp0.le _)
    _ = ε⁻¹ * (((p : ℕ) : ℝ) ^ ε * ((p : ℕ) : ℝ) ^ (-σ)) := by ring
    _ = ε⁻¹ * (((p : ℕ) : ℝ) ^ (1 + ε))⁻¹ := by
        rw [← Real.rpow_add hp0, ← Real.rpow_neg hp0.le]
        congr 2; dsimp only [ε]; ring

/-- Integral-part Abel summation identity on `rightHalfPlane 1` via Fubini's theorem. -/
theorem abel_integral_part {q : ℝ → ℂ}
    (hq_loc : LocallyIntegrableOn q (Ici (1 : ℝ)) volume)
    (hq_lim : Tendsto q atTop (𝓝 0)) {s : ℂ} (hs : s ∈ rightHalfPlane 1) :
    IntegrableOn (fun x : ℝ ↦ (∫ y in Ioc (1 : ℝ) x, q y) * (x : ℂ) ^ (-s - 1))
      (Ioi (1 : ℝ)) volume ∧
    s * ∫ x in Ioi (1 : ℝ), (∫ y in Ioc (1 : ℝ) x, q y) * (x : ℂ) ^ (-s - 1) =
      ∫ y in Ioi (1 : ℝ), q y * (y : ℂ) ^ (-s) := by
  rw [mem_rightHalfPlane_iff] at hs
  have hs_pos : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs_pos; exact lt_irrefl 0 hs_pos
  set μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  have hq_meas : AEStronglyMeasurable q μ :=
    hq_loc.aestronglyMeasurable.mono_set Ioi_subset_Ici_self
  have hq_rpow_int : Integrable (fun y : ℝ ↦ ‖q y‖ * y ^ (-s.re)) μ := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_zero_iff_norm_tendsto_zero.mp hq_lim).eventually
        (Metric.ball_mem_nhds 0 zero_lt_one))
    set X : ℝ := max M 2
    have hX1 : (1 : ℝ) < X := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h1 : IntegrableOn (fun y : ℝ ↦ ‖q y‖ * y ^ (-s.re)) (Ioc (1 : ℝ) X) volume := by
      have hqX : IntegrableOn (fun y ↦ ‖q y‖) (Ioc (1 : ℝ) X) volume :=
        ((hq_loc.integrableOn_compact_subset (t := Icc 1 X) Icc_subset_Ici_self
          isCompact_Icc).mono_set Ioc_subset_Icc_self).norm
      refine hqX.mono' ?_ ?_
      · exact (hq_meas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).norm.mul
          (ContinuousOn.aestronglyMeasurable (fun y hy ↦ (Real.continuousAt_rpow_const y (-s.re)
            (Or.inl (ne_of_gt (lt_trans zero_lt_one hy.1)))).continuousWithinAt) measurableSet_Ioc)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
          (le_trans zero_le_one hy.1.le) _))]
        have hr1 : y ^ (-s.re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hy.1.le (by linarith)
        nlinarith [norm_nonneg (q y)]
    have h2 : IntegrableOn (fun y : ℝ ↦ ‖q y‖ * y ^ (-s.re)) (Ioi X) volume := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -s.re) (by linarith)
        (lt_trans zero_lt_one hX1)).mono' ?_ ?_
      · exact (hq_meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hX1.le) le_rfl)).norm.mul
          (ContinuousOn.aestronglyMeasurable (fun y (hy : X < y) ↦
            (Real.continuousAt_rpow_const y (-s.re)
              (Or.inl (ne_of_gt (lt_trans (lt_trans zero_lt_one hX1) hy)))).continuousWithinAt)
            measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy_gt : X < y := hy
        have hy0 : 0 ≤ y := le_trans zero_le_one (le_trans hX1.le hy_gt.le)
        have hyM : M ≤ y := le_trans (le_max_left _ _) hy_gt.le
        have hqy : ‖q y‖ ≤ 1 := by
          have := Metric.mem_ball.mp (hM y hyM)
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this.le
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hy0 _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hy0 _) hqy
    have h12 : IntegrableOn (fun y : ℝ ↦ ‖q y‖ * y ^ (-s.re)) (Ioc (1 : ℝ) X ∪ Ioi X) volume :=
      h1.union h2
    rwa [Ioc_union_Ioi_eq_Ioi hX1.le] at h12
  set G : ℝ → ℝ → ℂ := fun x y ↦ if y < x then q y * (x : ℂ) ^ (-s - 1) else 0
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) := by
    have hcp : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1)) μ :=
      ContinuousOn.aestronglyMeasurable (fun x (hx : 1 < x) ↦
        (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
          (Or.inr (ne_of_gt (lt_trans zero_lt_one hx)))).continuousWithinAt) measurableSet_Ioi
    have hopen : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ q p.2 * (p.1 : ℂ) ^ (-s - 1)) (μ.prod μ) :=
      hq_meas.comp_snd.mul hcp.comp_fst
    exact hprod.indicator hopen |>.congr (Eventually.of_forall fun p ↦ by
      simp [Function.uncurry, G, Set.indicator])
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hG_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := lt_trans zero_lt_one hy
      have hsub : Ioi (1 : ℝ) ∩ Ioi y = Ioi y := Set.inter_eq_right.mpr (Ioi_subset_Ioi hy.le)
      have hint_x : IntegrableOn (fun x : ℝ ↦ q y * (x : ℂ) ^ (-s - 1)) (Ioi y) volume := by
        refine ((integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hy0).const_mul
          ‖q y‖).mono' ?_ ?_
        · exact ContinuousOn.aestronglyMeasurable (fun x (hx : y < x) ↦
            (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
              (Or.inr (ne_of_gt (lt_trans hy0 hx))))).continuousWithinAt) measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans hy0 hx)]
          simp
      have heq : (fun x ↦ G x y) = Set.indicator (Ioi y) (fun x ↦ q y * (x : ℂ) ^ (-s - 1)) := by
        ext x; simp [G, Set.indicator]
      dsimp only [Function.uncurry]
      rw [heq, integrable_indicator_iff measurableSet_Ioi]
      change Integrable (fun x : ℝ ↦ q y * (x : ℂ) ^ (-s - 1))
        ((volume.restrict (Ioi (1 : ℝ))).restrict (Ioi y))
      rw [Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm, hsub]
      exact hint_x
    · refine (hq_rpow_int.div_const s.re).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := lt_trans zero_lt_one hy
      have hsub : Ioi (1 : ℝ) ∩ Ioi y = Ioi y := Set.inter_eq_right.mpr (Ioi_subset_Ioi hy.le)
      have heq : (fun x ↦ ‖G x y‖) =
          Set.indicator (Ioi y) (fun x ↦ ‖q y‖ * x ^ (-s.re - 1)) := by
        ext x
        by_cases h : y < x
        · simp [G, h, Set.indicator, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans hy0 h)]
        · simp [G, h, Set.indicator]
      dsimp only [Function.uncurry]
      rw [heq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_comm, hsub, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hy0]
      have hring : -s.re - 1 + 1 = -s.re := by ring
      rw [hring]
      field_simp [hs_pos.ne']
  have hleft_eq : ∀ x ∈ Ioi (1 : ℝ),
      ∫ y, G x y ∂μ = (∫ y in Ioc (1 : ℝ) x, q y) * (x : ℂ) ^ (-s - 1) := by
    intro x _
    have heq : (fun y ↦ G x y) = Set.indicator (Iio x) (fun y ↦ q y * (x : ℂ) ^ (-s - 1)) := by
      ext y; simp [G, Set.indicator]
    rw [heq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.inter_comm, Set.Ioi_inter_Iio, integral_mul_const, integral_Ioc_eq_integral_Ioo]
  have hright_eq : ∀ y ∈ Ioi (1 : ℝ),
      ∫ x, G x y ∂μ = q y * ((y : ℂ) ^ (-s) / s) := by
    intro y hy
    have hsub : Ioi (1 : ℝ) ∩ Ioi y = Ioi y := Set.inter_eq_right.mpr (Ioi_subset_Ioi hy.le)
    have heq : (fun x ↦ G x y) = Set.indicator (Ioi y) (fun x ↦ q y * (x : ℂ) ^ (-s - 1)) := by
      ext x; simp [G, Set.indicator]
    rw [heq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_comm, hsub, integral_const_mul,
      integral_Ioi_cpow_neg_sub_one (lt_trans zero_lt_one hy) hs_pos]
  refine ⟨?_, ?_⟩
  · exact hG_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hleft_eq x hx)
  · have hswap := MeasureTheory.integral_integral_swap hG_int
    have hL : ∫ x, (∫ y, G x y ∂μ) ∂μ =
        ∫ x in Ioi (1 : ℝ), (∫ y in Ioc (1 : ℝ) x, q y) * (x : ℂ) ^ (-s - 1) :=
      integral_congr_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                            exact hleft_eq x hx)
    have hR : ∫ y, (∫ x, G x y ∂μ) ∂μ = (∫ y in Ioi (1 : ℝ), q y * (y : ℂ) ^ (-s)) / s := by
      rw [← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [hright_eq y hy, mul_div_assoc]
    rw [hL, hR] at hswap
    rw [hswap, mul_div_cancel₀ _ hs0]

/-- Prime-sum Abel summation identity on `rightHalfPlane 1` via `integral_tsum`. -/
theorem abel_prime_part {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ)
    {s : ℂ} (hs : s ∈ rightHalfPlane 1) :
    s * ∫ x in Ioi (1 : ℝ),
        (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ)) *
          (x : ℂ) ^ (-s - 1) =
      primeLogSeries χ s := by
  rw [mem_rightHalfPlane_iff] at hs
  have hs_pos : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs_pos; exact lt_irrefl 0 hs_pos
  set μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  set T : Nat.Primes → ℝ → ℂ := fun p x ↦
    Set.indicator (Ici (p.1 : ℝ))
      (fun t ↦ χ p.1 * (Real.log (p.1 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) x
  have hT_int : ∀ p : Nat.Primes, Integrable (T p) μ := by
    intro p
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    have hp0 : (0 : ℝ) < (p.1 : ℝ) := lt_trans zero_lt_one hp1
    have hsub : Ici (p.1 : ℝ) ∩ Ioi (1 : ℝ) = Ici (p.1 : ℝ) :=
      Set.inter_eq_left.mpr (fun x hx ↦ lt_of_lt_of_le hp1 hx)
    rw [integrable_indicator_iff measurableSet_Ici]
    change Integrable (fun t : ℝ ↦ χ p.1 * (Real.log (p.1 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      ((volume.restrict (Ioi (1 : ℝ))).restrict (Ici (p.1 : ℝ)))
    rw [Measure.restrict_restrict measurableSet_Ici, hsub,
      ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    refine ((integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hp0).const_mul
      ‖χ p.1 * (Real.log (p.1 : ℝ) : ℂ)‖).mono' ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun t (ht : (p.1 : ℝ) < t) ↦
        (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
          (Or.inr (ne_of_gt (lt_trans hp0 ht))))).continuousWithinAt) measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans hp0 ht)]
      simp
  have hT_norm_int : ∀ p : Nat.Primes,
      ∫ x, ‖T p x‖ ∂μ = Real.log (p.1 : ℝ) * (p.1 : ℝ) ^ (-s.re) / s.re := by
    intro p
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    have hp0 : (0 : ℝ) < (p.1 : ℝ) := lt_trans zero_lt_one hp1
    have hsub : Ici (p.1 : ℝ) ∩ Ioi (1 : ℝ) = Ici (p.1 : ℝ) :=
      Set.inter_eq_left.mpr (fun x hx ↦ lt_of_lt_of_le hp1 hx)
    have heq : (fun x ↦ ‖T p x‖) =
        Set.indicator (Ici (p.1 : ℝ))
          (fun t ↦ Real.log (p.1 : ℝ) * t ^ (-s.re - 1)) := by
      ext t
      by_cases ht : (p.1 : ℝ) ≤ t
      · have htmem : t ∈ Ici (p.1 : ℝ) := ht
        simp only [T, Set.indicator_of_mem htmem, norm_mul, hχ.norm_eq_one p.2.ne_zero, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hp1.le),
          Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hp0 ht),
          Complex.sub_re, Complex.neg_re, Complex.one_re]
      · simp [T, ht]
    rw [heq, integral_indicator measurableSet_Ici]
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ici, hsub,
      integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hp0]
    have hring : -s.re - 1 + 1 = -s.re := by ring
    rw [hring]
    field_simp [hs_pos.ne']
  have hT_sum : Summable (fun p : Nat.Primes ↦ ∫ x, ‖T p x‖ ∂μ) := by
    simp_rw [hT_norm_int]
    exact (summable_prime_log_mul_rpow_neg hs).div_const s.re
  have htsum_eq : ∀ x ∈ Ioi (1 : ℝ),
      (∑' p : Nat.Primes, T p x) =
        (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ)) *
          (x : ℂ) ^ (-s - 1) := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans zero_le_one hx.le
    set Fp : Finset Nat.Primes :=
      ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).attach.map
        ⟨fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩, fun a b h ↦ by
          apply Subtype.ext
          exact congrArg (fun q : Nat.Primes ↦ q.1) h⟩
    have hsupp : ∀ p : Nat.Primes, p ∉ Fp → T p x = 0 := by
      intro p hp
      have hnot : ¬ (p.1 : ℝ) ≤ x := by
        intro hle
        apply hp
        refine Finset.mem_map.mpr ⟨⟨p.1, Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr (Nat.le_floor hle), p.2⟩⟩, Finset.mem_attach _ _, rfl⟩
      simp [T, hnot]
    rw [tsum_eq_sum hsupp, Finset.sum_map, Finset.sum_mul]
    have h1 :
        ∑ a ∈ ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).attach,
            T ⟨a.1, (Finset.mem_filter.mp a.2).2⟩ x =
          ∑ a ∈ ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).attach,
            χ a.1 * (Real.log (a.1 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hale : (a.1 : ℝ) ≤ x :=
        le_trans (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp a.2).1))
          (Nat.floor_le hx0)
      simp [T, hale]
    exact h1.trans (Finset.sum_attach ((Finset.Iic ⌊x⌋₊).filter Nat.Prime)
      (fun p ↦ χ p * (Real.log (p : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)))
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hT_int hT_sum
  have hL :
      ∫ x, (∑' p : Nat.Primes, T p x) ∂μ =
        ∫ x in Ioi (1 : ℝ),
          (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ)) *
            (x : ℂ) ^ (-s - 1) :=
    integral_congr_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                          exact htsum_eq x hx)
  have hterm : ∀ p : Nat.Primes,
      ∫ x, T p x ∂μ = χ p.1 * (Real.log (p.1 : ℝ) : ℂ) * ((p.1 : ℂ) ^ (-s) / s) := by
    intro p
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    have hp0 : (0 : ℝ) < (p.1 : ℝ) := lt_trans zero_lt_one hp1
    have hsub : Ici (p.1 : ℝ) ∩ Ioi (1 : ℝ) = Ici (p.1 : ℝ) :=
      Set.inter_eq_left.mpr (fun x hx ↦ lt_of_lt_of_le hp1 hx)
    simp only [T]
    rw [integral_indicator measurableSet_Ici]
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ici, hsub,
      integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_cpow_neg_sub_one hp0 hs_pos]
    simp
  rw [← hL, ← hswap]
  simp_rw [hterm, ← mul_div_assoc, tsum_div_const, ← primeLogSeries_apply, mul_div_cancel₀ _ hs0]

end AnalyticTools

end Papers.arxiv_2106_15949
