module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Deviation estimates for
Eulerian edit numbers of random graphs", arXiv:2103.00770 (v1), https://arxiv.org/abs/2103.00770.
Original paper copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2103_00770.GraphEvents

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2103_00770.DeterministicEdits
import Papers.arxiv_2103_00770.OddDegreeMoments

/-!
# Deviation Estimates for Eulerian Edit, Extension, and Reduction Numbers

This module completes the probabilistic deviation bounds for the binomial random graph `G(Fin n, p)`
and proves the main deviation theorem for the Eulerian edit, extension, and reduction numbers.

## Main declarations

- **Odd-degree deviation and structural bundle**:
  `Papers.arxiv_2103_00770.oddDegreeEvent_prob_ge` and
  `Papers.arxiv_2103_00770.randomGraph_structural_events_prob_ge`.
- **Individual and minimum Section 3 bounds**:
  `Papers.arxiv_2103_00770.eulerianEditOnlyEvent_prob_ge`,
  `Papers.arxiv_2103_00770.eulerianExtEvent_prob_ge`,
  `Papers.arxiv_2103_00770.eulerianRedEvent_prob_ge`, and
  `Papers.arxiv_2103_00770.min_eulerian_events_prob_ge`.
- **Main Eulerian edit deviation theorems**: `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge`,
  `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge_of_fintype`,
  `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge_of_iid_bernoulli`, the edge-circuit
  companion `Papers.arxiv_2103_00770.edgeEulerianEditEvent_prob_ge`, and the Section 1 remark
  on expected and high-probability edge counts
  `Papers.arxiv_2103_00770.edgeCount_ge_rpow_three_halves_prob_ge`.
- **Intended-domain non-vacuity witness**:
  `Papers.arxiv_2103_00770.exists_intended_domain_witness`.

## Source correspondence

- `prelim` (``, ``): `Papers.arxiv_2103_00770.oddDegreeEvent_prob_ge`,
  `Papers.arxiv_2103_00770.randomGraph_structural_events_prob_ge`.
- `thm_proof` (``, ``, ``,
  ``): `Papers.arxiv_2103_00770.eulerianEditOnlyEvent_prob_ge`,
  `Papers.arxiv_2103_00770.eulerianExtEvent_prob_ge`,
  `Papers.arxiv_2103_00770.eulerianRedEvent_prob_ge`,
  `Papers.arxiv_2103_00770.min_eulerian_events_prob_ge`.
- `intro` (``, ``, ``):
  `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge`,
  `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge_of_fintype`,
  `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge_of_iid_bernoulli`,
  `Papers.arxiv_2103_00770.edgeEulerianEditEvent_prob_ge`,
  `Papers.arxiv_2103_00770.edgeCount_ge_rpow_three_halves_prob_ge`,
  `Papers.arxiv_2103_00770.exists_intended_domain_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00770

open SimpleGraph

open Filter MeasureTheory Measure Real unitInterval
open scoped ENNReal symmDiff

/-! ### 1. Asymptotic and probability-combination helpers -/

section Helpers

private lemma eventually_log_ge (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

private lemma eventually_rpow_ge {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ a :=
  ((_root_.tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

private lemma eventually_mul_exp_neg_sq_log_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (θ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ c * Real.exp (-d * (Real.log (n : ℝ)) ^ 2) ≤ 1 / (n : ℝ) ^ θ := by
  let B : ℝ := max 1 (max (2 * |θ| / d) (2 * max (Real.log c) 0 / d))
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_log_ge B] with n hn1 hlogB
  refine ⟨hn1, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set L : ℝ := Real.log (n : ℝ)
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hlogB
  have hL_theta : 2 * |θ| / d ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogB
  have hL_c : 2 * max (Real.log c) 0 / d ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogB
  have hL_sq : L ≤ L ^ 2 := by nlinarith
  have hθL : |θ| * L ≤ (d / 2) * L ^ 2 := by
    have h1 : |θ| ≤ (d / 2) * L := by
      have hm := mul_le_mul_of_nonneg_left hL_theta hd.le
      rw [mul_div_cancel₀ _ hd.ne'] at hm
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ L)
    linarith [show (d / 2) * L * L = (d / 2) * L ^ 2 by ring]
  have hcL : Real.log c ≤ (d / 2) * L ^ 2 := by
    have h1 : Real.log c ≤ (d / 2) * L := by
      have hm := mul_le_mul_of_nonneg_left hL_c hd.le
      rw [mul_div_cancel₀ _ hd.ne'] at hm
      linarith [le_max_left (Real.log c) 0]
    have h2 : (d / 2) * L ≤ (d / 2) * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq (by positivity)
    exact h1.trans h2
  have hneg_theta : θ * L ≤ |θ| * L :=
    mul_le_mul_of_nonneg_right (le_abs_self θ) (by linarith)
  have hexp_arg : Real.log c + (-d * L ^ 2) ≤ -(θ * L) := by linarith
  calc
    c * Real.exp (-d * L ^ 2)
      = Real.exp (Real.log c) * Real.exp (-d * L ^ 2) := by rw [Real.exp_log hc]
    _ = Real.exp (Real.log c + (-d * L ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(θ * L)) := Real.exp_le_exp.mpr hexp_arg
    _ = (Real.exp (L * θ))⁻¹ := by rw [Real.exp_neg]; congr 2; ring
    _ = ((n : ℝ) ^ θ)⁻¹ := by rw [← Real.rpow_def_of_pos hn_pos]
    _ = 1 / (n : ℝ) ^ θ := (one_div _).symm

private lemma sqrt_le_nat_of_one_le {n : ℕ} (hn : 1 ≤ n) : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

private lemma log_sq_div_le_log_sq_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) :=
  div_le_div_of_nonneg_left (sq_nonneg _)
    (Real.sqrt_pos.mpr (by exact_mod_cast hn)) (sqrt_le_nat_of_one_le hn)

private lemma probReal_ge_one_sub_of_compl_le {V : Type*} [Finite V] {p : unitInterval}
    {E : Set (SimpleGraph V)} {δ : ℝ} (hcompl : (G(V, p)).real Eᶜ ≤ δ) :
    1 - δ ≤ (G(V, p)).real E := by
  linarith [probReal_compl_eq_one_sub (μ := G(V, p)) (Set.toFinite E).measurableSet]

private lemma compl_probReal_le_of_ge {V : Type*} [Finite V] {p : unitInterval}
    {E : Set (SimpleGraph V)} {δ : ℝ} (hE : 1 - δ ≤ (G(V, p)).real E) :
    (G(V, p)).real Eᶜ ≤ δ := by
  linarith [probReal_compl_eq_one_sub (μ := G(V, p)) (Set.toFinite E).measurableSet]

private lemma probReal_inter₃_ge {V : Type*} [Finite V] {p : unitInterval}
    {A B C D : Set (SimpleGraph V)} {δ : ℝ}
    (hsub : A ∩ B ∩ C ⊆ D)
    (hA : 1 - δ ≤ (G(V, p)).real A)
    (hB : 1 - δ ≤ (G(V, p)).real B)
    (hC : 1 - δ ≤ (G(V, p)).real C) :
    1 - 3 * δ ≤ (G(V, p)).real D := by
  refine probReal_ge_one_sub_of_compl_le ?_
  have hcompl_sub : Dᶜ ⊆ (Aᶜ ∪ Bᶜ) ∪ Cᶜ := by
    rw [← Set.compl_inter, ← Set.compl_inter]
    exact Set.compl_subset_compl.mpr hsub
  have h1 := measureReal_mono hcompl_sub (μ := G(V, p)) (measure_ne_top _ _)
  have h2 := measureReal_union_le (μ := G(V, p)) (Aᶜ ∪ Bᶜ) Cᶜ
  have h3 := measureReal_union_le (μ := G(V, p)) Aᶜ Bᶜ
  linarith [compl_probReal_le_of_ge hA, compl_probReal_le_of_ge hB, compl_probReal_le_of_ge hC]

private lemma probReal_inter₄_ge {V : Type*} [Finite V] {p : unitInterval}
    {A B C D E : Set (SimpleGraph V)} {δ : ℝ}
    (hsub : A ∩ B ∩ C ∩ D ⊆ E)
    (hA : 1 - δ ≤ (G(V, p)).real A)
    (hB : 1 - δ ≤ (G(V, p)).real B)
    (hC : 1 - δ ≤ (G(V, p)).real C)
    (hD : 1 - δ ≤ (G(V, p)).real D) :
    1 - 4 * δ ≤ (G(V, p)).real E := by
  refine probReal_ge_one_sub_of_compl_le ?_
  have hcompl_sub : Eᶜ ⊆ ((Aᶜ ∪ Bᶜ) ∪ Cᶜ) ∪ Dᶜ := by
    rw [← Set.compl_inter, ← Set.compl_inter, ← Set.compl_inter]
    exact Set.compl_subset_compl.mpr hsub
  have h1 := measureReal_mono hcompl_sub (μ := G(V, p)) (measure_ne_top _ _)
  have h2 := measureReal_union_le (μ := G(V, p)) ((Aᶜ ∪ Bᶜ) ∪ Cᶜ) Dᶜ
  have h3 := measureReal_union_le (μ := G(V, p)) (Aᶜ ∪ Bᶜ) Cᶜ
  have h4 := measureReal_union_le (μ := G(V, p)) Aᶜ Bᶜ
  linarith [compl_probReal_le_of_ge hA, compl_probReal_le_of_ge hB,
    compl_probReal_le_of_ge hC, compl_probReal_le_of_ge hD]

end Helpers

/-! ### 2. Odd-degree deviation estimate and structural random-graph bundle -/

section OddDegreeAndStructuralBundle

/-- For every `ε > 0` and `q > 0`, for all sufficiently large `n` and every edge probability
`p : unitInterval` satisfying `(log n)^2 / n ≤ p ≤ 1 - (log n)^2 / n`, the number of odd-degree
vertices in `G(Fin n, p)` lies within `n^(1/2 + ε)` of `n / 2` with probability at least
`1 - 1 / n ^ (q * ε)`. -/
theorem oddDegreeEvent_prob_ge {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / (n : ℝ) →
      1 - 1 / (n : ℝ) ^ (q * ε) ≤ (G(Fin n, p)).real (oddDegreeEvent (Fin n) ε) := by
  let ε₁ : ℝ := ε / 2
  have hε₁_pos : 0 < ε₁ := by positivity
  let m₁ : ℕ := Nat.ceil ((q * ε + 1) / ε)
  let q₁ : ℕ := 2 * m₁
  have hm₁_pos : 0 < m₁ := Nat.ceil_pos.mpr (div_pos (by positivity) hε)
  have hq₁_ge2 : 2 ≤ q₁ := by dsimp [q₁]; omega
  have hq₁_even : Even q₁ := even_two_mul m₁
  have hq₁_eps : q * ε + 1 ≤ (q₁ : ℝ) * ε₁ := by
    have hceil : (q * ε + 1) / ε ≤ (m₁ : ℝ) := Nat.le_ceil _
    have hmul : q * ε + 1 ≤ (m₁ : ℝ) * ε := by
      have hm := mul_le_mul_of_nonneg_right hceil hε.le
      rwa [div_mul_cancel₀ _ hε.ne'] at hm
    have hcalc : (q₁ : ℝ) * ε₁ = (m₁ : ℝ) * ε := by
      dsimp [q₁, ε₁]
      push_cast
      ring
    linarith
  obtain ⟨D, n₁, hD_pos, hmoment⟩ := oddDegreeCount_mean_and_central_moment_bound hq₁_ge2 hq₁_even
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (eventually_rpow_ge hε₁_pos 2)
  refine ⟨max n₁ (max 2 (max (Nat.ceil D) n₂)), fun n hn p hp_lo hp_hi ↦ ?_⟩
  have hn₁ : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnD : Nat.ceil D ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn₂' : n₂ ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hD_le_n : D ≤ (n : ℝ) := (Nat.le_ceil D).trans (by exact_mod_cast hnD)
  have hrpow_ge2 : 2 ≤ (n : ℝ) ^ ε₁ := hn₂ n hn₂'
  let μ : ℝ := ∫ H : SimpleGraph (Fin n), (oddDegreeCount H : ℝ) ∂G(Fin n, p)
  obtain ⟨hμ_lo, hμ_hi, hmom_le⟩ := hmoment hn₁ p hp_lo hp_hi
  let θ : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 + ε₁)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hn_pos _
  have hθ_pow_pos : 0 < θ ^ q₁ := pow_pos hθ_pos q₁
  let f : SimpleGraph (Fin n) → ℝ := fun H ↦ ((oddDegreeCount H : ℝ) - μ) ^ q₁
  have hf_abs : ∀ H : SimpleGraph (Fin n), f H = |(oddDegreeCount H : ℝ) - μ| ^ q₁ := fun H ↦ by
    obtain ⟨k, hk⟩ := hq₁_even.exists_two_nsmul
    dsimp [f]
    rw [hk, smul_eq_mul, pow_mul, pow_mul, sq_abs]
  have hf_nn : ∀ H : SimpleGraph (Fin n), 0 ≤ f H := fun H ↦ by
    rw [hf_abs H]
    positivity
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (μ := G(Fin n, p))
      (ae_of_all _ hf_nn) Integrable.of_finite (θ ^ q₁)
  have hdev_sub :
      {H : SimpleGraph (Fin n) | θ ≤ |(oddDegreeCount H : ℝ) - μ|} ⊆
        {H : SimpleGraph (Fin n) | θ ^ q₁ ≤ f H} := by
    intro H hH
    rw [Set.mem_ofPred_eq] at hH ⊢
    rw [hf_abs H]
    exact pow_le_pow_left₀ hθ_pos.le hH q₁
  have hθ_pow_eq : θ ^ q₁ = (n : ℝ) ^ ((q₁ : ℝ) / 2) * (n : ℝ) ^ ((q₁ : ℝ) * ε₁) := by
    calc
      θ ^ q₁ = ((n : ℝ) ^ ((1 : ℝ) / 2 + ε₁)) ^ (q₁ : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (n : ℝ) ^ (((1 : ℝ) / 2 + ε₁) * (q₁ : ℝ)) := (Real.rpow_mul hn_pos.le _ _).symm
      _ = (n : ℝ) ^ ((q₁ : ℝ) / 2 + (q₁ : ℝ) * ε₁) := by congr 1; ring
      _ = (n : ℝ) ^ ((q₁ : ℝ) / 2) * (n : ℝ) ^ ((q₁ : ℝ) * ε₁) := Real.rpow_add hn_pos _ _
  have htail_le :
      (G(Fin n, p)).real {H : SimpleGraph (Fin n) | θ ≤ |(oddDegreeCount H : ℝ) - μ|} ≤
        1 / (n : ℝ) ^ (q * ε) := by
    calc
      (G(Fin n, p)).real {H : SimpleGraph (Fin n) | θ ≤ |(oddDegreeCount H : ℝ) - μ|}
          ≤ (G(Fin n, p)).real {H : SimpleGraph (Fin n) | θ ^ q₁ ≤ f H} :=
            measureReal_mono hdev_sub (measure_ne_top _ _)
      _ ≤ (∫ H : SimpleGraph (Fin n), f H ∂G(Fin n, p)) / θ ^ q₁ :=
            (le_div_iff₀' hθ_pow_pos).mpr hmarkov
      _ ≤ (D * (n : ℝ) ^ ((q₁ : ℝ) / 2)) / θ ^ q₁ :=
            div_le_div_of_nonneg_right hmom_le hθ_pow_pos.le
      _ = D / (n : ℝ) ^ ((q₁ : ℝ) * ε₁) := by
            rw [hθ_pow_eq]
            have hhalf_pos : (0 : ℝ) < (n : ℝ) ^ ((q₁ : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
            field_simp [hhalf_pos.ne']
      _ ≤ D / (n : ℝ) ^ (q * ε + 1) := by
            refine div_le_div_of_nonneg_left hD_pos.le (Real.rpow_pos_of_pos hn_pos _) ?_
            exact Real.rpow_le_rpow_of_exponent_le hn1_real hq₁_eps
      _ ≤ (n : ℝ) / ((n : ℝ) ^ (q * ε) * (n : ℝ)) := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]
            exact div_le_div_of_nonneg_right hD_le_n (by positivity)
      _ = 1 / (n : ℝ) ^ (q * ε) := by
            have hqeps_pos : (0 : ℝ) < (n : ℝ) ^ (q * ε) := Real.rpow_pos_of_pos hn_pos _
            field_simp [hn_pos.ne', hqeps_pos.ne']
  have hevent_sub :
      (oddDegreeEvent (Fin n) ε)ᶜ ⊆
        {H : SimpleGraph (Fin n) | θ ≤ |(oddDegreeCount H : ℝ) - μ|} := by
    intro H hH
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    apply hH
    rw [mem_oddDegreeEvent_iff, Fintype.card_fin]
    have hμ_abs : |μ - (n : ℝ) / 2| ≤ 1 / (n : ℝ) ^ q₁ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hinv_le1 : 1 / (n : ℝ) ^ q₁ ≤ 1 := by
      rw [div_le_one (pow_pos hn_pos q₁)]
      exact one_le_pow₀ hn1_real
    have hθ_ge1 : 1 ≤ θ := Real.one_le_rpow hn1_real (by positivity)
    have hθ_sum : θ + 1 / (n : ℝ) ^ q₁ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      calc
        θ + 1 / (n : ℝ) ^ q₁ ≤ θ + 1 := by linarith
        _ ≤ θ + θ := by linarith
        _ = 2 * θ := by ring
        _ ≤ (n : ℝ) ^ ε₁ * θ := mul_le_mul_of_nonneg_right hrpow_ge2 hθ_pos.le
        _ = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
            dsimp [θ]
            rw [← Real.rpow_add hn_pos]
            congr 1
            dsimp [ε₁]
            ring
    have hdiff : |(oddDegreeCount H : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      calc
        |(oddDegreeCount H : ℝ) - (n : ℝ) / 2|
            = |((oddDegreeCount H : ℝ) - μ) + (μ - (n : ℝ) / 2)| := by ring_nf
        _ ≤ |(oddDegreeCount H : ℝ) - μ| + |μ - (n : ℝ) / 2| := abs_add_le _ _
        _ ≤ θ + 1 / (n : ℝ) ^ q₁ := add_le_add hlt.le hμ_abs
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := hθ_sum
    exact ⟨by linarith [(abs_le.mp hdiff).1], by linarith [(abs_le.mp hdiff).2]⟩
  exact probReal_ge_one_sub_of_compl_le
    ((measureReal_mono hevent_sub (measure_ne_top _ _)).trans htail_le)

/-- Simultaneous high-probability structural estimates for `G(Fin n, p)` under the edge-probability
condition `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`: connectedness, odd-degree vertex
concentration, simultaneous common-neighbor property for `H` and `Hᶜ`, and simultaneous
`2 * √n * log n` clique-number bound for `H` and `Hᶜ`. -/
theorem randomGraph_structural_events_prob_ge {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - Real.exp (-(Real.log (n : ℝ)) ^ 2 / 8) ≤
        (G(Fin n, p)).real (connectedEvent (Fin n)) ∧
      1 - 1 / (n : ℝ) ^ (q * ε) ≤
        (G(Fin n, p)).real (oddDegreeEvent (Fin n) ε) ∧
      1 - 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤
        (G(Fin n, p)).real
          (commonNeighborEvent (Fin n) ∩ (Compl.compl ⁻¹' commonNeighborEvent (Fin n))) ∧
      1 - 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤
        (G(Fin n, p)).real
          (cliqueBoundEvent (Fin n) ∩ (Compl.compl ⁻¹' cliqueBoundEvent (Fin n))) := by
  obtain ⟨n₁, hn₁⟩ := connectedEvent_prob_ge
  obtain ⟨n₂, hn₂⟩ := oddDegreeEvent_prob_ge hε hq
  obtain ⟨n₃, hn₃⟩ := commonNeighborEvent_inter_compl_prob_ge
  obtain ⟨n₄, hn₄⟩ := cliqueBoundEvent_inter_compl_prob_ge
  refine ⟨max 1 (max n₁ (max n₂ (max n₃ n₄))), fun n hn p hp_lo hp_hi ↦ ?_⟩
  have hn_ge1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hlog_sq := log_sq_div_le_log_sq_div_sqrt hn_ge1
  have hp_lo_weak : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (p : ℝ) := hlog_sq.trans hp_lo
  have hp_hi_weak : (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / (n : ℝ) :=
    hp_hi.trans (sub_le_sub_left hlog_sq 1)
  have h1 := hn₁ ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) p hp_lo_weak hp_hi_weak
  have h2 :=
    hn₂ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
      p hp_lo_weak hp_hi_weak
  have h3 :=
    hn₃ ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))) p hp_lo hp_hi
  have h4 :=
    hn₄ ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))) p hp_lo hp_hi
  exact ⟨h1, h2, h3, h4⟩

end OddDegreeAndStructuralBundle

/-! ### 3. Section 3 individual and minimum deviation bounds -/

section IndividualAndMinimumBounds

private lemma eventually_half_rpow_add_two_sqrt_log_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧
        (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
          (n : ℝ) ^ ((1 : ℝ) / 2 + η) := by
  have hη₂ : 0 < η / 2 := by positivity
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_rpow_ge hη₂ (8 / η)] with n hn3 hrpow
  refine ⟨hn3, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hfirst : (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + η) / 2 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (η / 2) / (η / 2) :=
    Real.log_natCast_le_rpow_div n hη₂
  have hprod_eq : (n : ℝ) ^ ((1 : ℝ) / 2 + η) =
      (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) * (n : ℝ) ^ (η / 2) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  have hhalf_pos : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) := by positivity
  have hsecond : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + η) / 2 := by
    calc
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
          ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * ((n : ℝ) ^ (η / 2) / (η / 2)) := by
            rw [Real.sqrt_eq_rpow]
            exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = ((8 / η) * (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2)) / 2 := by
            rw [Real.rpow_add hn_pos]
            field_simp [hη.ne']
            ring
      _ ≤ ((n : ℝ) ^ (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2)) / 2 := by
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_right hrpow hhalf_pos
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + η) / 2 := by rw [hprod_eq, mul_comm]
  linarith

private lemma structural_events_inv_pow_ge {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        0 ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ∧
        (n : ℝ) ^ ((1 : ℝ) / 2 + ε) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
          (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) ∧
        ∀ (p : unitInterval),
          (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
          (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
          1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (connectedEvent (Fin n)) ∧
          1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (oddDegreeEvent (Fin n) ε) ∧
          1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (commonNeighborEvent (Fin n)) ∧
          1 - 1 / (n : ℝ) ^ θ ≤
            (G(Fin n, p)).real (Compl.compl ⁻¹' commonNeighborEvent (Fin n)) ∧
          1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (twoCommonNeighborsEvent (Fin n)) ∧
          1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (cliqueBoundEvent (Fin n)) ∧
          1 - 1 / (n : ℝ) ^ θ ≤
            (G(Fin n, p)).real (Compl.compl ⁻¹' cliqueBoundEvent (Fin n)) := by
  let q : ℝ := θ / ε
  have hq_pos : 0 < q := div_pos hθ hε
  obtain ⟨n₁, hn₁⟩ := randomGraph_structural_events_prob_ge hε hq_pos
  obtain ⟨n₂, hn₂⟩ := twoCommonNeighborsEvent_prob_ge
  have hev :=
    (eventually_ge_atTop (3 : ℕ)).and
      ((eventually_half_rpow_add_two_sqrt_log_le (by positivity : 0 < 2 * ε)).and
        ((eventually_mul_exp_neg_sq_log_le (c := 1) (d := 1 / 8) one_pos (by norm_num) θ).and
          (eventually_mul_exp_neg_sq_log_le (c := 2) (d := 1) two_pos one_pos θ)))
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp hev
  refine ⟨max 3 (max n₃ (max n₁ n₂)), by omega, fun n hn ↦ ?_⟩
  have hn3_top : 3 ≤ n := (le_max_left _ _).trans hn
  have hn₃' : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₁' : n₁ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn₂' : n₂ ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨_, ⟨_, hgrowth⟩, ⟨_, hexp18⟩, ⟨_, hexp2⟩⟩ := hn₃ n hn₃'
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsqrt_log_nn : 0 ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hlog_nn
  have hgrowth' :
      (n : ℝ) ^ ((1 : ℝ) / 2 + ε) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) := by
    simpa [show (2 * ε) / 2 = ε by ring] using hgrowth
  refine ⟨hsqrt_log_nn, hgrowth', fun p hp_lo hp_hi ↦ ?_⟩
  obtain ⟨hcon, hodd, hcomm, hcliq⟩ := hn₁ hn₁' p hp_lo hp_hi
  have h2cn := hn₂ hn₂' p hp_lo hp_hi
  have hqeps : q * ε = θ := div_mul_cancel₀ θ hε.ne'
  rw [hqeps] at hodd
  have hexp1 : Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤ 1 / (n : ℝ) ^ θ := by
    have hexp_nn : 0 ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2) := Real.exp_nonneg _
    have h2' : 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤ 1 / (n : ℝ) ^ θ := by
      simpa using hexp2
    linarith
  have hexp18' : Real.exp (-(Real.log (n : ℝ)) ^ 2 / 8) ≤ 1 / (n : ℝ) ^ θ := by
    rw [one_mul, show -(1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ 2 = -(Real.log (n : ℝ)) ^ 2 / 8 by ring]
      at hexp18
    exact hexp18
  have h2' : 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤ 1 / (n : ℝ) ^ θ := by
    simpa using hexp2
  have hcomm1 : 1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (commonNeighborEvent (Fin n)) :=
    (by linarith : 1 - 1 / (n : ℝ) ^ θ ≤ 1 - 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2)).trans
      (hcomm.trans (measureReal_mono Set.inter_subset_left (measure_ne_top _ _)))
  have hcomm2 :
      1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (Compl.compl ⁻¹' commonNeighborEvent (Fin n)) :=
    (by linarith : 1 - 1 / (n : ℝ) ^ θ ≤ 1 - 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2)).trans
      (hcomm.trans (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)))
  have hcliq1 : 1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (cliqueBoundEvent (Fin n)) :=
    (by linarith : 1 - 1 / (n : ℝ) ^ θ ≤ 1 - 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2)).trans
      (hcliq.trans (measureReal_mono Set.inter_subset_left (measure_ne_top _ _)))
  have hcliq2 :
      1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (Compl.compl ⁻¹' cliqueBoundEvent (Fin n)) :=
    (by linarith : 1 - 1 / (n : ℝ) ^ θ ≤ 1 - 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2)).trans
      (hcliq.trans (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)))
  exact ⟨by linarith, hodd, hcomm1, hcomm2, by linarith, hcliq1, hcliq2⟩

private lemma cast_oddDegreeCount_div_two {V : Type*} [Finite V] (H : SimpleGraph V) :
    ((oddDegreeCount H / 2 : ℕ) : ℝ) = (oddDegreeCount H : ℝ) / 2 := by
  obtain ⟨k, hk⟩ := even_oddDegreeCount H
  have hk_div : oddDegreeCount H / 2 = k := by omega
  rw [hk_div, hk]
  push_cast
  ring

private lemma bounds_centered_of_oddDegree {n : ℕ} {ε η : ℝ}
    {H : SimpleGraph (Fin n)} (hodd : H ∈ oddDegreeEvent (Fin n) ε)
    (hsqrt_log_nn : 0 ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    (hgrowth : (n : ℝ) ^ ((1 : ℝ) / 2 + ε) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 + η))
    {val cliq : ℕ}
    (hlo : oddDegreeCount H / 2 ≤ val) (hhi : val ≤ oddDegreeCount H / 2 + cliq)
    (hcliq : (cliq : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :
    (Fintype.card (Fin n) : ℝ) / 4 - (Fintype.card (Fin n) : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (val : ℝ) ∧
      (val : ℝ) ≤
        (Fintype.card (Fin n) : ℝ) / 4 + (Fintype.card (Fin n) : ℝ) ^ ((1 : ℝ) / 2 + η) := by
  rw [mem_oddDegreeEvent_iff, Fintype.card_fin] at hodd
  have hcast_div := cast_oddDegreeCount_div_two H
  have hval_lo : ((oddDegreeCount H / 2 : ℕ) : ℝ) ≤ (val : ℝ) := by exact_mod_cast hlo
  have hval_hi : (val : ℝ) ≤ ((oddDegreeCount H / 2 : ℕ) : ℝ) + (cliq : ℝ) := by
    exact_mod_cast hhi
  rw [Fintype.card_fin]
  constructor <;> linarith

private lemma edit_subset_editOnly {n : ℕ} {η : ℝ} (hn3 : 3 ≤ n)
    (hsqrt_log_nn : 0 ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    (hgrowth : (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 + η)) :
    connectedEvent (Fin n) ∩ commonNeighborEvent (Fin n) ∩ oddDegreeEvent (Fin n) (η / 2) ⊆
      eulerianEditOnlyEvent (Fin n) η := by
  intro H ⟨⟨hcon, hgood⟩, hodd⟩
  rw [mem_connectedEvent_iff] at hcon
  obtain ⟨hed, heq⟩ :=
    eulerianEditNum_eq_half_oddDegreeCount (by simpa using hn3) hcon hgood
  have hbounds := bounds_centered_of_oddDegree (val := eulerianEditNum H) (cliq := 0)
    hodd hsqrt_log_nn hgrowth (le_of_eq heq.symm) (by omega)
    (by simpa using hsqrt_log_nn)
  exact (mem_eulerianEditOnlyEvent_iff).mpr ⟨hed, hbounds⟩

private lemma ext_subset_extEvent {n : ℕ} {η : ℝ} (hn3 : 3 ≤ n)
    (hsqrt_log_nn : 0 ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    (hgrowth : (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 + η)) :
    connectedEvent (Fin n) ∩ (Compl.compl ⁻¹' commonNeighborEvent (Fin n)) ∩
        cliqueBoundEvent (Fin n) ∩ oddDegreeEvent (Fin n) (η / 2) ⊆
      eulerianExtEvent (Fin n) η := by
  intro H ⟨⟨⟨hcon, hgoodc⟩, hcliq⟩, hodd⟩
  rw [mem_connectedEvent_iff] at hcon
  rw [Set.mem_preimage] at hgoodc
  rw [mem_cliqueBoundEvent_iff, Fintype.card_fin] at hcliq
  obtain ⟨hext, hlo, hhi⟩ :=
    eulerianExtNum_bounds_of_events (by simpa using hn3) hcon hgoodc
  have hbounds := bounds_centered_of_oddDegree hodd hsqrt_log_nn hgrowth hlo hhi hcliq
  exact (mem_eulerianExtEvent_iff).mpr ⟨hext, hbounds⟩

private lemma red_subset_redEvent {n : ℕ} {η : ℝ} (hn3 : 3 ≤ n)
    (hsqrt_log_nn : 0 ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    (hgrowth : (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 + η)) :
    connectedEvent (Fin n) ∩ twoCommonNeighborsEvent (Fin n) ∩
        (Compl.compl ⁻¹' cliqueBoundEvent (Fin n)) ∩ oddDegreeEvent (Fin n) (η / 2) ⊆
      eulerianRedEvent (Fin n) η := by
  intro H ⟨⟨⟨hcon, hgood2⟩, hcliqc⟩, hodd⟩
  rw [mem_connectedEvent_iff] at hcon
  rw [Set.mem_preimage, mem_cliqueBoundEvent_iff, Fintype.card_fin] at hcliqc
  obtain ⟨hred, hlo, hhi⟩ :=
    eulerianRedNum_bounds_of_events (by simpa using hn3) hcon hgood2
  have hbounds := bounds_centered_of_oddDegree hodd hsqrt_log_nn hgrowth hlo hhi hcliqc
  exact (mem_eulerianRedEvent_iff).mpr ⟨hred, hbounds⟩

/-- For every `η > 0` and `θ > 0`, for all sufficiently large `n` and every `p : unitInterval`
satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`, the Eulerian edit number of `G(Fin n, p)`
lies within `n^(1/2 + η)` of `n / 4` with probability at least `1 - 3 / n ^ θ`. -/
theorem eulerianEditOnlyEvent_prob_ge {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - 3 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (eulerianEditOnlyEvent (Fin n) η) := by
  obtain ⟨n₀, hn₀3, hstruct⟩ := structural_events_inv_pow_ge (by positivity : 0 < η / 2) hθ
  refine ⟨n₀, fun n hn p hp_lo hp_hi ↦ ?_⟩
  obtain ⟨hsqrt_log_nn, hgrowth, hprob⟩ := hstruct hn
  obtain ⟨hcon, hodd, hcomm, _⟩ := hprob p hp_lo hp_hi
  have hgrowth' :
      (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 + η) := by
    simpa [show 2 * (η / 2) = η by ring] using hgrowth
  have hres := probReal_inter₃_ge
    (edit_subset_editOnly (hn₀3.trans hn) hsqrt_log_nn hgrowth') hcon hcomm hodd
  simpa only [mul_one_div] using hres

/-- For every `η > 0` and `θ > 0`, for all sufficiently large `n` and every `p : unitInterval`
satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`, the Eulerian extension number of
`G(Fin n, p)` lies within `n^(1/2 + η)` of `n / 4` with probability at least `1 - 4 / n ^ θ`. -/
theorem eulerianExtEvent_prob_ge {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - 4 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (eulerianExtEvent (Fin n) η) := by
  obtain ⟨n₀, hn₀3, hstruct⟩ := structural_events_inv_pow_ge (by positivity : 0 < η / 2) hθ
  refine ⟨n₀, fun n hn p hp_lo hp_hi ↦ ?_⟩
  obtain ⟨hsqrt_log_nn, hgrowth, hprob⟩ := hstruct hn
  obtain ⟨hcon, hodd, _, hcommc, _, hcliq, _⟩ := hprob p hp_lo hp_hi
  have hgrowth' :
      (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 + η) := by
    simpa [show 2 * (η / 2) = η by ring] using hgrowth
  have hres := probReal_inter₄_ge
    (ext_subset_extEvent (hn₀3.trans hn) hsqrt_log_nn hgrowth') hcon hcommc hcliq hodd
  simpa only [mul_one_div] using hres

/-- For every `η > 0` and `θ > 0`, for all sufficiently large `n` and every `p : unitInterval`
satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`, the Eulerian reduction number of
`G(Fin n, p)` lies within `n^(1/2 + η)` of `n / 4` with probability at least `1 - 4 / n ^ θ`. -/
theorem eulerianRedEvent_prob_ge {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - 4 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (eulerianRedEvent (Fin n) η) := by
  obtain ⟨n₀, hn₀3, hstruct⟩ := structural_events_inv_pow_ge (by positivity : 0 < η / 2) hθ
  refine ⟨n₀, fun n hn p hp_lo hp_hi ↦ ?_⟩
  obtain ⟨hsqrt_log_nn, hgrowth, hprob⟩ := hstruct hn
  obtain ⟨hcon, hodd, _, _, h2cn, _, hcliqc⟩ := hprob p hp_lo hp_hi
  have hgrowth' :
      (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 + η) := by
    simpa [show 2 * (η / 2) = η by ring] using hgrowth
  have hres := probReal_inter₄_ge
    (red_subset_redEvent (hn₀3.trans hn) hsqrt_log_nn hgrowth') hcon h2cn hcliqc hodd
  simpa only [mul_one_div] using hres

/-- For every `η > 0` and `θ > 0`, for all sufficiently large `n` and every `p : unitInterval`
satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`, the minimum of the individual
probabilities of the Eulerian edit, extension, and reduction events in `G(Fin n, p)` is at least
`1 - 1 / n ^ θ`. -/
theorem min_eulerian_events_prob_ge {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - 1 / (n : ℝ) ^ θ ≤
        min ((G(Fin n, p)).real (eulerianEditOnlyEvent (Fin n) η))
          (min ((G(Fin n, p)).real (eulerianExtEvent (Fin n) η))
            ((G(Fin n, p)).real (eulerianRedEvent (Fin n) η))) := by
  have hθ₁ : 0 < θ + 1 := by linarith
  obtain ⟨n₁, hn₁⟩ := eulerianEditOnlyEvent_prob_ge hη hθ₁
  obtain ⟨n₂, hn₂⟩ := eulerianExtEvent_prob_ge hη hθ₁
  obtain ⟨n₃, hn₃⟩ := eulerianRedEvent_prob_ge hη hθ₁
  refine ⟨max 4 (max n₁ (max n₂ n₃)), fun n hn p hp_lo hp_hi ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn₁' : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂' : n₂ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn₃' : n₃ ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn4_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have h4_le : 4 / (n : ℝ) ^ (θ + 1) ≤ 1 / (n : ℝ) ^ θ := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hθ_pos : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hn_pos θ
    calc
      4 / ((n : ℝ) ^ θ * (n : ℝ)) ≤ (n : ℝ) / ((n : ℝ) ^ θ * (n : ℝ)) :=
        div_le_div_of_nonneg_right hn4_real (by positivity)
      _ = 1 / (n : ℝ) ^ θ := by field_simp [hn_pos.ne', hθ_pos.ne']
  have h3_le : 3 / (n : ℝ) ^ (θ + 1) ≤ 1 / (n : ℝ) ^ θ :=
    (div_le_div_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos hn_pos _).le).trans h4_le
  have h1 := (by linarith [hn₁ hn₁' p hp_lo hp_hi] :
    1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (eulerianEditOnlyEvent (Fin n) η))
  have h2 := (by linarith [hn₂ hn₂' p hp_lo hp_hi] :
    1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (eulerianExtEvent (Fin n) η))
  have h3 := (by linarith [hn₃ hn₃' p hp_lo hp_hi] :
    1 - 1 / (n : ℝ) ^ θ ≤ (G(Fin n, p)).real (eulerianRedEvent (Fin n) η))
  exact le_min h1 (le_min h2 h3)

end IndividualAndMinimumBounds

/-! ### 4. Main deviation theorem and equivalence forms -/

section MainTheorem

/-- For every `η > 0` and `r > 0`, there exists `n₀ ≥ 1` such that for all `n ≥ n₀` and every edge
probability `p : unitInterval` satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`, all three
Eulerian numbers (`eulerianEditNum`, `eulerianExtNum`, and `eulerianRedNum`) of `G(Fin n, p)`
simultaneously lie in `[n / 4 - n^(1/2 + η), n / 4 + n^(1/2 + η)]` with probability at least
`1 - 1 / n ^ r`. -/
theorem eulerianEditEvent_prob_ge {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - 1 / (n : ℝ) ^ r ≤ (G(Fin n, p)).real (eulerianEditEvent (Fin n) η) := by
  obtain ⟨n₁, hn₁⟩ := min_eulerian_events_prob_ge hη (by linarith : 0 < r + 1)
  refine ⟨max 3 n₁, by omega, fun n hn p hp_lo hp_hi ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn₁' : n₁ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hmin := hn₁ hn₁' p hp_lo hp_hi
  have h1 : 1 - 1 / (n : ℝ) ^ (r + 1) ≤ (G(Fin n, p)).real (eulerianEditOnlyEvent (Fin n) η) :=
    hmin.trans (min_le_left _ _)
  have h2 : 1 - 1 / (n : ℝ) ^ (r + 1) ≤ (G(Fin n, p)).real (eulerianExtEvent (Fin n) η) :=
    hmin.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : 1 - 1 / (n : ℝ) ^ (r + 1) ≤ (G(Fin n, p)).real (eulerianRedEvent (Fin n) η) :=
    hmin.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hinter := probReal_inter₃_ge (D := eulerianEditEvent (Fin n) η)
    (fun H ⟨⟨h1, h2⟩, h3⟩ ↦ (mem_eulerianEditEvent_iff).mpr ⟨h1, h2, h3⟩) h1 h2 h3
  have h3_le : 3 * (1 / (n : ℝ) ^ (r + 1)) ≤ 1 / (n : ℝ) ^ r := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hr_pos : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn_pos r
    calc
      3 * (1 / ((n : ℝ) ^ r * (n : ℝ))) ≤ (n : ℝ) * (1 / ((n : ℝ) ^ r * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hn3_real (by positivity)
      _ = 1 / (n : ℝ) ^ r := by field_simp [hn_pos.ne', hr_pos.ne']
  linarith

private lemma comap_edge_graph {V W : Type*} (e : W ≃ V) (u v : V) :
    (SimpleGraph.edge u v).comap e = SimpleGraph.edge (e.symm u) (e.symm v) := by
  ext x y
  simp only [comap_adj, edge_adj, ne_eq, ← e.eq_symm_apply, e.injective.ne_iff]

private lemma comap_symmDiff {V W : Type*} (e : W ≃ V) (G H : SimpleGraph V) :
    (G ∆ H).comap e = G.comap e ∆ H.comap e := by
  ext x y
  simp [symmDiff_def]

private lemma comap_le_iff {V W : Type*} (e : W ≃ V) {G H : SimpleGraph V} :
    G.comap e ≤ H.comap e ↔ G ≤ H := by
  refine ⟨fun h u v huv ↦ ?_, fun h x y hxy ↦ h hxy⟩
  have h' : (G.comap e).Adj (e.symm u) (e.symm v) := by simpa [comap_adj] using huv
  simpa [comap_adj] using h h'

private lemma comap_edgeSet_eq {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) :
    (G.comap e).edgeSet = Sym2.map e.symm '' G.edgeSet := by
  ext s
  induction s using Sym2.ind with | _ x y =>
  simp only [mem_edgeSet, comap_adj, Set.mem_image]
  refine ⟨fun h ↦ ⟨s(e x, e y), h, by simp⟩, ?_⟩
  rintro ⟨a, ha, ha_eq⟩
  induction a using Sym2.ind with | _ u v =>
  rw [Sym2.map_mk, Sym2.eq_iff] at ha_eq
  rcases ha_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, e.apply_symm_apply, e.apply_symm_apply]
    exact ha
  · rw [← h1, ← h2, e.apply_symm_apply, e.apply_symm_apply]
    exact ha.symm

private lemma comap_sdiff_edgeSet {V W : Type*} (e : W ≃ V) (G H : SimpleGraph V) :
    (H.comap e).edgeSet \ (G.comap e).edgeSet =
      Sym2.map e.symm '' (H.edgeSet \ G.edgeSet) := by
  rw [comap_edgeSet_eq e H, comap_edgeSet_eq e G]
  exact (Set.image_sdiff (Sym2.map.injective e.symm.injective) _ _).symm

private lemma comap_isKEditGraph_iff {V W : Type*} (e : W ≃ V) {G H : SimpleGraph V} {k : ℕ} :
    IsKEditGraph (G.comap e) k (H.comap e) ↔ IsKEditGraph G k H := by
  have h1 :
      ∀ {A B : SimpleGraph V}, IsOneEditGraph (A.comap e) (B.comap e) ↔ IsOneEditGraph A B := by
    intro A B
    rw [isOneEditGraph_iff, isOneEditGraph_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, hxy, heq⟩
      refine ⟨e x, e y, e.injective.ne hxy, ?_⟩
      have heq' : (B.comap e).comap e.symm = (A.comap e ∆ SimpleGraph.edge x y).comap e.symm :=
        congrArg (SimpleGraph.comap e.symm) heq
      rw [comap_symmDiff, comap_edge_graph] at heq'
      have hcancel : ∀ F : SimpleGraph V, (F.comap e).comap e.symm = F := fun F ↦ by
        ext a b; simp
      simpa [hcancel] using heq'
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨e.symm u, e.symm v, e.symm.injective.ne huv,
        by rw [comap_symmDiff, comap_edge_graph]⟩
  induction k generalizing H with
  | zero =>
    rw [isKEditGraph_zero, isKEditGraph_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg (SimpleGraph.comap e) h⟩
    have h' := congrArg (SimpleGraph.comap e.symm) h
    ext u v
    simpa [comap_adj] using congrArg (fun F : SimpleGraph V ↦ F.Adj u v) h'
  | succ k ih =>
    rw [isKEditGraph_succ, isKEditGraph_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨G', hG', h1'⟩
      let G₀ : SimpleGraph V := G'.comap e.symm
      have hG'_eq : G' = G₀.comap e := by ext x y; simp [G₀]
      rw [hG'_eq] at hG' h1'
      exact ⟨G₀, ih.mp hG', h1.mp h1'⟩
    · rintro ⟨G₀, hG₀, h1'⟩
      exact ⟨G₀.comap e, ih.mpr hG₀, h1.mpr h1'⟩

private lemma comap_isEulerianGraph_iff {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) :
    IsEulerianGraph (G.comap e) ↔ IsEulerianGraph G :=
  iso_isEulerianGraph_iff ⟨e, Iff.rfl⟩

private lemma comap_eulerianEditEvent_mem_iff {V W : Type*} [Fintype V] [Fintype W] (e : W ≃ V)
    (G : SimpleGraph V) (η : ℝ) :
    G.comap e ∈ eulerianEditEvent W η ↔ G ∈ eulerianEditEvent V η := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e
  have hed : IsEulerianEditable (G.comap e) ↔ IsEulerianEditable G := by
    constructor
    · rintro ⟨k, H', hk, hH'⟩
      let H : SimpleGraph V := H'.comap e.symm
      have hH'_eq : H' = H.comap e := by ext x y; simp [H]
      rw [hH'_eq] at hk hH'
      exact ⟨k, H, (comap_isKEditGraph_iff e).mp hk, (comap_isEulerianGraph_iff e H).mp hH'⟩
    · rintro ⟨k, H, hk, hH⟩
      exact ⟨k, H.comap e, (comap_isKEditGraph_iff e).mpr hk,
        (comap_isEulerianGraph_iff e H).mpr hH⟩
  have hext : IsEulerianExtendable (G.comap e) ↔ IsEulerianExtendable G := by
    constructor
    · rintro ⟨H', hle, hfin, hH'⟩
      let H : SimpleGraph V := H'.comap e.symm
      have hH'_eq : H' = H.comap e := by ext x y; simp [H]
      rw [hH'_eq] at hle hfin hH'
      exact ⟨H, (comap_le_iff e).mp hle, Set.toFinite _, (comap_isEulerianGraph_iff e H).mp hH'⟩
    · rintro ⟨H, hle, hfin, hH⟩
      exact ⟨H.comap e, (comap_le_iff e).mpr hle, Set.toFinite _,
        (comap_isEulerianGraph_iff e H).mpr hH⟩
  have hred : IsEulerianReducible (G.comap e) ↔ IsEulerianReducible G := by
    constructor
    · rintro ⟨H', hle, hne, hfin, hH'⟩
      let H : SimpleGraph V := H'.comap e.symm
      have hH'_eq : H' = H.comap e := by ext x y; simp [H]
      rw [hH'_eq] at hle hne hfin hH'
      refine ⟨H, (comap_le_iff e).mp hle, ?_, Set.toFinite _,
        (comap_isEulerianGraph_iff e H).mp hH'⟩
      rw [comap_edgeSet_eq] at hne
      exact hne.of_image
    · rintro ⟨H, hle, hne, hfin, hH⟩
      refine ⟨H.comap e, (comap_le_iff e).mpr hle, ?_, Set.toFinite _,
        (comap_isEulerianGraph_iff e H).mpr hH⟩
      rw [comap_edgeSet_eq]
      exact hne.image _
  have hedit_num : IsEulerianEditable G → eulerianEditNum (G.comap e) = eulerianEditNum G := by
    intro hG
    refine le_antisymm ?_ ?_
    · obtain ⟨H, hk, hH⟩ := eulerianEditNum_spec hG
      exact eulerianEditNum_le ((comap_isKEditGraph_iff e).mpr hk)
        ((comap_isEulerianGraph_iff e H).mpr hH)
    · obtain ⟨H', hk, hH'⟩ := eulerianEditNum_spec (hed.mpr hG)
      let H : SimpleGraph V := H'.comap e.symm
      have hH'_eq : H' = H.comap e := by ext x y; simp [H]
      rw [hH'_eq] at hk hH'
      exact eulerianEditNum_le ((comap_isKEditGraph_iff e).mp hk)
        ((comap_isEulerianGraph_iff e H).mp hH')
  have hext_num : IsEulerianExtendable G → eulerianExtNum (G.comap e) = eulerianExtNum G := by
    intro hG
    refine le_antisymm ?_ ?_
    · obtain ⟨H, hle, _, hcard, hH⟩ := eulerianExtNum_spec hG
      have hnc : ((H.comap e).edgeSet \ (G.comap e).edgeSet).ncard =
          (H.edgeSet \ G.edgeSet).ncard := by
        rw [comap_sdiff_edgeSet]
        exact Set.ncard_image_of_injective _ (Sym2.map.injective e.symm.injective)
      rw [← hcard, ← hnc]
      exact eulerianExtNum_le ((comap_le_iff e).mpr hle) (Set.toFinite _)
        ((comap_isEulerianGraph_iff e H).mpr hH)
    · obtain ⟨H', hle, _, hcard, hH'⟩ := eulerianExtNum_spec (hext.mpr hG)
      let H : SimpleGraph V := H'.comap e.symm
      have hH'_eq : H' = H.comap e := by ext x y; simp [H]
      rw [hH'_eq] at hle hcard hH'
      have hnc : ((H.comap e).edgeSet \ (G.comap e).edgeSet).ncard =
          (H.edgeSet \ G.edgeSet).ncard := by
        rw [comap_sdiff_edgeSet]
        exact Set.ncard_image_of_injective _ (Sym2.map.injective e.symm.injective)
      rw [← hcard, hnc]
      exact eulerianExtNum_le ((comap_le_iff e).mp hle) (Set.toFinite _)
        ((comap_isEulerianGraph_iff e H).mp hH')
  have hred_num : IsEulerianReducible G → eulerianRedNum (G.comap e) = eulerianRedNum G := by
    intro hG
    refine le_antisymm ?_ ?_
    · obtain ⟨H, hle, hne, _, hcard, hH⟩ := eulerianRedNum_spec hG
      have hnc : ((G.comap e).edgeSet \ (H.comap e).edgeSet).ncard =
          (G.edgeSet \ H.edgeSet).ncard := by
        rw [comap_sdiff_edgeSet]
        exact Set.ncard_image_of_injective _ (Sym2.map.injective e.symm.injective)
      rw [← hcard, ← hnc]
      refine eulerianRedNum_le ((comap_le_iff e).mpr hle) ?_ (Set.toFinite _)
        ((comap_isEulerianGraph_iff e H).mpr hH)
      rw [comap_edgeSet_eq]
      exact hne.image _
    · obtain ⟨H', hle, hne, _, hcard, hH'⟩ := eulerianRedNum_spec (hred.mpr hG)
      let H : SimpleGraph V := H'.comap e.symm
      have hH'_eq : H' = H.comap e := by ext x y; simp [H]
      rw [hH'_eq] at hle hne hcard hH'
      have hnc : ((G.comap e).edgeSet \ (H.comap e).edgeSet).ncard =
          (G.edgeSet \ H.edgeSet).ncard := by
        rw [comap_sdiff_edgeSet]
        exact Set.ncard_image_of_injective _ (Sym2.map.injective e.symm.injective)
      rw [← hcard, hnc]
      refine eulerianRedNum_le ((comap_le_iff e).mp hle) ?_ (Set.toFinite _)
        ((comap_isEulerianGraph_iff e H).mp hH')
      rw [comap_edgeSet_eq] at hne
      exact hne.of_image
  have hedit_ev : G.comap e ∈ eulerianEditOnlyEvent W η ↔ G ∈ eulerianEditOnlyEvent V η := by
    rw [mem_eulerianEditOnlyEvent_iff, mem_eulerianEditOnlyEvent_iff, hcard]
    refine ⟨fun ⟨hG, hb⟩ ↦ ⟨hed.mp hG, ?_⟩, fun ⟨hG, hb⟩ ↦ ⟨hed.mpr hG, ?_⟩⟩
    · rwa [← hedit_num (hed.mp hG)]
    · rwa [hedit_num hG]
  have hext_ev : G.comap e ∈ eulerianExtEvent W η ↔ G ∈ eulerianExtEvent V η := by
    rw [mem_eulerianExtEvent_iff, mem_eulerianExtEvent_iff, hcard]
    refine ⟨fun ⟨hG, hb⟩ ↦ ⟨hext.mp hG, ?_⟩, fun ⟨hG, hb⟩ ↦ ⟨hext.mpr hG, ?_⟩⟩
    · rwa [← hext_num (hext.mp hG)]
    · rwa [hext_num hG]
  have hred_ev : G.comap e ∈ eulerianRedEvent W η ↔ G ∈ eulerianRedEvent V η := by
    rw [mem_eulerianRedEvent_iff, mem_eulerianRedEvent_iff, hcard]
    refine ⟨fun ⟨hG, hb⟩ ↦ ⟨hred.mp hG, ?_⟩, fun ⟨hG, hb⟩ ↦ ⟨hred.mpr hG, ?_⟩⟩
    · rwa [← hred_num (hred.mp hG)]
    · rwa [hred_num hG]
  rw [mem_eulerianEditEvent_iff, mem_eulerianEditEvent_iff]
  exact and_congr hedit_ev (and_congr hext_ev hred_ev)

/-- General finite-vertex form of the main Eulerian edit deviation theorem: for every `η > 0` and
`r > 0`, there exists `n₀ ≥ 1` such that for every finite vertex type `V` with `n₀ ≤ Fintype.card V`
and every `p : unitInterval` satisfying `(log |V|)^2 / √|V| ≤ p ≤ 1 - (log |V|)^2 / √|V|`,
`G(V, p)` lies in `eulerianEditEvent V η` with probability at least `1 - 1 / |V| ^ r`. -/
theorem eulerianEditEvent_prob_ge_of_fintype {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {V : Type*} [Fintype V], n₀ ≤ Fintype.card V → ∀ (p : unitInterval),
      (Real.log (Fintype.card V : ℝ)) ^ 2 / Real.sqrt (Fintype.card V : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (Fintype.card V : ℝ)) ^ 2 / Real.sqrt (Fintype.card V : ℝ) →
      1 - 1 / (Fintype.card V : ℝ) ^ r ≤ (G(V, p)).real (eulerianEditEvent V η) := by
  obtain ⟨n₀, hn₀, hmain⟩ := eulerianEditEvent_prob_ge hη hr
  refine ⟨n₀, hn₀, fun {V} _ hcard p hp_lo hp_hi ↦ ?_⟩
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hmp : MeasurePreserving (SimpleGraph.comap e) G(V, p) G(Fin (Fintype.card V), p) :=
    measurePreserving_comap_binomialRandom e p
  have hpre : SimpleGraph.comap e ⁻¹' eulerianEditEvent (Fin (Fintype.card V)) η =
      eulerianEditEvent V η := by
    ext G
    exact comap_eulerianEditEvent_mem_iff e G η
  have hmeas_eq :
      (G(V, p)).real (eulerianEditEvent V η) =
        (G(Fin (Fintype.card V), p)).real (eulerianEditEvent (Fin (Fintype.card V)) η) := by
    rw [← hpre, ← map_measureReal_apply (measurable_comap e) (Set.toFinite _).measurableSet,
      hmp.map_eq]
  rw [hmeas_eq]
  exact hmain hcard p hp_lo hp_hi

/-- Explicit probability-space i.i.d. `{0, 1}` Bernoulli(`p`) form of the main Eulerian edit
deviation theorem: for every `η > 0` and `r > 0`, there exists `n₀ ≥ 1` such that for all `n ≥ n₀`,
any probability space `(Ω, ℙ)`, any `p` satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`,
and any i.i.d. `{0, 1}` Bernoulli(`p`) edge-indicator family `X : offDiagEdge (Fin n) → Ω → ℝ`,
the random graph `fromEdgeIndicators X` lies in `eulerianEditEvent (Fin n) η` with `ℙ`-probability
at least `1 - 1 / n ^ r`. -/
theorem eulerianEditEvent_prob_ge_of_iid_bernoulli {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure ℙ]
        {p : ℝ} (hp₁ : (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ p)
        (hp₂ : p ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ))
        {X : offDiagEdge (Fin n) → Ω → ℝ},
        IsIIDBernoulliEdgeFamily ℙ
          ⟨p, le_trans (by positivity) hp₁,
            le_trans hp₂ (sub_le_self 1 (by positivity))⟩ X →
        1 - 1 / (n : ℝ) ^ r ≤
          ℙ.real {ω : Ω | fromEdgeIndicators X ω ∈ eulerianEditEvent (Fin n) η} := by
  obtain ⟨n₀, hn₀, hmain⟩ := eulerianEditEvent_prob_ge hη hr
  refine ⟨n₀, hn₀, fun n hn {Ω} _ ℙ _ {p} hp₁ hp₂ {X} hX ↦ ?_⟩
  let pI : unitInterval :=
    ⟨p, le_trans (by positivity) hp₁, le_trans hp₂ (sub_le_self 1 (by positivity))⟩
  have hmap : ℙ.map (fromEdgeIndicators X) = G(Fin n, pI) :=
    map_fromEdgeIndicators_eq_binomialRandom hX
  have hmeas_fn : Measurable (fromEdgeIndicators X) := measurable_fromEdgeIndicators hX.1
  have hpre : {ω : Ω | fromEdgeIndicators X ω ∈ eulerianEditEvent (Fin n) η} =
      fromEdgeIndicators X ⁻¹' eulerianEditEvent (Fin n) η := rfl
  rw [hpre, ← map_measureReal_apply hmeas_fn (Set.toFinite _).measurableSet, hmap]
  exact hmain hn pI hp₁ hp₂

private lemma edgeEdit_subset_edgeEditOnly {n : ℕ} {η : ℝ} (hn3 : 3 ≤ n)
    (hsqrt_log_nn : 0 ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    (hgrowth : (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 + η)) :
    connectedEvent (Fin n) ∩ commonNeighborEvent (Fin n) ∩ oddDegreeEvent (Fin n) (η / 2) ⊆
      edgeEulerianEditOnlyEvent (Fin n) η := by
  intro H ⟨⟨hHcon, hHgood⟩, hHodd⟩
  rw [mem_connectedEvent_iff] at hHcon
  obtain ⟨hed, heq⟩ :=
    edgeEulerianEditNum_eq_half_oddDegreeCount (by simpa using hn3) hHcon hHgood
  exact (mem_edgeEulerianEditOnlyEvent_iff).mpr
    ⟨hed, bounds_centered_of_oddDegree (val := edgeEulerianEditNum H) (cliq := 0)
      hHodd hsqrt_log_nn hgrowth (le_of_eq heq.symm) (by omega)
      (by simpa using hsqrt_log_nn)⟩

private lemma edgeExt_subset_edgeExtEvent {n : ℕ} {η : ℝ} (hn3 : 3 ≤ n)
    (hsqrt_log_nn : 0 ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    (hgrowth : (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 + η)) :
    connectedEvent (Fin n) ∩ (Compl.compl ⁻¹' commonNeighborEvent (Fin n)) ∩
        cliqueBoundEvent (Fin n) ∩ oddDegreeEvent (Fin n) (η / 2) ⊆
      edgeEulerianExtEvent (Fin n) η := by
  intro H ⟨⟨⟨hHcon, hHgoodc⟩, hHcliq⟩, hHodd⟩
  rw [mem_connectedEvent_iff] at hHcon
  rw [Set.mem_preimage] at hHgoodc
  rw [mem_cliqueBoundEvent_iff, Fintype.card_fin] at hHcliq
  obtain ⟨hext, hlo, hhi⟩ :=
    edgeEulerianExtNum_bounds_of_events (by simpa using hn3) hHcon hHgoodc
  exact (mem_edgeEulerianExtEvent_iff).mpr
    ⟨hext, bounds_centered_of_oddDegree hHodd hsqrt_log_nn hgrowth hlo hhi hHcliq⟩

private lemma edgeRed_subset_edgeRedEvent {n : ℕ} {η : ℝ} (hn3 : 3 ≤ n)
    (hsqrt_log_nn : 0 ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    (hgrowth : (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 + η)) :
    connectedEvent (Fin n) ∩ twoCommonNeighborsEvent (Fin n) ∩
        (Compl.compl ⁻¹' cliqueBoundEvent (Fin n)) ∩ oddDegreeEvent (Fin n) (η / 2) ⊆
      edgeEulerianRedEvent (Fin n) η := by
  intro H ⟨⟨⟨hHcon, hHgood2⟩, hHcliqc⟩, hHodd⟩
  rw [mem_connectedEvent_iff] at hHcon
  rw [Set.mem_preimage, mem_cliqueBoundEvent_iff, Fintype.card_fin] at hHcliqc
  obtain ⟨hred, hlo, hhi⟩ :=
    edgeEulerianRedNum_bounds_of_events (by simpa using hn3) hHcon hHgood2
  exact (mem_edgeEulerianRedEvent_iff).mpr
    ⟨hred, bounds_centered_of_oddDegree hHodd hsqrt_log_nn hgrowth hlo hhi hHcliqc⟩

/-- Edge-circuit companion to `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge`: for every
`η > 0` and `r > 0`, there exists `n₀ ≥ 1` such that for all `n ≥ n₀` and every `p : unitInterval`
satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`, the edge-Eulerian edit, extension, and
reduction numbers of `G(Fin n, p)` all lie in `[n / 4 - n^(1/2 + η), n / 4 + n^(1/2 + η)]` with
probability at least `1 - 1 / n ^ r`. -/
theorem edgeEulerianEditEvent_prob_ge {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - 1 / (n : ℝ) ^ r ≤ (G(Fin n, p)).real (edgeEulerianEditEvent (Fin n) η) := by
  have hr₁ : 0 < r + 1 := by linarith
  obtain ⟨n₀, hn₀3, hstruct⟩ := structural_events_inv_pow_ge (by positivity : 0 < η / 2) hr₁
  refine ⟨max 11 n₀, by omega, fun n hn p hp_lo hp_hi ↦ ?_⟩
  have hn11 : 11 ≤ n := (le_max_left _ _).trans hn
  have hn₀' : n₀ ≤ n := (le_max_right _ _).trans hn
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn11_real : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
  obtain ⟨hsqrt_log_nn, hgrowth, hprob⟩ := hstruct hn₀'
  obtain ⟨hcon, hodd, hcomm, hcommc, h2cn, hcliq, hcliqc⟩ := hprob p hp_lo hp_hi
  have hgrowth' :
      (n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / 2 + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 + η) := by
    simpa [show 2 * (η / 2) = η by ring] using hgrowth
  have hp1 := probReal_inter₃_ge
    (edgeEdit_subset_edgeEditOnly hn3 hsqrt_log_nn hgrowth') hcon hcomm hodd
  have hp2 := probReal_inter₄_ge
    (edgeExt_subset_edgeExtEvent hn3 hsqrt_log_nn hgrowth') hcon hcommc hcliq hodd
  have hp3 := probReal_inter₄_ge
    (edgeRed_subset_edgeRedEvent hn3 hsqrt_log_nn hgrowth') hcon h2cn hcliqc hodd
  have hsub_compl :
      (edgeEulerianEditEvent (Fin n) η)ᶜ ⊆
        ((edgeEulerianEditOnlyEvent (Fin n) η)ᶜ ∪ (edgeEulerianExtEvent (Fin n) η)ᶜ) ∪
          (edgeEulerianRedEvent (Fin n) η)ᶜ := by
    rw [← Set.compl_inter, ← Set.compl_inter]
    exact Set.compl_subset_compl.mpr
      fun H ⟨⟨h1, h2⟩, h3⟩ ↦ (mem_edgeEulerianEditEvent_iff).mpr ⟨h1, h2, h3⟩
  have hm := measureReal_mono hsub_compl (μ := G(Fin n, p)) (measure_ne_top _ _)
  have hu1 := measureReal_union_le (μ := G(Fin n, p))
    ((edgeEulerianEditOnlyEvent (Fin n) η)ᶜ ∪ (edgeEulerianExtEvent (Fin n) η)ᶜ)
    (edgeEulerianRedEvent (Fin n) η)ᶜ
  have hu2 := measureReal_union_le (μ := G(Fin n, p))
    (edgeEulerianEditOnlyEvent (Fin n) η)ᶜ (edgeEulerianExtEvent (Fin n) η)ᶜ
  have hc1 := compl_probReal_le_of_ge hp1
  have hc2 := compl_probReal_le_of_ge hp2
  have hc3 := compl_probReal_le_of_ge hp3
  have h11_le : 11 * (1 / (n : ℝ) ^ (r + 1)) ≤ 1 / (n : ℝ) ^ r := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hr_pos : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn_pos r
    calc
      11 * (1 / ((n : ℝ) ^ r * (n : ℝ))) ≤ (n : ℝ) * (1 / ((n : ℝ) ^ r * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hn11_real (by positivity)
      _ = 1 / (n : ℝ) ^ r := by field_simp [hn_pos.ne', hr_pos.ne']
  exact probReal_ge_one_sub_of_compl_le (by linarith)

/-- Under the standing edge-probability lower bound `(log n)^2 / √n ≤ p`, for all sufficiently
large `n` the expected number of edges `n.choose 2 * p` in `G(Fin n, p)` is at least
`n^(3/2) * log n` and the edge count `H.edgeSet.ncard` in `G(Fin n, p)` is at least `n^(3/2)`
with probability at least `1 - 1 / n ^ r`. -/
theorem edgeCount_ge_rpow_three_halves_prob_ge {r : ℝ} (hr : 0 < r) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      (n : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) * (p : ℝ) ∧
      1 - 1 / (n : ℝ) ^ r ≤
        (G(Fin n, p)).real
          {H : SimpleGraph (Fin n) | (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (H.edgeSet.ncard : ℝ)} := by
  have hev_log : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.log (n : ℝ) := eventually_log_ge 4
  have hev_rpow : ∀ᶠ n : ℕ in atTop, 16 * r ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 * r)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hev_log.and hev_rpow)
  refine ⟨max 16 n₁, by omega, fun n hn p hp_lo _ ↦ ?_⟩
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨hlog_ge4, hn16r⟩ := hn₁ n ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hchoose : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    have hm := mul_le_mul_of_nonneg_left hn1_ge hn_pos.le
    linarith
  have hsqrt_sq : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
    norm_num
  have hexp_ge_mean :
      (n : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) ≤ (n.choose 2 : ℝ) * (p : ℝ) := by
    calc
      (n : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ)
          = ((n : ℝ) ^ 2 / 4) * (4 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
            rw [hsqrt_sq]
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            field_simp [hsqrt_pos.ne']
            linarith [hsq]
      _ ≤ ((n : ℝ) ^ 2 / 4) * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
            nlinarith
      _ ≤ (n.choose 2 : ℝ) * (p : ℝ) := mul_le_mul hchoose hp_lo (by positivity) (by positivity)
  refine ⟨hexp_ge_mean, ?_⟩
  let N : ℕ := n.choose 2
  have hlaw : ProbabilityTheory.HasLaw (fun H : SimpleGraph (Fin n) ↦ H.edgeSet.ncard)
      (ProbabilityTheory.binomial N p) G(Fin n, p) := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    apply Measure.ext_of_measureReal_singleton
    intro m
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton m),
      ProbabilityTheory.binomial_real_singleton]
    have hpre : (fun H : SimpleGraph (Fin n) ↦ H.edgeSet.ncard) ⁻¹' {m} =
        {H : SimpleGraph (Fin n) | H.edgeSet.ncard = m} := rfl
    rw [hpre, SimpleGraph.binomialRandom_real_edgeSet_ncard_eq p m, Fintype.card_fin]
    split_ifs with hm
    · rfl
    · have h0 : N.choose m = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)
      simp [N, h0]
  have hmean_ge : (n : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) ≤ (p : ℝ) * (N : ℝ) := by
    simpa [mul_comm, N] using hexp_ge_mean
  have hmean_ge2 : 2 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (p : ℝ) * (N : ℝ) := by
    have h2_le := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ Real.log (n : ℝ))
      (by positivity : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2))
    linarith
  have hchernoff :=
    ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
      hlaw (δ := (1 : ℝ) / 2) (by norm_num)
  have hsub_compl :
      ({H : SimpleGraph (Fin n) | (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (H.edgeSet.ncard : ℝ)} :
          Set (SimpleGraph (Fin n)))ᶜ ⊆
        {H : SimpleGraph (Fin n) |
          (H.edgeSet.ncard : ℝ) ≤ (1 - (1 : ℝ) / 2) * ((p : ℝ) * (N : ℝ))} := by
    intro H hH
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hH
    rw [Set.mem_ofPred_eq]
    linarith
  have hcompl_le :
      (G(Fin n, p)).real
          ({H : SimpleGraph (Fin n) | (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (H.edgeSet.ncard : ℝ)}ᶜ) ≤
        Real.exp (-((p : ℝ) * (N : ℝ)) * ((1 : ℝ) / 2) ^ 2 / 2) :=
    (measureReal_mono hsub_compl (measure_ne_top _ _)).trans hchernoff
  have hrpow_log : r * Real.log (n : ℝ) ≤ (p : ℝ) * (N : ℝ) * ((1 : ℝ) / 2) ^ 2 / 2 := by
    have hsqrt_ge4 : 4 ≤ Real.sqrt (n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith
    have h1 : 16 * r ≤ (n : ℝ) * Real.sqrt (n : ℝ) / 4 := by
      have : (n : ℝ) * 4 ≤ (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_ge4 hn_pos.le
      linarith
    have h3 : r * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) / 64 := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h1 hlog_nn
      rw [hsqrt_sq]
      linarith
    linarith
  have hexp_le_inv :
      Real.exp (-((p : ℝ) * (N : ℝ)) * ((1 : ℝ) / 2) ^ 2 / 2) ≤ 1 / (n : ℝ) ^ r := by
    calc
      Real.exp (-((p : ℝ) * (N : ℝ)) * ((1 : ℝ) / 2) ^ 2 / 2)
          ≤ Real.exp (-(r * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (n : ℝ) * r))⁻¹ := by rw [Real.exp_neg]; congr 2; ring
      _ = ((n : ℝ) ^ r)⁻¹ := by rw [← Real.rpow_def_of_pos hn_pos]
      _ = 1 / (n : ℝ) ^ r := (one_div _).symm
  have hcomp_prob := probReal_compl_eq_one_sub (μ := G(Fin n, p))
    (Set.toFinite
      {H : SimpleGraph (Fin n) | (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (H.edgeSet.ncard : ℝ)}).measurableSet
  linarith [hcompl_le, hexp_le_inv]

end MainTheorem

/-! ### 5. Concrete intended-domain non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity witness for the main deviation theorem: for all sufficiently large `n ≥ 3`
at `p = 1 / 2`, both the weak and strong edge-probability hypotheses hold,
`canonicalEdgeIndicators (Fin n)` is an i.i.d. `{0, 1}` Bernoulli(`1 / 2`) family under
`G(Fin n, 1 / 2)`, `eulerianEditEvent (Fin n) (1 / 4)` has strictly positive probability, and
`eulerianEditEvent (Fin n) (1 / 4)` is nonempty. -/
theorem exists_intended_domain_witness :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      let p : unitInterval := ⟨1 / 2, by norm_num⟩
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ∧
      IsIIDBernoulliEdgeFamily G(Fin n, p) p (canonicalEdgeIndicators (Fin n)) ∧
      0 < (G(Fin n, p)).real (eulerianEditEvent (Fin n) (1 / 4)) ∧
      (eulerianEditEvent (Fin n) (1 / 4)).Nonempty := by
  obtain ⟨n₁, _, hmain⟩ := eulerianEditEvent_prob_ge (η := 1 / 4) (r := 1) (by norm_num) one_pos
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp
    (eventually_rpow_ge (a := (1 : ℝ) / 4) (by norm_num) 128)
  refine ⟨max 3 (max n₁ n₂), by omega, fun n hn ↦ ?_⟩
  intro p
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn₁' : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂' : n₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hrpow128 : 128 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := hn₂ n hn₂'
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlog : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have h := Real.log_natCast_le_rpow_div n (ε := (1 : ℝ) / 8) (by norm_num)
    linarith
  have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 64 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      (Real.log (n : ℝ)) ^ 2 ≤ (8 * (n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog 2
      _ = 64 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by ring
      _ = 64 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hn_pos.le]
        norm_num
  have hsqrt_le : (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) := by
    have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
      norm_num
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hq_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
    calc
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)
          ≤ (64 * (n : ℝ) ^ ((1 : ℝ) / 4)) /
              ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
            rw [← hsqrt_eq]
            exact div_le_div_of_nonneg_right hlog_sq hsqrt_pos.le
      _ = 64 / (n : ℝ) ^ ((1 : ℝ) / 4) := by field_simp [hq_pos.ne']
      _ ≤ 64 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrpow128
      _ = (p : ℝ) := by simp [p]; norm_num
  have hsqrt_hi : (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) := by
    have hp_val : (p : ℝ) = 1 / 2 := rfl
    linarith
  have hweak_lo : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (p : ℝ) :=
    (log_sq_div_le_log_sq_div_sqrt hn1).trans hsqrt_le
  have hweak_hi : (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
    have hp_val : (p : ℝ) = 1 / 2 := rfl
    linarith
  have hiid : IsIIDBernoulliEdgeFamily G(Fin n, p) p (canonicalEdgeIndicators (Fin n)) :=
    isIIDBernoulliEdgeFamily_binomialRandom (Fin n) p
  have hprob_ge :
      1 - 1 / (n : ℝ) ^ (1 : ℝ) ≤ (G(Fin n, p)).real (eulerianEditEvent (Fin n) (1 / 4)) :=
    hmain hn₁' p hsqrt_le hsqrt_hi
  have hinv_le : 1 / (n : ℝ) ^ (1 : ℝ) ≤ 1 / 3 := by
    rw [Real.rpow_one]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hn3)
  have hprob_pos : 0 < (G(Fin n, p)).real (eulerianEditEvent (Fin n) (1 / 4)) := by linarith
  have hne : (eulerianEditEvent (Fin n) (1 / 4)).Nonempty :=
    nonempty_of_measureReal_ne_zero hprob_pos.ne'
  exact ⟨hweak_lo, hweak_hi, hsqrt_le, hsqrt_hi, hiid, hprob_pos, hne⟩

end NonVacuity

end Papers.arxiv_2103_00770
