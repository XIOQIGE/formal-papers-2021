module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Strong and Weighted
   Matchings in Inhomogenous Random Graphs", arXiv:2108.07650 (v1),
   https://arxiv.org/abs/2108.07650, DOI: https://doi.org/10.1214/21-ecp408. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2108_07650.Defs
public import Papers.arxiv_2108_07650.AppendixLemmas
public import Papers.arxiv_2108_07650.RandomGraphMoments
public import Papers.arxiv_2108_07650.RandomGraphExploration

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Theorem 2: Strong Matching Number in Inhomogeneous Random Graphs (`arXiv:2108.07650v1`)

Formalizes the lower bound and full two-sided asymptotic theorem (Theorem 2, Eq. (3.4)) of
Section 3 of Ghurumuruhan Ganesan
(*"Strong and Weighted Matchings in Inhomogenous Random Graphs"*, `arXiv:2108.07650v1`):

1. **Theorem 2 (`gnp_str`, eq. `bound_two`) lower bound
   (`randomGraph_strongMatchingNum_lower_bound`)**:
   for any `k : ℕ`, `β < 1`, `0 ≤ δ_low ≤ δ_av`, `γ₀, γ₁ > 0`, and
   `θ_low := 1 - k * (1 - β + δ_av) - 2 * (δ_av - δ_low) > 0`, establishes simultaneous
   stretched-exponential high-probability control over minimum degrees (`deg_G(v) ≥ 2`), total
   edge count (`|E(G)| ≥ (γ₁ / 8) n^{1 + α_low}`), and upper degrees (`deg_G(v) ≤ 2 μ_v`),
   then applies Jensen/Hölder degree-moment bounds on `h_cond` and
   `strongMatching_degreeMoment_lower_bound` to obtain
   `P(ν_k(G) ≥ D₁ * n ^ θ_low) ≥ 1 - D₃ / n ^ θ_low` for all sufficiently large `n`.
2. **Full Theorem 2 (`gnp_str`, eq. `bound_two`) (`randomGraph_strongMatchingNum_bounds`)**:
   combines `randomGraph_strongMatchingNum_lower_bound` and
   `randomGraph_strongMatchingNum_upper_bound` to yield
   `P(D₁ * n ^ θ_low ≤ ν_k(G) ≤ D₂ * n ^ θ_up) ≥ 1 - D₃ / n ^ θ_low` for all large `n`,
   together with `theorem2_parameter_joint_witness` confirming joint satisfiability of all
   hypotheses on the concrete product-Bernoulli Erdős–Rényi model `G(n, n^{-3/4})`.

## Main declarations

- `Papers.arxiv_2108_07650.randomGraph_strongMatchingNum_lower_bound`
- `Papers.arxiv_2108_07650.randomGraph_strongMatchingNum_bounds`
- `Papers.arxiv_2108_07650.theorem2_parameter_joint_witness`

## Source correspondence

Corresponds to `str_match_ecp_fin.tex` (`arXiv:2108.07650v1`):
- Section 3, Theorem 2, Eqs. (3.2), (3.3), and (3.4) (lines 313--327)
- Lower-bound proof (Eqs. (3.5)--(3.16), lines 336--407)

## Formalization notes

In lines 409--416 (variance-reduction step in the proof of Theorem 2), the paper invokes
Theorem 1 on `K_n` to deduce `var(ν_k(G)) ≤ 4 E ν_k(G)` and apply Chebyshev's inequality; see
`Papers/arxiv_2108_07650/Errata.lean` for why that reduction fails for `k ≥ 1`. Here
`randomGraph_strongMatchingNum_lower_bound` proves the full `1 - D₃ / n ^ θ_low` lower bound
directly via upper-tail degree Chernoff concentration and degree moments.
-/

public section

namespace Papers.arxiv_2108_07650

open MeasureTheory ProbabilityTheory Real Set

universe u v

/-! ### 1. Measurability Helper -/

section MeasureHelpers

private lemma nullMeasurableSet_comp_pi_nat {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] {X : ι → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (Q : (ι → ℕ) → Prop) :
    NullMeasurableSet {ω | Q (fun i ↦ X i ω)} P := by
  classical
  let ind : (ι → ℕ) → ℕ := fun x ↦ if Q x then 1 else 0
  have hind : Measurable ind := measurable_pi_nat_fun ind
  have hcomp : AEMeasurable (fun ω ↦ ind (fun i ↦ X i ω)) P :=
    hind.comp_aemeasurable (aemeasurable_pi_iff.mpr hX)
  have heq : {ω | Q (fun i ↦ X i ω)} = (fun ω ↦ ind (fun i ↦ X i ω)) ⁻¹' {1} := by
    ext ω
    simp [ind]
  rw [heq]
  exact hcomp.nullMeasurable (measurableSet_singleton 1)

private lemma four_mul_sum_degree_pow_pos {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) (k : ℕ) :
    0 < 4 * ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hd_pos : 0 < G.degree u₀ := lt_of_lt_of_le (by decide) (hdeg u₀)
  have hterm_pos : 0 < (G.degree u₀ : ℝ) ^ (2 : ℕ) := sq_pos_of_pos (Nat.cast_pos.mpr hd_pos)
  have hsum_v_pos : 0 < ∑ v : V, (G.degree v : ℝ) ^ (2 : ℕ) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ u₀))
      (fun v _ _ ↦ sq_nonneg (G.degree v : ℝ))
    rw [Finset.sum_singleton] at hle
    linarith
  have h2_mem : 2 ∈ Finset.Icc 2 (k + 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hsum_s_pos : 0 < ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s := by
    have hle : ∑ s ∈ ({2} : Finset ℕ), ∑ v : V, (G.degree v : ℝ) ^ s ≤
        ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.singleton_subset_iff.mpr h2_mem)
        (fun s _ _ ↦ Finset.sum_nonneg fun v _ ↦ pow_nonneg (Nat.cast_nonneg _) s)
    rw [Finset.sum_singleton] at hle
    linarith
  positivity

end MeasureHelpers

/-! ### 2. Theorem 2 (`gnp_str`, eq. `bound_two`) Lower Bound -/

section RandomGraphLowerBound

private lemma deterministic_strongMatchingNum_ge
    {V : Type*} [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n : ℕ) (hn2 : 2 ≤ n) (hn_card : Fintype.card V = n)
    {β δ_low δ_av γ₀ γ₁ : ℝ} (hβ1 : β < 1) (hδ_low : 0 ≤ δ_low)
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (h : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (hh_lo : ∀ e, γ₁ * (n : ℝ) ^ δ_low ≤ h e)
    (hh_avg : (Nat.choose n 2 : ℝ)⁻¹ * ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) ≤
      γ₀ * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av))
    (hdeg_ge2 : ∀ v : V, 2 ≤ G.degree v)
    (hedge_ge : (γ₁ / 8) * (n : ℝ) ^ (1 + (1 - β + δ_low)) ≤ (G.edgeSet.ncard : ℝ))
    (hdeg_le : ∀ v : V, (G.degree v : ℝ) ≤
      2 * ∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) :
    ((γ₁ / 8) ^ 2 /
        (4 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 3) * max 1 ((1 / γ₁) ^ k) * γ₀)) *
      (n : ℝ) ^ (1 - (k : ℝ) * (1 - β + δ_av) - 2 * (δ_av - δ_low)) ≤
      (G.strongMatchingNum k : ℝ) := by
  let α_low : ℝ := 1 - β + δ_low
  let α_av : ℝ := 1 - β + δ_av
  let θ_low : ℝ := 1 - (k : ℝ) * α_av - 2 * (δ_av - δ_low)
  let C_h : ℝ := max 1 ((1 / γ₁) ^ k)
  let denomC : ℝ := 4 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 3) * C_h * γ₀
  let D₁ : ℝ := (γ₁ / 8) ^ 2 / denomC
  have hCh_pos : 0 < C_h := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hdenomC_pos : 0 < denomC := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hn_beta_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hh_ge_γ₁ : ∀ e, γ₁ ≤ h e := fun e ↦ by
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ δ_low := Real.one_le_rpow hn1 hδ_low
    calc γ₁ = γ₁ * 1 := (mul_one _).symm
      _ ≤ γ₁ * (n : ℝ) ^ δ_low := mul_le_mul_of_nonneg_left hpow hγ₁.le
      _ ≤ h e := hh_lo e
  have hh_nn : ∀ e, 0 ≤ h e := fun e ↦ hγ₁.le.trans (hh_ge_γ₁ e)
  have hno : G.NoIsolatedEdges := G.noIsolatedEdges_of_forall_two_le_degree hdeg_ge2
  have hE : G.edgeSet.Nonempty := by
    have he_pos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := lt_of_lt_of_le (by positivity) hedge_ge
    have he_nat : 0 < G.edgeSet.ncard := by exact_mod_cast he_pos
    exact Set.nonempty_of_ncard_ne_zero he_nat.ne'
  have hsm_bound := strongMatching_degreeMoment_lower_bound G hE hno k
  have hnum_ge : (γ₁ / 8) ^ 2 * (n : ℝ) ^ (2 * (1 + α_low)) ≤ (G.edgeSet.ncard : ℝ) ^ 2 := by
    calc (γ₁ / 8) ^ 2 * (n : ℝ) ^ (2 * (1 + α_low))
        = ((γ₁ / 8) * (n : ℝ) ^ (1 + α_low)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 + α_low)) 2,
            ← Real.rpow_mul hn_pos.le]
          push_cast
          ring_nf
      _ ≤ (G.edgeSet.ncard : ℝ) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
          exact hedge_ge)
  have hmoment_le : ∀ s ∈ Finset.Icc 2 (k + 2),
      ∑ v : V, (G.degree v : ℝ) ^ s ≤
        (2 : ℝ) ^ (k + 3) * C_h * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hs1 : 1 ≤ s := by omega
    have hs_le : s ≤ k + 2 := hs.2
    have hsum_v : ∑ v : V, (G.degree v : ℝ) ^ s ≤
        (2 : ℝ) ^ s * ∑ v : V, (∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      calc (G.degree v : ℝ) ^ s
          ≤ (2 * ∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) ^ s :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg_le v) s
        _ = (2 : ℝ) ^ s * (∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) ^ s := mul_pow _ _ _
    have hjensen_sum : ∑ v : V, (∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) ^ s ≤
        2 * (n : ℝ) ^ (s - 1) * ∑ e : (⊤ : SimpleGraph V).edgeSet, (h e / (n : ℝ) ^ β) ^ s := by
      have hstep : ∀ v : V, (∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) ^ s ≤
          (n : ℝ) ^ (s - 1) * ∑ e ∈ incidentTopEdges v, (h e / (n : ℝ) ^ β) ^ s := fun v ↦ by
        have hj := sum_pow_le_card_pow_mul_sum_pow (incidentTopEdges v)
          (fun e ↦ h e / (n : ℝ) ^ β) (fun e _ ↦ div_nonneg (hh_nn e) hn_beta_pos.le) hs1
        have hcard_le : ((incidentTopEdges v).card : ℝ) ≤ (n : ℝ) := by
          rw [card_incidentTopEdges v, hn_card]
          exact_mod_cast Nat.sub_le n 1
        exact hj.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le (s - 1))
          (Finset.sum_nonneg fun e _ ↦ pow_nonneg (div_nonneg (hh_nn e) hn_beta_pos.le) s))
      calc ∑ v : V, (∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) ^ s
          ≤ ∑ v : V, (n : ℝ) ^ (s - 1) *
              ∑ e ∈ incidentTopEdges v, (h e / (n : ℝ) ^ β) ^ s :=
            Finset.sum_le_sum fun v _ ↦ hstep v
        _ = (n : ℝ) ^ (s - 1) *
              ∑ v : V, ∑ e ∈ incidentTopEdges v, (h e / (n : ℝ) ^ β) ^ s :=
            (Finset.mul_sum _ _ _).symm
        _ = 2 * (n : ℝ) ^ (s - 1) *
              ∑ e : (⊤ : SimpleGraph V).edgeSet, (h e / (n : ℝ) ^ β) ^ s := by
            rw [sum_incidentTopEdges_eq_twice]; ring
    have he_pow_le : ∀ e : (⊤ : SimpleGraph V).edgeSet,
        h e ^ s ≤ C_h * h e ^ (k + 2) := fun e ↦ by
      have h1 : h e ^ (k + 2) = h e ^ s * h e ^ (k + 2 - s) := by
        rw [← pow_add, Nat.add_sub_of_le hs_le]
      have h2 : (1 : ℝ) ≤ C_h * h e ^ (k + 2 - s) := by
        have hpow_ge : γ₁ ^ (k + 2 - s) ≤ h e ^ (k + 2 - s) :=
          pow_le_pow_left₀ hγ₁.le (hh_ge_γ₁ e) _
        by_cases hγ1_ge : 1 ≤ γ₁
        · have hpow1 : (1 : ℝ) ≤ γ₁ ^ (k + 2 - s) := one_le_pow₀ hγ1_ge
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ C_h * h e ^ (k + 2 - s) :=
                mul_le_mul (le_max_left 1 _) (hpow1.trans hpow_ge) zero_le_one hCh_pos.le
        · push Not at hγ1_ge
          have hinv_ge : 1 ≤ 1 / γ₁ := one_le_one_div hγ₁ hγ1_ge.le
          have hinv_pow : (1 / γ₁) ^ (k + 2 - s) ≤ (1 / γ₁) ^ k :=
            pow_le_pow_right₀ hinv_ge (by omega)
          have hCh_ge : (1 / γ₁) ^ (k + 2 - s) ≤ C_h :=
            hinv_pow.trans (le_max_right 1 _)
          calc (1 : ℝ) = (1 / γ₁) ^ (k + 2 - s) * γ₁ ^ (k + 2 - s) := by
                rw [← mul_pow, one_div_mul_cancel hγ₁.ne', one_pow]
            _ ≤ C_h * h e ^ (k + 2 - s) :=
                mul_le_mul hCh_ge hpow_ge (pow_nonneg hγ₁.le _) hCh_pos.le
      calc h e ^ s = h e ^ s * 1 := (mul_one _).symm
        _ ≤ h e ^ s * (C_h * h e ^ (k + 2 - s)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (hh_nn e) s)
        _ = C_h * (h e ^ s * h e ^ (k + 2 - s)) := by ring
        _ = C_h * h e ^ (k + 2) := by rw [← h1]
    have hedge_sum_le : ∑ e : (⊤ : SimpleGraph V).edgeSet, (h e / (n : ℝ) ^ β) ^ s ≤
        C_h * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * δ_av + 2 - (s : ℝ) * β) := by
      have hch_le : (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
        rw [Nat.choose_two_right]
        have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        have h2 : n * (n - 1) / 2 ≤ n * n := (Nat.div_le_self _ 2).trans h1
        have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h2
        simpa [sq] using hcast
      have hsum_h : ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) ≤
          γ₀ * (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av) := by
        by_cases hch0 : (Nat.choose n 2 : ℝ) = 0
        · exfalso
          have : 0 < Nat.choose n 2 := Nat.choose_pos hn2
          exact (Nat.cast_pos.mpr this).ne' hch0
        · have hch_pos : 0 < (Nat.choose n 2 : ℝ) := by positivity
          have hmul := (inv_mul_le_iff₀ hch_pos).mp hh_avg
          calc ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2)
              ≤ (Nat.choose n 2 : ℝ) * (γ₀ * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av)) := hmul
            _ ≤ (n : ℝ) ^ (2 : ℕ) * (γ₀ * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av)) :=
                mul_le_mul_of_nonneg_right hch_le (by positivity)
            _ = γ₀ * (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av) := by ring
      calc ∑ e : (⊤ : SimpleGraph V).edgeSet, (h e / (n : ℝ) ^ β) ^ s
          = ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ s * ((n : ℝ) ^ β)⁻¹ ^ s := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [div_eq_mul_inv, mul_pow]
        _ = (∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ s) * ((n : ℝ) ^ β)⁻¹ ^ s :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (C_h * ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2)) *
              ((n : ℝ) ^ β)⁻¹ ^ s := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun e _ ↦ he_pow_le e
        _ ≤ (C_h * (γ₀ * (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av))) *
              ((n : ℝ) ^ β)⁻¹ ^ s := by
            gcongr
        _ = C_h * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * δ_av + 2 - (s : ℝ) * β) := by
            rw [← Real.rpow_natCast (n : ℝ) 2]
            have h3 : ((n : ℝ) ^ β)⁻¹ ^ s = (n : ℝ) ^ (-((s : ℝ) * β)) := by
              rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast ((n : ℝ) ^ (-β)) s,
                ← Real.rpow_mul hn_pos.le]
              congr 1; ring
            rw [h3, Real.rpow_sub hn_pos, Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le,
              div_eq_mul_inv]
            push_cast
            ring
    have h2_pow : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (k + 2) :=
      pow_le_pow_right₀ (by norm_num) hs_le
    have hexp_le : (s : ℝ) - 1 + ((k + 2 : ℝ) * δ_av + 2 - (s : ℝ) * β) ≤
        (k + 2 : ℝ) * α_av + 1 := by
      have hs_real : (s : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast hs_le
      have h1β : 0 ≤ 1 - β := by linarith
      dsimp only [α_av]
      nlinarith
    calc ∑ v : V, (G.degree v : ℝ) ^ s
        ≤ (2 : ℝ) ^ s * ∑ v : V, (∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) ^ s := hsum_v
      _ ≤ (2 : ℝ) ^ s * (2 * (n : ℝ) ^ (s - 1) *
            (C_h * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * δ_av + 2 - (s : ℝ) * β))) :=
          mul_le_mul_of_nonneg_left
            (hjensen_sum.trans (mul_le_mul_of_nonneg_left hedge_sum_le (by positivity)))
            (by positivity)
      _ = (2 : ℝ) ^ s * 2 * C_h * γ₀ *
            ((n : ℝ) ^ ((s : ℝ) - 1) * (n : ℝ) ^ ((k + 2 : ℝ) * δ_av + 2 - (s : ℝ) * β)) := by
          rw [← Real.rpow_natCast (n : ℝ) (s - 1), Nat.cast_sub hs1, Nat.cast_one]
          ring
      _ = (2 : ℝ) ^ s * 2 * C_h * γ₀ *
            (n : ℝ) ^ ((s : ℝ) - 1 + ((k + 2 : ℝ) * δ_av + 2 - (s : ℝ) * β)) := by
          rw [← Real.rpow_add hn_pos]
      _ ≤ (2 : ℝ) ^ (k + 2) * 2 * C_h * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1) := by
          gcongr
      _ = (2 : ℝ) ^ (k + 3) * C_h * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1) := by
          rw [pow_succ]; ring
  let denomG : ℝ := 4 * ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s
  have hdenom_le : denomG ≤ denomC * (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1) := by
    dsimp only [denomG]
    calc 4 * ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (G.degree v : ℝ) ^ s
        ≤ 4 * ∑ _s ∈ Finset.Icc 2 (k + 2),
            (2 : ℝ) ^ (k + 3) * C_h * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmoment_le) (by norm_num)
      _ = 4 * ((k + 1 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (k + 3) * C_h * γ₀ * (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : k + 2 + 1 - 2 = k + 1 := by omega
          rw [hcard]; ring
      _ = denomC * (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1) := by
          dsimp only [denomC]; ring
  have hdenom_pos_L : 0 < denomG := by
    let _ : Nonempty V :=
      Fintype.card_pos_iff.mp (hn_card.symm ▸ lt_of_lt_of_le (by decide) hn2)
    exact four_mul_sum_degree_pow_pos G hdeg_ge2 k
  have hexp_diff : 2 * (1 + α_low) - ((k + 2 : ℝ) * α_av + 1) = θ_low := by
    dsimp only [θ_low, α_low, α_av]; ring
  have hD1_eq : D₁ * (n : ℝ) ^ θ_low =
      ((γ₁ / 8) ^ 2 * (n : ℝ) ^ (2 * (1 + α_low))) /
        (denomC * (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1)) := by
    have hsub : (n : ℝ) ^ θ_low =
        (n : ℝ) ^ (2 * (1 + α_low)) / (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1) := by
      rw [← hexp_diff, Real.rpow_sub hn_pos]
    rw [hsub]
    dsimp only [D₁]
    ring
  calc D₁ * (n : ℝ) ^ θ_low
      = ((γ₁ / 8) ^ 2 * (n : ℝ) ^ (2 * (1 + α_low))) /
          (denomC * (n : ℝ) ^ ((k + 2 : ℝ) * α_av + 1)) := hD1_eq
    _ ≤ (G.edgeSet.ncard : ℝ) ^ 2 / denomG :=
        div_le_div₀ (sq_nonneg _) hnum_ge hdenom_pos_L hdenom_le
    _ ≤ (G.strongMatchingNum k : ℝ) := hsm_bound

/-- Lower bound of Theorem 2 (Eq. (3.4)): for every `k : ℕ`,
`β < 1`, `0 ≤ δ_low ≤ δ_av`, `γ₀, γ₁ > 0`, and
`θ_low := 1 - k * (1 - β + δ_av) - 2 * (δ_av - δ_low) > 0`, there exist constants `D₁ > 0`,
`D₃ > 0`, and `N₀ : ℕ` such that for all `n ≥ N₀` and any `n`-vertex inhomogeneous random graph
`G` with independent `{0, 1}` edge indicators of probability `h(e) / n ^ β` satisfying
Eq. (3.2), `ν_k(G) ≥ D₁ * n ^ θ_low` with probability at least `1 - D₃ / n ^ θ_low`. -/
theorem randomGraph_strongMatchingNum_lower_bound
    {k : ℕ}
    {β δ_low δ_av γ₀ γ₁ : ℝ} (hβ1 : β < 1)
    (hδ_low : 0 ≤ δ_low) (hδ_low_av : δ_low ≤ δ_av)
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hθ_low : 0 < 1 - (k : ℝ) * (1 - β + δ_av) - 2 * (δ_av - δ_low)) :
    ∃ D₁ > (0 : ℝ), ∃ D₃ > (0 : ℝ), ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n →
        ∀ {V : Type u} [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet], Fintype.card V = n →
        ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
          (h : (⊤ : SimpleGraph V).edgeSet → ℝ),
          (∀ e, γ₁ * (n : ℝ) ^ δ_low ≤ h e) →
          ((Nat.choose n 2 : ℝ)⁻¹ * ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) ≤
            γ₀ * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av)) →
          ∀ (X : (⊤ : SimpleGraph V).edgeSet → Ω → ℕ),
            iIndepFun X P →
            (∀ e, AEMeasurable (X e) P) →
            (∀ e ω, X e ω = 0 ∨ X e ω = 1) →
            (∀ e, P.real {ω | X e ω = 1} = h e / (n : ℝ) ^ β) →
            1 - D₃ / (n : ℝ) ^ (1 - (k : ℝ) * (1 - β + δ_av) - 2 * (δ_av - δ_low)) ≤
              P.real {ω |
                D₁ * (n : ℝ) ^ (1 - (k : ℝ) * (1 - β + δ_av) - 2 * (δ_av - δ_low)) ≤
                  ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum k : ℝ)} := by
  let α_low : ℝ := 1 - β + δ_low
  let α_av : ℝ := 1 - β + δ_av
  let θ_low : ℝ := 1 - (k : ℝ) * α_av - 2 * (δ_av - δ_low)
  have hα_low : 0 < α_low := by dsimp [α_low]; linarith
  have hα_av : 0 < α_av := by dsimp [α_av]; linarith [hα_low]
  have hθ_pos : 0 < θ_low := hθ_low
  let C_h : ℝ := max 1 ((1 / γ₁) ^ k)
  have hCh_pos : 0 < C_h := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let denomC : ℝ := 4 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 3) * C_h * γ₀
  have hdenomC_pos : 0 < denomC := by positivity
  let D₁ : ℝ := (γ₁ / 8) ^ 2 / denomC
  have hD₁ : 0 < D₁ := div_pos (sq_pos_of_pos (div_pos hγ₁ (by norm_num))) hdenomC_pos
  obtain ⟨C_exp, hC_exp, hdecay⟩ :=
    exp_neg_mul_rpow_le_div_rpow θ_low (div_pos hγ₁ (by norm_num : (0 : ℝ) < 32)) hα_low
  let D₃ : ℝ := 3 * C_exp
  have hD₃ : 0 < D₃ := mul_pos (by norm_num) hC_exp
  obtain ⟨N_deg, hN_deg⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hα_low).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (8 / γ₁))
  obtain ⟨N_edge, hN_edge⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop (by linarith : 0 < 1 + α_low)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 / γ₁))
  let N₀ : ℕ := max (max N_deg N_edge) 2
  refine ⟨D₁, hD₁, D₃, hD₃, N₀,
    fun n hn V _ _ hn_card Ω _ P h hh hh_avg X hindep hX h01 hexp ↦ ?_⟩
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn2 : 2 ≤ n := le_trans (le_max_right _ 2) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hn_beta_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hh_ge_γ₁ : ∀ e, γ₁ ≤ h e := fun e ↦ by
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ δ_low := Real.one_le_rpow hn1 hδ_low
    calc γ₁ = γ₁ * 1 := (mul_one _).symm
      _ ≤ γ₁ * (n : ℝ) ^ δ_low := mul_le_mul_of_nonneg_left hpow hγ₁.le
      _ ≤ h e := hh e
  have hh_nn : ∀ e, 0 ≤ h e := fun e ↦ hγ₁.le.trans (hh_ge_γ₁ e)
  have hX_exp : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      P[fun ω ↦ (X e ω : ℝ)] = h e / (n : ℝ) ^ β := fun e ↦ by
    let g := (hX e).mk (X e)
    have hgm : Measurable g := (hX e).measurable_mk
    have hae : X e =ᵐ[P] g := (hX e).ae_eq_mk
    have hs : MeasurableSet {ω | g ω = 1} := hgm (measurableSet_singleton 1)
    have hfun_ae : (fun ω ↦ (X e ω : ℝ)) =ᵐ[P] ({ω | g ω = 1}.indicator 1) := by
      filter_upwards [hae] with ω hω
      rcases h01 e ω with h0 | h1
      · simp [← hω, h0]
      · simp [← hω, h1]
    have hset_ae : ({ω | X e ω = 1} : Set Ω) =ᵐ[P] ({ω | g ω = 1} : Set Ω) := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [integral_congr_ae hfun_ae, integral_indicator_one hs,
      ← measureReal_congr hset_ae, hexp e]
  have hindepR : iIndepFun (fun e ω ↦ (X e ω : ℝ)) P :=
    hindep.comp (fun _ m ↦ (m : ℝ)) fun _ ↦ measurable_from_top
  have hXR : ∀ e, AEMeasurable (fun ω ↦ (X e ω : ℝ)) P := fun e ↦
    measurable_from_top.comp_aemeasurable (hX e)
  have h01R : ∀ e, ∀ᵐ ω ∂P, (X e ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun e ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rcases h01 e ω with h0 | h1
      · simp [h0]
      · simp [h1]
  let m_deg_lo : ℝ := (γ₁ / 2) * (n : ℝ) ^ α_low
  have hm_deg_lo_pos : 0 < m_deg_lo := by positivity
  have hdeg_mean_ge : ∀ v : V,
      m_deg_lo ≤ ∑ e ∈ incidentTopEdges v, P[fun ω ↦ (X e ω : ℝ)] := fun v ↦ by
    have hcard : ((incidentTopEdges v).card : ℝ) = (n : ℝ) - 1 := by
      rw [card_incidentTopEdges v, hn_card, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hn2)]
      simp
    have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    calc m_deg_lo
        = ((n : ℝ) / 2) * (γ₁ * (n : ℝ) ^ δ_low / (n : ℝ) ^ β) := by
          dsimp only [m_deg_lo, α_low]
          rw [Real.rpow_add hn_pos, Real.rpow_sub hn_pos, Real.rpow_one]
          ring
      _ ≤ ((incidentTopEdges v).card : ℝ) * (γ₁ * (n : ℝ) ^ δ_low / (n : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_right (hn_half.trans_eq hcard.symm) (by positivity)
      _ = ∑ _e ∈ incidentTopEdges v, (γ₁ * (n : ℝ) ^ δ_low / (n : ℝ) ^ β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ incidentTopEdges v, P[fun ω ↦ (X e ω : ℝ)] := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [hX_exp e]
          exact div_le_div_of_nonneg_right (hh e) hn_beta_pos.le
  let m_edge_lo : ℝ := (γ₁ / 4) * (n : ℝ) ^ (1 + α_low)
  have hm_edge_lo_pos : 0 < m_edge_lo := by positivity
  have hedge_mean_ge :
      m_edge_lo ≤ ∑ e : (⊤ : SimpleGraph V).edgeSet, P[fun ω ↦ (X e ω : ℝ)] := by
    have hcard_top :
        ((Finset.univ : Finset (⊤ : SimpleGraph V).edgeSet).card : ℝ) = (Nat.choose n 2 : ℝ) := by
      rw [card_top_edgeSet_eq_choose_two, hn_card]
    have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (Nat.choose n 2 : ℝ) := by
      have hmul : (n : ℝ) * ((n : ℝ) - 1) = 2 * (Nat.choose n 2 : ℝ) := by
        have hnat : n * (n - 1) = 2 * Nat.choose n 2 := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
        have hcast : ((n * (n - 1) : ℕ) : ℝ) = ((2 * Nat.choose n 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hn2)] at hcast
        simpa using hcast
      have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      nlinarith [sq (n : ℝ)]
    calc m_edge_lo
        = ((n : ℝ) ^ 2 / 4) * (γ₁ * (n : ℝ) ^ δ_low / (n : ℝ) ^ β) := by
          dsimp only [m_edge_lo, α_low]
          rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_sub hn_pos,
            Real.rpow_one, sq (n : ℝ)]
          ring
      _ ≤ ((Finset.univ : Finset (⊤ : SimpleGraph V).edgeSet).card : ℝ) *
            (γ₁ * (n : ℝ) ^ δ_low / (n : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_right (hchoose_ge.trans_eq hcard_top.symm) (by positivity)
      _ = ∑ _e : (⊤ : SimpleGraph V).edgeSet, (γ₁ * (n : ℝ) ^ δ_low / (n : ℝ) ^ β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e : (⊤ : SimpleGraph V).edgeSet, P[fun ω ↦ (X e ω : ℝ)] := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [hX_exp e]
          exact div_le_div_of_nonneg_right (hh e) hn_beta_pos.le
  let badDegLo : V → Set Ω := fun v ↦
    {ω | ((edgeIndicatorGraph (fun e ↦ X e ω)).degree v : ℝ) ≤ (1 / 2) * m_deg_lo}
  let badEdgeLo : Set Ω :=
    {ω | ((edgeIndicatorGraph (fun e ↦ X e ω)).edgeSet.ncard : ℝ) ≤ (1 / 2) * m_edge_lo}
  let badDegHi : V → Set Ω := fun v ↦
    {ω | 2 * (∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) ≤
      ((edgeIndicatorGraph (fun e ↦ X e ω)).degree v : ℝ)}
  have hbadDegLo_le : ∀ v : V, P.real (badDegLo v) ≤ Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) := by
    intro v
    have heq : badDegLo v =
        {ω | ∑ e ∈ incidentTopEdges v, (X e ω : ℝ) ≤ (1 - (1 / 2 : ℝ)) * m_deg_lo} := by
      ext ω
      simp only [badDegLo, Set.mem_ofPred_eq]
      rw [edgeIndicatorGraph_degree_eq (fun e ↦ X e ω) (fun e ↦ h01 e ω) v]
      norm_num
    rw [heq]
    have hch := unitSum_le_one_sub_mul_le_of_le hindepR (fun e _ ↦ hXR e) (fun e _ ↦ h01R e)
      (hdeg_mean_ge v) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [m_deg_lo]
    have hnonneg : 0 ≤ γ₁ * (n : ℝ) ^ α_low := by positivity
    linarith
  have hbadEdgeLo_le : P.real badEdgeLo ≤ (n : ℝ) * Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) := by
    have heq : badEdgeLo =
        {ω | ∑ e : (⊤ : SimpleGraph V).edgeSet, (X e ω : ℝ) ≤ (1 - (1 / 2 : ℝ)) * m_edge_lo} := by
      ext ω
      simp only [badEdgeLo, Set.mem_ofPred_eq]
      rw [edgeIndicatorGraph_ncard_edgeSet (fun e ↦ X e ω) (fun e ↦ h01 e ω)]
      norm_num
    rw [heq]
    have hch := unitSum_le_one_sub_mul_le_of_le hindepR (fun e _ ↦ hXR e) (fun e _ ↦ h01R e)
      hedge_mean_ge (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hexp_le : Real.exp (-m_edge_lo * (1 / 2 : ℝ) ^ 2 / 2) ≤
        Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [m_edge_lo]
      have hpow_le : (n : ℝ) ^ α_low ≤ (n : ℝ) ^ (1 + α_low) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hγ_nn : 0 ≤ γ₁ := hγ₁.le
      nlinarith
    calc P.real {ω | ∑ e : (⊤ : SimpleGraph V).edgeSet, (X e ω : ℝ) ≤ (1 - 1 / 2) * m_edge_lo}
        ≤ Real.exp (-m_edge_lo * (1 / 2 : ℝ) ^ 2 / 2) := hch
      _ ≤ Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) := hexp_le
      _ = 1 * Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) := (one_mul _).symm
      _ ≤ (n : ℝ) * Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) :=
          mul_le_mul_of_nonneg_right hn1 (Real.exp_pos _).le
  have hbadDegHi_le : ∀ v : V, P.real (badDegHi v) ≤ Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) := by
    intro v
    let μ_v : ℝ := ∑ e ∈ incidentTopEdges v, P[fun ω ↦ (X e ω : ℝ)]
    have hμ_eq : μ_v = ∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β :=
      Finset.sum_congr rfl fun e _ ↦ hX_exp e
    have heq : badDegHi v =
        {ω | (1 + (1 : ℝ)) * μ_v ≤ ∑ e ∈ incidentTopEdges v, (X e ω : ℝ)} := by
      ext ω
      simp only [badDegHi, Set.mem_ofPred_eq, hμ_eq]
      rw [edgeIndicatorGraph_degree_eq (fun e ↦ X e ω) (fun e ↦ h01 e ω) v]
      norm_num
    rw [heq]
    have hch := unitSum_ge_one_add_mul_le_of_le hindepR (fun e _ ↦ hXR e) (fun e _ ↦ h01R e)
      (hdeg_mean_ge v) le_rfl zero_le_one le_rfl
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [m_deg_lo]
    have hnonneg : 0 ≤ γ₁ * (n : ℝ) ^ α_low := by positivity
    linarith
  let good : Set Ω := (⋂ v : V, (badDegLo v)ᶜ) ∩ badEdgeLoᶜ ∩ (⋂ v : V, (badDegHi v)ᶜ)
  have hgood_compl_le : P.real goodᶜ ≤ D₃ / (n : ℝ) ^ θ_low := by
    have hcompl_eq : goodᶜ = (⋃ v : V, badDegLo v) ∪ badEdgeLo ∪ (⋃ v : V, badDegHi v) := by
      dsimp only [good]
      rw [Set.compl_inter, Set.compl_inter, Set.compl_iInter, Set.compl_iInter]
      simp only [compl_compl]
    have h1 : P.real (⋃ v : V, badDegLo v) ≤
        (n : ℝ) * Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) :=
      calc P.real (⋃ v : V, badDegLo v)
          ≤ ∑ v : V, P.real (badDegLo v) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _v : V, Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) :=
            Finset.sum_le_sum fun v _ ↦ hbadDegLo_le v
        _ = (n : ℝ) * Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) := by
            rw [Finset.sum_const, Finset.card_univ, hn_card, nsmul_eq_mul]
    have h3 : P.real (⋃ v : V, badDegHi v) ≤
        (n : ℝ) * Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) :=
      calc P.real (⋃ v : V, badDegHi v)
          ≤ ∑ v : V, P.real (badDegHi v) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _v : V, Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) :=
            Finset.sum_le_sum fun v _ ↦ hbadDegHi_le v
        _ = (n : ℝ) * Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low) := by
            rw [Finset.sum_const, Finset.card_univ, hn_card, nsmul_eq_mul]
    have hunion : P.real goodᶜ ≤
        3 * ((n : ℝ) * Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low)) := by
      rw [hcompl_eq]
      have hu1 :=
        measureReal_union_le (μ := P) ((⋃ v : V, badDegLo v) ∪ badEdgeLo) (⋃ v : V, badDegHi v)
      have hu2 := measureReal_union_le (μ := P) (⋃ v : V, badDegLo v) badEdgeLo
      linarith
    have hdec := hdecay n (le_trans (by decide : 1 ≤ 2) hn2)
    calc P.real goodᶜ
        ≤ 3 * ((n : ℝ) * Real.exp (-(γ₁ / 32) * (n : ℝ) ^ α_low)) := hunion
      _ ≤ 3 * (C_exp / (n : ℝ) ^ θ_low) := mul_le_mul_of_nonneg_left hdec (by norm_num)
      _ = D₃ / (n : ℝ) ^ θ_low := by dsimp only [D₃]; ring
  have hgood_meas : NullMeasurableSet good P := by
    have hm1 : NullMeasurableSet (⋂ v : V, (badDegLo v)ᶜ) P :=
      NullMeasurableSet.iInter fun v ↦ (nullMeasurableSet_comp_pi_nat hX fun x ↦
        ((edgeIndicatorGraph x).degree v : ℝ) ≤ (1 / 2) * m_deg_lo).compl
    have hm2 : NullMeasurableSet badEdgeLoᶜ P :=
      (nullMeasurableSet_comp_pi_nat hX fun x ↦
        ((edgeIndicatorGraph x).edgeSet.ncard : ℝ) ≤ (1 / 2) * m_edge_lo).compl
    have hm3 : NullMeasurableSet (⋂ v : V, (badDegHi v)ᶜ) P :=
      NullMeasurableSet.iInter fun v ↦ (nullMeasurableSet_comp_pi_nat hX fun x ↦
        2 * (∑ e ∈ incidentTopEdges v, h e / (n : ℝ) ^ β) ≤
          ((edgeIndicatorGraph x).degree v : ℝ)).compl
    exact (hm1.inter hm2).inter hm3
  have hgood_ge : 1 - D₃ / (n : ℝ) ^ θ_low ≤ P.real good := by
    linarith [probReal_compl_eq_one_sub₀ hgood_meas]
  have hdeg_threshold : 2 ≤ (1 / 2) * m_deg_lo := by
    have h1 := hN_deg n (le_trans (le_max_left N_deg N_edge) (le_max_left _ 2) |>.trans hn)
    dsimp only [m_deg_lo]
    calc (2 : ℝ) = (γ₁ / 4) * (8 / γ₁) := by field_simp; norm_num
      _ ≤ (γ₁ / 4) * (n : ℝ) ^ α_low := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / 2) * ((γ₁ / 2) * (n : ℝ) ^ α_low) := by ring
  have hedge_threshold : 1 ≤ (1 / 2) * m_edge_lo := by
    have h1 := hN_edge n (le_trans (le_max_right N_deg N_edge) (le_max_left _ 2) |>.trans hn)
    dsimp only [m_edge_lo]
    calc (1 : ℝ) = (γ₁ / 8) * (8 / γ₁) := by field_simp
      _ ≤ (γ₁ / 8) * (n : ℝ) ^ (1 + α_low) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / 2) * ((γ₁ / 4) * (n : ℝ) ^ (1 + α_low)) := by ring
  have hsub_target : good ⊆
      {ω | D₁ * (n : ℝ) ^ θ_low ≤
        ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum k : ℝ)} := by
    intro ω hω
    rcases hω with ⟨⟨hdeg_lo_all, hedge_lo⟩, hdeg_hi_all⟩
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
      badDegLo, badEdgeLo, badDegHi] at hdeg_lo_all hedge_lo hdeg_hi_all
    let G := edgeIndicatorGraph (fun e ↦ X e ω)
    have hdeg_ge2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
      have hv_real : (2 : ℝ) ≤ (G.degree v : ℝ) := hdeg_threshold.trans (hdeg_lo_all v).le
      exact_mod_cast hv_real
    have hedge_ge : (γ₁ / 8) * (n : ℝ) ^ (1 + α_low) ≤ (G.edgeSet.ncard : ℝ) := by
      have : (1 / 2) * m_edge_lo = (γ₁ / 8) * (n : ℝ) ^ (1 + α_low) := by
        dsimp only [m_edge_lo]; ring
      exact this ▸ hedge_lo.le
    exact deterministic_strongMatchingNum_ge G k n hn2 hn_card hβ1 hδ_low hγ₀ hγ₁ h
      hh hh_avg hdeg_ge2 hedge_ge (fun v ↦ (hdeg_hi_all v).le)
  exact hgood_ge.trans (measureReal_mono hsub_target (by finiteness))

end RandomGraphLowerBound

/-! ### 3. Full Theorem 2 (`gnp_str`, eq. `bound_two`) and Joint-Domain Check -/

section FullTheoremTwo

/-- **Theorem 2 (Eq. (3.4))**: for any `k : ℕ` (in particular
any integer `k ≥ 3`), `β < 1`, `0 ≤ δ_low ≤ δ_av ≤ δ_up`, `γ₀, γ₁, γ₂ > 0`, and
`θ_low := 1 - k * (1 - β + δ_av) - 2 * (δ_av - δ_low) > 0`, `kHalf k * (1 - β + δ_up) < 1`,
there exist constants `D₁, D₂, D₃ > 0` and `N₀ : ℕ` such that for all `n ≥ N₀` and any
`n`-vertex inhomogeneous random graph `G` with independent `{0, 1}` edge indicators of probability
`h(e) / n ^ β` satisfying Eq. (3.2),
`P(D₁ * n ^ θ_low ≤ ν_k(G) ≤ D₂ * n ^ θ_up) ≥ 1 - D₃ / n ^ θ_low`, where
`θ_up := 1 - kHalf k * (1 - β + δ_low)`. -/
theorem randomGraph_strongMatchingNum_bounds
    {k : ℕ}
    {β δ_low δ_av δ_up γ₀ γ₁ γ₂ : ℝ} (hβ1 : β < 1)
    (hδ_low : 0 ≤ δ_low) (hδ_low_av : δ_low ≤ δ_av) (hδ_av_up : δ_av ≤ δ_up)
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hθ_low : 0 < 1 - (k : ℝ) * (1 - β + δ_av) - 2 * (δ_av - δ_low))
    (hk₁ : (kHalf k : ℝ) * (1 - β + δ_up) < 1) :
    ∃ D₁ > (0 : ℝ), ∃ D₂ > (0 : ℝ), ∃ D₃ > (0 : ℝ), ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n →
        ∀ {V : Type u} [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet], Fintype.card V = n →
        ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
          (h : (⊤ : SimpleGraph V).edgeSet → ℝ),
          (∀ e, γ₁ * (n : ℝ) ^ δ_low ≤ h e ∧ h e ≤ γ₂ * (n : ℝ) ^ δ_up) →
          ((Nat.choose n 2 : ℝ)⁻¹ * ∑ e : (⊤ : SimpleGraph V).edgeSet, h e ^ (k + 2) ≤
            γ₀ * (n : ℝ) ^ ((k + 2 : ℕ) * δ_av)) →
          ∀ (X : (⊤ : SimpleGraph V).edgeSet → Ω → ℕ),
            iIndepFun X P →
            (∀ e, AEMeasurable (X e) P) →
            (∀ e ω, X e ω = 0 ∨ X e ω = 1) →
            (∀ e, P.real {ω | X e ω = 1} = h e / (n : ℝ) ^ β) →
            1 - D₃ / (n : ℝ) ^ (1 - (k : ℝ) * (1 - β + δ_av) - 2 * (δ_av - δ_low)) ≤
              P.real {ω |
                D₁ * (n : ℝ) ^ (1 - (k : ℝ) * (1 - β + δ_av) - 2 * (δ_av - δ_low)) ≤
                  ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum k : ℝ) ∧
                ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum k : ℝ) ≤
                  D₂ * (n : ℝ) ^ (1 - (kHalf k : ℝ) * (1 - β + δ_low))} := by
  let θ_low : ℝ := 1 - (k : ℝ) * (1 - β + δ_av) - 2 * (δ_av - δ_low)
  let θ_up : ℝ := 1 - (kHalf k : ℝ) * (1 - β + δ_low)
  let α_low : ℝ := 1 - β + δ_low
  have hα_low : 0 < α_low := by dsimp [α_low]; linarith
  obtain ⟨D₁, hD₁, D₃_lo, hD₃_lo, N_lo, hlower⟩ :=
    randomGraph_strongMatchingNum_lower_bound (k := k) hβ1 hδ_low hδ_low_av hγ₀ hγ₁ hθ_low
  obtain ⟨D₂, hD₂, D_exp, hD_exp, N_up, hupper⟩ :=
    randomGraph_strongMatchingNum_upper_bound (k := k) hβ1 hδ_low (hδ_low_av.trans hδ_av_up)
      hγ₁ hγ₂ hk₁
  obtain ⟨C_up, hC_up, hdecay_up⟩ := exp_neg_mul_rpow_le_div_rpow θ_low hD_exp hα_low
  let D₃ : ℝ := D₃_lo + C_up
  have hD₃ : 0 < D₃ := add_pos hD₃_lo hC_up
  let N₀ : ℕ := max N_lo (max N_up 1)
  refine ⟨D₁, hD₁, D₂, hD₂, D₃, hD₃, N₀,
    fun n hn V _ _ hn_card Ω _ P h hh hh_avg X hindep hX h01 hexp ↦ ?_⟩
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn1_nat : 1 ≤ n := le_trans (le_max_right N_up 1) (le_trans (le_max_right _ _) hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
  let E_lo : Set Ω :=
    {ω | D₁ * (n : ℝ) ^ θ_low ≤
      ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum k : ℝ)}
  let E_up : Set Ω :=
    {ω | ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum k : ℝ) ≤
      D₂ * (n : ℝ) ^ θ_up}
  have hm_lo : NullMeasurableSet E_lo P :=
    nullMeasurableSet_comp_pi_nat hX fun x ↦
      D₁ * (n : ℝ) ^ θ_low ≤ ((edgeIndicatorGraph x).strongMatchingNum k : ℝ)
  have hm_up : NullMeasurableSet E_up P :=
    nullMeasurableSet_comp_pi_nat hX fun x ↦
      ((edgeIndicatorGraph x).strongMatchingNum k : ℝ) ≤ D₂ * (n : ℝ) ^ θ_up
  have hlo_bound := hlower n (le_trans (le_max_left _ _) hn) hn_card h
    (fun e ↦ (hh e).1) hh_avg X hindep hX h01 hexp
  have hup_bound := hupper n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    hn_card h (fun e ↦ ⟨(hh e).1, (hh e).2⟩) X hindep hX h01 hexp
  have hlo_compl : P.real E_loᶜ ≤ D₃_lo / (n : ℝ) ^ θ_low := by
    have h1 := probReal_compl_eq_one_sub₀ hm_lo
    change 1 - D₃_lo / (n : ℝ) ^ θ_low ≤ P.real E_lo at hlo_bound
    linarith
  have hup_compl : P.real E_upᶜ ≤ C_up / (n : ℝ) ^ θ_low := by
    have h1 := probReal_compl_eq_one_sub₀ hm_up
    change 1 - Real.exp (-D_exp * (n : ℝ) ^ α_low) ≤ P.real E_up at hup_bound
    have hexp1 : Real.exp (-D_exp * (n : ℝ) ^ α_low) ≤
        (n : ℝ) * Real.exp (-D_exp * (n : ℝ) ^ α_low) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hn1
    have hdec := hdecay_up n hn1_nat
    linarith
  have hcompl_union : P.real (E_lo ∩ E_up)ᶜ ≤ D₃ / (n : ℝ) ^ θ_low := by
    rw [Set.compl_inter]
    calc P.real (E_loᶜ ∪ E_upᶜ)
        ≤ P.real E_loᶜ + P.real E_upᶜ := measureReal_union_le E_loᶜ E_upᶜ
      _ ≤ D₃_lo / (n : ℝ) ^ θ_low + C_up / (n : ℝ) ^ θ_low := add_le_add hlo_compl hup_compl
      _ = D₃ / (n : ℝ) ^ θ_low := by dsimp only [D₃]; ring
  have hcompl_eq := probReal_compl_eq_one_sub₀ (hm_lo.inter hm_up)
  change 1 - D₃ / (n : ℝ) ^ θ_low ≤ P.real (E_lo ∩ E_up)
  linarith

/-- For every `n ≥ 2`, the Erdős–Rényi edge probability `1 / n ^ (3/4)` lies in `[0, 1]`. -/
theorem inv_rpow_three_quarters_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    1 / (n : ℝ) ^ (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn
  have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  exact ⟨by positivity, div_le_one_of_le₀ hrpow (by positivity)⟩

/-- **Concrete intended-domain joint non-vacuity witness for Theorem 2**:
instantiating `V = Fin n`, `k = 3`, `β = 3/4`, `δ_low = δ_av = δ_up = 0`, `γ₀ = γ₁ = γ₂ = 1`,
`h ≡ 1`, and the product Bernoulli measure `Measure.pi` on
`(⊤ : SimpleGraph (Fin n)).edgeSet → Bool` with edge probability `p = n ^ (-3/4)`
(`G(n, n^{-3/4})`), all hypotheses of
`randomGraph_strongMatchingNum_bounds` hold unconditionally for every `n ≥ N₀`, yielding
`1 - D₃ / n ^ (1/4) ≤ P(D₁ * n ^ (1/4) ≤ ν_3(G) ≤ D₂ * n ^ (3/4))`. -/
theorem theorem2_parameter_joint_witness :
    ∃ D₁ > (0 : ℝ), ∃ D₂ > (0 : ℝ), ∃ D₃ > (0 : ℝ), ∃ N₀ : ℕ, ∃ hN₀ : 2 ≤ N₀,
      ∀ n : ℕ, (hn : N₀ ≤ n) →
        let P : Measure ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool) :=
          Measure.pi fun _ ↦ Ber(true, false, ⟨1 / (n : ℝ) ^ (3 / 4 : ℝ),
            inv_rpow_three_quarters_mem_Icc (by omega)⟩)
        let X : (⊤ : SimpleGraph (Fin n)).edgeSet →
            ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool) → ℕ :=
          fun e ω ↦ if ω e then 1 else 0
        1 - D₃ / (n : ℝ) ^ (1 / 4 : ℝ) ≤
          P.real {ω |
            D₁ * (n : ℝ) ^ (1 / 4 : ℝ) ≤
              ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum 3 : ℝ) ∧
            ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum 3 : ℝ) ≤
              D₂ * (n : ℝ) ^ (3 / 4 : ℝ)} := by
  have hθ_eq : 1 - ((3 : ℕ) : ℝ) * (1 - (3 / 4 : ℝ) + 0) - 2 * ((0 : ℝ) - 0) = 1 / 4 := by
    norm_num
  have hθ_up_eq : 1 - (kHalf 3 : ℝ) * (1 - (3 / 4 : ℝ) + 0) = 3 / 4 := by
    have hk3 : (kHalf 3 : ℝ) = 1 := by norm_num [kHalf_def]
    rw [hk3]; norm_num
  obtain ⟨D₁, hD₁, D₂, hD₂, D₃, hD₃, N₀, hmain⟩ :=
    randomGraph_strongMatchingNum_bounds (k := 3)
      (β := 3 / 4) (δ_low := 0) (δ_av := 0) (δ_up := 0) (γ₀ := 1) (γ₁ := 1) (γ₂ := 1)
      (by norm_num) le_rfl le_rfl le_rfl
      zero_lt_one zero_lt_one zero_lt_one (by linarith)
      (by
        have hk3 : (kHalf 3 : ℝ) = 1 := by norm_num [kHalf_def]
        rw [hk3]; norm_num)
  refine ⟨D₁, hD₁, D₂, hD₂, D₃, hD₃, max N₀ 2, le_max_right N₀ 2, fun n hn ↦ ?_⟩
  have hn_lo : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  let coin : Measure Bool := Ber(true, false,
    ⟨1 / (n : ℝ) ^ (3 / 4 : ℝ), inv_rpow_three_quarters_mem_Icc hn2⟩)
  let P : Measure ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool) :=
    Measure.pi fun _ ↦ coin
  let X : (⊤ : SimpleGraph (Fin n)).edgeSet →
      ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool) → ℕ :=
    fun e ω ↦ if ω e then 1 else 0
  have hindep : iIndepFun X P :=
    iIndepFun_pi fun _ ↦
      (Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (1 : ℕ) else 0).aemeasurable
  have hX : ∀ e, AEMeasurable (X e) P := fun e ↦
    ((Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (1 : ℕ) else 0).comp
      (measurable_pi_apply e)).aemeasurable
  have h01 : ∀ e ω, X e ω = 0 ∨ X e ω = 1 := fun e ω ↦ by
    dsimp only [X]
    split_ifs <;> simp
  have hexp : ∀ e, P.real {ω | X e ω = 1} = 1 / (n : ℝ) ^ (3 / 4 : ℝ) := fun e ↦ by
    have hset : ({ω | X e ω = 1} : Set ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool)) =
        (fun ω ↦ ω e) ⁻¹' {true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, X]
      cases ω e <;> simp
    have mp := measurePreserving_eval (fun _ : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ coin) e
    rw [hset, mp.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet]
    simp [coin, Measure.real]
  have hcard_top :
      (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet).card = Nat.choose n 2 := by
    convert card_top_edgeSet_eq_choose_two (V := Fin n)
    rw [Fintype.card_fin]
  have hres := hmain n hn_lo (V := Fin n) (Fintype.card_fin n)
    (fun _ ↦ 1) (fun _ ↦ by simp)
    (by
      simp only [one_pow, Finset.sum_const, hcard_top, nsmul_eq_mul, mul_one, mul_zero,
        Real.rpow_zero]
      rcases eq_or_ne (Nat.choose n 2 : ℝ) 0 with h0 | hne
      · simp [h0]
      · exact (inv_mul_cancel₀ hne).le)
    X hindep hX h01 hexp
  rwa [hθ_eq, hθ_up_eq] at hres

end FullTheoremTwo

end Papers.arxiv_2108_07650
