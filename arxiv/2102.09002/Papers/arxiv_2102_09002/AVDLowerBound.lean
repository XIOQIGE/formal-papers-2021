module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, George Christodoulou,
   Nicos Protopapas, "Impartial selection with prior information", arXiv:2102.09002v1,
   https://arxiv.org/abs/2102.09002v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09002.Defs
public import Papers.arxiv_2102_09002.TailInequalities
public import Papers.arxiv_2102_09002.AVDLowerBoundLemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 5 Main Result: `Ω(ln n)` Lower Bound for AVD on Uniform Instances

This module completes Section 5 of Caragiannis, Christodoulou, and Protopapas
(`arXiv:2102.09002`, `main.tex:818-984`), proving **Theorem 13 (`\label{thm:lb-uniform}`)**:
on uniform instances with `p = 1/2`, the AVD mechanism has expected additive approximation
`Ω(ln n)` (explicitly at least `(1 / (6561 e⁵ √6)) ln n` for all `n ≥ 5000` and any default node).
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2102_09002

public section

/-! ### Theorem 13 (`\label{thm:lb-uniform}`): `Ω(ln n)` lower bound for AVD -/

/-- Auxiliary elementary inequality: for `n ≥ 5000`, `(1 - 1 / (n √2))^(n - 2) ≥ 1 / e`. -/
private theorem one_sub_inv_nsqrt2_pow_ge_inv_exp {n : ℕ} (hn : 5000 ≤ n) :
    1 / Real.exp 1 ≤ (1 - 1 / ((n : ℝ) * Real.sqrt 2)) ^ (n - 2) := by
  have hnr : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set x : ℝ := 1 / ((n : ℝ) * Real.sqrt 2)
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 5000 := by
    simp only [x]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have h1mx_pos : 0 < 1 - x := by linarith
  -- `Real.exp (-x / (1 - x)) ≤ 1 - x` since `1 / (1 - x) = 1 + x / (1 - x) ≤ exp (x / (1 - x))`
  have hbase : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    have h1 : 1 / (1 - x) ≤ Real.exp (x / (1 - x)) := by
      have hid : 1 / (1 - x) = x / (1 - x) + 1 := by field_simp [ne_of_gt h1mx_pos]; ring
      rw [hid]; exact Real.add_one_le_exp _
    rw [Real.exp_neg, ← one_div]
    have := one_div_le_one_div_of_le (by positivity) h1
    simpa [one_div_one_div] using this
  have hpow : Real.exp (-(((n - 2 : ℕ) : ℝ) * (x / (1 - x)))) ≤ (1 - x) ^ (n - 2) := by
    calc Real.exp (-(((n - 2 : ℕ) : ℝ) * (x / (1 - x))))
        = Real.exp (((n - 2 : ℕ) : ℝ) * (-(x / (1 - x)))) := by congr 1; ring
      _ = (Real.exp (-(x / (1 - x)))) ^ (n - 2) := Real.exp_nat_mul _ _
      _ ≤ (1 - x) ^ (n - 2) := pow_le_pow_left₀ (Real.exp_pos _).le hbase _
  refine le_trans ?_ hpow
  rw [one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have hbound : ((n - 2 : ℕ) : ℝ) * (x / (1 - x)) ≤ 1 := by
    have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 2)
    have hsq2 : (14 / 10 : ℝ) ≤ Real.sqrt 2 := by
      have : (14 / 10 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_sq_le_sq this (Real.sqrt_nonneg 2)
    have hnx : (n : ℝ) * x ≤ 10 / 14 := by
      simp only [x]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h1mx_ge : (4999 / 5000 : ℝ) ≤ 1 - x := by linarith
    calc ((n - 2 : ℕ) : ℝ) * (x / (1 - x))
        ≤ (n : ℝ) * (x / (1 - x)) := mul_le_mul_of_nonneg_right hn2_le (by positivity)
      _ = ((n : ℝ) * x) / (1 - x) := by ring
      _ ≤ (10 / 14 : ℝ) / (4999 / 5000 : ℝ) :=
          div_le_div₀ (by norm_num) hnx (by norm_num) h1mx_ge
      _ ≤ 1 := by norm_num
  linarith

/-- Explicit non-asymptotic lower bound for Theorem 13 (`\label{thm:lb-uniform}`,
`main.tex:818-984`): on a uniform prior with `p = 1/2` over `n + 1` nodes (`n ≥ 5000`), AVD with
any default winner `t` has expected additive approximation at least
`(1 / (6561 e⁵ √6)) ln n`. -/
theorem avd_uniform_expectedAdditiveApprox_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hn : 5000 ≤ Fintype.card V - 1) (t : V) :
    (1 / (6561 * (Real.exp 1) ^ 5 * Real.sqrt 6)) *
        Real.log ((Fintype.card V - 1 : ℕ) : ℝ) ≤
      expectedAdditiveApprox (uniformMeasure halfI) (avd t) := by
  classical
  set n : ℕ := Fintype.card V - 1
  set μU : Measure (NominationProfile V) := uniformMeasure halfI
  have hcard : Fintype.card V = n + 1 := by have := Fintype.card_pos (α := V); omega
  have hnr : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  set L : ℕ := lbL n
  set U : ℕ := lbU n
  have hL_ge := lbL_ge (n := n) (by omega)
  have hU_le := lbU_le hn
  have hUL_ge := lbU_sub_lbL_ge hn
  have hLU : L ≤ U := lbL_le_lbU (by omega)
  have hL_gt_half : (n : ℝ) / 2 < (L : ℝ) := by
    have : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := Real.sqrt_pos.mpr (by positivity)
    linarith
  -- Sound tie event `D'_{u, v, d}` excluding `t` from the potential winners' restricted in-degrees
  let D : V → V → ℕ → Set (NominationProfile V) := fun u v d ↦
    {G | (inDegree G t : ℝ) ≤ (n : ℝ) / 2 ∧
      inDegreeOn G (Finset.univ \ {u, v, t}) u = d ∧
      inDegreeOn G (Finset.univ \ {u, v, t}) v = d ∧
      ∀ k ∈ ((Finset.univ.erase t).erase u).erase v, inDegree G k ≤ d - 1}
  -- Step 1: On `D u v d` (for `u ≠ t, v ≠ t, v ≠ u, d ∈ [L + 1, U]`), AVD returns `t` with
  -- additive approximation `≥ L - n / 2`.
  have hD_loss : ∀ u ∈ Finset.univ.erase t, ∀ v ∈ (Finset.univ.erase t).erase u,
      ∀ d ∈ Finset.Icc (L + 1) U, ∀ G ∈ D u v d,
        (L : ℝ) - (n : ℝ) / 2 ≤ (additiveApprox (avd t) G : ℝ) := by
    intro u hu v hv d hd G hG
    have hut : u ≠ t := (Finset.mem_erase.mp hu).1
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvt : v ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hd_lo : L + 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rcases hG with ⟨hdt, hdu, hdv, hlosers⟩
    have hno_beatsAll : ¬ ∃ w : V, BeatsAll t G w := by
      rintro ⟨w, hw⟩
      by_cases hwu : w = u
      · subst hwu
        have hb := (beatsAll_iff t G w).mp hw v hvu
        rw [beats_iff] at hb
        have hset : (Finset.univ \ ({w, v, t} : Finset V)) = Finset.univ \ ({w, v, t} : Finset V) :=
          rfl
        omega
      · by_cases hwv : w = v
        · subst hwv
          have hb := (beatsAll_iff t G w).mp hw u (Ne.symm hvu)
          rw [beats_iff] at hb
          have hset : (Finset.univ \ ({w, u, t} : Finset V)) =
              Finset.univ \ ({u, w, t} : Finset V) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or]; tauto
          rw [hset] at hb
          omega
        · by_cases hwt : w = t
          · subst hwt
            have hb := (beatsAll_iff w G w).mp hw u hut
            rw [beats_iff] at hb
            have ht_le : inDegreeOn G (Finset.univ \ {w, u, w}) w ≤ inDegree G w :=
              inDegreeOn_le_inDegree G _ w
            have hsub : Finset.univ \ ({u, v, w} : Finset V) ⊆
                Finset.univ \ ({w, u, w} : Finset V) := by
              intro x hx
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, true_and, not_or] at hx ⊢
              exact ⟨hx.2.2, hx.1, hx.2.2⟩
            have hu_ge : inDegreeOn G (Finset.univ \ {u, v, w}) u ≤
                inDegreeOn G (Finset.univ \ {w, u, w}) u := inDegreeOn_mono G hsub u
            have hdt_lt_d : inDegree G w < d := by
              have hdt_lt_L : (inDegree G w : ℝ) < (L : ℝ) := lt_of_le_of_lt hdt hL_gt_half
              have : inDegree G w < L := by exact_mod_cast hdt_lt_L
              omega
            omega
          · have hw_mem : w ∈ ((Finset.univ.erase t).erase u).erase v := by
              simp [Finset.mem_erase, hwt, hwu, hwv]
            have hdw : inDegree G w ≤ d - 1 := hlosers w hw_mem
            have hb := (beatsAll_iff t G w).mp hw u (Ne.symm hwu)
            rw [beats_iff] at hb
            have hw_le : inDegreeOn G (Finset.univ \ {w, u, t}) w ≤ inDegree G w :=
              inDegreeOn_le_inDegree G _ w
            have hsub : (Finset.univ \ ({u, v, t} : Finset V)).erase w ⊆
                Finset.univ \ ({w, u, t} : Finset V) := by
              intro x hx
              simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, true_and, not_or] at hx ⊢
              exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
            have hu_ge1 :
                d ≤ inDegreeOn G ((Finset.univ \ ({u, v, t} : Finset V)).erase w) u + 1 := by
              rw [← hdu]
              exact inDegreeOn_le_inDegreeOn_erase_add_one G _ w u
            have hu_ge2 : inDegreeOn G ((Finset.univ \ ({u, v, t} : Finset V)).erase w) u ≤
                inDegreeOn G (Finset.univ \ {w, u, t}) u := inDegreeOn_mono G hsub u
            omega
    rw [additiveApprox_eq_sub, avd_eq_default_of_not_exists_beatsAll hno_beatsAll]
    have hmax_ge : d ≤ maxInDegree G :=
      le_trans (hdu ▸ inDegreeOn_le_inDegree G _ u) (inDegree_le_maxInDegree G u)
    have hdt_le_max : inDegree G t ≤ maxInDegree G := inDegree_le_maxInDegree G t
    rw [Nat.cast_sub hdt_le_max]
    have hL_le_max : (L : ℝ) ≤ (maxInDegree G : ℝ) := by
      have : L ≤ maxInDegree G := by omega
      exact_mod_cast this
    linarith only [hL_le_max, hdt]
  -- Step 2: Each profile `G` belongs to `D u v d` for at most 2 triples `(u, v, d)`
  have hD_overlap : ∀ G : NominationProfile V,
      (∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
        ∑ d ∈ Finset.Icc (L + 1) U, (D u v d).indicator (1 : NominationProfile V → ℝ) G) ≤ 2 := by
    intro G
    by_cases hex : ∃ u ∈ Finset.univ.erase t, ∃ v ∈ (Finset.univ.erase t).erase u,
        ∃ d ∈ Finset.Icc (L + 1) U, G ∈ D u v d
    · obtain ⟨u₀, hu₀, v₀, hv₀, d₀, hd₀, hG₀⟩ := hex
      have huniq : ∀ u ∈ Finset.univ.erase t, ∀ v ∈ (Finset.univ.erase t).erase u,
          ∀ d ∈ Finset.Icc (L + 1) U, G ∈ D u v d →
          ((u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) ∧ d = d₀ := by
        intro u hu v hv d hd hG
        have hut : u ≠ t := (Finset.mem_erase.mp hu).1
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        have hvt : v ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hu₀t : u₀ ≠ t := (Finset.mem_erase.mp hu₀).1
        have hv₀u₀ : v₀ ≠ u₀ := (Finset.mem_erase.mp hv₀).1
        have hv₀t : v₀ ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₀).2).1
        have hpair : ({u, v} : Finset V) = {u₀, v₀} := by
          by_contra hne
          have h1 : ∃ x ∈ ({u, v} : Finset V), x ∉ ({u₀, v₀} : Finset V) := by
            by_contra hall
            push Not at hall
            have hsub : ({u, v} : Finset V) ⊆ {u₀, v₀} := hall
            have hcard_eq : ({u, v} : Finset V).card = ({u₀, v₀} : Finset V).card := by
              rw [Finset.card_pair (Ne.symm hvu), Finset.card_pair (Ne.symm hv₀u₀)]
            exact hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
          have h2 : ∃ y ∈ ({u₀, v₀} : Finset V), y ∉ ({u, v} : Finset V) := by
            by_contra hall
            push Not at hall
            have hsub : ({u₀, v₀} : Finset V) ⊆ {u, v} := hall
            have hcard_eq : ({u₀, v₀} : Finset V).card = ({u, v} : Finset V).card := by
              rw [Finset.card_pair (Ne.symm hv₀u₀), Finset.card_pair (Ne.symm hvu)]
            exact hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm
          obtain ⟨x, hx1, hx2⟩ := h1
          obtain ⟨y, hy1, hy2⟩ := h2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx1 hx2 hy1 hy2
          have hd_lt_d0 : d < d₀ := by
            have hx_loser : x ∈ ((Finset.univ.erase t).erase u₀).erase v₀ := by
              have hxt : x ≠ t := by rcases hx1 with rfl | rfl <;> assumption
              simp [Finset.mem_erase, hxt, hx2.1, hx2.2]
            have hdx_le : inDegree G x ≤ d₀ - 1 := hG₀.2.2.2 x hx_loser
            have hdx_ge : d ≤ inDegree G x := by
              rcases hx1 with rfl | rfl
              · exact hG.2.1 ▸ inDegreeOn_le_inDegree G _ x
              · exact hG.2.2.1 ▸ inDegreeOn_le_inDegree G _ x
            have hd0_pos : 1 ≤ d₀ := by have := (Finset.mem_Icc.mp hd₀).1; omega
            omega
          have hd0_lt_d : d₀ < d := by
            have hy_loser : y ∈ ((Finset.univ.erase t).erase u).erase v := by
              have hyt : y ≠ t := by rcases hy1 with rfl | rfl <;> assumption
              simp [Finset.mem_erase, hyt, hy2.1, hy2.2]
            have hdy_le : inDegree G y ≤ d - 1 := hG.2.2.2 y hy_loser
            have hdy_ge : d₀ ≤ inDegree G y := by
              rcases hy1 with rfl | rfl
              · exact hG₀.2.1 ▸ inDegreeOn_le_inDegree G _ y
              · exact hG₀.2.2.1 ▸ inDegreeOn_le_inDegree G _ y
            have hd_pos : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
            omega
          omega
        have hu_mem : u ∈ ({u₀, v₀} : Finset V) := by rw [← hpair]; simp
        have hv_mem : v ∈ ({u₀, v₀} : Finset V) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
        rcases hu_mem with hu_eq | hu_eq <;> rcases hv_mem with hv_eq | hv_eq
        · exact absurd (hv_eq.trans hu_eq.symm) hvu
        · subst hu_eq; subst hv_eq
          exact ⟨Or.inl ⟨rfl, rfl⟩, hG.2.1.symm.trans hG₀.2.1⟩
        · subst hu_eq; subst hv_eq
          have hset : (Finset.univ \ ({u, v, t} : Finset V)) =
              Finset.univ \ ({v, u, t} : Finset V) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or]; tauto
          have hd_eq : d = d₀ := by
            rw [← hG.2.1, hset, hG₀.2.2.1]
          exact ⟨Or.inr ⟨rfl, rfl⟩, hd_eq⟩
        · exact absurd (hv_eq.trans hu_eq.symm) hvu
      have hterm_le : ∀ u ∈ Finset.univ.erase t, ∀ v ∈ (Finset.univ.erase t).erase u,
          ∀ d ∈ Finset.Icc (L + 1) U,
          (D u v d).indicator (1 : NominationProfile V → ℝ) G ≤
            (if u = u₀ ∧ v = v₀ ∧ d = d₀ then (1 : ℝ) else 0) +
            (if u = v₀ ∧ v = u₀ ∧ d = d₀ then (1 : ℝ) else 0) := by
        intro u hu v hv d hd
        by_cases hG : G ∈ D u v d
        · obtain ⟨huv, rfl⟩ := huniq u hu v hv d hd hG
          rw [Set.indicator_of_mem hG, Pi.one_apply]
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [show (0 : ℝ) ≤ if _ then 1 else 0 by positivity]
          · simp [show (0 : ℝ) ≤ if _ then 1 else 0 by positivity]
        · rw [Set.indicator_of_notMem hG]; positivity
      have hsingle : ∀ a b : V, ∀ c : ℕ,
          (∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
            ∑ d ∈ Finset.Icc (L + 1) U,
              (if u = a ∧ v = b ∧ d = c then (1 : ℝ) else 0)) ≤ 1 := by
        intro a b c
        have h1 : ∀ u v : V,
            (∑ d ∈ Finset.Icc (L + 1) U, (if u = a ∧ v = b ∧ d = c then (1 : ℝ) else 0)) ≤
              if u = a ∧ v = b then (1 : ℝ) else 0 := by
          intro u v
          by_cases huv : u = a ∧ v = b
          · simp only [huv, true_and, ite_true]
            rw [Finset.sum_ite_eq' _ c (fun _ ↦ (1 : ℝ))]
            split_ifs <;> norm_num
          · have h0 : ∀ d, (if u = a ∧ v = b ∧ d = c then (1 : ℝ) else 0) = 0 := fun d ↦
              ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ huv
            simp [h0, huv]
        have h2 : ∀ u : V,
            (∑ v ∈ (Finset.univ.erase t).erase u, (if u = a ∧ v = b then (1 : ℝ) else 0)) ≤
              if u = a then (1 : ℝ) else 0 := by
          intro u
          by_cases hua : u = a
          · subst hua
            simp only [true_and, ite_true]
            rw [Finset.sum_ite_eq' _ b (fun _ ↦ (1 : ℝ))]
            split_ifs <;> norm_num
          · simp [hua]
        calc (∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
                ∑ d ∈ Finset.Icc (L + 1) U, (if u = a ∧ v = b ∧ d = c then (1 : ℝ) else 0))
            ≤ ∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
                (if u = a ∧ v = b then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ h1 u v
          _ ≤ ∑ u ∈ Finset.univ.erase t, (if u = a then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun u _ ↦ h2 u
          _ ≤ 1 := by
              rw [Finset.sum_ite_eq' _ a (fun _ ↦ (1 : ℝ))]
              split_ifs <;> norm_num
      have hsplit_sum :
          (∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
            ∑ d ∈ Finset.Icc (L + 1) U, (D u v d).indicator (1 : NominationProfile V → ℝ) G) ≤
          (∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
            ∑ d ∈ Finset.Icc (L + 1) U, (if u = u₀ ∧ v = v₀ ∧ d = d₀ then (1 : ℝ) else 0)) +
          (∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
            ∑ d ∈ Finset.Icc (L + 1) U, (if u = v₀ ∧ v = u₀ ∧ d = d₀ then (1 : ℝ) else 0)) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
          Finset.sum_le_sum fun d hd ↦ hterm_le u hu v hv d hd
      linarith [hsplit_sum, hsingle u₀ v₀ d₀, hsingle v₀ u₀ d₀]
    · push Not at hex
      have hzero : (∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
          ∑ d ∈ Finset.Icc (L + 1) U, (D u v d).indicator (1 : NominationProfile V → ℝ) G) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
          Finset.sum_eq_zero fun d hd ↦ Set.indicator_of_notMem (hex u hu v hv d hd) _
      linarith
  -- Step 3: Exact probability factorization of `D u v d` via `iIndepFun_inDegreeOn_apriori`
  have hD_prob : ∀ u ∈ Finset.univ.erase t, ∀ v ∈ (Finset.univ.erase t).erase u,
      ∀ d : ℕ,
      μU.real (D u v d) =
        Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} *
          Bin(n - 2, halfI).real {d} ^ 2 *
          Bin(n, halfI).real {m | m ≤ d - 1} ^ (n - 2) := by
    intro u hu v hv d
    have hut : u ≠ t := (Finset.mem_erase.mp hu).1
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvt : v ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    let S : V → Finset V := fun k ↦
      if k = u ∨ k = v then Finset.univ \ {u, v, t} else Finset.univ.erase k
    let A : V → Set ℕ := fun k ↦
      if k = t then {m | (m : ℝ) ≤ (n : ℝ) / 2}
      else if k = u ∨ k = v then {d}
      else {m | m ≤ d - 1}
    have hD_eq : D u v d = ⋂ k ∈ (Finset.univ : Finset V),
        (fun G : NominationProfile V ↦ inDegreeOn G (S k) k) ⁻¹' A k := by
      ext G
      simp only [D, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, Set.mem_preimage,
        forall_true_left]
      constructor
      · rintro ⟨hdt, hdu, hdv, hlosers⟩ k
        simp only [S, A]
        by_cases hkt : k = t
        · subst hkt
          simp only [ite_true, hut.symm, hvt.symm, or_self, ite_false]
          simpa [← inDegree_eq_inDegreeOn_erase] using hdt
        · by_cases hku : k = u
          · subst hku; simp [hut, hdu]
          · by_cases hkv : k = v
            · subst hkv; simp [hvt, hdv]
            · simp only [hkt, hku, hkv, or_self, ite_false]
              have hk_mem : k ∈ ((Finset.univ.erase t).erase u).erase v := by
                simp [Finset.mem_erase, hkt, hku, hkv]
              simpa [← inDegree_eq_inDegreeOn_erase] using hlosers k hk_mem
      · intro hall
        refine ⟨?_, ?_, ?_, ?_⟩
        · have ht_val := hall t
          simp only [S, A, ite_true, hut.symm, hvt.symm, or_self, ite_false] at ht_val
          simpa [← inDegree_eq_inDegreeOn_erase] using ht_val
        · have hu_val := hall u
          simp only [S, A, hut, ite_false, true_or, ite_true] at hu_val
          exact hu_val
        · have hv_val := hall v
          simp only [S, A, hvt, ite_false, or_true, ite_true] at hv_val
          exact hv_val
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          have hk_val := hall k
          simp only [S, A, hk.1, hk.2.1, hk.2.2, or_self, ite_false] at hk_val
          simpa [← inDegree_eq_inDegreeOn_erase] using hk_val
    have hμU_eq : μU = aprioriPopularityMeasure (fun _ : V ↦ halfI) := uniformMeasure_eq_apriori _
    have hind := iIndepFun_inDegreeOn_apriori (V := V) (fun _ : V ↦ halfI) S
    have hprod_enn : μU (D u v d) = ∏ k ∈ (Finset.univ : Finset V),
        μU ((fun G : NominationProfile V ↦ inDegreeOn G (S k) k) ⁻¹' A k) := by
      rw [hD_eq, hμU_eq]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
        (fun _ _ ↦ MeasurableSet.of_discrete)
    rw [measureReal_def, hprod_enn, ENNReal.toReal_prod]
    set f : V → ℝ :=
      fun k ↦ (μU ((fun G : NominationProfile V ↦ inDegreeOn G (S k) k) ⁻¹' A k)).toReal
    have ht_mem : t ∈ (Finset.univ : Finset V) := Finset.mem_univ t
    have hu_mem : u ∈ Finset.univ.erase t := hu
    have hv_mem : v ∈ (Finset.univ.erase t).erase u := hv
    rw [← Finset.mul_prod_erase Finset.univ f ht_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase t) f hu_mem,
        ← Finset.mul_prod_erase ((Finset.univ.erase t).erase u) f hv_mem]
    have hcard_uvt : (Finset.univ \ ({u, v, t} : Finset V)).card = n - 2 := by
      have hsub : ({u, v, t} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard]
      have hcard3 : ({u, v, t} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hvt]
        simp [Ne.symm hvu, hut]
      omega
    have hft : f t = Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} := by
      have hlaw := hasLaw_inDegree_apriori (V := V) (fun _ : V ↦ halfI) t
      simp only [f, S, A, ite_true, hut.symm, hvt.symm, or_self, ite_false]
      rw [hμU_eq, ← hlaw.map_eq, measureReal_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      congr 2; ext G; simp [inDegree_eq_inDegreeOn_erase]
    have hfu : f u = Bin(n - 2, halfI).real {d} := by
      have hu_nmem : u ∉ Finset.univ \ ({u, v, t} : Finset V) := by simp
      have hlaw := hasLaw_inDegreeOn_apriori (V := V) (fun _ : V ↦ halfI) u _ hu_nmem
      rw [hcard_uvt] at hlaw
      simp only [f, S, A, hut, ite_false, true_or, ite_true]
      rw [hμU_eq, ← hlaw.map_eq, measureReal_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hfv : f v = Bin(n - 2, halfI).real {d} := by
      have hv_nmem : v ∉ Finset.univ \ ({u, v, t} : Finset V) := by simp
      have hlaw := hasLaw_inDegreeOn_apriori (V := V) (fun _ : V ↦ halfI) v _ hv_nmem
      rw [hcard_uvt] at hlaw
      simp only [f, S, A, hvt, ite_false, or_true, ite_true]
      rw [hμU_eq, ← hlaw.map_eq, measureReal_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hfrest : ∀ k ∈ ((Finset.univ.erase t).erase u).erase v,
        f k = Bin(n, halfI).real {m | m ≤ d - 1} := by
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have hlaw := hasLaw_inDegree_apriori (V := V) (fun _ : V ↦ halfI) k
      simp only [f, S, A, hk.1, hk.2.1, hk.2.2, or_self, ite_false]
      rw [hμU_eq, ← hlaw.map_eq, measureReal_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      congr 2; ext G; simp [inDegree_eq_inDegreeOn_erase]
    have hcard_rest : (((Finset.univ.erase t).erase u).erase v).card = n - 2 := by
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu,
        Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard]
      omega
    rw [hft, hfu, hfv, Finset.prod_congr rfl hfrest, Finset.prod_const, hcard_rest]
    ring
  -- Step 4: Integrate the pointwise lower bound to obtain eq:D
  have hpt : ∀ G : NominationProfile V,
      ((1 / 2 : ℝ) * ((L : ℝ) - (n : ℝ) / 2)) *
        (∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
          ∑ d ∈ Finset.Icc (L + 1) U, (D u v d).indicator (1 : NominationProfile V → ℝ) G) ≤
      (additiveApprox (avd t) G : ℝ) := by
    intro G
    by_cases hex : ∃ u ∈ Finset.univ.erase t, ∃ v ∈ (Finset.univ.erase t).erase u,
        ∃ d ∈ Finset.Icc (L + 1) U, G ∈ D u v d
    · obtain ⟨u₀, hu₀, v₀, hv₀, d₀, hd₀, hG₀⟩ := hex
      have hloss := hD_loss u₀ hu₀ v₀ hv₀ d₀ hd₀ G hG₀
      have hov := hD_overlap G
      have hLn_nn : 0 ≤ (L : ℝ) - (n : ℝ) / 2 := by linarith
      nlinarith only [hloss, hov, hLn_nn]
    · push Not at hex
      have hzero : (∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
          ∑ d ∈ Finset.Icc (L + 1) U, (D u v d).indicator (1 : NominationProfile V → ℝ) G) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
          Finset.sum_eq_zero fun d hd ↦ Set.indicator_of_notMem (hex u hu v hv d hd) _
      rw [hzero, mul_zero]
      exact Nat.cast_nonneg _
  have heqD :
      ((1 / 2 : ℝ) * ((L : ℝ) - (n : ℝ) / 2)) *
        (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
          ∑ d ∈ Finset.Icc (L + 1) U,
            Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} *
              Bin(n - 2, halfI).real {d} ^ 2 *
              Bin(n, halfI).real {m | m ≤ d - 1} ^ (n - 2)) ≤
      expectedAdditiveApprox μU (avd t) := by
    rw [expectedAdditiveApprox_eq_integral]
    have hint := integral_mono (μ := μU) Integrable.of_finite Integrable.of_finite hpt
    refine le_trans ?_ hint
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hsum_uv :
        (∑ u ∈ Finset.univ.erase t,
          ∫ G, (∑ v ∈ (Finset.univ.erase t).erase u,
            ∑ d ∈ Finset.Icc (L + 1) U, (D u v d).indicator (1 : NominationProfile V → ℝ) G) ∂μU) =
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
          ∑ d ∈ Finset.Icc (L + 1) U,
            Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} *
              Bin(n - 2, halfI).real {d} ^ 2 *
              Bin(n, halfI).real {m | m ≤ d - 1} ^ (n - 2) := by
      have hinner : ∀ u ∈ Finset.univ.erase t,
          (∫ G, (∑ v ∈ (Finset.univ.erase t).erase u,
            ∑ d ∈ Finset.Icc (L + 1) U, (D u v d).indicator (1 : NominationProfile V → ℝ) G) ∂μU) =
          ((n - 1 : ℕ) : ℝ) *
            ∑ d ∈ Finset.Icc (L + 1) U,
              Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} *
                Bin(n - 2, halfI).real {d} ^ 2 *
                Bin(n, halfI).real {m | m ≤ d - 1} ^ (n - 2) := by
        intro u hu
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        have hinner_v : ∀ v ∈ (Finset.univ.erase t).erase u,
            (∫ G, (∑ d ∈ Finset.Icc (L + 1) U,
              (D u v d).indicator (1 : NominationProfile V → ℝ) G) ∂μU) =
            ∑ d ∈ Finset.Icc (L + 1) U,
              Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} *
                Bin(n - 2, halfI).real {d} ^ 2 *
                Bin(n, halfI).real {m | m ≤ d - 1} ^ (n - 2) := by
          intro v hv
          rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [integral_indicator_one MeasurableSet.of_discrete, hD_prob u hu v hv d]
        rw [Finset.sum_congr rfl hinner_v, Finset.sum_const, Finset.card_erase_of_mem hu,
          Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard, nsmul_eq_mul]
        simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard, nsmul_eq_mul]
      simp [mul_assoc]
    rw [hsum_uv]
  -- Step 5: Lower-bound each summand for `d ∈ [L + 1, U]` and combine Lemmas 14, 16, 19, 20
  have hterm_ge : ∀ d ∈ Finset.Icc (L + 1) U,
      (1 / 2 : ℝ) * ((2 / 3 : ℝ) * (((2 * (L : ℝ) - (n : ℝ)) / (n : ℝ)) *
          (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)))) ^ 2 * (1 / Real.exp 1) ≤
        Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} *
          Bin(n - 2, halfI).real {d} ^ 2 *
          Bin(n, halfI).real {m | m ≤ d - 1} ^ (n - 2) := by
    intro d hd
    have hd_lo : L + 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_hi : d ≤ U := (Finset.mem_Icc.mp hd).2
    have hhalf := binomial_half_real_le_half_ge_half n
    have hB2 := binomial_sub_two_half_eq_ge hn hd_hi
    have hstep2 := binomial_half_eq_ge_mul_ge (n := n) (x := d) (by omega) (by omega)
    have hU1 : 1 ≤ U := by
      have : 1 ≤ L := by
        have : (1 : ℝ) ≤ (L : ℝ) := by linarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ) / 6)]
        exact_mod_cast this
      omega
    have hge_d : 1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6) ≤
        Bin(n, halfI).real {m | d ≤ m} := by
      have hsub : {m : ℕ | U ≤ m} ⊆ {m : ℕ | d ≤ m} := fun m hm ↦ le_trans hd_hi hm
      exact (le_of_lt (binomial_ge_lbU_gt hU1)).trans (measureReal_mono hsub)
    have hBd_ge : ((2 / 3 : ℝ) * (((2 * (L : ℝ) - (n : ℝ)) / (n : ℝ)) *
        (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)))) ≤
        Bin(n - 2, halfI).real {d} := by
      have h1 : (((2 * (L : ℝ) - (n : ℝ)) / (n : ℝ)) *
          (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6))) ≤ Bin(n, halfI).real {d} :=
        (mul_le_mul_of_nonneg_left hge_d (div_nonneg (by linarith) hn_pos.le)).trans hstep2
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans hB2
    have hlos_ge : 1 / Real.exp 1 ≤ Bin(n, halfI).real {m | m ≤ d - 1} ^ (n - 2) := by
      have h1 : 1 - 1 / ((n : ℝ) * Real.sqrt 2) ≤ Bin(n, halfI).real {m | m ≤ d - 1} := by
        have hcompl : {m : ℕ | m ≤ d - 1} = {m : ℕ | d - 1 < m}ᶜ := by
          ext m; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
        rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
        have hsub : {m : ℕ | d - 1 < m} ⊆ {m : ℕ | L < m} := by
          intro m hm; simp only [Set.mem_ofPred_eq] at hm ⊢; omega
        have hlt := (measureReal_mono hsub).trans_lt (binomial_gt_lbL_lt (n := n) (by omega))
        linarith
      have hbase_nn : 0 ≤ 1 - 1 / ((n : ℝ) * Real.sqrt 2) := by
        have : 1 / ((n : ℝ) * Real.sqrt 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
          nlinarith
        linarith
      exact (one_sub_inv_nsqrt2_pow_ge_inv_exp hn).trans (pow_le_pow_left₀ hbase_nn h1 _)
    have hB2_sq : ((2 / 3 : ℝ) * (((2 * (L : ℝ) - (n : ℝ)) / (n : ℝ)) *
        (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)))) ^ 2 ≤
        Bin(n - 2, halfI).real {d} ^ 2 :=
      pow_le_pow_left₀
        (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (by linarith) hn_pos.le) (by positivity)))
        hBd_ge 2
    exact mul_le_mul (mul_le_mul hhalf hB2_sq (by positivity) (by positivity)) hlos_ge
      (by positivity) (by positivity)
  have hcard_Icc : ((Finset.Icc (L + 1) U).card : ℝ) = (U : ℝ) - (L : ℝ) := by
    rw [Nat.card_Icc]
    have h1 : U + 1 - (L + 1) = U - L := by omega
    rw [h1, Nat.cast_sub hLU]
  have hsum_d_ge :
      ((U : ℝ) - (L : ℝ)) *
        ((1 / 2 : ℝ) * ((2 / 3 : ℝ) * (((2 * (L : ℝ) - (n : ℝ)) / (n : ℝ)) *
          (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)))) ^ 2 * (1 / Real.exp 1)) ≤
      ∑ d ∈ Finset.Icc (L + 1) U,
        Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} *
          Bin(n - 2, halfI).real {d} ^ 2 *
          Bin(n, halfI).real {m | m ≤ d - 1} ^ (n - 2) := by
    calc ((U : ℝ) - (L : ℝ)) *
            ((1 / 2 : ℝ) * ((2 / 3 : ℝ) * (((2 * (L : ℝ) - (n : ℝ)) / (n : ℝ)) *
              (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)))) ^ 2 * (1 / Real.exp 1))
        = ∑ _d ∈ Finset.Icc (L + 1) U,
            ((1 / 2 : ℝ) * ((2 / 3 : ℝ) * (((2 * (L : ℝ) - (n : ℝ)) / (n : ℝ)) *
              (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)))) ^ 2 * (1 / Real.exp 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
      _ ≤ ∑ d ∈ Finset.Icc (L + 1) U,
            Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} *
              Bin(n - 2, halfI).real {d} ^ 2 *
              Bin(n, halfI).real {m | m ≤ d - 1} ^ (n - 2) :=
          Finset.sum_le_sum hterm_ge
  -- Combine all algebraic factors into `(1 / (6561 * e^5 * √6)) * Real.log n`
  have hmain_alg :
      (1 / (6561 * (Real.exp 1) ^ 5 * Real.sqrt 6)) * Real.log (n : ℝ) ≤
      ((1 / 2 : ℝ) * ((L : ℝ) - (n : ℝ) / 2)) *
        (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
          (((U : ℝ) - (L : ℝ)) *
            ((1 / 2 : ℝ) * ((2 / 3 : ℝ) * (((2 * (L : ℝ) - (n : ℝ)) / (n : ℝ)) *
              (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)))) ^ 2 * (1 / Real.exp 1)))) := by
    have hL3 : (Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6)) ^ 3 ≤ ((L : ℝ) - (n : ℝ) / 2) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [hL_ge]) 3
    have hnn1 : (2 / 3 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; nlinarith only [hnr]
    have hUL_nn : 0 ≤ (1 / 6 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by positivity
    have hprod_LU :
        ((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (36 * Real.sqrt 6) ≤
          ((L : ℝ) - (n : ℝ) / 2) ^ 3 * ((U : ℝ) - (L : ℝ)) := by
      have heq_sq :
          (Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6)) ^ 3 *
            ((1 / 6 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) =
          ((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (36 * Real.sqrt 6) := by
        have h1 : (Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6)) ^ 3 =
            ((n : ℝ) * Real.log (n : ℝ) / 6) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
          rw [pow_succ, Real.sq_sqrt (by positivity)]
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le]
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hlog_pos),
          ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6))]
        nlinarith only [hsqn, hn_pos, hlog_pos]
      rw [← heq_sq]
      exact mul_le_mul hL3 hUL_ge hUL_nn (pow_nonneg (by linarith) 3)
    have hsimp_rhs :
        ((1 / 2 : ℝ) * ((L : ℝ) - (n : ℝ) / 2)) *
          (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
            (((U : ℝ) - (L : ℝ)) *
              ((1 / 2 : ℝ) * ((2 / 3 : ℝ) * (((2 * (L : ℝ) - (n : ℝ)) / (n : ℝ)) *
                (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)))) ^ 2 * (1 / Real.exp 1)))) =
        (((L : ℝ) - (n : ℝ) / 2) ^ 3 * ((U : ℝ) - (L : ℝ))) *
          ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
          (4 / (9 * 54 * (Real.exp 1) ^ 5 * (n : ℝ) ^ 4)) := by
      have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have h2L : 2 * (L : ℝ) - (n : ℝ) = 2 * ((L : ℝ) - (n : ℝ) / 2) := by ring
      rw [h2L]
      field_simp [ne_of_gt hn_pos, ne_of_gt (Real.exp_pos 1),
        ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6))]
      rw [show (Real.sqrt 6) ^ 2 = 6 from hsq6]
      ring
    rw [hsimp_rhs]
    have hstep_mul :
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (36 * Real.sqrt 6)) * ((2 / 3 : ℝ) * (n : ℝ) ^ 2) *
          (4 / (9 * 54 * (Real.exp 1) ^ 5 * (n : ℝ) ^ 4)) ≤
        (((L : ℝ) - (n : ℝ) / 2) ^ 3 * ((U : ℝ) - (L : ℝ))) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
          (4 / (9 * 54 * (Real.exp 1) ^ 5 * (n : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hprod_LU hnn1 (by positivity)
          (mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)))
        (by positivity)
    refine le_trans ?_ hstep_mul
    have heq_const :
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) / (36 * Real.sqrt 6)) * ((2 / 3 : ℝ) * (n : ℝ) ^ 2) *
          (4 / (9 * 54 * (Real.exp 1) ^ 5 * (n : ℝ) ^ 4)) =
        (1 / (6561 * (Real.exp 1) ^ 5 * Real.sqrt 6)) * Real.log (n : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt (Real.exp_pos 1),
        ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6))]
      ring
    rw [heq_const]
  exact hmain_alg.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_d_ge (by positivity)) (by linarith)).trans heqD)

/-- **Theorem 13 (`\label{thm:lb-uniform}`, `main.tex:818-984`)**:
When applied on uniform instances with `p = 1/2`, the AVD mechanism has expected additive
approximation `Ω(ln n)` for every choice of default node. -/
theorem avd_uniform_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (t : Fin (n + 1)),
        c * Real.log (n : ℝ) ≤ expectedAdditiveApprox (uniformMeasure halfI) (avd t) := by
  refine ⟨1 / (6561 * (Real.exp 1) ^ 5 * Real.sqrt 6), by positivity, 5000, fun n hn t ↦ ?_⟩
  have h := avd_uniform_expectedAdditiveApprox_ge (V := Fin (n + 1)) (by simp [hn]) t
  simpa using h

end

end Papers.arxiv_2102_09002
