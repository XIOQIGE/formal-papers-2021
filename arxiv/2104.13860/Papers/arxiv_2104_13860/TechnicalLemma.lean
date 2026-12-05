module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2104_13860.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_13860.Chernoff

/-!
# Combinatorial domination lemma (Section 4)

This module proves the probabilistic heart of Section 4 of Dębski, Piecyk, and Rzążewski
(`arXiv:2104.13860`): Claim `claim_manyThreats` (`main.tex:602-652`), Claim `claim_Domination`
(`main.tex:656-668`), and Lemma `lemma_technical` (`main.tex:560-571`), together with the
generalized `q`-colorable closed-ball version (`lemma_technical_general`) consumed directly by
branching rule B4 in `Diam2Algorithm.lean` for both `K₃` and `C₅`.

## Main definitions

* `Papers.arxiv_2104_13860.technicalThreshold`, `technicalConst`: explicit threshold
  $n_0(q) = (300 q)^6$ and absolute constant $K(q) = 2 n_0(q)$.
* `Papers.arxiv_2104_13860.Threatens`: the threat relation between vertices of a color class
  $A$ with respect to witness maps $x_{uw}$, $f$, and $\widetilde{S} \subseteq N(v_a)$.

## Main results

* `Papers.arxiv_2104_13860.claim_manyThreats_general`,
  `Papers.arxiv_2104_13860.claim_manyThreats`: Claim `claim_manyThreats` (`main.tex:602-605`).
* `Papers.arxiv_2104_13860.claim_Domination`: Claim `claim_Domination` (`main.tex:656-659`).
* `Papers.arxiv_2104_13860.lemma_technical_general`,
  `Papers.arxiv_2104_13860.lemma_technical_closed`: closed-2-ball domination lemma for all
  `q ≥ 3` and `n ≥ 2`.
* `Papers.arxiv_2104_13860.lemma_technical`: exact statement of Lemma `lemma_technical`
  (`main.tex:560-571`).
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Probability.PMF
open scoped NNReal ENNReal

/-- Explicit large-`n` threshold $n_0(q) = (300 q)^6$ for the probabilistic argument. -/
@[expose] def technicalThreshold (q : ℕ) : ℕ :=
  (300 * q) ^ 6

/-- Explicit absolute constant $K(q) = 2 (300 q)^6$ for the `q`-colorable technical lemma. -/
@[expose] def technicalConst (q : ℕ) : ℕ :=
  2 * technicalThreshold q

/-- Given witness functions `x : V → V → V` (choosing $x_{uw} \in N[u] \cap N[w]$ whenever
nonempty) and `f : V → V` (choosing $f(y) \in N[y] \cap N(v_a)$ for $y \in N^{\le 2}(v_a)$),
vertex `u` *threatens* `w` with respect to `S̃` (`main.tex:593-598`). -/
def Threatens {V : Type*} (G : SimpleGraph V) (v_a : V) (x : V → V → V) (f : V → V)
    (Stilde : Set V) (u w : V) : Prop :=
  (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty ∧
    x u w ∈ openBall G 2 v_a ∧ f (x u w) ∈ Stilde

/-! ### Auxiliary probability, counting, and real-arithmetic helpers -/

section ProbHelpers

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hx : p x <;> simp [hx]

private theorem ncard_eq_filter_card {α : Type*} [Fintype α] (s : Set α)
    [DecidablePred (· ∈ s)] :
    s.ncard = (Finset.univ.filter (fun x => x ∈ s)).card := by
  rw [Set.ncard_eq_toFinset_card' s]
  congr 1
  ext x
  simp

private noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have hp1 : (p : ℝ≥0∞) ≤ 1 := by exact_mod_cast hp
    exact add_tsub_cancel_of_le hp1)

private theorem coinPMF_toReal_true (p : ℝ≥0) (hp : p ≤ 1) :
    (coinPMF p hp true).toReal = (p : ℝ) := by
  simp [coinPMF]

private theorem coinPMF_toReal_false (p : ℝ≥0) (hp : p ≤ 1) :
    (coinPMF p hp false).toReal = 1 - (p : ℝ) := by
  have hp1 : (p : ℝ≥0∞) ≤ 1 := by exact_mod_cast hp
  simp only [coinPMF, PMF.ofFintype_apply, Bool.false_eq_true, ite_false]
  rw [ENNReal.toReal_sub_of_le hp1 ENNReal.one_ne_top]
  simp

private theorem pmf_exists_not_mem_union {α β : Type*} (μ : PMF α) (E₀ : Set α)
    (J : Finset β) (E : β → Set α)
    (hsum : (μ.toOuterMeasure E₀).toReal + ∑ j ∈ J, (μ.toOuterMeasure (E j)).toReal < 1) :
    ∃ a : α, a ∉ E₀ ∧ ∀ j ∈ J, a ∉ E j := by
  let U : Set α := E₀ ∪ ⋃ j ∈ J, E j
  have hle_enn : μ.toOuterMeasure U ≤ μ.toOuterMeasure E₀ + ∑ j ∈ J, μ.toOuterMeasure (E j) := by
    calc μ.toOuterMeasure U
        ≤ μ.toOuterMeasure E₀ + μ.toOuterMeasure (⋃ j ∈ J, E j) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ μ.toOuterMeasure E₀ + ∑ j ∈ J, μ.toOuterMeasure (E j) :=
          add_le_add_right (MeasureTheory.measure_biUnion_finset_le J E) _
  have hfin_sum : (∑ j ∈ J, μ.toOuterMeasure (E j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => toOuterMeasure_ne_top μ (E j)
  have hle_real : (μ.toOuterMeasure U).toReal ≤
      (μ.toOuterMeasure E₀).toReal + ∑ j ∈ J, (μ.toOuterMeasure (E j)).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top μ E₀, hfin_sum⟩)
      hle_enn
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top μ E₀) hfin_sum,
      ENNReal.toReal_sum (fun j _ => toOuterMeasure_ne_top μ (E j))] at h1
    exact h1
  have hpos : 0 < (μ.toOuterMeasure Uᶜ).toReal := by
    have hadd := toOuterMeasure_toReal_add_compl μ U
    linarith
  obtain ⟨a, ha, _⟩ := (toOuterMeasure_toReal_pos_iff μ Uᶜ).mp hpos
  simp only [U, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at ha
  exact ⟨a, ha.1, fun j hj => ha.2 j hj⟩

private def sampleSet {α : Type*} (N : Finset α) (ω : N → Bool) : Finset α :=
  N.attach.filter (fun y => ω y = true) |>.map ⟨Subtype.val, Subtype.val_injective⟩

private theorem pmf_pi_coin_forall_false {ι : Type*} [Fintype ι]
    (p : ℝ≥0) (hp : p ≤ 1) (T : Finset ι) :
    ((pi fun _ : ι => coinPMF p hp).toOuterMeasure
      {ω : ι → Bool | ∀ i ∈ T, ω i = false}).toReal = (1 - (p : ℝ)) ^ T.card := by
  classical
  rw [toOuterMeasure_apply_toReal]
  trans ∑ ω : ι → Bool, ∏ i : ι,
      (if i ∈ T then (if ω i = false then (coinPMF p hp false).toReal else 0)
        else (coinPMF p hp (ω i)).toReal)
  · refine Finset.sum_congr rfl fun ω _ => ?_
    have hpi : ((pi fun _ : ι => coinPMF p hp) ω).toReal =
        ∏ i : ι, (coinPMF p hp (ω i)).toReal := by
      simp only [pi_apply, ENNReal.toReal_prod]
    by_cases hω : ω ∈ {ω : ι → Bool | ∀ i ∈ T, ω i = false}
    · simp only [hω, ite_true, hpi]
      have hω' : ∀ i ∈ T, ω i = false := Set.mem_ofPred_eq.mp hω
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ T <;> simp [hi, hω']
    · simp only [hω, ite_false]
      have hω' : ¬ ∀ i ∈ T, ω i = false := fun h => hω (Set.mem_ofPred_eq.mpr h)
      push Not at hω'
      obtain ⟨i₀, hi₀, hne⟩ := hω'
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hne])
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
    if i ∈ T then (if b = false then (coinPMF p hp false).toReal else 0)
    else (coinPMF p hp b).toReal)]
  have hcoord : ∀ i : ι,
      (∑ b : Bool, if i ∈ T then (if b = false then (coinPMF p hp false).toReal else 0)
        else (coinPMF p hp b).toReal) =
        if i ∈ T then 1 - (p : ℝ) else 1 := by
    intro i
    by_cases hi : i ∈ T
    · simp only [hi, ite_true, Fintype.sum_bool, Bool.true_eq_false, ite_false, zero_add,
        coinPMF_toReal_false]
    · simp only [hi, ite_false, Fintype.sum_bool, coinPMF_toReal_true, coinPMF_toReal_false]
      ring
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  simp

private theorem rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_two_third_eq_sq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_one_sixth_pow_six {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 6 : ℝ)) ^ 6 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_one_sixth_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 6 : ℝ)) ^ 2 = x ^ (1 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem log_le_six_mul_rpow_sixth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 6 * x ^ (1 / 6 : ℝ) := by
  have hy : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hx _
  have hpow : (x ^ (1 / 6 : ℝ)) ^ 6 = x := rpow_one_sixth_pow_six hx.le
  have hlog : Real.log x = 6 * Real.log (x ^ (1 / 6 : ℝ)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]
    norm_num
  have hle : Real.log (x ^ (1 / 6 : ℝ)) ≤ x ^ (1 / 6 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hy
  linarith

private theorem ptilde_le_one {q n : ℕ} (hq : 3 ≤ q) (hn : technicalThreshold q ≤ n) :
    (50 * (q : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < technicalThreshold q := by rw [technicalThreshold]; positivity
    exact_mod_cast lt_of_lt_of_le this hn
  have hbase : (300 * (q : ℝ)) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hpow : (300 * (q : ℝ)) ^ 6 ≤ (n : ℝ) := by
      have hcast : ((300 * q) ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa [Nat.cast_pow, Nat.cast_mul] using hcast
    have h6 : (300 * (q : ℝ)) ^ 6 ≤ ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 6 := by
      rw [rpow_one_sixth_pow_six hn_pos.le]
      exact hpow
    have hy0 : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
    by_contra hlt
    push Not at hlt
    have : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 6 < (300 * (q : ℝ)) ^ 6 :=
      pow_lt_pow_left₀ hlt hy0 (by decide)
    linarith
  have hlog : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := log_le_six_mul_rpow_sixth hn_pos
  have hprod : 50 * (q : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    calc 50 * (q : ℝ) * Real.log (n : ℝ)
        ≤ 50 * (q : ℝ) * (6 * (n : ℝ) ^ (1 / 6 : ℝ)) := by nlinarith
      _ = (300 * (q : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by ring
      _ = (n : ℝ) ^ (1 / 3 : ℝ) := rpow_one_sixth_sq hn_pos.le
  have hrpos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.rpow_neg hn_pos.le]
  calc 50 * (q : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * Real.log (n : ℝ)
      = (50 * (q : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ (1 / 3 : ℝ) := by ring
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) :=
        div_le_div_of_nonneg_right hprod hrpos.le
    _ = 1 := div_self hrpos.ne'

private theorem rpow_one_third_ge {q n : ℕ} (hq : 3 ≤ q) (hn : technicalThreshold q ≤ n) :
    (300 * (q : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < technicalThreshold q := by rw [technicalThreshold]; positivity
    exact_mod_cast lt_of_lt_of_le this hn
  have hpow : ((300 * (q : ℝ)) ^ 2) ^ 3 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [rpow_one_third_cube hn_pos.le, ← pow_mul]
    have hcast : ((300 * q) ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa [Nat.cast_pow, Nat.cast_mul] using hcast
  by_contra hlt
  push Not at hlt
  have : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < ((300 * (q : ℝ)) ^ 2) ^ 3 :=
    pow_lt_pow_left₀ hlt (by positivity) (by decide)
  linarith

end ProbHelpers

/-! ### Core deterministic helpers for `claim_manyThreats` and `claim_Domination` -/

section ThreatSetup

variable {V : Type*}

/-- If `u` threatens `w` with respect to `S̃ ⊆ N(v_a)` and `u ∈ S ⊆ A` (where `A` is an
independent set containing `v_a, u, w`), then `w` is dominated by
`S ∪ S̃ ∪ (N(S) ∩ N(S̃))` (`main.tex:599`). -/
theorem threatens_implies_dominated {G : SimpleGraph V} {A S Stilde : Set V}
    {v_a : V} {x : V → V → V} {f : V → V}
    (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hx : ∀ u w, (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty →
      x u w ∈ closedNeighborhood G u ∩ closedNeighborhood G w)
    (hf : ∀ y ∈ openBall G 2 v_a, f y ∈ closedNeighborhood G y ∩ openNeighborhood G v_a)
    (hSA : S ⊆ A)
    {u w : V} (huS : u ∈ S) (hwA : w ∈ A) (hth : Threatens G v_a x f Stilde u w) :
    w ∈ setClosedNeighborhood G
      (S ∪ Stilde ∪ (setOpenNeighborhood G S ∩ setOpenNeighborhood G Stilde)) := by
  rw [mem_setClosedNeighborhood]
  by_cases huw : u = w
  · exact Or.inl (Or.inl (Or.inl (huw ▸ huS)))
  · obtain ⟨hne, hxball, hfx⟩ := hth
    have hxmem := hx u w hne
    have huA : u ∈ A := hSA huS
    have hxu_adj : G.Adj u (x u w) := by
      rcases mem_closedNeighborhood.mp hxmem.1 with h | h
      · exact h
      · exfalso
        rcases mem_closedNeighborhood.mp hxmem.2 with h' | h'
        · exact hind w hwA u huA (h ▸ h')
        · exact huw (h.symm.trans h')
    have hxw_adj : G.Adj (x u w) w := by
      rcases mem_closedNeighborhood.mp hxmem.2 with h | h
      · exact G.symm.symm _ _ h
      · exfalso
        exact hind u huA w hwA (h ▸ hxu_adj)
    have hfx_mem := hf (x u w) hxball
    right
    refine ⟨x u w, ?_, hxw_adj⟩
    by_cases hxSt : x u w ∈ Stilde
    · exact Or.inl (Or.inr hxSt)
    · right
      have hxnotS : x u w ∉ S := fun hxS => hind u huA (x u w) (hSA hxS) hxu_adj
      have hfx_adj : G.Adj (f (x u w)) (x u w) := by
        rcases mem_closedNeighborhood.mp hfx_mem.1 with h | h
        · exact G.symm.symm _ _ h
        · exact absurd (h ▸ hfx) hxSt
      exact ⟨mem_setOpenNeighborhood.mpr ⟨⟨u, huS, hxu_adj⟩, hxnotS⟩,
        mem_setOpenNeighborhood.mpr ⟨⟨f (x u w), hfx, hfx_adj⟩, hxSt⟩⟩

/-- Existence of a most-frequent color class `A = φ⁻¹(a)` with `|V| ≤ q * |A|`. -/
theorem exists_most_frequent_color [Fintype V] {q : ℕ} (hq : 0 < q) (φ : V → Fin q) :
    ∃ a : Fin q, Fintype.card V ≤ q * (Finset.univ.filter (fun v => φ v = a)).card := by
  classical
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
    (fun c => (Finset.univ.filter (fun v => φ v = c)).card) hne
  refine ⟨a, ?_⟩
  have hsum : Fintype.card V =
      ∑ c : Fin q, (Finset.univ.filter (fun v => φ v = c)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  calc Fintype.card V = ∑ c : Fin q, (Finset.univ.filter (fun v => φ v = c)).card := hsum
    _ ≤ ∑ _c : Fin q, (Finset.univ.filter (fun v => φ v = a)).card :=
        Finset.sum_le_sum fun c _ => ha_max c (Finset.mem_univ c)
    _ = q * (Finset.univ.filter (fun v => φ v = a)).card := by simp

end ThreatSetup

/-! ### Claim `claim_manyThreats` and Claim `claim_Domination` -/

section MainClaims

variable {V : Type*} [Fintype V]

private theorem threat_failure_prob_le {q : ℕ} (hq : 3 ≤ q) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hAcard : Fintype.card V ≤ q * A.card) (hn : technicalThreshold q ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    (hball : ∀ v : V,
      (Fintype.card V : ℝ) - (1 / (4 * (q : ℝ) ^ 2)) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
        ((closedBall G 2 v).ncard : ℝ))
    (hcommon : ∀ u v : V, u ≠ v →
      ({w : V | ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z}.ncard : ℝ) ≤
        (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {v_a : V} (hva : v_a ∈ A) (x : V → V → V)
    (hx : ∀ u w, (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty →
      x u w ∈ closedNeighborhood G u ∩ closedNeighborhood G w)
    (f : V → V)
    (hf : ∀ y ∈ openBall G 2 v_a, f y ∈ closedNeighborhood G y ∩ openNeighborhood G v_a)
    (pNN : ℝ≥0) (hpNN_le : pNN ≤ 1)
    (hpEq : (pNN : ℝ) = (50 * (q : ℝ)) * (Fintype.card V : ℝ) ^ (-(1 / 3 : ℝ)) *
      Real.log (Fintype.card V : ℝ))
    {w : V} (hwA : w ∈ A)
    (hw_bad : ({u : V | u ∈ A ∧ ∃ z, z ∉ closedBall G 2 v_a ∧ G.Adj w z ∧ G.Adj z u}.ncard : ℝ) <
      (A.card : ℝ) / 2) :
    ((pi fun _ : G.neighborFinset v_a => coinPMF pNN hpNN_le).toOuterMeasure
      {ω : G.neighborFinset v_a → Bool |
        ({u : V | u ∈ A ∧
          Threatens G v_a x f (sampleSet (G.neighborFinset v_a) ω : Set V) u w}.ncard : ℝ) <
        8 * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) * Real.log (Fintype.card V : ℝ)}).toReal ≤
      (Fintype.card V : ℝ) ^ (-2 : ℤ) := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < technicalThreshold q := by rw [technicalThreshold]; positivity
    exact_mod_cast lt_of_lt_of_le this hn
  have hn_ge2 : (2 : ℝ) ≤ n := by
    have h1 : 2 ≤ technicalThreshold q := by
      rw [technicalThreshold]
      calc 2 ≤ 300 * 3 := by omega
        _ ≤ 300 * q := Nat.mul_le_mul_left 300 hq
        _ ≤ (300 * q) ^ 6 := Nat.le_self_pow (by decide) _
    exact_mod_cast h1.trans hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hA_ge : (n : ℝ) / (q : ℝ) ≤ (A.card : ℝ) := by
    rw [div_le_iff₀ hq_pos]
    have : (n : ℝ) ≤ (q : ℝ) * (A.card : ℝ) := by exact_mod_cast hAcard
    linarith
  let B : Finset V := Finset.univ.filter (fun z => z ∉ closedBall G 2 v_a)
  let badNeighbors (v : V) : Finset V := A.filter (fun u => ∃ z ∈ B, G.Adj v z ∧ G.Adj z u)
  let Nva : Finset V := G.neighborFinset v_a
  let μ := pi fun _ : Nva => coinPMF pNN hpNN_le
  let pReal : ℝ := (pNN : ℝ)
  have hpReal_nn : 0 ≤ pReal := pNN.2
  let Uw : Finset V := A.filter (fun u => u ≠ w ∧ u ∈ closedBall G 2 w ∧ u ∉ badNeighbors w)
  have hUw_card : (24 / (50 * (q : ℝ))) * (n : ℝ) ≤ (Uw.card : ℝ) := by
    have hcover : A ⊆ Uw ∪ {w} ∪ badNeighbors w ∪
        Finset.univ.filter (fun u => u ∉ closedBall G 2 w) := by
      intro u hu
      by_cases huw : u = w
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton.mpr huw)))
      · by_cases hballu : u ∈ closedBall G 2 w
        · by_cases hbadu : u ∈ badNeighbors w
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hbadu)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, huw, hballu, hbadu⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hballu⟩)
    have hcard_le : A.card ≤ Uw.card + 1 + (badNeighbors w).card +
        (Finset.univ.filter (fun u => u ∉ closedBall G 2 w)).card := by
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le (Uw ∪ {w} ∪ badNeighbors w)
        (Finset.univ.filter (fun u => u ∉ closedBall G 2 w))
      have h3 := Finset.card_union_le (Uw ∪ {w}) (badNeighbors w)
      have h4 := Finset.card_union_le Uw {w}
      simp only [Finset.card_singleton] at h4
      omega
    have hout_w : ((Finset.univ.filter (fun u => u ∉ closedBall G 2 w)).card : ℝ) ≤
        (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hsumR : ((Finset.univ.filter (fun u => u ∈ closedBall G 2 w)).card : ℝ) +
          ((Finset.univ.filter (fun u => u ∉ closedBall G 2 w)).card : ℝ) = (n : ℝ) := by
        exact_mod_cast card_filter_add_not (Finset.univ : Finset V) (fun u => u ∈ closedBall G 2 w)
      have hbw : (n : ℝ) - (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ (2 / 3 : ℝ) ≤
          ((Finset.univ.filter (fun u => u ∈ closedBall G 2 w)).card : ℝ) := by
        simpa only [ncard_eq_filter_card (closedBall G 2 w)] using hball w
      linarith
    have hcardR : (A.card : ℝ) ≤ (Uw.card : ℝ) + 1 + ((badNeighbors w).card : ℝ) +
        ((Finset.univ.filter (fun u => u ∉ closedBall G 2 w)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hr3 : (300 * (q : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := rpow_one_third_ge hq hn
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hmul_pow : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hsmall1 : (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        (n : ℝ) / (100 * (q : ℝ)) := by
      have h1 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) / ((300 * (q : ℝ)) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        calc (n : ℝ) ^ (2 / 3 : ℝ) * (300 * (q : ℝ)) ^ 2
            ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hr3 (by positivity)
          _ = (n : ℝ) := by rw [mul_comm, hmul_pow]
      calc (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ (2 / 3 : ℝ)
          ≤ (1 / (4 * (q : ℝ) ^ 2)) * ((n : ℝ) / ((300 * (q : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (n : ℝ) / (100 * (q : ℝ)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
            have hden : 100 * (q : ℝ) ≤ 4 * (q : ℝ) ^ 2 * (300 * (q : ℝ)) ^ 2 := by
              have hq2 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
              have hq3' : (27 : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
              nlinarith
            have hinv := inv_anti₀ (by positivity) hden
            calc 1 * (4 * (q : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ((300 * (q : ℝ)) ^ 2)⁻¹)
                = (n : ℝ) * (4 * (q : ℝ) ^ 2 * (300 * (q : ℝ)) ^ 2)⁻¹ := by rw [mul_inv]; ring
              _ ≤ (n : ℝ) * (100 * (q : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv hn_pos.le
    have hsmall2 : (1 : ℝ) ≤ (n : ℝ) / (100 * (q : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 100 * q ≤ (300 * q) ^ 6 :=
        (by omega : 100 * q ≤ 300 * q).trans (Nat.le_self_pow (by decide) _)
      have hcast : ((100 * q : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.trans hn
      push_cast at hcast; linarith
    have hdiff : (n : ℝ) / (2 * (q : ℝ)) - (n : ℝ) / (100 * (q : ℝ)) -
        (n : ℝ) / (100 * (q : ℝ)) = (24 / (50 * (q : ℝ))) * (n : ℝ) := by field_simp; ring
    have hA_half : (n : ℝ) / (2 * (q : ℝ)) ≤ (A.card : ℝ) / 2 := by
      have : (n : ℝ) / (q : ℝ) / 2 ≤ (A.card : ℝ) / 2 := by linarith
      linarith [show (n : ℝ) / (2 * (q : ℝ)) = (n : ℝ) / (q : ℝ) / 2 by ring]
    have hw_bad' : ((badNeighbors w).card : ℝ) < (A.card : ℝ) / 2 := by
      have heq : (badNeighbors w).card =
          {u : V | u ∈ A ∧ ∃ z, z ∉ closedBall G 2 v_a ∧ G.Adj w z ∧ G.Adj z u}.ncard := by
        rw [ncard_eq_filter_card]
        congr 1; ext u; simp [badNeighbors, B]
      rw [heq]; exact hw_bad
    linarith
  have hUw_props : ∀ u ∈ Uw,
      (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty ∧
      x u w ∈ openBall G 2 v_a ∧ G.Adj u (x u w) ∧ G.Adj w (x u w) ∧ f (x u w) ∈ Nva := by
    intro u hu
    obtain ⟨huA, huw, hballu, hnbad⟩ := Finset.mem_filter.mp hu
    have hdist : G.edist w u ≤ 2 := mem_closedBall.mp hballu
    obtain ⟨walk, hwalk⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hdist)
    have hlen : walk.length ≤ 2 := by exact_mod_cast (hwalk ▸ hdist : (walk.length : ℕ∞) ≤ 2)
    have hex_cn : ∃ z, G.Adj u z ∧ G.Adj w z := by
      cases walk with
      | nil => exact absurd rfl huw
      | cons h1 rest =>
        cases rest with
        | nil => exact absurd h1 (hind w hwA u huA)
        | cons h2 rest2 =>
          cases rest2 with
          | nil => exact ⟨_, G.symm.symm _ _ h2, h1⟩
          | cons _ _ => simp at hlen
    have hne_closed : (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty := by
      obtain ⟨z, hzu, hzw⟩ := hex_cn
      exact ⟨z, mem_closedNeighborhood.mpr (Or.inl hzu), mem_closedNeighborhood.mpr (Or.inl hzw)⟩
    have hxmem := hx u w hne_closed
    have hxu : G.Adj u (x u w) := by
      rcases mem_closedNeighborhood.mp hxmem.1 with h | h
      · exact h
      · exfalso
        rcases mem_closedNeighborhood.mp hxmem.2 with h' | h'
        · exact hind w hwA u huA (h ▸ h')
        · exact huw (h.symm.trans h')
    have hxw : G.Adj w (x u w) := by
      rcases mem_closedNeighborhood.mp hxmem.2 with h | h
      · exact h
      · exact absurd (h ▸ hxu) (hind u huA w hwA)
    have hx_cb : x u w ∈ closedBall G 2 v_a := by
      by_contra hncb
      exact hnbad (Finset.mem_filter.mpr ⟨huA, x u w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hncb⟩, hxw, G.symm.symm _ _ hxu⟩)
    have hx_ob : x u w ∈ openBall G 2 v_a := mem_openBall.mpr
      ⟨mem_closedBall.mp hx_cb, fun heq => hind u huA v_a hva (heq ▸ hxu)⟩
    have hfx_Nva : f (x u w) ∈ Nva :=
      (SimpleGraph.mem_neighborFinset G v_a (f (x u w))).mpr
        (mem_openNeighborhood.mp (hf (x u w) hx_ob).2)
    exact ⟨hne_closed, hx_ob, hxu, hxw, hfx_Nva⟩
  let bucket (y : Nva) : Finset V := Uw.filter (fun u => f (x u w) = y.1)
  have hbucket_le : ∀ y : Nva, ((bucket y).card : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    intro y
    have hy_adj : G.Adj v_a y.1 := (SimpleGraph.mem_neighborFinset G v_a y.1).mp y.2
    have hwy_ne : w ≠ y.1 := fun heq => hind v_a hva w hwA (heq ▸ hy_adj)
    have hsub : bucket y ⊆ G.neighborFinset y.1 ∪
        Finset.univ.filter (fun u => ∃ z, G.Adj w z ∧ G.Adj y.1 z ∧ G.Adj u z) := by
      intro u hu
      obtain ⟨huU, hfy⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hxob, hxu, hxw, _⟩ := hUw_props u huU
      have hfx_cb := (hf (x u w) hxob).1
      rw [hfy, mem_closedNeighborhood] at hfx_cb
      rcases hfx_cb with hadj | heq
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x u w,
          hxw, G.symm.symm _ _ hadj, hxu⟩)
      · exact Finset.mem_union_left _
          ((SimpleGraph.mem_neighborFinset G y.1 u).mpr (G.symm.symm _ _ (heq ▸ hxu)))
    have hcard_le : (bucket y).card ≤ G.degree y.1 +
        (Finset.univ.filter (fun u => ∃ z, G.Adj w z ∧ G.Adj y.1 z ∧ G.Adj u z)).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
        rw [SimpleGraph.card_neighborFinset_eq_degree]))
    have hcast : ((bucket y).card : ℝ) ≤ (G.degree y.1 : ℝ) +
        ((Finset.univ.filter (fun u => ∃ z, G.Adj w z ∧ G.Adj y.1 z ∧ G.Adj u z)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hcomm : ((Finset.univ.filter
        (fun u => ∃ z, G.Adj w z ∧ G.Adj y.1 z ∧ G.Adj u z)).card : ℝ) ≤
        (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hnc := ncard_eq_filter_card {u : V | ∃ z, G.Adj w z ∧ G.Adj y.1 z ∧ G.Adj u z}
      simpa only [hnc, Set.mem_ofPred_eq] using hcommon w y.1 hwy_ne
    linarith [hdeg y.1]
  have hsum_buckets : ∑ y : Nva, (bucket y).card = Uw.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun u => f (x u w)) (s := Uw) (t := Nva)
      (fun u hu => (hUw_props u hu).2.2.2.2)
    rw [h, ← Finset.sum_attach (s := Nva)]; rfl
  let scale : ℝ := 2 * (n : ℝ) ^ (2 / 3 : ℝ)
  have hscale_pos : 0 < scale := by positivity
  let scorew : Nva → Bool → ℝ := fun y b => if b then ((bucket y).card : ℝ) / scale else 0
  have hscorew : ∀ y a, a ∈ (coinPMF pNN hpNN_le).support → scorew y a ∈ Set.Icc (0 : ℝ) 1 := by
    intro y b _; cases b
    · simp [scorew]
    · simp only [scorew, ite_true, Set.mem_Icc]
      exact ⟨by positivity, (div_le_one hscale_pos).mpr (hbucket_le y)⟩
  have hmean_ge : 12 * Real.log (n : ℝ) ≤
      ∑ y : Nva, ∑ a : Bool, (coinPMF pNN hpNN_le a).toReal * scorew y a := by
    have hterm : ∀ y : Nva,
        (∑ a : Bool, (coinPMF pNN hpNN_le a).toReal * scorew y a) =
          pReal * (((bucket y).card : ℝ) / scale) := by
      intro y; rw [Fintype.sum_bool]
      simp only [scorew, ite_true, Bool.false_eq_true, ite_false, mul_zero, add_zero,
        coinPMF_toReal_true]; rfl
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    have hsumR : ∑ y : Nva, ((bucket y).card : ℝ) = (Uw.card : ℝ) := by exact_mod_cast hsum_buckets
    rw [hsumR]
    have hpow : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [Real.rpow_neg hn_pos.le]
      have h1 : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hne1 : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      have hne2 : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp; linarith
    calc 12 * Real.log (n : ℝ)
        = (50 * (q : ℝ)) * ((24 / (50 * (q : ℝ))) * 1 / 2) * Real.log (n : ℝ) := by field_simp; ring
      _ = (50 * (q : ℝ)) * ((n : ℝ) ^ (-(1 / 3 : ℝ)) *
            ((24 / (50 * (q : ℝ))) * (n : ℝ)) / (2 * (n : ℝ) ^ (2 / 3 : ℝ))) *
            Real.log (n : ℝ) := by
          have : (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((24 / (50 * (q : ℝ))) * (n : ℝ)) /
              (2 * (n : ℝ) ^ (2 / 3 : ℝ)) = (24 / (50 * (q : ℝ))) * 1 / 2 := by
            calc (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((24 / (50 * (q : ℝ))) * (n : ℝ)) /
                  (2 * (n : ℝ) ^ (2 / 3 : ℝ))
                = (24 / (50 * (q : ℝ))) *
                    ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) / 2 := by ring
              _ = (24 / (50 * (q : ℝ))) * 1 / 2 := by rw [hpow]
          rw [this]
      _ = pReal * (((24 / (50 * (q : ℝ))) * (n : ℝ)) / scale) := by
          dsimp only [pReal, scale]; rw [hpEq]; ring
      _ ≤ pReal * ((Uw.card : ℝ) / scale) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hUw_card hscale_pos.le) hpReal_nn
  let Ew : Set (Nva → Bool) :=
    {ω | ((A.filter (fun u => Threatens G v_a x f (sampleSet Nva ω : Set V) u w)).card : ℝ) <
      8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)}
  have hsub_event : Ew ⊆ {ω : Nva → Bool |
      ∑ y : Nva, scorew y (ω y) ≤ (1 - (2 / 3 : ℝ)) * (12 * Real.log (n : ℝ))} := by
    intro ω hω
    simp only [Ew, Set.mem_ofPred_eq] at hω ⊢
    have hle_th : ∑ y : Nva, (if ω y = true then (bucket y).card else 0) ≤
        (A.filter (fun u => Threatens G v_a x f (sampleSet Nva ω : Set V) u w)).card := by
      have hdisj : ((Finset.univ.filter (fun y : Nva => ω y = true)) : Set Nva).PairwiseDisjoint
          bucket := by
        intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        exact hne (Subtype.ext (h1.symm.trans h2))
      have hsub_A : (Finset.univ.filter (fun y : Nva => ω y = true)).biUnion bucket ⊆
          A.filter (fun u => Threatens G v_a x f (sampleSet Nva ω : Set V) u w) := by
        intro u hu
        obtain ⟨y, hy, huy⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨huU, hfy⟩ := Finset.mem_filter.mp huy
        obtain ⟨hne_c, hxob, _, _, _⟩ := hUw_props u huU
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huU).1, hne_c, hxob, ?_⟩
        rw [hfy]; change y.1 ∈ (sampleSet Nva ω : Finset V)
        simp only [sampleSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩
      calc ∑ y : Nva, (if ω y = true then (bucket y).card else 0)
          = ∑ y ∈ Finset.univ.filter (fun y : Nva => ω y = true), (bucket y).card := by
            rw [Finset.sum_filter]
        _ = ((Finset.univ.filter (fun y : Nva => ω y = true)).biUnion bucket).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ _ := Finset.card_le_card hsub_A
    have hsum_score : ∑ y : Nva, scorew y (ω y) =
        ((∑ y : Nva, (if ω y = true then (bucket y).card else 0) : ℕ) : ℝ) / scale := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => by cases ω y <;> simp [scorew]
    rw [hsum_score, div_le_iff₀ hscale_pos]
    have hcast : ((∑ y : Nva, (if ω y = true then (bucket y).card else 0) : ℕ) : ℝ) ≤
        ((A.filter (fun u => Threatens G v_a x f (sampleSet Nva ω : Set V) u w)).card : ℝ) := by
      exact_mod_cast hle_th
    have htarget : (1 - (2 / 3 : ℝ)) * (12 * Real.log (n : ℝ)) * scale =
        8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ) := by dsimp only [scale]; ring
    linarith
  have hEw_eq : {ω : Nva → Bool |
      ({u : V | u ∈ A ∧ Threatens G v_a x f (sampleSet Nva ω : Set V) u w}.ncard : ℝ) <
        8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)} = Ew := by
    ext ω
    have hcard : {u : V | u ∈ A ∧ Threatens G v_a x f (sampleSet Nva ω : Set V) u w}.ncard =
        (A.filter (fun u => Threatens G v_a x f (sampleSet Nva ω : Set V) u w)).card := by
      rw [ncard_eq_filter_card]; congr 1; ext u; simp
    simp only [Ew, Set.mem_ofPred_eq, hcard]
  rw [hEw_eq]
  have hmono : (μ.toOuterMeasure Ew).toReal ≤
      (μ.toOuterMeasure {ω : Nva → Bool |
        ∑ y : Nva, scorew y (ω y) ≤ (1 - (2 / 3 : ℝ)) * (12 * Real.log (n : ℝ))}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (MeasureTheory.measure_mono hsub_event)
  have hch := cor_chernoff_pmf_lower (fun _ : Nva => coinPMF pNN hpNN_le) scorew hscorew
    hmean_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)
  refine (hmono.trans hch).trans ?_
  have hexp : Real.exp (-((2 / 3 : ℝ) ^ 2 * (12 * Real.log (n : ℝ)) / 2)) ≤
      Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  refine hexp.trans ?_
  rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by
    rw [Real.log_pow]; norm_num, Real.exp_log (by positivity), zpow_neg]
  norm_cast

/-- **Claim `claim_manyThreats` (general `q`-colorable form, `main.tex:602-652`)**:
for `q ≥ 3` and `n = |V| ≥ technicalThreshold q`, given a color class `A` of size `≥ n / q`,
a vertex `v_a ∈ A`, and witness maps `x, f`, there exists `S̃ ⊆ N(v_a)` of size at most
`(200 / 3) * q * n^{1/3} * log n` (which equals `200 * n^{1/3} * log n` for `q = 3`) such that at
least `|A| / 2` vertices `w ∈ A` are threatened by at least `8 * n^{2/3} * log n` vertices of `A`.
-/
theorem claim_manyThreats_general {q : ℕ} (hq : 3 ≤ q) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hAcard : Fintype.card V ≤ q * A.card)
    (hn : technicalThreshold q ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    (hball : ∀ v : V,
      (Fintype.card V : ℝ) - (1 / (4 * (q : ℝ) ^ 2)) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
        ((closedBall G 2 v).ncard : ℝ))
    (hcommon : ∀ u v : V, u ≠ v →
      ({w : V | ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z}.ncard : ℝ) ≤
        (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {v_a : V} (hva : v_a ∈ A)
    (x : V → V → V)
    (hx : ∀ u w, (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty →
      x u w ∈ closedNeighborhood G u ∩ closedNeighborhood G w)
    (f : V → V)
    (hf : ∀ y ∈ openBall G 2 v_a, f y ∈ closedNeighborhood G y ∩ openNeighborhood G v_a) :
    ∃ Stilde : Finset V, (Stilde : Set V) ⊆ openNeighborhood G v_a ∧
      (Stilde.card : ℝ) ≤ ((200 : ℝ) / 3 * (q : ℝ)) *
        (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) * Real.log (Fintype.card V : ℝ) ∧
      (A.card : ℝ) / 2 ≤
        ({w : V | w ∈ A ∧ (8 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) *
          Real.log (Fintype.card V : ℝ) ≤
          ({u : V | u ∈ A ∧ Threatens G v_a x f (Stilde : Set V) u w}.ncard : ℝ)}.ncard : ℝ)
    := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < technicalThreshold q := by rw [technicalThreshold]; positivity
    exact_mod_cast lt_of_lt_of_le this hn
  have hn_ge2 : (2 : ℝ) ≤ n := by
    have h1 : 2 ≤ technicalThreshold q := by
      rw [technicalThreshold]
      calc 2 ≤ 300 * 3 := by omega
        _ ≤ 300 * q := Nat.mul_le_mul_left 300 hq
        _ ≤ (300 * q) ^ 6 := Nat.le_self_pow (by decide) _
    exact_mod_cast h1.trans hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hA_pos : (0 : ℝ) < A.card := by
    have hcast : (n : ℝ) ≤ (q : ℝ) * (A.card : ℝ) := by exact_mod_cast hAcard
    nlinarith
  have hA_ge : (n : ℝ) / (q : ℝ) ≤ (A.card : ℝ) := by
    rw [div_le_iff₀ hq_pos]
    have : (n : ℝ) ≤ (q : ℝ) * (A.card : ℝ) := by exact_mod_cast hAcard
    linarith
  -- Step 1: Double-count ordered pairs in A × A with a common neighbor outside N^{≤2}[v_a].
  let B : Finset V := Finset.univ.filter (fun z => z ∉ closedBall G 2 v_a)
  have hB_card : (B.card : ℝ) ≤ (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hcompl : (Finset.univ.filter (fun u => u ∈ closedBall G 2 v_a)).card + B.card = n := by
      simpa [B, n] using
        card_filter_add_not (Finset.univ : Finset V) (fun u => u ∈ closedBall G 2 v_a)
    have hball_va : (n : ℝ) - (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        ((Finset.univ.filter (fun u => u ∈ closedBall G 2 v_a)).card : ℝ) := by
      have hnc := ncard_eq_filter_card (closedBall G 2 v_a)
      simpa only [hnc] using hball v_a
    have hcast : ((Finset.univ.filter (fun u => u ∈ closedBall G 2 v_a)).card : ℝ) +
        (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hcompl
    linarith
  let badNeighbors (v : V) : Finset V :=
    A.filter (fun u => ∃ z ∈ B, G.Adj v z ∧ G.Adj z u)
  let A' : Finset V := A.filter (fun v => ((badNeighbors v).card : ℝ) < (A.card : ℝ) / 2)
  have hA'_card : (A.card : ℝ) / 2 ≤ (A'.card : ℝ) := by
    let Pset : Finset (V × V) :=
      (A ×ˢ A).filter (fun p => ∃ z ∈ B, G.Adj p.1 z ∧ G.Adj z p.2)
    have hP_upper : (Pset.card : ℝ) ≤ (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ 2 := by
      have hsub : Pset ⊆ B.biUnion (fun z => G.neighborFinset z ×ˢ G.neighborFinset z) := by
        intro p hp
        simp only [Pset, Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨_, z, hzB, h1, h2⟩ := hp
        exact Finset.mem_biUnion.mpr ⟨z, hzB, Finset.mem_product.mpr
          ⟨(SimpleGraph.mem_neighborFinset G z p.1).mpr (G.symm.symm _ _ h1),
           (SimpleGraph.mem_neighborFinset G z p.2).mpr h2⟩⟩
      have hcard_le : Pset.card ≤ ∑ z ∈ B, (G.degree z) ^ 2 := by
        calc Pset.card
            ≤ (B.biUnion (fun z => G.neighborFinset z ×ˢ G.neighborFinset z)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ z ∈ B, (G.neighborFinset z ×ˢ G.neighborFinset z).card := Finset.card_biUnion_le
          _ = ∑ z ∈ B, (G.degree z) ^ 2 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree, sq]
      have hcast : (Pset.card : ℝ) ≤ ∑ z ∈ B, ((G.degree z : ℝ) ^ 2) := by
        exact_mod_cast hcard_le
      have hsum_le : ∑ z ∈ B, ((G.degree z : ℝ) ^ 2) ≤
          (B.card : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
        calc ∑ z ∈ B, ((G.degree z : ℝ) ^ 2)
            ≤ ∑ _z ∈ B, ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun z _ =>
                pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg z) 2
          _ = (B.card : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by simp
      have hpow_eq : (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ 2 := by
        rw [rpow_two_third_eq_sq hn_pos.le]
        have hc := rpow_one_third_cube hn_pos.le
        calc ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ^ 2
            = (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [hc]
      calc (Pset.card : ℝ)
          ≤ (B.card : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := hcast.trans hsum_le
        _ ≤ ((1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ (2 / 3 : ℝ)) * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hB_card (by positivity)
        _ = (1 / (4 * (q : ℝ) ^ 2)) * ((n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2) := by
            ring
        _ = (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ 2 := by rw [hpow_eq]
    let Acompl : Finset V := A.filter (fun v => ¬ ((badNeighbors v).card : ℝ) < (A.card : ℝ) / 2)
    have hP_lower : (Acompl.card : ℝ) * ((A.card : ℝ) / 2) ≤ (Pset.card : ℝ) := by
      let pairEmb (v : V) : V ↪ V × V := ⟨fun u => (v, u), fun _ _ h => (Prod.mk.inj h).2⟩
      have hcard_eq : ∑ v ∈ Acompl, (badNeighbors v).card ≤ Pset.card := by
        have hdisj : (Acompl : Set V).PairwiseDisjoint
            (fun v => (badNeighbors v).map (pairEmb v)) := by
          intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp hp₁
          obtain ⟨u₂, _, h2⟩ := Finset.mem_map.mp hp₂
          exact hne (Prod.mk.inj h2).1.symm
        have hsub : Acompl.biUnion (fun v => (badNeighbors v).map (pairEmb v)) ⊆ Pset := by
          intro p hp
          obtain ⟨v, hv, hpv⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hpv
          simp only [Acompl, Finset.mem_filter] at hv
          simp only [badNeighbors, Finset.mem_filter] at hu
          simp only [Pset, Finset.mem_filter, Finset.mem_product, pairEmb]
          exact ⟨⟨hv.1, hu.1⟩, hu.2⟩
        calc ∑ v ∈ Acompl, (badNeighbors v).card
            = ∑ v ∈ Acompl, ((badNeighbors v).map (pairEmb v)).card :=
              Finset.sum_congr rfl fun v _ => (Finset.card_map _).symm
          _ = (Acompl.biUnion (fun v => (badNeighbors v).map (pairEmb v))).card :=
              (Finset.card_biUnion hdisj).symm
          _ ≤ Pset.card := Finset.card_le_card hsub
      have hcast : ∑ v ∈ Acompl, ((badNeighbors v).card : ℝ) ≤ (Pset.card : ℝ) := by
        exact_mod_cast hcard_eq
      calc (Acompl.card : ℝ) * ((A.card : ℝ) / 2)
          = ∑ _v ∈ Acompl, ((A.card : ℝ) / 2) := by simp
        _ ≤ ∑ v ∈ Acompl, ((badNeighbors v).card : ℝ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            simp only [Acompl, Finset.mem_filter, not_lt] at hv
            exact hv.2
        _ ≤ (Pset.card : ℝ) := hcast
    have hAsq : (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 2 / 4 := by
      have h1 : (n : ℝ) ^ 2 ≤ ((q : ℝ) * (A.card : ℝ)) ^ 2 := by
        have hcast : (n : ℝ) ≤ (q : ℝ) * (A.card : ℝ) := by exact_mod_cast hAcard
        exact pow_le_pow_left₀ hn_pos.le hcast 2
      have hq2 : (0 : ℝ) < 4 * (q : ℝ) ^ 2 := by positivity
      calc (1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ) ^ 2
          ≤ (1 / (4 * (q : ℝ) ^ 2)) * ((q : ℝ) * (A.card : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (A.card : ℝ) ^ 2 / 4 := by field_simp
    have hAcompl_le : (Acompl.card : ℝ) ≤ (A.card : ℝ) / 2 := by nlinarith
    have hsplit : A'.card + Acompl.card = A.card := card_filter_add_not A _
    have hsplitR : (A'.card : ℝ) + (Acompl.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    linarith
  -- Step 2: Random sampling of S̃ ⊆ N(v_a) with probability p̃ = 50 q n^{-1/3} log n.
  let pReal : ℝ := (50 * (q : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ)
  have hpReal_nn : 0 ≤ pReal := by positivity
  have hpReal_le : pReal ≤ 1 := ptilde_le_one hq hn
  let pNN : ℝ≥0 := ⟨pReal, hpReal_nn⟩
  have hpNN_le : pNN ≤ 1 := hpReal_le
  let Nva : Finset V := G.neighborFinset v_a
  let μ := pi fun _ : Nva => coinPMF pNN hpNN_le
  -- Event E₀: |S̃| ≥ (200 / 3) q n^{1/3} log n
  let sizeBound : ℝ := ((200 : ℝ) / 3 * (q : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)
  let E₀ : Set (Nva → Bool) := {ω | sizeBound ≤ ((sampleSet Nva ω).card : ℝ)}
  have hE₀ : (μ.toOuterMeasure E₀).toReal ≤ 1 / 4 := by
    let score : Nva → Bool → ℝ := fun _ b => if b then 1 else 0
    have hscore : ∀ i a, a ∈ (coinPMF pNN hpNN_le).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ b _; cases b <;> simp [score]
    have hmean_le : ∑ i : Nva, ∑ a : Bool, (coinPMF pNN hpNN_le a).toReal * score i a ≤
        (50 * (q : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
      have hterm : ∀ i : Nva,
          (∑ a : Bool, (coinPMF pNN hpNN_le a).toReal * score i a) = pReal := by
        intro i; rw [Fintype.sum_bool]
        simp only [score, ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero, add_zero,
          coinPMF_toReal_true]; rfl
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        SimpleGraph.card_neighborFinset_eq_degree]
      have hpow : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc (G.degree v_a : ℝ) * pReal
          ≤ (n : ℝ) ^ (2 / 3 : ℝ) * pReal := mul_le_mul_of_nonneg_right (hdeg v_a) hpReal_nn
        _ = (50 * (q : ℝ)) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) *
              Real.log (n : ℝ) := by dsimp only [pReal]; ring
        _ = (50 * (q : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by rw [hpow]
    have hsum_eq : ∀ ω : Nva → Bool, (∑ i : Nva, score i (ω i)) = ((sampleSet Nva ω).card : ℝ) := by
      intro ω
      simp only [sampleSet, Finset.card_map, score]
      rw [show (∑ i : Nva, (if ω i = true then (1 : ℝ) else 0)) =
        ((Finset.univ.filter (fun i : Nva => ω i = true)).card : ℝ) by rw [Finset.sum_boole]]
      rfl
    have hE₀_eq : E₀ = {ω | (1 + (1 / 3 : ℝ)) *
        ((50 * (q : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) ≤
        ∑ i : Nva, score i (ω i)} := by
      ext ω; simp only [E₀, Set.mem_ofPred_eq, hsum_eq, sizeBound]
      constructor <;> intro h <;> linarith
    rw [hE₀_eq]
    have hch := cor_chernoff_pmf_upper (fun _ : Nva => coinPMF pNN hpNN_le) score hscore
      hmean_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    refine hch.trans ?_
    have hr3 : (300 * (q : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := rpow_one_third_ge hq hn
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hexp_ge : 2 * Real.log (n : ℝ) ≤
        ((1 / 3 : ℝ) ^ 2 * ((50 * (q : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) /
          (2 * (1 + (1 / 3 : ℝ) / 3))) := by
      have hsimp : ((1 / 3 : ℝ) ^ 2 * ((50 * (q : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) /
          (2 * (1 + (1 / 3 : ℝ) / 3))) =
          (5 / 2 : ℝ) * (q : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by ring
      rw [hsimp]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
      have h2 : (2 : ℝ) ≤ (5 / 2 : ℝ) * (q : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right h2 hlog_pos.le
    calc Real.exp (-((1 / 3 : ℝ) ^ 2 *
            ((50 * (q : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) /
            (2 * (1 + (1 / 3 : ℝ) / 3))))
        ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = ((n : ℝ) ^ 2)⁻¹ := by
          rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by
            rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
      _ ≤ 1 / 4 := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  -- Step 3: Per-vertex failure probability via `threat_failure_prob_le`.
  let Ew (w : V) : Set (Nva → Bool) :=
    {ω | ({u : V | u ∈ A ∧ Threatens G v_a x f (sampleSet Nva ω : Set V) u w}.ncard : ℝ) <
      8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)}
  have hEw : ∀ w ∈ A', (μ.toOuterMeasure (Ew w)).toReal ≤ (n : ℝ) ^ (-2 : ℤ) := by
    intro w hw
    refine (threat_failure_prob_le hq G A hind hAcard hn hdeg hball hcommon hva x hx f hf
      pNN hpNN_le rfl (Finset.mem_filter.mp hw).1 ?_).trans_eq rfl
    have heq : {u : V | u ∈ A ∧ ∃ z, z ∉ closedBall G 2 v_a ∧ G.Adj w z ∧ G.Adj z u}.ncard =
        (badNeighbors w).card := by
      rw [ncard_eq_filter_card]
      congr 1; ext u; simp [badNeighbors, B]
    rw [heq]
    exact (Finset.mem_filter.mp hw).2
  -- Step 4: Union bound over E₀ and {Ew w | w ∈ A'}.
  have hunion : (μ.toOuterMeasure E₀).toReal + ∑ w ∈ A', (μ.toOuterMeasure (Ew w)).toReal < 1 := by
    have hsum_le : ∑ w ∈ A', (μ.toOuterMeasure (Ew w)).toReal ≤ (n : ℝ)⁻¹ := by
      calc ∑ w ∈ A', (μ.toOuterMeasure (Ew w)).toReal
          ≤ ∑ _w ∈ A', (n : ℝ) ^ (-2 : ℤ) := Finset.sum_le_sum fun w hw => hEw w hw
        _ = (A'.card : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by simp
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
            have hle : (A'.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ A')
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (n : ℝ)⁻¹ := by
            rw [zpow_neg, zpow_two, mul_inv, mul_inv_cancel_left₀ hn_pos.ne']
    have hinv_le : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hn_ge2
    linarith
  obtain ⟨ω, hω₀, hωw⟩ := pmf_exists_not_mem_union μ E₀ A' Ew hunion
  refine ⟨sampleSet Nva ω, ?_, ?_, ?_⟩
  · intro y hy
    simp only [Finset.mem_coe, sampleSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
      true_and, Function.Embedding.coeFn_mk] at hy
    obtain ⟨z, _, rfl⟩ := hy
    exact mem_openNeighborhood.mpr ((SimpleGraph.mem_neighborFinset G v_a z.1).mp z.2)
  · simp only [E₀, Set.mem_ofPred_eq, not_le] at hω₀
    exact hω₀.le
  · refine hA'_card.trans ?_
    rw [ncard_eq_filter_card]
    have hsub : A' ⊆ Finset.univ.filter (fun w => w ∈
        {w : V | w ∈ A ∧ (8 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ) ≤
          ({u : V | u ∈ A ∧ Threatens G v_a x f (sampleSet Nva ω : Set V) u w}.ncard : ℝ)}) := by
      intro w hw
      have hnot := hωw w hw
      simp only [Ew, Set.mem_ofPred_eq, not_lt] at hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).1, hnot⟩
    exact_mod_cast Finset.card_le_card hsub

/-- **Claim `claim_manyThreats` (`main.tex:602-605`)** for `3`-colorable graphs (with the exact
constants `200 n^{1/3} log n` and `8 n^{2/3} log n`). -/
theorem claim_manyThreats (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hAcard : Fintype.card V ≤ 3 * A.card)
    (hn : technicalThreshold 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    (hball : ∀ v : V,
      (Fintype.card V : ℝ) - (1 / 36 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
        ((closedBall G 2 v).ncard : ℝ))
    (hcommon : ∀ u v : V, u ≠ v →
      ({w : V | ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z}.ncard : ℝ) ≤
        (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {v_a : V} (hva : v_a ∈ A)
    (x : V → V → V)
    (hx : ∀ u w, (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty →
      x u w ∈ closedNeighborhood G u ∩ closedNeighborhood G w)
    (f : V → V)
    (hf : ∀ y ∈ openBall G 2 v_a, f y ∈ closedNeighborhood G y ∩ openNeighborhood G v_a) :
    ∃ Stilde : Finset V, (Stilde : Set V) ⊆ openNeighborhood G v_a ∧
      (Stilde.card : ℝ) ≤ 200 * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) *
        Real.log (Fintype.card V : ℝ) ∧
      (A.card : ℝ) / 2 ≤
        ({w : V | w ∈ A ∧ (8 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) *
          Real.log (Fintype.card V : ℝ) ≤
          ({u : V | u ∈ A ∧ Threatens G v_a x f (Stilde : Set V) u w}.ncard : ℝ)}.ncard : ℝ)
    := by
  have hball' : ∀ v : V,
      (Fintype.card V : ℝ) - (1 / (4 * (3 : ℝ) ^ 2)) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
        ((closedBall G 2 v).ncard : ℝ) := by
    intro v; have := hball v; norm_num at this ⊢; exact this
  obtain ⟨Stilde, hsub, hcard, hth⟩ :=
    claim_manyThreats_general (q := 3) le_rfl G A hind hAcard hn hdeg hball' hcommon hva x hx f hf
  refine ⟨Stilde, hsub, ?_, hth⟩
  have h200 : ((200 : ℝ) / 3 * (3 : ℝ)) = 200 := by norm_num
  simpa only [Nat.cast_ofNat, h200] using hcard

/-- **Claim `claim_Domination` (`main.tex:656-668`)**: given `S̃ ⊆ N(v_a)` for which at least
`|A| / 2` vertices `w ∈ A` are threatened by at least `8 n^{2/3} log n` vertices of `A`,
for `n ≥ 512` there exists `S ⊆ A` of size at most `2 n^{1/3}` such that
`S ∪ S̃ ∪ (N(S) ∩ N(S̃))` dominates at least `|A| / 2` vertices of `A`. -/
theorem claim_Domination (G : SimpleGraph V) (A Stilde : Finset V)
    (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hn : 512 ≤ Fintype.card V)
    {v_a : V}
    (x : V → V → V)
    (hx : ∀ u w, (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty →
      x u w ∈ closedNeighborhood G u ∩ closedNeighborhood G w)
    (f : V → V)
    (hf : ∀ y ∈ openBall G 2 v_a, f y ∈ closedNeighborhood G y ∩ openNeighborhood G v_a)
    (hmany : (A.card : ℝ) / 2 ≤
      ({w : V | w ∈ A ∧ (8 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) *
        Real.log (Fintype.card V : ℝ) ≤
        ({u : V | u ∈ A ∧ Threatens G v_a x f (Stilde : Set V) u w}.ncard : ℝ)}.ncard : ℝ)) :
    ∃ S : Finset V, S ⊆ A ∧
      (S.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) ∧
      (A.card : ℝ) / 2 ≤
        ({w : V | w ∈ A ∧ w ∈ setClosedNeighborhood G
          ((S : Set V) ∪ (Stilde : Set V) ∪
            (setOpenNeighborhood G (S : Set V) ∩
              setOpenNeighborhood G (Stilde : Set V)))}.ncard : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 512) hn)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 2 ≤ 512) hn)
  have hr3_ge : (8 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hpow : (8 : ℝ) ^ 3 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [rpow_one_third_cube hn_pos.le]
      have : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      norm_num
      linarith
    by_contra hlt
    push Not at hlt
    have : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (8 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  let pReal : ℝ := (n : ℝ) ^ (-(2 / 3 : ℝ))
  have hpReal_nn : 0 ≤ pReal := by positivity
  have hpReal_le : pReal ≤ 1 := by
    dsimp only [pReal]; rw [Real.rpow_neg hn_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
  let pNN : ℝ≥0 := ⟨pReal, hpReal_nn⟩
  have hpNN_le : pNN ≤ 1 := hpReal_le
  let μ := pi fun _ : A => coinPMF pNN hpNN_le
  let toS := sampleSet A
  -- Event E₀: |S| ≥ 2 n^{1/3}
  let E₀ : Set (A → Bool) := {ω | 2 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ ((toS ω).card : ℝ)}
  have hE₀ : (μ.toOuterMeasure E₀).toReal ≤ 1 / 4 := by
    let score : A → Bool → ℝ := fun _ b => if b then 1 else 0
    have hscore : ∀ i a, a ∈ (coinPMF pNN hpNN_le).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ b _; cases b <;> simp [score]
    have hmean_le : ∑ i : A, ∑ a : Bool, (coinPMF pNN hpNN_le a).toReal * score i a ≤
        (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hterm : ∀ i : A,
          (∑ a : Bool, (coinPMF pNN hpNN_le a).toReal * score i a) = pReal := by
        intro i; rw [Fintype.sum_bool]
        simp only [score, ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero, add_zero,
          coinPMF_toReal_true]; rfl
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hAle : (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ A
      have hpow : (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hn_pos]; norm_num
      exact (mul_le_mul_of_nonneg_right hAle hpReal_nn).trans_eq hpow
    have hsum_eq : ∀ ω : A → Bool, (∑ i : A, score i (ω i)) = ((toS ω).card : ℝ) := by
      intro ω; simp only [toS, sampleSet, Finset.card_map, score]
      rw [show (∑ i : A, (if ω i = true then (1 : ℝ) else 0)) =
        ((Finset.univ.filter (fun i : A => ω i = true)).card : ℝ) by rw [Finset.sum_boole]]; rfl
    have hE₀_eq : E₀ = {ω | (1 + (1 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ ∑ i : A, score i (ω i)} := by
      ext ω; simp only [E₀, Set.mem_ofPred_eq, hsum_eq]; constructor <;> intro h <;> linarith
    rw [hE₀_eq]
    have hch := cor_chernoff_pmf_upper (fun _ : A => coinPMF pNN hpNN_le) score hscore
      hmean_le (by norm_num : (0 : ℝ) ≤ 1)
    refine hch.trans ?_
    have hexp_le : Real.exp (-(1 ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) / (2 * (1 + 1 / 3)))) ≤
        Real.exp (-3) := by
      refine Real.exp_le_exp.mpr ?_
      have : (1 : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) / (2 * (1 + 1 / 3)) =
          (3 / 8 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by ring
      linarith
    refine hexp_le.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (3 : ℝ)])
  -- Heavily threatened vertices W ⊆ A
  let W : Finset V := A.filter (fun w => (8 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ) ≤
    ((A.filter (fun u => Threatens G v_a x f (Stilde : Set V) u w)).card : ℝ))
  have hW_card : (A.card : ℝ) / 2 ≤ (W.card : ℝ) := by
    refine hmany.trans ?_
    rw [ncard_eq_filter_card]
    have heq : Finset.univ.filter (fun w => w ∈ {w : V | w ∈ A ∧
        (8 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ) ≤
          ({u : V | u ∈ A ∧ Threatens G v_a x f (Stilde : Set V) u w}.ncard : ℝ)}) = W := by
      ext w
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have hnc : ({u : V | u ∈ A ∧ Threatens G v_a x f (Stilde : Set V) u w}).ncard =
          (A.filter (fun u => Threatens G v_a x f (Stilde : Set V) u w)).card := by
        rw [ncard_eq_filter_card]
        congr 1; ext u; simp
      rw [hnc]
    rw [heq]
  let Ew (w : V) : Set (A → Bool) :=
    {ω | w ∉ setClosedNeighborhood G
      ((toS ω : Set V) ∪ (Stilde : Set V) ∪
        (setOpenNeighborhood G (toS ω : Set V) ∩ setOpenNeighborhood G (Stilde : Set V)))}
  have hEw : ∀ w ∈ W, (μ.toOuterMeasure (Ew w)).toReal ≤ (n : ℝ) ^ (-8 : ℤ) := by
    intro w hwW
    have hwA : w ∈ A := (Finset.mem_filter.mp hwW).1
    have hth_ge : 8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ) ≤
        ((A.filter (fun u => Threatens G v_a x f (Stilde : Set V) u w)).card : ℝ) :=
      (Finset.mem_filter.mp hwW).2
    let Tw : Finset A :=
      Finset.univ.filter (fun u : A => Threatens G v_a x f (Stilde : Set V) u.1 w)
    have hTw_card : Tw.card =
        (A.filter (fun u => Threatens G v_a x f (Stilde : Set V) u w)).card := by
      have heq : (Tw.map ⟨Subtype.val, Subtype.val_injective⟩) =
          A.filter (fun u => Threatens G v_a x f (Stilde : Set V) u w) := by
        ext u
        simp only [Tw, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ⟨a.2, ha⟩, fun ⟨huA, hth⟩ => ⟨⟨u, huA⟩, hth, rfl⟩⟩
      rw [← heq, Finset.card_map]
    have hsub : Ew w ⊆ {ω : A → Bool | ∀ u ∈ Tw, ω u = false} := by
      intro ω hω u hu
      by_contra hne
      have htrue : ω u = true := by cases h : ω u <;> simp_all
      have huS : u.1 ∈ (toS ω : Set V) := by
        simp only [Finset.mem_coe, toS, sampleSet, Finset.mem_map, Finset.mem_filter,
          Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
        exact ⟨u, htrue, rfl⟩
      have hSA : (toS ω : Set V) ⊆ (A : Set V) := by
        intro z hz
        simp only [Finset.mem_coe, toS, sampleSet, Finset.mem_map, Finset.mem_filter,
          Finset.mem_attach, true_and, Function.Embedding.coeFn_mk] at hz
        obtain ⟨a, _, rfl⟩ := hz
        exact a.2
      have hdom := threatens_implies_dominated (A := (A : Set V)) hind hx hf hSA huS hwA
        (Finset.mem_filter.mp hu).2
      exact hω hdom
    have hmono : (μ.toOuterMeasure (Ew w)).toReal ≤
        (μ.toOuterMeasure {ω : A → Bool | ∀ u ∈ Tw, ω u = false}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (MeasureTheory.measure_mono hsub)
    rw [pmf_pi_coin_forall_false] at hmono
    refine hmono.trans ?_
    have h1sub : 1 - (pNN : ℝ) ≤ Real.exp (-pReal) := by
      have := Real.add_one_le_exp (-pReal)
      change 1 - pReal ≤ Real.exp (-pReal)
      linarith
    have h1sub_nn : 0 ≤ 1 - (pNN : ℝ) := by
      change 0 ≤ 1 - pReal
      linarith
    calc (1 - (pNN : ℝ)) ^ Tw.card
        ≤ (Real.exp (-pReal)) ^ Tw.card := pow_le_pow_left₀ h1sub_nn h1sub Tw.card
      _ = Real.exp (-(pReal * (Tw.card : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(8 * Real.log (n : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hpow : pReal * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
            dsimp only [pReal]
            rw [Real.rpow_neg hn_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne']
          have hmul : pReal * (8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)) ≤
              pReal * (Tw.card : ℝ) := by
            rw [hTw_card]
            exact mul_le_mul_of_nonneg_left hth_ge hpReal_nn
          have hrew : pReal * (8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)) =
              8 * Real.log (n : ℝ) := by
            calc pReal * (8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ))
                = (pReal * (n : ℝ) ^ (2 / 3 : ℝ)) * (8 * Real.log (n : ℝ)) := by ring
              _ = 1 * (8 * Real.log (n : ℝ)) := by rw [hpow]
              _ = 8 * Real.log (n : ℝ) := one_mul _
          linarith
      _ = (n : ℝ) ^ (-8 : ℤ) := by
          rw [Real.exp_neg, show 8 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 8) by
            rw [Real.log_pow]; norm_num, Real.exp_log (by positivity), zpow_neg]
          norm_cast
  have hunion : (μ.toOuterMeasure E₀).toReal + ∑ w ∈ W, (μ.toOuterMeasure (Ew w)).toReal < 1 := by
    have hsum_le : ∑ w ∈ W, (μ.toOuterMeasure (Ew w)).toReal ≤ 1 / 2 := by
      calc ∑ w ∈ W, (μ.toOuterMeasure (Ew w)).toReal
          ≤ ∑ _w ∈ W, (n : ℝ) ^ (-8 : ℤ) := Finset.sum_le_sum fun w hw => hEw w hw
        _ = (W.card : ℝ) * (n : ℝ) ^ (-8 : ℤ) := by simp
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-8 : ℤ) := by
            have hWle : (W.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ W
            exact mul_le_mul_of_nonneg_right hWle (by positivity)
        _ = ((n : ℝ) ^ 7)⁻¹ := by
            rw [zpow_neg, show (n : ℝ) ^ (8 : ℤ) = (n : ℝ) * (n : ℝ) ^ 7 by
              norm_cast; ring, mul_inv, mul_inv_cancel_left₀ hn_pos.ne']
        _ ≤ 1 / 2 := by
            rw [inv_eq_one_div]
            refine one_div_le_one_div_of_le (by norm_num) ?_
            calc (2 : ℝ) ≤ (n : ℝ) := hn_ge2
              _ = (n : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (n : ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith
  obtain ⟨ω, hω₀, hωw⟩ := pmf_exists_not_mem_union μ E₀ W Ew hunion
  refine ⟨toS ω, ?_, ?_, ?_⟩
  · intro u hu
    simp only [toS, sampleSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk] at hu
    obtain ⟨a, _, rfl⟩ := hu
    exact a.2
  · simp only [E₀, Set.mem_ofPred_eq, not_le] at hω₀
    exact hω₀.le
  · refine hW_card.trans ?_
    rw [ncard_eq_filter_card]
    have hsub : W ⊆ Finset.univ.filter (fun w => w ∈ {w : V | w ∈ A ∧
        w ∈ setClosedNeighborhood G
          ((toS ω : Set V) ∪ (Stilde : Set V) ∪
            (setOpenNeighborhood G (toS ω : Set V) ∩
              setOpenNeighborhood G (Stilde : Set V)))}) := by
      intro w hw
      have hnot := hωw w hw
      simp only [Ew, Set.mem_ofPred_eq, not_not] at hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).1, hnot⟩
    exact_mod_cast Finset.card_le_card hsub

end MainClaims

/-! ### Lemma `lemma_technical` (general `q`-colorable, closed-ball, and literal forms) -/

section TechnicalLemma

variable {V : Type*} [Fintype V]

/-- **Generalized `q`-colorable closed-2-ball technical lemma** (consumed by B4 for `K₃` and `C₅`):
for `q ≥ 3`, `n = |V| ≥ 2`, a proper `q`-coloring `φ` with most frequent color class `A = φ⁻¹(a)`,
under (i) `Δ(G) ≤ n^{2/3}`, (ii-closed) `|N^{≤2}_G[v]| ≥ n - (1 / (4 q²)) n^{2/3}`, and (iii) for
every distinct `u ≠ v`, at most `n^{2/3}` vertices `w` satisfy `N(u) ∩ N(v) ∩ N(w) ≠ ∅`, there
exist `S ⊆ A` and `S̃ ⊆ V \ A`, each of size at most `(technicalConst q) * n^{1/3} * log n`, such
that `S ∪ S̃ ∪ (N(S) ∩ N(S̃))` dominates at least `n / (2 q)` vertices. -/
theorem lemma_technical_general {q : ℕ} (hq : 3 ≤ q) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn2 : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    (hball : ∀ v : V,
      (Fintype.card V : ℝ) - (1 / (4 * (q : ℝ) ^ 2)) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
        ((closedBall G 2 v).ncard : ℝ))
    (hcommon : ∀ u v : V, u ≠ v →
      ({w : V | ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z}.ncard : ℝ) ≤
        (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    (φ : G.Coloring (Fin q)) {a : Fin q}
    (ha : Fintype.card V ≤ q * (Finset.univ.filter (fun v => φ v = a)).card) :
    let A : Finset V := Finset.univ.filter (fun v => φ v = a)
    ∃ (S Stilde : Finset V), S ⊆ A ∧ Disjoint Stilde A ∧
      (S.card : ℝ) ≤ (technicalConst q : ℝ) * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) *
        Real.log (Fintype.card V : ℝ) ∧
      (Stilde.card : ℝ) ≤ (technicalConst q : ℝ) * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) *
        Real.log (Fintype.card V : ℝ) ∧
      (Fintype.card V : ℝ) / (2 * (q : ℝ)) ≤
        ((setClosedNeighborhood G
          ((S : Set V) ∪ (Stilde : Set V) ∪
            (setOpenNeighborhood G (S : Set V) ∩
              setOpenNeighborhood G (Stilde : Set V)))).ncard : ℝ) := by
  classical
  intro A
  set n : ℕ := Fintype.card V
  have hq_pos : (0 : ℝ) < q := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) < 2 := by
        have hlt := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
        have hneg : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
        rw [hneg] at hlt
        have hpos := Real.exp_pos (1 / 2 : ℝ)
        have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
        rw [lt_inv_comm₀ (by norm_num) hpos] at h1
        linarith
      rwa [← Real.log_lt_log_iff (Real.exp_pos _) (by norm_num), Real.log_exp] at this
    exact lt_of_lt_of_le h2 (Real.log_le_log (by norm_num) hn_ge2)
  have hr3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  by_cases hlarge : technicalThreshold q ≤ n
  · have hind : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w := by
      intro u hu w hw hadj
      exact φ.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hw).2.symm)
    have hAne : A.Nonempty := by
      apply Finset.card_pos.mp
      by_contra h0
      have : A.card = 0 := by omega
      rw [this, mul_zero] at ha
      omega
    obtain ⟨v_a, hva⟩ := hAne
    let x : V → V → V := fun u w =>
      if h : (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty then h.choose else v_a
    have hx : ∀ u w, (closedNeighborhood G u ∩ closedNeighborhood G w).Nonempty →
        x u w ∈ closedNeighborhood G u ∩ closedNeighborhood G w := by
      intro u w h
      simp only [x, h, dite_true]
      exact h.choose_spec
    have hex_f : ∀ y ∈ openBall G 2 v_a,
        (closedNeighborhood G y ∩ openNeighborhood G v_a).Nonempty := by
      intro y hy
      obtain ⟨hdist, hne⟩ := mem_openBall.mp hy
      have hne_top : G.edist v_a y ≠ ⊤ := ne_top_of_le_ne_top (by decide) hdist
      obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top hne_top
      have hwlen : w.length ≤ 2 := by
        have : (w.length : ℕ∞) ≤ 2 := hw ▸ hdist
        exact_mod_cast this
      cases w with
      | nil => exact absurd rfl hne
      | cons h1 rest =>
        cases rest with
        | nil =>
          exact ⟨y, mem_closedNeighborhood.mpr (Or.inr rfl), mem_openNeighborhood.mpr h1⟩
        | cons h2 rest2 =>
          cases rest2 with
          | nil =>
            exact ⟨_, mem_closedNeighborhood.mpr (Or.inl (G.symm.symm _ _ h2)),
              mem_openNeighborhood.mpr h1⟩
          | cons _ _ => simp at hwlen
    let f : V → V := fun y =>
      if h : y ∈ openBall G 2 v_a then (hex_f y h).choose else v_a
    have hf : ∀ y ∈ openBall G 2 v_a, f y ∈ closedNeighborhood G y ∩ openNeighborhood G v_a := by
      intro y hy
      simp only [f, hy, dite_true]
      exact (hex_f y hy).choose_spec
    obtain ⟨Stilde, hSt_sub, hSt_card, hmany⟩ :=
      claim_manyThreats_general hq G A hind ha hlarge hdeg hball hcommon hva x hx f hf
    have hn512 : 512 ≤ n := by
      have : 512 ≤ technicalThreshold q := by
        rw [technicalThreshold]
        calc 512 ≤ 300 * 3 := by omega
          _ ≤ 300 * q := Nat.mul_le_mul_left 300 hq
          _ ≤ (300 * q) ^ 6 := Nat.le_self_pow (by decide) _
      exact this.trans hlarge
    obtain ⟨S, hSA, hS_card, hdom⟩ :=
      claim_Domination G A Stilde hind hn512 x hx f hf hmany
    have hdisj : Disjoint Stilde A := by
      rw [Finset.disjoint_left]
      intro y hySt hyA
      have hadj : G.Adj v_a y := mem_openNeighborhood.mp (hSt_sub hySt)
      exact hind v_a hva y hyA hadj
    have hK_ge_200q : ((200 : ℝ) / 3 * (q : ℝ)) ≤ (technicalConst q : ℝ) := by
      have h1 : 200 * q ≤ technicalConst q := by
        rw [technicalConst, technicalThreshold]
        calc 200 * q ≤ 300 * q := by omega
          _ ≤ (300 * q) ^ 6 := Nat.le_self_pow (by decide) _
          _ ≤ 2 * (300 * q) ^ 6 := by omega
      have hcast : ((200 * q : ℕ) : ℝ) ≤ (technicalConst q : ℝ) := by exact_mod_cast h1
      have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
      push_cast at hcast
      linarith
    have hS_K : (S.card : ℝ) ≤
        (technicalConst q : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
      have h4 : (2 : ℝ) ≤ (technicalConst q : ℝ) * Real.log (n : ℝ) := by
        have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
        nlinarith
      calc (S.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := hS_card
        _ ≤ ((technicalConst q : ℝ) * Real.log (n : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (technicalConst q : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by ring
    have hSt_K : (Stilde.card : ℝ) ≤
        (technicalConst q : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
      calc (Stilde.card : ℝ)
          ≤ ((200 : ℝ) / 3 * (q : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := hSt_card
        _ ≤ (technicalConst q : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
            have hnn : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by positivity
            nlinarith
    let D : Set V := setClosedNeighborhood G
      ((S : Set V) ∪ (Stilde : Set V) ∪
        (setOpenNeighborhood G (S : Set V) ∩ setOpenNeighborhood G (Stilde : Set V)))
    have hdom_all : (n : ℝ) / (2 * (q : ℝ)) ≤ (D.ncard : ℝ) := by
      have hA_half : (n : ℝ) / (2 * (q : ℝ)) ≤ (A.card : ℝ) / 2 := by
        have hcast : (n : ℝ) ≤ (q : ℝ) * (A.card : ℝ) := by exact_mod_cast ha
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsub : {w : V | w ∈ A ∧ w ∈ D} ⊆ D := fun _ hw => hw.2
      have hcard_le : ({w : V | w ∈ A ∧ w ∈ D}.ncard : ℝ) ≤ (D.ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
      exact hA_half.trans (hdom.trans hcard_le)
    exact ⟨S, Stilde, hSA, hdisj, hS_K, hSt_K, hdom_all⟩
  · push Not at hlarge
    have hK_ge_n : (n : ℝ) ≤
        (technicalConst q : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
      have hn_lt : (n : ℝ) ≤ (technicalThreshold q : ℝ) := by exact_mod_cast hlarge.le
      have hK_eq : (technicalConst q : ℝ) = 2 * (technicalThreshold q : ℝ) := by
        rw [technicalConst]; push_cast; ring
      have hprod_ge : (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
        calc (1 / 2 : ℝ) = 1 * (1 / 2 : ℝ) := by ring
          _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul hr3_ge1 hlog2.le (by norm_num) (by positivity)
      calc (n : ℝ) ≤ (technicalThreshold q : ℝ) := hn_lt
        _ = (2 * (technicalThreshold q : ℝ)) * (1 / 2 : ℝ) := by ring
        _ ≤ (2 * (technicalThreshold q : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
        _ = (technicalConst q : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
            rw [hK_eq]; ring
    refine ⟨A, Finset.univ \ A, Finset.Subset.refl A, Finset.sdiff_disjoint, ?_, ?_, ?_⟩
    · have hAle : (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ A
      exact hAle.trans hK_ge_n
    · have hle : ((Finset.univ \ A).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Finset.card_le_univ (Finset.univ \ A)
      exact hle.trans hK_ge_n
    · have hall : setClosedNeighborhood G
          ((A : Set V) ∪ ((Finset.univ \ A : Finset V) : Set V) ∪
            (setOpenNeighborhood G (A : Set V) ∩
              setOpenNeighborhood G ((Finset.univ \ A : Finset V) : Set V))) = Set.univ := by
        ext w
        simp only [Set.mem_univ, iff_true, mem_setClosedNeighborhood]
        left; left
        by_cases hw : w ∈ A
        · exact Or.inl hw
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩))
      rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card, div_le_iff₀ (by positivity)]
      have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith

/-- Closed-2-ball specialization of Lemma `lemma_technical` for `3`-colorable graphs with
`n ≥ 2` (consumed by B4 in `Diam2Algorithm.lean`). -/
theorem lemma_technical_closed (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn2 : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    (hball : ∀ v : V,
      (Fintype.card V : ℝ) - (1 / 36 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
        ((closedBall G 2 v).ncard : ℝ))
    (hcommon : ∀ u v : V, u ≠ v →
      ({w : V | ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z}.ncard : ℝ) ≤
        (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    (φ : G.Coloring (Fin 3)) {a : Fin 3}
    (ha : ∀ c : Fin 3,
      (Finset.univ.filter (fun v => φ v = c)).card ≤
        (Finset.univ.filter (fun v => φ v = a)).card) :
    let A : Finset V := Finset.univ.filter (fun v => φ v = a)
    ∃ (S Stilde : Finset V), S ⊆ A ∧ Disjoint Stilde A ∧
      (S.card : ℝ) ≤ (technicalConst 3 : ℝ) * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) *
        Real.log (Fintype.card V : ℝ) ∧
      (Stilde.card : ℝ) ≤ (technicalConst 3 : ℝ) * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) *
        Real.log (Fintype.card V : ℝ) ∧
      (Fintype.card V : ℝ) / 6 ≤
        ((setClosedNeighborhood G
          ((S : Set V) ∪ (Stilde : Set V) ∪
            (setOpenNeighborhood G (S : Set V) ∩
              setOpenNeighborhood G (Stilde : Set V)))).ncard : ℝ) := by
  have ha_ge : Fintype.card V ≤ 3 * (Finset.univ.filter (fun v => φ v = a)).card := by
    have hsum : Fintype.card V =
        ∑ c : Fin 3, (Finset.univ.filter (fun v => φ v = c)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    calc Fintype.card V = ∑ c : Fin 3, (Finset.univ.filter (fun v => φ v = c)).card := hsum
      _ ≤ ∑ _c : Fin 3, (Finset.univ.filter (fun v => φ v = a)).card :=
          Finset.sum_le_sum fun c _ => ha c
      _ = 3 * (Finset.univ.filter (fun v => φ v = a)).card := by simp
  have hball' : ∀ v : V,
      (Fintype.card V : ℝ) - (1 / (4 * (3 : ℝ) ^ 2)) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
        ((closedBall G 2 v).ncard : ℝ) := by
    intro v; have := hball v; norm_num at this ⊢; exact this
  have hres := lemma_technical_general (q := 3) le_rfl G hn2 hdeg hball' hcommon φ ha_ge
  simpa only [show (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 by norm_num] using hres

/-- **Lemma `lemma_technical` (`main.tex:560-571`)**: exact literal statement with open
2-neighborhoods $N^{\le 2}_G(v)$ and an absolute constant $K$ valid for all finite graphs `G`. -/
theorem lemma_technical :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ v : V, (Fintype.card V : ℝ) - (1 / 36 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
        ((openBall G 2 v).ncard : ℝ)) →
      (∀ u v : V, u ≠ v →
        ({w : V | ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z}.ncard : ℝ) ≤
          (Fintype.card V : ℝ) ^ (2 / 3 : ℝ)) →
      ∀ (φ : G.Coloring (Fin 3)) (a : Fin 3),
        (∀ c : Fin 3,
          (Finset.univ.filter (fun v => φ v = c)).card ≤
            (Finset.univ.filter (fun v => φ v = a)).card) →
        let A : Finset V := Finset.univ.filter (fun v => φ v = a)
        ∃ (S Stilde : Finset V), S ⊆ A ∧ Disjoint Stilde A ∧
          (S.card : ℝ) ≤ K * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) *
            Real.log (Fintype.card V : ℝ) ∧
          (Stilde.card : ℝ) ≤ K * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) *
            Real.log (Fintype.card V : ℝ) ∧
          (Fintype.card V : ℝ) / 6 ≤
            ((setClosedNeighborhood G
              ((S : Set V) ∪ (Stilde : Set V) ∪
                (setOpenNeighborhood G (S : Set V) ∩
                  setOpenNeighborhood G (Stilde : Set V)))).ncard : ℝ) := by
  refine ⟨(technicalConst 3 : ℝ), by rw [technicalConst, technicalThreshold]; positivity, ?_⟩
  intro V _ G _ hdeg hball hcommon φ a ha
  classical
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hlt | hge2
  · interval_cases hcard : Fintype.card V
    · refine ⟨∅, ∅, Finset.empty_subset _, Finset.disjoint_empty_left _, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
    · exfalso
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have hv := hball v
      have hempty : openBall G 2 v = ∅ := by
        ext u
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hu
        have heq : u = v := Fintype.card_le_one_iff.mp (by omega) u v
        exact (mem_openBall.mp hu).2 heq
      rw [hempty, Set.ncard_empty] at hv
      norm_num at hv
  · have hball_closed : ∀ v : V,
        (Fintype.card V : ℝ) - (1 / 36 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
          ((closedBall G 2 v).ncard : ℝ) := by
      intro v
      refine (hball v).trans ?_
      exact_mod_cast Set.ncard_le_ncard (openBall_subset_closedBall G 2 v) (Set.toFinite _)
    exact lemma_technical_closed G hge2 hdeg hball_closed hcommon φ ha

end TechnicalLemma

end Papers.arxiv_2104_13860
