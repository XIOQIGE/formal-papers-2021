module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Towards a Practical,
   Budget-Oblivious Algorithm for the Adwords Problem under Small Bids", arXiv:2107.10777,
   https://arxiv.org/abs/2107.10777, DOI: https://doi.org/10.1007/s00453-026-01369-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10777.Adwords
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Online Optimality Upper Bound for `SMALL` Adwords

Unconditional unit-bid No-Surpassing (`adwordsNoSurpassing_unit`), the genuine `b`-matching
adversarial `(1 - 1/e + o(1))` online optimality upper bound
(`adwordsSmall_bMatching_eventually_le_one_sub_inv_exp`) with arbitrary budget `b ≥ 1` and
bid-to-budget ratio `1 / b`, and the universal small-bids `(1 - 1/e + o(1))` online optimality
upper bound (`adwordsSmall_eventually_le_one_sub_inv_exp`) against arbitrary causal randomized
online Adwords algorithms (`IsOnlineAdwordsAlg`) on `SMALL` instances satisfying
`AdwordsNoSurpassing` (`Prelim.tex`, lines 22–28; `Adwords.tex`, line 347).

## Main declarations

- `adwordsNoSurpassing_unit`.
- `adwordsSmall_bMatching_eventually_le_one_sub_inv_exp`.
- `adwordsSmall_eventually_le_one_sub_inv_exp`.

## Source correspondence

- `\label{sec.prelim}`, `\label{thm.Adwords-small}` (`Prelim.tex`, lines 22–28; `Adwords.tex`,
  line 347): `adwordsNoSurpassing_unit`, `adwordsSmall_bMatching_eventually_le_one_sub_inv_exp`,
  `adwordsSmall_eventually_le_one_sub_inv_exp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

private lemma card_filter_lt_fin_opt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun q : Fin n ↦ q.val < k).card = k := by
  have hbij : (Finset.univ.filter fun q : Fin n ↦ q.val < k) =
      (Finset.univ : Finset (Fin k)).map
        ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hq ↦ ⟨⟨q.val, hq⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

section OptimalityUpperBound

private lemma unit_leftoverWithoutAt_eq_of_cheaper {Q A : Type*} [Fintype Q] [Fintype A]
    (E : Set (Q × A)) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (j : A) (w : A → ℝ)
    {m : ℕ} (hm : m ≤ Fintype.card Q) {a : A} (ha : rankPrice w a < rankPrice w j) :
    adwLeftoverWithoutAt (canonicalTie A) E (fun _ _ ↦ 1) B ρ j w m a =
      adwLeftoverAt (canonicalTie A) E (fun _ _ ↦ 1) B ρ w m a := by
  rw [adwLeftoverWithoutAt_def]
  induction m generalizing a with
  | zero => simp [show a ≠ j from fun h ↦ (h ▸ ha).false]
  | succ s ih =>
    have hs : s < Fintype.card Q := Nat.lt_of_succ_le hm
    let ts : Fin (Fintype.card Q) := ⟨s, hs⟩; let tie := canonicalTie A
    let bid : Q → A → ℕ := fun _ _ ↦ 1; let B' := adwBudgetWithout B j
    have hsub : {x : A | (ρ ts, x) ∈ E ∧ 0 < adwLeftoverAt tie E bid B' ρ w s x} ⊆
        {x : A | (ρ ts, x) ∈ E ∧ 0 < adwLeftoverAt tie E bid B ρ w s x} := fun x hx ↦
      ⟨hx.1, lt_of_lt_of_le hx.2 (by
        have hle := adwLeftoverWithoutAt_le_adwLeftoverAt E bid B ρ (injective_canonicalTie A)
          j w s x
        rwa [adwLeftoverWithoutAt_def] at hle)⟩
    rcases hopt : adwStepChoice tie E bid w (ρ ts) (adwLeftoverAt tie E bid B ρ w s) with _ | r
    · have hnone : adwStepChoice tie E bid w (ρ ts) (adwLeftoverAt tie E bid B' ρ w s) = none := by
        rw [adwStepChoice_def, chooseBest_eq_none_iff] at hopt ⊢; exact fun x hx ↦ hopt x (hsub hx)
      rw [adwLeftoverAt_succ_none _ _ _ _ _ _ ts hnone,
        adwLeftoverAt_succ_none _ _ _ _ _ _ ts hopt]; exact ih hs.le ha
    · by_cases hr : rankPrice w r < rankPrice w j
      · have hr_in : r ∈ {x : A | (ρ ts, x) ∈ E ∧ 0 < adwLeftoverAt tie E bid B' ρ w s x} := by
          have hm' := mem_of_chooseBest_eq_some (adwStepChoice_def tie E bid w (ρ ts) _ ▸ hopt)
          refine ⟨hm'.1, ?_⟩
          have heq := ih hs.le hr; have hp := hm'.2; dsimp [tie, bid, B'] at hp ⊢; omega
        have hopt' : adwStepChoice tie E bid w (ρ ts) (adwLeftoverAt tie E bid B' ρ w s) =
            some r := by
          rw [adwStepChoice_def] at hopt ⊢
          exact chooseBest_subset_eq_some (injective_canonicalTie A) hsub hopt hr_in
        by_cases har : a = r
        · subst har
          rw [adwLeftoverAt_succ_some_self _ _ _ _ _ _ ts hopt',
            adwLeftoverAt_succ_some_self _ _ _ _ _ _ ts hopt]
          have heq := ih hs.le ha; dsimp [tie, bid, B', ts]; omega
        · rw [adwLeftoverAt_succ_some_ne _ _ _ _ _ _ ts har hopt',
            adwLeftoverAt_succ_some_ne _ _ _ _ _ _ ts har hopt]; exact ih hs.le ha
      · have har : a ≠ r := fun h ↦ hr (h ▸ ha)
        rw [adwLeftoverAt_succ_some_ne _ _ _ _ _ _ ts har hopt]
        rcases hopt' : adwStepChoice tie E bid w (ρ ts) (adwLeftoverAt tie E bid B' ρ w s)
          with _ | r'
        · rw [adwLeftoverAt_succ_none _ _ _ _ _ _ ts hopt']; exact ih hs.le ha
        · have har' : a ≠ r' := fun h ↦ by
            subst h
            have hm' := mem_of_chooseBest_eq_some (adwStepChoice_def tie E bid w (ρ ts) _ ▸ hopt')
            have hle := score_le_of_chooseBest_eq_some
              (adwStepChoice_def tie E bid w (ρ ts) _ ▸ hopt) (hsub hm')
            simp only [bid, Nat.cast_one, one_mul] at hle; linarith [not_lt.mp hr]
          rw [adwLeftoverAt_succ_some_ne _ _ _ _ _ _ ts har' hopt']; exact ih hs.le ha

/-- **Unconditional unit-bid No-Surpassing**: when all bids equal `1`, `AdwordsNoSurpassing` holds
for every bipartite graph `E`, budget vector `B`, and arrival order `ρ`. -/
theorem adwordsNoSurpassing_unit {Q A : Type*} [Fintype Q] [Fintype A] (E : Set (Q × A))
    (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) :
    AdwordsNoSurpassing E (fun _ _ ↦ 1) B ρ := by
  rw [adwordsNoSurpassing_iff]; intro j t _ w _ _ hstrict l hlE hLpos
  by_contra hgt; rw [not_le] at hgt
  have hprice : rankPrice w l < rankPrice w j := by
    simp only [Nat.cast_one, one_mul] at hgt; linarith
  have hL' : 0 < adwLeftoverAt (canonicalTie A) E (fun _ _ ↦ 1) (adwBudgetWithout B j) ρ
      w t.val l := by
    have heq := unit_leftoverWithoutAt_eq_of_cheaper E B ρ j w t.isLt.le hprice
    rw [adwLeftoverWithoutAt_def] at heq; rwa [heq]
  have hav : l ∈ {x : A | (ρ t, x) ∈ E ∧
      0 < adwLeftoverAt (canonicalTie A) E (fun _ _ ↦ 1) (adwBudgetWithout B j) ρ w t.val x} :=
    ⟨hlE, hL'⟩
  rcases hopt' : adwStepChoice (canonicalTie A) E (fun _ _ ↦ 1) w (ρ t)
      (adwLeftoverAt (canonicalTie A) E (fun _ _ ↦ 1) (adwBudgetWithout B j) ρ w t.val) with _ | r
  · rw [adwStepChoice_def, chooseBest_eq_none_iff] at hopt'; exact hopt' l hav
  · have hu := adwUtility_eq_of_chooseBest_some (canonicalTie A) E (fun _ _ ↦ 1)
      (adwBudgetWithout B j) ρ w t hopt'
    have hsc := score_le_of_chooseBest_eq_some
      (adwStepChoice_def (canonicalTie A) E (fun _ _ ↦ 1) w (ρ t) _ ▸ hopt') hav
    rw [adwUtilityWithout_def, hu] at hstrict; linarith

private lemma kvv_prefix_sum_le {m : ℕ} {x : ℕ → ℝ}
    (hstep : ∀ t < m, ((m - t : ℕ) : ℝ) * x t + (∑ s ∈ Finset.range t, x s) ≤ (t + 1 : ℝ)) :
    ∀ k < m, (∑ s ∈ Finset.range k, x s) ≤
      (k : ℝ) - ((m - k : ℕ) : ℝ) * ∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ) := by
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_lt hk
    have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk_lt
    have hmk1_eq : (((m - (k + 1) : ℕ) : ℝ)) = ((m - k : ℕ) : ℝ) - 1 := by
      rw [show m - (k + 1) = (m - k) - 1 by omega, Nat.cast_sub (by omega)]; simp
    have hSk := ih hk_lt; have hst := hstep k hk_lt
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hmk1_eq]
    have h1 : ((m - k : ℕ) : ℝ) * ((∑ s ∈ Finset.range k, x s) + x k) ≤
        (((m - k : ℕ) : ℝ) - 1) * (∑ s ∈ Finset.range k, x s) + ((k : ℝ) + 1) := by linarith
    have h2 : (((m - k : ℕ) : ℝ) - 1) * (∑ s ∈ Finset.range k, x s) ≤
        (((m - k : ℕ) : ℝ) - 1) *
          ((k : ℝ) - ((m - k : ℕ) : ℝ) * ∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hSk (by linarith)
    have h3 : ((m - k : ℕ) : ℝ) * ((∑ s ∈ Finset.range k, x s) + x k) ≤
        ((m - k : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - (((m - k : ℕ) : ℝ) - 1) *
          ((∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ)) + 1 / ((m - k : ℕ) : ℝ))) := by
      have hid : (((m - k : ℕ) : ℝ) - 1) *
            ((k : ℝ) - ((m - k : ℕ) : ℝ) * ∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ)) +
            ((k : ℝ) + 1) =
          ((m - k : ℕ) : ℝ) * (((k : ℝ) + 1) - (((m - k : ℕ) : ℝ) - 1) *
            ((∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ)) + 1 / ((m - k : ℕ) : ℝ))) := by
        field_simp [hmk_pos.ne']; ring
      push_cast; linarith
    exact le_of_mul_le_mul_left h3 hmk_pos

private lemma harmonic_tail_ge_log {m : ℕ} :
    ∀ k < m, Real.log (m : ℝ) - Real.log ((m - k : ℕ) : ℝ) ≤
      (∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ)) + (1 : ℝ) / ((m - k : ℕ) : ℝ) := by
  intro k hk; induction k with
  | zero =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hk
    simp [hm_pos.le]
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_lt hk; have hih := ih hk_lt
    have hmk : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk_lt
    have hmk1 : (0 : ℝ) < ((m - (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    have hlog := Real.log_le_sub_one_of_pos (div_pos hmk hmk1)
    rw [Real.log_div hmk.ne' hmk1.ne'] at hlog
    have hstep : ((m - k : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ) - 1 =
        (1 : ℝ) / ((m - (k + 1) : ℕ) : ℝ) := by
      have hsub : ((m - k : ℕ) : ℝ) = (((m - (k + 1) : ℕ) : ℝ)) + 1 := by
        rw [show m - k = (m - (k + 1)) + 1 by omega]; push_cast; rfl
      rw [hsub]; field_simp [hmk1.ne']; ring
    have h1 : Real.log ((m - k : ℕ) : ℝ) - Real.log ((m - (k + 1) : ℕ) : ℝ) ≤
        (1 : ℝ) / ((m - (k + 1) : ℕ) : ℝ) := hlog.trans_eq hstep
    calc Real.log (m : ℝ) - Real.log ((m - (k + 1) : ℕ) : ℝ)
        = (Real.log (m : ℝ) - Real.log ((m - k : ℕ) : ℝ)) +
            (Real.log ((m - k : ℕ) : ℝ) - Real.log ((m - (k + 1) : ℕ) : ℝ)) := by ring
      _ ≤ ((∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ)) +
            (1 : ℝ) / ((m - k : ℕ) : ℝ)) + (1 : ℝ) / ((m - (k + 1) : ℕ) : ℝ) := add_le_add hih h1
      _ = (∑ t ∈ Finset.range (k + 1), (1 : ℝ) / ((m - t : ℕ) : ℝ)) +
            (1 : ℝ) / ((m - (k + 1) : ℕ) : ℝ) := by rw [Finset.sum_range_succ]

private lemma kvv_total_sum_le {m : ℕ} (hm : 4 ≤ m) {x : ℕ → ℝ}
    (hstep : ∀ t < m, ((m - t : ℕ) : ℝ) * x t + (∑ s ∈ Finset.range t, x s) ≤ (t + 1 : ℝ))
    (hone : ∀ t < m, x t ≤ 1) :
    (∑ s ∈ Finset.range m, x s) ≤ (m : ℝ) * (1 - (Real.exp 1)⁻¹) + 2 := by
  have hexp_le_four : Real.exp 1 ≤ 4 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
    exact (Real.exp_le_exp.mpr hlog4).trans_eq (Real.exp_log (by norm_num))
  let r : ℕ := ⌊(m : ℝ) / Real.exp 1⌋₊
  have hr_ge_one : 1 ≤ r := Nat.le_floor (by
    simpa using (one_le_div (Real.exp_pos 1)).mpr (hexp_le_four.trans (by exact_mod_cast hm)))
  have hr_lt_m : r < m := by
    have hlt : (m : ℝ) / Real.exp 1 < (m : ℝ) :=
      div_lt_self (by exact_mod_cast (by omega : 0 < m)) (Real.one_lt_exp_iff.mpr zero_lt_one)
    exact_mod_cast (Nat.floor_le (div_nonneg (Nat.cast_nonneg m) (Real.exp_pos 1).le)).trans_lt hlt
  let k : ℕ := m - r; have hk_lt : k < m := by omega
  have hpref := kvv_prefix_sum_le hstep k hk_lt; have hharm := harmonic_tail_ge_log k hk_lt
  rw [show m - k = r by omega] at hpref hharm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_le : (r : ℝ) ≤ (m : ℝ) / Real.exp 1 :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg m) (Real.exp_pos 1).le)
  have hlog_ge_one : 1 ≤ Real.log (m : ℝ) - Real.log (r : ℝ) := by
    rw [← Real.log_div (by exact_mod_cast (by omega : m ≠ 0)) hr_pos.ne', ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hr_pos).mpr
      ((mul_comm (Real.exp 1) (r : ℝ)) ▸ (le_div_iff₀ (Real.exp_pos 1)).mp hr_le))
  have htail : (∑ i ∈ Finset.range r, x (k + i)) ≤ (r : ℝ) :=
    (Finset.sum_le_sum fun i hi ↦ hone (k + i) (by rw [Finset.mem_range] at hi; omega)).trans_eq
      (by simp)
  have hsplit : (∑ s ∈ Finset.range m, x s) =
      (∑ s ∈ Finset.range k, x s) + ∑ i ∈ Finset.range r, x (k + i) := by
    rw [← Finset.sum_range_add x k r, show k + r = m by omega]
  have hk_cast : (k : ℝ) = (m : ℝ) - (r : ℝ) := by dsimp [k]; rw [Nat.cast_sub hr_lt_m.le]
  have hprod : (r : ℝ) * 1 ≤
      (r : ℝ) * ((∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ)) + (1 : ℝ) / (r : ℝ)) :=
    mul_le_mul_of_nonneg_left (hlog_ge_one.trans hharm) hr_pos.le
  have hprod_eq :
      (r : ℝ) * ((∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ)) + (1 : ℝ) / (r : ℝ)) =
        (r : ℝ) * (∑ t ∈ Finset.range k, (1 : ℝ) / ((m - t : ℕ) : ℝ)) + 1 := by
    rw [mul_add, mul_one_div_cancel hr_pos.ne']
  have hr_gt : (m : ℝ) / Real.exp 1 - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
  have hdiv : (m : ℝ) - (m : ℝ) / Real.exp 1 + 2 = (m : ℝ) * (1 - (Real.exp 1)⁻¹) + 2 := by ring
  linarith

private def advState {m : ℕ} (b : ℕ) (load : Set (Fin (m * b) × Fin m) → ℕ → Fin m → ℝ) :
    ℕ → Set (Fin (m * b) × Fin m) × Finset (Fin m)
  | 0 => (Set.univ, Finset.univ)
  | s + 1 =>
      let st := advState b load s
      match chooseBest (canonicalTie (Fin m)) {j : Fin m | j ∈ st.2}
          (fun j ↦ -load st.1 ((s + 1) * b) j) with
      | none => st
      | some a =>
          ({e | (e.1.val < (s + 1) * b ∧ e ∈ st.1) ∨
              ((s + 1) * b ≤ e.1.val ∧ e.2 ∈ st.2.erase a)},
            st.2.erase a)

private lemma advState_succ_of_some {m : ℕ} (b : ℕ)
    (load : Set (Fin (m * b) × Fin m) → ℕ → Fin m → ℝ) (s : ℕ) {a : Fin m}
    (hcb : chooseBest (canonicalTie (Fin m)) {j : Fin m | j ∈ (advState b load s).2}
      (fun j ↦ -load (advState b load s).1 ((s + 1) * b) j) = some a) :
    advState b load (s + 1) =
      ({e | (e.1.val < (s + 1) * b ∧ e ∈ (advState b load s).1) ∨
        ((s + 1) * b ≤ e.1.val ∧ e.2 ∈ ((advState b load s).2).erase a)},
        ((advState b load s).2).erase a) := by
  conv_lhs => unfold advState
  dsimp only
  rw [hcb]

/-- **Genuine `b`-matching `(1 - 1/e + o(1))` optimality upper bound on `SMALL`**: for every
budget `b ≥ 1` and `ε > 0`, eventually for all `m : ℕ`, every causal online Adwords algorithm
`alg` on `Fin (m * b) × Fin m` faces a valid `SMALL` instance `(E, bid, B, P, ρ)` with
`smallBidRatio = 0`, uniform bid-to-budget ratio `bid q j / B j = 1 / b`, a complete offline
matching `P`, and `AdwordsNoSurpassing`, where `E[w(alg)] / w(P) ≤ 1 - e⁻¹ + ε`. -/
theorem adwordsSmall_bMatching_eventually_le_one_sub_inv_exp {b : ℕ} (hb : 1 ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (alg : Ω → Set (Fin (m * b) × Fin m) → (Fin (m * b) → Fin m → ℕ) → (Fin m → ℕ) →
          (Fin (Fintype.card (Fin (m * b))) ≃ Fin (m * b)) → Finset (Fin (m * b) × Fin m)),
        IsOnlineAdwordsAlg alg →
        ∃ (E : Set (Fin (m * b) × Fin m)) (bid : Fin (m * b) → Fin m → ℕ) (B : Fin m → ℕ)
          (P : Finset (Fin (m * b) × Fin m))
          (ρ : Fin (Fintype.card (Fin (m * b))) ≃ Fin (m * b)),
          smallBidRatio E bid B = 0 ∧
            (∀ q j, (bid q j : ℝ) / (B j : ℝ) = 1 / (b : ℝ)) ∧
            IsGeneralAdwordsInstance E bid B ∧
            IsCompleteAdwordsMatching E bid B P ∧
            AdwordsNoSurpassing E bid B ρ ∧
            (∫ ω, (adwordsWeight bid (alg ω E bid B ρ) : ℝ) ∂μ) / (adwordsWeight bid P : ℝ) ≤
              1 - (Real.exp 1)⁻¹ + ε := by
  rw [Filter.eventually_atTop]; refine ⟨max 4 (⌈2 / ε⌉₊ + 1), fun m hm Ω _ μ _ alg halg ↦ ?_⟩
  have hm4 : 4 ≤ m := (le_max_left _ _).trans hm
  have hb_pos : 0 < b := hb
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_eps : (2 : ℝ) ≤ ε * (m : ℝ) := by
    have h1 : 2 / ε < (m : ℝ) := (Nat.le_ceil (2 / ε)).trans_lt
      (by exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hm)))
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  let bid : Fin (m * b) → Fin m → ℕ := fun _ _ ↦ 1
  let B : Fin m → ℕ := fun _ ↦ b
  let ρ : Fin (Fintype.card (Fin (m * b))) ≃ Fin (m * b) := finCongr (Fintype.card_fin (m * b))
  obtain ⟨hfeas, hcausal, hmeas⟩ := isOnlineAdwordsAlg_iff.mp halg
  have hgen : ∀ G : Set (Fin (m * b) × Fin m), IsGeneralAdwordsInstance G bid B := fun _ ↦
    isGeneralAdwordsInstance_iff.mpr ⟨fun _ _ _ ↦ Nat.one_pos, fun _ ↦ hb_pos, fun _ _ _ ↦ hb⟩
  let prob : Set (Fin (m * b) × Fin m) → Fin (m * b) → Fin m → ℝ :=
    fun G q j ↦ μ.real {ω | (q, j) ∈ alg ω G bid B ρ}
  let load : Set (Fin (m * b) × Fin m) → ℕ → Fin m → ℝ :=
    fun G k j ↦ ∑ q ∈ Finset.univ.filter (fun q : Fin (m * b) ↦ q.val < k), prob G q j
  have hpick : ∀ s : ℕ, (advState b load s).2.Nonempty →
      ∃ a ∈ (advState b load s).2,
        chooseBest (canonicalTie (Fin m)) {j : Fin m | j ∈ (advState b load s).2}
          (fun j ↦ -load (advState b load s).1 ((s + 1) * b) j) = some a ∧
        ∀ j ∈ (advState b load s).2,
          load (advState b load s).1 ((s + 1) * b) a ≤
            load (advState b load s).1 ((s + 1) * b) j :=
    fun s ⟨x, hx⟩ ↦ by
      rcases hcb : chooseBest (canonicalTie (Fin m)) {j : Fin m | j ∈ (advState b load s).2}
          (fun j ↦ -load (advState b load s).1 ((s + 1) * b) j) with _ | a
      · exfalso; exact chooseBest_eq_none_iff.mp hcb x hx
      · refine ⟨a, mem_of_chooseBest_eq_some hcb, rfl, fun j hj ↦ ?_⟩
        have hsc := score_le_of_chooseBest_eq_some (k := j) hcb hj; linarith
  have hcard : ∀ t ≤ m, (advState b load t).2.card = m - t := fun t ht ↦ by
    induction t with
    | zero => simp [advState]
    | succ s ih =>
      have ihs := ih (Nat.le_of_succ_le ht)
      obtain ⟨a, ha, hcb, _⟩ := hpick s (Finset.card_pos.mp (by omega))
      rw [advState_succ_of_some b load s hcb, Finset.card_erase_of_mem ha, ihs]; omega
  have hstep_eq : ∀ s < m, ∃ a ∈ (advState b load s).2,
      (∀ j ∈ (advState b load s).2,
        load (advState b load s).1 ((s + 1) * b) a ≤
          load (advState b load s).1 ((s + 1) * b) j) ∧
      (advState b load (s + 1)).1 =
        {e | (e.1.val < (s + 1) * b ∧ e ∈ (advState b load s).1) ∨
          ((s + 1) * b ≤ e.1.val ∧ e.2 ∈ ((advState b load s).2).erase a)} ∧
      (advState b load (s + 1)).2 = ((advState b load s).2).erase a := fun s hs ↦ by
    obtain ⟨a, ha, hcb, hmin⟩ := hpick s (Finset.card_pos.mp (by rw [hcard s hs.le]; omega))
    have hsucc := advState_succ_of_some b load s hcb
    exact ⟨a, ha, hmin, congrArg Prod.fst hsucc, congrArg Prod.snd hsucc⟩
  have hR_sub : ∀ {t₁ t₂}, t₁ ≤ t₂ → t₂ ≤ m → (advState b load t₂).2 ⊆ (advState b load t₁).2 := by
    intro t₁ t₂ hle ht₂; induction hle with
    | refl => exact Finset.Subset.refl _
    | @step s _ ih =>
      obtain ⟨a, _, _, _, hR⟩ := hstep_eq s (by omega)
      exact hR ▸ (Finset.erase_subset a _).trans (ih (by omega))
  have hE_agree : ∀ {t₁ t₂}, t₁ ≤ t₂ → t₂ ≤ m → ∀ q : Fin (m * b), q.val < t₁ * b →
      ∀ j : Fin m, (q, j) ∈ (advState b load t₁).1 ↔ (q, j) ∈ (advState b load t₂).1 := by
    intro t₁ t₂ hle ht₂ q hq j; induction hle with
    | refl => rfl
    | @step s h1 ih =>
      obtain ⟨a, _, _, hE1, _⟩ := hstep_eq s (by omega)
      have hqs : q.val < (s + 1) * b :=
        lt_of_lt_of_le hq (Nat.mul_le_mul_right b (Nat.le_succ_of_le h1))
      rw [ih (by omega), hE1]; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ Or.inl ⟨hqs, h⟩,
        fun h ↦ h.elim And.right fun h2 ↦ absurd hqs (not_lt.mpr h2.1)⟩
  have hE_tail : ∀ t ≤ m, ∀ q : Fin (m * b), t * b ≤ q.val → ∀ j : Fin m,
      (q, j) ∈ (advState b load t).1 ↔ j ∈ (advState b load t).2 := by
    intro t ht q hq j; induction t with
    | zero => simp [advState]
    | succ s _ =>
      obtain ⟨a, _, _, hE1, hR1⟩ := hstep_eq s (by omega)
      rw [hE1, hR1]; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 (not_lt.mpr hq)) And.right,
        fun h ↦ Or.inr ⟨hq, h⟩⟩
  let E : Set (Fin (m * b) × Fin m) := (advState b load m).1
  have hE_mem : ∀ (q : Fin (m * b)) (j : Fin m),
      (q, j) ∈ E ↔ j ∈ (advState b load (q.val / b)).2 := fun q j ↦ by
    have hs : q.val / b < m := (Nat.div_lt_iff_lt_mul hb_pos).mpr q.isLt
    have hq_ge : q.val / b * b ≤ q.val := Nat.div_mul_le_self q.val b
    have hq_lt : q.val < (q.val / b + 1) * b := by
      have hmod := Nat.mod_lt q.val hb_pos
      have hdm : q.val / b * b + q.val % b = q.val := by rw [mul_comm]; exact Nat.div_add_mod _ _
      rw [Nat.add_mul, one_mul]; omega
    have h1 := (hE_agree hs le_rfl q hq_lt j).symm
    obtain ⟨_, _, _, hE1, _⟩ := hstep_eq (q.val / b) hs
    have h2 : (q, j) ∈ (advState b load (q.val / b + 1)).1 ↔
        (q, j) ∈ (advState b load (q.val / b)).1 := by
      rw [hE1]; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.right fun h2 ↦ absurd hq_lt (not_lt.mpr h2.1),
        fun h ↦ Or.inl ⟨hq_lt, h⟩⟩
    exact (h1.trans h2).trans (hE_tail (q.val / b) hs.le q hq_ge j)
  let chosen : Fin m → Fin m := fun s ↦ Classical.choose (hstep_eq s.val s.isLt)
  have hchosen_spec : ∀ s : Fin m, chosen s ∈ (advState b load s.val).2 ∧
      (∀ j ∈ (advState b load s.val).2,
        load (advState b load s.val).1 ((s.val + 1) * b) (chosen s) ≤
          load (advState b load s.val).1 ((s.val + 1) * b) j) ∧
      (advState b load (s.val + 1)).2 = ((advState b load s.val).2).erase (chosen s) := fun s ↦ by
    have hsp := Classical.choose_spec (hstep_eq s.val s.isLt)
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.2⟩
  have hchosen_inj : Function.Injective chosen := fun s₁ s₂ heq ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hm₂ := hR_sub hlt s₂.isLt.le (hchosen_spec s₂).1
      rw [(hchosen_spec s₁).2.2, ← heq] at hm₂; exact Finset.notMem_erase _ _ hm₂
    · have hm₁ := hR_sub hlt s₁.isLt.le (hchosen_spec s₁).1
      rw [(hchosen_spec s₂).2.2, heq] at hm₁; exact Finset.notMem_erase _ _ hm₁
  have hchosen_bij : Function.Bijective chosen := Finite.injective_iff_bijective.mp hchosen_inj
  let roundOf : Fin (m * b) → Fin m :=
    fun q ↦ ⟨q.val / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr q.isLt⟩
  let emb : Fin (m * b) ↪ Fin (m * b) × Fin m :=
    ⟨fun q ↦ (q, chosen (roundOf q)), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let P : Finset (Fin (m * b) × Fin m) := Finset.univ.map emb
  have hP_comp : IsCompleteAdwordsMatching E bid B P := by
    rw [isCompleteAdwordsMatching_iff]; refine ⟨isQueryMatching_iff.mpr ⟨fun e he ↦ ?_,
      fun e₁ he₁ e₂ he₂ hq ↦ ?_⟩, fun j ↦ ?_⟩
    · obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp he
      exact (hE_mem q (chosen (roundOf q))).mpr (hchosen_spec (roundOf q)).1
    · obtain ⟨q₁, _, rfl⟩ := Finset.mem_map.mp he₁
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_map.mp he₂
      have h12 : q₁ = q₂ := hq; subst h12; rfl
    · obtain ⟨s₀, rfl⟩ := hchosen_bij.2 j
      let f : Fin b ↪ Fin (m * b) :=
        ⟨fun r ↦ ⟨s₀.val * b + r.val, by
            have h1 : (s₀.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b s₀.isLt
            rw [Nat.add_mul, one_mul] at h1; omega⟩,
          fun r₁ r₂ h ↦ Fin.ext (by
            have hv : s₀.val * b + r₁.val = s₀.val * b + r₂.val := Fin.mk.inj h; omega)⟩
      have hfib : matchedQueriesFor P (chosen s₀) = Finset.univ.map f := by
        ext q; rw [mem_matchedQueriesFor, Finset.mem_map]
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        refine ⟨fun ⟨q', h⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
        · obtain ⟨rfl, hc⟩ := Prod.mk.inj h
          have hrd : q'.val / b = s₀.val := congrArg Fin.val (hchosen_inj hc)
          refine ⟨⟨q'.val % b, Nat.mod_lt q'.val hb_pos⟩, Fin.ext ?_⟩
          change s₀.val * b + q'.val % b = q'.val
          rw [← hrd, mul_comm]; exact Nat.div_add_mod q'.val b
        · refine ⟨q, Prod.ext rfl (congrArg chosen (Fin.ext ?_))⟩
          change q.val / b = s₀.val
          rw [← hr]; change (s₀.val * b + r.val) / b = s₀.val
          rw [add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt r.isLt, zero_add]
      rw [hfib]; simp [bid, B]
  have hload_causal : ∀ (t : Fin m) (j : Fin m),
      load (advState b load t.val).1 ((t.val + 1) * b) j = load E ((t.val + 1) * b) j :=
    fun t j ↦ by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqt : q.val < (t.val + 1) * b := (Finset.mem_filter.mp hq).2
      have heq_set : {ω | (q, j) ∈ alg ω (advState b load t.val).1 bid B ρ} =
          {ω | (q, j) ∈ alg ω E bid B ρ} := by
        ext ω
        have hqρ : ρ ⟨q.val, by rw [Fintype.card_fin]; exact q.isLt⟩ = q := Fin.ext rfl
        rw [← hqρ]
        exact hcausal ω (advState b load t.val).1 E bid bid B ρ ρ ((t.val + 1) * b)
          (fun s hs ↦ ⟨rfl, fun l ↦ ⟨by
            have hs_lt : (ρ s).val < (t.val + 1) * b := hs
            have h1 := hE_agree t.isLt le_rfl (ρ s) hs_lt l
            obtain ⟨_, _, _, hE1, _⟩ := hstep_eq t.val t.isLt
            have h2 : (ρ s, l) ∈ (advState b load (t.val + 1)).1 ↔
                (ρ s, l) ∈ (advState b load t.val).1 := by
              rw [hE1]; simp only [Set.mem_ofPred_eq]
              exact ⟨fun h ↦ h.elim And.right fun h2 ↦ absurd hs_lt (not_lt.mpr h2.1),
                fun h ↦ Or.inl ⟨hs_lt, h⟩⟩
            exact h2.symm.trans h1, fun _ ↦ rfl⟩⟩)
          ⟨q.val, by rw [Fintype.card_fin]; exact q.isLt⟩ hqt j
      simp only [prob, heq_set]
  have hno_future : ∀ (s : Fin m) (k : ℕ), (s.val + 1) * b ≤ k →
      load E k (chosen s) = load E ((s.val + 1) * b) (chosen s) := fun s k hsk ↦ by
    have hsub : Finset.univ.filter (fun q : Fin (m * b) ↦ q.val < (s.val + 1) * b) ⊆
        Finset.univ.filter (fun q : Fin (m * b) ↦ q.val < k) := fun q hq ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, lt_of_lt_of_le (Finset.mem_filter.mp hq).2 hsk⟩
    refine (Finset.sum_subset hsub fun q _ hnot ↦ ?_).symm
    have hge : (s.val + 1) * b ≤ q.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
    have hnotE : (q, chosen s) ∉ E := fun hm ↦ by
      have hs_le : s.val + 1 ≤ q.val / b := (Nat.le_div_iff_mul_le hb_pos).mpr hge
      have hq_le : q.val / b ≤ m := ((Nat.div_lt_iff_lt_mul hb_pos).mpr q.isLt).le
      have hm' := hR_sub hs_le hq_le ((hE_mem q (chosen s)).mp hm)
      rw [(hchosen_spec s).2.2] at hm'; exact Finset.notMem_erase _ _ hm'
    have hempty : {ω | (q, chosen s) ∈ alg ω E bid B ρ} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hm ↦ hnotE ((isQueryMatching_iff.mp (isFeasibleAdwordsMatching_iff.mp
        (hfeas ω E bid B ρ (hgen E))).1).1 _ hm)
    simp [prob, hempty]
  let x : ℕ → ℝ := fun t ↦
    match Nat.decLt t m with
    | isTrue ht => load E (m * b) (chosen ⟨t, ht⟩) / (b : ℝ)
    | isFalse _ => 0
  have hx_eq : ∀ {t : ℕ} (ht : t < m), x t = load E (m * b) (chosen ⟨t, ht⟩) / (b : ℝ) :=
    fun {t} ht ↦ by dsimp [x]; split <;> [rfl; contradiction]
  have hind_eq : ∀ (q : Fin (m * b)) (j : Fin m),
      prob E q j = ∫ ω, (if (q, j) ∈ alg ω E bid B ρ then (1 : ℝ) else 0) ∂μ := fun q j ↦ by
    have heq : (fun ω ↦ if (q, j) ∈ alg ω E bid B ρ then (1 : ℝ) else 0) =
        {ω | (q, j) ∈ alg ω E bid B ρ}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : (q, j) ∈ alg ω E bid B ρ <;> simp [h]
    exact (integral_indicator_one (hmeas E bid B ρ q j)).symm.trans (congrArg (integral μ) heq.symm)
  have hind_int : ∀ (q : Fin (m * b)) (j : Fin m),
      Integrable (fun ω ↦ if (q, j) ∈ alg ω E bid B ρ then (1 : ℝ) else 0) μ := fun q j ↦ by
    have heq : (fun ω ↦ if (q, j) ∈ alg ω E bid B ρ then (1 : ℝ) else 0) =
        {ω | (q, j) ∈ alg ω E bid B ρ}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : (q, j) ∈ alg ω E bid B ρ <;> simp [h]
    rw [heq]; exact (integrable_const (1 : ℝ)).indicator (hmeas E bid B ρ q j)
  have hx_one : ∀ t < m, x t ≤ 1 := fun t ht ↦ by
    rw [hx_eq ht, div_le_one hb_rpos]; let j := chosen ⟨t, ht⟩
    have hfilt : Finset.univ.filter (fun q : Fin (m * b) ↦ q.val < m * b) = Finset.univ := by
      ext q; simp
    dsimp only [load]; rw [hfilt]; simp_rw [hind_eq]
    rw [← integral_finsetSum Finset.univ fun q _ ↦ hind_int q j]
    refine (integral_mono (integrable_finsetSum _ fun q _ ↦ hind_int q j)
      (integrable_const (b : ℝ)) fun ω ↦ ?_).trans (by simp [Measure.real])
    have hfj := (isFeasibleAdwordsMatching_iff.mp (hfeas ω E bid B ρ (hgen E))).2 j
    have hf : (Finset.univ.filter fun q : Fin (m * b) ↦ (q, j) ∈ alg ω E bid B ρ) =
        matchedQueriesFor (alg ω E bid B ρ) j := by ext q; simp [mem_matchedQueriesFor]
    rw [← Finset.sum_filter, hf]; simpa [bid, B] using (Nat.cast_le (α := ℝ)).mpr hfj
  have hx_step : ∀ t < m, ((m - t : ℕ) : ℝ) * x t + (∑ s ∈ Finset.range t, x s) ≤ (t + 1 : ℝ) := by
    intro t ht; let qt : Fin m := ⟨t, ht⟩
    have hbx : (b : ℝ) * x t = load (advState b load t).1 ((t + 1) * b) (chosen qt) := by
      rw [hx_eq ht, mul_div_cancel₀ _ hb_rpos.ne', hload_causal qt (chosen qt),
        hno_future qt (m * b) (Nat.mul_le_mul_right b qt.isLt)]
    have hRt_part : ∀ j : Fin m, j ∈ (advState b load t).2 ↔
        ∀ s : Fin m, s.val < t → j ≠ chosen s := fun j ↦ by
      suffices h : ∀ k ≤ m, j ∈ (advState b load k).2 ↔ ∀ s : Fin m, s.val < k → j ≠ chosen s from
        h t ht.le
      intro k hk; induction k with
      | zero => simp [advState]
      | succ r ih =>
        let qr : Fin m := ⟨r, hk⟩
        rw [(hchosen_spec qr).2.2, Finset.mem_erase, ih (Nat.le_of_succ_le hk)]
        refine ⟨fun ⟨hne, hall⟩ s hs ↦ ?_, fun hall ↦ ⟨hall qr (Nat.lt_succ_self r),
          fun s hs ↦ hall s (Nat.lt_succ_of_lt hs)⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
        exacts [hall s hlt, (Fin.ext heq : s = qr) ▸ hne]
    have hdisj : Disjoint ((advState b load t).2)
        ((Finset.univ.filter fun s : Fin m ↦ s.val < t).image chosen) := by
      rw [Finset.disjoint_left]; intro j hj hmem
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hmem
      exact (hRt_part (chosen s)).mp hj s (Finset.mem_filter.mp hs).2 rfl
    have hunion : (advState b load t).2 ∪
        ((Finset.univ.filter fun s : Fin m ↦ s.val < t).image chosen) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_image,
        Finset.mem_filter, true_and]
      by_cases hj : j ∈ (advState b load t).2
      · exact Or.inl hj
      · rw [hRt_part] at hj; push Not at hj; obtain ⟨s, hs, rfl⟩ := hj; exact Or.inr ⟨s, hs, rfl⟩
    have hR_lb : ((m - t : ℕ) : ℝ) * ((b : ℝ) * x t) ≤
        ∑ j ∈ (advState b load t).2, load E ((t + 1) * b) j := by
      calc ((m - t : ℕ) : ℝ) * ((b : ℝ) * x t) = ∑ _j ∈ (advState b load t).2, ((b : ℝ) * x t) := by
              rw [Finset.sum_const, hcard t ht.le, nsmul_eq_mul]
        _ ≤ ∑ j ∈ (advState b load t).2, load E ((t + 1) * b) j := Finset.sum_le_sum fun j hj ↦ by
              rw [hbx, ← hload_causal qt j]; exact (hchosen_spec qt).2.1 j hj
    have hS_eq : (b : ℝ) * (∑ s ∈ Finset.range t, x s) =
        ∑ j ∈ (Finset.univ.filter fun s : Fin m ↦ s.val < t).image chosen,
          load E ((t + 1) * b) j := by
      rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h ↦ hchosen_inj h)]
      refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_range.mp hk).trans ht⟩)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
        (fun _ _ _ _ h ↦ Fin.mk.inj h)
        (fun s hs ↦ ⟨s.val, Finset.mem_range.mpr (Finset.mem_filter.mp hs).2, Fin.ext rfl⟩)
        fun k hk ↦ ?_
      have hkt : k < m := (Finset.mem_range.mp hk).trans ht
      have hkle : (k + 1) * b ≤ (t + 1) * b :=
        Nat.mul_le_mul_right b (Nat.succ_le_succ (Finset.mem_range.mp hk).le)
      rw [hx_eq hkt, mul_div_cancel₀ _ hb_rpos.ne',
        hno_future ⟨k, hkt⟩ (m * b) (Nat.mul_le_mul_right b hkt),
        hno_future ⟨k, hkt⟩ ((t + 1) * b) hkle]
    have htot_le : (∑ j : Fin m, load E ((t + 1) * b) j) ≤ (b : ℝ) * (t + 1 : ℝ) := by
      dsimp only [load]; rw [Finset.sum_comm]
      calc (∑ q ∈ Finset.univ.filter (fun q : Fin (m * b) ↦ q.val < (t + 1) * b),
              ∑ j : Fin m, prob E q j)
          ≤ ∑ _q ∈ Finset.univ.filter (fun q : Fin (m * b) ↦ q.val < (t + 1) * b), (1 : ℝ) :=
            Finset.sum_le_sum fun q _ ↦ by
              simp_rw [hind_eq q]; rw [← integral_finsetSum Finset.univ fun j _ ↦ hind_int q j]
              refine (integral_mono (integrable_finsetSum _ fun j _ ↦ hind_int q j)
                (integrable_const 1) fun ω ↦ ?_).trans (by simp [Measure.real])
              have hqm := (isQueryMatching_iff.mp (isFeasibleAdwordsMatching_iff.mp
                (hfeas ω E bid B ρ (hgen E))).1).2
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
                (Prod.mk.inj (hqm (q, j₁) (Finset.mem_filter.mp hj₁).2
                  (q, j₂) (Finset.mem_filter.mp hj₂).2 rfl)).2
        _ = (b : ℝ) * (t + 1 : ℝ) := by
            rw [Finset.sum_const,
              card_filter_lt_fin_opt (m * b) ((t + 1) * b) (Nat.mul_le_mul_right b ht),
              nsmul_eq_mul, mul_one]
            push_cast; ring
    have hsplit_univ : (∑ j : Fin m, load E ((t + 1) * b) j) =
        (∑ j ∈ (advState b load t).2, load E ((t + 1) * b) j) +
          ∑ j ∈ (Finset.univ.filter fun s : Fin m ↦ s.val < t).image chosen,
            load E ((t + 1) * b) j := by
      rw [← Finset.sum_union hdisj, hunion]
    have hmul : (b : ℝ) * (((m - t : ℕ) : ℝ) * x t + ∑ s ∈ Finset.range t, x s) ≤
        (b : ℝ) * (t + 1 : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul hb_rpos
  have hsum_x := kvv_total_sum_le hm4 hx_step hx_one
  have hexp_eq : (∫ ω, (adwordsWeight bid (alg ω E bid B ρ) : ℝ) ∂μ) =
      (b : ℝ) * ∑ s ∈ Finset.range m, x s := by
    have hpw_w : ∀ ω : Ω, (adwordsWeight bid (alg ω E bid B ρ) : ℝ) =
        ∑ j : Fin m, ∑ q : Fin (m * b),
          if (q, j) ∈ alg ω E bid B ρ then (1 : ℝ) else 0 := fun ω ↦ by
      rw [adwordsWeight_def, sum_queryMatching_eq_sum_fiber _ bid]; push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hf : (Finset.univ.filter fun q : Fin (m * b) ↦ (q, j) ∈ alg ω E bid B ρ) =
          matchedQueriesFor (alg ω E bid B ρ) j := by ext q; simp [mem_matchedQueriesFor]
      rw [← Finset.sum_filter, hf]; simp [bid]
    rw [funext hpw_w, integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hind_int q j]
    have h1 : (∑ j : Fin m, ∫ ω, (∑ q : Fin (m * b),
        if (q, j) ∈ alg ω E bid B ρ then (1 : ℝ) else 0) ∂μ) =
        ∑ j : Fin m, load E (m * b) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun q _ ↦ hind_int q j]
      have hfilt : Finset.univ.filter (fun q : Fin (m * b) ↦ q.val < m * b) = Finset.univ := by
        ext q; simp
      dsimp only [load]; rw [hfilt]; exact Finset.sum_congr rfl fun q _ ↦ (hind_eq q j).symm
    rw [h1, ← Equiv.sum_comp (Equiv.ofBijective chosen hchosen_bij), Finset.mul_sum]
    exact Finset.sum_bij (fun s _ ↦ s.val) (fun s _ ↦ Finset.mem_range.mpr s.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun s hs ↦ ⟨⟨s, Finset.mem_range.mp hs⟩, Finset.mem_univ _, rfl⟩)
      fun s _ ↦ by rw [hx_eq s.isLt, mul_div_cancel₀ _ hb_rpos.ne']; rfl
  have hP_weight : (adwordsWeight bid P : ℝ) = (m : ℝ) * (b : ℝ) := by
    rw [adwordsWeight_eq_sum_budget hP_comp]; simp [B]
  have hmu_zero : smallBidRatio E bid B = 0 :=
    le_antisymm ((smallBidRatio_le_iff le_rfl).mpr fun j ↦ by
      have hm0 : maxBidMinusOne E bid j = 0 :=
        Nat.eq_zero_of_le_zero (maxBidMinusOne_le_iff.mpr fun _ _ ↦ by simp [bid])
      simp [hm0]) (smallBidRatio_nonneg E bid B)
  have hratio : ∀ (q : Fin (m * b)) (j : Fin m), (bid q j : ℝ) / (B j : ℝ) = 1 / (b : ℝ) :=
    fun _ _ ↦ by simp [bid, B]
  refine ⟨E, bid, B, P, ρ, hmu_zero, hratio, hgen E, hP_comp, adwordsNoSurpassing_unit E B ρ, ?_⟩
  rw [hexp_eq, hP_weight, div_le_iff₀ (mul_pos hm_pos hb_rpos)]
  have hbase : ∑ s ∈ Finset.range m, x s ≤ (1 - (Real.exp 1)⁻¹ + ε) * (m : ℝ) := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hbase hb_rpos.le
  linarith

/-- **Universal small-bids `(1 - 1/e + o(1))` optimality upper bound on `SMALL`**: for every
`ε > 0` and every small-bid threshold `δ > 0`, there exists a budget `b ≥ 1` such that eventually
for all `m : ℕ`, every causal online Adwords algorithm `alg` on `Fin (m * b) × Fin m` faces a valid
`SMALL` instance `(E, bid, B, P, ρ)` with `smallBidRatio = 0`, all edge bid-to-budget ratios
`bid q j / B j ≤ δ`, a complete offline matching `P`, and `AdwordsNoSurpassing`, where
`E[w(alg)] / w(P) ≤ 1 - e⁻¹ + ε`. -/
theorem adwordsSmall_eventually_le_one_sub_inv_exp {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (alg : Ω → Set (Fin (m * b) × Fin m) → (Fin (m * b) → Fin m → ℕ) → (Fin m → ℕ) →
            (Fin (Fintype.card (Fin (m * b))) ≃ Fin (m * b)) → Finset (Fin (m * b) × Fin m)),
          IsOnlineAdwordsAlg alg →
          ∃ (E : Set (Fin (m * b) × Fin m)) (bid : Fin (m * b) → Fin m → ℕ) (B : Fin m → ℕ)
            (P : Finset (Fin (m * b) × Fin m))
            (ρ : Fin (Fintype.card (Fin (m * b))) ≃ Fin (m * b)),
            smallBidRatio E bid B = 0 ∧
              (∀ e ∈ E, (bid e.1 e.2 : ℝ) / (B e.2 : ℝ) ≤ δ) ∧
              IsGeneralAdwordsInstance E bid B ∧
              IsCompleteAdwordsMatching E bid B P ∧
              AdwordsNoSurpassing E bid B ρ ∧
              (∫ ω, (adwordsWeight bid (alg ω E bid B ρ) : ℝ) ∂μ) / (adwordsWeight bid P : ℝ) ≤
                1 - (Real.exp 1)⁻¹ + ε := by
  let b : ℕ := max 1 ⌈1 / δ⌉₊
  have hb : 1 ≤ b := le_max_left _ _
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (hb : 0 < b)
  have hinv_le : 1 / (b : ℝ) ≤ δ := by
    have hceil : 1 / δ ≤ (b : ℝ) :=
      (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast le_max_right 1 ⌈1 / δ⌉₊)
    have hmul : (1 : ℝ) ≤ (b : ℝ) * δ := by
      have h1 := (div_le_iff₀ hδ).mp hceil; linarith
    exact (div_le_iff₀ hb_rpos).mpr (by linarith)
  refine ⟨b, hb, (adwordsSmall_bMatching_eventually_le_one_sub_inv_exp hb hε).mono
    fun m hm Ω _ μ _ alg halg ↦ ?_⟩
  obtain ⟨E, bid, B, P, ρ, hmu, hratio, hgen, hcomp, hns, hbd⟩ := hm Ω μ alg halg
  exact ⟨E, bid, B, P, ρ, hmu, fun e _ ↦ (hratio e.1 e.2).le.trans hinv_le, hgen, hcomp, hns, hbd⟩

end OptimalityUpperBound

end Papers.arxiv_2107_10777
