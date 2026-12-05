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
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for No-Surpassing and $F_1$-Multiset Equalities (`GENERAL` Adwords)

Formalization of Example `\label{ex.GEN-no-surpass}` (`Adwords.tex`, lines 7–12) demonstrating the
failure of `AdwordsNoSurpassing` in `GENERAL` Adwords under variable bids—both at a concrete rank
vector (`adwExGenNoSurpass_not_noSurpassing`) and on a set of strictly positive `rankMeasure`
(`adwExGenNoSurpass_pos_measure_not_noSurpassing`)—together with the compiling counterexample
(`Adwords.tex`, lines 88–90) showing that the $F_1$-multiset equalities $T_j(i) \cap F_1 = T(i)
\cap F_1$ and $S_j(i) \cap F_1 = S(i) \cap F_1$ need not hold under variable bids even when all
standing assumptions (including `AdwordsNoSurpassing`) are satisfied.

## Main declarations

- `finArrival`, `adwExGenNoSurpassE`, `adwExGenNoSurpassBid`, `adwExGenNoSurpassB`,
  `adwExGenNoSurpassP`.
- `adwExGenNoSurpass_isGeneral`, `adwExGenNoSurpass_isComplete`,
  `adwExGenNoSurpass_not_noSurpassing`, `adwExGenNoSurpass_pos_measure_not_noSurpassing`.
- `adwDiscrepancyE`, `adwDiscrepancyBid`, `adwDiscrepancyB`, `adwDiscrepancyP`, `adwDiscrepancyW`.
- `adwDiscrepancy_isGeneral`, `adwDiscrepancy_isComplete`, `adwDiscrepancy_noSurpassing`,
  `adwDiscrepancy_availInter_ne`, `adwDiscrepancy_neighborInter_ne`,
  `adwDiscrepancy_under_all_standing_assumptions`.

## Source correspondence

- `\label{ex.GEN-no-surpass}` (`Adwords.tex`, lines 7–12): `adwExGenNoSurpassE`,
  `adwExGenNoSurpassBid`, `adwExGenNoSurpassB`, `adwExGenNoSurpassP`, `adwExGenNoSurpass_isGeneral`,
  `adwExGenNoSurpass_isComplete`, `adwExGenNoSurpass_not_noSurpassing`,
  `adwExGenNoSurpass_pos_measure_not_noSurpassing`.
- `Adwords.tex`, lines 88–90: `adwDiscrepancyE`, `adwDiscrepancyBid`, `adwDiscrepancyB`,
  `adwDiscrepancyP`, `adwDiscrepancyW`, `adwDiscrepancy_under_all_standing_assumptions`.

## Formalization Notes

- `Adwords.tex`, lines 88–90 (`arXiv:2107.10777`): under variable bids in `GENERAL`, run
  $\mathcal{R}_j$ need not satisfy $T_j(i) \cap F_1 = T(i) \cap F_1$ or
  $S_j(i) \cap F_1 = S(i) \cap F_1$ even under all standing assumptions
  (`adwDiscrepancy_under_all_standing_assumptions`); unconditional multiset containments still yield
  $u_e \le u_i$.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

section SharedArrival

/-- Canonical arrival order `Fin (Fintype.card (Fin n)) ≃ Fin n` preserving `.val`. -/
def finArrival (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)

/-- Forward evaluation of `finArrival` preserves `Fin.val`. -/
@[simp] theorem finArrival_apply {n : ℕ} (t : Fin (Fintype.card (Fin n))) :
    (finArrival n t).val = t.val := by rfl

/-- Explicit index evaluation of `finArrival` on `⟨k, h⟩`. -/
@[simp] theorem finArrival_mk {n k : ℕ} (h : k < Fintype.card (Fin n)) :
    finArrival n ⟨k, h⟩ = ⟨k, by simpa using h⟩ := by rfl

/-- Inverse evaluation of `finArrival` preserves `Fin.val`. -/
@[simp] theorem finArrival_symm_apply {n : ℕ} (q : Fin n) :
    ((finArrival n).symm q).val = q.val := by rfl

/-- Zero-index evaluation of `finArrival (n + 1)`. -/
@[simp] theorem finArrival_zero {n : ℕ} : finArrival (n + 1) 0 = 0 := by rfl

private lemma matchedQueriesFor_eq_of_mem_ce {Q A : Type*} (M : Finset (Q × A))
    (j : A) (S : Finset Q) (h : ∀ q, (q, j) ∈ M ↔ q ∈ S) : matchedQueriesFor M j = S := by
  ext q; rw [mem_matchedQueriesFor, h]

private lemma card_filter_lt_eq_ce (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < k) = (Finset.univ : Finset (Fin k)).map
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma exp_neg_one_lt_two_fifths_ce : (Real.exp 1)⁻¹ < (2 / 5 : ℝ) := by
  rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]

private lemma one_add_log_mem_Ioc_ce {p : ℝ} (hp0 : (Real.exp 1)⁻¹ < p) (hp1 : p ≤ 1) :
    1 + Real.log p ∈ Set.Ioc (0 : ℝ) 1 := by
  have hpPos := (inv_pos.mpr (Real.exp_pos 1)).trans hp0
  have h0 : -1 < Real.log p := by
    rw [← Real.log_exp (-1), Real.exp_neg]
    exact Real.log_lt_log (inv_pos.mpr (Real.exp_pos 1)) hp0
  have h1 : Real.log p ≤ 0 := by rw [← Real.log_one]; exact Real.log_le_log hpPos hp1
  exact ⟨by linarith, by linarith⟩

private lemma rankPrice_one_add_log_ce {A : Type*} (j : A) {w : A → ℝ} {p : ℝ} (hp : 0 < p)
    (hw : w j = 1 + Real.log p) : rankPrice w j = p := by simp [rankPrice_def, hw, Real.exp_log hp]

private lemma mem_Ioc_of_mem_Ioo_log_ce {x a b : ℝ} (ha : (Real.exp 1)⁻¹ < a) (hab : a < b)
    (hb : b ≤ 1) (hx : x ∈ Set.Ioo (1 + Real.log a) (1 + Real.log b)) :
    x ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨lt_trans (one_add_log_mem_Ioc_ce ha (hab.le.trans hb)).1 hx.1,
    le_trans hx.2.le (one_add_log_mem_Ioc_ce (ha.trans hab) hb).2⟩

private lemma rankPrice_mem_Ioo_of_mem_Ioo_ce {w : Fin 2 → ℝ} {l : Fin 2} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : w l ∈ Set.Ioo (1 + Real.log a) (1 + Real.log b)) :
    rankPrice w l ∈ Set.Ioo a b := by
  rw [rankPrice_def, Set.mem_Ioo, ← Real.exp_log ha, ← Real.exp_log hb]
  exact ⟨Real.exp_lt_exp.mpr (by linarith [hw.1]), Real.exp_lt_exp.mpr (by linarith [hw.2])⟩

private lemma uniformMeasure_Ioo_one_add_log_pos_ce {p q : ℝ} (hp : (Real.exp 1)⁻¹ < p)
    (hpq : p < q) (hq : q ≤ 1) :
    0 < TauCeti.Probability.uniformMeasure 0 1
      (Set.Ioo (1 + Real.log p) (1 + Real.log q)) := by
  have hpPos := (inv_pos.mpr (Real.exp_pos 1)).trans hp
  have hsub : Set.Ioo (1 + Real.log p) (1 + Real.log q) ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦
    mem_Ioc_of_mem_Ioo_log_ce hp hpq hq hx
  rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul, ENNReal.ofReal_pos]
  linarith [Real.log_lt_log hpPos hpq]

private lemma injOn_fin2_of_ne_ce {Q : Type*} {E : Set (Q × Fin 2)} {f : Q → Fin 2 → ℝ}
    (h : ∀ q, f q 0 ≠ f q 1) : ∀ q, Set.InjOn (f q) {l | (q, l) ∈ E} := fun q a _ b _ hab ↦ by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (h q) | exact absurd hab.symm (h q)

private lemma chooseBest_fin2_some_ce (tie : Fin 2 → ℕ) (S : Set (Fin 2)) (sc : Fin 2 → ℝ)
    (j : Fin 2) (hj : j ∈ S) (h0 : (0 : Fin 2) ∈ S → 0 ≠ j → sc 0 < sc j)
    (h1 : (1 : Fin 2) ∈ S → 1 ≠ j → sc 1 < sc j) : chooseBest tie S sc = some j :=
  chooseBest_eq_some_of_forall_lt tie hj fun a ha hne ↦ by
    fin_cases a; exacts [h0 ha hne, h1 ha hne]

private lemma chooseBest_fin3_some_ce (tie : Fin 3 → ℕ) (S : Set (Fin 3)) (sc : Fin 3 → ℝ)
    (j : Fin 3) (hj : j ∈ S) (h0 : (0 : Fin 3) ∈ S → 0 ≠ j → sc 0 < sc j)
    (h1 : (1 : Fin 3) ∈ S → 1 ≠ j → sc 1 < sc j)
    (h2 : (2 : Fin 3) ∈ S → 2 ≠ j → sc 2 < sc j) : chooseBest tie S sc = some j :=
  chooseBest_eq_some_of_forall_lt tie hj fun a ha hne ↦ by
    fin_cases a; exacts [h0 ha hne, h1 ha hne, h2 ha hne]

private lemma mem_prefixStarFinset_ce {n : ℕ} {b : Fin 2} {e : Fin (n + 1) × Fin 2} :
    e ∈ @Insert.insert (Fin (n + 1) × Fin 2) (Finset (Fin (n + 1) × Fin 2))
        (@Finset.instInsert _ (Classical.decEq _)) (⟨n, Nat.lt_succ_self n⟩, b)
        ((Finset.univ.filter fun q : Fin (n + 1) ↦ q.val < n).map
          ⟨fun q ↦ (q, 1 - b), fun _ _ h ↦ (Prod.mk.inj h).1⟩) ↔
      e = (⟨n, Nat.lt_succ_self n⟩, b) ∨ (e.1.val < n ∧ e.2 = 1 - b) := by
  classical
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by rintro (rfl | ⟨q, hq, hqe⟩); exacts [Or.inl rfl,
      Or.inr ⟨(Prod.mk.inj hqe).1 ▸ hq, (Prod.mk.inj hqe).2.symm⟩],
    by rintro (rfl | ⟨hq, hnb⟩); exacts [Or.inl rfl, Or.inr ⟨e.1, hq, Prod.ext rfl hnb.symm⟩]⟩

private lemma prefixStar_props_ce {n : ℕ} (b : Fin 2) (P : Finset (Fin (n + 1) × Fin 2))
    (hP : ∀ e, e ∈ P ↔ e = (⟨n, Nat.lt_succ_self n⟩, b) ∨ (e.1.val < n ∧ e.2 = 1 - b)) :
    IsQueryMatching {e : Fin (n + 1) × Fin 2 | e.1.val < n ∨ e.2 = b} P ∧
      matchedQueriesFor P b = {⟨n, Nat.lt_succ_self n⟩} ∧
      matchedQueriesFor P (1 - b) = Finset.univ.filter fun q : Fin (n + 1) ↦ q.val < n := by
  have hnb : b ≠ 1 - b := by fin_cases b <;> decide
  refine ⟨?_, matchedQueriesFor_eq_of_mem_ce _ b _ fun q ↦ ?_,
    matchedQueriesFor_eq_of_mem_ce _ (1 - b) _ fun q ↦ ?_⟩
  · rw [isQueryMatching_iff]; refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hq ↦ ?_⟩
    · rcases (hP e).mp he with rfl | ⟨hq, _⟩; exacts [Or.inr rfl, Or.inl hq]
    · rcases (hP e₁).mp he₁ with rfl | ⟨_, h1⟩ <;> rcases (hP e₂).mp he₂ with rfl | ⟨_, h2⟩ <;>
        first | rfl | exact Prod.ext hq (h1.trans h2.symm) |
          exact False.elim (by have := congrArg Fin.val hq; simp at this; omega)
  · simp only [hP, Finset.mem_singleton, Prod.mk.injEq, and_true]
    exact ⟨by rintro (rfl | ⟨_, h⟩); exacts [rfl, absurd h hnb], Or.inl⟩
  · simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, and_true]
    exact ⟨by rintro (⟨_, h⟩ | hq); exacts [absurd h hnb.symm, hq], Or.inr⟩

end SharedArrival

section ExGenNoSurpass

/-- Bipartite edge set for Example `\label{ex.GEN-no-surpass}` (`Adwords.tex`, lines 7–12).
Here `Fin (k + 1)` consists of the paper's `k` queries `0, ..., k - 1` (where the No-Surpassing
failure occurs at query `k - 1`) plus one trailing dummy query `k` incident only to bidder `1` so
that the instance satisfies the paper's standing `IsCompleteAdwordsMatching` convention
(`w(P) = B_0 + B_1`). -/
def adwExGenNoSurpassE (k : ℕ) : Set (Fin (k + 1) × Fin 2) := {e | e.1.val < k ∨ e.2 = 1}

/-- Bid profile for Example `\label{ex.GEN-no-surpass}` with parameters `α, k`. -/
def adwExGenNoSurpassBid (α k : ℕ) (q : Fin (k + 1)) (j : Fin 2) : ℕ :=
  if j = 0 then α else if q.val < k - 1 then α - 1 else (α - 1) * (k - 1)

/-- Budget vector `![α * k, (α - 1) * (k - 1)]` for Example `\label{ex.GEN-no-surpass}`. -/
def adwExGenNoSurpassB (α k : ℕ) : Fin 2 → ℕ := ![α * k, (α - 1) * (k - 1)]

/-- Complete offline Adwords matching for Example `\label{ex.GEN-no-surpass}`.
Here `Fin (k + 1)` consists of the paper's `k` queries `0, ..., k - 1` (matched to bidder `0`, where
the No-Surpassing failure occurs at query `k - 1`) plus one trailing dummy query `k` incident only
to bidder `1` (matched to bidder `1`) so that the instance satisfies the paper's standing
`IsCompleteAdwordsMatching` convention (`w(P) = B_0 + B_1`). -/
def adwExGenNoSurpassP (k : ℕ) : Finset (Fin (k + 1) × Fin 2) :=
  @Insert.insert (Fin (k + 1) × Fin 2) (Finset (Fin (k + 1) × Fin 2))
    (@Finset.instInsert _ (Classical.decEq _)) (⟨k, Nat.lt_succ_self k⟩, 1)
    ((Finset.univ.filter fun q : Fin (k + 1) ↦ q.val < k).map
      ⟨fun q ↦ (q, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩)

/-- For `α ≥ 2` and `k ≥ 4`, `adwExGenNoSurpass*` satisfies `IsGeneralAdwordsInstance`. -/
theorem adwExGenNoSurpass_isGeneral {α k : ℕ} (hα : 2 ≤ α) (hk : 4 ≤ k) :
    IsGeneralAdwordsInstance (adwExGenNoSurpassE k) (adwExGenNoSurpassBid α k)
      (adwExGenNoSurpassB α k) := by
  rw [isGeneralAdwordsInstance_iff]
  refine ⟨fun q j _ ↦ ?_, ⟨fun j ↦ ?_, fun q j _ ↦ ?_⟩⟩ <;>
    (rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
      dsimp only [adwExGenNoSurpassBid, adwExGenNoSurpassB] <;> simp only [Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      try split_ifs) <;>
    first | omega | exact Nat.mul_pos (by omega) (by omega) |
      exact Nat.le_mul_of_pos_right _ (by omega)

/-- `adwExGenNoSurpassP` is a complete offline Adwords matching for `adwExGenNoSurpass*`. -/
theorem adwExGenNoSurpass_isComplete {α k : ℕ} :
    IsCompleteAdwordsMatching (adwExGenNoSurpassE k) (adwExGenNoSurpassBid α k)
      (adwExGenNoSurpassB α k) (adwExGenNoSurpassP k) := by
  obtain ⟨hm, hs, ho⟩ :=
    prefixStar_props_ce 1 (adwExGenNoSurpassP k) fun _ ↦ mem_prefixStarFinset_ce
  have ho0 : matchedQueriesFor (adwExGenNoSurpassP k) 0 =
      Finset.univ.filter fun q : Fin (k + 1) ↦ q.val < k := ho
  rw [isCompleteAdwordsMatching_iff]; refine ⟨hm, fun j ↦ ?_⟩; by_cases hj : j = 1
  · subst hj; rw [hs]; simp [adwExGenNoSurpassBid, show ¬ k < k - 1 by omega, adwExGenNoSurpassB]
  · obtain rfl : j = 0 := by fin_cases j <;> simp_all
    rw [ho0, Finset.sum_congr rfl fun q _ ↦ show adwExGenNoSurpassBid α k q 0 = α from rfl,
      Finset.sum_const, card_filter_lt_eq_ce (k + 1) k (by omega), smul_eq_mul,
      adwExGenNoSurpassB]; simp; ring

private lemma adwExGenNoSurpass_violates_of_prices {α k : ℕ} (hα : 2 ≤ α) (hk : 4 ≤ k)
    {w : Fin 2 → ℝ} (hp0 : rankPrice w 0 ∈ Set.Ioo (19 / 40 : ℝ) (21 / 40))
    (hp1 : rankPrice w 1 ∈ Set.Ioo (3 / 5 : ℝ) (13 / 20)) :
    (∀ q : Fin (k + 1), Set.InjOn
      (fun l : Fin 2 ↦ (adwExGenNoSurpassBid α k q l : ℝ) * (1 - rankPrice w l))
      {l | (q, l) ∈ adwExGenNoSurpassE k}) ∧
    adwUtilityWithout (canonicalTie (Fin 2)) (adwExGenNoSurpassE k)
      (adwExGenNoSurpassBid α k) (adwExGenNoSurpassB α k) (finArrival (k + 1)) 0 w
      ⟨k - 1, by omega⟩ <
      (adwExGenNoSurpassBid α k ⟨k - 1, by omega⟩ 0 : ℝ) * (1 - rankPrice w 0) ∧
    0 < adwLeftoverAt (canonicalTie (Fin 2)) (adwExGenNoSurpassE k)
      (adwExGenNoSurpassBid α k) (adwExGenNoSurpassB α k) (finArrival (k + 1)) w (k - 1) 1 ∧
    (adwExGenNoSurpassBid α k ⟨k - 1, by omega⟩ 0 : ℝ) * (1 - rankPrice w 0) <
      (adwExGenNoSurpassBid α k ⟨k - 1, by omega⟩ 1 : ℝ) * (1 - rankPrice w 1) := by
  let E := adwExGenNoSurpassE k; let bid := adwExGenNoSurpassBid α k
  let B := adwExGenNoSurpassB α k; let ρ := finArrival (k + 1); let tie := canonicalTie (Fin 2)
  have hc1 : ((α - 1 : ℕ) : ℝ) = (α : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ α)]; simp
  have hc2 : (((α - 1) * (k - 1) : ℕ) : ℝ) = ((α : ℝ) - 1) * ((k : ℝ) - 1) := by
    rw [Nat.cast_mul, hc1, Nat.cast_sub (by omega : 1 ≤ k)]; simp
  have hαR : (2 : ℝ) ≤ α := Nat.ofNat_le_cast.mpr hα; have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hlt_prefix : ((α : ℝ) - 1) * (1 - rankPrice w 1) < (α : ℝ) * (1 - rankPrice w 0) := by
    nlinarith [hp0.2, hp1.1, hp1.2, hαR]
  have hlt_suffix : (α : ℝ) * (1 - rankPrice w 0) <
      ((α : ℝ) - 1) * ((k : ℝ) - 1) * (1 - rankPrice w 1) := by
    have hprod : (3 : ℝ) * α ≤ 2 * ((α : ℝ) - 1) * ((k : ℝ) - 1) := by nlinarith
    nlinarith [hp0.1, hp1.2, hαR, hprod]
  have hinj : ∀ q : Fin (k + 1), Set.InjOn (fun l : Fin 2 ↦ (bid q l : ℝ) * (1 - rankPrice w l))
      {l | (q, l) ∈ E} := injOn_fin2_of_ne_ce fun q heq ↦ by
    simp only [bid, adwExGenNoSurpassBid, ↓reduceIte, Fin.reduceEq] at heq
    split_ifs at heq
    · rw [hc1] at heq; exact hlt_prefix.ne' heq
    · rw [hc2] at heq; exact hlt_suffix.ne heq
  let tK : Fin (Fintype.card (Fin (k + 1))) := ρ.symm ⟨k - 1, by omega⟩
  have hL_R : ∀ m ≤ k - 1, adwLeftoverAt tie E bid B ρ w m 0 = α * k - α * m ∧
      adwLeftoverAt tie E bid B ρ w m 1 = (α - 1) * (k - 1) := fun m hm ↦ by
    induction m with | zero => simp [B, adwExGenNoSurpassB] | succ s ih =>
      obtain ⟨ih0, ih1⟩ := ih (Nat.le_of_succ_le hm)
      let ts : Fin (Fintype.card (Fin (k + 1))) := ⟨s, by simp; omega⟩
      have hs : adwStepChoice tie E bid w (ρ ts) (adwLeftoverAt tie E bid B ρ w s) = some 0 := by
        rw [adwStepChoice_def]; exact chooseBest_fin2_some_ce _ _ _ 0
          ⟨(by simp [E, adwExGenNoSurpassE, show (ρ ts).val = s from rfl]; omega),
           by rw [ih0]; exact Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))⟩
          (fun _ h ↦ absurd rfl h) fun _ _ ↦ by
            simp only [bid, adwExGenNoSurpassBid, show (ρ ts).val = s from rfl,
              show s < k - 1 by omega, ↓reduceIte, Fin.reduceEq, hc1]
            exact hlt_prefix
      refine ⟨?_, (adwLeftoverAt_succ_some_ne _ _ _ _ _ w ts (by decide : (1 : Fin 2) ≠ 0) hs).trans
        ih1⟩
      rw [show s + 1 = ts.val + 1 from rfl, adwLeftoverAt_succ_some_self tie E bid B ρ w ts hs,
        show ts.val = s from rfl, ih0, show bid (ρ ts) 0 = α from rfl, min_eq_right (by
        have := Nat.mul_le_mul_left α (show s + 1 ≤ k by omega); rw [Nat.mul_succ] at this; omega)]
      rw [Nat.mul_succ]; omega
  have hL_R0 : ∀ m ≤ k - 1, adwLeftoverWithoutAt tie E bid B ρ 0 w m 1 =
      (α - 1) * (k - 1 - m) := by
    intro m hm; induction m with
    | zero => simp [adwLeftoverWithoutAt_def, B, adwExGenNoSurpassB]
    | succ s ih =>
      have ih1 := ih (Nat.le_of_succ_le hm)
      let ts : Fin (Fintype.card (Fin (k + 1))) := ⟨s, by simp; omega⟩
      have hs : adwStepChoice tie E bid w (ρ ts)
          (adwLeftoverAt tie E bid (adwBudgetWithout B 0) ρ w s) = some 1 := by
        rw [adwStepChoice_def]
        exact chooseBest_fin2_some_ce _ _ _ 1 ⟨by simp [E, adwExGenNoSurpassE],
          by rw [← adwLeftoverWithoutAt_def, ih1]; exact Nat.mul_pos (by omega) (by omega)⟩
          (fun ha _ ↦ absurd (by
            have h0 := adwLeftoverWithoutAt_self tie E bid B ρ 0 w s
            rw [adwLeftoverWithoutAt_def] at h0; simpa [h0] using ha.2) (Nat.lt_irrefl 0))
          fun _ h ↦ absurd rfl h
      rw [adwLeftoverWithoutAt_def, show s + 1 = ts.val + 1 from rfl,
        adwLeftoverAt_succ_some_self _ _ _ _ _ w ts hs, show ts.val = s from rfl,
        ← adwLeftoverWithoutAt_def, ih1]
      simp only [bid, adwExGenNoSurpassBid, Fin.reduceEq, ↓reduceIte,
        show (ρ ts).val = s from rfl, show s < k - 1 by omega]
      rw [min_eq_right (Nat.le_mul_of_pos_right (α - 1) (by omega)),
        show k - 1 - s = (k - 1 - (s + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one]; omega
  have hU0 : adwUtilityWithout tie E bid B ρ 0 w (ρ tK) = 0 := by
    rw [adwUtilityWithout_def]; refine adwUtility_eq_of_chooseBest_none _ _ _ _ _ w tK ?_
    rw [adwStepChoice_def, chooseBest_eq_none_iff]; intro l hl; have hpos := hl.2
    fin_cases l <;> dsimp at hpos
    · have := adwLeftoverWithoutAt_self tie E bid B ρ 0 w tK.val
      rw [adwLeftoverWithoutAt_def] at this; omega
    · have hz := hL_R0 (k - 1) le_rfl
      rw [Nat.sub_self, Nat.mul_zero, adwLeftoverWithoutAt_def] at hz
      rw [show tK.val = k - 1 by simp [tK, ρ]] at hpos; omega
  have htK : ρ tK = ⟨k - 1, by omega⟩ := ρ.apply_symm_apply _
  refine ⟨hinj, ?_, ?_, ?_⟩
  · rw [← htK, hU0, htK]; simp only [adwExGenNoSurpassBid, ↓reduceIte]
    nlinarith [hp0.2, hαR]
  · rw [(hL_R (k - 1) le_rfl).2]
    exact Nat.mul_pos (by omega) (by omega)
  · simp only [adwExGenNoSurpassBid, ↓reduceIte, Fin.reduceEq, show ¬ k - 1 < k - 1 by omega, hc2]
    exact hlt_suffix

/-- **Example `\label{ex.GEN-no-surpass}`**: for `α ≥ 2, k ≥ 4`, fails `AdwordsNoSurpassing`. -/
theorem adwExGenNoSurpass_not_noSurpassing {α k : ℕ} (hα : 2 ≤ α) (hk : 4 ≤ k) :
    ¬ AdwordsNoSurpassing (adwExGenNoSurpassE k) (adwExGenNoSurpassBid α k)
      (adwExGenNoSurpassB α k) (finArrival (k + 1)) := by
  rw [adwordsNoSurpassing_iff]; intro hns
  let w : Fin 2 → ℝ := ![1 + Real.log (1 / 2 : ℝ), 1 + Real.log (5 / 8 : ℝ)]
  have hw : ∀ l : Fin 2, w l ∈ Set.Ioc (0 : ℝ) 1 := fun l ↦ by
    fin_cases l <;>
      exact one_add_log_mem_Ioc_ce (exp_neg_one_lt_two_fifths_ce.trans (by norm_num)) (by norm_num)
  have hp0 : rankPrice w 0 ∈ Set.Ioo (19 / 40 : ℝ) (21 / 40) := by
    rw [rankPrice_one_add_log_ce 0 (by norm_num) rfl]; norm_num
  have hp1 : rankPrice w 1 ∈ Set.Ioo (3 / 5 : ℝ) (13 / 20) := by
    rw [rankPrice_one_add_log_ce 1 (by norm_num) rfl]; norm_num
  obtain ⟨hinj, hutil, hleft, hsurp⟩ := adwExGenNoSurpass_violates_of_prices hα hk hp0 hp1
  let tK : Fin (Fintype.card (Fin (k + 1))) := (finArrival (k + 1)).symm ⟨k - 1, by omega⟩
  have htK : finArrival (k + 1) tK = ⟨k - 1, by omega⟩ := (finArrival (k + 1)).apply_symm_apply _
  have htKv : tK.val = k - 1 := by simp [tK]
  have hbad := hns 0 tK (by rw [htK]; simp [adwExGenNoSurpassE]; omega) w hw hinj
    (htK ▸ hutil) 1 (by rw [htK]; simp [adwExGenNoSurpassE]) (htKv ▸ hleft)
  rw [htK] at hbad; linarith

/-- **Example `\label{ex.GEN-no-surpass}` (positive-measure failure)**: for `α ≥ 2, k ≥ 4`, the
witness set of rank vectors `w ∈ (0, 1]^2` with per-query injective effective bids violating
No-Surpassing at query `k - 1` has strictly positive `rankMeasure (Fin 2)`. -/
theorem adwExGenNoSurpass_pos_measure_not_noSurpassing {α k : ℕ} (hα : 2 ≤ α) (hk : 4 ≤ k) :
    0 < rankMeasure (Fin 2) {w : Fin 2 → ℝ |
      (∀ l : Fin 2, w l ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ q : Fin (k + 1), Set.InjOn
        (fun l : Fin 2 ↦ (adwExGenNoSurpassBid α k q l : ℝ) * (1 - rankPrice w l))
        {l | (q, l) ∈ adwExGenNoSurpassE k}) ∧
      adwUtilityWithout (canonicalTie (Fin 2)) (adwExGenNoSurpassE k)
        (adwExGenNoSurpassBid α k) (adwExGenNoSurpassB α k) (finArrival (k + 1)) 0 w
        ⟨k - 1, by omega⟩ <
        (adwExGenNoSurpassBid α k ⟨k - 1, by omega⟩ 0 : ℝ) * (1 - rankPrice w 0) ∧
      0 < adwLeftoverAt (canonicalTie (Fin 2)) (adwExGenNoSurpassE k)
        (adwExGenNoSurpassBid α k) (adwExGenNoSurpassB α k) (finArrival (k + 1)) w (k - 1) 1 ∧
      (adwExGenNoSurpassBid α k ⟨k - 1, by omega⟩ 0 : ℝ) * (1 - rankPrice w 0) <
        (adwExGenNoSurpassBid α k ⟨k - 1, by omega⟩ 1 : ℝ) * (1 - rankPrice w 1)} := by
  let I₀ : Set ℝ := Set.Ioo (1 + Real.log (19 / 40 : ℝ)) (1 + Real.log (21 / 40 : ℝ))
  let I₁ : Set ℝ := Set.Ioo (1 + Real.log (3 / 5 : ℝ)) (1 + Real.log (13 / 20 : ℝ))
  let R : Set (Fin 2 → ℝ) := Set.pi Set.univ ![I₀, I₁]
  refine lt_of_lt_of_le ?_ (measure_mono (s := R) fun w hwR ↦ ?_)
  · rw [rankMeasure_def, Measure.pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ENNReal.mul_pos
      (uniformMeasure_Ioo_one_add_log_pos_ce (exp_neg_one_lt_two_fifths_ce.trans (by norm_num))
        (by norm_num) (by norm_num)).ne'
      (uniformMeasure_Ioo_one_add_log_pos_ce (exp_neg_one_lt_two_fifths_ce.trans (by norm_num))
        (by norm_num) (by norm_num)).ne'
  · have hw0 : w 0 ∈ I₀ := by simpa [R] using Set.mem_univ_pi.mp hwR 0
    have hw1 : w 1 ∈ I₁ := by simpa [R] using Set.mem_univ_pi.mp hwR 1
    have hw : ∀ l : Fin 2, w l ∈ Set.Ioc (0 : ℝ) 1 := fun l ↦ by
      fin_cases l
      · exact mem_Ioc_of_mem_Ioo_log_ce (exp_neg_one_lt_two_fifths_ce.trans (by norm_num))
          (by norm_num) (by norm_num) hw0
      · exact mem_Ioc_of_mem_Ioo_log_ce (exp_neg_one_lt_two_fifths_ce.trans (by norm_num))
          (by norm_num) (by norm_num) hw1
    have hp0 : rankPrice w 0 ∈ Set.Ioo (19 / 40 : ℝ) (21 / 40) :=
      rankPrice_mem_Ioo_of_mem_Ioo_ce (by norm_num) (by norm_num) hw0
    have hp1 : rankPrice w 1 ∈ Set.Ioo (3 / 5 : ℝ) (13 / 20) :=
      rankPrice_mem_Ioo_of_mem_Ioo_ce (by norm_num) (by norm_num) hw1
    exact ⟨hw, adwExGenNoSurpass_violates_of_prices hα hk hp0 hp1⟩

end ExGenNoSurpass

section MultisetDiscrepancy

/-- Bipartite graph on `Fin 3 × Fin 3` for the $F_1$-multiset discrepancy (`Adwords.tex:88–90`). -/
def adwDiscrepancyE : Set (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 1), (2, 2)}

/-- Bid profile (`bid 0 0 = 3`, all other bids `1`) for `adwDiscrepancy*`. -/
def adwDiscrepancyBid (q j : Fin 3) : ℕ := if q = 0 ∧ j = 0 then 3 else 1

/-- Budget profile `![3, 1, 1]` for `adwDiscrepancy*`. -/
def adwDiscrepancyB : Fin 3 → ℕ := ![3, 1, 1]

/-- Complete offline Adwords matching `{(0, 0), (1, 1), (2, 2)}` for `adwDiscrepancy*`. -/
def adwDiscrepancyP : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}

/-- Rank vector `![1/2, 1/4, 1]` for `adwDiscrepancy*`. -/
def adwDiscrepancyW : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1]

/-- `adwDiscrepancy*` satisfies `IsGeneralAdwordsInstance`. -/
theorem adwDiscrepancy_isGeneral :
    IsGeneralAdwordsInstance adwDiscrepancyE adwDiscrepancyBid adwDiscrepancyB := by
  rw [isGeneralAdwordsInstance_iff]
  refine ⟨fun q j _ ↦ ?_, ⟨fun j ↦ ?_, fun q j _ ↦ ?_⟩⟩ <;>
    first | (fin_cases q <;> fin_cases j <;> decide) | (fin_cases j <;> decide)

/-- `adwDiscrepancyP` is a complete offline Adwords matching for `adwDiscrepancy*`. -/
theorem adwDiscrepancy_isComplete :
    IsCompleteAdwordsMatching adwDiscrepancyE adwDiscrepancyBid adwDiscrepancyB
      adwDiscrepancyP := by
  rw [isCompleteAdwordsMatching_iff]
  refine ⟨isQueryMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hq ↦ ?_⟩, fun j ↦ ?_⟩
  · rcases (by simpa [adwDiscrepancyP] using he) with rfl | rfl | rfl <;> simp [adwDiscrepancyE]
  · simp only [adwDiscrepancyP, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp at hq)
  · fin_cases j <;> dsimp <;>
      [rw [matchedQueriesFor_eq_of_mem_ce _ 0 {0} (fun q ↦ by fin_cases q <;> decide)];
       rw [matchedQueriesFor_eq_of_mem_ce _ 1 {1} (fun q ↦ by fin_cases q <;> decide)];
       rw [matchedQueriesFor_eq_of_mem_ce _ 2 {2} (fun q ↦ by fin_cases q <;> decide)]] <;> decide

/-- `adwDiscrepancy*` satisfies `AdwordsNoSurpassing`. -/
theorem adwDiscrepancy_noSurpassing :
    AdwordsNoSurpassing adwDiscrepancyE adwDiscrepancyBid adwDiscrepancyB (finArrival 3) := by
  rw [adwordsNoSurpassing_iff]; intro j t hjE w _ _ hstrict l hlE _
  let t0 : Fin (Fintype.card (Fin 3)) := ⟨0, by simp⟩; have h0 : (finArrival 3) 0 = 0 := rfl
  have hu : ∀ b : Fin 3, (0, b) ∈ adwDiscrepancyE ∧ 0 < adwBudgetWithout adwDiscrepancyB j b →
      (∀ a : Fin 3, (0, a) ∈ adwDiscrepancyE ∧ 0 < adwBudgetWithout adwDiscrepancyB j a → a = b) →
      adwUtilityWithout (canonicalTie (Fin 3)) adwDiscrepancyE adwDiscrepancyBid adwDiscrepancyB
        (finArrival 3) j w 0 =
        (adwDiscrepancyBid 0 b : ℝ) * (1 - rankPrice w b) := fun b hb huq ↦ by
    rw [adwUtilityWithout_def]; exact adwUtility_eq_of_chooseBest_some _ _ _ _ _ w t0 (by
      rw [adwStepChoice_def]; exact chooseBest_fin3_some_ce _ _ _ b
        (by simpa [t0, h0, adwLeftoverAt_zero] using hb)
        (fun ha h ↦ absurd (huq 0 (by simpa [t0, h0, adwLeftoverAt_zero] using ha)) h)
        (fun ha h ↦ absurd (huq 1 (by simpa [t0, h0, adwLeftoverAt_zero] using ha)) h)
        (fun ha h ↦ absurd (huq 2 (by simpa [t0, h0, adwLeftoverAt_zero] using ha)) h))
  rcases (by rcases t with ⟨m, hm⟩; simp at hm; interval_cases m <;> simp :
    t = ⟨0, by simp⟩ ∨ t = ⟨1, by simp⟩ ∨ t = ⟨2, by simp⟩) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
    try first
      | (exfalso; simp only [adwDiscrepancyE, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.ext_iff, Fin.ext_iff, finArrival_apply] at hjE; omega)
      | (exfalso; simp only [adwDiscrepancyE, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.ext_iff, Fin.ext_iff, finArrival_apply] at hlE; omega)
      | exact le_rfl
  · simp only [show (finArrival 3) ⟨0, by simp⟩ = (0 : Fin 3) from rfl] at hstrict
    rw [hu 1 (by simp [adwDiscrepancyE, adwDiscrepancyB]) fun a ha ↦ by
      fin_cases a <;> first | rfl | simp_all [adwDiscrepancyE]] at hstrict
    exact le_of_lt (by rw [show (finArrival 3) ⟨0, by simp⟩ = (0 : Fin 3) from rfl]; exact hstrict)
  · simp only [show (finArrival 3) ⟨0, by simp⟩ = (0 : Fin 3) from rfl] at hstrict
    rw [hu 0 (by simp [adwDiscrepancyE, adwDiscrepancyB]) fun a ha ↦ by
      fin_cases a <;> first | rfl | simp_all [adwDiscrepancyE]] at hstrict
    exact le_of_lt (by rw [show (finArrival 3) ⟨0, by simp⟩ = (0 : Fin 3) from rfl]; exact hstrict)

private lemma adwDiscrepancy_L_eq :
    adwLeftoverAt (canonicalTie (Fin 3)) adwDiscrepancyE adwDiscrepancyBid adwDiscrepancyB
        (finArrival 3) adwDiscrepancyW 1 1 = 1 ∧
      adwLeftoverWithoutAt (canonicalTie (Fin 3)) adwDiscrepancyE adwDiscrepancyBid
        adwDiscrepancyB (finArrival 3) 0 adwDiscrepancyW 1 1 = 0 ∧
      rankPrice adwDiscrepancyW 1 < rankPrice adwDiscrepancyW 0 ∧
      (3 : ℝ) * (1 - rankPrice adwDiscrepancyW 0) > 1 * (1 - rankPrice adwDiscrepancyW 1) := by
  let E := adwDiscrepancyE; let bid := adwDiscrepancyBid; let B := adwDiscrepancyB
  let w := adwDiscrepancyW; let ρ := finArrival 3; let tie := canonicalTie (Fin 3)
  let t0 : Fin (Fintype.card (Fin 3)) := ⟨0, by simp⟩
  have hρ0 : ρ t0 = 0 := rfl
  have hp0 : rankPrice w 0 = Real.exp (-(1 / 2 : ℝ)) := by
    simp [rankPrice_def, w, adwDiscrepancyW]; ring_nf
  have hp1 : rankPrice w 1 = Real.exp (-(3 / 4 : ℝ)) := by
    simp [rankPrice_def, w, adwDiscrepancyW]; ring_nf
  have hexp0 : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_gt_d9, show Real.exp (1 / 2 : ℝ) *
      Real.exp (1 / 2 : ℝ) = Real.exp 1 by rw [← Real.exp_add]; norm_num]
  have hgt : (3 : ℝ) * (1 - rankPrice w 0) > 1 * (1 - rankPrice w 1) := by
    rw [hp0, hp1]; linarith [Real.exp_pos (-(3 / 4 : ℝ))]
  have hs0 : adwStepChoice tie E bid w (ρ t0) (adwLeftoverAt tie E bid B ρ w t0.val) = some 0 := by
    rw [adwStepChoice_def]; exact chooseBest_fin3_some_ce _ _ _ 0
      ⟨by rw [hρ0]; simp [E, adwDiscrepancyE], by simp [B, adwDiscrepancyB, t0]⟩
      (fun _ h ↦ absurd rfl h)
      (fun _ _ ↦ by rw [hρ0]; simpa [bid, adwDiscrepancyBid] using hgt)
      (fun ha _ ↦ absurd ha.1 (by rw [hρ0]; simp [E, adwDiscrepancyE]))
  have hs0' : adwStepChoice tie E bid w (ρ t0)
      (adwLeftoverAt tie E bid (adwBudgetWithout B 0) ρ w t0.val) = some 1 := by
    rw [adwStepChoice_def]; exact chooseBest_fin3_some_ce _ _ _ 1
      ⟨by rw [hρ0]; simp [E, adwDiscrepancyE], by simp [B, adwDiscrepancyB, t0]⟩
      (fun ha _ ↦ absurd ha.2 (by simp [t0]))
      (fun _ h ↦ absurd rfl h)
      (fun ha _ ↦ absurd ha.1 (by rw [hρ0]; simp [E, adwDiscrepancyE]))
  refine ⟨?_, ?_, by rw [rankPrice_lt_iff]; simp [adwDiscrepancyW]; norm_num, hgt⟩
  · rw [show (1 : ℕ) = t0.val + 1 from rfl,
      adwLeftoverAt_succ_some_ne _ _ _ _ _ w t0 (by decide : (1 : Fin 3) ≠ 0) hs0]
    simp [B, adwDiscrepancyB, t0]
  · rw [adwLeftoverWithoutAt_def, show (1 : ℕ) = t0.val + 1 from rfl,
      adwLeftoverAt_succ_some_self _ _ _ _ _ w t0 hs0']
    rw [hρ0]; simp [B, bid, adwDiscrepancyB, adwDiscrepancyBid, t0]

/-- **Discrepancy 1 (`Adwords.tex`, lines 88–90)**: $T_0(1) \cap F_1 \neq T(1) \cap F_1$. -/
theorem adwDiscrepancy_availInter_ne :
    adwMultisetInter (adwAvailMultisetWithout (canonicalTie (Fin 3)) adwDiscrepancyE
        adwDiscrepancyBid adwDiscrepancyB (finArrival 3) 0 adwDiscrepancyW 1)
      (adwCheaperMultiset adwDiscrepancyB adwDiscrepancyW 0) ≠
    adwMultisetInter (adwAvailMultiset (canonicalTie (Fin 3)) adwDiscrepancyE
        adwDiscrepancyBid adwDiscrepancyB (finArrival 3) adwDiscrepancyW 1)
      (adwCheaperMultiset adwDiscrepancyB adwDiscrepancyW 0) := by
  intro heq; have hc := congrArg (Multiset.count (1 : Fin 3)) heq
  simp only [adwAvailMultisetWithout_def, adwAvailMultiset_def, adwCheaperMultiset_def,
    adwMultisetInter_adwMultisetOf, count_adwMultisetOf] at hc
  rw [adwDiscrepancy_L_eq.1, adwDiscrepancy_L_eq.2.1] at hc
  simp only [adwDiscrepancy_L_eq.2.2.1, ↓reduceIte, adwDiscrepancyB] at hc; revert hc; decide

/-- **Discrepancy 2 (`Adwords.tex`, lines 88–90)**: $S_0(1, 1) \cap F_1 \neq S(1, 1) \cap F_1$. -/
theorem adwDiscrepancy_neighborInter_ne :
    adwMultisetInter (adwNeighborMultisetWithout (canonicalTie (Fin 3)) adwDiscrepancyE
        adwDiscrepancyBid adwDiscrepancyB (finArrival 3) 0 adwDiscrepancyW 1 1)
      (adwCheaperMultiset adwDiscrepancyB adwDiscrepancyW 0) ≠
    adwMultisetInter (adwNeighborMultiset (canonicalTie (Fin 3)) adwDiscrepancyE
        adwDiscrepancyBid adwDiscrepancyB (finArrival 3) adwDiscrepancyW 1 1)
      (adwCheaperMultiset adwDiscrepancyB adwDiscrepancyW 0) := by
  intro heq; have hc := congrArg (Multiset.count (1 : Fin 3)) heq
  have hmem : ((1 : Fin 3), (1 : Fin 3)) ∈ adwDiscrepancyE := by simp [adwDiscrepancyE]
  simp only [adwNeighborMultisetWithout_def, adwNeighborMultiset_def, adwCheaperMultiset_def,
    adwMultisetInter_adwMultisetOf, count_adwMultisetOf] at hc
  rw [adwDiscrepancy_L_eq.1, adwDiscrepancy_L_eq.2.1] at hc
  simp only [hmem, ne_eq, Fin.reduceEq, not_false_eq_true, and_self, ↓reduceIte,
    adwDiscrepancy_L_eq.2.2.1, adwDiscrepancyB] at hc; revert hc; decide

/-- **Bundled $F_1$-multiset discrepancy under all standing assumptions (`Adwords.tex:88–90`)**. -/
theorem adwDiscrepancy_under_all_standing_assumptions :
    IsGeneralAdwordsInstance adwDiscrepancyE adwDiscrepancyBid adwDiscrepancyB ∧
      IsCompleteAdwordsMatching adwDiscrepancyE adwDiscrepancyBid adwDiscrepancyB
        adwDiscrepancyP ∧
      AdwordsNoSurpassing adwDiscrepancyE adwDiscrepancyBid adwDiscrepancyB (finArrival 3) ∧
      ((∀ l : Fin 3, adwDiscrepancyW l ∈ Set.Ioc (0 : ℝ) 1) ∧
        Function.Injective (rankPrice adwDiscrepancyW) ∧
        ∀ q : Fin 3, Set.InjOn
          (fun l : Fin 3 ↦ (adwDiscrepancyBid q l : ℝ) * (1 - rankPrice adwDiscrepancyW l))
          {l | (q, l) ∈ adwDiscrepancyE}) ∧
      adwMultisetInter (adwAvailMultisetWithout (canonicalTie (Fin 3)) adwDiscrepancyE
          adwDiscrepancyBid adwDiscrepancyB (finArrival 3) 0 adwDiscrepancyW 1)
        (adwCheaperMultiset adwDiscrepancyB adwDiscrepancyW 0) ≠
        adwMultisetInter (adwAvailMultiset (canonicalTie (Fin 3)) adwDiscrepancyE
          adwDiscrepancyBid adwDiscrepancyB (finArrival 3) adwDiscrepancyW 1)
        (adwCheaperMultiset adwDiscrepancyB adwDiscrepancyW 0) ∧
      adwMultisetInter (adwNeighborMultisetWithout (canonicalTie (Fin 3)) adwDiscrepancyE
          adwDiscrepancyBid adwDiscrepancyB (finArrival 3) 0 adwDiscrepancyW 1 1)
        (adwCheaperMultiset adwDiscrepancyB adwDiscrepancyW 0) ≠
        adwMultisetInter (adwNeighborMultiset (canonicalTie (Fin 3)) adwDiscrepancyE
          adwDiscrepancyBid adwDiscrepancyB (finArrival 3) adwDiscrepancyW 1 1)
        (adwCheaperMultiset adwDiscrepancyB adwDiscrepancyW 0) := by
  refine ⟨adwDiscrepancy_isGeneral, adwDiscrepancy_isComplete, adwDiscrepancy_noSurpassing,
    ⟨fun l ↦ by fin_cases l <;> simp [adwDiscrepancyW] <;> norm_num,
      fun a b hab ↦ by
        rw [rankPrice_eq_iff] at hab
        fin_cases a <;> fin_cases b <;> first | rfl | simp [adwDiscrepancyW] at hab,
      fun q a ha b hb heq ↦ ?_⟩,
    adwDiscrepancy_availInter_ne, adwDiscrepancy_neighborInter_ne⟩
  have hgt := adwDiscrepancy_L_eq.2.2.2
  rw [Set.mem_ofPred_eq] at ha hb
  fin_cases q <;> fin_cases a <;> fin_cases b <;> dsimp [adwDiscrepancyE] at ha hb <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Fin.reduceEq,
      and_true, and_self, true_and, or_false, false_or] at ha hb
  all_goals first | rfl | (exfalso; dsimp [adwDiscrepancyBid] at heq; norm_num at heq; linarith)

end MultisetDiscrepancy

end Papers.arxiv_2107_10777
