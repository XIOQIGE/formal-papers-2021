module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.CompletionQBF
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exponential Lower Bound for Regular `MRes-R` on Completion Formulas (`CR_n`)

This module formalizes the lower-bound proofs of Section 6 of `arXiv:2112.11044`
(`samplepaper.tex:929-1064`):

- Border and `X`-only derivation subgraphs `S'` and `S`, and unsatisfiability of the border CNF.
- Total-strategy invariant (`cr_total_strategy_invariant`): only `L_A` and `L_B` can have a
  non-total `z`-strategy.
- Claim 7 (`claim_7`, ), Claim 8 (`claim_8`, ), and their
  symmetric `b`-pivot counterparts (`claim_7_b`, `claim_8_b`).
- Lemma 6 (`lemma_6`, ): width bound `n - 1 ≤ clauseVarWidth C` on border lines.
- Theorem 5 (`theorem_lb`, ): every `(A ∪ B)`-regular `MRes-R` refutation of
  `CR_n` (`n ≥ 1`) has at least `2 ^ (n - 1)` lines.
- Theorem 6 (`thm_reg_meresr_lower`, ): every regular `MRes-R`
  refutation of `CR_n` (`n ≥ 1`) has at least `2 ^ (n - 1)` lines.

## Main definitions

- `Papers.arxiv_2112_11044.CR.inS'`, `Papers.arxiv_2112_11044.CR.inS`: the `X`-only and border
  line sets of an `MRes-R` refutation of `CR_n`.

## Main results

- `Papers.arxiv_2112_11044.CR.claim_7`, `Papers.arxiv_2112_11044.CR.claim_8`: strategy
  independence and row/column hitting-set lower bound for border parent clauses.
- `Papers.arxiv_2112_11044.CR.lemma_6`: width bound `n - 1 ≤ clauseVarWidth C` on border lines.
- `Papers.arxiv_2112_11044.CR.theorem_lb`: exponential lower bound `2 ^ (n - 1) ≤ lines.length`
  for `(A ∪ B)`-regular `MRes-R` refutations of `CR_n`.
- `Papers.arxiv_2112_11044.CR.thm_reg_meresr_lower`: exponential lower bound for regular `MRes-R`
  refutations of `CR_n`.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL

universe u

/-! ### Total Strategy Invariant, Border Subgraph (`S'`, `S`), Claims 7 & 8, Lemma 6, Theorem 5 -/

namespace CR

variable {n : ℕ} {R : StrategyRepr.{u, 0} (CRVar n)}

/-- A clause contains no `A ∪ B` literals (`vars(C) ∩ (A ∪ B) = ∅`). -/
@[expose] def HasNoAB (c : Clause (CRVar n)) : Prop :=
  ∀ l ∈ c, ¬ l.1.isAB

/-- Directed reachability `i ⇝ j` staying strictly within `HasNoAB` lines. -/
inductive ReachesNoAB (lines : List (MResRLine (CRVar n) R)) : ℕ → ℕ → Prop where
  /-- Zero-step path at a `HasNoAB` line. -/
  | refl {i : ℕ} (hi : i < lines.length) (hno : HasNoAB (lines[i]'hi).clause) :
      ReachesNoAB lines i i
  /-- Step from an ancestor `i` through parent `p` to a `HasNoAB` child `j`. -/
  | step {i p j : ℕ} (hr : ReachesNoAB lines i p) (hp : ParentOf lines p j)
      (hno : HasNoAB (lines[j]'hp.1).clause) : ReachesNoAB lines i j

/-- `ReachesNoAB` implies `Reaches` and `HasNoAB` at its source. -/
theorem ReachesNoAB.left_spec {lines : List (MResRLine (CRVar n) R)} {i j : ℕ}
    (h : ReachesNoAB lines i j) :
    ∃ hi : i < lines.length, HasNoAB (lines[i]'hi).clause := by
  induction h with
  | refl hi hno => exact ⟨hi, hno⟩
  | step _ _ _ ih => exact ih

/-- Prepending a single parent edge from a `HasNoAB` node to a `ReachesNoAB` path. -/
theorem ReachesNoAB.prepend {lines : List (MResRLine (CRVar n) R)} {a i j : ℕ}
    (ha : a < lines.length) (hnoA : HasNoAB (lines[a]'ha).clause)
    (hp : ParentOf lines a i) (hr : ReachesNoAB lines i j) : ReachesNoAB lines a j := by
  induction hr with
  | refl _ hno => exact (ReachesNoAB.refl ha hnoA).step hp hno
  | step _ hp' hno' ih => exact ih.step hp' hno'

/-- Set `S'` (`samplepaper.tex:957`): lines with no `A ∪ B` literals that reach the conclusion
line `m - 1` exclusively through lines with no `A ∪ B` literals. -/
@[expose] def inS' (lines : List (MResRLine (CRVar n) R)) (i : ℕ) : Prop :=
  ∃ _ : lines ≠ [], ReachesNoAB lines i (lines.length - 1)

/-- Set `S` (`samplepaper.tex:958`): border lines `i ∈ S'` obtained by resolving two lines outside
`S'`. -/
@[expose] def inS (lines : List (MResRLine (CRVar n) R)) (i : ℕ) : Prop :=
  inS' lines i ∧
    ∃ (hi : i < lines.length) (a b : ℕ) (v : CRVar n),
      (lines[i]'hi).step = .resStep a b v ∧ ¬ inS' lines a ∧ ¬ inS' lines b

/-- Every line in `S'` is in-bounds and has no `A ∪ B` literals. -/
theorem inS'_spec {lines : List (MResRLine (CRVar n) R)} {i : ℕ} (h : inS' lines i) :
    ∃ hi : i < lines.length, HasNoAB (lines[i]'hi).clause :=
  h.2.left_spec

/-- The final line of a refutation belongs to `S'`. -/
theorem last_inS' {lines : List (MResRLine (CRVar n) R)}
    (hπ : MResRRefutation (completionQBF n) R lines) :
    inS' lines (lines.length - 1) := by
  obtain ⟨_, hne, hlast⟩ := hπ
  have hlt : lines.length - 1 < lines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  refine ⟨hne, ReachesNoAB.refl hlt ?_⟩
  have hcl : (lines[lines.length - 1]'hlt).clause = [] := by
    simpa [List.getLast_eq_getElem hne] using hlast
  rw [hcl]
  intro l hl
  cases hl

/-- For `n ≥ 1`, no axiom clause of `CR_n` satisfies `HasNoAB`. -/
theorem not_hasNoAB_axiom (hn : 1 ≤ n) {c : Clause (CRVar n)}
    (hc : c ∈ (completionQBF n).matrix) :
    ¬ HasNoAB ((completionQBF n).existentialSubclause c) := by
  intro hno
  rcases mem_completionQBF_matrix_iff.1 hc with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | rfl | rfl
  · exact hno (.a i, true) (by simp) trivial
  · exact hno (.b j, true) (by simp) trivial
  · exact hno (.a ⟨0, by omega⟩, false)
      (by rw [completionQBF_exSub_LA]
          exact List.mem_map.2 ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
      trivial
  · exact hno (.b ⟨0, by omega⟩, false)
      (by rw [completionQBF_exSub_LB]
          exact List.mem_map.2 ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
      trivial

/-- Structural dichotomy for `i ∈ S'` (`n ≥ 1`): `i` is a resolution step `res(a, b, v)` where
either `v ∈ A ∪ B` and `i ∈ S`, or `v ∉ A ∪ B` and both parents `a, b ∈ S'`. -/
theorem inS'_step_dichotomy (hn : 1 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines) {i : ℕ} (hiS : inS' lines i) :
    ∃ (hi : i < lines.length) (a b : ℕ) (v : CRVar n) (ha : a < i) (hb : b < i),
      (lines[i]'hi).step = .resStep a b v ∧
      (lines[i]'hi).clause =
        (lines[a]'(Nat.lt_trans ha hi)).clause.resolvent
          (lines[b]'(Nat.lt_trans hb hi)).clause v ∧
      ((v.isAB ∧ inS lines i) ∨ (¬ v.isAB ∧ inS' lines a ∧ inS' lines b)) := by
  obtain ⟨hi, hnoI⟩ := inS'_spec hiS
  have hv := hproof i hi
  rcases hstep : (lines[i]'hi).step with c | ⟨a, b, v⟩
  · exfalso
    rw [mresRLineValid_axiomStep_iff hstep] at hv
    exact not_hasNoAB_axiom hn hv.2.2.1 (hv.2.2.2.1 ▸ hnoI)
  · rw [mresRLineValid_resStep_iff hstep] at hv
    obtain ⟨ha, hb, _, hvA, hvB, hCeq, _⟩ := hv.2.2
    refine ⟨hi, a, b, v, ha, hb, hstep, hCeq, ?_⟩
    by_cases hvAB : v.isAB
    · left
      refine ⟨hvAB, hiS, hi, a, b, v, hstep, ?_, ?_⟩
      · intro haS
        obtain ⟨_, hnoA⟩ := inS'_spec haS
        exact hnoA (v, true) hvA hvAB
      · intro hbS
        obtain ⟨_, hnoB⟩ := inS'_spec hbS
        exact hnoB (v, false) hvB hvAB
    · right
      have hnoA : HasNoAB (lines[a]'(Nat.lt_trans ha hi)).clause := fun l hl hlAB ↦ by
        have hne : l ≠ (v, true) := fun h ↦ hvAB (by subst h; exact hlAB)
        exact hnoI l (hCeq ▸ Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩)) hlAB
      have hnoB : HasNoAB (lines[b]'(Nat.lt_trans hb hi)).clause := fun l hl hlAB ↦ by
        have hne : l ≠ (v, false) := fun h ↦ hvAB (by subst h; exact hlAB)
        exact hnoI l (hCeq ▸ Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩)) hlAB
      exact ⟨hvAB,
        ⟨hiS.1, hiS.2.prepend (Nat.lt_trans ha hi) hnoA ⟨hi, a, b, v, hstep, Or.inl rfl⟩⟩,
        ⟨hiS.1, hiS.2.prepend (Nat.lt_trans hb hi) hnoB ⟨hi, a, b, v, hstep, Or.inr rfl⟩⟩⟩

/-- Every total assignment falsifies some border clause `C_k` with `k ∈ S`. -/
theorem exists_inS_eval_false (hn : 1 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hπ : MResRRefutation (completionQBF n) R lines) (α : CRVar n → Bool) :
    ∃ (k : ℕ) (hk : k < lines.length), inS lines k ∧ (lines[k]'hk).clause.eval α = false := by
  by_contra hAll
  push Not at hAll
  have hSatS' : ∀ i, inS' lines i → ∀ hi : i < lines.length,
      (lines[i]'hi).clause.eval α = true := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hiS hi
      obtain ⟨_, a, b, v, ha, hb, -, hCeq, hcases⟩ := inS'_step_dichotomy hn hπ.1 hiS
      rcases hcases with ⟨-, hiB⟩ | ⟨-, haS, hbS⟩
      · cases h : (lines[i]'hi).clause.eval α with
        | true => rfl
        | false => exact absurd h (hAll i hi hiB)
      · rw [hCeq]
        exact Clause.eval_resolvent v (ih a ha haS (Nat.lt_trans ha hi))
          (ih b hb hbS (Nat.lt_trans hb hi))
  have hlastS' := last_inS' hπ
  obtain ⟨_, hne, hlast⟩ := hπ
  have hlt : lines.length - 1 < lines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  have htrue := hSatS' (lines.length - 1) hlastS' hlt
  have hcl : (lines[lines.length - 1]'hlt).clause = [] := by
    simpa [List.getLast_eq_getElem hne] using hlast
  rw [hcl] at htrue
  simp at htrue

/-- **Total Strategy Invariant** (`samplepaper.tex:1009-1012`): at every line `k` of any `MRes-R`
derivation of `CR_n`, either `C_k = L_A`, or `C_k = L_B`, or the `z`-strategy `H^z_k` is total
(never outputs `none`/`*`). -/
theorem cr_total_strategy_invariant {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines) :
    ∀ k (hk : k < lines.length),
      (lines[k]'hk).clause = crClauseLA n ∨
      (lines[k]'hk).clause = crClauseLB n ∨
      ∀ α : CRVar n → Bool, R.eval ((lines[k]'hk).strategy .z) α ≠ none := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hv := hproof k hk
    rcases hstep : (lines[k]'hk).step with c | ⟨p, q, v⟩
    · rw [mresRLineValid_axiomStep_iff hstep] at hv
      obtain ⟨hcMem, hCeq, hStrat⟩ := hv.2.2
      rcases mem_completionQBF_matrix_iff.1 hcMem with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | rfl | rfl
      · right; right; intro α
        rw [hStrat .z (by simp), falsifyingLit_crClauseA]; simp
      · right; right; intro α
        rw [hStrat .z (by simp), falsifyingLit_crClauseB]; simp
      · left; simpa using hCeq
      · right; left; simpa using hCeq
    · rw [mresRLineValid_resStep_iff hstep] at hv
      obtain ⟨hp, hq, hvEx, hvP, hvQ, _, hStrat⟩ := hv.2.2
      have hPtot : ∀ α, R.eval ((lines[p]'(Nat.lt_trans hp hk)).strategy .z) α ≠ none := by
        rcases ih p hp (Nat.lt_trans hp hk) with hLA | hLB | htot
        · exfalso; rw [hLA] at hvP; exact not_mem_crClauseLA_true _ hvP
        · exfalso; rw [hLB] at hvP; exact not_mem_crClauseLB_true _ hvP
        · exact htot
      right; right
      have hΦ := completionQBF_wellFormed n
      rcases hΦ.ltQ_or_gtQ_of_ex_univ hvEx (u := .z) (by simp) with hlt | hgt
      · have hQtot : ∀ α, R.eval ((lines[q]'(Nat.lt_trans hq hk)).strategy .z) α ≠ none := by
          rcases ih q hq (Nat.lt_trans hq hk) with hLA | hLB | htot
          · exfalso
            rw [hLA] at hvQ
            obtain ⟨i, rfl⟩ := mem_crClauseLA_false_iff.1 hvQ
            exact Nat.not_lt_of_gt (completionQBF_ltQ_z_a i) hlt
          · exfalso
            rw [hLB] at hvQ
            obtain ⟨j, rfl⟩ := mem_crClauseLB_false_iff.1 hvQ
            exact Nat.not_lt_of_gt (completionQBF_ltQ_z_b j) hlt
          · exact htot
        intro α
        rw [(hStrat .z (by simp)).1 hlt, Strategy.ite_apply]
        split_ifs
        · exact hQtot α
        · exact hPtot α
      · intro α
        rw [((hStrat .z (by simp)).2 hgt).2, Strategy.union_apply]
        cases hval : R.eval ((lines[p]'(Nat.lt_trans hp hk)).strategy .z) α with
        | none => exact absurd hval (hPtot α)
        | some b => simp

/-- For `n ≥ 2`, at any border step `i ∈ S` resolving `p` and `q` on `v ∈ A ∪ B`, both parent
strategies `H^z_p` and `H^z_q` are total and equal. -/
theorem border_parents_total_and_eq (hn : 2 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines) {i p q : ℕ} {v : CRVar n}
    (hi : i < lines.length) (hnoI : HasNoAB (lines[i]'hi).clause)
    (hstep : (lines[i]'hi).step = .resStep p q v) (hvAB : v.isAB) :
    ∃ (hp : p < i) (hq : q < i),
      (∀ α, R.eval ((lines[p]'(Nat.lt_trans hp hi)).strategy .z) α ≠ none) ∧
      (∀ α, R.eval ((lines[q]'(Nat.lt_trans hq hi)).strategy .z) α ≠ none) ∧
      R.eval ((lines[p]'(Nat.lt_trans hp hi)).strategy .z) =
        R.eval ((lines[q]'(Nat.lt_trans hq hi)).strategy .z) := by
  have hv := hproof i hi
  rw [mresRLineValid_resStep_iff hstep] at hv
  obtain ⟨hp, hq, -, hvP, -, hCeq, hStrat⟩ := hv.2.2
  have hPtot : ∀ α, R.eval ((lines[p]'(Nat.lt_trans hp hi)).strategy .z) α ≠ none := by
    rcases cr_total_strategy_invariant hproof p (Nat.lt_trans hp hi) with hLA | hLB | htot
    · exfalso; rw [hLA] at hvP; exact not_mem_crClauseLA_true _ hvP
    · exfalso; rw [hLB] at hvP; exact not_mem_crClauseLB_true _ hvP
    · exact htot
  have hQtot : ∀ α, R.eval ((lines[q]'(Nat.lt_trans hq hi)).strategy .z) α ≠ none := by
    rcases cr_total_strategy_invariant hproof q (Nat.lt_trans hq hi) with hLA | hLB | htot
    · exfalso
      have htwo : ∃ k : Fin n, (.a k, false) ≠ (v, false) := by
        cases v with
        | a i₀ =>
          by_cases h0 : i₀ = ⟨0, by omega⟩
          · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
            have h10 : (⟨1, by omega⟩ : Fin n) = i₀ := CRVar.a.inj (congrArg Prod.fst h)
            rw [h0] at h10; have hval := congrArg Fin.val h10; simp at hval
          · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (CRVar.a.inj (congrArg Prod.fst h)).symm⟩
        | _ => exact ⟨⟨0, by omega⟩, fun h ↦ by cases h⟩
      obtain ⟨k, hkne⟩ := htwo
      have hmemQ : (.a k, false) ∈ (lines[q]'(Nat.lt_trans hq hi)).clause := by
        rw [hLA]; exact List.mem_map.2 ⟨k, List.mem_finRange _, rfl⟩
      have hmemI : (.a k, false) ∈ (lines[i]'hi).clause :=
        hCeq ▸ Clause.mem_resolvent.2 (Or.inr ⟨hmemQ, hkne⟩)
      exact hnoI _ hmemI trivial
    · exfalso
      have htwo : ∃ k : Fin n, (.b k, false) ≠ (v, false) := by
        cases v with
        | b j₀ =>
          by_cases h0 : j₀ = ⟨0, by omega⟩
          · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
            have h10 : (⟨1, by omega⟩ : Fin n) = j₀ := CRVar.b.inj (congrArg Prod.fst h)
            rw [h0] at h10; have hval := congrArg Fin.val h10; simp at hval
          · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (CRVar.b.inj (congrArg Prod.fst h)).symm⟩
        | _ => exact ⟨⟨0, by omega⟩, fun h ↦ by cases h⟩
      obtain ⟨k, hkne⟩ := htwo
      have hmemQ : (.b k, false) ∈ (lines[q]'(Nat.lt_trans hq hi)).clause := by
        rw [hLB]; exact List.mem_map.2 ⟨k, List.mem_finRange _, rfl⟩
      have hmemI : (.b k, false) ∈ (lines[i]'hi).clause :=
        hCeq ▸ Clause.mem_resolvent.2 (Or.inr ⟨hmemQ, hkne⟩)
      exact hnoI _ hmemI trivial
    · exact htot
  have hcons := ((hStrat .z (by simp)).2 (completionQBF_ltQ_z_of_isAB hvAB)).1
  exact ⟨hp, hq, hPtot, hQtot, Strategy.eq_of_consistent_of_total hcons hPtot hQtot⟩

/-- Helper: if a literal `l` appears in `C_k` and no strict descendant of `k` on a path `k ⇝ p`
resolves on `l.1`, then `l ∈ C_p`. -/
private theorem mem_clause_of_reaches_of_no_pivot {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines) {k p : ℕ}
    (hr : Reaches lines k p) {l : Literal (CRVar n)}
    (hl : ∀ hk : k < lines.length, l ∈ (lines[k]'hk).clause)
    (hnoPiv : ∀ m (hm : m < lines.length) a b,
      Reaches lines m p → (lines[m]'hm).step ≠ .resStep a b l.1) :
    ∀ hp : p < lines.length, l ∈ (lines[p]'hp).clause := by
  induction hr with
  | refl _ => exact hl
  | @step u m hku hum ih =>
    intro hm
    have hu : u < lines.length := hku.right_lt
    have hlu : l ∈ (lines[u]'hu).clause :=
      ih (fun w hw a b hwu ↦ hnoPiv w hw a b (hwu.step hum)) hu
    obtain ⟨_, a, b, v, hstep, rfl | rfl⟩ := hum
    · have hne : v ≠ l.1 := fun heq ↦ hnoPiv m hm u b (Reaches.refl hm) (heq ▸ hstep)
      have hv := hproof m hm
      rw [mresRLineValid_resStep_iff hstep] at hv
      have hCeq := hv.2.2.2.2.2.2.2.1
      rw [hCeq, Clause.mem_resolvent]
      exact Or.inl ⟨hlu, fun h ↦ hne (congrArg Prod.fst h).symm⟩
    · have hne : v ≠ l.1 := fun heq ↦ hnoPiv m hm a u (Reaches.refl hm) (heq ▸ hstep)
      have hv := hproof m hm
      rw [mresRLineValid_resStep_iff hstep] at hv
      have hCeq := hv.2.2.2.2.2.2.2.1
      rw [hCeq, Clause.mem_resolvent]
      exact Or.inr ⟨hlu, fun h ↦ hne (congrArg Prod.fst h).symm⟩

/-- **Claim 7 (`samplepaper.tex:990-1014`)**: At any border step `i ∈ S`
resolving `p` and `q` on `a_{i₀}` in an `(A ∪ B)`-regular `MRes-R` derivation of `CR_n` (`n ≥ 2`),
the `z`-strategy `H^z_q` (and `H^z_p`) is independent of all `x_{r j}` with `r ≠ i₀`. -/
theorem claim_7 (hn : 2 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines)
    (hreg : IsRegularOn (crABSet n) lines)
    {i p q : ℕ} {i₀ : Fin n} (hi : i < lines.length) (hnoI : HasNoAB (lines[i]'hi).clause)
    (hstep : (lines[i]'hi).step = .resStep p q (.a i₀)) :
    ∃ (hq : q < i),
      ∀ α β : CRVar n → Bool,
        (∀ j : Fin n, α (.x i₀ j) = β (.x i₀ j)) →
        R.eval ((lines[q]'(Nat.lt_trans hq hi)).strategy .z) α =
          R.eval ((lines[q]'(Nat.lt_trans hq hi)).strategy .z) β := by
  obtain ⟨hp, hq, -, -, hEqStrat⟩ := border_parents_total_and_eq hn hproof hi hnoI hstep trivial
  have hvI := hproof i hi
  rw [mresRLineValid_resStep_iff hstep] at hvI
  obtain ⟨_, _, _, ha0P, _, hCeqI, _⟩ := hvI.2.2
  have hpLen : p < lines.length := Nat.lt_trans hp hi
  have hpi : ParentOf lines p i := ⟨hi, p, q, .a i₀, hstep, Or.inl rfl⟩
  -- 1. No line reaching `p` resolves on `a_{i₀}` by `(A ∪ B)`-regularity
  have hnoPivA0 : ∀ m (hm : m < lines.length) u w,
      Reaches lines m p → (lines[m]'hm).step ≠ .resStep u w (.a i₀) := fun m hm u w hmp ↦
    hreg i hi p q (.a i₀) hstep trivial m hm u w ⟨p, hmp, hpi⟩
  -- 2. No line reaching `p` contains `(a_{i₀}, false)`
  have hnoNegA0 : ∀ k (hk : k < lines.length),
      Reaches lines k p → (.a i₀, false) ∉ (lines[k]'hk).clause := by
    intro k hk hkp hmem
    have hmemP := mem_clause_of_reaches_of_no_pivot hproof hkp (fun _ ↦ hmem) hnoPivA0 hpLen
    exact (hproof p hpLen).1 (.a i₀) ⟨ha0P, hmemP⟩
  -- 3. No line reaching `p` contains `(a_r, false)` for any `r` (since `L_A` cannot be used)
  have hnoNegA : ∀ k (hk : k < lines.length),
      Reaches lines k p → ∀ r : Fin n, (.a r, false) ∉ (lines[k]'hk).clause := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkp r hmem
      have hv := hproof k hk
      rcases hst : (lines[k]'hk).step with c | ⟨u, w, y⟩
      · rw [mresRLineValid_axiomStep_iff hst] at hv
        obtain ⟨hcMem, hCeq, -⟩ := hv.2.2
        rw [hCeq] at hmem
        rcases mem_completionQBF_matrix_iff.1 hcMem with ⟨r', j', rfl⟩ | ⟨r', j', rfl⟩ | rfl | rfl
        · simp at hmem
        · simp at hmem
        · exact hnoNegA0 k hk hkp (by
            rw [hCeq, completionQBF_exSub_LA]; exact List.mem_map.2 ⟨i₀, List.mem_finRange _, rfl⟩)
        · rw [completionQBF_exSub_LB] at hmem
          obtain ⟨_, _, h⟩ := List.mem_map.1 hmem
          cases Prod.mk.inj h |>.1
      · rw [mresRLineValid_resStep_iff hst] at hv
        obtain ⟨hu, hw, -, -, -, hCeq, -⟩ := hv.2.2
        rw [hCeq, Clause.mem_resolvent] at hmem
        rcases hmem with ⟨hmemU, -⟩ | ⟨hmemW, -⟩
        · exact ih u hu (Nat.lt_trans hu hk)
            ((Reaches.refl (Nat.lt_trans hu hk)).step ⟨hk, u, w, y, hst, Or.inl rfl⟩ |>.trans hkp)
            r hmemU
        · exact ih w hw (Nat.lt_trans hw hk)
            ((Reaches.refl (Nat.lt_trans hw hk)).step ⟨hk, u, w, y, hst, Or.inr rfl⟩ |>.trans hkp)
            r hmemW
  -- 4. No line reaching `p` resolves on `a_r` for any `r`
  have hnoPivA : ∀ m (hm : m < lines.length) u w (r : Fin n),
      Reaches lines m p → (lines[m]'hm).step ≠ .resStep u w (.a r) := by
    intro m hm u w r hmp hst
    have hv := hproof m hm
    rw [mresRLineValid_resStep_iff hst] at hv
    obtain ⟨-, hw, -, -, hmemW, -⟩ := hv.2.2
    exact hnoNegA w (Nat.lt_trans hw hm)
      ((Reaches.refl (Nat.lt_trans hw hm)).step ⟨hm, u, w, .a r, hst, Or.inr rfl⟩ |>.trans hmp)
      r hmemW
  -- 5. No line reaching `p` contains `(a_r, true)` for `r ≠ i₀`
  have hnoPosA : ∀ k (hk : k < lines.length),
      Reaches lines k p → ∀ r : Fin n, r ≠ i₀ → (.a r, true) ∉ (lines[k]'hk).clause := by
    intro k hk hkp r hrne hmem
    have hmemP := mem_clause_of_reaches_of_no_pivot hproof hkp (fun _ ↦ hmem)
      (fun m hm u w hmp ↦ hnoPivA m hm u w r hmp) hpLen
    have hmemI : (.a r, true) ∈ (lines[i]'hi).clause :=
      hCeqI ▸ Clause.mem_resolvent.2 (Or.inl ⟨hmemP, fun h ↦ hrne (by cases h; rfl)⟩)
    exact hnoI _ hmemI trivial
  -- 6. No line reaching `p` contains `(x_{rj}, true)` for `r ≠ i₀`
  have hnoPosX : ∀ k (hk : k < lines.length),
      Reaches lines k p → ∀ (r j : Fin n), r ≠ i₀ → (.x r j, true) ∉ (lines[k]'hk).clause := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkp r j hrne hmem
      have hv := hproof k hk
      rcases hst : (lines[k]'hk).step with c | ⟨u, w, y⟩
      · rw [mresRLineValid_axiomStep_iff hst] at hv
        obtain ⟨hcMem, hCeq, -⟩ := hv.2.2
        rw [hCeq] at hmem
        rcases mem_completionQBF_matrix_iff.1 hcMem with ⟨r', j', rfl⟩ | ⟨r', j', rfl⟩ | rfl | rfl
        · simp only [completionQBF_exSub_A, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq, and_true] at hmem
          rcases hmem with hEq | hEq
          · cases hEq
            exact hnoPosA k hk hkp r hrne (by rw [hCeq]; simp)
          · cases hEq
        · simp at hmem
        · rw [completionQBF_exSub_LA] at hmem
          obtain ⟨_, _, h⟩ := List.mem_map.1 hmem
          cases Prod.mk.inj h |>.1
        · rw [completionQBF_exSub_LB] at hmem
          obtain ⟨_, _, h⟩ := List.mem_map.1 hmem
          cases Prod.mk.inj h |>.1
      · rw [mresRLineValid_resStep_iff hst] at hv
        obtain ⟨hu, hw, -, -, -, hCeq, -⟩ := hv.2.2
        rw [hCeq, Clause.mem_resolvent] at hmem
        rcases hmem with ⟨hmemU, -⟩ | ⟨hmemW, -⟩
        · exact ih u hu (Nat.lt_trans hu hk)
            ((Reaches.refl (Nat.lt_trans hu hk)).step ⟨hk, u, w, y, hst, Or.inl rfl⟩ |>.trans hkp)
            r j hrne hmemU
        · exact ih w hw (Nat.lt_trans hw hk)
            ((Reaches.refl (Nat.lt_trans hw hk)).step ⟨hk, u, w, y, hst, Or.inr rfl⟩ |>.trans hkp)
            r j hrne hmemW
  -- 7. Every line reaching `p` has a `z`-strategy depending only on row `i₀`
  have hIndepP : ∀ k (hk : k < lines.length), Reaches lines k p →
      ∀ α β : CRVar n → Bool, (∀ j : Fin n, α (.x i₀ j) = β (.x i₀ j)) →
        R.eval ((lines[k]'hk).strategy .z) α = R.eval ((lines[k]'hk).strategy .z) β := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkp α β hαβ
      have hv := hproof k hk
      rcases hst : (lines[k]'hk).step with c | ⟨u, w, y⟩
      · rw [mresRLineValid_axiomStep_iff hst] at hv
        rw [hv.2.2.2.2 .z (by simp)]
      · rw [mresRLineValid_resStep_iff hst] at hv
        obtain ⟨hu, hw, hyEx, hyU, -, -, hStrat⟩ := hv.2.2
        have hup : Reaches lines u p :=
          (Reaches.refl (Nat.lt_trans hu hk)).step ⟨hk, u, w, y, hst, Or.inl rfl⟩ |>.trans hkp
        have hwp : Reaches lines w p :=
          (Reaches.refl (Nat.lt_trans hw hk)).step ⟨hk, u, w, y, hst, Or.inr rfl⟩ |>.trans hkp
        have ihU := ih u hu (Nat.lt_trans hu hk) hup α β hαβ
        have ihW := ih w hw (Nat.lt_trans hw hk) hwp α β hαβ
        have hΦ := completionQBF_wellFormed n
        rcases hΦ.ltQ_or_gtQ_of_ex_univ hyEx (u := .z) (by simp) with hlt | hgt
        · rw [(hStrat .z (by simp)).1 hlt, Strategy.ite_apply, Strategy.ite_apply]
          cases hy : y with
          | x r j =>
            have hri : r = i₀ := by
              by_contra hrne
              exact hnoPosX u (Nat.lt_trans hu hk) hup r j hrne (hy ▸ hyU)
            subst hri
            rw [hαβ j, ihU, ihW]
          | z => simp [hy] at hyEx
          | a r => rw [hy] at hlt; exact absurd hlt (Nat.not_lt_of_gt (completionQBF_ltQ_z_a r))
          | b c => rw [hy] at hlt; exact absurd hlt (Nat.not_lt_of_gt (completionQBF_ltQ_z_b c))
        · rw [((hStrat .z (by simp)).2 hgt).2, Strategy.union_apply, Strategy.union_apply,
            ihU, ihW]
  refine ⟨hq, fun α β hαβ ↦ ?_⟩
  rw [← hEqStrat]
  exact hIndepP p hpLen (Reaches.refl hpLen) α β hαβ

/-- Symmetric counterpart of Claim 7 for a border step resolving on `b_{j₀}`: `H^z_q` depends
only on column `j₀` (`x_{i j₀}`). -/
theorem claim_7_b (hn : 2 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines)
    (hreg : IsRegularOn (crABSet n) lines)
    {i p q : ℕ} {j₀ : Fin n} (hi : i < lines.length) (hnoI : HasNoAB (lines[i]'hi).clause)
    (hstep : (lines[i]'hi).step = .resStep p q (.b j₀)) :
    ∃ (hq : q < i),
      ∀ α β : CRVar n → Bool,
        (∀ r : Fin n, α (.x r j₀) = β (.x r j₀)) →
        R.eval ((lines[q]'(Nat.lt_trans hq hi)).strategy .z) α =
          R.eval ((lines[q]'(Nat.lt_trans hq hi)).strategy .z) β := by
  obtain ⟨hp, hq, -, -, hEqStrat⟩ := border_parents_total_and_eq hn hproof hi hnoI hstep trivial
  have hvI := hproof i hi
  rw [mresRLineValid_resStep_iff hstep] at hvI
  obtain ⟨_, _, _, hb0P, _, hCeqI, _⟩ := hvI.2.2
  have hpLen : p < lines.length := Nat.lt_trans hp hi
  have hpi : ParentOf lines p i := ⟨hi, p, q, .b j₀, hstep, Or.inl rfl⟩
  have hnoPivB0 : ∀ m (hm : m < lines.length) u w,
      Reaches lines m p → (lines[m]'hm).step ≠ .resStep u w (.b j₀) := fun m hm u w hmp ↦
    hreg i hi p q (.b j₀) hstep trivial m hm u w ⟨p, hmp, hpi⟩
  have hnoNegB0 : ∀ k (hk : k < lines.length),
      Reaches lines k p → (.b j₀, false) ∉ (lines[k]'hk).clause := by
    intro k hk hkp hmem
    have hmemP := mem_clause_of_reaches_of_no_pivot hproof hkp (fun _ ↦ hmem) hnoPivB0 hpLen
    exact (hproof p hpLen).1 (.b j₀) ⟨hb0P, hmemP⟩
  have hnoNegB : ∀ k (hk : k < lines.length),
      Reaches lines k p → ∀ c : Fin n, (.b c, false) ∉ (lines[k]'hk).clause := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkp c hmem
      have hv := hproof k hk
      rcases hst : (lines[k]'hk).step with cl | ⟨u, w, y⟩
      · rw [mresRLineValid_axiomStep_iff hst] at hv
        obtain ⟨hcMem, hCeq, -⟩ := hv.2.2
        rw [hCeq] at hmem
        rcases mem_completionQBF_matrix_iff.1 hcMem with ⟨r', j', rfl⟩ | ⟨r', j', rfl⟩ | rfl | rfl
        · simp at hmem
        · simp at hmem
        · rw [completionQBF_exSub_LA] at hmem
          obtain ⟨_, _, h⟩ := List.mem_map.1 hmem
          cases Prod.mk.inj h |>.1
        · exact hnoNegB0 k hk hkp (by
            rw [hCeq, completionQBF_exSub_LB]; exact List.mem_map.2 ⟨j₀, List.mem_finRange _, rfl⟩)
      · rw [mresRLineValid_resStep_iff hst] at hv
        obtain ⟨hu, hw, -, -, -, hCeq, -⟩ := hv.2.2
        rw [hCeq, Clause.mem_resolvent] at hmem
        rcases hmem with ⟨hmemU, -⟩ | ⟨hmemW, -⟩
        · exact ih u hu (Nat.lt_trans hu hk)
            ((Reaches.refl (Nat.lt_trans hu hk)).step ⟨hk, u, w, y, hst, Or.inl rfl⟩ |>.trans hkp)
            c hmemU
        · exact ih w hw (Nat.lt_trans hw hk)
            ((Reaches.refl (Nat.lt_trans hw hk)).step ⟨hk, u, w, y, hst, Or.inr rfl⟩ |>.trans hkp)
            c hmemW
  have hnoPivB : ∀ m (hm : m < lines.length) u w (c : Fin n),
      Reaches lines m p → (lines[m]'hm).step ≠ .resStep u w (.b c) := by
    intro m hm u w c hmp hst
    have hv := hproof m hm
    rw [mresRLineValid_resStep_iff hst] at hv
    obtain ⟨-, hw, -, -, hmemW, -⟩ := hv.2.2
    exact hnoNegB w (Nat.lt_trans hw hm)
      ((Reaches.refl (Nat.lt_trans hw hm)).step ⟨hm, u, w, .b c, hst, Or.inr rfl⟩ |>.trans hmp)
      c hmemW
  have hnoPosB : ∀ k (hk : k < lines.length),
      Reaches lines k p → ∀ c : Fin n, c ≠ j₀ → (.b c, true) ∉ (lines[k]'hk).clause := by
    intro k hk hkp c hcne hmem
    have hmemP := mem_clause_of_reaches_of_no_pivot hproof hkp (fun _ ↦ hmem)
      (fun m hm u w hmp ↦ hnoPivB m hm u w c hmp) hpLen
    have hmemI : (.b c, true) ∈ (lines[i]'hi).clause :=
      hCeqI ▸ Clause.mem_resolvent.2 (Or.inl ⟨hmemP, fun h ↦ hcne (by cases h; rfl)⟩)
    exact hnoI _ hmemI trivial
  have hnoNegX : ∀ k (hk : k < lines.length),
      Reaches lines k p → ∀ (r c : Fin n), c ≠ j₀ → (.x r c, false) ∉ (lines[k]'hk).clause := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkp r c hcne hmem
      have hv := hproof k hk
      rcases hst : (lines[k]'hk).step with cl | ⟨u, w, y⟩
      · rw [mresRLineValid_axiomStep_iff hst] at hv
        obtain ⟨hcMem, hCeq, -⟩ := hv.2.2
        rw [hCeq] at hmem
        rcases mem_completionQBF_matrix_iff.1 hcMem with ⟨r', j', rfl⟩ | ⟨r', j', rfl⟩ | rfl | rfl
        · simp at hmem
        · simp only [completionQBF_exSub_B, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq, and_true] at hmem
          rcases hmem with hEq | ⟨_, hF⟩
          · cases hEq
            exact hnoPosB k hk hkp c hcne (by rw [hCeq]; simp)
          · cases hF
        · rw [completionQBF_exSub_LA] at hmem
          obtain ⟨_, _, h⟩ := List.mem_map.1 hmem
          cases Prod.mk.inj h |>.1
        · rw [completionQBF_exSub_LB] at hmem
          obtain ⟨_, _, h⟩ := List.mem_map.1 hmem
          cases Prod.mk.inj h |>.1
      · rw [mresRLineValid_resStep_iff hst] at hv
        obtain ⟨hu, hw, -, -, -, hCeq, -⟩ := hv.2.2
        rw [hCeq, Clause.mem_resolvent] at hmem
        rcases hmem with ⟨hmemU, -⟩ | ⟨hmemW, -⟩
        · exact ih u hu (Nat.lt_trans hu hk)
            ((Reaches.refl (Nat.lt_trans hu hk)).step ⟨hk, u, w, y, hst, Or.inl rfl⟩ |>.trans hkp)
            r c hcne hmemU
        · exact ih w hw (Nat.lt_trans hw hk)
            ((Reaches.refl (Nat.lt_trans hw hk)).step ⟨hk, u, w, y, hst, Or.inr rfl⟩ |>.trans hkp)
            r c hcne hmemW
  have hIndepP : ∀ k (hk : k < lines.length), Reaches lines k p →
      ∀ α β : CRVar n → Bool, (∀ r : Fin n, α (.x r j₀) = β (.x r j₀)) →
        R.eval ((lines[k]'hk).strategy .z) α = R.eval ((lines[k]'hk).strategy .z) β := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkp α β hαβ
      have hv := hproof k hk
      rcases hst : (lines[k]'hk).step with cl | ⟨u, w, y⟩
      · rw [mresRLineValid_axiomStep_iff hst] at hv
        rw [hv.2.2.2.2 .z (by simp)]
      · rw [mresRLineValid_resStep_iff hst] at hv
        obtain ⟨hu, hw, hyEx, -, hyW, -, hStrat⟩ := hv.2.2
        have hup : Reaches lines u p :=
          (Reaches.refl (Nat.lt_trans hu hk)).step ⟨hk, u, w, y, hst, Or.inl rfl⟩ |>.trans hkp
        have hwp : Reaches lines w p :=
          (Reaches.refl (Nat.lt_trans hw hk)).step ⟨hk, u, w, y, hst, Or.inr rfl⟩ |>.trans hkp
        have ihU := ih u hu (Nat.lt_trans hu hk) hup α β hαβ
        have ihW := ih w hw (Nat.lt_trans hw hk) hwp α β hαβ
        have hΦ := completionQBF_wellFormed n
        rcases hΦ.ltQ_or_gtQ_of_ex_univ hyEx (u := .z) (by simp) with hlt | hgt
        · rw [(hStrat .z (by simp)).1 hlt, Strategy.ite_apply, Strategy.ite_apply]
          cases hy : y with
          | x r c =>
            have hcj : c = j₀ := by
              by_contra hcne
              exact hnoNegX w (Nat.lt_trans hw hk) hwp r c hcne (hy ▸ hyW)
            subst hcj
            rw [hαβ r, ihU, ihW]
          | z => simp [hy] at hyEx
          | a r => rw [hy] at hlt; exact absurd hlt (Nat.not_lt_of_gt (completionQBF_ltQ_z_a r))
          | b c => rw [hy] at hlt; exact absurd hlt (Nat.not_lt_of_gt (completionQBF_ltQ_z_b c))
        · rw [((hStrat .z (by simp)).2 hgt).2, Strategy.union_apply, Strategy.union_apply,
            ihU, ihW]
  refine ⟨hq, fun α β hαβ ↦ ?_⟩
  rw [← hEqStrat]
  exact hIndepP p hpLen (Reaches.refl hpLen) α β hαβ

/-- Core soundness contradiction underlying Claim 8 and Claim 8b: if row `r₀` and column `c₀`
both avoid `vars(C_q)`, `C_q` has no `A ∪ B` literals except possibly `(a_i, false)` with `i ≠ r₀`
or `(b_j, false)` with `j ≠ c₀`, and `H^z_q` is invariant under flipping `x_{r₀ c₀}` while never
returning `none`, we reach a contradiction with `mresR_line_sound`. -/
private theorem cr_empty_row_col_absurd {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines)
    {q : ℕ} (hq : q < lines.length) {r₀ c₀ : Fin n}
    (hRow : ∀ j : Fin n, CRVar.x r₀ j ∉ clauseVarsFinset (lines[q]'hq).clause)
    (hCol : ∀ r : Fin n, CRVar.x r c₀ ∉ clauseVarsFinset (lines[q]'hq).clause)
    (hAB : ∀ l ∈ (lines[q]'hq).clause, l.1.isAB →
      (∃ i : Fin n, i ≠ r₀ ∧ l = (.a i, false)) ∨ (∃ j : Fin n, j ≠ c₀ ∧ l = (.b j, false)))
    (hInv : ∀ α : CRVar n → Bool,
      R.eval ((lines[q]'hq).strategy .z) (Function.update α (.x r₀ c₀) false) =
        R.eval ((lines[q]'hq).strategy .z) (Function.update α (.x r₀ c₀) true)) :
    False := by
  let Cq := (lines[q]'hq).clause
  have hnt := (hproof q hq).1
  have hex := (hproof q hq).2.1
  let base : CRVar n → Bool := fun w ↦
    match w with
    | .z => false
    | .a r => decide (r ≠ r₀)
    | .b c => decide (c ≠ c₀)
    | .x r c =>
      if r = r₀ then true
      else if c = c₀ then false
      else decide ((.x r c, false) ∈ Cq)
  let α₀ : CRVar n → Bool := Function.update base (.x r₀ c₀) false
  let α₁ : CRVar n → Bool := Function.update base (.x r₀ c₀) true
  have hFals : ∀ val : Bool, Cq.eval (Function.update base (.x r₀ c₀) val) = false := by
    intro val
    rw [Bool.eq_false_iff]
    intro hev
    obtain ⟨l, hlMem, hlVal⟩ := (Clause.eval_eq_true_iff _ _).1 hev
    rcases l with ⟨w, pol⟩
    cases w with
    | z => exact absurd (hex _ hlMem) (by simp)
    | a r =>
      rcases hAB _ hlMem trivial with ⟨i, hine, hEq⟩ | ⟨j, -, hEq⟩
      · rcases Prod.mk.inj hEq with ⟨hri, rfl⟩
        have hri' : r = i := CRVar.a.inj hri
        subst hri'
        simp [base, hine] at hlVal
      · cases Prod.mk.inj hEq |>.1
    | b c =>
      rcases hAB _ hlMem trivial with ⟨i, -, hEq⟩ | ⟨j, hjne, hEq⟩
      · cases Prod.mk.inj hEq |>.1
      · rcases Prod.mk.inj hEq with ⟨hcj, rfl⟩
        have hcj' : c = j := CRVar.b.inj hcj
        subst hcj'
        simp [base, hjne] at hlVal
    | x r c =>
      have hrr : r ≠ r₀ := fun h ↦ hRow c (h ▸ mem_clauseVarsFinset_iff.2 ⟨pol, hlMem⟩)
      have hcc : c ≠ c₀ := fun h ↦ hCol r (h ▸ mem_clauseVarsFinset_iff.2 ⟨pol, hlMem⟩)
      have hne : CRVar.x r c ≠ CRVar.x r₀ c₀ := fun h ↦ hrr (by cases h; rfl)
      have hval : Function.update base (.x r₀ c₀) val (.x r c) =
          decide ((.x r c, false) ∈ Cq) := by
        simp [base, hne, hrr, hcc]
      cases pol
      · simp [hval, hlMem] at hlVal
      · have hnotF : (.x r c, false) ∉ Cq := fun hf ↦ hnt (.x r c) ⟨hlMem, hf⟩
        simp [hval, hnotF] at hlVal
  have hEqStrat : R.eval ((lines[q]'hq).strategy .z) α₀ =
      R.eval ((lines[q]'hq).strategy .z) α₁ := hInv base
  let d : Bool := (R.eval ((lines[q]'hq).strategy .z) α₀).getD false
  let α : CRVar n → Bool := if d then α₀ else α₁
  let β : CRVar n → Bool := Function.update α .z d
  have hMatFalse : (completionQBF n).matrix.eval β = false := by
    refine mresR_line_sound (completionQBF_wellFormed n) hproof q hq α β ?_ ?_ ?_
    · cases hd : d
      · simpa [α, hd, α₁] using hFals true
      · simpa [α, hd, α₀] using hFals false
    · intro w hw
      have hwz : w ≠ .z := completionQBF_isExistential_iff.1 hw
      simp [β, hwz]
    · intro u hu val hval
      have huz : u = .z := completionQBF_isUniversal_iff.1 hu
      subst huz
      have hαeq : R.eval ((lines[q]'hq).strategy .z) α =
          R.eval ((lines[q]'hq).strategy .z) α₀ := by
        cases hd : d
        · simp only [α, hd, Bool.false_eq_true, ↓reduceIte]; exact hEqStrat.symm
        · simp only [α, hd, ↓reduceIte]
      rw [hαeq] at hval
      simp [β, d, hval]
  have hMatTrue : (completionQBF n).matrix.eval β = true := by
    rw [CNF.eval_eq_true_iff]
    intro cl hcl
    rcases mem_completionQBF_matrix_iff.1 hcl with ⟨r, c, rfl⟩ | ⟨r, c, rfl⟩ | rfl | rfl
    · -- `A_{r c} = [x_{r c}, z, a_r]`
      rw [Clause.eval_eq_true_iff]
      by_cases hrr : r = r₀
      · subst r
        by_cases hcc : c = c₀
        · subst c
          cases hd : d
          · refine ⟨(.x r₀ c₀, true), mem_crClauseA_x r₀ c₀, ?_⟩
            simp [β, α, α₁, hd]
          · refine ⟨(.z, true), mem_crClauseA_z r₀ c₀, ?_⟩
            simp [β, hd]
        · refine ⟨(.x r₀ c, true), mem_crClauseA_x r₀ c, ?_⟩
          have hne : CRVar.x r₀ c ≠ CRVar.x r₀ c₀ := fun h ↦ hcc (by cases h; rfl)
          cases hd : d <;> simp [β, α, α₀, α₁, base, hd, hne]
      · refine ⟨(.a r, true), mem_crClauseA_a r c, ?_⟩
        cases hd : d <;> simp [β, α, α₀, α₁, base, hd, hrr]
    · -- `B_{r c} = [¬x_{r c}, ¬z, b_c]`
      rw [Clause.eval_eq_true_iff]
      by_cases hcc : c = c₀
      · subst c
        by_cases hrr : r = r₀
        · subst r
          cases hd : d
          · refine ⟨(.z, false), mem_crClauseB_z r₀ c₀, ?_⟩
            simp [β, hd]
          · refine ⟨(.x r₀ c₀, false), mem_crClauseB_x r₀ c₀, ?_⟩
            simp [β, α, α₀, hd]
        · refine ⟨(.x r c₀, false), mem_crClauseB_x r c₀, ?_⟩
          have hne : CRVar.x r c₀ ≠ CRVar.x r₀ c₀ := fun h ↦ hrr (by cases h; rfl)
          cases hd : d <;> simp [β, α, α₀, α₁, base, hd, hne, hrr]
      · refine ⟨(.b c, true), mem_crClauseB_b r c, ?_⟩
        cases hd : d <;> simp [β, α, α₀, α₁, base, hd, hcc]
    · -- `L_A`: satisfied by `(a_{r₀}, false)`
      rw [Clause.eval_eq_true_iff]
      refine ⟨(.a r₀, false), List.mem_map.2 ⟨r₀, List.mem_finRange _, rfl⟩, ?_⟩
      cases hd : d <;> simp [β, α, α₀, α₁, base, hd]
    · -- `L_B`: satisfied by `(b_{c₀}, false)`
      rw [Clause.eval_eq_true_iff]
      refine ⟨(.b c₀, false), List.mem_map.2 ⟨c₀, List.mem_finRange _, rfl⟩, ?_⟩
      cases hd : d <;> simp [β, α, α₀, α₁, base, hd]
  rw [hMatFalse] at hMatTrue
  cases hMatTrue

/-- **Claim 8 (`samplepaper.tex:1016-1060`)**: At a border step `i ∈ S`
resolving `p` and `q` on `a_{i₀}` in an `(A ∪ B)`-regular `MRes-R` derivation of `CR_n` (`n ≥ 2`),
either every row `r ≠ i₀` has a variable in `C_q` or every column `c` has a variable in `C_q`. -/
theorem claim_8 (hn : 2 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines)
    (hreg : IsRegularOn (crABSet n) lines)
    {i p q : ℕ} {i₀ : Fin n} (hi : i < lines.length) (hnoI : HasNoAB (lines[i]'hi).clause)
    (hstep : (lines[i]'hi).step = .resStep p q (.a i₀)) :
    ∃ (hq : q < i),
      (∀ r : Fin n, r ≠ i₀ → ∃ j : Fin n, CRVar.x r j ∈
        clauseVarsFinset (lines[q]'(Nat.lt_trans hq hi)).clause) ∨
      (∀ c : Fin n, ∃ r : Fin n, CRVar.x r c ∈
        clauseVarsFinset (lines[q]'(Nat.lt_trans hq hi)).clause) := by
  obtain ⟨hq, hIndep⟩ := claim_7 hn hproof hreg hi hnoI hstep
  refine ⟨hq, ?_⟩
  by_contra hNeg
  push Not at hNeg
  obtain ⟨⟨r₀, hr₀ne, hRow⟩, ⟨c₀, hCol⟩⟩ := hNeg
  have hv := hproof i hi
  rw [mresRLineValid_resStep_iff hstep] at hv
  have hCeq := hv.2.2.2.2.2.2.2.1
  refine cr_empty_row_col_absurd hproof (Nat.lt_trans hq hi) hRow hCol ?_ ?_
  · intro l hl hlAB
    by_cases hEq : l = (.a i₀, false)
    · exact Or.inl ⟨i₀, hr₀ne.symm, hEq⟩
    · exact absurd (hnoI l (hCeq ▸ Clause.mem_resolvent.2 (Or.inr ⟨hl, hEq⟩)) hlAB) id
  · intro α
    apply hIndep
    intro j
    have hne : CRVar.x i₀ j ≠ CRVar.x r₀ c₀ := fun h ↦ hr₀ne (by cases h; rfl)
    simp [hne]

/-- Symmetric counterpart of Claim 8 for a border step resolving on `b_{j₀}`. -/
theorem claim_8_b (hn : 2 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines)
    (hreg : IsRegularOn (crABSet n) lines)
    {i p q : ℕ} {j₀ : Fin n} (hi : i < lines.length) (hnoI : HasNoAB (lines[i]'hi).clause)
    (hstep : (lines[i]'hi).step = .resStep p q (.b j₀)) :
    ∃ (hq : q < i),
      (∀ r : Fin n, ∃ j : Fin n, CRVar.x r j ∈
        clauseVarsFinset (lines[q]'(Nat.lt_trans hq hi)).clause) ∨
      (∀ c : Fin n, c ≠ j₀ → ∃ r : Fin n, CRVar.x r c ∈
        clauseVarsFinset (lines[q]'(Nat.lt_trans hq hi)).clause) := by
  obtain ⟨hq, hIndep⟩ := claim_7_b hn hproof hreg hi hnoI hstep
  refine ⟨hq, ?_⟩
  by_contra hNeg
  push Not at hNeg
  obtain ⟨⟨r₀, hRow⟩, ⟨c₀, hc₀ne, hCol⟩⟩ := hNeg
  have hv := hproof i hi
  rw [mresRLineValid_resStep_iff hstep] at hv
  have hCeq := hv.2.2.2.2.2.2.2.1
  refine cr_empty_row_col_absurd hproof (Nat.lt_trans hq hi) hRow hCol ?_ ?_
  · intro l hl hlAB
    by_cases hEq : l = (.b j₀, false)
    · exact Or.inr ⟨j₀, hc₀ne.symm, hEq⟩
    · exact absurd (hnoI l (hCeq ▸ Clause.mem_resolvent.2 (Or.inr ⟨hl, hEq⟩)) hlAB) id
  · intro α
    apply hIndep
    intro r
    have hne : CRVar.x r j₀ ≠ CRVar.x r₀ c₀ := fun h ↦ hc₀ne (by cases h; rfl)
    simp [hne]

/-- **Lemma 6 (`samplepaper.tex:969-987`)**: In any `(A ∪ B)`-regular `MRes-R`
refutation of `CR_n` (`n ≥ 2`), every border line `i ∈ S` has variable width at least `n - 1`. -/
theorem lemma_6 (hn : 2 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hproof : MResRProof (completionQBF n) R lines)
    (hreg : IsRegularOn (crABSet n) lines)
    {i : ℕ} (hiS : inS lines i) :
    ∀ hi : i < lines.length, n - 1 ≤ clauseVarWidth (lines[i]'hi).clause := by
  classical
  intro hi
  obtain ⟨hiS', _, p, q, v, hstep, hpNot, hqNot⟩ := hiS
  obtain ⟨_, hnoI⟩ := inS'_spec hiS'
  have hv := hproof i hi
  rw [mresRLineValid_resStep_iff hstep] at hv
  obtain ⟨hp, hq, hvEx, -, -, hCeq, -⟩ := hv.2.2
  have hvAB : v.isAB := by
    by_contra hnotAB
    have hnoP : HasNoAB (lines[p]'(Nat.lt_trans hp hi)).clause := fun l hl hlAB ↦
      hnoI l (hCeq ▸ Clause.mem_resolvent.2 (Or.inl ⟨hl, fun h ↦
        hnotAB (by subst h; exact hlAB)⟩)) hlAB
    exact hpNot ⟨hiS'.1, hiS'.2.prepend (Nat.lt_trans hp hi) hnoP ⟨hi, p, q, v, hstep, Or.inl rfl⟩⟩
  have hXtoI : ∀ r c : Fin n,
      CRVar.x r c ∈ clauseVarsFinset (lines[q]'(Nat.lt_trans hq hi)).clause →
      CRVar.x r c ∈ clauseVarsFinset (lines[i]'hi).clause := by
    intro r c hmem
    obtain ⟨b, hb⟩ := mem_clauseVarsFinset_iff.1 hmem
    have hne : (CRVar.x r c, b) ≠ (v, false) := fun h ↦ by
      have hvx : v = .x r c := (congrArg Prod.fst h).symm
      rw [hvx] at hvAB; cases hvAB
    exact mem_clauseVarsFinset_iff.2 ⟨b, hCeq ▸ Clause.mem_resolvent.2 (Or.inr ⟨hb, hne⟩)⟩
  cases v with
  | x _ _ => cases hvAB
  | z => cases hvAB
  | a i₀ =>
    obtain ⟨_, hcases⟩ := claim_8 hn hproof hreg hi hnoI hstep
    rcases hcases with hrows | hcols
    · let Srows : Finset (Fin n) := Finset.univ.erase i₀
      have hcardS : Srows.card = n - 1 := by
        simp [Srows, Finset.card_erase_of_mem]
      let f : Fin n → CRVar n := fun r ↦
        if hr : r ≠ i₀ then CRVar.x r (hrows r hr).choose else .z
      have hinj : Set.InjOn f Srows := by
        intro r₁ hr₁ r₂ hr₂ hEq
        have h1 : r₁ ≠ i₀ := (Finset.mem_erase.1 hr₁).1
        have h2 : r₂ ≠ i₀ := (Finset.mem_erase.1 hr₂).1
        simp only [f, dite_eq_left h1, dite_eq_left h2] at hEq
        exact (CRVar.x.inj hEq).1
      have hsub : Srows.image f ⊆ clauseVarsFinset (lines[i]'hi).clause := by
        intro w hw
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw
        have hrne : r ≠ i₀ := (Finset.mem_erase.1 hr).1
        simp only [f, dite_eq_left hrne]
        exact hXtoI r _ (hrows r hrne).choose_spec
      calc n - 1 = Srows.card := hcardS.symm
        _ = (Srows.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ clauseVarWidth (lines[i]'hi).clause := Finset.card_le_card hsub
    · let f : Fin n → CRVar n := fun c ↦ CRVar.x (hcols c).choose c
      have hinj : Set.InjOn f (Finset.univ : Finset (Fin n)) := by
        intro c₁ _ c₂ _ hEq; exact (CRVar.x.inj hEq).2
      have hsub : (Finset.univ : Finset (Fin n)).image f ⊆
          clauseVarsFinset (lines[i]'hi).clause := by
        intro w hw
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hw
        exact hXtoI _ c (hcols c).choose_spec
      calc n - 1 ≤ n := Nat.sub_le n 1
        _ = (Finset.univ : Finset (Fin n)).card := by simp
        _ = ((Finset.univ : Finset (Fin n)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ clauseVarWidth (lines[i]'hi).clause := Finset.card_le_card hsub
  | b j₀ =>
    obtain ⟨_, hcases⟩ := claim_8_b hn hproof hreg hi hnoI hstep
    rcases hcases with hrows | hcols
    · let f : Fin n → CRVar n := fun r ↦ CRVar.x r (hrows r).choose
      have hinj : Set.InjOn f (Finset.univ : Finset (Fin n)) := by
        intro r₁ _ r₂ _ hEq; exact (CRVar.x.inj hEq).1
      have hsub : (Finset.univ : Finset (Fin n)).image f ⊆
          clauseVarsFinset (lines[i]'hi).clause := by
        intro w hw
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hw
        exact hXtoI r _ (hrows r).choose_spec
      calc n - 1 ≤ n := Nat.sub_le n 1
        _ = (Finset.univ : Finset (Fin n)).card := by simp
        _ = ((Finset.univ : Finset (Fin n)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ clauseVarWidth (lines[i]'hi).clause := Finset.card_le_card hsub
    · let Scols : Finset (Fin n) := Finset.univ.erase j₀
      have hcardS : Scols.card = n - 1 := by
        simp [Scols, Finset.card_erase_of_mem]
      let f : Fin n → CRVar n := fun c ↦
        if hc : c ≠ j₀ then CRVar.x (hcols c hc).choose c else .z
      have hinj : Set.InjOn f Scols := by
        intro c₁ hc₁ c₂ hc₂ hEq
        have h1 : c₁ ≠ j₀ := (Finset.mem_erase.1 hc₁).1
        have h2 : c₂ ≠ j₀ := (Finset.mem_erase.1 hc₂).1
        simp only [f, dite_eq_left h1, dite_eq_left h2] at hEq
        exact (CRVar.x.inj hEq).2
      have hsub : Scols.image f ⊆ clauseVarsFinset (lines[i]'hi).clause := by
        intro w hw
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw
        have hcne : c ≠ j₀ := (Finset.mem_erase.1 hc).1
        simp only [f, dite_eq_left hcne]
        exact hXtoI _ c (hcols c hcne).choose_spec
      calc n - 1 = Scols.card := hcardS.symm
        _ = (Scols.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ clauseVarWidth (lines[i]'hi).clause := Finset.card_le_card hsub

/-- Lift a Boolean assignment on the `n × n` grid `X` to `CRVar n`. -/
private def liftX {n : ℕ} (α : Fin n × Fin n → Bool) : CRVar n → Bool
  | .x i j => α (i, j)
  | _ => false

/-- Counting bound: a clause over `X`-variables of width at least `k ≤ n * n` is falsified by at
most `2 ^ (n * n - k)` assignments `α : Fin n × Fin n → Bool`. -/
private theorem card_falsifying_le {c : Clause (CRVar n)} {k : ℕ}
    (hXonly : ∀ l ∈ c, ∃ i j : Fin n, l.1 = .x i j)
    (hw : k ≤ clauseVarWidth c) :
    (Finset.univ.filter fun α : Fin n × Fin n → Bool ↦ c.eval (liftX α) = false).card ≤
      2 ^ (n * n - k) := by
  classical
  let Sc : Finset (Fin n × Fin n) :=
    (c.filterMap fun l ↦ match l.1 with | .x i j => some (i, j) | _ => none).toFinset
  have hScMem : ∀ p : Fin n × Fin n, p ∈ Sc ↔ CRVar.x p.1 p.2 ∈ clauseVarsFinset c := by
    intro ⟨i, j⟩
    simp only [Sc, List.mem_toFinset, List.mem_filterMap, mem_clauseVarsFinset_iff]
    constructor
    · rintro ⟨⟨w, b⟩, hmem, hsome⟩
      cases w with
      | x i' j' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        exact ⟨b, hmem⟩
      | z => cases hsome
      | a _ => cases hsome
      | b _ => cases hsome
    · rintro ⟨b, hmem⟩
      exact ⟨(.x i j, b), hmem, rfl⟩
  have hScCard : Sc.card = clauseVarWidth c := by
    let g : Fin n × Fin n → CRVar n := fun p ↦ CRVar.x p.1 p.2
    have hinj : Set.InjOn g Sc := fun p₁ _ p₂ _ hEq ↦ by
      rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩; cases hEq; rfl
    have himg : Sc.image g = clauseVarsFinset c := by
      ext w
      simp only [Finset.mem_image, g]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact (hScMem p).1 hp
      · intro hw
        obtain ⟨b, hb⟩ := mem_clauseVarsFinset_iff.1 hw
        obtain ⟨i, j, hx⟩ := hXonly _ hb
        exact ⟨(i, j), (hScMem (i, j)).2 (hx ▸ hw), hx.symm⟩
    rw [clauseVarWidth_eq_card, ← himg, Finset.card_image_of_injOn hinj]
  let fals : Finset (Fin n × Fin n → Bool) :=
    Finset.univ.filter fun α ↦ c.eval (liftX α) = false
  let rest : (Fin n × Fin n → Bool) → ({p : Fin n × Fin n // p ∉ Sc} → Bool) :=
    fun α p ↦ α p.1
  have hinjRest : Set.InjOn rest fals := by
    intro α₁ hα₁ α₂ hα₂ hEq
    have hf₁ : c.eval (liftX α₁) = false := (Finset.mem_filter.1 hα₁).2
    have hf₂ : c.eval (liftX α₂) = false := (Finset.mem_filter.1 hα₂).2
    funext p
    by_cases hp : p ∈ Sc
    · obtain ⟨b, hb⟩ := mem_clauseVarsFinset_iff.1 ((hScMem p).1 hp)
      have h1 : α₁ p = !b := by
        have hnotT : Literal.eval (liftX α₁) (CRVar.x p.1 p.2, b) = false := by
          cases h : Literal.eval (liftX α₁) (CRVar.x p.1 p.2, b) with
          | false => rfl
          | true =>
            have ht := (Clause.eval_eq_true_iff (liftX α₁) c).2 ⟨_, hb, by
              cases b <;> simpa [Literal.eval] using h⟩
            rw [hf₁] at ht; cases ht
        cases b <;> simpa [Literal.eval, liftX] using hnotT
      have h2 : α₂ p = !b := by
        have hnotT : Literal.eval (liftX α₂) (CRVar.x p.1 p.2, b) = false := by
          cases h : Literal.eval (liftX α₂) (CRVar.x p.1 p.2, b) with
          | false => rfl
          | true =>
            have ht := (Clause.eval_eq_true_iff (liftX α₂) c).2 ⟨_, hb, by
              cases b <;> simpa [Literal.eval] using h⟩
            rw [hf₂] at ht; cases ht
        cases b <;> simpa [Literal.eval, liftX] using hnotT
      exact h1.trans h2.symm
    · exact congrFun hEq ⟨p, hp⟩
  have hcardCompl : Fintype.card {p : Fin n × Fin n // p ∉ Sc} = n * n - Sc.card := by
    have h1 := Fintype.card_subtype_compl (fun p : Fin n × Fin n ↦ p ∈ Sc)
    have h2 : Fintype.card {p : Fin n × Fin n // p ∈ Sc} = Sc.card := Fintype.card_coe Sc
    have h3 : Fintype.card (Fin n × Fin n) = n * n := by simp
    omega
  calc fals.card
      ≤ (Finset.univ : Finset ({p : Fin n × Fin n // p ∉ Sc} → Bool)).card :=
        Finset.card_le_card_of_injOn rest (fun _ _ ↦ Finset.mem_univ _) hinjRest
    _ = Fintype.card ({p : Fin n × Fin n // p ∉ Sc} → Bool) := Finset.card_univ
    _ = 2 ^ Fintype.card {p : Fin n × Fin n // p ∉ Sc} := by simp
    _ = 2 ^ (n * n - Sc.card) := by rw [hcardCompl]
    _ ≤ 2 ^ (n * n - k) := Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (hScCard ▸ hw) _)

/-- **Theorem 5 (`samplepaper.tex:949-966`)**: Every `(A ∪ B)`-regular
`MRes-R` refutation of `CR_n` (`n ≥ 1`) has at least `2 ^ (n - 1)` lines. -/
theorem theorem_lb (hn : 1 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hπ : MResRRefutation (completionQBF n) R lines)
    (hreg : IsRegularOn (crABSet n) lines) :
    2 ^ (n - 1) ≤ lines.length := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    have hpos := List.length_pos_of_ne_nil hπ.2.1
    omega
  · have hn2 : 2 ≤ n := by omega
    let Sidx : Finset (Fin lines.length) := Finset.univ.filter fun i ↦ inS lines i.1
    have hcover : (Finset.univ : Finset (Fin n × Fin n → Bool)) ⊆
        Sidx.biUnion fun i ↦
          Finset.univ.filter fun α ↦ (lines[i.1]'i.2).clause.eval (liftX α) = false := by
      intro α _
      obtain ⟨k, hk, hkS, hkF⟩ := exists_inS_eval_false hn hπ (liftX α)
      exact Finset.mem_biUnion.2 ⟨⟨k, hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkS⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hkF⟩⟩
    have hle1 : 2 ^ (n * n) ≤
        ∑ i ∈ Sidx, (Finset.univ.filter fun α : Fin n × Fin n → Bool ↦
          (lines[i.1]'i.2).clause.eval (liftX α) = false).card := by
      calc 2 ^ (n * n)
          = Fintype.card (Fin n × Fin n → Bool) := by simp
        _ = (Finset.univ : Finset (Fin n × Fin n → Bool)).card := Finset.card_univ.symm
        _ ≤ (Sidx.biUnion fun i ↦
              Finset.univ.filter fun α ↦ (lines[i.1]'i.2).clause.eval (liftX α) = false).card :=
            Finset.card_le_card hcover
        _ ≤ _ := Finset.card_biUnion_le
    have hterm : ∀ i ∈ Sidx,
        (Finset.univ.filter fun α : Fin n × Fin n → Bool ↦
          (lines[i.1]'i.2).clause.eval (liftX α) = false).card ≤ 2 ^ (n * n - (n - 1)) := by
      intro i hi
      have hiS : inS lines i.1 := (Finset.mem_filter.1 hi).2
      have hw := lemma_6 hn2 hπ.1 hreg hiS i.2
      have hno := (inS'_spec hiS.1).2
      have hex := (hπ.1 i.1 i.2).2.1
      refine card_falsifying_le ?_ hw
      intro l hl
      have hlEx := hex l hl
      have hlNo := hno l hl
      cases hv : l.1 with
      | x r c => exact ⟨r, c, rfl⟩
      | z => rw [hv] at hlEx; simp at hlEx
      | a _ => rw [hv] at hlNo; exact absurd trivial hlNo
      | b _ => rw [hv] at hlNo; exact absurd trivial hlNo
    have hle2 : 2 ^ (n * n) ≤ Sidx.card * 2 ^ (n * n - (n - 1)) := by
      calc 2 ^ (n * n)
          ≤ ∑ i ∈ Sidx, (Finset.univ.filter fun α : Fin n × Fin n → Bool ↦
              (lines[i.1]'i.2).clause.eval (liftX α) = false).card := hle1
        _ ≤ ∑ _i ∈ Sidx, 2 ^ (n * n - (n - 1)) := Finset.sum_le_sum hterm
        _ = Sidx.card * 2 ^ (n * n - (n - 1)) := by simp
    have hsub : n - 1 ≤ n * n := by
      have : 1 * n ≤ n * n := Nat.mul_le_mul_right n hn
      omega
    have hpow : 2 ^ (n - 1) * 2 ^ (n * n - (n - 1)) = 2 ^ (n * n) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hsub]
    have hScard : 2 ^ (n - 1) ≤ Sidx.card := by
      rw [← hpow] at hle2
      exact Nat.le_of_mul_le_mul_right hle2 (Nat.pow_pos (by omega))
    have hSlen : Sidx.card ≤ lines.length := by
      calc Sidx.card ≤ (Finset.univ : Finset (Fin lines.length)).card := Finset.card_filter_le _ _
        _ = lines.length := by simp
    exact le_trans hScard hSlen

/-- **Theorem 6 (`samplepaper.tex:1062-1064`)**: Every regular
`MRes-R` refutation of `CR_n` (`n ≥ 1`) has at least `2 ^ (n - 1)` lines. -/
theorem thm_reg_meresr_lower (hn : 1 ≤ n) {lines : List (MResRLine (CRVar n) R)}
    (hπ : MResRRefutation (completionQBF n) R lines)
    (hreg : IsRegular (completionQBF n) lines) :
    2 ^ (n - 1) ≤ lines.length :=
  theorem_lb hn hπ (hreg.mono fun v hv ↦ by
    cases v <;> simp_all)

end CR

end Papers.arxiv_2112_11044
