module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valdigleis S. Costa, Benjamín C. Bedregal,
   Regivan H. N. Santiago, "On Typical Hesitant Fuzzy Languages and Automata", arXiv:2102.09347,
   https://arxiv.org/abs/2102.09347. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Papers.arxiv_2102_09347.Characterization

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Crisp Typical Hesitant Fuzzy Automata and `\mathbb{H}`-Intersection Closure

Formalization of Section 4 (*Crisp Typical Hesitant Fuzzy Automata*, `main.tex:498-642`) of
*On Typical Hesitant Fuzzy Languages and Automata* (`arXiv:2102.09347`).

## Main definitions

* `Papers.arxiv_2102_09347.CNTHFA.toNTHFA`: embedding of a CNTHFA into an NTHFA on the same
  state set (`main.tex:520-523`).
* `Papers.arxiv_2102_09347.NTHFA.IsCrispTrans`,
  `Papers.arxiv_2102_09347.NTHFA.toCNTHFAWithSink`: crisp-transition predicate and the
  `+1`-state sink-state CNTHFA construction (`main.tex:534-543`).
* `Papers.arxiv_2102_09347.CDTHFA.toCNTHFA`, `Papers.arxiv_2102_09347.CNTHFA.toCDTHFA`:
  conversions between deterministic and nondeterministic crisp THFAs (`main.tex:564-594`).
* `Papers.arxiv_2102_09347.thflInter`, `Papers.arxiv_2102_09347.thflFinInter`,
  `Papers.arxiv_2102_09347.CDTHFA.inter`: `\mathbb{H}`-intersection of THFLs and product CDTHFA
  reusing `TauCeti.DFAO.prod` and `TauCeti.DFAO.mapOutput` (`main.tex:598-631`).

## Main results

* `cnthfa_to_nthfa` (`teo:LPseudoIsHregular`, `main.tex:515`): every CNTHFA has an equivalent
  NTHFA on the same state set.
* `exists_nthfa_no_cnthfa_card_add_one` (counterexample to the unguarded `+1`-state bound in
  `teo:HregularCautomaton`, `main.tex:529-531`, valid over every finite non-empty alphabet),
  together with its two sharp repairs: `nthfa_to_cnthfa_card_add_one_of_isCrispTrans` (exact
  `+1`-state bound under `IsCrispTrans`, matching `main.tex:534`) and `nthfa_to_cnthfa`
  (unrestricted equivalence for arbitrary NTHFAs).
* `mem_regularTHFL_iff_cnthfa` (`col:C-LinguagemEregular`, `main.tex:549`).
* `cdthfa_to_cnthfa` (`teo:Deter`, `main.tex:564`), `mem_regularTHFL_imp_cdthfa`
  (`teo:SemNaoDeterminismo`, `main.tex:572`), and `mem_regularTHFL_iff_cdthfa`.
* `inter_mem_regularTHFL` (`teo:inter`, `main.tex:605`) and `finInter_exists_cdthfa`
  (`col:Intersecao`, `main.tex:635`).
-/

public section

universe u v

namespace Papers.arxiv_2102_09347

open scoped THFE

/-! ### Theorem `\label{teo:LPseudoIsHregular}`: CNTHFA to NTHFA -/

/-- Convert a CNTHFA into an NTHFA on the same state set (`main.tex:520-523`). -/
noncomputable def CNTHFA.toNTHFA {α Q : Type*} (N : CNTHFA α Q) : NTHFA α Q where
  trans q a q' := by classical exact if q' ∈ N.step q a then ⊤ else ⊥
  start := N.start
  final := N.final

private theorem CNTHFA.evalTrans_toNTHFA {α Q : Type*} [Fintype Q] (N : CNTHFA α Q)
    (w : List α) (q : Q) :
    N.toNTHFA.evalTrans N.start w q =
      by classical exact if q ∈ N.eval w then ⊤ else ⊥ := by
  classical
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    rw [CNTHFA.eval_nil, Set.mem_singleton_iff]
    by_cases h : N.start = q
    · subst h; simp
    · have hne : q ≠ N.start := Ne.symm h
      simp [NTHFA.evalTrans_nil_of_ne _ h, hne]
  | append_singleton u a ih =>
    rw [NTHFA.evalTrans_append_singleton, CNTHFA.mem_eval_append_singleton]
    apply le_antisymm
    · refine Finset.sup_le fun q'' _ ↦ ?_
      rw [ih q'']
      by_cases hq'' : q'' ∈ N.eval u
      · simp only [hq'', ite_true, THFE.top_eq_one, THFE.one_infComb]
        change (if q ∈ N.step q'' a then ⊤ else ⊥) ≤ _
        by_cases hstep : q ∈ N.step q'' a
        · have hex : ∃ r ∈ N.eval u, q ∈ N.step r a := ⟨q'', hq'', hstep⟩
          simp [hstep, hex]
        · simp only [hstep, ite_false]
          exact bot_le
      · simp only [hq'', ite_false, THFE.bot_eq_zero, THFE.zero_infComb]
        exact bot_le
    · by_cases hex : ∃ r ∈ N.eval u, q ∈ N.step r a
      · rcases hex with ⟨r, hr, hstep⟩
        have hex' : ∃ p ∈ N.eval u, q ∈ N.step p a := ⟨r, hr, hstep⟩
        simp only [hex', ite_true]
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ r))
        rw [ih r]
        have htr : N.toNTHFA.trans r a q = ⊤ := by simp [CNTHFA.toNTHFA, hstep]
        simp [hr, htr]
      · simp only [hex, ite_false]
        exact bot_le

@[simp]
theorem CNTHFA.language_toNTHFA {α Q : Type*} [Fintype Q] (N : CNTHFA α Q) :
    N.toNTHFA.language = N.language := by
  classical
  funext w
  rw [NTHFA.language_eq]
  have hstart : N.toNTHFA.start = N.start := rfl
  rw [hstart]
  apply le_antisymm
  · refine Finset.sup_le fun q _ ↦ ?_
    rw [CNTHFA.evalTrans_toNTHFA N w q]
    by_cases hq : q ∈ N.eval w
    · simp only [hq, ite_true, THFE.top_eq_one, THFE.one_infComb]
      exact CNTHFA.le_language_of_mem_eval hq
    · simp only [hq, ite_false, THFE.bot_eq_zero, THFE.zero_infComb]
      exact bot_le
  · rw [CNTHFA.language_le_iff]
    intro q hq
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ q))
    rw [CNTHFA.evalTrans_toNTHFA N w q]
    have hfin : N.toNTHFA.final q = N.final q := rfl
    simp [hq, hfin]

/-- Theorem `\label{teo:LPseudoIsHregular}` (`main.tex:515-525`): every CNTHFA has an
equivalent NTHFA on the same state set. -/
theorem cnthfa_to_nthfa {α Q : Type*} [Fintype Q] (N : CNTHFA α Q) :
    ∃ M : NTHFA α Q, M.language = N.language :=
  ⟨N.toNTHFA, N.language_toNTHFA⟩

/-! ### Theorem `\label{teo:Deter}`: CDTHFA to CNTHFA -/

/-- Embed a CDTHFA as a CNTHFA with singleton transitions (`main.tex:564-570`). -/
def CDTHFA.toCNTHFA {α Q : Type*} (D : CDTHFA α Q) : CNTHFA α Q where
  step q a := {D.step q a}
  start := D.start
  final := D.output

theorem CDTHFA.eval_toCNTHFA {α Q : Type*} (D : CDTHFA α Q) (w : List α) :
    D.toCNTHFA.eval w = {D.eval w} := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [CNTHFA.eval_nil, TauCeti.DFAO.eval_nil]
    rfl
  | append_singleton u a ih =>
    ext q
    rw [CNTHFA.mem_eval_append_singleton, ih, TauCeti.DFAO.eval_append_singleton]
    simp [CDTHFA.toCNTHFA]

@[simp]
theorem CDTHFA.language_toCNTHFA {α Q : Type*} [Fintype Q] (D : CDTHFA α Q) :
    D.toCNTHFA.language = D.language := by
  funext w
  rw [CDTHFA.language_eq]
  apply le_antisymm
  · rw [CNTHFA.language_le_iff]
    intro q hq
    rw [CDTHFA.eval_toCNTHFA, Set.mem_singleton_iff] at hq
    rw [hq]
    exact le_rfl
  · have hmem : D.eval w ∈ D.toCNTHFA.eval w := by
      rw [CDTHFA.eval_toCNTHFA]
      exact Set.mem_singleton _
    exact CNTHFA.le_language_of_mem_eval hmem

/-- Theorem `\label{teo:Deter}` (`main.tex:564-570`): for every CDTHFA `D`, there exists a
CNTHFA `N` on the same state set with `f_D = f_N`. -/
theorem cdthfa_to_cnthfa {α Q : Type*} [Fintype Q] (D : CDTHFA α Q) :
    ∃ N : CNTHFA α Q, N.language = D.language :=
  ⟨D.toCNTHFA, D.language_toCNTHFA⟩

/-! ### Theorem `\label{teo:HregularCautomaton}`: Disproof of `+1`-State Claim and Sharp Repairs -/

/-- Crisp-transition restriction (`main.tex:534`): every transition value of `M` is either
`{1}` or `{0}`. -/
def NTHFA.IsCrispTrans {α Q : Type*} (M : NTHFA α Q) : Prop :=
  ∀ q a q', M.trans q a q' = ⊤ ∨ M.trans q a q' = ⊥

/-- Sink-state CNTHFA construction (`main.tex:534-543`) on `Option Q`, where `none` is the
additional sink state `q_ℵ` with final value `{0}`. -/
noncomputable def NTHFA.toCNTHFAWithSink {α Q : Type*} (M : NTHFA α Q) : CNTHFA α (Option Q) where
  start := some M.start
  final
    | none => ⊥
    | some q => M.final q
  step
    | none, _ => {none}
    | some q, a =>
      {r : Option Q |
        match r with
        | some q' => M.trans q a q' = ⊤
        | none => ∃ q' : Q, M.trans q a q' = ⊥}

private theorem NTHFA.evalTrans_toCNTHFAWithSink {α Q : Type*} [Fintype Q] (M : NTHFA α Q)
    (hM : M.IsCrispTrans) (w : List α) (q : Q) :
    M.evalTrans M.start w q =
      by classical exact if some q ∈ M.toCNTHFAWithSink.eval w then ⊤ else ⊥ := by
  classical
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    rw [CNTHFA.eval_nil, Set.mem_singleton_iff]
    have hst : M.toCNTHFAWithSink.start = some M.start := rfl
    rw [hst]
    by_cases h : M.start = q
    · subst h; simp
    · have hne : some q ≠ some M.start := fun hs ↦ h (Option.some.inj hs).symm
      simp [NTHFA.evalTrans_nil_of_ne _ h, hne]
  | append_singleton u a ih =>
    rw [NTHFA.evalTrans_append_singleton, CNTHFA.mem_eval_append_singleton]
    apply le_antisymm
    · refine Finset.sup_le fun q'' _ ↦ ?_
      rw [ih q'']
      by_cases hq'' : some q'' ∈ M.toCNTHFAWithSink.eval u
      · simp only [hq'', ite_true, THFE.top_eq_one, THFE.one_infComb]
        rcases hM q'' a q with htop | hbot
        · have hex : ∃ r ∈ M.toCNTHFAWithSink.eval u,
              some q ∈ M.toCNTHFAWithSink.step r a := ⟨some q'', hq'', htop⟩
          simp [htop, hex]
        · rw [hbot]
          exact bot_le
      · simp only [hq'', ite_false, THFE.bot_eq_zero, THFE.zero_infComb]
        exact bot_le
    · by_cases hex : ∃ r ∈ M.toCNTHFAWithSink.eval u, some q ∈ M.toCNTHFAWithSink.step r a
      · rcases hex with ⟨r, hr, hstep⟩
        cases r with
        | none =>
          simp [NTHFA.toCNTHFAWithSink] at hstep
        | some q'' =>
          have htop : M.trans q'' a q = ⊤ := hstep
          have hex' : ∃ p ∈ M.toCNTHFAWithSink.eval u,
              some q ∈ M.toCNTHFAWithSink.step p a := ⟨some q'', hr, hstep⟩
          simp only [hex', ite_true]
          refine le_trans ?_ (Finset.le_sup (Finset.mem_univ q''))
          rw [ih q'']
          simp [hr, htop]
      · simp only [hex, ite_false]
        exact bot_le

theorem NTHFA.language_toCNTHFAWithSink {α Q : Type*} [Fintype Q] (M : NTHFA α Q)
    (hM : M.IsCrispTrans) :
    M.toCNTHFAWithSink.language = M.language := by
  classical
  funext w
  rw [NTHFA.language_eq]
  apply le_antisymm
  · rw [CNTHFA.language_le_iff]
    intro r hr
    cases r with
    | none =>
      exact bot_le
    | some q =>
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ q))
      rw [NTHFA.evalTrans_toCNTHFAWithSink M hM w q]
      have hfin : M.toCNTHFAWithSink.final (some q) = M.final q := rfl
      simp only [hr, ite_true, THFE.top_eq_one, THFE.one_infComb, hfin, le_rfl]
  · refine Finset.sup_le fun q _ ↦ ?_
    rw [NTHFA.evalTrans_toCNTHFAWithSink M hM w q]
    by_cases hq : some q ∈ M.toCNTHFAWithSink.eval w
    · simp only [hq, ite_true, THFE.top_eq_one, THFE.one_infComb]
      exact CNTHFA.le_language_of_mem_eval (N := M.toCNTHFAWithSink) hq
    · simp only [hq, ite_false, THFE.bot_eq_zero, THFE.zero_infComb]
      exact bot_le

/-- Sharp repair A of Theorem `\label{teo:HregularCautomaton}` (`main.tex:529-545`):
under the crisp-transition restriction stated at `main.tex:534`, the sink-state CNTHFA has
exactly `|Q| + 1` states and computes the same THFL. -/
theorem nthfa_to_cnthfa_card_add_one_of_isCrispTrans {α : Type*} {Q : Type v} [Fintype Q]
    (M : NTHFA α Q) (hM : M.IsCrispTrans) :
    ∃ (Q' : Type v) (_ : Fintype Q') (N : CNTHFA α Q'),
      Fintype.card Q' = Fintype.card Q + 1 ∧ N.language = M.language :=
  ⟨Option Q, inferInstance, M.toCNTHFAWithSink, Fintype.card_option,
    M.language_toCNTHFAWithSink hM⟩

/-- Sharp repair B of Theorem `\label{teo:HregularCautomaton}` (`main.tex:529-545`):
for every finite-state NTHFA `M` over a finite alphabet, there exists an equivalent finite-state
CNTHFA `N` (without the invalid `+1`-state cardinality restriction). -/
theorem nthfa_to_cnthfa {α Q : Type*} [Finite α] [Fintype Q] (M : NTHFA α Q) :
    ∃ (Q' : Type) (_ : Fintype Q') (N : CNTHFA α Q'), N.language = M.language := by
  let _ : Fintype α := Fintype.ofFinite α
  have hfinState : Finite (Q → M.PoolTHFE) := by
    have _ := M.finite_poolTHFE
    infer_instance
  let _ : Fintype (Q → M.PoolTHFE) := Fintype.ofFinite _
  let e : (Q → M.PoolTHFE) ≃ Fin (Fintype.card (Q → M.PoolTHFE)) := Fintype.equivFin _
  refine ⟨Fin (Fintype.card (Q → M.PoolTHFE)), inferInstance,
    M.toCDTHFA.toCNTHFA.reindex e, ?_⟩
  rw [CNTHFA.language_reindex, CDTHFA.language_toCNTHFA, M.toCDTHFA_language]

/-! #### Disproof of the Unguarded `+1`-State Claim in Theorem `\label{teo:HregularCautomaton}` -/

private noncomputable def decDeg (n : ℕ) (hn : n ≤ 10) : unitInterval :=
  ⟨(n : ℝ) / 10, by positivity, by
    have hle : (n : ℝ) ≤ 10 := by exact_mod_cast hn
    exact (div_le_one (by norm_num)).mpr hle⟩

private theorem decDeg_le_iff {m n : ℕ} {hm : m ≤ 10} {hn : n ≤ 10} :
    decDeg m hm ≤ decDeg n hn ↔ m ≤ n := by
  change (m : ℝ) / 10 ≤ (n : ℝ) / 10 ↔ m ≤ n
  constructor
  · intro h
    have h' : (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith

private noncomputable def pairTHFE (x y : unitInterval) : THFE :=
  ⟨{x, y}, by simp⟩

private theorem mem_pairTHFE {x y z : unitInterval} :
    z ∈ pairTHFE x y ↔ z = x ∨ z = y := by
  simp [pairTHFE]

private noncomputable def counterexampleNTHFA (α : Type*) : NTHFA α (Fin 2) where
  start := 0
  final
    | 0 => ⊤
    | 1 => ⊥
  trans
    | 0, _, 0 => pairTHFE (decDeg 2 (by decide)) (decDeg 7 (by decide))
    | 0, _, 1 => THFE.singleton (decDeg 9 (by decide))
    | 1, _, 0 => pairTHFE (decDeg 5 (by decide)) (decDeg 8 (by decide))
    | 1, _, 1 => pairTHFE (decDeg 3 (by decide)) (decDeg 6 (by decide))

private theorem sup_fin2 (f : Fin 2 → THFE) : Finset.univ.sup f = f 0 ⊔ f 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun q _ ↦ ?_
    fin_cases q
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1))

private theorem counterexampleNTHFA_lang_eq_eval0 {α : Type*} (w : List α) :
    (counterexampleNTHFA α).language w = (counterexampleNTHFA α).evalTrans 0 w 0 := by
  rw [NTHFA.language_eq]
  have hstart : (counterexampleNTHFA α).start = 0 := rfl
  have hfin0 : (counterexampleNTHFA α).final 0 = ⊤ := rfl
  have hfin1 : (counterexampleNTHFA α).final 1 = ⊥ := rfl
  rw [hstart, sup_fin2, hfin0, hfin1, THFE.top_eq_one, THFE.bot_eq_zero,
    THFE.infComb_one, THFE.infComb_zero, ← THFE.bot_eq_zero, sup_bot_eq]

private theorem mem_bounds_of_sup {X Y : THFE} {lo hi : unitInterval}
    (hX : ∀ x ∈ X, x ≤ hi) (hY : ∀ y ∈ Y, lo ≤ y ∧ y ≤ hi) :
    ∀ z ∈ X ⊔ Y, lo ≤ z ∧ z ≤ hi := by
  intro z hz
  rcases THFE.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  exact ⟨le_trans (hY y hy).1 le_sup_right, sup_le (hX x hx) (hY y hy).2⟩

private theorem mem_bounds_of_infComb {X Y : THFE} {lo hi : unitInterval}
    (hX : ∀ x ∈ X, lo ≤ x) (hY : ∀ y ∈ Y, lo ≤ y ∧ y ≤ hi) :
    ∀ z ∈ X ⊗ Y, lo ≤ z ∧ z ≤ hi := by
  intro z hz
  rcases THFE.mem_infComb.mp hz with ⟨x, hx, y, hy, rfl⟩
  exact ⟨le_inf (hX x hx) (hY y hy).1, le_trans inf_le_right (hY y hy).2⟩

private theorem mem_bounds_of_infComb_left {X Y : THFE} {lo hi : unitInterval}
    (hX : ∀ x ∈ X, lo ≤ x ∧ x ≤ hi) (hY : ∀ y ∈ Y, lo ≤ y) :
    ∀ z ∈ X ⊗ Y, lo ≤ z ∧ z ≤ hi := by
  intro z hz
  rcases THFE.mem_infComb.mp hz with ⟨x, hx, y, hy, rfl⟩
  exact ⟨le_inf (hX x hx).1 (hY y hy), le_trans inf_le_left (hX x hx).2⟩

/-- Counterexample refuting the unguarded `+1`-state cardinality claim in Theorem
`\label{teo:HregularCautomaton}` (`main.tex:529-531`): over **every** non-empty alphabet `α`
(in particular every finite non-empty alphabet), there is a 2-state NTHFA `M` with no
equivalent 3-state CNTHFA `N`. -/
theorem exists_nthfa_no_cnthfa_card_add_one (α : Type*) [Nonempty α] :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (M : NTHFA α Q),
      ¬ ∃ (Q' : Type) (_ : Fintype Q') (_ : Nonempty Q') (N : CNTHFA α Q'),
        Fintype.card Q' = Fintype.card Q + 1 ∧ N.language = M.language := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨Fin 2, inferInstance, inferInstance, counterexampleNTHFA α, ?_⟩
  rintro ⟨Q', hQ', _, N, hcard, hlang⟩
  classical
  let _ := hQ'
  let M := counterexampleNTHFA α
  let d2 := decDeg 2 (by decide)
  let d3 := decDeg 3 (by decide)
  let d5 := decDeg 5 (by decide)
  let d6 := decDeg 6 (by decide)
  let d7 := decDeg 7 (by decide)
  let d8 := decDeg 8 (by decide)
  let d9 := decDeg 9 (by decide)
  -- Step 1: Membership and order bounds on the values f_M([a]), f_M([a,a]), f_M([a,a,a]).
  let X₁ := M.language [a]
  let X₂ := M.language [a, a]
  let X₃ := M.language [a, a, a]
  have hM0 : M.language [] = ⊤ := by rw [NTHFA.language_nil]; rfl
  have h10 : M.evalTrans 0 [a] 0 = pairTHFE d2 d7 := by
    rw [NTHFA.evalTrans_singleton]; rfl
  have h11 : M.evalTrans 0 [a] 1 = THFE.singleton d9 := by
    rw [NTHFA.evalTrans_singleton]; rfl
  have hX₁_eq : X₁ = pairTHFE d2 d7 := by
    dsimp only [X₁]; rw [counterexampleNTHFA_lang_eq_eval0, h10]
  have hX₁_mem : d2 ∈ X₁ := by rw [hX₁_eq, mem_pairTHFE]; exact Or.inl rfl
  have hX₁_bnd : ∀ x ∈ X₁, d2 ≤ x ∧ x ≤ d7 := by
    intro x hx
    rw [hX₁_eq, mem_pairTHFE] at hx
    rcases hx with rfl | rfl
    · exact ⟨le_rfl, decDeg_le_iff.mpr (by decide)⟩
    · exact ⟨decDeg_le_iff.mpr (by decide), le_rfl⟩
  have h20_eq : M.evalTrans 0 [a, a] 0 =
      (pairTHFE d2 d7 ⊗ pairTHFE d2 d7) ⊔ (THFE.singleton d9 ⊗ pairTHFE d5 d8) := by
    change M.evalTrans 0 ([a] ++ [a]) 0 = _
    rw [NTHFA.evalTrans_append_singleton, sup_fin2, h10, h11]
    rfl
  have h21_eq : M.evalTrans 0 [a, a] 1 =
      (pairTHFE d2 d7 ⊗ THFE.singleton d9) ⊔ (THFE.singleton d9 ⊗ pairTHFE d3 d6) := by
    change M.evalTrans 0 ([a] ++ [a]) 1 = _
    rw [NTHFA.evalTrans_append_singleton, sup_fin2, h10, h11]
    rfl
  have hX₂_eq : X₂ = pairTHFE d2 d7 ⊔ (THFE.singleton d9 ⊗ pairTHFE d5 d8) := by
    dsimp only [X₂]
    rw [counterexampleNTHFA_lang_eq_eval0, h20_eq, THFE.infComb_idem]
  have h9_58_bnd : ∀ y ∈ THFE.singleton d9 ⊗ pairTHFE d5 d8, d5 ≤ y ∧ y ≤ d8 := by
    refine mem_bounds_of_infComb ?_ ?_
    · intro x hx
      rw [THFE.mem_singleton] at hx; subst hx
      exact decDeg_le_iff.mpr (by decide)
    · intro y hy
      rw [mem_pairTHFE] at hy
      rcases hy with rfl | rfl
      · exact ⟨le_rfl, decDeg_le_iff.mpr (by decide)⟩
      · exact ⟨decDeg_le_iff.mpr (by decide), le_rfl⟩
  have hX₂_bnd : ∀ x ∈ X₂, d5 ≤ x ∧ x ≤ d8 := by
    rw [hX₂_eq]
    refine mem_bounds_of_sup ?_ h9_58_bnd
    intro x hx
    rw [mem_pairTHFE] at hx
    rcases hx with rfl | rfl <;> exact decDeg_le_iff.mpr (by decide)
  have hX₂_mem8 : d8 ∈ X₂ := by
    rw [hX₂_eq]
    have h8_rhs : d8 ∈ THFE.singleton d9 ⊗ pairTHFE d5 d8 :=
      THFE.mem_infComb.mpr ⟨d9, THFE.mem_singleton.mpr rfl, d8, mem_pairTHFE.mpr (Or.inr rfl),
        inf_eq_right.mpr (decDeg_le_iff.mpr (by decide))⟩
    have h7_lhs : d7 ∈ pairTHFE d2 d7 := mem_pairTHFE.mpr (Or.inr rfl)
    exact THFE.mem_sup.mpr ⟨d7, h7_lhs, d8, h8_rhs,
      sup_eq_right.mpr (decDeg_le_iff.mpr (by decide))⟩
  have hX₂_mem5 : d5 ∈ X₂ := by
    rw [hX₂_eq]
    have h5_rhs : d5 ∈ THFE.singleton d9 ⊗ pairTHFE d5 d8 :=
      THFE.mem_infComb.mpr ⟨d9, THFE.mem_singleton.mpr rfl, d5, mem_pairTHFE.mpr (Or.inl rfl),
        inf_eq_right.mpr (decDeg_le_iff.mpr (by decide))⟩
    have h2_lhs : d2 ∈ pairTHFE d2 d7 := mem_pairTHFE.mpr (Or.inl rfl)
    exact THFE.mem_sup.mpr ⟨d2, h2_lhs, d5, h5_rhs,
      sup_eq_right.mpr (decDeg_le_iff.mpr (by decide))⟩
  have h21_bnd : ∀ x ∈ M.evalTrans 0 [a, a] 1, d3 ≤ x ∧ x ≤ d7 := by
    rw [h21_eq]
    refine mem_bounds_of_sup ?_ ?_
    · intro x hx
      have hb := mem_bounds_of_infComb_left (lo := d2) (hi := d7) (fun u hu ↦ by
        rw [mem_pairTHFE] at hu
        rcases hu with rfl | rfl
        · exact ⟨le_rfl, decDeg_le_iff.mpr (by decide)⟩
        · exact ⟨decDeg_le_iff.mpr (by decide), le_rfl⟩)
        (fun v hv ↦ by
          rw [THFE.mem_singleton] at hv; subst hv
          exact decDeg_le_iff.mpr (by decide)) x hx
      exact hb.2
    · refine mem_bounds_of_infComb (lo := d3) (hi := d7) ?_ ?_
      · intro u hu
        rw [THFE.mem_singleton] at hu; subst hu
        exact decDeg_le_iff.mpr (by decide)
      · intro v hv
        rw [mem_pairTHFE] at hv
        rcases hv with rfl | rfl
        · exact ⟨le_rfl, decDeg_le_iff.mpr (by decide)⟩
        · exact ⟨decDeg_le_iff.mpr (by decide), decDeg_le_iff.mpr (by decide)⟩
  have h21_mem3 : d3 ∈ M.evalTrans 0 [a, a] 1 := by
    rw [h21_eq]
    have h2_lhs : d2 ∈ pairTHFE d2 d7 ⊗ THFE.singleton d9 :=
      THFE.mem_infComb.mpr ⟨d2, mem_pairTHFE.mpr (Or.inl rfl), d9, THFE.mem_singleton.mpr rfl,
        inf_eq_left.mpr (decDeg_le_iff.mpr (by decide))⟩
    have h3_rhs : d3 ∈ THFE.singleton d9 ⊗ pairTHFE d3 d6 :=
      THFE.mem_infComb.mpr ⟨d9, THFE.mem_singleton.mpr rfl, d3, mem_pairTHFE.mpr (Or.inl rfl),
        inf_eq_right.mpr (decDeg_le_iff.mpr (by decide))⟩
    exact THFE.mem_sup.mpr ⟨d2, h2_lhs, d3, h3_rhs,
      sup_eq_right.mpr (decDeg_le_iff.mpr (by decide))⟩
  have hX₃_eq : X₃ = (X₂ ⊗ pairTHFE d2 d7) ⊔ (M.evalTrans 0 [a, a] 1 ⊗ pairTHFE d5 d8) := by
    dsimp only [X₃, X₂]
    rw [counterexampleNTHFA_lang_eq_eval0, counterexampleNTHFA_lang_eq_eval0]
    change M.evalTrans 0 ([a, a] ++ [a]) 0 = _
    rw [NTHFA.evalTrans_append_singleton, sup_fin2]
    rfl
  have hX₃_bnd : ∀ x ∈ X₃, d3 ≤ x ∧ x ≤ d7 := by
    rw [hX₃_eq]
    refine mem_bounds_of_sup ?_ ?_
    · intro x hx
      exact (mem_bounds_of_infComb (lo := d2) (hi := d7)
        (fun u hu ↦ le_trans (decDeg_le_iff.mpr (by decide)) (hX₂_bnd u hu).1)
        (fun v hv ↦ by
          rw [mem_pairTHFE] at hv
          rcases hv with rfl | rfl
          · exact ⟨le_rfl, decDeg_le_iff.mpr (by decide)⟩
          · exact ⟨decDeg_le_iff.mpr (by decide), le_rfl⟩) x hx).2
    · refine mem_bounds_of_infComb_left h21_bnd ?_
      intro v hv
      rw [mem_pairTHFE] at hv
      rcases hv with rfl | rfl <;> exact decDeg_le_iff.mpr (by decide)
  have hX₃_mem3 : d3 ∈ X₃ := by
    rw [hX₃_eq]
    have h2_lhs : d2 ∈ X₂ ⊗ pairTHFE d2 d7 :=
      THFE.mem_infComb.mpr ⟨d5, hX₂_mem5, d2, mem_pairTHFE.mpr (Or.inl rfl),
        inf_eq_right.mpr (decDeg_le_iff.mpr (by decide))⟩
    have h3_rhs : d3 ∈ M.evalTrans 0 [a, a] 1 ⊗ pairTHFE d5 d8 :=
      THFE.mem_infComb.mpr ⟨d3, h21_mem3, d5, mem_pairTHFE.mpr (Or.inl rfl),
        inf_eq_left.mpr (decDeg_le_iff.mpr (by decide))⟩
    exact THFE.mem_sup.mpr ⟨d2, h2_lhs, d3, h3_rhs,
      sup_eq_right.mpr (decDeg_le_iff.mpr (by decide))⟩
  -- Step 2: Analyze the 3-state CNTHFA N.
  have hN_start : N.final N.start = ⊤ := by
    rw [← CNTHFA.language_nil, hlang, hM0]
  have hcard3 : Fintype.card Q' = 3 := by simpa using hcard
  have herase_card : (Finset.univ.erase N.start).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard3]
  rcases Finset.card_eq_two.mp herase_card with ⟨q₁, q₂, hq₁₂, herase⟩
  let A := N.final q₁
  let B := N.final q₂
  have hN_cases : ∀ w : List α,
      N.language w = ⊤ ∨ N.language w = ⊥ ∨
        N.language w = A ∨ N.language w = B ∨ N.language w = A ⊔ B := by
    intro w
    by_cases h0 : N.start ∈ N.eval w
    · left
      apply le_antisymm le_top
      rw [← hN_start]
      exact CNTHFA.le_language_of_mem_eval h0
    · by_cases h1 : q₁ ∈ N.eval w
      · by_cases h2 : q₂ ∈ N.eval w
        · right; right; right; right
          apply le_antisymm
          · rw [CNTHFA.language_le_iff]
            intro q hq
            have hne : q ≠ N.start := fun hs ↦ h0 (hs ▸ hq)
            have hmem : q ∈ ({q₁, q₂} : Finset Q') := by
              rw [← herase]
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q⟩
            rcases Finset.mem_insert.mp hmem with rfl | hmem2
            · exact le_sup_left
            · rw [Finset.mem_singleton.mp hmem2]
              exact le_sup_right
          · exact sup_le (CNTHFA.le_language_of_mem_eval h1) (CNTHFA.le_language_of_mem_eval h2)
        · right; right; left
          apply le_antisymm
          · rw [CNTHFA.language_le_iff]
            intro q hq
            have hne : q ≠ N.start := fun hs ↦ h0 (hs ▸ hq)
            have hmem : q ∈ ({q₁, q₂} : Finset Q') := by
              rw [← herase]
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q⟩
            rcases Finset.mem_insert.mp hmem with rfl | hmem2
            · exact le_rfl
            · exact absurd (Finset.mem_singleton.mp hmem2 ▸ hq) h2
          · exact CNTHFA.le_language_of_mem_eval h1
      · by_cases h2 : q₂ ∈ N.eval w
        · right; right; right; left
          apply le_antisymm
          · rw [CNTHFA.language_le_iff]
            intro q hq
            have hne : q ≠ N.start := fun hs ↦ h0 (hs ▸ hq)
            have hmem : q ∈ ({q₁, q₂} : Finset Q') := by
              rw [← herase]
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q⟩
            rcases Finset.mem_insert.mp hmem with rfl | hmem2
            · exact absurd hq h1
            · rw [Finset.mem_singleton.mp hmem2]
          · exact CNTHFA.le_language_of_mem_eval h2
        · right; left
          apply le_antisymm _ bot_le
          rw [CNTHFA.language_le_iff]
          intro q hq
          have hne : q ≠ N.start := fun hs ↦ h0 (hs ▸ hq)
          have hmem : q ∈ ({q₁, q₂} : Finset Q') := by
            rw [← herase]
            exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q⟩
          rcases Finset.mem_insert.mp hmem with rfl | hmem2
          · exact absurd hq h1
          · exact absurd (Finset.mem_singleton.mp hmem2 ▸ hq) h2
  -- Step 3: Show X₁, X₂, X₃ ∈ {A, B, A ⊔ B} and derive a contradiction from their bounds.
  have hnot_top : ∀ X : THFE, (∀ x ∈ X, x ≤ d8) → X ≠ ⊤ := by
    intro X hX htop
    have h1mem : (1 : unitInterval) ∈ X := htop ▸ THFE.mem_one.mpr rfl
    have hle : (1 : ℝ) ≤ (8 : ℝ) / 10 := hX 1 h1mem
    norm_num at hle
  have hnot_bot : ∀ X : THFE, (∀ x ∈ X, d2 ≤ x) → X ≠ ⊥ := by
    intro X hX hbot
    have h0mem : (0 : unitInterval) ∈ X := hbot ▸ THFE.mem_zero.mpr rfl
    have hle : (2 : ℝ) / 10 ≤ 0 := hX 0 h0mem
    norm_num at hle
  have hX₁_in : X₁ = A ∨ X₁ = B ∨ X₁ = A ⊔ B := by
    have hc := hN_cases [a]
    rw [hlang] at hc
    rcases hc with ht | hb | h
    · exact absurd ht (hnot_top X₁ fun x hx ↦
        le_trans (hX₁_bnd x hx).2 (decDeg_le_iff.mpr (by decide)))
    · exact absurd hb (hnot_bot X₁ fun x hx ↦ (hX₁_bnd x hx).1)
    · exact h
  have hX₂_in : X₂ = A ∨ X₂ = B ∨ X₂ = A ⊔ B := by
    have hc := hN_cases [a, a]
    rw [hlang] at hc
    rcases hc with ht | hb | h
    · exact absurd ht (hnot_top X₂ fun x hx ↦ (hX₂_bnd x hx).2)
    · exact absurd hb (hnot_bot X₂ fun x hx ↦
        le_trans (decDeg_le_iff.mpr (by decide)) (hX₂_bnd x hx).1)
    · exact h
  have hX₃_in : X₃ = A ∨ X₃ = B ∨ X₃ = A ⊔ B := by
    have hc := hN_cases [a, a, a]
    rw [hlang] at hc
    rcases hc with ht | hb | h
    · exact absurd ht (hnot_top X₃ fun x hx ↦
        le_trans (hX₃_bnd x hx).2 (decDeg_le_iff.mpr (by decide)))
    · exact absurd hb (hnot_bot X₃ fun x hx ↦
        le_trans (decDeg_le_iff.mpr (by decide)) (hX₃_bnd x hx).1)
    · exact h
  have h12 : X₁ ≠ X₂ := fun h ↦ by
    have hle : (5 : ℝ) / 10 ≤ (2 : ℝ) / 10 := (hX₂_bnd d2 (h ▸ hX₁_mem)).1
    norm_num at hle
  have h13 : X₁ ≠ X₃ := fun h ↦ by
    have hle : (3 : ℝ) / 10 ≤ (2 : ℝ) / 10 := (hX₃_bnd d2 (h ▸ hX₁_mem)).1
    norm_num at hle
  have h23 : X₂ ≠ X₃ := fun h ↦ by
    have hle : (8 : ℝ) / 10 ≤ (7 : ℝ) / 10 := (hX₃_bnd d8 (h ▸ hX₂_mem8)).2
    norm_num at hle
  have hX₁_ne_sup : X₁ ≠ X₂ ⊔ X₃ := fun h ↦ by
    have hd2 : d2 ∈ X₂ ⊔ X₃ := h ▸ hX₁_mem
    rcases THFE.mem_sup.mp hd2 with ⟨x, hx, y, _, hxy⟩
    have hle : d5 ≤ d2 := le_trans (hX₂_bnd x hx).1 (hxy ▸ le_sup_left)
    have hle' : (5 : ℝ) / 10 ≤ (2 : ℝ) / 10 := hle
    norm_num at hle'
  have hX₂_ne_sup : X₂ ≠ X₁ ⊔ X₃ := fun h ↦ by
    have hd8 : d8 ∈ X₁ ⊔ X₃ := h ▸ hX₂_mem8
    rcases THFE.mem_sup.mp hd8 with ⟨x, hx, y, hy, hxy⟩
    have hle : d8 ≤ d7 := hxy ▸ sup_le (hX₁_bnd x hx).2 (hX₃_bnd y hy).2
    have hle' : (8 : ℝ) / 10 ≤ (7 : ℝ) / 10 := hle
    norm_num at hle'
  have hX₃_ne_sup : X₃ ≠ X₁ ⊔ X₂ := fun h ↦ by
    have hd3 : d3 ∈ X₁ ⊔ X₂ := h ▸ hX₃_mem3
    rcases THFE.mem_sup.mp hd3 with ⟨_, _, y, hy, hxy⟩
    have hle : d5 ≤ d3 := le_trans (hX₂_bnd y hy).1 (hxy ▸ le_sup_right)
    have hle' : (5 : ℝ) / 10 ≤ (3 : ℝ) / 10 := hle
    norm_num at hle'
  rcases hX₁_in with h1A | h1B | h1AB
  · rcases hX₂_in with h2A | h2B | h2AB
    · exact h12 (h1A.trans h2A.symm)
    · rcases hX₃_in with h3A | h3B | h3AB
      · exact h13 (h1A.trans h3A.symm)
      · exact h23 (h2B.trans h3B.symm)
      · exact hX₃_ne_sup (by rw [h3AB, ← h1A, ← h2B])
    · rcases hX₃_in with h3A | h3B | h3AB
      · exact h13 (h1A.trans h3A.symm)
      · exact hX₂_ne_sup (by rw [h2AB, ← h1A, ← h3B])
      · exact h23 (h2AB.trans h3AB.symm)
  · rcases hX₂_in with h2A | h2B | h2AB
    · rcases hX₃_in with h3A | h3B | h3AB
      · exact h23 (h2A.trans h3A.symm)
      · exact h13 (h1B.trans h3B.symm)
      · exact hX₃_ne_sup (by rw [h3AB, ← h2A, ← h1B, sup_comm])
    · exact h12 (h1B.trans h2B.symm)
    · rcases hX₃_in with h3A | h3B | h3AB
      · exact hX₂_ne_sup (by rw [h2AB, ← h3A, ← h1B, sup_comm])
      · exact h13 (h1B.trans h3B.symm)
      · exact h23 (h2AB.trans h3AB.symm)
  · rcases hX₂_in with h2A | h2B | h2AB
    · rcases hX₃_in with h3A | h3B | h3AB
      · exact h23 (h2A.trans h3A.symm)
      · exact hX₁_ne_sup (by rw [h1AB, ← h2A, ← h3B])
      · exact h13 (h1AB.trans h3AB.symm)
    · rcases hX₃_in with h3A | h3B | h3AB
      · exact hX₁_ne_sup (by rw [h1AB, ← h3A, ← h2B, sup_comm])
      · exact h23 (h2B.trans h3B.symm)
      · exact h13 (h1AB.trans h3AB.symm)
    · exact h12 (h1AB.trans h2AB.symm)

/-! ### Corollary `\label{col:C-LinguagemEregular}` and Theorem `\label{teo:SemNaoDeterminismo}` -/

/-- Corollary `\label{col:C-LinguagemEregular}` (`main.tex:549-555`):
`f ∈ \mathbb{T}_{\mathcal{R}}` if and only if some finite-state CNTHFA computes `f`. -/
theorem mem_regularTHFL_iff_cnthfa {α : Type*} [Finite α] {f : THFL α} :
    f ∈ RegularTHFL α ↔
      ∃ (Q : Type) (_ : Fintype Q) (N : CNTHFA α Q), N.language = f := by
  constructor
  · intro hf
    rcases mem_regularTHFL.mp hf with ⟨Q, hQ, M, rfl⟩
    let _ := hQ
    exact nthfa_to_cnthfa M
  · rintro ⟨Q, hQ, N, rfl⟩
    let _ := hQ
    rw [← N.language_toNTHFA]
    exact N.toNTHFA.language_mem_regularTHFL

/-- Powerset determinization of a CNTHFA into a CDTHFA on `Set Q` (`main.tex:577-584`). -/
noncomputable def CNTHFA.toCDTHFA {α Q : Type*} [Fintype Q] (N : CNTHFA α Q) :
    CDTHFA α (Set Q) where
  start := {N.start}
  step X a := (N.toNFA ∅).stepSet X a
  output X := by classical exact (Finset.univ.filter fun q ↦ q ∈ X).sup N.final

theorem CNTHFA.eval_toCDTHFA {α Q : Type*} [Fintype Q] (N : CNTHFA α Q) (w : List α) :
    N.toCDTHFA.eval w = N.eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.DFAO.eval_nil, CNTHFA.eval_nil]
    rfl
  | append_singleton u a ih =>
    rw [TauCeti.DFAO.eval_append_singleton, CNTHFA.eval_append_singleton]
    change (N.toNFA ∅).stepSet (N.toCDTHFA.eval u) a = _
    rw [ih]

@[simp]
theorem CNTHFA.language_toCDTHFA {α Q : Type*} [Fintype Q] (N : CNTHFA α Q) :
    N.toCDTHFA.language = N.language := by
  funext w
  rw [CDTHFA.language_eq, CNTHFA.language_eq_sup]
  change (let _ := Classical.decPred (fun q : Q ↦ q ∈ N.toCDTHFA.eval w);
    (Finset.univ.filter fun q ↦ q ∈ N.toCDTHFA.eval w).sup N.final) = _
  rw [CNTHFA.eval_toCDTHFA]

/-- Theorem `\label{teo:SemNaoDeterminismo}` (`main.tex:572-594`): if
`f ∈ \mathbb{T}_{\mathcal{R}}`, then there exists a finite-state CDTHFA `D` with `f = f_D`. -/
theorem mem_regularTHFL_imp_cdthfa {α : Type*} [Finite α] {f : THFL α}
    (hf : f ∈ RegularTHFL α) :
    ∃ (Q : Type) (_ : Fintype Q) (D : CDTHFA α Q), D.language = f := by
  rcases mem_regularTHFL_iff_cnthfa.mp hf with ⟨Q, hQ, N, rfl⟩
  let _ := hQ
  let e : Set Q ≃ Fin (Fintype.card (Set Q)) := Fintype.equivFin (Set Q)
  refine ⟨Fin (Fintype.card (Set Q)), inferInstance, TauCeti.DFAO.reindex e N.toCDTHFA, ?_⟩
  rw [CDTHFA.language_reindex, CNTHFA.language_toCDTHFA]

/-- Full equivalence between `\mathbb{T}_{\mathcal{R}}` and finite-state CDTHFAs. -/
theorem mem_regularTHFL_iff_cdthfa {α : Type*} [Finite α] {f : THFL α} :
    f ∈ RegularTHFL α ↔
      ∃ (Q : Type) (_ : Fintype Q) (D : CDTHFA α Q), D.language = f := by
  constructor
  · exact mem_regularTHFL_imp_cdthfa
  · rintro ⟨Q, hQ, D, rfl⟩
    let _ := hQ
    rw [mem_regularTHFL_iff_cnthfa]
    exact ⟨Q, hQ, D.toCNTHFA, D.language_toCNTHFA⟩

/-! ### `\mathbb{H}`-Intersection Closure (`teo:inter` and `col:Intersecao`) -/

/-- Binary `\mathbb{H}`-intersection `(f₁ ⋒ f₂)(w) = f₁(w) ⊗ f₂(w)` (`main.tex:598-603`). -/
noncomputable def thflInter {α : Type*} (f₁ f₂ : THFL α) : THFL α :=
  fun w ↦ f₁ w ⊗ f₂ w

/-- Finite-family `\mathbb{H}`-intersection `\bigdoublecap_{i ∈ s} f_i` (`main.tex:636`). -/
noncomputable def thflFinInter {α ι : Type*} (s : Finset ι) (f : ι → THFL α) : THFL α :=
  fun w ↦ THFE.finInfComb s fun i ↦ f i w

theorem thflInter_eq {α : Type*} (f₁ f₂ : THFL α) (w : List α) :
    thflInter f₁ f₂ w = f₁ w ⊗ f₂ w := by
  rfl

@[simp]
theorem thflFinInter_empty {α ι : Type*} (f : ι → THFL α) :
    thflFinInter (∅ : Finset ι) f = fun _ ↦ THFE.one := by
  funext w
  simp [thflFinInter]

theorem thflFinInter_insert {α ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (f : ι → THFL α) :
    thflFinInter (insert i s) f = thflInter (f i) (thflFinInter s f) := by
  funext w
  simp [thflFinInter, thflInter, THFE.finInfComb_insert hi]

/-- Product CDTHFA computing the `\mathbb{H}`-intersection of two CDTHFAs (`main.tex:610-629`),
reusing `TauCeti.DFAO.prod` and `TauCeti.DFAO.mapOutput`. -/
noncomputable def CDTHFA.inter {α Q₁ Q₂ : Type*} (D₁ : CDTHFA α Q₁) (D₂ : CDTHFA α Q₂) :
    CDTHFA α (Q₁ × Q₂) :=
  (D₁.prod D₂).mapOutput fun p ↦ p.1 ⊗ p.2

@[simp]
theorem CDTHFA.language_inter {α Q₁ Q₂ : Type*} (D₁ : CDTHFA α Q₁) (D₂ : CDTHFA α Q₂) :
    (D₁.inter D₂).language = thflInter D₁.language D₂.language := by
  funext w
  rw [CDTHFA.language_eq, thflInter_eq, CDTHFA.language_eq, CDTHFA.language_eq]
  simp [CDTHFA.inter, TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output,
    TauCeti.DFAO.eval_prod, TauCeti.DFAO.prod_output]

/-- Theorem `\label{teo:inter}` (`main.tex:605-631`): if `f₁, f₂ ∈ \mathbb{T}_{\mathcal{R}}`
over the same finite alphabet `α`, then `f₁ ⋒ f₂ ∈ \mathbb{T}_{\mathcal{R}}`. -/
theorem inter_mem_regularTHFL {α : Type*} [Finite α] {f₁ f₂ : THFL α}
    (h₁ : f₁ ∈ RegularTHFL α) (h₂ : f₂ ∈ RegularTHFL α) :
    thflInter f₁ f₂ ∈ RegularTHFL α := by
  rcases mem_regularTHFL_imp_cdthfa h₁ with ⟨Q₁, hQ₁, D₁, rfl⟩
  rcases mem_regularTHFL_imp_cdthfa h₂ with ⟨Q₂, hQ₂, D₂, rfl⟩
  let _ := hQ₁
  let _ := hQ₂
  rw [mem_regularTHFL_iff_cdthfa]
  let e : Q₁ × Q₂ ≃ Fin (Fintype.card (Q₁ × Q₂)) := Fintype.equivFin (Q₁ × Q₂)
  refine ⟨Fin (Fintype.card (Q₁ × Q₂)), inferInstance,
    TauCeti.DFAO.reindex e (D₁.inter D₂), ?_⟩
  rw [CDTHFA.language_reindex, CDTHFA.language_inter]

/-- Corollary `\label{col:Intersecao}` (`main.tex:635-641`): for any finite family
`{f_i}_{i ∈ s}` of languages in `\mathbb{T}_{\mathcal{R}}`, there exists a finite-state
CDTHFA `D` computing their `\mathbb{H}`-intersection `\bigdoublecap_{i ∈ s} f_i`. -/
theorem finInter_exists_cdthfa {α ι : Type*} [Finite α] (s : Finset ι) {f : ι → THFL α}
    (hf : ∀ i ∈ s, f i ∈ RegularTHFL α) :
    ∃ (Q : Type) (_ : Fintype Q) (D : CDTHFA α Q), D.language = thflFinInter s f := by
  classical
  rw [← mem_regularTHFL_iff_cdthfa]
  induction s using Finset.induction_on with
  | empty =>
    rw [thflFinInter_empty, ← NTHFA.language_const α THFE.one]
    exact (NTHFA.const α THFE.one).language_mem_regularTHFL
  | insert i s hi ih =>
    rw [thflFinInter_insert hi]
    exact inter_mem_regularTHFL (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

/-- Non-degenerate 2-state crisp-transition NTHFA over `Fin 2` with non-singleton hesitant fuzzy
outputs (`{1/3, 2/3}` and `{1/2}`), jointly witnessing the standing hypotheses of the main
characterization, crisp-equivalence, and closure theorems. -/
theorem exists_nondegenerate_crisp_nthfa_witness :
    ∃ (M : NTHFA (Fin 2) (Fin 2)),
      M.IsCrispTrans ∧
      ¬ (M.language []).IsDegenerate ∧
      M.language [] ≠ M.language [1] ∧
      M.language ∈ RegularTHFL (Fin 2) := by
  let a : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let c : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let X : THFE := pairTHFE a b
  let Y : THFE := THFE.singleton c
  let M : NTHFA (Fin 2) (Fin 2) :=
    { start := 0
      final := fun q ↦ if q = 0 then X else Y
      trans := fun q ch q' ↦ if (if ch = 0 then q else 1) = q' then ⊤ else ⊥ }
  refine ⟨M, ?_, ?_, ?_, M.language_mem_regularTHFL⟩
  · intro q ch q'
    dsimp only [M]
    split_ifs <;> simp
  · rw [NTHFA.language_nil]
    have hfin0 : M.final 0 = X := rfl
    rw [hfin0]
    intro hdeg
    rcases THFE.isDegenerate_iff_exists_singleton.mp hdeg with ⟨z, hz⟩
    have ha : a = z := THFE.mem_singleton.mp (hz ▸ mem_pairTHFE.mpr (Or.inl rfl))
    have hb : b = z := THFE.mem_singleton.mp (hz ▸ mem_pairTHFE.mpr (Or.inr rfl))
    have hab : (1 / 3 : ℝ) = 2 / 3 := congrArg Subtype.val (ha.trans hb.symm)
    norm_num at hab
  · intro heq
    have h0 : M.language [] = X := by rw [NTHFA.language_nil]; rfl
    have h1 : M.language [1] = Y := by
      rw [NTHFA.language_eq, sup_fin2]
      have hs0 : M.evalTrans 0 [1] 0 = ⊥ := by
        rw [NTHFA.evalTrans_singleton]; simp [M]
      have hs1 : M.evalTrans 0 [1] 1 = ⊤ := by
        rw [NTHFA.evalTrans_singleton]; simp [M]
      have hf1 : M.final 1 = Y := by simp [M]
      change (M.evalTrans 0 [1] 0 ⊗ M.final 0) ⊔ (M.evalTrans 0 [1] 1 ⊗ M.final 1) = Y
      rw [hs0, hs1, hf1, THFE.bot_eq_zero, THFE.top_eq_one, THFE.zero_infComb, THFE.one_infComb,
        ← THFE.bot_eq_zero, bot_sup_eq]
    rw [h0, h1] at heq
    have ha : a ∈ Y := heq ▸ mem_pairTHFE.mpr (Or.inl rfl)
    have hac : (1 / 3 : ℝ) = 1 / 2 := congrArg Subtype.val (THFE.mem_singleton.mp ha)
    norm_num at hac

end Papers.arxiv_2102_09347
