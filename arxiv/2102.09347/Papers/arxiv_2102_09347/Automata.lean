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

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_2102_09347.THFE
public import TauCeti.Computability.DFAO

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Countable

/-!
# Finite Automata Preliminaries and Typical Hesitant Fuzzy Automata

Formalization of Section 2.1 (Languages and Finite Automata, `main.tex:110-165`), the NTHFA
definitions of Section 2.2 (`main.tex:293-316`, `main.tex:320`), and the CNTHFA and CDTHFA
definitions of Section 4 (`main.tex:502-511`, `main.tex:557-562`) of
*On Typical Hesitant Fuzzy Languages and Automata* (`arXiv:2102.09347`).

## Main definitions

* `Papers.arxiv_2102_09347.NTHFA`: Nondeterministic Typical Hesitant Fuzzy Automaton
  (`defi:AFHT`, `main.tex:293`), with extended transition `NTHFA.evalTrans` (`eq:part2`,
  `main.tex:297-305`) and computed language `NTHFA.language` (`defi:linguagemH`, `main.tex:307`).
* `Papers.arxiv_2102_09347.RegularTHFL`: the class `\mathbb{T}_{\mathcal{R}}` of THFLs
  computed by finite-state NTHFAs (`main.tex:320`).
* `Papers.arxiv_2102_09347.CNTHFA`: Crisp Nondeterministic Typical Hesitant Fuzzy Automaton
  (`defi:AFHTC`, `main.tex:502-511`), reusing `Mathlib`'s `NFA` for crisp transitions.
* `Papers.arxiv_2102_09347.CDTHFA`: Crisp Deterministic Typical Hesitant Fuzzy Automaton
  (`defi:AFHTDC`, `main.tex:557-562`), realized directly as `TauCeti.DFAO α Q THFE`.

## Main results

* `regular_iff_dfa` (`teo:regular`), `countable_isRegular` (`rema:NumeroDeLinguagens`), and
  `regular_iff_nfa` (`teo:regular2`) bridging `Mathlib` and `Cslib` regular-language APIs.
* `NTHFA.language_nil` (`rema:ValorParaLambda`): `f_M(λ) = F(q_0)`.
* State-space reindexing invariance (`NTHFA.language_reindex`, `CNTHFA.language_reindex`,
  `CDTHFA.language_reindex`).
-/

public section

namespace Papers.arxiv_2102_09347

open scoped THFE

/-! ### Section 2.1: Languages and Finite Automata Preliminaries -/

/-- The upper cut `S_f^k = {w ∈ α* | k ⊑ f(w)}` of a THFL viewed as a formal language
(`main.tex:283`). -/
def cutLanguage {α : Type*} (f : THFL α) (k : THFE) : Language α :=
  cutTHFS f k

@[simp]
theorem mem_cutLanguage {α : Type*} {f : THFL α} {k : THFE} {w : List α} :
    w ∈ cutLanguage f k ↔ k ≤ f w := by
  exact mem_cutTHFS

/-- Theorem `\label{teo:regular}` (`main.tex:135-137`): a language over a finite alphabet is
regular (matched by a regular expression) if and only if a finite-state DFA computes it.
Bridges `Cslib.Language.IsRegular.iff_regex` and `Mathlib`'s `Language.isRegular_iff`. -/
theorem regular_iff_dfa {α : Type*} [Finite α] {L : Language α} :
    (∃ r : RegularExpression α, L = r.matches') ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : DFA α Q), A.accepts = L := by
  rw [← Cslib.Language.IsRegular.iff_regex, Language.isRegular_iff]

/-- Remark `\label{rema:NumeroDeLinguagens}` (`main.tex:139-141`): over a finite alphabet,
the set of regular languages is countable. -/
theorem countable_isRegular (α : Type*) [Finite α] :
    Set.Countable {L : Language α | L.IsRegular} := by
  have hsub :
      {L : Language α | L.IsRegular} ⊆
        ⋃ n : ℕ, Set.range (fun A : DFA α (Fin n) ↦ A.accepts) := by
    intro L hL
    rcases hL with ⟨Q, hQ, A, rfl⟩
    let _ := hQ
    let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    exact Set.mem_iUnion.mpr ⟨Fintype.card Q, A.reindex e, A.accepts_reindex e⟩
  refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
  have hfin : Finite (DFA α (Fin n)) := by
    let equiv : DFA α (Fin n) ≃ (Fin n → α → Fin n) × Fin n × Set (Fin n) :=
      { toFun := fun A ↦ (A.step, A.start, A.accept)
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact Finite.of_equiv _ equiv.symm
  exact (Set.finite_range _).countable

/-- Theorem `\label{teo:regular2}` (`main.tex:163-165`): a language is regular if and only if
a finite-state NFA with a single initial state computes it. -/
theorem regular_iff_nfa {α : Type*} {L : Language α} :
    L.IsRegular ↔
      ∃ (Q : Type) (_ : Fintype Q) (N : NFA α Q) (q₀ : Q),
        N.start = {q₀} ∧ N.accepts = L := by
  rw [Language.isRegular_iff]
  constructor
  · rintro ⟨Q, hQ, A, rfl⟩
    exact ⟨Q, hQ, A.toNFA, A.start, rfl, A.toNFA_correct⟩
  · rintro ⟨Q, hQ, N, _, _, rfl⟩
    let _ := hQ
    exact ⟨Set Q, inferInstance, N.toDFA, N.toDFA_correct⟩

/-! ### Nondeterministic Typical Hesitant Fuzzy Automata (NTHFA) -/

/-- A Nondeterministic Typical Hesitant Fuzzy Automaton (NTHFA) `M = ⟨Q, α, ψ, q₀, F⟩`
(`main.tex:293-295`). Finiteness of `Q` is supplied as `[Fintype Q]`
where needed; non-emptiness of `Q` follows from `start : Q`. -/
@[ext]
structure NTHFA (α Q : Type*) where
  /-- Hesitant fuzzy transition function `ψ : Q × α × Q → \mathbb{H}`. -/
  trans : Q → α → Q → THFE
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Hesitant fuzzy final-state assignment `F : Q → \mathbb{H}`. -/
  final : Q → THFE

namespace NTHFA

variable {α Q Q' : Type*}

/-- One-step state-vector update for an NTHFA:
`(stepVec v a)(q') = \bigsqcup_{q'' ∈ Q} (v(q'') ⊗ ψ(q'', a, q'))`. -/
noncomputable def stepVec [Fintype Q] (M : NTHFA α Q) (v : Q → THFE) (a : α) : Q → THFE :=
  fun q' ↦ Finset.univ.sup fun q'' ↦ v q'' ⊗ M.trans q'' a q'

/-- Initial unit vector at state `q`: `⊤` at `q` and `⊥` elsewhere. -/
noncomputable def initVec (q : Q) : Q → THFE :=
  fun q' ↦ by classical exact if q = q' then ⊤ else ⊥

/-- State vector after reading a word `w` from state `q` via left-to-right recursion. -/
noncomputable def evalVec [Fintype Q] (M : NTHFA α Q) (q : Q) (w : List α) : Q → THFE :=
  w.foldl M.stepVec (initVec q)

/-- Extended hesitant fuzzy transition function `\widehat{ψ}(q, w, q')` (`main.tex:297-305`). -/
noncomputable def evalTrans [Fintype Q] (M : NTHFA α Q) (q : Q) (w : List α) (q' : Q) : THFE :=
  M.evalVec q w q'

theorem stepVec_apply [Fintype Q] (M : NTHFA α Q) (v : Q → THFE) (a : α) (q' : Q) :
    M.stepVec v a q' = Finset.univ.sup fun q'' ↦ v q'' ⊗ M.trans q'' a q' := by
  rfl

theorem evalTrans_eq_evalVec [Fintype Q] (M : NTHFA α Q) (q : Q) (w : List α) (q' : Q) :
    M.evalTrans q w q' = M.evalVec q w q' := by
  rfl

@[simp]
theorem evalVec_nil [Fintype Q] (M : NTHFA α Q) (q : Q) :
    M.evalVec q [] = initVec q := by
  rfl

@[simp]
theorem evalVec_append_singleton [Fintype Q] (M : NTHFA α Q) (q : Q) (w : List α) (a : α) :
    M.evalVec q (w ++ [a]) = M.stepVec (M.evalVec q w) a := by
  simp [evalVec]

@[simp]
theorem initVec_self (q : Q) : initVec q q = ⊤ := by
  classical
  simp [initVec]

@[simp]
theorem initVec_of_ne {q q' : Q} (h : q ≠ q') : initVec q q' = ⊥ := by
  classical
  simp [initVec, h]

/-- Base case of `\widehat{ψ}` (`main.tex:300`) when `q = q'`. -/
@[simp]
theorem evalTrans_nil_self [Fintype Q] (M : NTHFA α Q) (q : Q) :
    M.evalTrans q [] q = ⊤ :=
  initVec_self q

/-- Base case of `\widehat{ψ}` (`main.tex:300`) when `q ≠ q'`. -/
@[simp]
theorem evalTrans_nil_of_ne [Fintype Q] (M : NTHFA α Q) {q q' : Q} (h : q ≠ q') :
    M.evalTrans q [] q' = ⊥ :=
  initVec_of_ne h

/-- Inductive step of `\widehat{ψ}` (`main.tex:303`):
`\widehat{ψ}(q, wa, q') = \bigsqcup_{q'' ∈ Q} (\widehat{ψ}(q, w, q'') ⊗ ψ(q'', a, q'))`. -/
theorem evalTrans_append_singleton [Fintype Q] (M : NTHFA α Q) (q : Q) (w : List α) (a : α)
    (q' : Q) :
    M.evalTrans q (w ++ [a]) q' =
      Finset.univ.sup fun q'' ↦ M.evalTrans q w q'' ⊗ M.trans q'' a q' := by
  simp [evalTrans, stepVec]

@[simp]
theorem evalTrans_singleton [Fintype Q] (M : NTHFA α Q) (q : Q) (a : α) (q' : Q) :
    M.evalTrans q [a] q' = M.trans q a q' := by
  have h := M.evalTrans_append_singleton q [] a q'
  simp only [List.nil_append] at h
  rw [h]
  apply le_antisymm
  · refine Finset.sup_le fun q'' _ ↦ ?_
    by_cases hqq : q = q''
    · subst hqq
      simp
    · rw [M.evalTrans_nil_of_ne hqq, THFE.bot_eq_zero, THFE.zero_infComb]
      exact bot_le
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ q))
    simp

/-- The THFL `f_M` computed by an NTHFA `M` (`main.tex:307-312`):
`f_M(w) = \bigsqcup_{q ∈ Q} (\widehat{ψ}(q₀, w, q) ⊗ F(q))`. -/
noncomputable def language [Fintype Q] (M : NTHFA α Q) : THFL α :=
  fun w ↦ Finset.univ.sup fun q ↦ M.evalTrans M.start w q ⊗ M.final q

/-- Evaluation equation for `NTHFA.language` (`main.tex:310`). -/
theorem language_eq [Fintype Q] (M : NTHFA α Q) (w : List α) :
    M.language w = Finset.univ.sup fun q ↦ M.evalTrans M.start w q ⊗ M.final q := by
  rfl

/-- Remark `\label{rema:ValorParaLambda}` (`main.tex:314-316`):
for every NTHFA `M`, `f_M(λ) = F(q₀)`. -/
@[simp]
theorem language_nil [Fintype Q] (M : NTHFA α Q) :
    M.language [] = M.final M.start := by
  dsimp only [language]
  apply le_antisymm
  · refine Finset.sup_le fun q _ ↦ ?_
    by_cases hq : M.start = q
    · subst hq
      simp
    · rw [M.evalTrans_nil_of_ne hq, THFE.bot_eq_zero, THFE.zero_infComb]
      exact bot_le
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ M.start))
    simp

/-- Relabel the states of an NTHFA along an equivalence `e : Q ≃ Q'`. -/
def reindex (e : Q ≃ Q') (M : NTHFA α Q) : NTHFA α Q' where
  trans q' a r' := M.trans (e.symm q') a (e.symm r')
  start := e M.start
  final q' := M.final (e.symm q')

theorem evalTrans_reindex [Fintype Q] [Fintype Q'] (e : Q ≃ Q') (M : NTHFA α Q)
    (q : Q) (w : List α) (r : Q) :
    (M.reindex e).evalTrans (e q) w (e r) = M.evalTrans q w r := by
  induction w using List.reverseRecOn generalizing r with
  | nil =>
    by_cases hqr : q = r
    · subst hqr
      simp
    · have he : e q ≠ e r := fun h ↦ hqr (e.injective h)
      rw [(M.reindex e).evalTrans_nil_of_ne he, M.evalTrans_nil_of_ne hqr]
  | append_singleton w a ih =>
    rw [(M.reindex e).evalTrans_append_singleton, M.evalTrans_append_singleton]
    apply le_antisymm
    · refine Finset.sup_le fun q'' _ ↦ ?_
      have hq'' : q'' = e (e.symm q'') := (e.apply_symm_apply q'').symm
      rw [hq'', ih (e.symm q'')]
      have htr : (M.reindex e).trans (e (e.symm q'')) a (e r) = M.trans (e.symm q'') a r := by
        simp [reindex]
      rw [htr]
      exact Finset.le_sup (f := fun s ↦ M.evalTrans q w s ⊗ M.trans s a r)
        (Finset.mem_univ (e.symm q''))
    · refine Finset.sup_le fun s _ ↦ ?_
      have htr : M.trans s a r = (M.reindex e).trans (e s) a (e r) := by
        simp [reindex]
      rw [← ih s, htr]
      exact Finset.le_sup (f := fun q'' ↦
        (M.reindex e).evalTrans (e q) w q'' ⊗ (M.reindex e).trans q'' a (e r))
        (Finset.mem_univ (e s))

@[simp]
theorem language_reindex [Fintype Q] [Fintype Q'] (e : Q ≃ Q') (M : NTHFA α Q) :
    (M.reindex e).language = M.language := by
  funext w
  dsimp only [language]
  apply le_antisymm
  · refine Finset.sup_le fun q' _ ↦ ?_
    have hq' : q' = e (e.symm q') := (e.apply_symm_apply q').symm
    have hstart : (M.reindex e).start = e M.start := rfl
    have hfin : (M.reindex e).final q' = M.final (e.symm q') := rfl
    rw [hstart, hfin, hq', evalTrans_reindex, e.symm_apply_apply]
    exact Finset.le_sup (f := fun q ↦ M.evalTrans M.start w q ⊗ M.final q)
      (Finset.mem_univ (e.symm q'))
  · refine Finset.sup_le fun q _ ↦ ?_
    have hstart : (M.reindex e).start = e M.start := rfl
    have hfin : M.final q = (M.reindex e).final (e q) := by simp [reindex]
    rw [← evalTrans_reindex e M M.start w q, ← hstart, hfin]
    exact Finset.le_sup (f := fun q' ↦
      (M.reindex e).evalTrans (M.reindex e).start w q' ⊗ (M.reindex e).final q')
      (Finset.mem_univ (e q))

end NTHFA

/-- The class `\mathbb{T}_{\mathcal{R}}` of all THFLs computed by finite-state NTHFAs
(`main.tex:320`). -/
def RegularTHFL (α : Type*) : Set (THFL α) :=
  {f : THFL α | ∃ (Q : Type) (_ : Fintype Q) (M : NTHFA α Q), M.language = f}

/-- Membership characterization of `RegularTHFL`. -/
theorem mem_regularTHFL {α : Type*} {f : THFL α} :
    f ∈ RegularTHFL α ↔ ∃ (Q : Type) (_ : Fintype Q) (M : NTHFA α Q), M.language = f :=
  Iff.rfl

/-- Any finite-state NTHFA with states in an arbitrary universe computes a language in
`RegularTHFL α`. -/
theorem NTHFA.language_mem_regularTHFL {α Q : Type*} [Fintype Q] (M : NTHFA α Q) :
    M.language ∈ RegularTHFL α := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  exact ⟨Fin (Fintype.card Q), inferInstance, M.reindex e, M.language_reindex e⟩

/-! ### Crisp Nondeterministic Typical Hesitant Fuzzy Automata (CNTHFA) -/

/-- A Crisp Nondeterministic Typical Hesitant Fuzzy Automaton (CNTHFA)
`N = ⟨Q, α, δ_N, q₀, F⟩` (`main.tex:502-504`). -/
@[ext]
structure CNTHFA (α Q : Type*) where
  /-- Nondeterministic crisp transition function `δ_N : Q × α → 2^Q`. -/
  step : Q → α → Set Q
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Hesitant fuzzy final-state assignment `F : Q → \mathbb{H}`. -/
  final : Q → THFE

namespace CNTHFA

variable {α Q Q' : Type*}

/-- Underlying `Mathlib.Computability.NFA` of a CNTHFA with a chosen accepting set `F`. -/
def toNFA (N : CNTHFA α Q) (F : Set Q) : NFA α Q where
  step := N.step
  start := {N.start}
  accept := F

/-- Extended crisp transition `\widehat{δ_N}(q₀, w) ⊆ Q` (`main.tex:150-153`, `main.tex:509`),
reusing `Mathlib`'s `NFA.eval`. -/
def eval (N : CNTHFA α Q) (w : List α) : Set Q :=
  (N.toNFA ∅).eval w

@[simp]
theorem eval_nil (N : CNTHFA α Q) : N.eval [] = {N.start} :=
  (N.toNFA ∅).eval_nil

theorem eval_append_singleton (N : CNTHFA α Q) (w : List α) (a : α) :
    N.eval (w ++ [a]) = (N.toNFA ∅).stepSet (N.eval w) a :=
  (N.toNFA ∅).eval_append_singleton w a

theorem mem_eval_append_singleton {N : CNTHFA α Q} {w : List α} {a : α} {q' : Q} :
    q' ∈ N.eval (w ++ [a]) ↔ ∃ q ∈ N.eval w, q' ∈ N.step q a := by
  rw [eval_append_singleton, NFA.mem_stepSet]
  rfl

/-- The THFL `f_N` computed by a CNTHFA `N` (`main.tex:506-511`):
`f_N(w) = \bigsqcup_{q ∈ \widehat{δ_N}(q₀, w)} F(q)` (with empty sup equal to `{0}`). -/
noncomputable def language [Fintype Q] (N : CNTHFA α Q) : THFL α :=
  fun w ↦ by
    classical
    exact (Finset.univ.filter fun q ↦ q ∈ N.eval w).sup N.final

theorem language_eq_sup [Fintype Q] (N : CNTHFA α Q) (w : List α) :
    N.language w =
      let _ := Classical.decPred (fun q : Q ↦ q ∈ N.eval w)
      (Finset.univ.filter fun q ↦ q ∈ N.eval w).sup N.final := by
  rfl

theorem le_language_of_mem_eval [Fintype Q] {N : CNTHFA α Q} {w : List α} {q : Q}
    (hq : q ∈ N.eval w) : N.final q ≤ N.language w := by
  classical
  have hmem : q ∈ Finset.univ.filter (fun r ↦ r ∈ N.eval w) := by
    simp [hq]
  change N.final q ≤ (Finset.univ.filter fun r ↦ r ∈ N.eval w).sup N.final
  exact Finset.le_sup (f := N.final) hmem

theorem language_le_iff [Fintype Q] {N : CNTHFA α Q} {w : List α} {X : THFE} :
    N.language w ≤ X ↔ ∀ q ∈ N.eval w, N.final q ≤ X := by
  classical
  change (Finset.univ.filter fun q ↦ q ∈ N.eval w).sup N.final ≤ X ↔ _
  simp [Finset.sup_le_iff]

@[simp]
theorem language_nil [Fintype Q] (N : CNTHFA α Q) :
    N.language [] = N.final N.start := by
  apply le_antisymm
  · rw [language_le_iff]
    intro q hq
    rw [eval_nil, Set.mem_singleton_iff] at hq
    rw [hq]
  · exact le_language_of_mem_eval (by simp)

/-- Relabel the states of a CNTHFA along an equivalence `e : Q ≃ Q'`. -/
def reindex (e : Q ≃ Q') (N : CNTHFA α Q) : CNTHFA α Q' where
  step q' a := e '' N.step (e.symm q') a
  start := e N.start
  final q' := N.final (e.symm q')

theorem mem_eval_reindex (e : Q ≃ Q') (N : CNTHFA α Q) (w : List α) (q' : Q') :
    q' ∈ (N.reindex e).eval w ↔ e.symm q' ∈ N.eval w := by
  induction w using List.reverseRecOn generalizing q' with
  | nil =>
    simp only [eval_nil, Set.mem_singleton_iff]
    change q' = e N.start ↔ e.symm q' = N.start
    exact e.symm_apply_eq.symm
  | append_singleton w a ih =>
    rw [mem_eval_append_singleton, mem_eval_append_singleton]
    constructor
    · rintro ⟨p', hp', hstep⟩
      rw [ih] at hp'
      rcases hstep with ⟨r, hr, hrq⟩
      have hreq : r = e.symm q' := by rw [← hrq, e.symm_apply_apply]
      exact ⟨e.symm p', hp', hreq ▸ hr⟩
    · rintro ⟨p, hp, hstep⟩
      refine ⟨e p, (ih (e p)).mpr (by simpa using hp), ?_⟩
      exact ⟨e.symm q', by simpa [reindex] using hstep, e.apply_symm_apply q'⟩

@[simp]
theorem language_reindex [Fintype Q] [Fintype Q'] (e : Q ≃ Q') (N : CNTHFA α Q) :
    (N.reindex e).language = N.language := by
  funext w
  apply le_antisymm
  · rw [language_le_iff]
    intro q' hq'
    rw [mem_eval_reindex] at hq'
    exact le_language_of_mem_eval hq'
  · rw [language_le_iff]
    intro q hq
    have hq' : e q ∈ (N.reindex e).eval w := (mem_eval_reindex e N w (e q)).mpr (by simpa using hq)
    have hfin : (N.reindex e).final (e q) = N.final q := by simp [reindex]
    rw [← hfin]
    exact le_language_of_mem_eval hq'

end CNTHFA

/-! ### Crisp Deterministic Typical Hesitant Fuzzy Automata (CDTHFA) -/

/-- A Crisp Deterministic Typical Hesitant Fuzzy Automaton (CDTHFA)
`D = ⟨Q, α, δ, q₀, F⟩` (`main.tex:557-562`), directly realized as
`TauCeti.DFAO α Q THFE`. -/
abbrev CDTHFA (α Q : Type*) := TauCeti.DFAO α Q THFE

namespace CDTHFA

variable {α Q Q' : Type*}

/-- The THFL `f_D(w) = F(\widehat{δ}(q₀, w))` computed by a CDTHFA `D` (`main.tex:560`). -/
def language (D : CDTHFA α Q) : THFL α :=
  fun w ↦ D.output (D.eval w)

theorem language_eq (D : CDTHFA α Q) (w : List α) :
    D.language w = D.output (D.eval w) := by
  rfl

@[simp]
theorem language_nil (D : CDTHFA α Q) :
    D.language [] = D.output D.start := by
  simp [language]

@[simp]
theorem language_reindex (e : Q ≃ Q') (D : CDTHFA α Q) :
    CDTHFA.language (TauCeti.DFAO.reindex e D) = D.language := by
  funext w
  simp [language, TauCeti.DFAO.eval_reindex, TauCeti.DFAO.reindex_apply_output]

end CDTHFA

end Papers.arxiv_2102_09347
