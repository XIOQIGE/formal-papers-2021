module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacques Peyrière, "Moore machines duality", arXiv:2106.13124 (v1, 2021-06-24),
https://arxiv.org/abs/2106.13124. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, examples, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Papers.arxiv_2106_13124.Duality
public import PaperLib.Combinatorics.Words.Morphic
public import Mathlib.Data.Nat.Nth

/-!
# Non-Constant-Length Substitutions, Errata Counterexamples, and Repairs

Formalization of Section 4 ("Non constant length substitutions") of Jacques Peyrière's
*Moore machines duality* (`arXiv:2106.13124v1`,
`MooreMachines.tex`, lines 434–474), with five
standard-Lean-axioms errata counterexamples and three faithful mathematical repairs:

- Padded Moore automata (`Option Q` with `none` = `ω`), `IsInsertionPadding`, `appendPad`,
  `acceptedLang`, `acceptedLangNonempty`, `path_ne_none_of_mem_acceptedLang`, and `phiWeight`.
- Five errata: `fibonacci_phiWeight_not_injective`,
  `swap_nonprolongable_phiWeight_counterexample`, `insertionPadding_psi_counterexample`,
  `maxSubLen_insertionPadding_psi_counterexample`, `erasing_output_collapse_counterexample`.
- Repair A (`acceptedLangLen`, `sliceEnum`), Repair B (`reducedLang`, `reducedWordAt`), and
  Repair C (`paddedDFAOOption`, `BidualReducedState`, `bidualSub`).

## Main declarations

- Padded automaton & weights: `IsInsertionPadding`, `appendPad`, `paddedDFAO`, `paddedDFAOOption`,
  `acceptedLang`, `acceptedLangNonempty`, `path_ne_none_of_mem_acceptedLang`, `phiWeight`,
  `phiWeight_injOn_no_trailing_zero`.
- Section 4 errata counterexamples: `fibonacci_phiWeight_not_injective`,
  `swap_nonprolongable_phiWeight_counterexample`, `insertionPadding_psi_counterexample`,
  `maxSubLen_insertionPadding_psi_counterexample`, `erasing_output_collapse_counterexample`.
- Repairs: `acceptedLangLen`, `sliceEnum`, `card_acceptedLangLen`, `leftAct_sliceEnum_eq`,
  `reducedLang`, `reducedWordAt`, `leftAct_reducedWordAt_eq`,
  `bijective_reducedWordAt_of_isProlongable`, `BidualReducedState`, `bidualReduced_card_le`,
  `bidualSub`, `iterWord_bidualSub_map_output`, `isProlongable_bidualSub`,
  `fixedPoint_bidualSub_comp_output`.

## Source correspondence

- `MooreMachines.tex` (lines 434–474, `arXiv:2106.13124v1`):
  padded Moore machine (`appendPad`, `paddedDFAO`), accepted languages `L` and `L'`
  (`acceptedLang`, `acceptedLangNonempty`, `path_ne_none_of_mem_acceptedLang`), weight `φ`
  (`phiWeight`), insertion padding remark (`IsInsertionPadding`), and corrected indexing/bidual
  constructions.

## Formalization Notes

- Lines 454–463 & 469–473 (`φ` well-order and `ψ(j) · i`): `fibonacci_phiWeight_not_injective`,
  `swap_nonprolongable_phiWeight_counterexample`, and `insertionPadding_psi_counterexample`
  refute the literal global `φ`-well-ordering and `ψ`-indexing claims (repaired via
  `leftAct_sliceEnum_eq` and `leftAct_reducedWordAt_eq`).
- Lines 448 & 465–467 (arbitrary `λ(ω)` in `Δ` and bidual alphabet):
  `erasing_output_collapse_counterexample` refutes arbitrary `λ(ω) ∈ Δ` (repaired via
  `paddedDFAOOption` over `Option Δ` with `bidualSub`).
-/

public section

namespace Papers.arxiv_2106_13124

open TauCeti

section PaddedAutomaton

variable {Q Δ : Type*}

/-- `pad` is a `q`-insertion padding of `σ` if each `pad a` has length `q` and filtering out
`none` (`ω`) yields `σ.mapLetter a`. -/
def IsInsertionPadding (σ : WordMorphism Q) (q : ℕ) (pad : Q → List (Option Q)) : Prop :=
  ∀ a : Q, (pad a).length = q ∧ (pad a).filterMap id = σ.mapLetter a

theorem isInsertionPadding_def (σ : WordMorphism Q) (q : ℕ) (pad : Q → List (Option Q)) :
    IsInsertionPadding σ q pad =
      (∀ a : Q, (pad a).length = q ∧ (pad a).filterMap id = σ.mapLetter a) := by rfl
@[simp, grind =] theorem isInsertionPadding_iff {σ : WordMorphism Q} {q : ℕ}
    {pad : Q → List (Option Q)} : IsInsertionPadding σ q pad ↔
      ∀ a : Q, (pad a).length = q ∧ (pad a).filterMap id = σ.mapLetter a := by exact Iff.rfl
theorem IsInsertionPadding.length_eq {σ : WordMorphism Q} {q : ℕ} {pad : Q → List (Option Q)}
    (h : IsInsertionPadding σ q pad) (a : Q) : (pad a).length = q := (h a).1
theorem IsInsertionPadding.filterMap_eq {σ : WordMorphism Q} {q : ℕ} {pad : Q → List (Option Q)}
    (h : IsInsertionPadding σ q pad) (a : Q) : (pad a).filterMap id = σ.mapLetter a := (h a).2

private lemma length_filterMap_le_self {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length ≤ l.length
  | [] => by simp
  | a :: t => by cases h : f a <;> simp [h, length_filterMap_le_self f t, Nat.le_succ_of_le]

theorem IsInsertionPadding.length_le {σ : WordMorphism Q} {q : ℕ} {pad : Q → List (Option Q)}
    (h : IsInsertionPadding σ q pad) (a : Q) : (σ.mapLetter a).length ≤ q := by
  rw [← h.filterMap_eq a, ← h.length_eq a]; exact length_filterMap_le_self id (pad a)

/-- Canonical right-append padding `σ(a) ω^(q - |σ(a)|)` on `Option Q`. -/
def appendPad (σ : WordMorphism Q) (q : ℕ) (a : Q) : List (Option Q) :=
  (σ.mapLetter a).map some ++ List.replicate (q - (σ.mapLetter a).length) none

theorem appendPad_def (σ : WordMorphism Q) (q : ℕ) (a : Q) : appendPad σ q a =
    (σ.mapLetter a).map some ++ List.replicate (q - (σ.mapLetter a).length) none := by rfl

/-- When `∀ a, (σ.mapLetter a).length ≤ q`, `appendPad σ q` is a `q`-insertion padding. -/
theorem isInsertionPadding_appendPad (σ : WordMorphism Q) (q : ℕ)
    (hq : ∀ a : Q, (σ.mapLetter a).length ≤ q) : IsInsertionPadding σ q (appendPad σ q) := fun a ↦
  ⟨by rw [appendPad_def, List.length_append, List.length_map, List.length_replicate]
      exact Nat.add_sub_of_le (hq a),
   by simp [appendPad_def, List.filterMap_append, List.filterMap_map]⟩

/-- Padded Moore machine on `Option Q` with sink `none` (`ω`), output `ωOut` at `none`, and
transition `(some a, j) ↦ (pad a)[j]` (`none` if out of bounds). -/
def paddedDFAO (q : ℕ) (pad : Q → List (Option Q)) (i : Q) (out : Q → Δ) (ωOut : Δ) :
    DFAO (Fin q) (Option Q) Δ where
  step s j := match s with | none => none | some a => ((pad a)[(j : ℕ)]?).getD none
  start := some i
  output s := match s with | none => ωOut | some a => out a

theorem paddedDFAO_def (q : ℕ) (pad : Q → List (Option Q)) (i : Q) (out : Q → Δ) (ωOut : Δ) :
    paddedDFAO q pad i out ωOut =
      { step := fun s j ↦ match s with | none => none | some a => ((pad a)[(j : ℕ)]?).getD none
        start := some i
        output := fun s ↦ match s with | none => ωOut | some a => out a } := by rfl
@[simp, grind =] theorem paddedDFAO_start (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (ωOut : Δ) : (paddedDFAO q pad i out ωOut).start = some i := by rfl
@[simp, grind =] theorem paddedDFAO_step_none (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (ωOut : Δ) (j : Fin q) :
    (paddedDFAO q pad i out ωOut).step none j = none := by rfl
@[simp, grind =] theorem paddedDFAO_step_some (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (ωOut : Δ) (a : Q) (j : Fin q) :
    (paddedDFAO q pad i out ωOut).step (some a) j = ((pad a)[(j : ℕ)]?).getD none := by rfl
@[simp, grind =] theorem paddedDFAO_output_none (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (ωOut : Δ) : (paddedDFAO q pad i out ωOut).output none = ωOut := by rfl
@[simp, grind =] theorem paddedDFAO_output_some (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (ωOut : Δ) (a : Q) :
    (paddedDFAO q pad i out ωOut).output (some a) = out a := by rfl

/-- Repaired padded Moore machine with output alphabet `Option Δ` (`none` at sink `ω`). -/
def paddedDFAOOption (q : ℕ) (pad : Q → List (Option Q)) (i : Q) (out : Q → Δ) :
    DFAO (Fin q) (Option Q) (Option Δ) :=
  paddedDFAO q pad i (fun a ↦ some (out a)) none

theorem paddedDFAOOption_def (q : ℕ) (pad : Q → List (Option Q)) (i : Q) (out : Q → Δ) :
    paddedDFAOOption q pad i out = paddedDFAO q pad i (fun a ↦ some (out a)) none := by rfl
@[simp, grind =] theorem paddedDFAOOption_start (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) : (paddedDFAOOption q pad i out).start = some i := by rfl
@[simp, grind =] theorem paddedDFAOOption_step_none (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (j : Fin q) : (paddedDFAOOption q pad i out).step none j = none := by rfl
@[simp, grind =] theorem paddedDFAOOption_step_some (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (a : Q) (j : Fin q) :
    (paddedDFAOOption q pad i out).step (some a) j = ((pad a)[(j : ℕ)]?).getD none := by rfl
@[simp, grind =] theorem paddedDFAOOption_output_none (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) : (paddedDFAOOption q pad i out).output none = none := by rfl
@[simp, grind =] theorem paddedDFAOOption_output_some (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (a : Q) :
    (paddedDFAOOption q pad i out).output (some a) = some (out a) := by rfl

/-- Sink state `none` is fixed under any left word action on `paddedDFAO`. -/
@[simp, grind =] theorem leftAct_paddedDFAO_none (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (ωOut : Δ) (w : FreeMonoid (Fin q)) :
    leftAct (paddedDFAO q pad i out ωOut) w none = none := by
  induction w using FreeMonoid.inductionOn with
  | one => simp | of _ => simp | mul _ _ ihu ihv => simp [ihu, ihv]

/-- Language `L = {w ∈ Σ^* | w · i ≠ ω}` accepted by a padded left automaton. -/
def acceptedLang {q : ℕ} (M : DFAO (Fin q) (Option Q) Δ) : Set (FreeMonoid (Fin q)) :=
  {w | leftAct M w M.start ≠ none}
theorem acceptedLang_def {q : ℕ} (M : DFAO (Fin q) (Option Q) Δ) :
    acceptedLang M = {w | leftAct M w M.start ≠ none} := by rfl
@[simp, grind =] theorem mem_acceptedLang_iff {q : ℕ} {M : DFAO (Fin q) (Option Q) Δ}
    {w : FreeMonoid (Fin q)} : w ∈ acceptedLang M ↔ leftAct M w M.start ≠ none := by
  exact Iff.rfl

/-- Nonempty accepted language `L' = L \ {1}`. -/
def acceptedLangNonempty {q : ℕ} (M : DFAO (Fin q) (Option Q) Δ) : Set (FreeMonoid (Fin q)) :=
  {w ∈ acceptedLang M | w ≠ 1}
theorem acceptedLangNonempty_def {q : ℕ} (M : DFAO (Fin q) (Option Q) Δ) :
    acceptedLangNonempty M = {w ∈ acceptedLang M | w ≠ 1} := by rfl
@[simp, grind =] theorem mem_acceptedLangNonempty_iff {q : ℕ} {M : DFAO (Fin q) (Option Q) Δ}
    {w : FreeMonoid (Fin q)} :
    w ∈ acceptedLangNonempty M ↔ w ∈ acceptedLang M ∧ w ≠ 1 := by exact Iff.rfl

/-- Path observation (lines 450–452): every suffix `v` of `u * v ∈ acceptedLang` is accepted. -/
theorem path_ne_none_of_mem_acceptedLang {q : ℕ} {pad : Q → List (Option Q)} {i : Q}
    {out : Q → Δ} {ωOut : Δ} {u v : FreeMonoid (Fin q)}
    (hmem : u * v ∈ acceptedLang (paddedDFAO q pad i out ωOut)) :
    v ∈ acceptedLang (paddedDFAO q pad i out ωOut) := by
  rw [mem_acceptedLang_iff] at hmem ⊢; intro hv; apply hmem
  rw [leftAct_mul, paddedDFAO_start] at *; rw [hv, leftAct_paddedDFAO_none]

/-- Base-`q` weight `φ(w) = ∑_{0 ≤ j < |w|} w_j q^j` for `w : FreeMonoid (Fin q)`. -/
def phiWeight (q : ℕ) (w : FreeMonoid (Fin q)) : ℕ :=
  ∑ j : Fin w.toList.length, (w.toList[j] : ℕ) * q ^ (j : ℕ)
theorem phiWeight_def (q : ℕ) (w : FreeMonoid (Fin q)) :
    phiWeight q w = ∑ j : Fin w.toList.length, (w.toList[j] : ℕ) * q ^ (j : ℕ) := by rfl

private def listPhiWeight (q : ℕ) : List (Fin q) → ℕ
  | [] => 0 | d :: t => (d : ℕ) + q * listPhiWeight q t

private lemma sum_eq_listPhiWeight (q : ℕ) :
    ∀ l : List (Fin q), (∑ j : Fin l.length, (l[j] : ℕ) * q ^ (j : ℕ)) = listPhiWeight q l
  | [] => by simp [listPhiWeight]
  | d :: t => by
    change (∑ j : Fin (t.length + 1), ((d :: t)[j.1]'j.isLt : ℕ) * q ^ (j : ℕ)) =
      listPhiWeight q (d :: t)
    rw [Fin.sum_univ_succ, listPhiWeight, ← sum_eq_listPhiWeight q t, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Fin.getElem_fin]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ', mul_left_comm]

private lemma phiWeight_eq_listPhiWeight (q : ℕ) (w : FreeMonoid (Fin q)) :
    phiWeight q w = listPhiWeight q w.toList := sum_eq_listPhiWeight q w.toList

private lemma listPhiWeight_append (q : ℕ) : ∀ a b : List (Fin q),
    listPhiWeight q (a ++ b) = listPhiWeight q a + q ^ a.length * listPhiWeight q b
  | [], _ => by simp [listPhiWeight]
  | d :: t, b => by
    simp only [List.cons_append, listPhiWeight, listPhiWeight_append q t b, List.length_cons,
      pow_succ']; ring

@[simp, grind =] theorem phiWeight_one (q : ℕ) : phiWeight q 1 = 0 := by
  simp [phiWeight_eq_listPhiWeight, listPhiWeight]
@[simp, grind =] theorem phiWeight_of (q : ℕ) (d : Fin q) : phiWeight q (FreeMonoid.of d) = d := by
  simp [phiWeight_eq_listPhiWeight, listPhiWeight]
@[simp, grind =] theorem phiWeight_mul (q : ℕ) (u v : FreeMonoid (Fin q)) :
    phiWeight q (u * v) = phiWeight q u + q ^ u.toList.length * phiWeight q v := by
  simp [phiWeight_eq_listPhiWeight, listPhiWeight_append]
theorem phiWeight_of_mul (q : ℕ) (d : Fin q) (v : FreeMonoid (Fin q)) :
    phiWeight q (FreeMonoid.of d * v) = (d : ℕ) + q * phiWeight q v := by
  simp [phiWeight_eq_listPhiWeight, listPhiWeight]
theorem phiWeight_mul_of (q : ℕ) (u : FreeMonoid (Fin q)) (d : Fin q) :
    phiWeight q (u * FreeMonoid.of d) = phiWeight q u + q ^ u.toList.length * (d : ℕ) := by simp

private lemma listPhiWeight_lt_pow (q : ℕ) :
    ∀ l : List (Fin q), listPhiWeight q l < q ^ l.length
  | [] => by simp [listPhiWeight]
  | d :: t => by
    simp only [listPhiWeight, List.length_cons, pow_succ']
    nlinarith [d.isLt, listPhiWeight_lt_pow q t]

theorem phiWeight_lt_pow (q : ℕ) (w : FreeMonoid (Fin q)) :
    phiWeight q w < q ^ w.toList.length := by
  rw [phiWeight_eq_listPhiWeight]; exact listPhiWeight_lt_pow q w.toList

private lemma listPhiWeight_inj_of_length_eq {q : ℕ} :
    ∀ {a b : List (Fin q)}, a.length = b.length → listPhiWeight q a = listPhiWeight q b → a = b
  | [], [], _, _ => rfl
  | d₁ :: t₁, d₂ :: t₂, hlen, hphi => by
    simp only [listPhiWeight] at hphi
    have h1 := listPhiWeight_lt_pow q t₁; have h2 := listPhiWeight_lt_pow q t₂
    have htail : listPhiWeight q t₁ = listPhiWeight q t₂ := by
      rcases lt_trichotomy (listPhiWeight q t₁) (listPhiWeight q t₂) with h | h | h
      · exfalso; nlinarith [d₁.isLt]
      · exact h
      · exfalso; nlinarith [d₂.isLt]
    rw [htail] at hphi; have hd : d₁ = d₂ := Fin.ext (Nat.add_right_cancel hphi)
    simp only [List.length_cons] at hlen; rw [hd, listPhiWeight_inj_of_length_eq (by omega) htail]

theorem phiWeight_eq_iff_of_length_eq {q : ℕ} {u v : FreeMonoid (Fin q)}
    (hlen : u.toList.length = v.toList.length) : phiWeight q u = phiWeight q v ↔ u = v :=
  ⟨fun hphi ↦ by
    rw [phiWeight_eq_listPhiWeight, phiWeight_eq_listPhiWeight] at hphi
    ext1; exact listPhiWeight_inj_of_length_eq hlen hphi, fun h ↦ by rw [h]⟩

private lemma pow_sub_one_le_phiWeight {q : ℕ} [NeZero q] {v : FreeMonoid (Fin q)}
    (hne : v.toList ≠ []) (hlast : v.toList.getLast? ≠ some (0 : Fin q)) :
    q ^ (v.toList.length - 1) ≤ phiWeight q v := by
  let m := v.toList.length - 1
  have hm : v.toList.length = m + 1 := (Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)).symm
  have hd_ne : v.toList[m]'(by omega) ≠ 0 := fun hd0 ↦ hlast (by
    rw [List.getLast?_eq_getElem?, hm, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega : m < v.toList.length), hd0])
  have hd_pos : 1 ≤ (v.toList[m]'(by omega) : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hd_ne (Fin.ext h))
  rw [phiWeight_def]
  calc q ^ m ≤ (v.toList[m]'(by omega) : ℕ) * q ^ m := Nat.le_mul_of_pos_left _ hd_pos
    _ ≤ ∑ j : Fin v.toList.length, (v.toList[j] : ℕ) * q ^ (j : ℕ) :=
        Finset.single_le_sum (f := fun j : Fin v.toList.length ↦ (v.toList[j] : ℕ) * q ^ (j : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨m, by omega⟩)

theorem phiWeight_lt_of_length_lt {q : ℕ} [NeZero q] {u v : FreeMonoid (Fin q)}
    (hlen : u.toList.length < v.toList.length) (hlast : v.toList.getLast? ≠ some (0 : Fin q)) :
    phiWeight q u < phiWeight q v := by
  have hpow : q ^ u.toList.length ≤ q ^ (v.toList.length - 1) :=
    Nat.pow_le_pow_right (NeZero.pos q) (by omega)
  have hlt := phiWeight_lt_pow q u
  have hge := pow_sub_one_le_phiWeight (List.ne_nil_of_length_pos (l := v.toList) (by omega)) hlast
  omega

theorem phiWeight_injOn_no_trailing_zero (q : ℕ) [NeZero q] :
    Set.InjOn (phiWeight q) {w : FreeMonoid (Fin q) | w.toList.getLast? ≠ some (0 : Fin q)} := by
  intro u hu v hv hphi
  rcases lt_trichotomy u.toList.length v.toList.length with hlt | heq | hgt
  · exact absurd hphi (Nat.ne_of_lt (phiWeight_lt_of_length_lt hlt hv))
  · exact (phiWeight_eq_iff_of_length_eq heq).mp hphi
  · exact absurd hphi.symm (Nat.ne_of_lt (phiWeight_lt_of_length_lt hgt hu))

end PaddedAutomaton

section Section4Errata

/-- Erratum 1 (lines 455–459): `[0]` and `[0, 0]` both lie in `acceptedLangNonempty M` for
Fibonacci with `appendPad` and equal `phiWeight 2 = 0`, refuting injectivity and ordering. -/
theorem fibonacci_phiWeight_not_injective :
    let σ := WordMorphism.fibonacci
    let M := paddedDFAO 2 (appendPad σ 2) false id false
    let w₁ : FreeMonoid (Fin 2) := FreeMonoid.of 0
    let w₂ : FreeMonoid (Fin 2) := FreeMonoid.of 0 * FreeMonoid.of 0
    w₁ ∈ acceptedLangNonempty M ∧ w₂ ∈ acceptedLangNonempty M ∧ w₁ ≠ w₂ ∧
      phiWeight 2 w₁ = 0 ∧ phiWeight 2 w₂ = 0 ∧
      ¬ Set.InjOn (phiWeight 2) (acceptedLangNonempty M) ∧
      ¬ (phiWeight 2 w₁ < phiWeight 2 w₂ ∨ w₁ = w₂ ∨ phiWeight 2 w₂ < phiWeight 2 w₁) := by
  intro σ M w₁ w₂
  have hw1 : w₁ ∈ acceptedLangNonempty M := ⟨by
    simp [M, w₁, σ, appendPad_def, WordMorphism.fibonacci_mapLetter],
    ne_of_apply_ne FreeMonoid.toList (by simp [w₁])⟩
  have hw2 : w₂ ∈ acceptedLangNonempty M := ⟨by
    simp [M, w₂, σ, appendPad_def, WordMorphism.fibonacci_mapLetter],
    ne_of_apply_ne FreeMonoid.toList (by simp [w₂])⟩
  have hne : w₁ ≠ w₂ := ne_of_apply_ne FreeMonoid.toList (by simp [w₁, w₂])
  refine ⟨hw1, hw2, hne, by simp [w₁], by simp [w₂],
    fun hinj ↦ hne (hinj hw1 hw2 (by simp [w₁, w₂])), by simp [w₁, w₂, hne]⟩

/-- Erratum 2 (lines 455–464): for non-prolongable `false ↦ [true, false]`, `true ↦ [false]`,
`[0]` and `[0, 0]` tie at `phiWeight 2 = 0` with distinct states, and no `ψ 0` matches both. -/
theorem swap_nonprolongable_phiWeight_counterexample :
    let σ : WordMorphism Bool := ⟨fun b ↦ if b then [false] else [true, false]⟩
    let M := paddedDFAO 2 (appendPad σ 2) false id false
    let w₁ : FreeMonoid (Fin 2) := FreeMonoid.of 0
    let w₂ : FreeMonoid (Fin 2) := FreeMonoid.of 0 * FreeMonoid.of 0
    w₁ ∈ acceptedLangNonempty M ∧ w₂ ∈ acceptedLangNonempty M ∧
      phiWeight 2 w₁ = 0 ∧ phiWeight 2 w₂ = 0 ∧
      leftAct M w₁ (some false) = some true ∧ leftAct M w₂ (some false) = some false ∧
      leftAct M w₁ (some false) ≠ leftAct M w₂ (some false) ∧
      ∀ ψ : ℕ → FreeMonoid (Fin 2),
        ¬ (some ((σ.iterWord false 1)[0]'(by decide)) = leftAct M (ψ 0) (some false) ∧
           some ((σ.iterWord false 2)[0]'(by decide)) = leftAct M (ψ 0) (some false)) := by
  intro σ M w₁ w₂
  have h1 : leftAct M w₁ (some false) = some true := by simp [M, w₁, σ, appendPad_def]
  have h2 : leftAct M w₂ (some false) = some false := by simp [M, w₂, σ, appendPad_def]
  refine ⟨⟨by simp [M, w₁, σ, appendPad_def], ne_of_apply_ne FreeMonoid.toList (by simp [w₁])⟩,
    ⟨by simp [M, w₂, σ, appendPad_def], ne_of_apply_ne FreeMonoid.toList (by simp [w₂])⟩,
    by simp [w₁], by simp [w₂], h1, h2, by simp [h1, h2], fun ψ hboth ↦ ?_⟩
  have h1' := hboth.1; have h2' := hboth.2
  rw [(by decide : (σ.iterWord false 1)[0]'(by decide) = true)] at h1'
  rw [(by decide : (σ.iterWord false 2)[0]'(by decide) = false)] at h2'
  exact absurd (h1'.trans h2'.symm) (by decide)

private lemma exists_bij_strictMono_of_infinite {q : ℕ} {S : Set (FreeMonoid (Fin q))}
    (hinf : S.Infinite) (hinj : Set.InjOn (phiWeight q) S) :
    ∃ ψ : ℕ → S, Function.Bijective ψ ∧ StrictMono (fun n ↦ phiWeight q (ψ n).1) := by
  let W := phiWeight q '' S; have hinfW : W.Infinite := hinf.image hinj
  have hnth : ∀ n : ℕ, Nat.nth (· ∈ W) n ∈ W := fun n ↦ Nat.nth_mem_of_infinite hinfW n
  let ψ : ℕ → S := fun n ↦ ⟨(hnth n).choose, (hnth n).choose_spec.1⟩
  have hwt : ∀ n : ℕ, phiWeight q (ψ n).1 = Nat.nth (· ∈ W) n := fun n ↦ (hnth n).choose_spec.2
  refine ⟨ψ, ⟨fun a b hab ↦ Nat.nth_injective hinfW (by
    change Nat.nth (· ∈ W) a = Nat.nth (· ∈ W) b; rw [← hwt a, ← hwt b, hab]), fun ⟨w, hw⟩ ↦ ?_⟩,
    fun a b hab ↦ by
      change phiWeight q (ψ a).1 < phiWeight q (ψ b).1
      rw [hwt a, hwt b]; exact Nat.nth_strictMono hinfW hab⟩
  obtain ⟨n, hn⟩ :=
    (Set.ext_iff.mp (Nat.range_nth_of_infinite hinfW) (phiWeight q w)).mpr ⟨w, hw, rfl⟩
  change Nat.nth (· ∈ W) n = phiWeight q w at hn
  exact ⟨n, Subtype.ext (hinj (ψ n).2 hw (by rw [hwt n, hn]))⟩

/-- Erratum 3 (lines 460–463 & 469–473): for Fibonacci (`q = 3`) with front-insertion padding,
`phiWeight 3` IS injective on `acceptedLangNonempty M`, yet every order-preserving enumeration
`ψ` has `(ψ 3).1 = [2, 1]` with `leftAct M (ψ 3).1 (some false) = some true ≠
some ((σ.iterWord false 3)[3])`. -/
theorem insertionPadding_psi_counterexample :
    let σ := WordMorphism.fibonacci
    let pad : Bool → List (Option Bool) := fun b ↦
      if b then [none, some false, none] else [none, some false, some true]
    let M := paddedDFAO 3 pad false id false
    IsInsertionPadding σ 3 pad ∧ Set.InjOn (phiWeight 3) (acceptedLangNonempty M) ∧
      (∃ ψ : ℕ → acceptedLangNonempty M,
        Function.Bijective ψ ∧ StrictMono (fun n ↦ phiWeight 3 (ψ n).1)) ∧
      (∀ ψ : ℕ → acceptedLangNonempty M,
        Function.Bijective ψ → StrictMono (fun n ↦ phiWeight 3 (ψ n).1) →
          (ψ 3).1 = FreeMonoid.of 2 * FreeMonoid.of 1 ∧ phiWeight 3 (ψ 3).1 = 5 ∧
          leftAct M (ψ 3).1 (some false) = some true ∧ 3 < (σ.iterWord false 3).length ∧
          some ((σ.iterWord false 3)[3]'(by decide)) ≠ leftAct M (ψ 3).1 (some false)) := by
  intro σ pad M
  have hpad : IsInsertionPadding σ 3 pad := fun b ↦ by
    cases b <;> simp [pad, σ, WordMorphism.fibonacci_mapLetter]
  have hno0 : ∀ w ∈ acceptedLang M, (0 : Fin 3) ∉ w.toList := fun w hw h0 ↦ by
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h0
    have hw_eq : w = FreeMonoid.ofList l₁ * (FreeMonoid.of (0 : Fin 3) * FreeMonoid.ofList l₂) := by
      ext1; simpa using hl
    have hsuf := path_ne_none_of_mem_acceptedLang (hw_eq ▸ hw)
    rw [mem_acceptedLang_iff, leftAct_of_mul] at hsuf
    exact hsuf (by cases hs : leftAct M (FreeMonoid.ofList l₂) M.start with
      | none => rfl | some b => cases b <;> simp [pad])
  have hinj : Set.InjOn (phiWeight 3) (acceptedLangNonempty M) := fun u hu v hv ↦
    phiWeight_injOn_no_trailing_zero 3 (fun hl ↦ hno0 u hu.1 (List.mem_of_getLast? hl))
      (fun hl ↦ hno0 v hv.1 (List.mem_of_getLast? hl))
  let u₀ : FreeMonoid (Fin 3) := FreeMonoid.of 1
  let u₁ : FreeMonoid (Fin 3) := FreeMonoid.of 2
  let u₂ : FreeMonoid (Fin 3) := FreeMonoid.of 1 * FreeMonoid.of 1
  let u₃ : FreeMonoid (Fin 3) := FreeMonoid.of 2 * FreeMonoid.of 1
  have hlt5 : ∀ w ∈ acceptedLangNonempty M, phiWeight 3 w < 5 →
      phiWeight 3 w = 1 ∨ phiWeight 3 w = 2 ∨ phiWeight 3 w = 4 := fun w hw hphi ↦ by
    cases hl : w.toList with
    | nil => exact absurd (by ext1; exact hl) hw.2
    | cons d₀ t => cases t with
      | nil =>
        have h0 : d₀ ≠ 0 := fun h ↦ hno0 w hw.1 (by simp [hl, h])
        have hw_eq : w = FreeMonoid.of d₀ := by ext1; simpa using hl
        fin_cases d₀ <;> simp_all
      | cons d₁ t₂ => cases t₂ with
        | nil =>
          have h0 : d₀ ≠ 0 := fun h ↦ hno0 w hw.1 (by simp [hl, h])
          have h1 : d₁ ≠ 0 := fun h ↦ hno0 w hw.1 (by simp [hl, h])
          have hw_eq : w = FreeMonoid.of d₀ * FreeMonoid.of d₁ := by ext1; simpa using hl
          have hm := hw.1
          fin_cases d₀ <;> fin_cases d₁ <;> simp_all [M, pad]
        | cons a b =>
          have hge := pow_sub_one_le_phiWeight (by simp [hl])
            (fun hg ↦ hno0 w hw.1 (List.mem_of_getLast? hg))
          have hlen : 3 ≤ w.toList.length := by simp [hl]
          have hpow : 9 ≤ 3 ^ (w.toList.length - 1) :=
            (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
          omega
  have hinf_L : (acceptedLangNonempty M).Infinite := by
    have hact : ∀ m : ℕ,
        leftAct M (FreeMonoid.ofList (List.replicate m 1)) (some false) = some false := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        have hm : FreeMonoid.ofList (List.replicate (m + 1) 1) =
            FreeMonoid.of (1 : Fin 3) * FreeMonoid.ofList (List.replicate m 1) := by
          ext1; simp [List.replicate_succ]
        rw [hm, leftAct_mul, ih]; simp [M, pad]
    let rep1 : ℕ → acceptedLangNonempty M := fun n ↦
      ⟨FreeMonoid.ofList (List.replicate (n + 1) 1), ⟨by simp [M, hact],
        ne_of_apply_ne (fun x : FreeMonoid (Fin 3) ↦ x.toList.length) (by simp)⟩⟩
    exact Set.infinite_coe_iff.mp (Infinite.of_injective rep1 fun a b hab ↦ by
      have hl := congrArg (fun x : acceptedLangNonempty M ↦ x.1.toList.length) hab
      simp only [rep1, List.length_replicate] at hl; omega)
  refine ⟨hpad, hinj, exists_bij_strictMono_of_infinite hinf_L hinj, fun ψ hbij hmono ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hbij.2 ⟨u₀,
    ⟨by simp [M, u₀, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₀])⟩⟩
  obtain ⟨k₁, hk₁⟩ := hbij.2 ⟨u₁,
    ⟨by simp [M, u₁, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₁])⟩⟩
  obtain ⟨k₂, hk₂⟩ := hbij.2 ⟨u₂,
    ⟨by simp [M, u₂, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₂])⟩⟩
  obtain ⟨k₃, hk₃⟩ := hbij.2 ⟨u₃,
    ⟨by simp [M, u₃, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₃])⟩⟩
  have hk01 : k₀ < k₁ := hmono.lt_iff_lt.mp (by rw [hk₀, hk₁]; simp [u₀, u₁])
  have hk12 : k₁ < k₂ := hmono.lt_iff_lt.mp (by rw [hk₁, hk₂]; simp [u₁, u₂])
  have hk23 : k₂ < k₃ := hmono.lt_iff_lt.mp (by rw [hk₂, hk₃]; simp [u₂, u₃])
  have hk₃_le : k₃ ≤ 3 := by
    by_contra hgt3
    have h01 := hmono (by decide : 0 < 1); have h12 := hmono (by decide : 1 < 2)
    have h23 := hmono (by decide : 2 < 3); dsimp only at h01 h12 h23
    have h3k : phiWeight 3 (ψ 3).1 < 5 := by
      have := hmono (by omega : 3 < k₃); dsimp only at this; rw [hk₃] at this; simpa [u₃] using this
    have c0 := hlt5 _ (ψ 0).2 (by omega); have c1 := hlt5 _ (ψ 1).2 (by omega)
    have c2 := hlt5 _ (ψ 2).2 (by omega); have c3 := hlt5 _ (ψ 3).2 (by omega); omega
  have hψ3 : (ψ 3).1 = u₃ := by rw [congrArg ψ (show k₃ = 3 by omega).symm, hk₃]
  have hact3 : leftAct M (ψ 3).1 (some false) = some true := by rw [hψ3]; simp [M, u₃, pad]
  refine ⟨hψ3, by rw [hψ3]; simp [u₃], hact3, by decide, ?_⟩
  rw [(by decide : (σ.iterWord false 3)[3]'(by decide) = false), hact3]; decide

/-- Erratum 3 (stronger `q = max_{a ∈ Q} |σ(a)|` witness): even when `q = max |σ(a)| = 3`
literally, `σ` is prolongable at `false`, and `phiWeight 3` is injective on
`acceptedLangNonempty M`, every `phiWeight 3`-monotone bijection `ψ : ℕ → acceptedLangNonempty M`
violates `(σ^3(false))_5 = ψ(5) · false`. -/
theorem maxSubLen_insertionPadding_psi_counterexample :
    let σ : WordMorphism Bool :=
      ⟨fun b ↦ if b then [false, true, false] else [false, true]⟩
    let pad : Bool → List (Option Bool) := fun b ↦
      if b then [some false, some true, some false] else [none, some false, some true]
    let M := paddedDFAO 3 pad false id false
    (∀ a : Bool, (σ.mapLetter a).length ≤ 3) ∧ (∃ a : Bool, (σ.mapLetter a).length = 3) ∧
      σ.IsProlongable false ∧ IsInsertionPadding σ 3 pad ∧
      Set.InjOn (phiWeight 3) (acceptedLangNonempty M) ∧
      (∀ ψ : ℕ → acceptedLangNonempty M,
        Function.Bijective ψ → StrictMono (fun n ↦ phiWeight 3 (ψ n).1) →
          (ψ 5).1 = FreeMonoid.of 1 * FreeMonoid.of 2 ∧ phiWeight 3 (ψ 5).1 = 7 ∧
          leftAct M (ψ 5).1 (some false) = some true ∧ 5 < (σ.iterWord false 3).length ∧
          some ((σ.iterWord false 3)[5]'(by decide)) ≠ leftAct M (ψ 5).1 (some false)) := by
  intro σ pad M
  have hlen_le : ∀ a : Bool, (σ.mapLetter a).length ≤ 3 := fun a ↦ by cases a <;> decide
  have hlen_eq : ∃ a : Bool, (σ.mapLetter a).length = 3 := ⟨true, by decide⟩
  have hprol_step : ∀ k : ℕ, k + 1 ≤ (σ.iterWord false k).length := fun k ↦ by
    induction k with
    | zero => decide
    | succ k ih =>
      have hexp : ∀ l : List Bool, 2 * l.length ≤ (σ.expand l).length := fun l ↦ by
        induction l with
        | nil => simp
        | cons a t iht =>
          have ha : 2 ≤ (σ.mapLetter a).length := by cases a <;> decide
          simp only [WordMorphism.expand_cons, List.length_append, List.length_cons]
          omega
      rw [WordMorphism.iterWord_succ]; have := hexp (σ.iterWord false k); omega
  have hprol : σ.IsProlongable false :=
    ⟨⟨[true], rfl⟩, fun n ↦ ⟨n, by have := hprol_step n; omega⟩⟩
  have hpad : IsInsertionPadding σ 3 pad := fun b ↦ by cases b <;> simp [pad, σ]
  have hno0 : ∀ w ∈ acceptedLang M, w.toList.getLast? ≠ some (0 : Fin 3) := fun w hw hlast ↦ by
    have hne : w.toList ≠ [] := fun hnil ↦ by simp [hnil] at hlast
    have hw_eq : w = FreeMonoid.ofList w.toList.dropLast * FreeMonoid.of (0 : Fin 3) := by
      ext1; simpa using (List.dropLast_append_getLast? (a := (0 : Fin 3))
        (Option.mem_def.mpr hlast)).symm
    have hsuf := path_ne_none_of_mem_acceptedLang (hw_eq ▸ hw)
    simp [pad] at hsuf
  have hinj : Set.InjOn (phiWeight 3) (acceptedLangNonempty M) := fun u hu v hv ↦
    phiWeight_injOn_no_trailing_zero 3 (hno0 u hu.1) (hno0 v hv.1)
  let u₀ : FreeMonoid (Fin 3) := FreeMonoid.of 1
  let u₁ : FreeMonoid (Fin 3) := FreeMonoid.of 2
  let u₂ : FreeMonoid (Fin 3) := FreeMonoid.of 1 * FreeMonoid.of 1
  let u₃ : FreeMonoid (Fin 3) := FreeMonoid.of 2 * FreeMonoid.of 1
  let u₄ : FreeMonoid (Fin 3) := FreeMonoid.of 0 * FreeMonoid.of 2
  let u₅ : FreeMonoid (Fin 3) := FreeMonoid.of 1 * FreeMonoid.of 2
  have hlt7 : ∀ w ∈ acceptedLangNonempty M, phiWeight 3 w < 7 →
      phiWeight 3 w = 1 ∨ phiWeight 3 w = 2 ∨ phiWeight 3 w = 4 ∨
        phiWeight 3 w = 5 ∨ phiWeight 3 w = 6 := fun w hw hphi ↦ by
    cases hl : w.toList with
    | nil => exact absurd (by ext1; exact hl) hw.2
    | cons d₀ t => cases t with
      | nil =>
        have h0 : d₀ ≠ 0 := fun h ↦ hno0 w hw.1 (by simp [hl, h])
        have hw_eq : w = FreeMonoid.of d₀ := by ext1; simpa using hl
        fin_cases d₀ <;> simp_all
      | cons d₁ t₂ => cases t₂ with
        | nil =>
          have h1 : d₁ ≠ 0 := fun h ↦ hno0 w hw.1 (by simp [hl, h])
          have hw_eq : w = FreeMonoid.of d₀ * FreeMonoid.of d₁ := by ext1; simpa using hl
          have hm := hw.1
          fin_cases d₀ <;> fin_cases d₁ <;> simp_all [M, pad]
        | cons a b =>
          have hge := pow_sub_one_le_phiWeight (by simp [hl]) (hno0 w hw.1)
          have hlen : 3 ≤ w.toList.length := by simp [hl]
          have hpow : 9 ≤ 3 ^ (w.toList.length - 1) :=
            (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
          omega
  refine ⟨hlen_le, hlen_eq, hprol, hpad, hinj, fun ψ hbij hmono ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hbij.2 ⟨u₀,
    ⟨by simp [M, u₀, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₀])⟩⟩
  obtain ⟨k₁, hk₁⟩ := hbij.2 ⟨u₁,
    ⟨by simp [M, u₁, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₁])⟩⟩
  obtain ⟨k₂, hk₂⟩ := hbij.2 ⟨u₂,
    ⟨by simp [M, u₂, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₂])⟩⟩
  obtain ⟨k₃, hk₃⟩ := hbij.2 ⟨u₃,
    ⟨by simp [M, u₃, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₃])⟩⟩
  obtain ⟨k₄, hk₄⟩ := hbij.2 ⟨u₄,
    ⟨by simp [M, u₄, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₄])⟩⟩
  obtain ⟨k₅, hk₅⟩ := hbij.2 ⟨u₅,
    ⟨by simp [M, u₅, pad], ne_of_apply_ne FreeMonoid.toList (by simp [u₅])⟩⟩
  have hk01 : k₀ < k₁ := hmono.lt_iff_lt.mp (by rw [hk₀, hk₁]; simp [u₀, u₁])
  have hk12 : k₁ < k₂ := hmono.lt_iff_lt.mp (by rw [hk₁, hk₂]; simp [u₁, u₂])
  have hk23 : k₂ < k₃ := hmono.lt_iff_lt.mp (by rw [hk₂, hk₃]; simp [u₂, u₃])
  have hk34 : k₃ < k₄ := hmono.lt_iff_lt.mp (by rw [hk₃, hk₄]; simp [u₃, u₄])
  have hk45 : k₄ < k₅ := hmono.lt_iff_lt.mp (by rw [hk₄, hk₅]; simp [u₄, u₅])
  have hk₅_le : k₅ ≤ 5 := by
    by_contra hgt5
    have h01 := hmono (by decide : 0 < 1); have h12 := hmono (by decide : 1 < 2)
    have h23 := hmono (by decide : 2 < 3); have h34 := hmono (by decide : 3 < 4)
    have h45 := hmono (by decide : 4 < 5); dsimp only at h01 h12 h23 h34 h45
    have h5k : phiWeight 3 (ψ 5).1 < 7 := by
      have := hmono (by omega : 5 < k₅); dsimp only at this; rw [hk₅] at this; simpa [u₅] using this
    have c0 := hlt7 _ (ψ 0).2 (by omega); have c1 := hlt7 _ (ψ 1).2 (by omega)
    have c2 := hlt7 _ (ψ 2).2 (by omega); have c3 := hlt7 _ (ψ 3).2 (by omega)
    have c4 := hlt7 _ (ψ 4).2 (by omega); have c5 := hlt7 _ (ψ 5).2 (by omega); omega
  have hψ5 : (ψ 5).1 = u₅ := by rw [congrArg ψ (show k₅ = 5 by omega).symm, hk₅]
  have hact5 : leftAct M (ψ 5).1 (some false) = some true := by rw [hψ5]; simp [M, u₅, pad]
  refine ⟨hψ5, by rw [hψ5]; simp [u₅], hact5, by decide, ?_⟩
  rw [(by decide : (σ.iterWord false 3)[5]'(by decide) = false), hact5]; decide

/-- Erratum 4 (lines 447–449 & 465–467): choosing `λ(ω) = 1 = λ(1)` merges `tauMap M (some 1)`
with `tauMap M none`, breaking both 3-uniform and `tauMap M none`-deleted bidual substitutions. -/
theorem erasing_output_collapse_counterexample :
    let σ : WordMorphism (Fin 3) :=
      ⟨fun a ↦ match a with | 0 => [0, 1, 2] | 1 => [1] | 2 => [2, 0]⟩
    let M := paddedDFAO 3 (appendPad σ 3) 0 id 1
    let ψUnif : WordMorphism (BidualState M) :=
      ⟨fun g ↦ [(bidual M).step g 0, (bidual M).step g 1, (bidual M).step g 2]⟩
    σ.IsProlongable 0 ∧ IsRightReachable M ∧ tauMap M (some 1) = tauMap M none ∧
      (ψUnif.iterWord (bidual M).start 2).map (bidual M).output ≠ (σ.iterWord 0 2).map id ∧
      ∀ (ψDel : WordMorphism {g : BidualState M // g.val ≠ tauMap M none})
        (g₀ : {g : BidualState M // g.val ≠ tauMap M none}) (k : ℕ),
        (ψDel.iterWord g₀ k).map (fun g ↦ (bidual M).output g.1) ≠ (σ.iterWord 0 1).map id := by
  intro σ M ψUnif
  have hprol_step : ∀ k : ℕ, ∃ t : List (Fin 3),
      σ.iterWord 0 k = 0 :: t ∧ 2 * k + 1 ≤ (σ.iterWord 0 k).length := fun k ↦ by
    induction k with
    | zero => exact ⟨[], rfl, by decide⟩
    | succ k ih =>
      obtain ⟨t, ht_eq, ht_len⟩ := ih
      have hexp : σ.iterWord 0 (k + 1) = 0 :: ([1, 2] ++ σ.expand t) := by
        rw [WordMorphism.iterWord_succ, ht_eq, WordMorphism.expand_cons]; rfl
      have hexp_len : ∀ l : List (Fin 3), l.length ≤ (σ.expand l).length := fun l ↦ by
        induction l with | nil => simp | cons a u ihu =>
          have ha : 1 ≤ (σ.mapLetter a).length := by fin_cases a <;> decide
          simp only [WordMorphism.expand_cons, List.length_append, List.length_cons]; omega
      rw [ht_eq, List.length_cons] at ht_len; have hsub := hexp_len t
      refine ⟨[1, 2] ++ σ.expand t, hexp, ?_⟩
      rw [hexp, List.length_cons, List.length_append]; simp only [List.length_cons, List.length_nil]
      omega
  have hprol : σ.IsProlongable 0 :=
    ⟨⟨[1, 2], rfl⟩, fun n ↦ ⟨n, by obtain ⟨_, _, hlen⟩ := hprol_step n; omega⟩⟩
  have hreach : IsRightReachable M := by
    rw [isRightReachable_def]; intro s
    cases s with
    | none => exact ⟨FreeMonoid.of 1 * FreeMonoid.of 1, by simp [M, σ, appendPad_def]⟩
    | some a =>
      fin_cases a
      · exact ⟨1, by simp [M]⟩
      · exact ⟨FreeMonoid.of 1, by simp [M, σ, appendPad_def]⟩
      · exact ⟨FreeMonoid.of 2, by simp [M, σ, appendPad_def]⟩
  have htau_eq : tauMap M (some 1) = tauMap M none := by
    rw [tauMap_eq_iff]; intro w
    have hnone : rightAct M none w = none := by
      rw [rightAct_eq_leftAct_mirror, leftAct_paddedDFAO_none]
    have h1 : ∀ u : FreeMonoid (Fin 3),
        rightAct M (some 1) u = some 1 ∨ rightAct M (some 1) u = none := fun u ↦ by
      induction u using FreeMonoid.inductionOn with
      | one => left; simp | of j => fin_cases j <;> simp [M, σ, appendPad_def]
      | mul u v ihu ihv =>
        rw [rightAct_mul]; rcases ihu with hu | hu <;> rw [hu]
        · exact ihv
        · right; rw [rightAct_eq_leftAct_mirror, leftAct_paddedDFAO_none]
    rcases h1 w with h | h <;> simp [hnone, h, M]
  have hunif_len : ∀ k : ℕ, (ψUnif.iterWord (bidual M).start k).length = 3 ^ k := fun k ↦ by
    have hexp : ∀ l : List (BidualState M), (ψUnif.expand l).length = 3 * l.length := fun l ↦ by
      induction l with | nil => simp | cons g t ih =>
        have h3 : (ψUnif.mapLetter g).length = 3 := rfl
        rw [WordMorphism.expand_cons, List.length_append, h3, ih, List.length_cons]; omega
    induction k with
    | zero => simp | succ k ih => rw [WordMorphism.iterWord_succ, hexp, ih, pow_succ']
  have hunif_ne : (ψUnif.iterWord (bidual M).start 2).map (bidual M).output ≠
      (σ.iterWord 0 2).map id := fun heq ↦ by
    have hlen := congrArg List.length heq
    rw [List.length_map, List.length_map, hunif_len 2] at hlen
    have hσ2 : (σ.iterWord 0 2).length = 6 := by decide
    omega
  refine ⟨hprol, hreach, htau_eq, hunif_ne, fun ψDel g₀ k heq ↦ ?_⟩
  have hno1 : ∀ g : {g : BidualState M // g.val ≠ tauMap M none}, (bidual M).output g.1 ≠ 1 := by
    intro g h1; obtain ⟨s, hs⟩ := tauMap_surjective M g.1
    rw [bidual_output, ← hs, tauMap_apply, rightDual_start_val] at h1
    cases s with | none => exact g.2 hs.symm | some a =>
      fin_cases a
      · simp [M] at h1
      · exact g.2 (hs.symm.trans htau_eq)
      · simp [M] at h1
  have h1_mem : (1 : Fin 3) ∈ (σ.iterWord 0 1).map id := by decide
  rw [← heq, List.mem_map] at h1_mem; obtain ⟨g, _, hg⟩ := h1_mem; exact hno1 g hg

end Section4Errata

section RepairAFixedLengthSlice

variable {Q Δ : Type*}

/-- Fixed-length slice `L_k = {w ∈ Σ^* | |w| = k ∧ w · i ≠ ω}` of the accepted language. -/
def acceptedLangLen {q : ℕ} (M : DFAO (Fin q) (Option Q) Δ) (k : ℕ) :
    Set (FreeMonoid (Fin q)) :=
  {w | w.toList.length = k ∧ leftAct M w M.start ≠ none}
theorem acceptedLangLen_def {q : ℕ} (M : DFAO (Fin q) (Option Q) Δ) (k : ℕ) :
    acceptedLangLen M k = {w | w.toList.length = k ∧ leftAct M w M.start ≠ none} := by rfl
@[simp, grind =] theorem mem_acceptedLangLen_iff {q : ℕ} {M : DFAO (Fin q) (Option Q) Δ}
    {k : ℕ} {w : FreeMonoid (Fin q)} :
    w ∈ acceptedLangLen M k ↔ w.toList.length = k ∧ leftAct M w M.start ≠ none := by
  exact Iff.rfl

/-- `phiWeight q` is strictly injective on every fixed-length slice `acceptedLangLen M k`. -/
theorem phiWeight_injOn_acceptedLangLen {q : ℕ} (M : DFAO (Fin q) (Option Q) Δ) (k : ℕ) :
    Set.InjOn (phiWeight q) (acceptedLangLen M k) := fun _ hu _ hv hphi ↦
  (phiWeight_eq_iff_of_length_eq (hu.1.trans hv.1.symm)).mp hphi

/-- Every fixed-length slice `acceptedLangLen M k` is finite. -/
theorem finite_acceptedLangLen {q : ℕ} (M : DFAO (Fin q) (Option Q) Δ) (k : ℕ) :
    (acceptedLangLen M k).Finite := by
  let f : acceptedLangLen M k → (Fin k → Fin q) :=
    fun w j ↦ w.1.toList[j.1]'(by rw [w.2.1]; exact j.2)
  exact Set.finite_coe_iff.mp (Finite.of_injective f fun u v huv ↦ Subtype.ext (by
    ext1; exact List.ext_getElem (u.2.1.trans v.2.1.symm) fun j hj _ ↦ by
      simpa [f] using congrFun huv ⟨j, u.2.1 ▸ hj⟩))

noncomputable instance instFintypeAcceptedLangLen {q : ℕ} (M : DFAO (Fin q) (Option Q) Δ)
    (k : ℕ) : Fintype (acceptedLangLen M k) := (finite_acceptedLangLen M k).fintype

private def sliceWords {Q : Type*} (q : ℕ) (pad : Q → List (Option Q)) (a : Q) :
    ℕ → List (FreeMonoid (Fin q))
  | 0 => [1]
  | k + 1 => (List.finRange q).flatMap fun d : Fin q ↦
      match ((pad a)[(d : ℕ)]?).getD none with
      | none => [] | some b => (sliceWords q pad b k).map (· * FreeMonoid.of d)

private lemma mem_sliceWords_iff {Q Δ : Type*} (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (ωOut : Δ) :
    ∀ k a (w : FreeMonoid (Fin q)), w ∈ sliceWords q pad a k ↔
      w.toList.length = k ∧ leftAct (paddedDFAO q pad i out ωOut) w (some a) ≠ none
  | 0, _, w => by
    simp only [sliceWords, List.mem_singleton]
    exact ⟨fun h ↦ by simp [h], fun h ↦ by ext1; exact List.length_eq_zero_iff.mp h.1⟩
  | k + 1, a, w => by
    constructor
    · intro hw; simp only [sliceWords, List.mem_flatMap, List.mem_finRange, true_and] at hw
      obtain ⟨d, hd⟩ := hw
      cases hstep : ((pad a)[(d : ℕ)]?).getD none with
      | none => simp [hstep] at hd
      | some b =>
        simp only [hstep, List.mem_map] at hd; obtain ⟨u, hu, rfl⟩ := hd
        have ih := (mem_sliceWords_iff q pad i out ωOut k b u).mp hu
        refine ⟨by simp [ih.1], ?_⟩
        rw [leftAct_mul, leftAct_of, paddedDFAO_step_some, hstep]; exact ih.2
    · rintro ⟨hlen, hact⟩
      let u := FreeMonoid.ofList (w.toList.take k); let d := w.toList[k]'(by omega)
      have hw_eq : w = u * FreeMonoid.of d := by
        ext1; refine (List.take_append_drop k w.toList).symm.trans ?_
        congr 1; exact List.ext_getElem (by simp [hlen]) fun j _ hj ↦ by
          obtain rfl : j = 0 := by simp at hj; omega
          simp [d]
      rw [hw_eq, leftAct_mul, leftAct_of, paddedDFAO_step_some] at hact
      cases hstep : ((pad a)[(d : ℕ)]?).getD none with
      | none => rw [hstep, leftAct_paddedDFAO_none] at hact; exact absurd rfl hact
      | some b =>
        rw [hstep] at hact
        have hu_mem := (mem_sliceWords_iff q pad i out ωOut k b u).mpr
          ⟨by simp [u]; omega, hact⟩
        simp only [sliceWords, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨d, by rw [hstep]; exact List.mem_map.mpr ⟨u, hu_mem, hw_eq.symm⟩⟩

private lemma pairwise_phiWeight_sliceWords {Q : Type*} (q : ℕ) (pad : Q → List (Option Q)) :
    ∀ k a, (sliceWords q pad a k).Pairwise (fun u v ↦ phiWeight q u < phiWeight q v)
  | 0, _ => by simp [sliceWords]
  | k + 1, a => by
    have hmem_len : ∀ b u, u ∈ sliceWords q pad b k → u.toList.length = k := fun b u hu ↦
      ((mem_sliceWords_iff q pad a (fun _ ↦ ()) () k b u).mp hu).1
    rw [sliceWords, List.pairwise_flatMap]
    refine ⟨fun d _ ↦ ?_, ((List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h) :
          (List.finRange q).Pairwise (· < ·)).imp_of_mem fun {d₁ d₂} _ _ hlt x hx y hy ↦ ?_⟩
    · cases hstep : ((pad a)[(d : ℕ)]?).getD none with
      | none => simp
      | some b =>
        rw [List.pairwise_map]
        refine (pairwise_phiWeight_sliceWords q pad k b).imp_of_mem fun {u v} hu hv huv ↦ ?_
        rw [phiWeight_mul_of, phiWeight_mul_of, hmem_len b u hu, hmem_len b v hv]; omega
    · cases h1 : ((pad a)[(d₁ : ℕ)]?).getD none with
      | none => simp [h1] at hx
      | some b₁ => cases h2 : ((pad a)[(d₂ : ℕ)]?).getD none with
        | none => simp [h2] at hy
        | some b₂ =>
          simp only [h1, List.mem_map] at hx; simp only [h2, List.mem_map] at hy
          obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
          rw [phiWeight_mul_of, phiWeight_mul_of, hmem_len b₁ u hu, hmem_len b₂ v hv]
          have hult := phiWeight_lt_pow q u; rw [hmem_len b₁ u hu] at hult
          have hle : (d₁ : ℕ) + 1 ≤ (d₂ : ℕ) := hlt; nlinarith

private lemma finRange_map_getD {α : Type*} (q : ℕ) (l : List α) (dflt : α)
    (hlen : l.length = q) : ((List.finRange q).map fun d : Fin q ↦ (l[(d : ℕ)]?).getD dflt) = l :=
  List.ext_getElem (by simp [hlen]) fun j _ hj₂ ↦ by simp [hj₂]

private lemma flatMap_finRange_pad {Q α : Type*} (q : ℕ) (pad : List (Option Q))
    (hlen : pad.length = q) (f : Q → List α) :
    ((List.finRange q).flatMap fun d : Fin q ↦
      match (pad[(d : ℕ)]?).getD none with | none => [] | some b => f b) =
    (pad.filterMap id).flatMap f := by
  have hfm : ∀ l : List (Option Q),
      (l.flatMap fun o ↦ match o with | none => [] | some b => f b) =
      (l.filterMap id).flatMap f := fun l ↦ by
    induction l with | nil => rfl | cons o _ ih => cases o <;> simp [ih]
  rw [← hfm pad]
  conv_rhs => rw [← finRange_map_getD q pad none hlen, List.flatMap_map]

private lemma map_leftAct_sliceWords {Q Δ : Type*} {σ : WordMorphism Q} {q : ℕ}
    {pad : Q → List (Option Q)} (hpad : IsInsertionPadding σ q pad) (i : Q) (out : Q → Δ)
    (ωOut : Δ) :
    ∀ k a, (sliceWords q pad a k).map (leftAct (paddedDFAO q pad i out ωOut) · (some a)) =
      (σ.iterWord a k).map some
  | 0, a => by simp [sliceWords]
  | k + 1, a => by
    let M := paddedDFAO q pad i out ωOut
    have hstep_eq : (List.finRange q).flatMap (fun d : Fin q ↦
        (match ((pad a)[(d : ℕ)]?).getD none with
        | none => [] | some b => (sliceWords q pad b k).map (· * FreeMonoid.of d)).map
            (leftAct M · (some a))) =
        (List.finRange q).flatMap (fun d : Fin q ↦
          match ((pad a)[(d : ℕ)]?).getD none with
          | none => [] | some b => (σ.iterWord b k).map some) := by
      congr 1; ext d
      cases hstep : ((pad a)[(d : ℕ)]?).getD none with
      | none => rfl
      | some b =>
        simp only [List.map_map]
        have hact : (leftAct M · (some a)) ∘ (· * FreeMonoid.of d) =
            fun u ↦ leftAct M u (some b) := by
          ext u; simp [M, leftAct_mul, leftAct_of, hstep]
        rw [hact, map_leftAct_sliceWords hpad i out ωOut k b]
    rw [sliceWords, List.map_flatMap, hstep_eq, flatMap_finRange_pad q (pad a) (hpad.length_eq a),
      hpad.filterMap_eq a, ← List.map_flatMap]
    congr 1; rw [WordMorphism.iterWord_eq_mapLetter_pow, WordMorphism.mapLetter_pow_succ_right,
      WordMorphism.expand_def]; simp only [WordMorphism.iterWord_eq_mapLetter_pow]

/-- Ordered bijection `sliceEnum` between `Fin (σ.iterWord i k).length` and `acceptedLangLen M k`
in strictly increasing `phiWeight q` order. -/
noncomputable def sliceEnum {q : ℕ} {σ : WordMorphism Q} {pad : Q → List (Option Q)}
    (hpad : IsInsertionPadding σ q pad) (i : Q) (out : Q → Δ) (ωOut : Δ) (k : ℕ) :
    Fin (σ.iterWord i k).length ≃ acceptedLangLen (paddedDFAO q pad i out ωOut) k :=
  let M := paddedDFAO q pad i out ωOut; let l := sliceWords q pad i k
  have hlen : l.length = (σ.iterWord i k).length := by
    have := congrArg List.length (map_leftAct_sliceWords hpad i out ωOut k i); simpa [l] using this
  have hnodup : l.Nodup := (pairwise_phiWeight_sliceWords q pad k i).imp fun h heq ↦ by
    rw [heq] at h; exact Nat.lt_irrefl _ h
  have hmem : ∀ w : FreeMonoid (Fin q), w ∈ l ↔ w ∈ acceptedLangLen M k := fun w ↦ by
    simpa [l, M] using mem_sliceWords_iff q pad i out ωOut k i w
  let f : Fin (σ.iterWord i k).length → acceptedLangLen M k :=
    fun j ↦ ⟨l[j.1]'(hlen.symm ▸ j.isLt), (hmem _).mp (List.getElem_mem _)⟩
  Equiv.ofBijective f ⟨fun a b hab ↦ by
    have hab' : l[(⟨a.1, hlen.symm ▸ a.isLt⟩ : Fin l.length)] =
        l[(⟨b.1, hlen.symm ▸ b.isLt⟩ : Fin l.length)] := congrArg Subtype.val hab
    exact Fin.ext (congrArg (Fin.val (n := l.length))
      ((List.nodup_iff_injective_getElem.mp hnodup) hab')),
    fun ⟨w, hw⟩ ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmem w).mpr hw)
      exact ⟨⟨j, hlen ▸ hj⟩, rfl⟩⟩

private theorem sliceEnum_val {q : ℕ} {σ : WordMorphism Q} {pad : Q → List (Option Q)}
    (hpad : IsInsertionPadding σ q pad) (i : Q) (out : Q → Δ) (ωOut : Δ) (k : ℕ)
    (j : Fin (σ.iterWord i k).length) (hj : j.1 < (sliceWords q pad i k).length) :
    (sliceEnum hpad i out ωOut k j).1 = (sliceWords q pad i k)[j.1]'hj := rfl

/-- Cardinality of the fixed-length slice `acceptedLangLen M k` equals `(σ.iterWord i k).length`. -/
theorem card_acceptedLangLen {q : ℕ} {σ : WordMorphism Q} {pad : Q → List (Option Q)}
    (hpad : IsInsertionPadding σ q pad) (i : Q) (out : Q → Δ) (ωOut : Δ) (k : ℕ) :
    Fintype.card (acceptedLangLen (paddedDFAO q pad i out ωOut) k) =
      (σ.iterWord i k).length := by
  rw [← Fintype.card_fin (σ.iterWord i k).length]
  exact Fintype.card_congr (sliceEnum hpad i out ωOut k).symm

/-- `sliceEnum` orders `acceptedLangLen M k` by strictly increasing `phiWeight q`. -/
theorem sliceEnum_strictMono_phiWeight {q : ℕ} {σ : WordMorphism Q} {pad : Q → List (Option Q)}
    (hpad : IsInsertionPadding σ q pad) (i : Q) (out : Q → Δ) (ωOut : Δ) (k : ℕ) :
    StrictMono (fun j : Fin (σ.iterWord i k).length ↦
      phiWeight q (sliceEnum hpad i out ωOut k j).1) := fun a b hab ↦ by
  have hlen : (sliceWords q pad i k).length = (σ.iterWord i k).length := by
    have := congrArg List.length (map_leftAct_sliceWords hpad i out ωOut k i); simpa using this
  have ha : a.1 < (sliceWords q pad i k).length := hlen.symm ▸ a.isLt
  have hb : b.1 < (sliceWords q pad i k).length := hlen.symm ▸ b.isLt
  dsimp only; rw [sliceEnum_val hpad i out ωOut k a ha, sliceEnum_val hpad i out ωOut k b hb]
  exact (pairwise_phiWeight_sliceWords q pad k i).rel_get_of_lt hab

/-- Repaired counterpart of `\eqref{enum1}` (lines 460–463 & 469–473): for every insertion
padding, every `k`, and every `j < |σ^k(i)|`, `some ((σ^k(i))_j) = sliceEnum(k)(j) · i`. -/
theorem leftAct_sliceEnum_eq {q : ℕ} {σ : WordMorphism Q} {pad : Q → List (Option Q)}
    (hpad : IsInsertionPadding σ q pad) (i : Q) (out : Q → Δ) (ωOut : Δ) (k : ℕ)
    (j : Fin (σ.iterWord i k).length) :
    some ((σ.iterWord i k)[j]) =
      leftAct (paddedDFAO q pad i out ωOut) (sliceEnum hpad i out ωOut k j).1 (some i) := by
  have hmap := map_leftAct_sliceWords hpad i out ωOut k i
  have hlen : (sliceWords q pad i k).length = (σ.iterWord i k).length := by
    have := congrArg List.length hmap; simpa using this
  have hj : j.1 < (sliceWords q pad i k).length := hlen.symm ▸ j.isLt
  have hget := congrArg (·[j.1]?) hmap
  rw [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_map,
    List.getElem?_eq_getElem j.isLt, Option.map_some, Option.map_some, Option.some.injEq] at hget
  rw [sliceEnum_val hpad i out ωOut k j hj]; exact hget.symm

end RepairAFixedLengthSlice

section RepairBReducedLang

variable {Q Δ : Type*}

/-- Reduced language `L_red = {w ∈ acceptedLang M | w.toList.getLast? ≠ some 0}` (no trailing
zeros; includes the empty word `1` with `phiWeight = 0`). -/
def reducedLang {q : ℕ} [NeZero q] (M : DFAO (Fin q) (Option Q) Δ) :
    Set (FreeMonoid (Fin q)) :=
  {w ∈ acceptedLang M | w.toList.getLast? ≠ some (0 : Fin q)}
theorem reducedLang_def {q : ℕ} [NeZero q] (M : DFAO (Fin q) (Option Q) Δ) :
    reducedLang M = {w ∈ acceptedLang M | w.toList.getLast? ≠ some (0 : Fin q)} := by rfl
@[simp, grind =] theorem mem_reducedLang_iff {q : ℕ} [NeZero q] {M : DFAO (Fin q) (Option Q) Δ}
    {w : FreeMonoid (Fin q)} :
    w ∈ reducedLang M ↔ w ∈ acceptedLang M ∧ w.toList.getLast? ≠ some (0 : Fin q) := by
  exact Iff.rfl

/-- `phiWeight q` is strictly injective on `reducedLang M`. -/
theorem phiWeight_injOn_reducedLang {q : ℕ} [NeZero q] (M : DFAO (Fin q) (Option Q) Δ) :
    Set.InjOn (phiWeight q) (reducedLang M) := fun _ hu _ hv ↦
  phiWeight_injOn_no_trailing_zero q hu.2 hv.2

/-- The `j`-th element of `reducedLang M` in increasing `phiWeight q` order (`1` if none). -/
noncomputable def reducedWordAt {q : ℕ} [NeZero q] (M : DFAO (Fin q) (Option Q) Δ) (j : ℕ) :
    FreeMonoid (Fin q) := by
  classical
  exact if h : Nat.nth (· ∈ phiWeight q '' reducedLang M) j ∈ phiWeight q '' reducedLang M
    then h.choose else 1

private lemma reducedWordAt_spec {q : ℕ} [NeZero q] (M : DFAO (Fin q) (Option Q) Δ) {j : ℕ}
    (hj : Nat.nth (· ∈ phiWeight q '' reducedLang M) j ∈ phiWeight q '' reducedLang M) :
    reducedWordAt M j ∈ reducedLang M ∧
      phiWeight q (reducedWordAt M j) = Nat.nth (· ∈ phiWeight q '' reducedLang M) j := by
  classical
  rw [reducedWordAt, dite_eq_left hj]; exact hj.choose_spec

private lemma step_appendPad_zero {q : ℕ} [NeZero q] {σ : WordMorphism Q}
    {i : Q} (hi : [i] <+: σ.mapLetter i) (out : Q → Δ) (ωOut : Δ) :
    (paddedDFAO q (appendPad σ q) i out ωOut).step (some i) 0 = some i := by
  obtain ⟨t, ht⟩ := hi; rw [paddedDFAO_step_some, Fin.val_zero, appendPad_def, ← ht]; simp

private lemma leftAct_replicate_zero {q : ℕ} [NeZero q] {σ : WordMorphism Q}
    {i : Q} (hi : [i] <+: σ.mapLetter i) (out : Q → Δ) (ωOut : Δ) (m : ℕ) :
    leftAct (paddedDFAO q (appendPad σ q) i out ωOut)
      (FreeMonoid.ofList (List.replicate m 0)) (some i) = some i := by
  induction m with | zero => simp | succ m ih =>
    have hm : FreeMonoid.ofList (List.replicate (m + 1) 0) =
        FreeMonoid.of (0 : Fin q) * FreeMonoid.ofList (List.replicate m 0) := by
      ext1; simp [List.replicate_succ]
    rw [hm, leftAct_mul, ih, leftAct_of, step_appendPad_zero hi out ωOut]

private lemma phiWeight_replicate_zero (q : ℕ) [NeZero q] (m : ℕ) :
    phiWeight q (FreeMonoid.ofList (List.replicate m (0 : Fin q))) = 0 := by
  induction m with | zero => simp | succ m ih =>
    have hm : FreeMonoid.ofList (List.replicate (m + 1) 0) =
        FreeMonoid.of (0 : Fin q) * FreeMonoid.ofList (List.replicate m 0) := by
      ext1; simp [List.replicate_succ]
    rw [hm, phiWeight_of_mul, ih]; simp

private lemma length_le_of_phiWeight_lt {q : ℕ} [NeZero q] {u : FreeMonoid (Fin q)}
    (hlast : u.toList.getLast? ≠ some (0 : Fin q)) {k : ℕ} (hlt : phiWeight q u < q ^ k) :
    u.toList.length ≤ k := by
  by_contra hgt
  have hge := pow_sub_one_le_phiWeight (List.ne_nil_of_length_pos (l := u.toList) (by omega)) hlast
  have hpow : q ^ k ≤ q ^ (u.toList.length - 1) := Nat.pow_le_pow_right (NeZero.pos q) (by omega)
  omega

private lemma exists_reduced_of_accepted {q : ℕ} [NeZero q] {σ : WordMorphism Q}
    {i : Q} (hi : [i] <+: σ.mapLetter i) (out : Q → Δ) (ωOut : Δ) (n : ℕ) :
    ∀ w : FreeMonoid (Fin q), w.toList.length = n →
      w ∈ acceptedLang (paddedDFAO q (appendPad σ q) i out ωOut) →
      ∃ u ∈ reducedLang (paddedDFAO q (appendPad σ q) i out ωOut),
        phiWeight q u = phiWeight q w ∧
        leftAct (paddedDFAO q (appendPad σ q) i out ωOut) u (some i) =
          leftAct (paddedDFAO q (appendPad σ q) i out ωOut) w (some i) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
    intro w hlen hw
    by_cases hlast : w.toList.getLast? = some (0 : Fin q)
    · have hne : w.toList ≠ [] := fun hnil ↦ by simp [hnil] at hlast
      let v := FreeMonoid.ofList w.toList.dropLast
      have hw_eq : w = v * FreeMonoid.of (0 : Fin q) := by
        ext1; simpa [v] using (List.dropLast_append_getLast? (a := (0 : Fin q))
          (Option.mem_def.mpr hlast)).symm
      have hv_act : leftAct (paddedDFAO q (appendPad σ q) i out ωOut) v (some i) =
          leftAct (paddedDFAO q (appendPad σ q) i out ωOut) w (some i) := by
        rw [hw_eq, leftAct_mul, leftAct_of, step_appendPad_zero hi out ωOut]
      have hv_len : v.toList.length < n := by simp [v, ← hlen, List.length_pos_of_ne_nil hne]
      have hv_mem : v ∈ acceptedLang (paddedDFAO q (appendPad σ q) i out ωOut) := by
        rw [mem_acceptedLang_iff, paddedDFAO_start, hv_act]; exact hw
      obtain ⟨u, hu, hphi, hact⟩ := ih v.toList.length hv_len v rfl hv_mem
      exact ⟨u, hu, hphi.trans (by rw [hw_eq, phiWeight_mul_of]; simp), hact.trans hv_act⟩
    · exact ⟨w, ⟨hw, hlast⟩, rfl, rfl⟩

private lemma image_acceptedLangLen_eq {q : ℕ} [NeZero q] {σ : WordMorphism Q}
    {i : Q} (hi : [i] <+: σ.mapLetter i) (out : Q → Δ) (ωOut : Δ) (k : ℕ) :
    phiWeight q '' acceptedLangLen (paddedDFAO q (appendPad σ q) i out ωOut) k =
      {n ∈ phiWeight q '' reducedLang (paddedDFAO q (appendPad σ q) i out ωOut) | n < q ^ k} := by
  let M := paddedDFAO q (appendPad σ q) i out ωOut; ext n; constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hphi, _⟩ := exists_reduced_of_accepted hi out ωOut k w hw.1 hw.2
    exact ⟨⟨u, hu, hphi⟩, hw.1 ▸ phiWeight_lt_pow q w⟩
  · rintro ⟨⟨u, hu, rfl⟩, hlt⟩
    let w := u * FreeMonoid.ofList (List.replicate (k - u.toList.length) 0)
    refine ⟨w, ⟨by simp [w, length_le_of_phiWeight_lt hu.2 hlt], ?_⟩,
      by simp [w, phiWeight_replicate_zero]⟩
    have hu1 := hu.1; rw [mem_acceptedLang_iff, paddedDFAO_start] at hu1
    simpa [M, w, leftAct_mul, leftAct_replicate_zero hi out ωOut] using hu1

private lemma nth_reducedLang_eq_sliceEnum {q : ℕ} [NeZero q] {σ : WordMorphism Q}
    (hq : ∀ a : Q, (σ.mapLetter a).length ≤ q) {i : Q} (hi : [i] <+: σ.mapLetter i)
    (out : Q → Δ) (ωOut : Δ) (k : ℕ) : ∀ j : ℕ, (hj : j < (σ.iterWord i k).length) →
      Nat.nth (· ∈ phiWeight q '' reducedLang (paddedDFAO q (appendPad σ q) i out ωOut)) j =
        phiWeight q (sliceEnum (isInsertionPadding_appendPad σ q hq) i out ωOut k ⟨j, hj⟩).1 := by
  let M := paddedDFAO q (appendPad σ q) i out ωOut
  let W := phiWeight q '' reducedLang M; let hpad := isInsertionPadding_appendPad σ q hq
  intro j; induction j using Nat.strong_induction_on with | _ j ih =>
    intro hj; let x := phiWeight q (sliceEnum hpad i out ωOut k ⟨j, hj⟩).1
    have hx_mem : x ∈ phiWeight q '' acceptedLangLen M k :=
      ⟨_, (sliceEnum hpad i out ωOut k ⟨j, hj⟩).2, rfl⟩
    have hx_img := (Set.ext_iff.mp (image_acceptedLangLen_eq hi out ωOut k) x).mp hx_mem
    have hleast : IsLeast {n | n ∈ W ∧ ∀ m < j, Nat.nth (· ∈ W) m < n} x := by
      refine ⟨⟨hx_img.1, fun m hm ↦ ?_⟩, fun n hn ↦ ?_⟩
      · rw [ih m hm (hm.trans hj)]; exact sliceEnum_strictMono_phiWeight hpad i out ωOut k hm
      · by_cases hqn : q ^ k ≤ n
        · exact (hx_img.2.trans_le hqn).le
        · obtain ⟨w, hw, rfl⟩ :=
            (Set.ext_iff.mp (image_acceptedLangLen_eq hi out ωOut k) n).mpr ⟨hn.1, by omega⟩
          obtain ⟨m, hm⟩ := (sliceEnum hpad i out ωOut k).surjective ⟨w, hw⟩
          have hm_eq : phiWeight q w = phiWeight q (sliceEnum hpad i out ωOut k m).1 := by rw [hm]
          rw [hm_eq]; by_cases hmj : m.1 < j
          · have hlt := hn.2 m.1 hmj
            rw [ih m.1 hmj (hmj.trans hj), ← hm_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
          · exact (sliceEnum_strictMono_phiWeight hpad i out ωOut k).monotone
              (Fin.mk_le_mk.mpr (Nat.not_lt.mp hmj))
    rw [Nat.nth_eq_sInf]; exact hleast.csInf_eq

/-- For `j < |σ^k(i)|`, `reducedWordAt M j` lies in `reducedLang M` and has `phiWeight q` equal to
`Nat.nth (· ∈ phiWeight q '' reducedLang M) j`. -/
theorem reducedWordAt_mem_of_lt {q : ℕ} [NeZero q] {σ : WordMorphism Q}
    (hq : ∀ a : Q, (σ.mapLetter a).length ≤ q) {i : Q} (hi : [i] <+: σ.mapLetter i)
    (out : Q → Δ) (ωOut : Δ) {k j : ℕ} (hj : j < (σ.iterWord i k).length) :
    reducedWordAt (paddedDFAO q (appendPad σ q) i out ωOut) j ∈
        reducedLang (paddedDFAO q (appendPad σ q) i out ωOut) ∧
      phiWeight q (reducedWordAt (paddedDFAO q (appendPad σ q) i out ωOut) j) =
        Nat.nth (· ∈ phiWeight q '' reducedLang (paddedDFAO q (appendPad σ q) i out ωOut)) j := by
  let M := paddedDFAO q (appendPad σ q) i out ωOut
  have hx : Nat.nth (· ∈ phiWeight q '' reducedLang M) j ∈ phiWeight q '' acceptedLangLen M k := by
    rw [nth_reducedLang_eq_sliceEnum hq hi out ωOut k j hj]
    exact ⟨_, (sliceEnum (isInsertionPadding_appendPad σ q hq) i out ωOut k ⟨j, hj⟩).2, rfl⟩
  exact reducedWordAt_spec M ((Set.ext_iff.mp (image_acceptedLangLen_eq hi out ωOut k) _).mp hx).1

/-- Repair B (`L_red`, append-padding when `σ(i)_0 = i`): the `j`-th word of `reducedLang M` in
increasing `phiWeight q` order satisfies `some ((σ^k(i))_j) = reducedWordAt M j · i`. -/
theorem leftAct_reducedWordAt_eq {q : ℕ} [NeZero q] {σ : WordMorphism Q}
    (hq : ∀ a : Q, (σ.mapLetter a).length ≤ q) {i : Q} (hi : [i] <+: σ.mapLetter i)
    (out : Q → Δ) (ωOut : Δ) (k : ℕ) (j : ℕ) (hj : j < (σ.iterWord i k).length) :
    some ((σ.iterWord i k)[j]) =
      leftAct (paddedDFAO q (appendPad σ q) i out ωOut)
        (reducedWordAt (paddedDFAO q (appendPad σ q) i out ωOut) j) (some i) := by
  let M := paddedDFAO q (appendPad σ q) i out ωOut
  let hpad := isInsertionPadding_appendPad σ q hq
  let u := reducedWordAt M j; let s := sliceEnum hpad i out ωOut k ⟨j, hj⟩
  have hu_spec := reducedWordAt_mem_of_lt hq hi out ωOut hj
  have hphi_eq : phiWeight q u = phiWeight q s.1 :=
    hu_spec.2.trans (nth_reducedLang_eq_sliceEnum hq hi out ωOut k j hj)
  have hulen := length_le_of_phiWeight_lt hu_spec.1.2 (hphi_eq ▸ s.2.1 ▸ phiWeight_lt_pow q s.1)
  let w := u * FreeMonoid.ofList (List.replicate (k - u.toList.length) 0)
  have hw_mem : w ∈ acceptedLangLen M k := ⟨by simpa [w] using Nat.add_sub_of_le hulen, by
    have hu1 := hu_spec.1.1; rw [mem_acceptedLang_iff, paddedDFAO_start] at hu1
    simpa [M, w, leftAct_mul, leftAct_replicate_zero hi out ωOut] using hu1⟩
  have hw_eq : w = s.1 := phiWeight_injOn_acceptedLangLen M k hw_mem s.2 (by
    simpa [w, phiWeight_replicate_zero] using hphi_eq)
  have hact_eq : leftAct M u (some i) = leftAct M s.1 (some i) := by
    rw [← hw_eq, leftAct_mul, leftAct_replicate_zero hi out ωOut]
  rw [hact_eq]; exact leftAct_sliceEnum_eq hpad i out ωOut k ⟨j, hj⟩

/-- When `σ.IsProlongable i`, `reducedLang M` is infinite and `reducedWordAt M` is a
strictly `phiWeight`-increasing bijection onto `reducedLang M`. -/
theorem bijective_reducedWordAt_of_isProlongable {q : ℕ} [NeZero q] {σ : WordMorphism Q}
    (hq : ∀ a : Q, (σ.mapLetter a).length ≤ q) {i : Q} (hprol : σ.IsProlongable i)
    (out : Q → Δ) (ωOut : Δ) :
    let M := paddedDFAO q (appendPad σ q) i out ωOut
    (reducedLang M).Infinite ∧ (∀ j : ℕ, reducedWordAt M j ∈ reducedLang M) ∧
      StrictMono (fun j ↦ phiWeight q (reducedWordAt M j)) ∧
      Function.Bijective (fun j : ℕ ↦ (⟨reducedWordAt M j, by
        obtain ⟨k, hk⟩ := hprol.2 j; exact (reducedWordAt_mem_of_lt hq hprol.1 out ωOut hk).1⟩ :
          reducedLang M)) := by
  intro M; let W := phiWeight q '' reducedLang M
  have hinfW : W.Infinite := Set.infinite_of_forall_exists_gt fun n ↦ by
    obtain ⟨k, hk⟩ := hprol.2 (n + 1); have hmem := reducedWordAt_mem_of_lt hq hprol.1 out ωOut hk
    have hle : n + 1 ≤ Nat.nth (· ∈ W) (n + 1) := Nat.le_nth fun hf ↦ by
      have hcard : Fintype.card (acceptedLangLen M k) ≤ hf.toFinset.card := by
        let f : acceptedLangLen M k → hf.toFinset := fun w ↦ ⟨phiWeight q w.1,
          hf.mem_toFinset.mpr ((Set.ext_iff.mp (image_acceptedLangLen_eq hprol.1 out ωOut k) _).mp
            ⟨w.1, w.2, rfl⟩).1⟩
        rw [← Fintype.card_coe hf.toFinset]
        exact Fintype.card_le_of_injective f fun a b hab ↦ Subtype.ext
          (phiWeight_injOn_acceptedLangLen M k a.2 b.2 (congrArg Subtype.val hab))
      rw [card_acceptedLangLen (isInsertionPadding_appendPad σ q hq) i out ωOut k] at hcard; omega
    exact ⟨Nat.nth (· ∈ W) (n + 1), ⟨_, hmem.1, hmem.2⟩, by omega⟩
  have hmem_all : ∀ j : ℕ, reducedWordAt M j ∈ reducedLang M ∧
      phiWeight q (reducedWordAt M j) = Nat.nth (· ∈ W) j := fun j ↦ by
    obtain ⟨k, hk⟩ := hprol.2 j; exact reducedWordAt_mem_of_lt hq hprol.1 out ωOut hk
  refine ⟨fun hf ↦ hinfW (hf.image (phiWeight q)), fun j ↦ (hmem_all j).1, fun a b hab ↦ ?_,
    ⟨fun a b hab ↦ Nat.nth_injective hinfW ?_, fun ⟨w, hw⟩ ↦ ?_⟩⟩
  · dsimp only; rw [(hmem_all a).2, (hmem_all b).2]; exact Nat.nth_strictMono hinfW hab
  · change Nat.nth (· ∈ W) a = Nat.nth (· ∈ W) b
    rw [← (hmem_all a).2, ← (hmem_all b).2, congrArg (fun x : reducedLang M ↦ phiWeight q x.1) hab]
  · obtain ⟨j, hj⟩ :=
      (Set.ext_iff.mp (Nat.range_nth_of_infinite hinfW) (phiWeight q w)).mpr ⟨w, hw, rfl⟩
    exact ⟨j, Subtype.ext (phiWeight_injOn_reducedLang M (hmem_all j).1 hw
      (by rw [(hmem_all j).2]; exact hj))⟩

end RepairBReducedLang

section RepairCOptionBidual

variable {Q Δ : Type*}

/-- In `paddedDFAOOption`, `tauMap` separates every real state `some a` from the sink `none`
on the initial state `(rightDual M').start` (empty word `1`). -/
theorem tauMap_paddedDFAOOption_some_ne_none (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (a : Q) :
    tauMap (paddedDFAOOption q pad i out) (some a) ≠
      tauMap (paddedDFAOOption q pad i out) none := fun h ↦ by
  have h0 := congrFun h (rightDual (paddedDFAOOption q pad i out)).start; simp at h0

/-- A state `g` of `bidual (paddedDFAOOption q pad i out)` outputs `none` iff
`g.val = tauMap M' none`. -/
theorem bidual_output_paddedDFAOOption_eq_none_iff (q : ℕ) (pad : Q → List (Option Q)) (i : Q)
    (out : Q → Δ) (g : BidualState (paddedDFAOOption q pad i out)) :
    (bidual (paddedDFAOOption q pad i out)).output g = none ↔
      g.val = tauMap (paddedDFAOOption q pad i out) none := by
  constructor
  · intro hg; obtain ⟨s, hs⟩ := tauMap_surjective (paddedDFAOOption q pad i out) g
    cases s with | none => exact hs.symm | some a => rw [bidual_output, ← hs] at hg; simp at hg
  · intro hg; rw [bidual_output, hg]; simp

/-- When `none` is reachable in `paddedDFAOOption`, `omegaBidual hw` is the unique bidual state
with output `none`. -/
noncomputable def omegaBidual {q : ℕ} {pad : Q → List (Option Q)} {i : Q} {out : Q → Δ}
    (hw : ∃ w, rightAct (paddedDFAOOption q pad i out) (some i) w = none) :
    BidualState (paddedDFAOOption q pad i out) :=
  rightAct (bidual (paddedDFAOOption q pad i out))
    (bidual (paddedDFAOOption q pad i out)).start hw.choose

theorem omegaBidual_val {q : ℕ} {pad : Q → List (Option Q)} {i : Q} {out : Q → Δ}
    (hw : ∃ w, rightAct (paddedDFAOOption q pad i out) (some i) w = none) :
    (omegaBidual hw).val = tauMap (paddedDFAOOption q pad i out) none := by
  rw [omegaBidual, rightAct_bidual_start_val, paddedDFAOOption_start, hw.choose_spec]

theorem bidual_output_eq_none_iff_eq_omegaBidual {q : ℕ} {pad : Q → List (Option Q)} {i : Q}
    {out : Q → Δ} (hw : ∃ w, rightAct (paddedDFAOOption q pad i out) (some i) w = none)
    (g : BidualState (paddedDFAOOption q pad i out)) :
    (bidual (paddedDFAOOption q pad i out)).output g = none ↔ g = omegaBidual hw := by
  rw [bidual_output_paddedDFAOOption_eq_none_iff, ← omegaBidual_val hw]
  exact ⟨fun h ↦ LeftDualState.ext h, fun h ↦ congrArg LeftDualState.val h⟩

/-- Reduced bidual alphabet `Q^♮_red = {g : BidualState M | (bidual M).output g ≠ none}`. -/
abbrev BidualReducedState {α Q Δ : Type*} (M : DFAO α Q (Option Δ)) : Type _ :=
  {g : BidualState M // (bidual M).output g ≠ none}

/-- When `Q` is finite, `Nat.card (BidualReducedState M') ≤ Nat.card Q`. -/
theorem bidualReduced_card_le (q : ℕ) (pad : Q → List (Option Q)) (i : Q) (out : Q → Δ)
    [Finite Q] :
    Nat.card (BidualReducedState (paddedDFAOOption q pad i out)) ≤ Nat.card Q := by
  let M' := paddedDFAOOption q pad i out
  let f : {a : Q // some a ∈ M'.reachable} → BidualReducedState M' := fun a ↦
    ⟨(exists_BidualState_of_mem_reachable M' a.2).choose, by
      rw [bidual_output, (exists_BidualState_of_mem_reachable M' a.2).choose_spec]; simp [M']⟩
  have hsurj : Function.Surjective f := fun ⟨g, hg⟩ ↦ by
    obtain ⟨w, hw⟩ := (bidual_isRightReachable M').exists_rightAct g
    have hg_val : g.val = tauMap M' (rightAct M' M'.start w) := by
      rw [← hw, rightAct_bidual_start_val]
    cases hs : rightAct M' M'.start w with
    | none =>
      rw [hs] at hg_val
      exact absurd ((bidual_output_paddedDFAOOption_eq_none_iff q pad i out g).mpr hg_val) hg
    | some a =>
      rw [hs] at hg_val
      have ha : some a ∈ M'.reachable := M'.mem_reachable_iff.mpr
        ⟨w.toList, by rw [← hs, rightAct_def, DFAO.eval_eq_evalFrom]⟩
      exact ⟨⟨a, ha⟩, Subtype.ext (LeftDualState.ext
        ((exists_BidualState_of_mem_reachable M' ha).choose_spec.trans hg_val.symm))⟩
  exact (Nat.card_le_card_of_surjective f hsurj).trans (Finite.card_subtype_le _)

/-- Initial letter `i^♮` in `BidualReducedState (paddedDFAOOption q pad i out)`. -/
def bidualStart (q : ℕ) (pad : Q → List (Option Q)) (i : Q) (out : Q → Δ) :
    BidualReducedState (paddedDFAOOption q pad i out) :=
  ⟨(bidual (paddedDFAOOption q pad i out)).start, by simp⟩

/-- Output projection `λ^♮ : BidualReducedState M → Δ` extracting `some d ↦ d`. -/
def bidualOutput {α Q Δ : Type*} (M : DFAO α Q (Option Δ)) (g : BidualReducedState M) : Δ :=
  ((bidual M).output g.1).get (Option.isSome_iff_ne_none.mpr g.2)
theorem bidualOutput_def {α Q Δ : Type*} (M : DFAO α Q (Option Δ)) (g : BidualReducedState M) :
    bidualOutput M g = ((bidual M).output g.1).get (Option.isSome_iff_ne_none.mpr g.2) := by rfl
@[simp, grind =] theorem some_bidualOutput {α Q Δ : Type*} (M : DFAO α Q (Option Δ))
    (g : BidualReducedState M) : some (bidualOutput M g) = (bidual M).output g.1 :=
  Option.some_get (Option.isSome_iff_ne_none.mpr g.2)

/-- Non-constant-length bidual substitution on `BidualReducedState M` obtained by dropping
transitions landing in the `output = none` sink. -/
def bidualSub {q : ℕ} (M : DFAO (Fin q) (Option Q) (Option Δ)) :
    WordMorphism (BidualReducedState M) :=
  ⟨fun g ↦ (List.finRange q).filterMap fun j : Fin q ↦
    match h : (bidual M).output ((bidual M).step g.1 j) with
    | none => none
    | some _ => some ⟨(bidual M).step g.1 j, fun h0 ↦ by rw [h] at h0; cases h0⟩⟩
theorem bidualSub_def {q : ℕ} (M : DFAO (Fin q) (Option Q) (Option Δ)) :
    bidualSub M = ⟨fun g ↦ (List.finRange q).filterMap fun j : Fin q ↦
      match h : (bidual M).output ((bidual M).step g.1 j) with
      | none => none
      | some _ => some ⟨(bidual M).step g.1 j, fun h0 ↦ by rw [h] at h0; cases h0⟩⟩ := by rfl

private lemma bidual_step_tauMap {α Q Δ : Type*} (M : DFAO α Q Δ) (g : BidualState M)
    (s : Q) (j : α) (hg : g.val = tauMap M s) :
    ((bidual M).step g j).val = tauMap M (M.step s j) := by
  ext f; simp [bidual_step_val, funcRightAct_apply, leftAct_of, hg, tauMap_apply, rightAct_of]

private lemma forall₂_append_het {α β : Type*} {R : α → β → Prop} {a₁ b₁ : List α}
    {a₂ b₂ : List β} (h1 : List.Forall₂ R a₁ a₂) (h2 : List.Forall₂ R b₁ b₂) :
    List.Forall₂ R (a₁ ++ b₁) (a₂ ++ b₂) := by
  induction h1 with | nil => exact h2 | cons hx _ ih => exact List.Forall₂.cons hx ih

private lemma forall₂_filterMap_of_eqv {α β γ : Type*} {R : β → γ → Prop}
    (F₁ : α → Option β) (F₂ : α → Option γ) (hF : ∀ x : α, (F₁ x = none ∧ F₂ x = none) ∨
      (∃ b c, F₁ x = some b ∧ F₂ x = some c ∧ R b c)) :
    ∀ l : List α, List.Forall₂ R (l.filterMap F₁) (l.filterMap F₂)
  | [] => List.Forall₂.nil
  | x :: t => by
    have ih := forall₂_filterMap_of_eqv F₁ F₂ hF t
    rcases hF x with ⟨h1, h2⟩ | ⟨b, c, h1, h2, hr⟩
    · simp [h1, h2, ih]
    · simp [h1, h2, ih, hr]

private lemma bidualSub_mapLetter_forall₂ {q : ℕ} {σ : WordMorphism Q}
    {pad : Q → List (Option Q)} (hpad : IsInsertionPadding σ q pad) (i : Q) (out : Q → Δ) :
    let M' := paddedDFAOOption q pad i out
    let R := fun (g : BidualReducedState M') (a : Q) ↦ g.1.val = tauMap M' (some a)
    ∀ (g : BidualReducedState M') (a : Q), R g a →
      List.Forall₂ R ((bidualSub M').mapLetter g) (σ.mapLetter a) := by
  intro M' R g a hga
  rw [← hpad.filterMap_eq a, ← finRange_map_getD q (pad a) none (hpad.length_eq a),
    List.filterMap_map]
  refine forall₂_filterMap_of_eqv _ _ (fun j ↦ ?_) (List.finRange q)
  have hstep := bidual_step_tauMap M' g.1 (some a) j hga
  rw [paddedDFAOOption_step_some] at hstep
  cases hs : ((pad a)[(j : ℕ)]?).getD none with
  | none =>
    rw [hs] at hstep
    have hout : (bidual M').output ((bidual M').step g.1 j) = none :=
      (bidual_output_paddedDFAOOption_eq_none_iff q pad i out _).mpr hstep
    left; refine ⟨?_, hs⟩; split
    · rfl
    · rename_i h'; rw [hout] at h'; cases h'
  | some b =>
    rw [hs] at hstep
    have hout : (bidual M').output ((bidual M').step g.1 j) = some (out b) := by
      rw [bidual_output, hstep]; simp [M']
    have hg' : ((bidual M').step g.1 j).val = tauMap M' (some b) := hstep
    right
    refine ⟨⟨(bidual M').step g.1 j, fun h0 ↦ by rw [hout] at h0; cases h0⟩, b, ?_, hs, hg'⟩
    split
    · rename_i h'; rw [hout] at h'; cases h'
    · rfl

private lemma iterWord_bidualSub_forall₂ {q : ℕ} {σ : WordMorphism Q}
    {pad : Q → List (Option Q)} (hpad : IsInsertionPadding σ q pad) (i : Q) (out : Q → Δ)
    (k : ℕ) :
    let M' := paddedDFAOOption q pad i out
    let R := fun (g : BidualReducedState M') (a : Q) ↦ g.1.val = tauMap M' (some a)
    List.Forall₂ R ((bidualSub M').iterWord (bidualStart q pad i out) k) (σ.iterWord i k) := by
  intro M' R
  have hexp : ∀ gs as, List.Forall₂ R gs as →
      List.Forall₂ R ((bidualSub M').expand gs) (σ.expand as) := fun gs as h ↦ by
    induction h with | nil => simp | cons hhead _ ih =>
      simp only [WordMorphism.expand_cons]
      exact forall₂_append_het (bidualSub_mapLetter_forall₂ hpad i out _ _ hhead) ih
  induction k with
  | zero => refine List.Forall₂.cons ?_ List.Forall₂.nil; ext f; simp [M', bidualStart]
  | succ k ih => rw [WordMorphism.iterWord_succ, WordMorphism.iterWord_succ]; exact hexp _ _ ih

/-- Repair C (`Option Δ` bidual substitution): for any insertion padding and any `k : ℕ`,
`(bidualSub.iterWord bidualStart k).map bidualOutput = (σ.iterWord i k).map out`. -/
theorem iterWord_bidualSub_map_output {q : ℕ} {σ : WordMorphism Q}
    {pad : Q → List (Option Q)} (hpad : IsInsertionPadding σ q pad) (i : Q) (out : Q → Δ)
    (k : ℕ) :
    ((bidualSub (paddedDFAOOption q pad i out)).iterWord (bidualStart q pad i out) k).map
        (bidualOutput (paddedDFAOOption q pad i out)) = (σ.iterWord i k).map out := by
  let M' := paddedDFAOOption q pad i out
  have hmap : ∀ gs as, List.Forall₂ (fun (g : BidualReducedState M') (a : Q) ↦
      g.1.val = tauMap M' (some a)) gs as → gs.map (bidualOutput M') = as.map out := by
    intro gs as hrel
    induction hrel with | nil => rfl | @cons g a _ _ hg _ ih =>
      simp only [List.map_cons, ih]; congr 1; apply Option.some.inj
      rw [some_bidualOutput, bidual_output, hg]; simp [M']
  exact hmap _ _ (iterWord_bidualSub_forall₂ hpad i out k)

/-- When `σ` is prolongable at `i`, `bidualSub` is prolongable at `bidualStart`. -/
theorem isProlongable_bidualSub {q : ℕ} {σ : WordMorphism Q} {pad : Q → List (Option Q)}
    (hpad : IsInsertionPadding σ q pad) {i : Q} (out : Q → Δ) (hprol : σ.IsProlongable i) :
    (bidualSub (paddedDFAOOption q pad i out)).IsProlongable (bidualStart q pad i out) := by
  let M' := paddedDFAOOption q pad i out; refine ⟨?_, fun n ↦ ?_⟩
  · obtain ⟨t, ht⟩ := hprol.1
    have h0 : (bidualStart q pad i out).1.val = tauMap M' (some i) := by
      ext f; simp [M', bidualStart]
    have hfor := bidualSub_mapLetter_forall₂ hpad i out (bidualStart q pad i out) i h0
    rw [← ht] at hfor
    generalize hgs : (bidualSub M').mapLetter (bidualStart q pad i out) = gs at hfor
    cases hfor with | cons hg _ =>
      have hsub : _ = bidualStart q pad i out :=
        Subtype.ext (LeftDualState.ext (hg.trans h0.symm))
      exact ⟨_, by rw [hsub]; rfl⟩
  · obtain ⟨k, hk⟩ := hprol.2 n
    exact ⟨k, by rw [(iterWord_bidualSub_forall₂ hpad i out k).length_eq]; exact hk⟩

/-- When `σ` is prolongable at `i`, the `bidualOutput`-projected fixed point of `bidualSub`
coincides with `out ∘ σ.fixedPoint hprol`. -/
theorem fixedPoint_bidualSub_comp_output {q : ℕ} {σ : WordMorphism Q}
    {pad : Q → List (Option Q)} (hpad : IsInsertionPadding σ q pad) {i : Q} (out : Q → Δ)
    (hprol : σ.IsProlongable i) :
    bidualOutput (paddedDFAOOption q pad i out) ∘
        (bidualSub (paddedDFAOOption q pad i out)).fixedPoint
          (isProlongable_bidualSub hpad out hprol) = out ∘ σ.fixedPoint hprol := by
  let M' := paddedDFAOOption q pad i out; ext n; obtain ⟨k, hk⟩ := hprol.2 n
  have hn' : n < ((bidualSub M').iterWord (bidualStart q pad i out) k).length := by
    rw [(iterWord_bidualSub_forall₂ hpad i out k).length_eq]; exact hk
  have hget := congrArg (·[n]?) (iterWord_bidualSub_map_output hpad i out k)
  rw [List.getElem?_map, List.getElem?_eq_getElem hn', List.getElem?_map,
    List.getElem?_eq_getElem hk, Option.map_some, Option.map_some, Option.some.injEq] at hget
  simp only [Function.comp_apply]
  rw [← WordMorphism.getElem_iterWord_eq_fixedPoint (isProlongable_bidualSub hpad out hprol) k hn',
    ← WordMorphism.getElem_iterWord_eq_fixedPoint hprol k hk]
  exact hget

end RepairCOptionBidual

end Papers.arxiv_2106_13124
