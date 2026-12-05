module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Long, "MatchKAT: An Algebraic
   Foundation For Match-Action", arXiv:2102.07374, https://arxiv.org/abs/2102.07374. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07374.MatchKATComplete
public import Papers.arxiv_2102_07374.NetKAT
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Function.Basic

/-!
# Translations Between MatchKAT and NetKAT, and Soundness & Completeness

This module formalizes Sections 4.3–4.4 and Section 5.0 (`main.tex:662-803, 880-925`) of
Xiang Long, *MatchKAT: An Algebraic Foundation For Match-Action* (`arXiv:2102.07374`):

* Section 4.3: syntactic translation `⌈·⌉` from MatchKAT to `dup`-free binary NetKAT and
  Theorem 9 (`thm:matchkat-to-netkat`).
* Section 4.4: forgetful translation `⌊·⌋` from arbitrary finite-domain NetKAT (with binary field
  encodings) to MatchKAT and Theorem 10 (`thm:netkat-to-matchkat`), plus the 1-bit specialization.
* Section 5.0: Lemma 11 (`lem:to-from-lemma`), Lemma 12 (`lem:to-preserves-equiv`), Theorem 13
  (`thm:(Soundness-and-completeness.)`), `dup`-free binary NetKAT completeness, and the compiling
  counterexample showing why Lemma 12 requires the restored `PA-MOD-MOD` axiom.

## Main definitions

* `Papers.«arxiv-2102.07374».matchExprToNetKAT`, `Papers.«arxiv-2102.07374».matchKATToNetKAT`:
  homomorphism `⌈·⌉` from width-`n` MatchKAT into binary `n`-field NetKAT.
* `Papers.«arxiv-2102.07374».netkatTestToMatchExpr`, `Papers.«arxiv-2102.07374».netkatToMatchKAT`:
  general forgetful homomorphism `⌊·⌋` from arbitrary finite-domain NetKAT to MatchKAT.
* `Papers.«arxiv-2102.07374».binaryNetKATToMatchKAT`: 1-bit binary specialization of `⌊·⌋`.

## Main results

* `Papers.«arxiv-2102.07374».thm_matchkat_to_netkat`: Theorem 9 (`main.tex:695-697`).
* `Papers.«arxiv-2102.07374».thm_netkat_to_matchkat`: Theorem 10 (`main.tex:740-742`) for
  arbitrary finite-domain NetKAT with binary field encodings.
* `Papers.«arxiv-2102.07374».lem_to_from_lemma`: Lemma 11 (`main.tex:775-777`).
* `Papers.«arxiv-2102.07374».lem_to_preserves_equiv`: Lemma 12 (`main.tex:779-782`).
* `Papers.«arxiv-2102.07374».thm_soundness_and_completeness`: Theorem 13 (`main.tex:786-789`).
* `Papers.«arxiv-2102.07374».dupFreeNetKAT_sound_and_complete`: soundness and completeness of
  `dup`-free binary NetKAT.
* `Papers.«arxiv-2102.07374».literal_lemma12_counterexample`: refutation of Lemma 12 under the
  literal 4-axiom packet algebra printout (`MatchKATEquivLiteral`).
-/

public section

namespace Papers.arxiv_2102_07374

/-! ### Section 4.3: MatchKAT to NetKAT (`⌈·⌉`, `main.tex:662-702`) -/

/-- Translation `⌈a⌉_{off}` of a match expression into a binary `n`-field NetKAT test starting at
0-based bit offset `off` (`main.tex:684-691`). -/
@[expose] def matchExprToNetKAT (n : ℕ) : ℕ → MatchExpr → NetKATTest (fun _ : Fin n => Bool)
  | _, .empty => .one
  | off, .bit b => if h : off < n then .eq ⟨off, h⟩ b else .one
  | _, .any => .one
  | _, .bot _ => .zero
  | off, .concat a₁ a₂ =>
      .mul (matchExprToNetKAT n off a₁) (matchExprToNetKAT n (off + a₁.width) a₂)
  | off, .add a₁ a₂ => .add (matchExprToNetKAT n off a₁) (matchExprToNetKAT n off a₂)
  | off, .inter a₁ a₂ => .mul (matchExprToNetKAT n off a₁) (matchExprToNetKAT n off a₂)
  | off, .compl a => .compl (matchExprToNetKAT n off a)

@[simp] theorem matchExprToNetKAT_empty (n off : ℕ) :
    matchExprToNetKAT n off .empty = .one := rfl
@[simp] theorem matchExprToNetKAT_bit (n off : ℕ) (b : Bool) :
    matchExprToNetKAT n off (.bit b) = if h : off < n then .eq ⟨off, h⟩ b else .one := rfl
@[simp] theorem matchExprToNetKAT_any (n off : ℕ) :
    matchExprToNetKAT n off .any = .one := rfl
@[simp] theorem matchExprToNetKAT_bot (n off m : ℕ) :
    matchExprToNetKAT n off (.bot m) = .zero := rfl
@[simp] theorem matchExprToNetKAT_concat (n off : ℕ) (a₁ a₂ : MatchExpr) :
    matchExprToNetKAT n off (.concat a₁ a₂) =
      .mul (matchExprToNetKAT n off a₁) (matchExprToNetKAT n (off + a₁.width) a₂) := rfl
@[simp] theorem matchExprToNetKAT_add (n off : ℕ) (a₁ a₂ : MatchExpr) :
    matchExprToNetKAT n off (.add a₁ a₂) =
      .add (matchExprToNetKAT n off a₁) (matchExprToNetKAT n off a₂) := rfl
@[simp] theorem matchExprToNetKAT_inter (n off : ℕ) (a₁ a₂ : MatchExpr) :
    matchExprToNetKAT n off (.inter a₁ a₂) =
      .mul (matchExprToNetKAT n off a₁) (matchExprToNetKAT n off a₂) := rfl
@[simp] theorem matchExprToNetKAT_compl (n off : ℕ) (a : MatchExpr) :
    matchExprToNetKAT n off (.compl a) = .compl (matchExprToNetKAT n off a) := rfl

/-- Translation `⌈e⌉` of a width-`n` MatchKAT term into a `dup`-free binary `n`-field NetKAT term
(`main.tex:670-693`). -/
@[expose] def matchKATToNetKAT (n : ℕ) : MatchKAT → NetKAT (fun _ : Fin n => Bool)
  | .test a => .test (matchExprToNetKAT n 0 a)
  | .assign i b => if hi : i < n then .assign ⟨i, hi⟩ b else .test .one
  | .add p q => .add (matchKATToNetKAT n p) (matchKATToNetKAT n q)
  | .mul p q => .mul (matchKATToNetKAT n p) (matchKATToNetKAT n q)
  | .star p => .star (matchKATToNetKAT n p)

@[simp] theorem matchKATToNetKAT_test (n : ℕ) (a : MatchExpr) :
    matchKATToNetKAT n (.test a) = .test (matchExprToNetKAT n 0 a) := rfl
@[simp] theorem matchKATToNetKAT_assign (n i : ℕ) (b : Bool) :
    matchKATToNetKAT n (.assign i b) = if hi : i < n then .assign ⟨i, hi⟩ b else .test .one := rfl
@[simp] theorem matchKATToNetKAT_add (n : ℕ) (p q : MatchKAT) :
    matchKATToNetKAT n (.add p q) = .add (matchKATToNetKAT n p) (matchKATToNetKAT n q) := rfl
@[simp] theorem matchKATToNetKAT_mul (n : ℕ) (p q : MatchKAT) :
    matchKATToNetKAT n (.mul p q) = .mul (matchKATToNetKAT n p) (matchKATToNetKAT n q) := rfl
@[simp] theorem matchKATToNetKAT_star (n : ℕ) (p : MatchKAT) :
    matchKATToNetKAT n (.star p) = .star (matchKATToNetKAT n p) := rfl

/-- The translation `⌈e⌉` never introduces `dup` (`main.tex:691-693`). -/
theorem matchKATToNetKAT_isDupFree (n : ℕ) (e : MatchKAT) :
    (matchKATToNetKAT n e).IsDupFree := by
  induction e with
  | test _ => trivial
  | assign i b =>
    dsimp only [matchKATToNetKAT]
    split_ifs <;> trivial
  | add _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | mul _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | star _ ihp => exact ihp

private theorem drop_take_append {α : Type*} (l : List α) (off w₁ w₂ : ℕ)
    (h : off + w₁ + w₂ ≤ l.length) :
    (l.drop off).take (w₁ + w₂) =
      (l.drop off).take w₁ ++ (l.drop (off + w₁)).take w₂ := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_append]
    omega
  · intro k hk₁ hk₂
    have hl₁ : ((l.drop off).take w₁).length = w₁ := by
      simp only [List.length_take, List.length_drop]
      omega
    by_cases hkw : k < w₁
    · rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_take, List.getElem_drop]
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_take, List.getElem_drop, hl₁]
      congr 1
      omega

private theorem evalNetKATTest_matchExprToNetKAT {n off : ℕ} {a : MatchExpr}
    (ha : a.WellFormed) (hoff : off + a.width ≤ n) (π : Packet n) :
    evalNetKATTest (matchExprToNetKAT n off a) π ↔
      ((List.ofFn π).drop off).take a.width ∈ a.eval := by
  induction a generalizing off with
  | empty =>
    simp [matchExprToNetKAT]
  | bit b =>
    have hlt : off < n := by simp at hoff; omega
    have hslice : ((List.ofFn π).drop off).take 1 = [π ⟨off, hlt⟩] := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]
        omega
      · intro k hk₁ hk₂
        have hk0 : k = 0 := by simp at hk₂; omega
        subst hk0
        simp [List.getElem_take, List.getElem_drop]
    simp [matchExprToNetKAT, hlt, hslice]
  | any =>
    have hlt : off < n := by simp at hoff; omega
    have hslice : ((List.ofFn π).drop off).take 1 = [π ⟨off, hlt⟩] := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]
        omega
      · intro k hk₁ hk₂
        have hk0 : k = 0 := by simp at hk₂; omega
        subst hk0
        simp [List.getElem_take, List.getElem_drop]
    simp only [matchExprToNetKAT, evalNetKATTest_one, MatchExpr.eval_any, MatchExpr.width_any,
      hslice, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    cases π ⟨off, hlt⟩ <;> simp
  | bot w =>
    simp [matchExprToNetKAT]
  | concat a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.width_concat] at hoff ⊢
    simp only [matchExprToNetKAT, evalNetKATTest_mul, ih₁ ha.1 (off := off) (by omega),
      ih₂ ha.2 (off := off + a₁.width) (by omega), MatchExpr.eval_concat, Set.mem_ofPred_eq]
    have hsplit := drop_take_append (List.ofFn π) off a₁.width a₂.width (by simp; omega)
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨((List.ofFn π).drop off).take a₁.width,
        ((List.ofFn π).drop (off + a₁.width)).take a₂.width, h₁, h₂, hsplit⟩
    · rintro ⟨u, v, hu, hv, heq⟩
      have hlu := MatchExpr.length_eq_of_mem_eval ha.1 hu
      have hlw₁ : (((List.ofFn π).drop off).take a₁.width).length = a₁.width := by
        simp [List.length_take, List.length_drop]
        omega
      have happ : u ++ v =
          ((List.ofFn π).drop off).take a₁.width ++
          ((List.ofFn π).drop (off + a₁.width)).take a₂.width := heq.symm.trans hsplit
      rcases List.append_inj happ (hlu.trans hlw₁.symm) with ⟨rfl, rfl⟩
      exact ⟨hu, hv⟩
  | add a₁ a₂ ih₁ ih₂ =>
    have hweq := ha.2.2
    simp only [MatchExpr.width_add] at hoff ⊢
    simp only [matchExprToNetKAT, evalNetKATTest_add, MatchExpr.eval_add, Set.mem_union]
    rw [ih₁ ha.1 (off := off) hoff, ih₂ ha.2.1 (off := off) (by omega), hweq]
  | inter a₁ a₂ ih₁ ih₂ =>
    have hweq := ha.2.2
    simp only [MatchExpr.width_inter] at hoff ⊢
    simp only [matchExprToNetKAT, evalNetKATTest_mul, MatchExpr.eval_inter, Set.mem_inter_iff]
    rw [ih₁ ha.1 (off := off) hoff, ih₂ ha.2.1 (off := off) (by omega), hweq]
  | compl a ih =>
    simp only [MatchExpr.width_compl] at hoff ⊢
    have hlen : (((List.ofFn π).drop off).take a.width).length = a.width := by
      simp [List.length_take, List.length_drop]
      omega
    simp only [matchExprToNetKAT, evalNetKATTest_compl, ih ha (off := off) hoff,
      MatchExpr.eval_compl, Set.mem_sdiff, Set.mem_ofPred_eq, hlen, true_and]

private theorem evalNetKATTest_matchExprToNetKAT_zero {n : ℕ} {a : MatchExpr}
    (ha : a.WellFormed) (hw : a.width = n) (π : Packet n) :
    evalNetKATTest (matchExprToNetKAT n 0 a) π ↔ π ∈ a.evalFin n := by
  have h := evalNetKATTest_matchExprToNetKAT ha (off := 0) (by omega) π
  have htake : (List.ofFn π).take a.width = List.ofFn π := by
    simp [hw]
  simpa [MatchExpr.mem_evalFin, htake] using h

private theorem evalMatchKAT_singleton_eq_hdSet_translate {n : ℕ} {e : MatchKAT}
    (he : e.WellFormed n) (π : Packet n) :
    evalMatchKAT n e {π} =
      hdSet (evalNetKAT (matchKATToNetKAT n e) (PacketHistory.singleton π)) := by
  induction e generalizing π with
  | test a =>
    ext π'
    simp only [evalMatchKAT_test, matchKATToNetKAT, mem_hdSet_iff, evalNetKAT_test,
      PacketHistory.singleton_head, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [evalNetKATTest_matchExprToNetKAT_zero he.1 he.2 π]
    constructor
    · rintro ⟨hπ', hπ⟩
      subst π'
      exact ⟨PacketHistory.singleton π, ⟨rfl, hπ⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, hπ⟩, rfl⟩
      exact ⟨rfl, hπ⟩
  | assign i b =>
    have hi : i < n := he
    ext π'
    simp [hi, matchKATToNetKAT]
  | add p q ihp ihq =>
    simp only [evalMatchKAT_add, matchKATToNetKAT, evalNetKAT_add, hdSet_union]
    rw [ihp he.1 π, ihq he.2 π]
  | mul p q ihp ihq =>
    ext π'
    change MatchKAT.rel n (.mul p q) π π' ↔ _
    rw [MatchKAT.rel_mul]
    simp only [matchKATToNetKAT, mem_hdSet_iff, evalNetKAT_mul, mem_kleisliComp_iff]
    constructor
    · rintro ⟨σ, h1, h2⟩
      have hσ : σ ∈ hdSet (evalNetKAT (matchKATToNetKAT n p) (PacketHistory.singleton π)) := by
        rw [← ihp he.1 π]; exact h1
      rcases hσ with ⟨h₁, hh₁, rfl⟩
      have hπ' : π' ∈ hdSet (evalNetKAT (matchKATToNetKAT n q) h₁) := by
        rw [hdSet_evalNetKAT_eq_singleton, ← ihq he.2 h₁.head]; exact h2
      rcases hπ' with ⟨h₂, hh₂, rfl⟩
      exact ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩
    · rintro ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩
      refine ⟨h₁.head, ?_, ?_⟩
      · rw [MatchKAT.rel_iff_mem, ihp he.1 π]; exact ⟨h₁, hh₁, rfl⟩
      · rw [MatchKAT.rel_iff_mem, ihq he.2 h₁.head, ← hdSet_evalNetKAT_eq_singleton _ h₁]
        exact ⟨h₂, hh₂, rfl⟩
  | star p ihp =>
    have hpow_tail : ∀ m (h : PacketHistory (Packet n)),
        hdSet (kleisliPow (evalNetKAT (matchKATToNetKAT n p)) m h) =
        hdSet (kleisliPow (evalNetKAT (matchKATToNetKAT n p)) m
          (PacketHistory.singleton h.head)) := by
      intro m
      induction m with
      | zero => intro h; ext z; simp
      | succ m ihm =>
        intro h; ext z
        simp only [kleisliPow_succ, mem_kleisliComp_iff, mem_hdSet_iff]
        constructor
        · rintro ⟨h_out, ⟨h_mid, hm₁, hm₂⟩, rfl⟩
          have hm₁' : h_mid.head ∈
              hdSet (evalNetKAT (matchKATToNetKAT n p) (PacketHistory.singleton h.head)) := by
            rw [← hdSet_evalNetKAT_eq_singleton _ h]; exact ⟨h_mid, hm₁, rfl⟩
          rcases hm₁' with ⟨h_mid', hm₁'', hhead⟩
          have hm₂' : h_out.head ∈
              hdSet (kleisliPow (evalNetKAT (matchKATToNetKAT n p)) m h_mid') := by
            rw [ihm h_mid', hhead, ← ihm h_mid]; exact ⟨h_out, hm₂, rfl⟩
          rcases hm₂' with ⟨h_out', hm₂'', hout_eq⟩
          exact ⟨h_out', ⟨h_mid', hm₁'', hm₂''⟩, hout_eq⟩
        · rintro ⟨h_out, ⟨h_mid, hm₁, hm₂⟩, rfl⟩
          have hm₁' : h_mid.head ∈ hdSet (evalNetKAT (matchKATToNetKAT n p) h) := by
            rw [hdSet_evalNetKAT_eq_singleton]; exact ⟨h_mid, hm₁, rfl⟩
          rcases hm₁' with ⟨h_mid', hm₁'', hhead⟩
          have hm₂' : h_out.head ∈
              hdSet (kleisliPow (evalNetKAT (matchKATToNetKAT n p)) m h_mid') := by
            rw [ihm h_mid', hhead, ← ihm h_mid]; exact ⟨h_out, hm₂, rfl⟩
          rcases hm₂' with ⟨h_out', hm₂'', hout_eq⟩
          exact ⟨h_out', ⟨h_mid', hm₁'', hm₂''⟩, hout_eq⟩
    have hpow : ∀ k (σ : Packet n), (evalMatchKAT n p)^[k] {σ} =
        hdSet (kleisliPow (evalNetKAT (matchKATToNetKAT n p)) k (PacketHistory.singleton σ)) := by
      intro k
      induction k with
      | zero =>
        intro σ; ext x
        simp
      | succ k ihk =>
        intro σ; ext x
        rw [Function.iterate_succ_apply]
        have hiter_eq : (evalMatchKAT n p)^[k] (evalMatchKAT n p {σ}) =
            ⋃ τ ∈ evalMatchKAT n p {σ}, (evalMatchKAT n p)^[k] {τ} := by
          rw [← evalMatchKAT_pow, evalMatchKAT_eq_biUnion]
          exact Set.iUnion_congr fun τ => Set.iUnion_congr fun _ => evalMatchKAT_pow n p k {τ}
        rw [hiter_eq]
        simp only [kleisliPow_succ, mem_kleisliComp_iff, mem_hdSet_iff, Set.mem_iUnion,
          exists_prop]
        constructor
        · rintro ⟨τ, hτ, hx⟩
          rw [ihp he σ] at hτ
          rcases hτ with ⟨h₁, hh₁, rfl⟩
          rw [ihk h₁.head] at hx
          rcases hx with ⟨h₂, hh₂, rfl⟩
          have hmem : h₂.head ∈
              hdSet (kleisliPow (evalNetKAT (matchKATToNetKAT n p)) k h₁) := by
            rw [hpow_tail k h₁]; exact ⟨h₂, hh₂, rfl⟩
          rcases hmem with ⟨h₂', hh₂', hhead₂⟩
          exact ⟨h₂', ⟨h₁, hh₁, hh₂'⟩, hhead₂⟩
        · rintro ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩
          refine ⟨h₁.head, ?_, ?_⟩
          · rw [ihp he σ]; exact ⟨h₁, hh₁, rfl⟩
          · rw [ihk h₁.head, ← hpow_tail k h₁]
            exact ⟨h₂, hh₂, rfl⟩
    ext π'
    simp only [evalMatchKAT_star, matchKATToNetKAT, mem_hdSet_iff, evalNetKAT_star,
      Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      rw [hpow k π] at hk
      rcases hk with ⟨h', hh', rfl⟩
      exact ⟨h', ⟨k, hh'⟩, rfl⟩
    · rintro ⟨h', ⟨k, hh'⟩, rfl⟩
      refine ⟨k, ?_⟩
      rw [hpow k π]
      exact ⟨h', hh', rfl⟩

/-- Theorem 9 (`thm:matchkat-to-netkat`, `main.tex:695-697`): for any well-formed MatchKAT term
`e` of width `n` and any packet set `P`,
`⟦e⟧(P) = ⋃_{π ∈ P} hd[⟦⌈e⌉⟧(π :: ⟨⟩)]`. -/
theorem thm_matchkat_to_netkat {n : ℕ} {e : MatchKAT} (he : e.WellFormed n) (P : Set (Packet n)) :
    evalMatchKAT n e P =
      ⋃ π ∈ P, hdSet (evalNetKAT (matchKATToNetKAT n e) (PacketHistory.singleton π)) := by
  rw [evalMatchKAT_eq_biUnion n e P]
  exact Set.iUnion_congr fun π => Set.iUnion_congr fun _ =>
    evalMatchKAT_singleton_eq_hdSet_translate he π

/-! ### Section 4.4: NetKAT to MatchKAT (`⌊·⌋`, `main.tex:703-754`) -/

/-- Cumulative bit-width prefix sum `∑_{i' < k} w i'`. -/
@[expose] def prefixSum {m : ℕ} (w : Fin m → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < m then prefixSum w k + w ⟨k, h⟩ else prefixSum w k

/-- Total packet width `∑_{i < m} w i` allocated for `m` NetKAT fields (`main.tex:714`). -/
@[expose] def totalWidth {m : ℕ} (w : Fin m → ℕ) : ℕ := prefixSum w m

/-- 0-based bit position `pos_j(f_i) = j + ∑_{i' < i} |f_{i'}|` (`main.tex:726-728`). -/
@[expose] def fieldPos {m : ℕ} (w : Fin m → ℕ) (i : Fin m) (j : Fin (w i)) : ℕ :=
  prefixSum w i.val + j.val

private theorem prefixSum_mono {m : ℕ} (w : Fin m → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum w a ≤ prefixSum w b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · have hstep : prefixSum w b ≤ prefixSum w (b + 1) := by
        simp only [prefixSum]
        split_ifs <;> omega
      exact (ih h).trans hstep
    · have : a = b + 1 := by omega
      subst this; exact le_rfl

theorem fieldPos_lt_totalWidth {m : ℕ} (w : Fin m → ℕ) (i : Fin m) (j : Fin (w i)) :
    fieldPos w i j < totalWidth w := by
  have h1 : prefixSum w (i.val + 1) = prefixSum w i.val + w i := by
    simp [prefixSum, i.isLt]
  have h2 := prefixSum_mono w (show i.val + 1 ≤ m by omega)
  simp only [fieldPos, totalWidth]
  omega

/-- Locate the `(field, bit)` pair corresponding to flat bit position `pos` among the first `k`
fields. -/
@[expose] def findFieldAux {m : ℕ} (w : Fin m → ℕ) :
    (k : ℕ) → k ≤ m → ℕ → Option (Σ i : Fin m, Fin (w i))
  | 0, _, _ => none
  | k + 1, hk, pos =>
    let i : Fin m := ⟨k, by omega⟩
    let start := prefixSum w k
    if hge : start ≤ pos then
      if hlt : pos - start < w i then some ⟨i, ⟨pos - start, hlt⟩⟩ else none
    else findFieldAux w k (by omega) pos

private theorem findFieldAux_fieldPos {m : ℕ} (w : Fin m → ℕ) (k : ℕ) (hk : k ≤ m)
    (i : Fin m) (hi : i.val < k) (j : Fin (w i)) :
    findFieldAux w k hk (fieldPos w i j) = some ⟨i, j⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [findFieldAux]
    by_cases heq : i.val = k
    · rcases i with ⟨iv, hiv⟩
      dsimp at heq
      subst heq
      have hge : prefixSum w iv ≤ fieldPos w ⟨iv, hiv⟩ j := by simp [fieldPos]
      have hlt : fieldPos w ⟨iv, hiv⟩ j - prefixSum w iv < w ⟨iv, hiv⟩ := by
        simp [fieldPos]
      simp only [hge, ↓reduceDIte, hlt]
      congr 2
      ext
      simp [fieldPos]
    · have hlt_k : i.val < k := by omega
      have hlt_start : fieldPos w i j < prefixSum w k := by
        have h1 : prefixSum w (i.val + 1) = prefixSum w i.val + w i := by
          simp [prefixSum, i.isLt]
        have h2 := prefixSum_mono w (show i.val + 1 ≤ k by omega)
        simp only [fieldPos]
        omega
      have hnge : ¬ prefixSum w k ≤ fieldPos w i j := by omega
      simp only [hnge, ↓reduceDIte]
      exact ih (by omega) hlt_k

private theorem findFieldAux_eq_some_of_lt {m : ℕ} (w : Fin m → ℕ) (k : ℕ) (hk : k ≤ m)
    (pos : ℕ) (hpos : pos < prefixSum w k) :
    ∃ p : Σ i : Fin m, Fin (w i),
      findFieldAux w k hk pos = some p ∧ fieldPos w p.1 p.2 = pos := by
  induction k with
  | zero => simp [prefixSum] at hpos
  | succ k ih =>
    have hlt_m : k < m := by omega
    have hps : prefixSum w (k + 1) = prefixSum w k + w ⟨k, hlt_m⟩ := by
      simp [prefixSum, hlt_m]
    simp only [findFieldAux]
    by_cases hge : prefixSum w k ≤ pos
    · have hlt : pos - prefixSum w k < w ⟨k, hlt_m⟩ := by omega
      simp only [hge, ↓reduceDIte, hlt]
      exact ⟨⟨⟨k, hlt_m⟩, ⟨pos - prefixSum w k, hlt⟩⟩, rfl, by simp [fieldPos]; omega⟩
    · simp only [hge, ↓reduceDIte]
      exact ih (by omega) (by omega)

/-- Bit-packing map from a NetKAT packet `π : (i : Fin m) → Val i` into a width-`(∑ w_i)`
MatchKAT packet using binary embeddings `bin : ∀ i, Val i ↪ Packet (w i)`. -/
@[expose] def packPacket {m : ℕ} {Val : Fin m → Type} (w : Fin m → ℕ)
    (bin : ∀ i, Val i ↪ Packet (w i)) (π : NetKATPkt Val) : Packet (totalWidth w) :=
  fun pos =>
    match findFieldAux w m le_rfl pos.val with
    | some ⟨i, j⟩ => bin i (π i) j
    | none => false

theorem packPacket_fieldPos {m : ℕ} {Val : Fin m → Type} (w : Fin m → ℕ)
    (bin : ∀ i, Val i ↪ Packet (w i)) (π : NetKATPkt Val) (i : Fin m) (j : Fin (w i)) :
    packPacket w bin π ⟨fieldPos w i j, fieldPos_lt_totalWidth w i j⟩ = bin i (π i) j := by
  simp [packPacket, findFieldAux_fieldPos w m le_rfl i i.isLt j]

theorem packPacket_injective {m : ℕ} {Val : Fin m → Type} (w : Fin m → ℕ)
    (bin : ∀ i, Val i ↪ Packet (w i)) :
    Function.Injective (packPacket w bin) := by
  intro π₁ π₂ h
  funext i
  apply (bin i).injective
  funext j
  have hp := congrFun h ⟨fieldPos w i j, fieldPos_lt_totalWidth w i j⟩
  simpa [packPacket_fieldPos] using hp

/-- Translation `⌊b⌋` of a finite-domain NetKAT test into a width-`(totalWidth w)` MatchExpr
(`main.tex:718-735`). -/
@[expose] def netkatTestToMatchExpr {m : ℕ} {Val : Fin m → Type} (w : Fin m → ℕ)
    (bin : ∀ i, Val i ↪ Packet (w i)) : NetKATTest Val → MatchExpr
  | .zero => .bot (totalWidth w)
  | .one => .top (totalWidth w)
  | .eq i v =>
      MatchExpr.interList (totalWidth w)
        ((List.finRange (w i)).map fun j => .bitTest (totalWidth w) (fieldPos w i j) (bin i v j))
  | .add b₁ b₂ => .add (netkatTestToMatchExpr w bin b₁) (netkatTestToMatchExpr w bin b₂)
  | .mul b₁ b₂ => .inter (netkatTestToMatchExpr w bin b₁) (netkatTestToMatchExpr w bin b₂)
  | .compl b => .compl (netkatTestToMatchExpr w bin b)

/-- Forgetful translation `⌊e⌋` of a finite-domain NetKAT term into a width-`(totalWidth w)`
MatchKAT term (`main.tex:718-739`). -/
@[expose] def netkatToMatchKAT {m : ℕ} {Val : Fin m → Type} (w : Fin m → ℕ)
    (bin : ∀ i, Val i ↪ Packet (w i)) : NetKAT Val → MatchKAT
  | .test b => .test (netkatTestToMatchExpr w bin b)
  | .assign i v =>
      MatchKAT.prodList (totalWidth w)
        ((List.finRange (w i)).map fun j => .assign (fieldPos w i j) (bin i v j))
  | .dup => .top (totalWidth w)
  | .add p q => .add (netkatToMatchKAT w bin p) (netkatToMatchKAT w bin q)
  | .mul p q => .mul (netkatToMatchKAT w bin p) (netkatToMatchKAT w bin q)
  | .star p => .star (netkatToMatchKAT w bin p)

theorem netkatTestToMatchExpr_wellFormed_and_width {m : ℕ} {Val : Fin m → Type} (w : Fin m → ℕ)
    (bin : ∀ i, Val i ↪ Packet (w i)) (b : NetKATTest Val) :
    (netkatTestToMatchExpr w bin b).WellFormed ∧
      (netkatTestToMatchExpr w bin b).width = totalWidth w := by
  induction b with
  | zero => exact ⟨trivial, rfl⟩
  | one => exact ⟨MatchExpr.wellFormed_top _, MatchExpr.width_top _⟩
  | eq i v =>
    have hwf : ∀ e ∈ (List.finRange (w i)).map (fun j =>
        MatchExpr.bitTest (totalWidth w) (fieldPos w i j) (bin i v j)), e.WellFormed := by
      intro e he; rcases List.mem_map.mp he with ⟨j, _, rfl⟩
      exact MatchExpr.wellFormed_bitTest _ _ _
    have hw : ∀ e ∈ (List.finRange (w i)).map (fun j =>
        MatchExpr.bitTest (totalWidth w) (fieldPos w i j) (bin i v j)), e.width = totalWidth w := by
      intro e he; rcases List.mem_map.mp he with ⟨j, _, rfl⟩
      exact MatchExpr.width_bitTest (fieldPos_lt_totalWidth w i j) _
    exact ⟨MatchExpr.wellFormed_interList _ _ hwf hw, MatchExpr.width_interList _ _ hw⟩
  | add _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1, ih₁.2.trans ih₂.2.symm⟩, ih₁.2⟩
  | mul _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1, ih₁.2.trans ih₂.2.symm⟩, ih₁.2⟩
  | compl _ ih => exact ih

theorem netkatToMatchKAT_wellFormed {m : ℕ} {Val : Fin m → Type} (w : Fin m → ℕ)
    (bin : ∀ i, Val i ↪ Packet (w i)) (e : NetKAT Val) :
    (netkatToMatchKAT w bin e).WellFormed (totalWidth w) := by
  induction e with
  | test b => exact netkatTestToMatchExpr_wellFormed_and_width w bin b
  | assign i v =>
    refine MatchKAT.wellFormed_prodList _ _ (fun p hp => ?_)
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
    exact fieldPos_lt_totalWidth w i j
  | dup => exact MatchKAT.wellFormed_top _
  | add _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | mul _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | star _ ihp => exact ihp

private theorem mem_evalFin_netkatTestToMatchExpr {m : ℕ} {Val : Fin m → Type} (w : Fin m → ℕ)
    (bin : ∀ i, Val i ↪ Packet (w i)) (b : NetKATTest Val) (π : NetKATPkt Val) :
    packPacket w bin π ∈ (netkatTestToMatchExpr w bin b).evalFin (totalWidth w) ↔
      evalNetKATTest b π := by
  induction b with
  | zero =>
    simp [netkatTestToMatchExpr]
  | one =>
    simp [netkatTestToMatchExpr]
  | eq i v =>
    simp only [netkatTestToMatchExpr, MatchExpr.mem_evalFin, MatchExpr.mem_eval_interList,
      List.length_ofFn, true_and, List.mem_map, List.mem_finRange,
      forall_exists_index, forall_apply_eq_imp_iff, evalNetKATTest_eq]
    constructor
    · intro hall
      apply (bin i).injective
      funext j
      have hj := hall j
      have hbit := (MatchExpr.mem_eval_bitTest (fieldPos_lt_totalWidth w i j) (bin i v j)
        (List.ofFn (packPacket w bin π))).mp hj
      have hget : packPacket w bin π ⟨fieldPos w i j, fieldPos_lt_totalWidth w i j⟩ =
          bin i v j := by
        simpa using hbit.2
      rwa [packPacket_fieldPos] at hget
    · intro hEq j
      refine (MatchExpr.mem_eval_bitTest (fieldPos_lt_totalWidth w i j) (bin i v j)
        (List.ofFn (packPacket w bin π))).mpr ⟨List.length_ofFn, ?_⟩
      simp [packPacket_fieldPos, hEq]
  | add b₁ b₂ ih₁ ih₂ =>
    simp only [netkatTestToMatchExpr, MatchExpr.mem_evalFin, MatchExpr.eval_add, Set.mem_union,
      evalNetKATTest_add]
    exact or_congr ih₁ ih₂
  | mul b₁ b₂ ih₁ ih₂ =>
    simp only [netkatTestToMatchExpr, MatchExpr.mem_evalFin, MatchExpr.eval_inter,
      Set.mem_inter_iff, evalNetKATTest_mul]
    exact and_congr ih₁ ih₂
  | compl b ih =>
    have hw := (netkatTestToMatchExpr_wellFormed_and_width w bin b).2
    simp only [netkatTestToMatchExpr, MatchExpr.mem_evalFin, MatchExpr.eval_compl, Set.mem_sdiff,
      Set.mem_ofPred_eq, List.length_ofFn, hw, true_and, evalNetKATTest_compl]
    exact not_congr ih

private theorem evalMatchKAT_assign_list {n : ℕ} (l : List (ℕ × Bool))
    (hl : ∀ p ∈ l, p.1 < n) (σ : Packet n) :
    evalMatchKAT n (MatchKAT.prodList n (l.map fun p => .assign p.1 p.2)) {σ} =
      { l.foldl (fun acc p =>
          if h : p.1 < n then Function.update acc ⟨p.1, h⟩ p.2 else acc) σ } := by
  induction l generalizing σ with
  | nil => simp
  | cons p ps ih =>
    have hp : p.1 < n := hl p (by simp)
    have hps : ∀ q ∈ ps, q.1 < n := fun q hq => hl q (by simp [hq])
    simp only [List.map_cons, MatchKAT.prodList_cons, evalMatchKAT_mul, evalMatchKAT_assign,
      hp, ↓reduceDIte, Set.image_singleton, List.foldl_cons]
    exact ih hps (Function.update σ ⟨p.1, hp⟩ p.2)

private theorem evalMatchKAT_netkatToMatchKAT_assign {m : ℕ} {Val : Fin m → Type}
    (w : Fin m → ℕ) (bin : ∀ i, Val i ↪ Packet (w i))
    (i : Fin m) (v : Val i) (π : NetKATPkt Val) :
    evalMatchKAT (totalWidth w) (netkatToMatchKAT w bin (.assign i v)) {packPacket w bin π} =
      {packPacket w bin (Function.update π i v)} := by
  classical
  let pairs : List (ℕ × Bool) := (List.finRange (w i)).map fun j => (fieldPos w i j, bin i v j)
  have hmap : (List.finRange (w i)).map (fun j => MatchKAT.assign (fieldPos w i j) (bin i v j)) =
      pairs.map (fun p => MatchKAT.assign p.1 p.2) := by
    simp [pairs, List.map_map, Function.comp_def]
  have hlt : ∀ p ∈ pairs, p.1 < totalWidth w := by
    intro p hp; rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
    exact fieldPos_lt_totalWidth w i j
  change evalMatchKAT (totalWidth w)
    (MatchKAT.prodList (totalWidth w)
      ((List.finRange (w i)).map fun j => .assign (fieldPos w i j) (bin i v j)))
    {packPacket w bin π} = _
  rw [hmap, evalMatchKAT_assign_list pairs hlt (packPacket w bin π)]
  congr 1
  have hfold : ∀ (js : List (Fin (w i))) (acc : Packet (totalWidth w))
      (pos : Fin (totalWidth w)),
      (js.map fun j => (fieldPos w i j, bin i v j)).foldl
        (fun a p => if h : p.1 < totalWidth w then Function.update a ⟨p.1, h⟩ p.2 else a) acc
        pos =
      if hpos : ∃ j ∈ js, fieldPos w i j = pos.val then
        bin i v ⟨pos.val - prefixSum w i.val, by
          rcases hpos with ⟨j, _, hj⟩
          simp only [fieldPos] at hj
          omega⟩
      else acc pos := by
    intro js
    induction js with
    | nil =>
      intro acc pos
      simp
    | cons j js ih =>
      intro acc pos
      simp only [List.map_cons, List.foldl_cons, fieldPos_lt_totalWidth w i j, ↓reduceDIte]
      rw [ih (Function.update acc ⟨fieldPos w i j, fieldPos_lt_totalWidth w i j⟩ (bin i v j)) pos]
      by_cases hex : ∃ j' ∈ js, fieldPos w i j' = pos.val
      · have hex' : ∃ j' ∈ j :: js, fieldPos w i j' = pos.val := by
          rcases hex with ⟨j', hj', heq⟩; exact ⟨j', List.mem_cons_of_mem j hj', heq⟩
        simp only [hex, hex', ↓reduceDIte]
      · simp only [hex, ↓reduceDIte]
        by_cases hpos : fieldPos w i j = pos.val
        · have hex' : ∃ j' ∈ j :: js, fieldPos w i j' = pos.val :=
            ⟨j, List.mem_cons_self, hpos⟩
          have hfin : pos = ⟨fieldPos w i j, fieldPos_lt_totalWidth w i j⟩ := Fin.ext hpos.symm
          simp only [hex', ↓reduceDIte]
          conv_lhs => rw [hfin]
          rw [Function.update_self]
          exact congrArg (bin i v) (Fin.ext (by dsimp [fieldPos] at hpos ⊢; omega))
        · have hnex' : ¬ ∃ j' ∈ j :: js, fieldPos w i j' = pos.val := by
            rintro ⟨j', hj', heq⟩
            rcases List.mem_cons.mp hj' with rfl | hj'
            · exact hpos heq
            · exact hex ⟨j', hj', heq⟩
          have hne : pos ≠ ⟨fieldPos w i j, fieldPos_lt_totalWidth w i j⟩ := fun h =>
            hpos (congrArg Fin.val h).symm
          simp only [hnex', ↓reduceDIte, Function.update_of_ne hne]
  funext pos
  rw [hfold (List.finRange (w i)) (packPacket w bin π) pos]
  obtain ⟨⟨i', j'⟩, hfind, hpos_eq⟩ := findFieldAux_eq_some_of_lt w m le_rfl pos.val pos.isLt
  by_cases hi' : i' = i
  · subst hi'
    have hex : ∃ j ∈ List.finRange (w i'), fieldPos w i' j = pos.val :=
      ⟨j', List.mem_finRange j', hpos_eq⟩
    simp only [hex, ↓reduceDIte, packPacket, hfind, Function.update_self]
    exact congrArg (bin i' v) (Fin.ext (by dsimp [fieldPos] at hpos_eq ⊢; omega))
  · have hnex : ¬ ∃ j ∈ List.finRange (w i), fieldPos w i j = pos.val := by
      rintro ⟨j, _, hj⟩
      have hfind2 := findFieldAux_fieldPos w m le_rfl i i.isLt j
      rw [hj, hfind] at hfind2
      have hinj : (⟨i', j'⟩ : Σ k : Fin m, Fin (w k)) = ⟨i, j⟩ := Option.some.inj hfind2
      exact hi' (congrArg Sigma.fst hinj)
    simp only [hnex, ↓reduceDIte, packPacket, hfind, Function.update_of_ne hi']

/-- Theorem 10 (`thm:netkat-to-matchkat`, `main.tex:740-742`): for any finite-domain NetKAT term
`e` with binary field embeddings `bin : ∀ i, Val i ↪ Packet (w i)` and any packet history `h`,
`pack '' hd[⟦e⟧(h)] = ⟦⌊e⌋⟧({pack (hd h)})`. -/
theorem thm_netkat_to_matchkat {m : ℕ} {Val : Fin m → Type} [∀ i, DecidableEq (Val i)]
    (w : Fin m → ℕ) (bin : ∀ i, Val i ↪ Packet (w i))
    (e : NetKAT Val) (h : PacketHistory (NetKATPkt Val)) :
    packPacket w bin '' hdSet (evalNetKAT e h) =
      evalMatchKAT (totalWidth w) (netkatToMatchKAT w bin e) {packPacket w bin h.head} := by
  induction e generalizing h with
  | test b =>
    ext x
    simp only [mem_hdSet_iff, evalNetKAT_test, netkatToMatchKAT, evalMatchKAT_test,
      Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨h', ⟨hh', hb⟩, rfl⟩, rfl⟩
      subst h'
      exact ⟨rfl, (mem_evalFin_netkatTestToMatchExpr w bin b h.head).mpr hb⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨h.head, ⟨h, ⟨rfl, (mem_evalFin_netkatTestToMatchExpr w bin b h.head).mp hb⟩, rfl⟩,
        rfl⟩
  | assign i v =>
    rw [evalMatchKAT_netkatToMatchKAT_assign w bin i v h.head]
    ext x
    simp
  | dup =>
    ext x
    simp [netkatToMatchKAT]
  | add p q ihp ihq =>
    simp only [evalNetKAT_add, hdSet_union, Set.image_union, netkatToMatchKAT, evalMatchKAT_add]
    rw [ihp h, ihq h]
  | mul p q ihp ihq =>
    ext x
    simp only [netkatToMatchKAT, evalMatchKAT_mul]
    rw [← ihp h, evalMatchKAT_eq_biUnion]
    simp only [mem_hdSet_iff, evalNetKAT_mul, mem_kleisliComp_iff, Set.mem_image,
      Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩, rfl⟩
      refine ⟨packPacket w bin h₁.head, ⟨h₁.head, ⟨h₁, hh₁, rfl⟩, rfl⟩, ?_⟩
      rw [← ihq h₁]
      exact ⟨h₂.head, ⟨h₂, hh₂, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨h₁, hh₁, rfl⟩, rfl⟩, hx⟩
      rw [← ihq h₁] at hx
      rcases hx with ⟨_, ⟨h₂, hh₂, rfl⟩, rfl⟩
      exact ⟨h₂.head, ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩, rfl⟩
  | star p ihp =>
    have hpow : ∀ k (h₀ : PacketHistory (NetKATPkt Val)),
        packPacket w bin '' hdSet (kleisliPow (evalNetKAT p) k h₀) =
        (evalMatchKAT (totalWidth w) (netkatToMatchKAT w bin p))^[k]
          {packPacket w bin h₀.head} := by
      intro k
      induction k with
      | zero =>
        intro h₀; ext x
        simp
      | succ k ihk =>
        intro h₀; ext x
        rw [Function.iterate_succ_apply, ← ihp h₀]
        have hbi : (evalMatchKAT (totalWidth w) (netkatToMatchKAT w bin p))^[k]
            (packPacket w bin '' hdSet (evalNetKAT p h₀)) =
            ⋃ y ∈ packPacket w bin '' hdSet (evalNetKAT p h₀),
              (evalMatchKAT (totalWidth w) (netkatToMatchKAT w bin p))^[k] {y} := by
          rw [← evalMatchKAT_pow, evalMatchKAT_eq_biUnion]
          exact Set.iUnion_congr fun y => Set.iUnion_congr fun _ => evalMatchKAT_pow ..
        rw [hbi]
        simp only [kleisliPow_succ, mem_kleisliComp_iff, mem_hdSet_iff, Set.mem_image,
          Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨_, ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩, rfl⟩
          refine ⟨packPacket w bin h₁.head, ⟨h₁.head, ⟨h₁, hh₁, rfl⟩, rfl⟩, ?_⟩
          rw [← ihk h₁]
          exact ⟨h₂.head, ⟨h₂, hh₂, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨h₁, hh₁, rfl⟩, rfl⟩, hx⟩
          rw [← ihk h₁] at hx
          rcases hx with ⟨_, ⟨h₂, hh₂, rfl⟩, rfl⟩
          exact ⟨h₂.head, ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩, rfl⟩
    ext x
    simp only [mem_hdSet_iff, evalNetKAT_star, netkatToMatchKAT, evalMatchKAT_star,
      Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨h', ⟨k, hh'⟩, rfl⟩, rfl⟩
      refine ⟨k, ?_⟩
      rw [← hpow k h]
      exact ⟨h'.head, ⟨h', hh', rfl⟩, rfl⟩
    · rintro ⟨k, hk⟩
      rw [← hpow k h] at hk
      rcases hk with ⟨_, ⟨h', hh', rfl⟩, rfl⟩
      exact ⟨h'.head, ⟨h', ⟨k, hh'⟩, rfl⟩, rfl⟩

/-! ### 1-Bit Binary NetKAT to MatchKAT Specialization -/

/-- Direct 1-bit specialization of `⌊b⌋` for binary `n`-field NetKAT tests. -/
@[expose] def binaryNetKATTestToMatchExpr (n : ℕ) :
    NetKATTest (fun _ : Fin n => Bool) → MatchExpr
  | .zero => .bot n
  | .one => .top n
  | .eq i b => .bitTest n i.val b
  | .add b₁ b₂ => .add (binaryNetKATTestToMatchExpr n b₁) (binaryNetKATTestToMatchExpr n b₂)
  | .mul b₁ b₂ => .inter (binaryNetKATTestToMatchExpr n b₁) (binaryNetKATTestToMatchExpr n b₂)
  | .compl b => .compl (binaryNetKATTestToMatchExpr n b)

@[simp] theorem binaryNetKATTestToMatchExpr_zero (n : ℕ) :
    binaryNetKATTestToMatchExpr n .zero = .bot n := rfl
@[simp] theorem binaryNetKATTestToMatchExpr_one (n : ℕ) :
    binaryNetKATTestToMatchExpr n .one = .top n := rfl
@[simp] theorem binaryNetKATTestToMatchExpr_eq (n : ℕ) (i : Fin n) (b : Bool) :
    binaryNetKATTestToMatchExpr n (.eq i b) = .bitTest n i.val b := rfl
@[simp] theorem binaryNetKATTestToMatchExpr_add (n : ℕ)
    (b₁ b₂ : NetKATTest (fun _ : Fin n => Bool)) :
    binaryNetKATTestToMatchExpr n (.add b₁ b₂) =
      .add (binaryNetKATTestToMatchExpr n b₁) (binaryNetKATTestToMatchExpr n b₂) := rfl
@[simp] theorem binaryNetKATTestToMatchExpr_mul (n : ℕ)
    (b₁ b₂ : NetKATTest (fun _ : Fin n => Bool)) :
    binaryNetKATTestToMatchExpr n (.mul b₁ b₂) =
      .inter (binaryNetKATTestToMatchExpr n b₁) (binaryNetKATTestToMatchExpr n b₂) := rfl
@[simp] theorem binaryNetKATTestToMatchExpr_compl (n : ℕ)
    (b : NetKATTest (fun _ : Fin n => Bool)) :
    binaryNetKATTestToMatchExpr n (.compl b) = .compl (binaryNetKATTestToMatchExpr n b) := rfl

/-- Direct 1-bit specialization of `⌊e⌋` for binary `n`-field NetKAT terms (`main.tex:718-739`). -/
@[expose] def binaryNetKATToMatchKAT (n : ℕ) : NetKAT (fun _ : Fin n => Bool) → MatchKAT
  | .test b => .test (binaryNetKATTestToMatchExpr n b)
  | .assign i b => .assign i.val b
  | .dup => .top n
  | .add p q => .add (binaryNetKATToMatchKAT n p) (binaryNetKATToMatchKAT n q)
  | .mul p q => .mul (binaryNetKATToMatchKAT n p) (binaryNetKATToMatchKAT n q)
  | .star p => .star (binaryNetKATToMatchKAT n p)

@[simp] theorem binaryNetKATToMatchKAT_test (n : ℕ) (b : NetKATTest (fun _ : Fin n => Bool)) :
    binaryNetKATToMatchKAT n (.test b) = .test (binaryNetKATTestToMatchExpr n b) := rfl
@[simp] theorem binaryNetKATToMatchKAT_assign (n : ℕ) (i : Fin n) (b : Bool) :
    binaryNetKATToMatchKAT n (.assign i b) = .assign i.val b := rfl
@[simp] theorem binaryNetKATToMatchKAT_dup (n : ℕ) :
    binaryNetKATToMatchKAT n .dup = .top n := rfl
@[simp] theorem binaryNetKATToMatchKAT_add (n : ℕ) (p q : NetKAT (fun _ : Fin n => Bool)) :
    binaryNetKATToMatchKAT n (.add p q) =
      .add (binaryNetKATToMatchKAT n p) (binaryNetKATToMatchKAT n q) := rfl
@[simp] theorem binaryNetKATToMatchKAT_mul (n : ℕ) (p q : NetKAT (fun _ : Fin n => Bool)) :
    binaryNetKATToMatchKAT n (.mul p q) =
      .mul (binaryNetKATToMatchKAT n p) (binaryNetKATToMatchKAT n q) := rfl
@[simp] theorem binaryNetKATToMatchKAT_star (n : ℕ) (p : NetKAT (fun _ : Fin n => Bool)) :
    binaryNetKATToMatchKAT n (.star p) = .star (binaryNetKATToMatchKAT n p) := rfl

theorem binaryNetKATTestToMatchExpr_wellFormed_and_width (n : ℕ)
    (b : NetKATTest (fun _ : Fin n => Bool)) :
    (binaryNetKATTestToMatchExpr n b).WellFormed ∧
      (binaryNetKATTestToMatchExpr n b).width = n := by
  induction b with
  | zero => exact ⟨trivial, rfl⟩
  | one => exact ⟨MatchExpr.wellFormed_top n, MatchExpr.width_top n⟩
  | eq i b => exact ⟨MatchExpr.wellFormed_bitTest n i.val b, MatchExpr.width_bitTest i.isLt b⟩
  | add _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1, ih₁.2.trans ih₂.2.symm⟩, ih₁.2⟩
  | mul _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1, ih₁.2.trans ih₂.2.symm⟩, ih₁.2⟩
  | compl _ ih => exact ih

theorem binaryNetKATToMatchKAT_wellFormed (n : ℕ) (e : NetKAT (fun _ : Fin n => Bool)) :
    (binaryNetKATToMatchKAT n e).WellFormed n := by
  induction e with
  | test b => exact binaryNetKATTestToMatchExpr_wellFormed_and_width n b
  | assign i _ => exact i.isLt
  | dup => exact MatchKAT.wellFormed_top n
  | add _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | mul _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | star _ ihp => exact ihp

private theorem mem_evalFin_binaryNetKATTestToMatchExpr (n : ℕ)
    (b : NetKATTest (fun _ : Fin n => Bool)) (π : Packet n) :
    π ∈ (binaryNetKATTestToMatchExpr n b).evalFin n ↔ evalNetKATTest b π := by
  induction b with
  | zero => simp [binaryNetKATTestToMatchExpr]
  | one => simp [binaryNetKATTestToMatchExpr]
  | eq i b =>
    simp [binaryNetKATTestToMatchExpr, MatchExpr.mem_evalFin_bitTest i.isLt]
  | add b₁ b₂ ih₁ ih₂ =>
    simp only [binaryNetKATTestToMatchExpr, MatchExpr.mem_evalFin, MatchExpr.eval_add,
      Set.mem_union, evalNetKATTest_add]
    exact or_congr ih₁ ih₂
  | mul b₁ b₂ ih₁ ih₂ =>
    simp only [binaryNetKATTestToMatchExpr, MatchExpr.mem_evalFin, MatchExpr.eval_inter,
      Set.mem_inter_iff, evalNetKATTest_mul]
    exact and_congr ih₁ ih₂
  | compl b ih =>
    have hw := (binaryNetKATTestToMatchExpr_wellFormed_and_width n b).2
    simp only [binaryNetKATTestToMatchExpr, MatchExpr.mem_evalFin, MatchExpr.eval_compl,
      Set.mem_sdiff, Set.mem_ofPred_eq, List.length_ofFn, hw, true_and, evalNetKATTest_compl]
    exact not_congr ih

/-- Theorem 10 (1-bit binary specialization, `main.tex:740-742`): for any binary `n`-field NetKAT
term `e` and packet history `h`, `hd[⟦e⟧(h)] = ⟦⌊e⌋⟧({hd h})`. -/
theorem thm_netkat_to_matchkat_binary {n : ℕ} (e : NetKAT (fun _ : Fin n => Bool))
    (h : PacketHistory (Packet n)) :
    hdSet (evalNetKAT e h) = evalMatchKAT n (binaryNetKATToMatchKAT n e) {h.head} := by
  induction e generalizing h with
  | test b =>
    ext x
    simp only [mem_hdSet_iff, evalNetKAT_test, binaryNetKATToMatchKAT, evalMatchKAT_test,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_singleton_iff]
    rw [mem_evalFin_binaryNetKATTestToMatchExpr]
    constructor
    · rintro ⟨_, ⟨rfl, hb⟩, rfl⟩; exact ⟨rfl, hb⟩
    · rintro ⟨rfl, hb⟩; exact ⟨h, ⟨rfl, hb⟩, rfl⟩
  | assign i b =>
    ext x
    simp [binaryNetKATToMatchKAT, i.isLt]
  | dup =>
    ext x
    simp [binaryNetKATToMatchKAT]
  | add p q ihp ihq =>
    simp only [evalNetKAT_add, hdSet_union, binaryNetKATToMatchKAT, evalMatchKAT_add]
    rw [ihp h, ihq h]
  | mul p q ihp ihq =>
    ext x
    simp only [binaryNetKATToMatchKAT, evalMatchKAT_mul]
    rw [← ihp h, evalMatchKAT_eq_biUnion]
    simp only [mem_hdSet_iff, evalNetKAT_mul, mem_kleisliComp_iff, Set.mem_iUnion,
      exists_prop]
    constructor
    · rintro ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩
      refine ⟨h₁.head, ⟨h₁, hh₁, rfl⟩, ?_⟩
      rw [← ihq h₁]; exact ⟨h₂, hh₂, rfl⟩
    · rintro ⟨_, ⟨h₁, hh₁, rfl⟩, hx⟩
      rw [← ihq h₁] at hx
      rcases hx with ⟨h₂, hh₂, rfl⟩
      exact ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩
  | star p ihp =>
    have hpow : ∀ k (h₀ : PacketHistory (Packet n)),
        hdSet (kleisliPow (evalNetKAT p) k h₀) =
        (evalMatchKAT n (binaryNetKATToMatchKAT n p))^[k] {h₀.head} := by
      intro k
      induction k with
      | zero => intro h₀; ext x; simp
      | succ k ihk =>
        intro h₀; ext x
        rw [Function.iterate_succ_apply, ← ihp h₀]
        have hbi : (evalMatchKAT n (binaryNetKATToMatchKAT n p))^[k] (hdSet (evalNetKAT p h₀)) =
            ⋃ y ∈ hdSet (evalNetKAT p h₀),
              (evalMatchKAT n (binaryNetKATToMatchKAT n p))^[k] {y} := by
          rw [← evalMatchKAT_pow, evalMatchKAT_eq_biUnion]
          exact Set.iUnion_congr fun y => Set.iUnion_congr fun _ => evalMatchKAT_pow ..
        rw [hbi]
        simp only [kleisliPow_succ, mem_kleisliComp_iff, mem_hdSet_iff, Set.mem_iUnion,
          exists_prop]
        constructor
        · rintro ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩
          refine ⟨h₁.head, ⟨h₁, hh₁, rfl⟩, ?_⟩
          rw [← ihk h₁]; exact ⟨h₂, hh₂, rfl⟩
        · rintro ⟨_, ⟨h₁, hh₁, rfl⟩, hx⟩
          rw [← ihk h₁] at hx
          rcases hx with ⟨h₂, hh₂, rfl⟩
          exact ⟨h₂, ⟨h₁, hh₁, hh₂⟩, rfl⟩
    ext x
    simp only [mem_hdSet_iff, evalNetKAT_star, binaryNetKATToMatchKAT, evalMatchKAT_star,
      Set.mem_iUnion]
    constructor
    · rintro ⟨h', ⟨k, hh'⟩, rfl⟩
      refine ⟨k, ?_⟩
      rw [← hpow k h]; exact ⟨h', hh', rfl⟩
    · rintro ⟨k, hk⟩
      rw [← hpow k h] at hk
      rcases hk with ⟨h', hh', rfl⟩
      exact ⟨h', ⟨k, hh'⟩, rfl⟩

/-! ### Section 5.0: Lemmas 11–12, Theorem 13, and `dup`-Free NetKAT Completeness -/

/-- Lemma 11 (`lem:to-from-lemma`, `main.tex:775-777, 880-899`): for any well-formed MatchKAT
term `e`, `⟦e⟧ = ⟦⌊⌈e⌉⌋⟧`. -/
theorem lem_to_from_lemma {n : ℕ} {e : MatchKAT} (he : e.WellFormed n) :
    evalMatchKAT n e = evalMatchKAT n (binaryNetKATToMatchKAT n (matchKATToNetKAT n e)) := by
  funext P
  rw [thm_matchkat_to_netkat he P, evalMatchKAT_eq_biUnion n (binaryNetKATToMatchKAT n _)]
  exact Set.iUnion_congr fun π => Set.iUnion_congr fun _ =>
    thm_netkat_to_matchkat_binary (matchKATToNetKAT n e) (PacketHistory.singleton π)

/-! #### Syntactic Axiom Translation (`MatchKATEquiv → NetKATEquiv`) -/

private theorem nkt_zero_add {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    (a : NetKATTest Val) : NetKATTestEquiv (.add .zero a) a :=
  (NetKATTestEquiv.add_comm .zero a).trans (NetKATTestEquiv.add_zero a)

private theorem nkt_one_mul {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    (a : NetKATTest Val) : NetKATTestEquiv (.mul .one a) a :=
  (NetKATTestEquiv.mul_comm .one a).trans (NetKATTestEquiv.mul_one a)

private theorem nkt_mul_zero {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    (a : NetKATTest Val) : NetKATTestEquiv (.mul a .zero) .zero := by
  have h1 := NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl a)
    (NetKATTestEquiv.mul_compl a).symm
  have h2 := (NetKATTestEquiv.mul_assoc a a (.compl a)).symm
  have h3 := NetKATTestEquiv.mul_congr (NetKATTestEquiv.mul_idem a)
    (NetKATTestEquiv.refl (.compl a))
  exact h1.trans (h2.trans (h3.trans (NetKATTestEquiv.mul_compl a)))

private theorem nkt_zero_mul {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    (a : NetKATTest Val) : NetKATTestEquiv (.mul .zero a) .zero :=
  (NetKATTestEquiv.mul_comm .zero a).trans (nkt_mul_zero a)

private theorem nkt_add_one {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    (a : NetKATTest Val) : NetKATTestEquiv (.add a .one) .one := by
  have h1 := NetKATTestEquiv.add_congr (NetKATTestEquiv.refl a) (NetKATTestEquiv.add_compl a).symm
  have h2 := (NetKATTestEquiv.add_assoc a a (.compl a)).symm
  have h3 := NetKATTestEquiv.add_congr (NetKATTestEquiv.add_idem a)
    (NetKATTestEquiv.refl (.compl a))
  exact h1.trans (h2.trans (h3.trans (NetKATTestEquiv.add_compl a)))

private theorem nkt_add_mul_right {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    (a b c : NetKATTest Val) :
    NetKATTestEquiv (.mul (.add a b) c) (.add (.mul a c) (.mul b c)) :=
  (NetKATTestEquiv.mul_comm _ c).trans
    ((NetKATTestEquiv.mul_add_distrib c a b).trans
      (NetKATTestEquiv.add_congr (NetKATTestEquiv.mul_comm c a) (NetKATTestEquiv.mul_comm c b)))

private theorem nkt_compl_unique {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    {a b : NetKATTest Val} (hsum : NetKATTestEquiv (.add a b) .one)
    (hmul : NetKATTestEquiv (.mul a b) .zero) : NetKATTestEquiv (.compl a) b := by
  have s1 : NetKATTestEquiv (.compl a) (.mul (.compl a) b) :=
    (NetKATTestEquiv.mul_one (.compl a)).symm.trans
      ((NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl (.compl a)) hsum.symm).trans
        ((NetKATTestEquiv.mul_add_distrib (.compl a) a b).trans
          ((NetKATTestEquiv.add_congr
              ((NetKATTestEquiv.mul_comm (.compl a) a).trans (NetKATTestEquiv.mul_compl a))
              (NetKATTestEquiv.refl _)).trans
            (nkt_zero_add _))))
  have s2 : NetKATTestEquiv b (.mul (.compl a) b) :=
    (NetKATTestEquiv.mul_one b).symm.trans
      ((NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl b) (NetKATTestEquiv.add_compl a).symm).trans
        ((NetKATTestEquiv.mul_add_distrib b a (.compl a)).trans
          ((NetKATTestEquiv.add_congr ((NetKATTestEquiv.mul_comm b a).trans hmul)
              (NetKATTestEquiv.mul_comm b (.compl a))).trans
            (nkt_zero_add _))))
  exact s1.trans s2.symm

private theorem nkt_compl_mul {m : ℕ} {Val : Fin m → Type} [∀ i, Fintype (Val i)]
    (a b : NetKATTest Val) :
    NetKATTestEquiv (.compl (.mul a b)) (.add (.compl a) (.compl b)) := by
  refine nkt_compl_unique ?_ ?_
  · have h1 := NetKATTestEquiv.add_comm (.mul a b) (.add (.compl a) (.compl b))
    have h2 := NetKATTestEquiv.add_mul_distrib (.add (.compl a) (.compl b)) a b
    have h3 : NetKATTestEquiv (.add (.add (.compl a) (.compl b)) a) .one :=
      (NetKATTestEquiv.add_assoc (.compl a) (.compl b) a).trans
        ((NetKATTestEquiv.add_congr (NetKATTestEquiv.refl _)
            (NetKATTestEquiv.add_comm (.compl b) a)).trans
          ((NetKATTestEquiv.add_assoc (.compl a) a (.compl b)).symm.trans
            ((NetKATTestEquiv.add_congr
                ((NetKATTestEquiv.add_comm (.compl a) a).trans (NetKATTestEquiv.add_compl a))
                (NetKATTestEquiv.refl _)).trans
              ((NetKATTestEquiv.add_comm .one _).trans (nkt_add_one _)))))
    have h4 : NetKATTestEquiv (.add (.add (.compl a) (.compl b)) b) .one :=
      (NetKATTestEquiv.add_assoc (.compl a) (.compl b) b).trans
        ((NetKATTestEquiv.add_congr (NetKATTestEquiv.refl _)
            ((NetKATTestEquiv.add_comm (.compl b) b).trans (NetKATTestEquiv.add_compl b))).trans
          (nkt_add_one _))
    exact h1.trans (h2.trans ((NetKATTestEquiv.mul_congr h3 h4).trans (NetKATTestEquiv.mul_one _)))
  · have h1 := NetKATTestEquiv.mul_add_distrib (.mul a b) (.compl a) (.compl b)
    have h2 : NetKATTestEquiv (.mul (.mul a b) (.compl a)) .zero :=
      (NetKATTestEquiv.mul_congr (NetKATTestEquiv.mul_comm a b) (NetKATTestEquiv.refl _)).trans
        ((NetKATTestEquiv.mul_assoc b a (.compl a)).trans
          ((NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl b) (NetKATTestEquiv.mul_compl a)).trans
            (nkt_mul_zero b)))
    have h3 : NetKATTestEquiv (.mul (.mul a b) (.compl b)) .zero :=
      (NetKATTestEquiv.mul_assoc a b (.compl b)).trans
        ((NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl a) (NetKATTestEquiv.mul_compl b)).trans
          (nkt_mul_zero a))
    exact h1.trans ((NetKATTestEquiv.add_congr h2 h3).trans (NetKATTestEquiv.add_zero _))

private theorem matchExprToNetKAT_top_equiv (n off w : ℕ) :
    NetKATTestEquiv (matchExprToNetKAT n off (.top w)) .one := by
  induction w generalizing off with
  | zero => exact NetKATTestEquiv.refl .one
  | succ w ih =>
    exact (NetKATTestEquiv.mul_congr (ih off) (NetKATTestEquiv.refl .one)).trans
      (NetKATTestEquiv.mul_one .one)

private theorem matchExprToNetKAT_bitTest_equiv {n i : ℕ} (hi : i < n) (b : Bool) :
    NetKATTestEquiv (matchExprToNetKAT n 0 (.bitTest n i b)) (.eq ⟨i, hi⟩ b) := by
  simp only [MatchExpr.bitTest_eq_concat, matchExprToNetKAT, MatchExpr.width_concat,
    MatchExpr.width_bit, MatchExpr.width_top, Nat.zero_add, hi, ↓reduceDIte]
  exact (NetKATTestEquiv.mul_congr
      ((NetKATTestEquiv.mul_congr (matchExprToNetKAT_top_equiv n 0 i)
          (NetKATTestEquiv.refl _)).trans (nkt_one_mul _))
      (matchExprToNetKAT_top_equiv n (i + 1) (n - 1 - i))).trans
    (NetKATTestEquiv.mul_one _)

private theorem matchExprEquiv_to_netKATTestEquiv {n off : ℕ} {a b : MatchExpr}
    (h : MatchExprEquiv a b) (hoff : off + a.width ≤ n) :
    NetKATTestEquiv (matchExprToNetKAT n off a) (matchExprToNetKAT n off b) := by
  induction h generalizing off with
  | refl _ => exact NetKATTestEquiv.refl _
  | symm h ih =>
    have hw := (MatchExprEquiv.wellFormed_and_width h).2.2
    exact (ih (by omega)).symm
  | trans h₁ _ ih₁ ih₂ =>
    have hw := (MatchExprEquiv.wellFormed_and_width h₁).2.2
    exact (ih₁ hoff).trans (ih₂ (by omega))
  | @concat_congr e₁ e₁' e₂ e₂' h₁ _ ih₁ ih₂ =>
    have hw₁ := (MatchExprEquiv.wellFormed_and_width h₁).2.2
    simp only [MatchExpr.width_concat] at hoff
    have hstep := NetKATTestEquiv.mul_congr (ih₁ (off := off) (by omega))
      (ih₂ (off := off + e₁.width) (by omega))
    simpa [matchExprToNetKAT, hw₁] using hstep
  | add_congr hw _ _ ih₁ ih₂ =>
    simp only [MatchExpr.width_add] at hoff
    exact NetKATTestEquiv.add_congr (ih₁ (off := off) hoff) (ih₂ (off := off) (by omega))
  | inter_congr hw _ _ ih₁ ih₂ =>
    simp only [MatchExpr.width_inter] at hoff
    exact NetKATTestEquiv.mul_congr (ih₁ (off := off) hoff) (ih₂ (off := off) (by omega))
  | compl_congr _ ih =>
    exact NetKATTestEquiv.compl_congr (ih (off := off) hoff)
  | add_comm _ _ _ => exact NetKATTestEquiv.add_comm _ _
  | add_assoc _ _ _ _ _ => exact NetKATTestEquiv.add_assoc _ _ _
  | add_bot _ => exact NetKATTestEquiv.add_zero _
  | add_idem _ => exact NetKATTestEquiv.add_idem _
  | inter_comm _ _ _ => exact NetKATTestEquiv.mul_comm _ _
  | inter_assoc _ _ _ _ _ => exact NetKATTestEquiv.mul_assoc _ _ _
  | inter_top _ =>
    exact (NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl _)
      (matchExprToNetKAT_top_equiv n off _)).trans (NetKATTestEquiv.mul_one _)
  | inter_idem _ => exact NetKATTestEquiv.mul_idem _
  | inter_add_distrib _ _ _ _ _ => exact NetKATTestEquiv.mul_add_distrib _ _ _
  | add_inter_distrib _ _ _ _ _ => exact NetKATTestEquiv.add_mul_distrib _ _ _
  | add_absorb _ _ _ => exact NetKATTestEquiv.add_absorb _ _
  | inter_absorb _ _ _ => exact NetKATTestEquiv.mul_absorb _ _
  | add_compl _ =>
    exact (NetKATTestEquiv.add_compl _).trans (matchExprToNetKAT_top_equiv n off _).symm
  | inter_compl _ => exact NetKATTestEquiv.mul_compl _
  | compl_zero =>
    have hlt : off < n := by simp at hoff; omega
    simp only [matchExprToNetKAT, hlt, ↓reduceDIte]
    have hsum : NetKATTestEquiv (Val := fun _ : Fin n => Bool)
        (.add (.eq ⟨off, hlt⟩ false) (.eq ⟨off, hlt⟩ true)) .one := by
      have hall := NetKATTestEquiv.pa_match_all (Val := fun _ : Fin n => Bool) ⟨off, hlt⟩
        [false, true] (fun b => by cases b <;> simp)
      simp only [List.map_cons, List.map_nil, NetKAT.testSumList_cons,
        NetKAT.testSumList_nil] at hall
      exact (NetKATTestEquiv.add_congr (NetKATTestEquiv.refl _)
        (NetKATTestEquiv.add_zero _).symm).trans hall
    exact nkt_compl_unique hsum
      (NetKATTestEquiv.pa_contra (Val := fun _ : Fin n => Bool) ⟨off, hlt⟩ Bool.false_ne_true)
  | one_add_zero =>
    have hlt : off < n := by simp at hoff; omega
    simp only [matchExprToNetKAT, hlt, ↓reduceDIte]
    have hall := NetKATTestEquiv.pa_match_all (Val := fun _ : Fin n => Bool) ⟨off, hlt⟩
      [true, false] (fun b => by cases b <;> simp)
    simp only [List.map_cons, List.map_nil, NetKAT.testSumList_cons,
        NetKAT.testSumList_nil] at hall
    exact (NetKATTestEquiv.add_congr (NetKATTestEquiv.refl _)
      (NetKATTestEquiv.add_zero _).symm).trans hall
  | one_inter_zero =>
    have hlt : off < n := by simp at hoff; omega
    simp only [matchExprToNetKAT, hlt, ↓reduceDIte]
    exact NetKATTestEquiv.pa_contra (Val := fun _ : Fin n => Bool) ⟨off, hlt⟩
      Bool.false_ne_true.symm
  | empty_concat _ =>
    simp only [matchExprToNetKAT, MatchExpr.width_empty, Nat.add_zero]
    exact nkt_one_mul _
  | concat_empty _ =>
    simp only [matchExprToNetKAT]
    exact NetKATTestEquiv.mul_one _
  | bot_concat _ =>
    simp only [matchExprToNetKAT]
    exact nkt_zero_mul _
  | concat_bot _ =>
    simp only [matchExprToNetKAT]
    exact nkt_mul_zero _
  | @compl_concat e₁ e₂ _ _ =>
    simp only [matchExprToNetKAT, MatchExpr.width_compl, MatchExpr.width_top]
    have hdm := nkt_compl_mul (matchExprToNetKAT n off e₁)
      (matchExprToNetKAT n (off + e₁.width) e₂)
    have hr₁ : NetKATTestEquiv (.mul (.compl (matchExprToNetKAT n off e₁))
        (matchExprToNetKAT n (off + e₁.width) (.top e₂.width)))
        (.compl (matchExprToNetKAT n off e₁)) :=
      (NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl _)
        (matchExprToNetKAT_top_equiv n (off + e₁.width) e₂.width)).trans (NetKATTestEquiv.mul_one _)
    have hr₂ : NetKATTestEquiv (.mul (matchExprToNetKAT n off (.top e₁.width))
        (.compl (matchExprToNetKAT n (off + e₁.width) e₂)))
        (.compl (matchExprToNetKAT n (off + e₁.width) e₂)) :=
      (NetKATTestEquiv.mul_congr (matchExprToNetKAT_top_equiv n off e₁.width)
        (NetKATTestEquiv.refl _)).trans (nkt_one_mul _)
    exact hdm.trans (NetKATTestEquiv.add_congr hr₁.symm hr₂.symm)
  | @concat_assoc e₁ e₂ e₃ _ _ _ =>
    simp only [matchExprToNetKAT, MatchExpr.width_concat, Nat.add_assoc]
    exact NetKATTestEquiv.mul_assoc _ _ _
  | concat_add_left _ _ _ _ =>
    simp only [matchExprToNetKAT]
    exact NetKATTestEquiv.mul_add_distrib _ _ _
  | @concat_add_right e₁ e₂ e₃ _ _ _ hw =>
    simp only [matchExprToNetKAT, MatchExpr.width_add, hw]
    exact nkt_add_mul_right _ _ _
  | @concat_inter_left e₁ e₂ e₃ _ _ _ _ =>
    simp only [matchExprToNetKAT]
    let x := matchExprToNetKAT n off e₁
    let y := matchExprToNetKAT n (off + e₁.width) e₂
    let z := matchExprToNetKAT n (off + e₁.width) e₃
    change NetKATTestEquiv (.mul x (.mul y z)) (.mul (.mul x y) (.mul x z))
    have h1 := NetKATTestEquiv.mul_congr (NetKATTestEquiv.mul_idem x).symm
      (NetKATTestEquiv.refl (.mul y z))
    have h2 := NetKATTestEquiv.mul_assoc x x (.mul y z)
    have h3 := NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl x)
      ((NetKATTestEquiv.mul_assoc x y z).symm.trans
        ((NetKATTestEquiv.mul_congr (NetKATTestEquiv.mul_comm x y) (NetKATTestEquiv.refl z)).trans
          (NetKATTestEquiv.mul_assoc y x z)))
    have h4 := (NetKATTestEquiv.mul_assoc x y (.mul x z)).symm
    exact h1.trans (h2.trans (h3.trans h4))
  | @concat_inter_right e₁ e₂ e₃ _ _ _ hw =>
    simp only [matchExprToNetKAT, MatchExpr.width_inter, hw]
    let x := matchExprToNetKAT n off e₁
    let y := matchExprToNetKAT n off e₂
    let z := matchExprToNetKAT n (off + e₂.width) e₃
    change NetKATTestEquiv (.mul (.mul x y) z) (.mul (.mul x z) (.mul y z))
    have h1 := NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl (.mul x y))
      (NetKATTestEquiv.mul_idem z).symm
    have h2 := (NetKATTestEquiv.mul_assoc (.mul x y) z z).symm
    have h3 := NetKATTestEquiv.mul_congr
      ((NetKATTestEquiv.mul_assoc x y z).trans
        ((NetKATTestEquiv.mul_congr (NetKATTestEquiv.refl x) (NetKATTestEquiv.mul_comm y z)).trans
          (NetKATTestEquiv.mul_assoc x z y).symm))
      (NetKATTestEquiv.refl z)
    have h4 := NetKATTestEquiv.mul_assoc (.mul x z) y z
    exact h1.trans (h2.trans (h3.trans h4))

/-- Forward translation of equational proofs (`MatchKATEquiv → NetKATEquiv`). -/
theorem matchKATEquiv_to_netKATEquiv {n : ℕ} {e₁ e₂ : MatchKAT}
    (h : MatchKATEquiv n e₁ e₂) :
    NetKATEquiv (matchKATToNetKAT n e₁) (matchKATToNetKAT n e₂) := by
  have htop : NetKATEquiv (matchKATToNetKAT n (.top n)) (.test .one) :=
    NetKATEquiv.test_equiv (matchExprToNetKAT_top_equiv n 0 n)
  induction h with
  | refl _ => exact NetKATEquiv.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => exact NetKATEquiv.add_congr ih₁ ih₂
  | mul_congr _ _ ih₁ ih₂ => exact NetKATEquiv.mul_congr ih₁ ih₂
  | star_congr _ ih => exact NetKATEquiv.star_congr ih
  | test_equiv h hw =>
    exact NetKATEquiv.test_equiv (matchExprEquiv_to_netKATTestEquiv h (by omega))
  | test_add _ _ _ _ => exact NetKATEquiv.test_add _ _
  | test_inter _ _ _ _ => exact NetKATEquiv.test_mul _ _
  | add_comm _ _ => exact NetKATEquiv.add_comm _ _
  | add_assoc _ _ _ => exact NetKATEquiv.add_assoc _ _ _
  | add_bot _ => exact NetKATEquiv.add_zero _
  | add_idem _ => exact NetKATEquiv.add_idem _
  | mul_assoc _ _ _ => exact NetKATEquiv.mul_assoc _ _ _
  | top_mul _ =>
    exact (NetKATEquiv.mul_congr htop (NetKATEquiv.refl _)).trans (NetKATEquiv.one_mul _)
  | mul_top _ =>
    exact (NetKATEquiv.mul_congr (NetKATEquiv.refl _) htop).trans (NetKATEquiv.mul_one _)
  | bot_mul _ => exact NetKATEquiv.zero_mul _
  | mul_bot _ => exact NetKATEquiv.mul_zero _
  | mul_add_distrib _ _ _ => exact NetKATEquiv.mul_add_distrib _ _ _
  | add_mul_distrib _ _ _ => exact NetKATEquiv.add_mul_distrib _ _ _
  | star_unfold_left _ =>
    exact (NetKATEquiv.add_congr (NetKATEquiv.add_congr htop (NetKATEquiv.refl _))
      (NetKATEquiv.refl _)).trans (NetKATEquiv.star_unfold_left _)
  | star_unfold_right _ =>
    exact (NetKATEquiv.add_congr (NetKATEquiv.add_congr htop (NetKATEquiv.refl _))
      (NetKATEquiv.refl _)).trans (NetKATEquiv.star_unfold_right _)
  | star_ind_left _ _ _ _ ih => exact NetKATEquiv.star_ind_left ih
  | star_ind_right _ _ _ _ ih => exact NetKATEquiv.star_ind_right ih
  | @pa_mod_mod_comm i j hi hj hne k k' =>
    have hne' : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hne (congrArg Fin.val h)
    simp only [matchKATToNetKAT, hi, hj, ↓reduceDIte]
    exact NetKATEquiv.pa_mod_mod_comm (Val := fun _ : Fin n => Bool) hne' k k'
  | @pa_mod_filter_comm i j hi hj hne k k' =>
    have hne' : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hne (congrArg Fin.val h)
    have hbt : NetKATEquiv (matchKATToNetKAT n (.bitTest n j k'))
        (.test (.eq (Val := fun _ : Fin n => Bool) ⟨j, hj⟩ k')) :=
      NetKATEquiv.test_equiv (matchExprToNetKAT_bitTest_equiv hj k')
    simp only [matchKATToNetKAT, hi, ↓reduceDIte]
    exact (NetKATEquiv.mul_congr (NetKATEquiv.refl _) hbt).trans
      ((NetKATEquiv.pa_mod_filter_comm (Val := fun _ : Fin n => Bool) hne' k k').trans
        (NetKATEquiv.mul_congr hbt.symm (NetKATEquiv.refl _)))
  | @pa_mod_filter i hi k =>
    have hbt : NetKATEquiv (matchKATToNetKAT n (.bitTest n i k))
        (.test (.eq (Val := fun _ : Fin n => Bool) ⟨i, hi⟩ k)) :=
      NetKATEquiv.test_equiv (matchExprToNetKAT_bitTest_equiv hi k)
    simp only [matchKATToNetKAT, hi, ↓reduceDIte]
    exact (NetKATEquiv.mul_congr (NetKATEquiv.refl _) hbt).trans
      (NetKATEquiv.pa_mod_filter (Val := fun _ : Fin n => Bool) ⟨i, hi⟩ k)
  | @pa_filter_mod i hi k =>
    have hbt : NetKATEquiv (matchKATToNetKAT n (.bitTest n i k))
        (.test (.eq (Val := fun _ : Fin n => Bool) ⟨i, hi⟩ k)) :=
      NetKATEquiv.test_equiv (matchExprToNetKAT_bitTest_equiv hi k)
    simp only [matchKATToNetKAT, hi, ↓reduceDIte]
    exact (NetKATEquiv.mul_congr hbt (NetKATEquiv.refl _)).trans
      ((NetKATEquiv.pa_filter_mod (Val := fun _ : Fin n => Bool) ⟨i, hi⟩ k).trans hbt.symm)
  | @pa_mod_mod i hi k k' =>
    simp only [matchKATToNetKAT, hi, ↓reduceDIte]
    exact NetKATEquiv.pa_mod_mod (Val := fun _ : Fin n => Bool) ⟨i, hi⟩ k k'

/-- Lemma 12 (`lem:to-preserves-equiv`, `main.tex:779-782, 901-925`): for all well-formed MatchKAT
expressions `e₁, e₂`, `e₁ ≡ e₂ ↔ ⌈e₁⌉ ≡ ⌈e₂⌉` (in full NetKAT). -/
theorem lem_to_preserves_equiv {n : ℕ} {e₁ e₂ : MatchKAT}
    (h₁ : e₁.WellFormed n) (h₂ : e₂.WellFormed n) :
    MatchKATEquiv n e₁ e₂ ↔ NetKATEquiv (matchKATToNetKAT n e₁) (matchKATToNetKAT n e₂) := by
  constructor
  · exact matchKATEquiv_to_netKATEquiv
  · intro hnk
    have hev_nk : evalNetKAT (matchKATToNetKAT n e₁) = evalNetKAT (matchKATToNetKAT n e₂) :=
      NetKATEquiv.sound hnk
    have hev_mk : evalMatchKAT n e₁ = evalMatchKAT n e₂ := by
      funext P
      rw [thm_matchkat_to_netkat h₁ P, thm_matchkat_to_netkat h₂ P, hev_nk]
    exact MatchKATEquiv.complete h₁ h₂ hev_mk

/-- Theorem 13 (`thm:(Soundness-and-completeness.)`, `main.tex:786-798`): MatchKAT's equational
theory is sound and complete with respect to its packet filtering semantics. -/
theorem thm_soundness_and_completeness {n : ℕ} {e₁ e₂ : MatchKAT}
    (h₁ : e₁.WellFormed n) (h₂ : e₂.WellFormed n) :
    MatchKATEquiv n e₁ e₂ ↔ evalMatchKAT n e₁ = evalMatchKAT n e₂ :=
  ⟨MatchKATEquiv.sound, MatchKATEquiv.complete h₁ h₂⟩

private theorem netKATEquiv_roundtrip_test {n : ℕ} (b : NetKATTest (fun _ : Fin n => Bool)) :
    NetKATTestEquiv b (matchExprToNetKAT n 0 (binaryNetKATTestToMatchExpr n b)) := by
  induction b with
  | zero => exact NetKATTestEquiv.refl .zero
  | one => exact (matchExprToNetKAT_top_equiv n 0 n).symm
  | eq i b => exact (matchExprToNetKAT_bitTest_equiv i.isLt b).symm
  | add _ _ ih₁ ih₂ => exact NetKATTestEquiv.add_congr ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact NetKATTestEquiv.mul_congr ih₁ ih₂
  | compl _ ih => exact NetKATTestEquiv.compl_congr ih

/-- Every `dup`-free binary NetKAT term is provably equivalent in `NetKATEquiv` to its
round-trip translation `⌈⌊p⌋⌉`. -/
theorem netKATEquiv_roundtrip {n : ℕ} {p : NetKAT (fun _ : Fin n => Bool)} (hp : p.IsDupFree) :
    NetKATEquiv p (matchKATToNetKAT n (binaryNetKATToMatchKAT n p)) := by
  induction p with
  | test b => exact NetKATEquiv.test_equiv (netKATEquiv_roundtrip_test b)
  | assign i b =>
    simp only [binaryNetKATToMatchKAT, matchKATToNetKAT, i.isLt, ↓reduceDIte]
    exact NetKATEquiv.refl _
  | dup => exact hp.elim
  | add _ _ ihp ihq => exact NetKATEquiv.add_congr (ihp hp.1) (ihq hp.2)
  | mul _ _ ihp ihq => exact NetKATEquiv.mul_congr (ihp hp.1) (ihq hp.2)
  | star _ ihp => exact NetKATEquiv.star_congr (ihp hp)

/-- Soundness and completeness of `dup`-free binary NetKAT (`main.tex:769-774`). -/
theorem dupFreeNetKAT_sound_and_complete {n : ℕ} {p q : NetKAT (fun _ : Fin n => Bool)}
    (hp : p.IsDupFree) (hq : q.IsDupFree) :
    NetKATEquiv p q ↔ evalNetKAT p = evalNetKAT q := by
  constructor
  · exact NetKATEquiv.sound
  · intro hev
    have hmk_ev : evalMatchKAT n (binaryNetKATToMatchKAT n p) =
        evalMatchKAT n (binaryNetKATToMatchKAT n q) := by
      funext P
      rw [evalMatchKAT_eq_biUnion n (binaryNetKATToMatchKAT n p) P,
        evalMatchKAT_eq_biUnion n (binaryNetKATToMatchKAT n q) P]
      exact Set.iUnion_congr fun π => Set.iUnion_congr fun _ => by
        change evalMatchKAT n (binaryNetKATToMatchKAT n p) {(PacketHistory.singleton π).head} =
          evalMatchKAT n (binaryNetKATToMatchKAT n q) {(PacketHistory.singleton π).head}
        rw [← thm_netkat_to_matchkat_binary p (PacketHistory.singleton π),
          ← thm_netkat_to_matchkat_binary q (PacketHistory.singleton π), hev]
    have hmk_eq := MatchKATEquiv.complete (binaryNetKATToMatchKAT_wellFormed n p)
      (binaryNetKATToMatchKAT_wellFormed n q) hmk_ev
    have hnk_rt := matchKATEquiv_to_netKATEquiv hmk_eq
    exact (netKATEquiv_roundtrip hp).trans (hnk_rt.trans (netKATEquiv_roundtrip hq).symm)

/-- Counterexample (`## Formalization Notes`): without `PA-MOD-MOD`, Lemma 12
(`lem:to-preserves-equiv`) fails for the literal 4-axiom system printed at `main.tex:380-385`,
since `⌈0 ← 0 · 0 ← 1⌉ ≡ ⌈0 ← 1⌉` holds in NetKAT by `PA-MOD-MOD` while
`0 ← 0 · 0 ← 1 ≢ 0 ← 1` in `MatchKATEquivLiteral`. -/
theorem literal_lemma12_counterexample :
    NetKATEquiv (matchKATToNetKAT 1 (.mul (.assign 0 false) (.assign 0 true)))
      (matchKATToNetKAT 1 (.assign 0 true)) ∧
    ¬ MatchKATEquivLiteral 1 (.mul (.assign 0 false) (.assign 0 true)) (.assign 0 true) := by
  refine ⟨?_, (literal_incompleteness_counterexample Nat.zero_lt_one).2.2.2⟩
  simp only [matchKATToNetKAT, Nat.zero_lt_one, ↓reduceDIte]
  exact NetKATEquiv.pa_mod_mod (Val := fun _ : Fin 1 => Bool) ⟨0, Nat.zero_lt_one⟩ false true

end Papers.arxiv_2102_07374
