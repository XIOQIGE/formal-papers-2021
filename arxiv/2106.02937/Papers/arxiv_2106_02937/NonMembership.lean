module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Linear One-Way Jumping Finite Automata", arXiv:2106.02937,
   https://arxiv.org/abs/2106.02937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02937.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# General `GRLOWJFA` Pumping Machinery and Lemma `a^nb^n`

Provides shared linearity-replay, pure-block zero-skip, and pigeonhole-pumping lemmas for
`GRLOWJFA`, and proves **Lemma `a^nb^n`** (`main.tex:459-476`):
`not_isGRLOWJ_anbnLang` (`{aⁿ bⁿ | n ≥ 0} ∉ GRLOWJ`).
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### General `GRLOWJFA` Replay, Pumping, and Block-Splitting Machinery -/

/-- Maximum length of a rule word in a `GRLOWJFA`. -/
noncomputable def GRLOWJFA.maxRuleLen {α Q : Type*} (A : GRLOWJFA α Q) : ℕ :=
  A.rules_finite.toFinset.sup (fun r ↦ r.2.1.length)

lemma GRLOWJFA.rule_length_le {α Q : Type*} {A : GRLOWJFA α Q} {p q : Q} {w : List α}
    (hr : (p, w, q) ∈ A.rules) : w.length ≤ A.maxRuleLen := by
  exact Finset.le_sup (f := fun r : Q × List α × Q ↦ r.2.1.length)
    (A.rules_finite.mem_toFinset.mpr hr)

/-- A sequence of zero-skip head rule applications deleting `w` from state `p` to state `q`. -/
inductive GRLOWJFA.HeadSteps {α Q : Type*} (A : GRLOWJFA α Q) : Q → List α → Q → Prop
  | refl (p : Q) : A.HeadSteps p [] p
  | cons {p q r : Q} {x w : List α} (hr : (p, x, q) ∈ A.rules)
      (hrest : A.HeadSteps q w r) : A.HeadSteps p (x ++ w) r

/-- Step-counted version of `HeadSteps`. -/
private inductive HeadStepsN {α Q : Type*} (A : GRLOWJFA α Q) : ℕ → Q → List α → Q → Prop
  | refl (p : Q) : HeadStepsN A 0 p [] p
  | cons {n : ℕ} {p q r : Q} {x w : List α} (hr : (p, x, q) ∈ A.rules)
      (hrest : HeadStepsN A n q w r) : HeadStepsN A (n + 1) p (x ++ w) r

lemma GRLOWJFA.HeadSteps.toSteps {α Q : Type*} {A : GRLOWJFA α Q} {p q : Q} {w : List α}
    (h : A.HeadSteps p w q) (L S : List α) :
    A.Steps ⟨L, p, w ++ S⟩ ⟨L, q, S⟩ := by
  induction h with
  | refl _ => exact .refl
  | @cons p q r x w hr _ ih =>
    rw [List.append_assoc]
    exact Relation.ReflTransGen.head (A.step_head hr) ih

lemma GRLOWJFA.HeadSteps.trans {α Q : Type*} {A : GRLOWJFA α Q} {p q r : Q} {w₁ w₂ : List α}
    (h₁ : A.HeadSteps p w₁ q) (h₂ : A.HeadSteps q w₂ r) :
    A.HeadSteps p (w₁ ++ w₂) r := by
  induction h₁ with
  | refl _ => simpa using h₂
  | cons hr _ ih =>
    rw [List.append_assoc]
    exact .cons hr (ih h₂)

private lemma GRLOWJFA.HeadSteps.exists_headStepsN {α Q : Type*} {A : GRLOWJFA α Q}
    {p q : Q} {w : List α} (h : A.HeadSteps p w q) : ∃ n, HeadStepsN A n p w q := by
  induction h with
  | refl p => exact ⟨0, .refl p⟩
  | cons hr _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .cons hr hn⟩

private lemma HeadStepsN.length_le {α Q : Type*} {A : GRLOWJFA α Q} {n : ℕ} {p q : Q} {w : List α}
    (h : HeadStepsN A n p w q) : w.length ≤ n * A.maxRuleLen := by
  induction h with
  | refl _ => simp
  | @cons n p q r x w hr _ ih =>
    have hx : x.length ≤ A.maxRuleLen := A.rule_length_le hr
    simp only [List.length_append, Nat.succ_mul]
    omega

private lemma HeadStepsN.to_chain {α Q : Type*} {A : GRLOWJFA α Q} :
    ∀ {n p w q}, HeadStepsN A n p w q →
      ∃ (st : Fin (n + 1) → Q) (ws : Fin n → List α),
        st 0 = p ∧ st (Fin.last n) = q ∧
        (∀ k : Fin n, (st k.castSucc, ws k, st k.succ) ∈ A.rules) ∧
        (List.ofFn ws).flatten = w := by
  intro n p w q h
  induction h with
  | refl p =>
    refine ⟨fun _ ↦ p, Fin.elim0, rfl, rfl, fun k ↦ k.elim0, ?_⟩
    simp
  | @cons n p q r x w hr _ ih =>
    rcases ih with ⟨st, ws, h0, hlast, hrules, hflat⟩
    let st' : Fin (n + 2) → Q := Fin.cons p st
    let ws' : Fin (n + 1) → List α := Fin.cons x ws
    refine ⟨st', ws', rfl, by simp [st', hlast], ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · simpa [st', ws', h0] using hr
      · intro j
        simpa [st', ws'] using hrules j
    · simp [ws', List.ofFn_succ, hflat]

private lemma headSteps_of_chain {α Q : Type*} {A : GRLOWJFA α Q} {n : ℕ}
    (st : Fin (n + 1) → Q) (ws : Fin n → List α)
    (hrules : ∀ k : Fin n, (st k.castSucc, ws k, st k.succ) ∈ A.rules) :
    ∀ d i : ℕ, (h : i + d ≤ n) →
      A.HeadSteps (st ⟨i, by omega⟩)
        (((List.ofFn ws).drop i).take d).flatten
        (st ⟨i + d, by omega⟩) := by
  intro d
  induction d with
  | zero =>
    intro i _
    simpa using GRLOWJFA.HeadSteps.refl (A := A) (st ⟨i, by omega⟩)
  | succ d ih =>
    intro i h
    have hi : i < n := by omega
    have hdrop : (List.ofFn ws).drop i = ws ⟨i, hi⟩ :: (List.ofFn ws).drop (i + 1) := by
      have hlen : i < (List.ofFn ws).length := by simp [hi]
      rw [List.drop_eq_getElem_cons hlen]
      simp
    rw [hdrop, List.take_succ_cons, List.flatten_cons]
    have h1 := hrules ⟨i, hi⟩
    have h2 := ih (i + 1) (by omega)
    have heq1 : (⟨i, hi⟩ : Fin n).castSucc = ⟨i, by omega⟩ := rfl
    have heq2 : (⟨i, hi⟩ : Fin n).succ = ⟨i + 1, by omega⟩ := rfl
    have heq3 : (⟨i + 1 + d, by omega⟩ : Fin (n + 1)) = ⟨i + (d + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [heq1, heq2] at h1
    rw [heq3] at h2
    exact .cons h1 h2

lemma eq_replicate_of_append_eq_replicate {α : Type*} {sym : α} {k : ℕ} {u v : List α}
    (h : u ++ v = List.replicate k sym) :
    u = List.replicate u.length sym ∧ v = List.replicate v.length sym := by
  constructor
  · exact List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦
      List.eq_of_mem_replicate (h ▸ List.mem_append_left v hd)⟩
  · exact List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦
      List.eq_of_mem_replicate (h ▸ List.mem_append_right u hd)⟩

lemma exists_append_singleton_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ l' x, l = l' ++ [x] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

/-- Pigeonhole pumping for pure-symbol zero-skip `HeadSteps`: if `A.HeadSteps p (sym^k) q`
with `k > |Q| * A.maxRuleLen`, some state repeats and yields `Δ ≥ 1` with
`A.HeadSteps p (sym^(k + Δ)) q`. -/
lemma GRLOWJFA.HeadSteps.pump_replicate {α Q : Type*} [Fintype Q] {A : GRLOWJFA α Q}
    {p q : Q} {sym : α} {k : ℕ}
    (h : A.HeadSteps p (List.replicate k sym) q)
    (hk : Fintype.card Q * A.maxRuleLen < k) :
    ∃ Δ ≥ 1, A.HeadSteps p (List.replicate (k + Δ) sym) q := by
  rcases h.exists_headStepsN with ⟨n, hn⟩
  have hlen : k ≤ n * A.maxRuleLen := by simpa using hn.length_le
  have hcard : Fintype.card Q < n + 1 := by
    by_contra hle
    push Not at hle
    have h1 : n ≤ Fintype.card Q := by omega
    have h2 : n * A.maxRuleLen ≤ Fintype.card Q * A.maxRuleLen := Nat.mul_le_mul_right _ h1
    omega
  rcases hn.to_chain with ⟨st, ws, h0, hlast, hrules, hflat⟩
  have hlt : Fintype.card Q < Fintype.card (Fin (n + 1)) := by simpa using hcard
  rcases Fintype.exists_ne_map_eq_of_card_lt st hlt with ⟨i₁, i₂, hne, hst⟩
  have hex : ∃ i j : Fin (n + 1), i.val < j.val ∧ st i = st j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
    · exact ⟨i₁, i₂, h1, hst⟩
    · exact ⟨i₂, i₁, h2, hst.symm⟩
  rcases hex with ⟨i, j, hij, hstij⟩
  let L := List.ofFn ws
  let u := (L.take i.val).flatten
  let m := ((L.drop i.val).take (j.val - i.val)).flatten
  let v := (L.drop j.val).flatten
  have hsplit : u ++ m ++ v = List.replicate k sym := by
    have hL : L.take i.val ++ (L.drop i.val).take (j.val - i.val) ++ L.drop j.val = L := by
      have h1 : (L.drop i.val).take (j.val - i.val) ++ L.drop j.val = L.drop i.val := by
        have := List.take_append_drop (j.val - i.val) (L.drop i.val)
        rw [List.drop_drop] at this
        have hadd : i.val + (j.val - i.val) = j.val := by omega
        rw [hadd] at this
        exact this
      rw [List.append_assoc, h1, List.take_append_drop]
    calc
      u ++ m ++ v = (L.take i.val ++ (L.drop i.val).take (j.val - i.val) ++ L.drop j.val).flatten :=
        by simp [u, m, v]
      _ = L.flatten := by rw [hL]
      _ = List.replicate k sym := hflat
  have hm_ne : m ≠ [] := by
    have hi_lt : i.val < n := by omega
    have hdrop : L.drop i.val = ws ⟨i.val, hi_lt⟩ :: L.drop (i.val + 1) := by
      have hLlen : i.val < L.length := by simp [L, hi_lt]
      rw [List.drop_eq_getElem_cons hLlen]
      simp [L]
    have htake : (L.drop i.val).take (j.val - i.val) =
        ws ⟨i.val, hi_lt⟩ :: (L.drop (i.val + 1)).take (j.val - i.val - 1) := by
      rw [hdrop]
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val - i.val ≠ 0)
      rw [hd', List.take_succ_cons]
      simp
    intro hm0
    rw [show m = ((L.drop i.val).take (j.val - i.val)).flatten from rfl, htake,
      List.flatten_cons, List.append_eq_nil_iff] at hm0
    exact A.nonempty_word (hrules ⟨i.val, hi_lt⟩) hm0.1
  have hu_steps : A.HeadSteps p u (st i) := by
    have h1 := headSteps_of_chain st ws hrules i.val 0 (by omega)
    simpa [L, u, h0] using h1
  have hm_steps : A.HeadSteps (st i) m (st i) := by
    have h1 := headSteps_of_chain st ws hrules (j.val - i.val) i.val (by omega)
    have hji : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (n + 1)) = j := by ext; dsimp; omega
    rw [hji, ← hstij] at h1
    exact h1
  have hv_steps : A.HeadSteps (st i) v q := by
    have h1 := headSteps_of_chain st ws hrules (n - j.val) j.val (by omega)
    have hjn : (⟨j.val + (n - j.val), by omega⟩ : Fin (n + 1)) = Fin.last n := by
      ext; dsimp [Fin.last]; omega
    have htake_all : (L.drop j.val).take (n - j.val) = L.drop j.val := by
      apply List.take_of_length_le
      simp [L]
    rw [hjn, hlast, htake_all, ← hstij] at h1
    exact h1
  have hpump : A.HeadSteps p (u ++ m ++ m ++ v) q := by
    have h1 := (hu_steps.trans hm_steps).trans (hm_steps.trans hv_steps)
    simpa [List.append_assoc] using h1
  have hrep_uv : u ++ m = List.replicate (u ++ m).length sym ∧
      v = List.replicate v.length sym :=
    eq_replicate_of_append_eq_replicate hsplit
  have hrep_um : u = List.replicate u.length sym ∧ m = List.replicate m.length sym :=
    eq_replicate_of_append_eq_replicate hrep_uv.1
  have hlen_sum : u.length + m.length + v.length = k := by
    have := congr_arg List.length hsplit
    simp only [List.length_append, List.length_replicate] at this
    exact this
  refine ⟨m.length, List.length_pos_iff.mpr hm_ne, ?_⟩
  have heq_word : u ++ m ++ m ++ v = List.replicate (k + m.length) sym := by
    calc
      u ++ m ++ m ++ v
          = List.replicate u.length sym ++ List.replicate m.length sym ++
              List.replicate m.length sym ++ List.replicate v.length sym := by
        rw [← hrep_um.1, ← hrep_um.2, ← hrep_uv.2]
      _ = List.replicate (u.length + m.length + m.length + v.length) sym := by
        simp only [← List.replicate_add]
      _ = List.replicate (k + m.length) sym := by
        congr 1; omega
  rwa [heq_word] at hpump

/-- General linearity replay lemma: any `GRLOWJFA` computation `c₁ ↷* c₂` yields a word `del`
of deleted subwords replayable from `([], c₁.state, del ++ S)` with exact letter conservation. -/
lemma grl_steps_replay_nil {α Q : Type*} [DecidableEq α] {A : GRLOWJFA α Q}
    {c₁ c₂ : JumpConfig α Q} (h : A.Steps c₁ c₂) :
    ∃ del : List α,
      A.HeadSteps c₁.state del c₂.state ∧
      ∀ sym, del.count sym + (c₂.left ++ c₂.right).count sym =
        (c₁.left ++ c₁.right).count sym := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[], .refl _, fun _ ↦ by simp⟩
  | @head d₁ d₂ hstep _ ih =>
    rcases ih with ⟨del', hdel', hcnt⟩
    cases hstep with
    | @jump t u x v p q hr _ _ =>
      refine ⟨x ++ del', .cons hr hdel', fun sym ↦ ?_⟩
      have h1 := hcnt sym
      simp only [List.count_append] at h1 ⊢
      omega
    | @wrap x y p _ _ =>
      refine ⟨del', hdel', fun sym ↦ ?_⟩
      simpa using hcnt sym

lemma noRightOverlap_of_suffix {α : Type*} {u u' x : List α}
    (h : NoRightOverlap u x) (hsuf : u' <:+ u) : NoRightOverlap u' x := by
  rw [noRightOverlap_iff] at h ⊢
  rcases hsuf with ⟨p, rfl⟩
  intro u₁ u₂ x₁ x₂ hu hx hu₂ hx₁ heq
  exact h (p ++ u₁) u₂ x₁ x₂ (by rw [List.append_assoc, hu]) hx hu₂ hx₁ heq

lemma noRightOverlap_of_not_mem_head {α : Type*} {u xs : List α} {hd : α}
    (hu : hd ∉ u) : NoRightOverlap u (hd :: xs) := by
  rw [noRightOverlap_iff]
  intro u₁ u₂ x₁ x₂ h1 _ hu₂ _ heq
  cases u₂ with
  | nil => exact hu₂ rfl
  | cons y ys =>
    have hyu : y ∈ u := by rw [h1]; simp
    simp only [List.cons_append, List.cons.injEq] at heq
    exact hu (heq.1 ▸ hyu)

/-- A pure-`sym` rule application cannot skip any copies of `sym` immediately before it. -/
lemma pure_block_zero_skip {α Q : Type*} {A : GRLOWJFA α Q}
    {p q : Q} {sym : α} {d r : ℕ} {pre : List α}
    (hr : (p, List.replicate r sym, q) ∈ A.rules)
    (hsub : A.NoActiveSubword p (pre ++ List.replicate d sym))
    (hov : NoRightOverlap (pre ++ List.replicate d sym) (List.replicate r sym)) :
    d = 0 := by
  rw [GRLOWJFA.noActiveSubword_iff] at hsub
  rw [noRightOverlap_iff] at hov
  by_contra hd0
  have hrpos : 1 ≤ r := by
    have hne := A.nonempty_word hr
    cases r with
    | zero => exact (hne rfl).elim
    | succ _ => omega
  by_cases hrd : r ≤ d
  · apply hsub (List.replicate r sym) (GRLOWJFA.mem_activeWords.mpr ⟨q, hr⟩)
    refine ⟨pre, List.replicate (d - r) sym, ?_⟩
    rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hrd]
  · have hlt : d < r := by omega
    apply hov pre (List.replicate d sym) (List.replicate (r - d) sym) (List.replicate d sym)
      rfl ?_ ?_ ?_ ?_
    · rw [← List.replicate_add, Nat.sub_add_cancel (le_of_lt hlt)]
    · intro h0
      have := congr_arg List.length h0
      simp at this
      omega
    · intro h0
      have := congr_arg List.length h0
      simp at this
      omega
    · rw [← List.replicate_add, Nat.add_sub_of_le (le_of_lt hlt)]

/-- Three-way classification of a nonempty subword `x` inside `sym₁^m ++ sym₂^n`. -/
lemma split_replicate_append {α : Type*} {sym₁ sym₂ : α}
    {m n : ℕ} {u x v : List α} (hx : x ≠ [])
    (heq : u ++ x ++ v = List.replicate m sym₁ ++ List.replicate n sym₂) :
    (∃ d r, d + r ≤ m ∧ 1 ≤ r ∧ u = List.replicate d sym₁ ∧ x = List.replicate r sym₁ ∧
      v = List.replicate (m - d - r) sym₁ ++ List.replicate n sym₂) ∨
    (∃ r s, 1 ≤ r ∧ r ≤ m ∧ 1 ≤ s ∧ s ≤ n ∧
      u = List.replicate (m - r) sym₁ ∧
      x = List.replicate r sym₁ ++ List.replicate s sym₂ ∧
      v = List.replicate (n - s) sym₂) ∨
    (∃ d s, d + s ≤ n ∧ 1 ≤ s ∧
      u = List.replicate m sym₁ ++ List.replicate d sym₂ ∧
      x = List.replicate s sym₂ ∧
      v = List.replicate (n - d - s) sym₂) := by
  have hxpos : 1 ≤ x.length := List.length_pos_iff.mpr hx
  have hlen : u.length + x.length + v.length = m + n := by
    have := congr_arg List.length heq
    simp only [List.length_append, List.length_replicate] at this
    exact this
  by_cases h1 : u.length + x.length ≤ m
  · left
    refine ⟨u.length, x.length, h1, hxpos, ?_, ?_, ?_⟩
    · have ht := congr_arg (List.take u.length) heq
      rw [List.append_assoc, List.take_left, List.take_append_of_le_length (by simp; omega),
        List.take_replicate, min_eq_left (by omega)] at ht
      exact ht
    · have ht := congr_arg (fun l ↦ (l.drop u.length).take x.length) heq
      rw [List.append_assoc, List.drop_left, List.take_left,
        List.drop_append_of_le_length (by simp; omega),
        List.drop_replicate, List.take_append_of_le_length (by simp; omega),
        List.take_replicate, min_eq_left (by omega)] at ht
      exact ht
    · have ht := congr_arg (List.drop (u.length + x.length)) heq
      rw [← List.length_append, List.drop_left,
        List.drop_append_of_le_length (by simp; omega), List.drop_replicate] at ht
      simpa [Nat.sub_sub] using ht
  · by_cases h2 : u.length < m
    · right; left
      let r := m - u.length
      let s := u.length + x.length - m
      have hr1 : 1 ≤ r := by omega
      have hrm : r ≤ m := by omega
      have hs1 : 1 ≤ s := by omega
      have hsn : s ≤ n := by omega
      refine ⟨r, s, hr1, hrm, hs1, hsn, ?_, ?_, ?_⟩
      · have ht := congr_arg (List.take u.length) heq
        rw [List.append_assoc, List.take_left, List.take_append_of_le_length (by simp; omega),
          List.take_replicate, min_eq_left (by omega)] at ht
        have hmr : m - r = u.length := by omega
        rw [hmr]
        exact ht
      · have ht := congr_arg (fun l ↦ (l.drop u.length).take x.length) heq
        rw [List.append_assoc, List.drop_left, List.take_left,
          List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
          List.take_append, List.length_replicate, List.take_replicate,
          min_eq_right (by omega), List.take_replicate, min_eq_left (by omega)] at ht
        have hs_eq : x.length - (m - u.length) = s := by omega
        rwa [hs_eq] at ht
      · have ht := congr_arg (List.drop (u.length + x.length)) heq
        rw [← List.length_append, List.drop_left, List.drop_append, List.length_replicate,
          List.drop_of_length_le (by simp; omega), List.nil_append, List.drop_replicate] at ht
        simpa [s] using ht
    · right; right
      let d := u.length - m
      let s := x.length
      have hds : d + s ≤ n := by omega
      refine ⟨d, s, hds, hxpos, ?_, ?_, ?_⟩
      · have ht := congr_arg (List.take u.length) heq
        rw [List.append_assoc, List.take_left, List.take_append, List.length_replicate,
          List.take_of_length_le (by simp; omega), List.take_replicate,
          min_eq_left (by omega)] at ht
        exact ht
      · have ht := congr_arg (fun l ↦ (l.drop u.length).take x.length) heq
        rw [List.append_assoc, List.drop_left, List.take_left, List.drop_append,
          List.length_replicate, List.drop_of_length_le (by simp; omega), List.nil_append,
          List.drop_replicate, List.take_replicate, min_eq_left (by omega)] at ht
        exact ht
      · have ht := congr_arg (List.drop (u.length + x.length)) heq
        rw [← List.length_append, List.drop_left, List.drop_append, List.length_replicate,
          List.drop_of_length_le (by simp; omega), List.nil_append, List.drop_replicate,
          List.length_append] at ht
        have hsub_eq : n - (u.length + x.length - m) = n - d - s := by omega
        rwa [hsub_eq] at ht

/-- Every `Step.jump` from a configuration with pure-`sym` right tape `sym^k` is a zero-skip
pure-`sym` head step. -/
private lemma step_pure_right {α Q : Type*} {A : GRLOWJFA α Q}
    {L : List α} {p : Q} {sym : α} {k : ℕ} {c : JumpConfig α Q}
    (hstep : A.Step ⟨L, p, List.replicate k sym⟩ c) :
    (∃ q r, 1 ≤ r ∧ r ≤ k ∧ (p, List.replicate r sym, q) ∈ A.rules ∧
      c = ⟨L, q, List.replicate (k - r) sym⟩) ∨
    (L ≠ [] ∧ A.NoActiveSubword p (List.replicate k sym) ∧
      c = ⟨[], p, L ++ List.replicate k sym⟩) := by
  generalize hc₁ : (⟨L, p, List.replicate k sym⟩ : JumpConfig α Q) = d₁ at hstep
  cases hstep with
  | @jump t u x v p' q hr hsub hov =>
    simp only [JumpConfig.mk.injEq] at hc₁
    rcases hc₁ with ⟨rfl, rfl, hright⟩
    have hrep1 := eq_replicate_of_append_eq_replicate hright.symm
    have hrep2 := eq_replicate_of_append_eq_replicate hrep1.1
    have hd0 : u.length = 0 := by
      have hr' : (p, List.replicate x.length sym, q) ∈ A.rules := hrep2.2 ▸ hr
      have hsub' : A.NoActiveSubword p ([] ++ List.replicate u.length sym) := by
        simpa [← hrep2.1] using hsub
      have hov' : NoRightOverlap ([] ++ List.replicate u.length sym)
          (List.replicate x.length sym) := by
        simpa [← hrep2.1, ← hrep2.2] using hov
      exact pure_block_zero_skip hr' hsub' hov'
    have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hd0
    subst hu_nil
    have hlen : x.length + v.length = k := by
      have := congr_arg List.length hright.symm
      simp only [List.nil_append, List.length_append, List.length_replicate] at this
      exact this
    have hr1 : 1 ≤ x.length := List.length_pos_iff.mpr (A.nonempty_word hr)
    left
    refine ⟨q, x.length, hr1, by omega, hrep2.2 ▸ hr, ?_⟩
    have hv_eq : v = List.replicate (k - x.length) sym := by
      rw [hrep1.2]; congr 1; omega
    simp [hv_eq]
  | @wrap x y p' hx hsub =>
    simp only [JumpConfig.mk.injEq] at hc₁
    rcases hc₁ with ⟨rfl, rfl, rfl⟩
    right
    exact ⟨hx, hsub, rfl⟩

/-- Maximal run of pure-`sym` head steps from `⟨L, p, sym^k⟩` reaching an accepting state:
since `L ≠ []`, it must eventually execute a `Step.wrap`. -/
private lemma pure_right_to_wrap {α Q : Type*} {A : GRLOWJFA α Q}
    {L : List α} (hL : L ≠ []) {p qf : Q} {sym : α} :
    ∀ k, A.Steps ⟨L, p, List.replicate k sym⟩ ⟨[], qf, []⟩ →
      ∃ d q, d ≤ k ∧ A.HeadSteps p (List.replicate d sym) q ∧
        A.NoActiveSubword q (List.replicate (k - d) sym) ∧
        A.Steps ⟨[], q, L ++ List.replicate (k - d) sym⟩ ⟨[], qf, []⟩ := by
  intro k
  induction k using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    intro hsteps
    generalize hc₁ : (⟨L, p, List.replicate k sym⟩ : JumpConfig α Q) = e₁ at hsteps
    generalize hc₂ : (⟨[], qf, []⟩ : JumpConfig α Q) = e₂ at hsteps
    cases hsteps using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have heq := hc₁.trans hc₂.symm
      simp only [JumpConfig.mk.injEq] at heq
      exact (hL heq.1).elim
    | @head _ _ hstep hrest =>
      rw [← hc₁] at hstep
      subst hc₂
      rcases step_pure_right hstep with ⟨q, r, hr1, hrk, hr, rfl⟩ | ⟨_, hsub, rfl⟩
      · rcases ih (k - r) (by omega) hrest with ⟨d, q', hd, hhead, hno, hacc⟩
        refine ⟨r + d, q', by omega, ?_, ?_, ?_⟩
        · rw [List.replicate_add]
          exact .cons hr hhead
        · simpa [Nat.sub_sub] using hno
        · simpa [Nat.sub_sub] using hacc
      · exact ⟨0, p, Nat.zero_le k, .refl p, by simpa using hsub, by simpa using hrest⟩

/-- Split a run from `⟨[], p, sym₁^m ++ sym₂^n⟩` into a maximal prefix of zero-skip pure-`sym₁`
head steps followed by a non-pure-`sym₁` jump step. -/
private lemma split_initial_pure_a {α Q : Type*} {A : GRLOWJFA α Q}
    {sym₁ sym₂ : α} {p qf : Q} {n : ℕ} (hn : 1 ≤ n) :
    ∀ m, A.Steps ⟨[], p, List.replicate m sym₁ ++ List.replicate n sym₂⟩ ⟨[], qf, []⟩ →
      ∃ d q₁ q₂ r s,
        d ≤ m ∧ r ≤ m - d ∧ 1 ≤ s ∧ s ≤ n ∧
        A.HeadSteps p (List.replicate d sym₁) q₁ ∧
        (q₁, List.replicate r sym₁ ++ List.replicate s sym₂, q₂) ∈ A.rules ∧
        A.NoActiveSubword q₁ (List.replicate (m - d - r) sym₁) ∧
        NoRightOverlap (List.replicate (m - d - r) sym₁)
          (List.replicate r sym₁ ++ List.replicate s sym₂) ∧
        A.Steps ⟨List.replicate (m - d - r) sym₁, q₂, List.replicate (n - s) sym₂⟩
          ⟨[], qf, []⟩ := by
  intro m
  induction m using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    intro hsteps
    generalize hc₁ :
      (⟨[], p, List.replicate m sym₁ ++ List.replicate n sym₂⟩ : JumpConfig α Q) = e₁ at hsteps
    generalize hc₂ : (⟨[], qf, []⟩ : JumpConfig α Q) = e₂ at hsteps
    cases hsteps using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have heq := hc₁.trans hc₂.symm
      simp only [JumpConfig.mk.injEq] at heq
      have := congr_arg List.length heq.2.2
      simp at this
      omega
    | @head _ _ hstep hrest =>
      subst hc₂
      cases hstep with
      | @wrap x y p' hx _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        exact (hx hc₁.1.symm).elim
      | @jump t u x v p' q hr hsub hov =>
        simp only [JumpConfig.mk.injEq] at hc₁
        rcases hc₁ with ⟨rfl, rfl, hright⟩
        rcases split_replicate_append (A.nonempty_word hr) hright.symm with
          ⟨d₀, r, hdr, hr1, rfl, rfl, rfl⟩ |
          ⟨r, s, hr1, hrm, hs1, hsn, rfl, rfl, rfl⟩ |
          ⟨d₀, s, hds, hs1, rfl, rfl, rfl⟩
        · have hd0 : d₀ = 0 := by
            have hsub' : A.NoActiveSubword p ([] ++ List.replicate d₀ sym₁) := by simpa using hsub
            have hov' : NoRightOverlap ([] ++ List.replicate d₀ sym₁)
                (List.replicate r sym₁) := by simpa using hov
            exact pure_block_zero_skip hr hsub' hov'
          subst hd0
          have hrest' : A.Steps ⟨[], q, List.replicate (m - r) sym₁ ++ List.replicate n sym₂⟩
              ⟨[], qf, []⟩ := by simpa using hrest
          rcases ih (m - r) (by omega) hrest' with
            ⟨d, q₁, q₂, r', s', hd, hr', hs1', hsn', hhead, hrule', hsub', hov', hacc'⟩
          refine ⟨r + d, q₁, q₂, r', s', by omega, by omega, hs1', hsn', ?_, hrule', ?_, ?_, ?_⟩
          · rw [List.replicate_add]
            exact .cons hr hhead
          · simpa [Nat.sub_sub] using hsub'
          · simpa [Nat.sub_sub] using hov'
          · simpa [Nat.sub_sub] using hacc'
        · refine ⟨0, p, q, r, s, Nat.zero_le m, by omega, hs1, hsn, .refl p, hr,
            by simpa using hsub, by simpa using hov, by simpa using hrest⟩
        · have hd0 : d₀ = 0 := pure_block_zero_skip hr hsub hov
          subst hd0
          refine ⟨0, p, q, 0, s, Nat.zero_le m, Nat.zero_le m, hs1, by omega, .refl p,
            by simpa using hr, by simpa using hsub, by simpa using hov, by simpa using hrest⟩

/-! ### Lemma `a^nb^n` (`main.tex:459-476`): `{aⁿ bⁿ | n ≥ 0} ∉ GRLOWJ` -/

private lemma not_mem_anbnLang_of_b_before_a {u₁ u₂ u₃ : List Alpha2} :
    u₁ ++ [.b] ++ u₂ ++ [.a] ++ u₃ ∉ anbnLang := by
  rw [mem_anbnLang_iff]
  rintro ⟨n, heq⟩
  have hlen : u₁.length + 1 + u₂.length + 1 + u₃.length = n + n := by
    have := congr_arg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at this
    omega
  have hb_at : (List.replicate n Alpha2.a ++ List.replicate n Alpha2.b)[u₁.length]'(by
      simp; omega) = Alpha2.b := by
    have hget : (u₁ ++ [.b] ++ u₂ ++ [.a] ++ u₃)[u₁.length]'(by simp) =
        (List.replicate n Alpha2.a ++ List.replicate n Alpha2.b)[u₁.length]'(by simp; omega) := by
      congr 1
    simp only [List.append_assoc, List.getElem_append_right (le_refl u₁.length), Nat.sub_self,
      List.cons_append, List.getElem_cons_zero] at hget
    exact hget.symm
  have ha_at : (List.replicate n Alpha2.a ++ List.replicate n Alpha2.b)[
      u₁.length + 1 + u₂.length]'(by simp; omega) = Alpha2.a := by
    have hget : (u₁ ++ [.b] ++ u₂ ++ [.a] ++ u₃)[u₁.length + 1 + u₂.length]'(by simp; omega) =
        (List.replicate n Alpha2.a ++ List.replicate n Alpha2.b)[
          u₁.length + 1 + u₂.length]'(by simp; omega) := by
      congr 1
    have h1 : (u₁ ++ [Alpha2.b] ++ u₂).length = u₁.length + 1 + u₂.length := by simp; omega
    have h2 : (u₁ ++ [Alpha2.b] ++ u₂ ++ [Alpha2.a] ++ u₃)[u₁.length + 1 + u₂.length]'(by
        simp; omega) = Alpha2.a := by
      have hassoc : u₁ ++ [Alpha2.b] ++ u₂ ++ [Alpha2.a] ++ u₃ =
          (u₁ ++ [Alpha2.b] ++ u₂) ++ ([Alpha2.a] ++ u₃) := by simp [List.append_assoc]
      have hget' : (u₁ ++ [Alpha2.b] ++ u₂ ++ [Alpha2.a] ++ u₃)[u₁.length + 1 + u₂.length]'(by
          simp; omega) =
          ((u₁ ++ [Alpha2.b] ++ u₂) ++ ([Alpha2.a] ++ u₃))[u₁.length + 1 + u₂.length]'(by
            simp; omega) := by congr 1
      rw [hget', List.getElem_append_right (by omega)]
      have hzero : u₁.length + 1 + u₂.length - (u₁ ++ [Alpha2.b] ++ u₂).length = 0 := by
        rw [h1]; omega
      simp only [hzero, List.cons_append, List.nil_append, List.getElem_cons_zero]
    exact hget.symm.trans h2
  have hu1_ge : n ≤ u₁.length := by
    by_contra hlt
    push Not at hlt
    rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate] at hb_at
    exact absurd hb_at (by decide)
  rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at ha_at
  exact absurd ha_at (by decide)

/-- **Lemma `a^nb^n` (`main.tex:459-476`)**: There does not exist any `GRLOWJFA` that accepts the
language `{aⁿ bⁿ | n ≥ 0}`. -/
theorem not_isGRLOWJ_anbnLang : ¬ IsGRLOWJ anbnLang := by
  intro h
  rw [isGRLOWJ_iff] at h
  rcases h with ⟨Q, hfin, A, hlang⟩
  have : Fintype Q := Fintype.ofFinite Q
  let M := Fintype.card Q * A.maxRuleLen
  let K := A.maxRuleLen
  let t := M + K + 1
  have hmem : List.replicate t Alpha2.a ++ List.replicate t Alpha2.b ∈ A.language := by
    rw [hlang, mem_anbnLang_iff]
    exact ⟨t, rfl⟩
  rw [GRLOWJFA.mem_language_iff] at hmem
  rcases hmem with ⟨qf, hqf, hacc⟩
  rcases split_initial_pure_a (by omega : 1 ≤ t) t hacc with
    ⟨t₁, q₁, q₂, t₂, s₁, ht₁, ht₂, hs₁1, hs₁t, hhead1, hrule, hsub1, hov1, hrest1⟩
  have ht₁_le : t₁ ≤ M := by
    by_contra hgt
    push Not at hgt
    rcases hhead1.pump_replicate hgt with ⟨Δ, hΔ, hpump⟩
    have hstep1 : A.Steps ⟨[], A.start, List.replicate (t + Δ) .a ++ List.replicate t .b⟩
        ⟨[], q₁, List.replicate (t - t₁) .a ++ List.replicate t .b⟩ := by
      have heq : List.replicate (t + Δ) Alpha2.a ++ List.replicate t Alpha2.b =
          List.replicate (t₁ + Δ) Alpha2.a ++
            (List.replicate (t - t₁) Alpha2.a ++ List.replicate t Alpha2.b) := by
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2; omega
      rw [heq]
      exact hpump.toSteps [] _
    have hstep2 : A.Step ⟨[], q₁, List.replicate (t - t₁) .a ++ List.replicate t .b⟩
        ⟨List.replicate (t - t₁ - t₂) .a, q₂, List.replicate (t - s₁) .b⟩ := by
      have heq : List.replicate (t - t₁) Alpha2.a ++ List.replicate t Alpha2.b =
          List.replicate (t - t₁ - t₂) Alpha2.a ++
            (List.replicate t₂ Alpha2.a ++ List.replicate s₁ Alpha2.b) ++
            List.replicate (t - s₁) Alpha2.b := by
        have ha : List.replicate (t - t₁ - t₂) Alpha2.a ++ List.replicate t₂ Alpha2.a =
            List.replicate (t - t₁) Alpha2.a := by
          rw [← List.replicate_add]; congr 1; omega
        have hb : List.replicate s₁ Alpha2.b ++ List.replicate (t - s₁) Alpha2.b =
            List.replicate t Alpha2.b := by
          rw [← List.replicate_add]; congr 1; omega
        rw [← ha, ← hb]
        simp only [List.append_assoc]
      rw [heq]
      simpa only [List.nil_append] using GRLOWJFA.Step.jump (A := A) (t := [])
        (v := List.replicate (t - s₁) .b) hrule hsub1 hov1
    have hbad : List.replicate (t + Δ) Alpha2.a ++ List.replicate t Alpha2.b ∈ anbnLang := by
      rw [← hlang, GRLOWJFA.mem_language_iff]
      exact ⟨qf, hqf, hstep1.trans (Relation.ReflTransGen.head hstep2 hrest1)⟩
    rw [mem_anbnLang_iff] at hbad
    rcases hbad with ⟨n, heq⟩
    have hca := congr_arg (List.count Alpha2.a) heq
    have hcb := congr_arg (List.count Alpha2.b) heq
    have hba : (List.replicate t Alpha2.b).count .a = 0 := by simp [List.count_replicate]
    have hab : (List.replicate (t + Δ) Alpha2.a).count .b = 0 := by simp [List.count_replicate]
    have hba' : (List.replicate n Alpha2.b).count .a = 0 := by simp [List.count_replicate]
    have hab' : (List.replicate n Alpha2.a).count .b = 0 := by simp [List.count_replicate]
    simp [List.count_append, hba, hab, hba', hab'] at hca hcb
    omega
  have hrlen : t₂ + s₁ ≤ K := by
    have := A.rule_length_le hrule
    simpa [List.length_append, List.length_replicate] using this
  have hrem_a_pos : 1 ≤ t - t₁ - t₂ := by omega
  have hLne : List.replicate (t - t₁ - t₂) Alpha2.a ≠ [] := by
    intro h0
    have := congr_arg List.length h0
    simp at this
    omega
  rcases pure_right_to_wrap hLne (t - s₁) hrest1 with
    ⟨s₂, q₃, hs₂, hhead2, hno2, hrest2⟩
  have hs₂_le : s₂ ≤ M := by
    by_contra hgt
    push Not at hgt
    rcases hhead2.pump_replicate hgt with ⟨Δ, hΔ, hpump⟩
    have hstep1 : A.Steps ⟨[], A.start, List.replicate t .a ++ List.replicate (t + Δ) .b⟩
        ⟨[], q₁, List.replicate (t - t₁) .a ++ List.replicate (t + Δ) .b⟩ := by
      have heq : List.replicate t Alpha2.a ++ List.replicate (t + Δ) Alpha2.b =
          List.replicate t₁ Alpha2.a ++
            (List.replicate (t - t₁) Alpha2.a ++ List.replicate (t + Δ) Alpha2.b) := by
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2; omega
      rw [heq]
      exact hhead1.toSteps [] _
    have hstep2 : A.Step ⟨[], q₁, List.replicate (t - t₁) .a ++ List.replicate (t + Δ) .b⟩
        ⟨List.replicate (t - t₁ - t₂) .a, q₂, List.replicate (t - s₁ + Δ) .b⟩ := by
      have heq : List.replicate (t - t₁) Alpha2.a ++ List.replicate (t + Δ) Alpha2.b =
          List.replicate (t - t₁ - t₂) Alpha2.a ++
            (List.replicate t₂ Alpha2.a ++ List.replicate s₁ Alpha2.b) ++
            List.replicate (t - s₁ + Δ) Alpha2.b := by
        have ha : List.replicate (t - t₁ - t₂) Alpha2.a ++ List.replicate t₂ Alpha2.a =
            List.replicate (t - t₁) Alpha2.a := by
          rw [← List.replicate_add]; congr 1; omega
        have hb : List.replicate s₁ Alpha2.b ++ List.replicate (t - s₁ + Δ) Alpha2.b =
            List.replicate (t + Δ) Alpha2.b := by
          rw [← List.replicate_add]; congr 1; omega
        rw [← ha, ← hb]
        simp only [List.append_assoc]
      rw [heq]
      simpa only [List.nil_append] using GRLOWJFA.Step.jump (A := A) (t := [])
        (v := List.replicate (t - s₁ + Δ) .b) hrule hsub1 hov1
    have hstep3 : A.Steps ⟨List.replicate (t - t₁ - t₂) .a, q₂, List.replicate (t - s₁ + Δ) .b⟩
        ⟨List.replicate (t - t₁ - t₂) .a, q₃, List.replicate (t - s₁ - s₂) .b⟩ := by
      have heq : List.replicate (t - s₁ + Δ) Alpha2.b =
          List.replicate (s₂ + Δ) Alpha2.b ++ List.replicate (t - s₁ - s₂) Alpha2.b := by
        rw [← List.replicate_add]; congr 1; omega
      rw [heq]
      exact hpump.toSteps _ _
    have hwrap : A.Step ⟨List.replicate (t - t₁ - t₂) .a, q₃, List.replicate (t - s₁ - s₂) .b⟩
        ⟨[], q₃, List.replicate (t - t₁ - t₂) .a ++ List.replicate (t - s₁ - s₂) .b⟩ :=
      .wrap hLne hno2
    have hbad : List.replicate t Alpha2.a ++ List.replicate (t + Δ) Alpha2.b ∈ anbnLang := by
      rw [← hlang, GRLOWJFA.mem_language_iff]
      exact ⟨qf, hqf, ((hstep1.trans (Relation.ReflTransGen.head hstep2 hstep3)).tail hwrap).trans
        hrest2⟩
    rw [mem_anbnLang_iff] at hbad
    rcases hbad with ⟨n, heq⟩
    have hca := congr_arg (List.count Alpha2.a) heq
    have hcb := congr_arg (List.count Alpha2.b) heq
    have hba : (List.replicate (t + Δ) Alpha2.b).count .a = 0 := by simp [List.count_replicate]
    have hab : (List.replicate t Alpha2.a).count .b = 0 := by simp [List.count_replicate]
    have hba' : (List.replicate n Alpha2.b).count .a = 0 := by simp [List.count_replicate]
    have hab' : (List.replicate n Alpha2.a).count .b = 0 := by simp [List.count_replicate]
    simp [List.count_append, hba, hab, hba', hab'] at hca hcb
    omega
  -- Cut-and-paste word `a^(t₁+t₂) b^(s₁+s₂) a^(t-t₁-t₂) b^(t-s₁-s₂)`.
  let w_bad : List Alpha2 :=
    List.replicate (t₁ + t₂) .a ++ List.replicate (s₁ + s₂) .b ++
      (List.replicate (t - t₁ - t₂) .a ++ List.replicate (t - s₁ - s₂) .b)
  have hw_acc : w_bad ∈ A.language := by
    rw [GRLOWJFA.mem_language_iff]
    have h1 : A.Steps ⟨[], A.start, w_bad⟩
        ⟨[], q₁, List.replicate t₂ .a ++ List.replicate (s₁ + s₂) .b ++
          (List.replicate (t - t₁ - t₂) .a ++ List.replicate (t - s₁ - s₂) .b)⟩ := by
      have heq : w_bad = List.replicate t₁ .a ++
          (List.replicate t₂ .a ++ List.replicate (s₁ + s₂) .b ++
            (List.replicate (t - t₁ - t₂) .a ++ List.replicate (t - s₁ - s₂) .b)) := by
        simp only [w_bad, List.replicate_add, List.append_assoc]
      rw [heq]
      exact hhead1.toSteps [] _
    have h2 : A.Step ⟨[], q₁, List.replicate t₂ .a ++ List.replicate (s₁ + s₂) .b ++
          (List.replicate (t - t₁ - t₂) .a ++ List.replicate (t - s₁ - s₂) .b)⟩
        ⟨[], q₂, List.replicate s₂ .b ++
          (List.replicate (t - t₁ - t₂) .a ++ List.replicate (t - s₁ - s₂) .b)⟩ := by
      have heq : List.replicate t₂ Alpha2.a ++ List.replicate (s₁ + s₂) Alpha2.b ++
            (List.replicate (t - t₁ - t₂) Alpha2.a ++ List.replicate (t - s₁ - s₂) Alpha2.b) =
          (List.replicate t₂ Alpha2.a ++ List.replicate s₁ Alpha2.b) ++
            (List.replicate s₂ Alpha2.b ++
              (List.replicate (t - t₁ - t₂) Alpha2.a ++
                List.replicate (t - s₁ - s₂) Alpha2.b)) := by
        simp only [List.replicate_add, List.append_assoc]
      rw [heq]
      exact A.step_head hrule
    have h3 : A.Steps ⟨[], q₂, List.replicate s₂ .b ++
          (List.replicate (t - t₁ - t₂) .a ++ List.replicate (t - s₁ - s₂) .b)⟩
        ⟨[], q₃, List.replicate (t - t₁ - t₂) .a ++ List.replicate (t - s₁ - s₂) .b⟩ :=
      hhead2.toSteps [] _
    exact ⟨qf, hqf, (h1.trans (Relation.ReflTransGen.head h2 h3)).trans hrest2⟩
  rw [hlang] at hw_acc
  have hw_eq : w_bad =
      List.replicate (t₁ + t₂) .a ++ [.b] ++ List.replicate (s₁ + s₂ - 1) .b ++
        [.a] ++ (List.replicate (t - t₁ - t₂ - 1) .a ++ List.replicate (t - s₁ - s₂) .b) := by
    have hb1 : List.replicate (s₁ + s₂) Alpha2.b = [.b] ++ List.replicate (s₁ + s₂ - 1) .b := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s₁ + s₂ ≠ 0)
      rw [hk, List.replicate_succ]; simp
    have ha1 : List.replicate (t - t₁ - t₂) Alpha2.a =
        [.a] ++ List.replicate (t - t₁ - t₂ - 1) .a := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - t₁ - t₂ ≠ 0)
      rw [hk, List.replicate_succ]; simp
    simp only [w_bad, hb1, ha1, List.append_assoc]
  rw [hw_eq] at hw_acc
  exact not_mem_anbnLang_of_b_before_a hw_acc

end Papers.arxiv_2106_02937
