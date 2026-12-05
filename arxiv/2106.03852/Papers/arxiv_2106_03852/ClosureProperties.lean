module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Circular One-Way Jumping Finite Automata", arXiv:2106.03852,
   https://arxiv.org/abs/2106.03852. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2106_03852.KleeneStarNonClosure
public import Papers.arxiv_2106_03852.NonGRCOWJ

/-!
# Closure Properties of `GRCOWJ` and `GLCOWJ` (Section 7, Proposition 8)

This module completes Section 7 (``) of `arXiv:2106.03852`, proving that neither
`GRCOWJ` nor `GLCOWJ` is closed under intersection, concatenation, reversal, or Kleene star.

## Main definitions

- `aStarBStarLang`: the regular language `a^* b^*` over `BinSym`.
- `cEqBinLang`: the language `c {w ∈ {a, b}* | |w|_a = |w|_b}` over `TriSym`.

## Main results

- `GRCOWJ_not_closed_inter`, `GRCOWJ_not_closed_mul`, `GRCOWJ_not_closed_reverse`,
  `GRCOWJ_non_closure_properties` (Proposition 8 for `GRCOWJ`).
- `GLCOWJ_not_closed_inter`, `GLCOWJ_not_closed_mul`, `GLCOWJ_not_closed_reverse`,
  `GLCOWJ_non_closure_properties` (Proposition 8 for `GLCOWJ`).
-/

public section

namespace Papers.arxiv_2106_03852

open scoped Computability

universe u

private lemma isRegular_singleton_word {α : Type u} (a : α) :
    ({[a]} : Language α).IsRegular := by
  classical
  let M : DFA α (Fin 3) :=
    { step := fun s c =>
        match s with
        | ⟨0, _⟩ => if c = a then 1 else 2
        | ⟨1, _⟩ => 2
        | ⟨2, _⟩ => 2
      start := 0
      accept := {1} }
  refine Language.isRegular_iff.{_, 0}.mpr ⟨Fin 3, inferInstance, M, ?_⟩
  have hdead : ∀ w : List α, M.evalFrom 2 w = 2 := by
    intro w
    induction w with
    | nil => rfl
    | cons _ _ ih => simpa [DFA.evalFrom_cons, M] using ih
  ext w
  change M.eval w ∈ M.accept ↔ w = [a]
  cases w with
  | nil => simp [DFA.eval, M]
  | cons c cs =>
    rw [DFA.eval, DFA.evalFrom_cons]
    by_cases hca : c = a
    · subst hca
      have hstep0 : M.step M.start c = 1 := by simp [M]
      rw [hstep0]
      cases cs with
      | nil => simp [M]
      | cons d ds =>
        rw [DFA.evalFrom_cons]
        have hstep1 : M.step 1 d = 2 := rfl
        rw [hstep1, hdead]
        simp [M]
    · have hstep0 : M.step M.start c = 2 := by simp [M, hca]
      rw [hstep0, hdead]
      simp [M, hca]


/-! ### Proposition 8: Non-Closure under Intersection, Concatenation, Reversal, and Kleene Star -/

/-- The regular language `a^* b^*` over `BinSym`. -/
def aStarBStarLang : Language BinSym :=
  {w : List BinSym | ∃ m n : ℕ, w = List.replicate m .a ++ List.replicate n .b}

/-- Membership characterization for `aStarBStarLang`. -/
theorem mem_aStarBStarLang_iff {w : List BinSym} :
    w ∈ aStarBStarLang ↔ ∃ m n : ℕ, w = List.replicate m .a ++ List.replicate n .b :=
  Iff.rfl

/-- `a^* b^*` is a regular language. -/
theorem aStarBStarLang_isRegular : aStarBStarLang.IsRegular := by
  let M : DFA BinSym (Fin 3) :=
    { step := fun s c =>
        match s, c with
        | ⟨0, _⟩, .a => 0
        | ⟨0, _⟩, .b => 1
        | ⟨1, _⟩, .b => 1
        | ⟨1, _⟩, .a => 2
        | ⟨2, _⟩, _ => 2
      start := 0
      accept := {0, 1} }
  refine Language.isRegular_iff.{_, 0}.mpr ⟨Fin 3, inferInstance, M, ?_⟩
  have hdead : ∀ w : List BinSym, M.evalFrom 2 w = 2 := by
    intro w
    induction w with
    | nil => rfl
    | cons _ _ ih => simpa [DFA.evalFrom_cons, M] using ih
  have h1_iff : ∀ w : List BinSym, M.evalFrom 1 w ∈ M.accept ↔ ∃ n, w = List.replicate n .b := by
    intro w
    induction w with
    | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp [M]⟩
    | cons c cs ih =>
      rw [DFA.evalFrom_cons]
      cases c with
      | a =>
        have hstep : M.step 1 .a = 2 := rfl
        rw [hstep, hdead]
        constructor
        · intro h; simp [M] at h
        · rintro ⟨n, hn⟩
          cases n with
          | zero => simp at hn
          | succ _ => simp [List.replicate_succ] at hn
      | b =>
        have hstep : M.step 1 .b = 1 := rfl
        rw [hstep, ih]
        constructor
        · rintro ⟨n, rfl⟩; exact ⟨n + 1, by rw [List.replicate_succ]⟩
        · rintro ⟨n, hn⟩
          cases n with
          | zero => simp at hn
          | succ n' =>
            simp only [List.replicate_succ, List.cons.injEq, true_and] at hn
            exact ⟨n', hn⟩
  have h0_iff : ∀ w : List BinSym, M.evalFrom 0 w ∈ M.accept ↔
      ∃ m n, w = List.replicate m .a ++ List.replicate n .b := by
    intro w
    induction w with
    | nil => exact ⟨fun _ => ⟨0, 0, rfl⟩, fun _ => by simp [M]⟩
    | cons c cs ih =>
      rw [DFA.evalFrom_cons]
      cases c with
      | a =>
        have hstep : M.step 0 .a = 0 := rfl
        rw [hstep, ih]
        constructor
        · rintro ⟨m, n, rfl⟩; exact ⟨m + 1, n, by rw [List.replicate_succ, List.cons_append]⟩
        · rintro ⟨m, n, hn⟩
          cases m with
          | zero =>
            cases n with
            | zero => simp at hn
            | succ _ => simp [List.replicate_succ] at hn
          | succ m' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hn
            exact ⟨m', n, hn⟩
      | b =>
        have hstep : M.step 0 .b = 1 := rfl
        rw [hstep, h1_iff]
        constructor
        · rintro ⟨n, rfl⟩; exact ⟨0, n + 1, by simp [List.replicate_succ]⟩
        · rintro ⟨m, n, hn⟩
          cases m with
          | zero =>
            cases n with
            | zero => simp at hn
            | succ n' =>
              simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                List.cons.injEq, true_and] at hn
              exact ⟨n', hn⟩
          | succ _ => simp [List.replicate_succ] at hn
  ext w
  rw [DFA.mem_accepts, mem_aStarBStarLang_iff]
  exact h0_iff w

/-- `a^* b^* ⊓ L_{ab} = {a^n b^n | n ≥ 0}`. -/
theorem aStarBStarLang_inf_labLang : aStarBStarLang ⊓ labLang = anbnLang := by
  ext w
  change (w ∈ aStarBStarLang ∧ w ∈ labLang) ↔ w ∈ anbnLang
  simp only [mem_aStarBStarLang_iff, mem_anbnLang_iff]
  constructor
  · rintro ⟨⟨m, n, rfl⟩, hlab⟩
    have hcnt := labLang_count_a_eq_b hlab
    have hab : (BinSym.a == BinSym.b) = false := rfl
    have hba : (BinSym.b == BinSym.a) = false := rfl
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte, hab, hba,
      Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hcnt
    subst hcnt
    exact ⟨m, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n, n, rfl⟩, anbn_mem_labLang n⟩

/-- **Proposition 8(1) (`GRCOWJ`)**: Over any finite alphabet with at least `2` symbols, `GRCOWJ`
is not closed under intersection. -/
theorem GRCOWJ_not_closed_inter {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    ∃ L₁ ∈ GRCOWJ α, ∃ L₂ ∈ GRCOWJ α, L₁ ⊓ L₂ ∉ GRCOWJ α := by
  obtain ⟨f⟩ := exists_embedding_binSym hcard
  have h1 : IsGRCOWJ aStarBStarLang :=
    mem_GRCOWJ.mp (ROWJ_subset_GRCOWJ (REG_subset_ROWJ (mem_REG.mpr aStarBStarLang_isRegular)))
  refine ⟨Language.map f aStarBStarLang, mem_GRCOWJ.mpr ((isGRCOWJ_map_iff f).mpr h1),
    Language.map f labLang, mem_GRCOWJ.mpr ((isGRCOWJ_map_iff f).mpr labLang_isGRCOWJ), ?_⟩
  intro hinter
  rw [← language_map_inf, aStarBStarLang_inf_labLang] at hinter
  exact anbnLang_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp (mem_GRCOWJ.mp hinter))

/-- **Proposition 8(1) (`GLCOWJ`)**: Over any finite alphabet with at least `2` symbols, `GLCOWJ`
is not closed under intersection. -/
theorem GLCOWJ_not_closed_inter {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    ∃ L₁ ∈ GLCOWJ α, ∃ L₂ ∈ GLCOWJ α, L₁ ⊓ L₂ ∉ GLCOWJ α := by
  obtain ⟨L₁, hL₁, L₂, hL₂, hnot⟩ := GRCOWJ_not_closed_inter hcard
  refine ⟨L₁.reverse, mem_GLCOWJ.mpr (isGLCOWJ_reverse_iff.mpr (mem_GRCOWJ.mp hL₁)),
    L₂.reverse, mem_GLCOWJ.mpr (isGLCOWJ_reverse_iff.mpr (mem_GRCOWJ.mp hL₂)), ?_⟩
  intro hinter
  rw [← language_reverse_inf] at hinter
  exact hnot (mem_GRCOWJ.mpr (isGLCOWJ_reverse_iff.mp (mem_GLCOWJ.mp hinter)))

/-- `L_{ab} {c} ∉ GRCOWJ` (Proposition 8(2) core). -/
theorem labLang_mul_c_not_isGRCOWJ :
    ¬ IsGRCOWJ (Language.map binToTri labLang * ({[TriSym.c]} : Language TriSym)) := by
  apply not_isGRCOWJ_of_ternary_end_c
  · intro w hw
    obtain ⟨u, _, _, rfl, rfl⟩ := Language.mem_mul.mp hw
    exact ⟨u, rfl⟩
  · intro w hw
    obtain ⟨_, hu, _, rfl, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨u₀, hu₀, rfl⟩ := mem_language_map_iff.mp hu
    have hca : (TriSym.c == TriSym.a) = false := rfl
    have hcb : (TriSym.c == TriSym.b) = false := rfl
    simp only [List.count_append, List.count_singleton, hca, hcb, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, count_map_binToTri_a, count_map_binToTri_b]
    exact labLang_count_a_eq_b hu₀
  · intro n
    refine ⟨List.replicate n .b, fun z hz => by
        rw [(List.mem_replicate.mp hz).2]; decide, ?_⟩
    rw [Language.mem_mul]
    refine ⟨List.replicate n .a ++ List.replicate n .b, ?_, [.c], rfl, rfl⟩
    rw [mem_language_map_iff]
    refine ⟨List.replicate n .a ++ List.replicate n .b, anbn_mem_labLang n, ?_⟩
    have hba : binToTri BinSym.a = TriSym.a := rfl
    have hbb : binToTri BinSym.b = TriSym.b := rfl
    simp [List.map_append, List.map_replicate, hba, hbb]

/-- **Proposition 8(2) (`GRCOWJ`)**: Over any finite alphabet with at least `3` symbols, `GRCOWJ`
is not closed under concatenation. -/
theorem GRCOWJ_not_closed_mul {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ∃ L₁ ∈ GRCOWJ α, ∃ L₂ ∈ GRCOWJ α, L₁ * L₂ ∉ GRCOWJ α := by
  obtain ⟨f⟩ := exists_embedding_triSym hcard
  have h1 : IsGRCOWJ (Language.map binToTri labLang) :=
    (isGRCOWJ_map_iff binToTri).mpr labLang_isGRCOWJ
  have h2 : IsGRCOWJ ({[TriSym.c]} : Language TriSym) :=
    mem_GRCOWJ.mp (ROWJ_subset_GRCOWJ (REG_subset_ROWJ
      (mem_REG.mpr (isRegular_singleton_word TriSym.c))))
  refine ⟨Language.map f (Language.map binToTri labLang),
    mem_GRCOWJ.mpr ((isGRCOWJ_map_iff f).mpr h1),
    Language.map f ({[TriSym.c]} : Language TriSym),
    mem_GRCOWJ.mpr ((isGRCOWJ_map_iff f).mpr h2), ?_⟩
  intro hmul
  rw [← language_map_mul] at hmul
  exact labLang_mul_c_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp (mem_GRCOWJ.mp hmul))

/-- **Proposition 8(2) (`GLCOWJ`)**: Over any finite alphabet with at least `3` symbols, `GLCOWJ`
is not closed under concatenation. -/
theorem GLCOWJ_not_closed_mul {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ∃ L₁ ∈ GLCOWJ α, ∃ L₂ ∈ GLCOWJ α, L₁ * L₂ ∉ GLCOWJ α := by
  obtain ⟨L₁, hL₁, L₂, hL₂, hnot⟩ := GRCOWJ_not_closed_mul hcard
  refine ⟨L₂.reverse, mem_GLCOWJ.mpr (isGLCOWJ_reverse_iff.mpr (mem_GRCOWJ.mp hL₂)),
    L₁.reverse, mem_GLCOWJ.mpr (isGLCOWJ_reverse_iff.mpr (mem_GRCOWJ.mp hL₁)), ?_⟩
  intro hmul
  rw [← language_reverse_mul] at hmul
  exact hnot (mem_GRCOWJ.mpr (isGLCOWJ_reverse_iff.mp (mem_GLCOWJ.mp hmul)))

/-- The language `c {w ∈ {a, b}* | |w|_a = |w|_b}` over `TriSym` (Proposition 8(3)). -/
def cEqBinLang : Language TriSym :=
  ({[TriSym.c]} : Language TriSym) * Language.map binToTri equalCountBinLang

private inductive CEqState
  | s0
  | q0
  | q1
  | dead
  deriving DecidableEq

private instance : Fintype CEqState where
  elems := {.s0, .q0, .q1, .dead}
  complete x := by cases x <;> simp

private def cEqRules : Finset (LetterRule TriSym CEqState) :=
  {LetterRule.mk .s0 .c .q0, LetterRule.mk .s0 .a .dead, LetterRule.mk .s0 .b .dead,
   LetterRule.mk .q0 .a .q1, LetterRule.mk .q0 .c .dead,
   LetterRule.mk .q1 .b .q0, LetterRule.mk .q1 .c .dead}

private def cEqROWJFA : ROWJFA TriSym CEqState where
  start := .s0
  accept := {.q0}
  rules := cEqRules
  deterministic p x q₁ q₂ h1 h2 := by
    simp only [cEqRules, Finset.mem_insert, Finset.mem_singleton, LetterRule.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ |
      ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ <;> simp_all

/-- `c {w ∈ {a, b}* | |w|_a = |w|_b} ∈ ROWJ` (and hence in `GRCOWJ`). -/
theorem cEqBinLang_isROWJ : IsROWJ cEqBinLang := by
  rw [isROWJ_iff]
  refine ⟨CEqState, inferInstance, cEqROWJFA, ?_⟩
  have hdead_no : ∀ {w c}, cEqROWJFA.Step (.dead, w) c → False := by
    intro w c hst
    cases hst with
    | @jump _ _ _ _ _ hr _ =>
      simp only [cEqROWJFA, cEqRules, Finset.mem_insert, Finset.mem_singleton,
        LetterRule.mk.injEq] at hr
      rcases hr with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ |
        ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> cases h0
  have hdead_acc : ∀ {w}, cEqROWJFA.StepStar (.dead, w) (.q0, []) → False := by
    intro w h
    rcases Relation.ReflTransGen.cases_head h with hEq | ⟨_, hst, _⟩
    · have := (Prod.mk.inj hEq).1; cases this
    · exact hdead_no hst
  have hab : (TriSym.a == TriSym.b) = false := rfl
  have hac : (TriSym.a == TriSym.c) = false := rfl
  have hba : (TriSym.b == TriSym.a) = false := rfl
  have hbc : (TriSym.b == TriSym.c) = false := rfl
  have hca : (TriSym.c == TriSym.a) = false := rfl
  have hcb : (TriSym.c == TriSym.b) = false := rfl
  have hsound : ∀ c : CEqState × List TriSym, cEqROWJFA.StepStar c (.q0, []) →
      (c.1 = .q0 → TriSym.c ∉ c.2 ∧ c.2.count .a = c.2.count .b) ∧
      (c.1 = .q1 → TriSym.c ∉ c.2 ∧ c.2.count .a + 1 = c.2.count .b) := by
    intro c h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨fun _ => ⟨by simp, rfl⟩, fun h0 => by cases h0⟩
    | @head c₁ c₂ hst htail ih =>
      cases hst with
      | @jump p q ch u v hr _ =>
        dsimp only at ih ⊢
        simp only [cEqROWJFA, cEqRules, Finset.mem_insert, Finset.mem_singleton,
          LetterRule.mk.injEq] at hr
        constructor
        · rintro rfl
          rcases hr with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩ |
            ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> try cases h0
          · obtain ⟨hnoc, hcnt⟩ := ih.2 rfl
            refine ⟨fun hc => ?_, ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hc
              rcases hc with (h1 | h2) | h3
              · exact hnoc (List.mem_append_right _ h1)
              · cases h2
              · exact hnoc (List.mem_append_left _ h3)
            · simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
                hab, Bool.false_eq_true] at hcnt ⊢
              omega
          · exact False.elim (hdead_acc htail)
        · rintro rfl
          rcases hr with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ |
            ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> try cases h0
          · obtain ⟨hnoc, hcnt⟩ := ih.1 rfl
            refine ⟨fun hc => ?_, ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hc
              rcases hc with (h1 | h2) | h3
              · exact hnoc (List.mem_append_right _ h1)
              · cases h2
              · exact hnoc (List.mem_append_left _ h3)
            · simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
                hba, Bool.false_eq_true] at hcnt ⊢
              omega
          · exact False.elim (hdead_acc htail)
  have hsplit_first : ∀ (s : TriSym) (l : List TriSym), s ∈ l →
      ∃ u v, l = u ++ [s] ++ v ∧ s ∉ u := by
    intro s l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hm
      by_cases hx : x = s
      · subst hx; exact ⟨[], xs, rfl, by simp⟩
      · have hxs : s ∈ xs := by
          rcases List.mem_cons.mp hm with h0 | h1
          · exact absurd h0.symm hx
          · exact h1
        obtain ⟨u, v, rfl, hu⟩ := ih hxs
        exact ⟨x :: u, v, rfl, by simp [Ne.symm hx, hu]⟩
  have hcompl : ∀ n (w : List TriSym), w.length = n → TriSym.c ∉ w →
      (w.count .a = w.count .b → cEqROWJFA.StepStar (.q0, w) (.q0, [])) ∧
      (w.count .a + 1 = w.count .b → cEqROWJFA.StepStar (.q1, w) (.q0, [])) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hlen hnoc
      constructor
      · intro hcnt
        cases w with
        | nil => exact Relation.ReflTransGen.refl
        | cons x xs =>
          have ha_pos : 0 < (x :: xs).count .a := by
            cases x with
            | a => simp
            | b =>
              simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hba,
                Bool.false_eq_true] at hcnt ⊢
              omega
            | c => exact absurd List.mem_cons_self hnoc
          obtain ⟨u, v, hEq, hu⟩ := hsplit_first .a (x :: xs) (List.count_pos_iff.mp ha_pos)
          have hnoc_vu : TriSym.c ∉ v ++ u := by
            intro hc
            apply hnoc
            rw [hEq]
            rcases List.mem_append.mp hc with hv | hu'
            · exact List.mem_append_right _ hv
            · exact List.mem_append_left _ (List.mem_append_left _ hu')
          have hno : ∀ d ∈ u, d ∉ cEqROWJFA.activeLetters .q0 := by
            intro d hd hact
            obtain ⟨q', hq'⟩ := (ROWJFA.mem_activeLetters_iff cEqROWJFA).mp hact
            simp only [cEqROWJFA, cEqRules, Finset.mem_insert, Finset.mem_singleton,
              LetterRule.mk.injEq] at hq'
            rcases hq' with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, _⟩ |
              ⟨_, rfl, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> try cases h0
            · exact hu hd
            · exact hnoc_vu (List.mem_append_right _ hd)
          have hst : cEqROWJFA.Step (.q0, x :: xs) (.q1, v ++ u) := by
            rw [hEq]; exact ROWJFA.Step.jump (by simp [cEqROWJFA, cEqRules]) hno
          have hlen' : (v ++ u).length < n := by
            have := congrArg List.length hEq
            simp only [List.length_append, List.length_singleton] at this
            simp only [List.length_append]
            omega
          have hcnt' : (v ++ u).count .a + 1 = (v ++ u).count .b := by
            rw [hEq] at hcnt
            simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
              hab, Bool.false_eq_true] at hcnt ⊢
            omega
          exact Relation.ReflTransGen.head hst ((ih _ hlen' (v ++ u) rfl hnoc_vu).2 hcnt')
      · intro hcnt
        have hb_pos : 0 < w.count .b := by omega
        obtain ⟨u, v, hEq, hu⟩ := hsplit_first .b w (List.count_pos_iff.mp hb_pos)
        have hnoc_vu : TriSym.c ∉ v ++ u := by
          intro hc
          apply hnoc
          rw [hEq]
          rcases List.mem_append.mp hc with hv | hu'
          · exact List.mem_append_right _ hv
          · exact List.mem_append_left _ (List.mem_append_left _ hu')
        have hno : ∀ d ∈ u, d ∉ cEqROWJFA.activeLetters .q1 := by
          intro d hd hact
          obtain ⟨q', hq'⟩ := (ROWJFA.mem_activeLetters_iff cEqROWJFA).mp hact
          simp only [cEqROWJFA, cEqRules, Finset.mem_insert, Finset.mem_singleton,
            LetterRule.mk.injEq] at hq'
          rcases hq' with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ |
            ⟨h0, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> try cases h0
          · exact hu hd
          · exact hnoc_vu (List.mem_append_right _ hd)
        have hst : cEqROWJFA.Step (.q1, w) (.q0, v ++ u) := by
          rw [hEq]; exact ROWJFA.Step.jump (by simp [cEqROWJFA, cEqRules]) hno
        have hlen' : (v ++ u).length < n := by
          have := congrArg List.length hEq
          simp only [List.length_append, List.length_singleton] at this
          simp only [List.length_append]
          omega
        have hcnt' : (v ++ u).count .a = (v ++ u).count .b := by
          rw [hEq] at hcnt
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
            hba, Bool.false_eq_true] at hcnt ⊢
          omega
        exact Relation.ReflTransGen.head hst ((ih _ hlen' (v ++ u) rfl hnoc_vu).1 hcnt')
  ext w
  rw [ROWJFA.mem_accepts_iff, cEqBinLang, Language.mem_mul]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    have hq0 : qf = .q0 := by simpa [cEqROWJFA] using hqf
    subst hq0
    rcases Relation.ReflTransGen.cases_head hs with hEq | ⟨⟨q₁, w₁⟩, hst0, hrest⟩
    · have := (Prod.mk.inj hEq).1; cases this
    · cases hst0 with
      | @jump _ _ ch u v hr hno =>
        have hu_nil : u = [] := by
          cases u with
          | nil => rfl
          | cons d _ =>
            exfalso
            apply hno d List.mem_cons_self
            rw [ROWJFA.mem_activeLetters_iff]
            cases d with
            | a => exact ⟨.dead, by simp [cEqROWJFA, cEqRules]⟩
            | b => exact ⟨.dead, by simp [cEqROWJFA, cEqRules]⟩
            | c => exact ⟨.q0, by simp [cEqROWJFA, cEqRules]⟩
        subst hu_nil
        simp only [List.nil_append, List.append_nil] at hrest ⊢
        simp only [cEqROWJFA, cEqRules, Finset.mem_insert, Finset.mem_singleton,
          LetterRule.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
          ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> try cases h0
        · obtain ⟨hnoc, hcnt⟩ := (hsound (.q0, v) hrest).1 rfl
          obtain ⟨v₀, rfl⟩ := exists_map_binToTri_of_not_mem_c v hnoc
          refine ⟨[.c], rfl, v₀.map binToTri, ?_, rfl⟩
          rw [mem_language_map_iff]
          refine ⟨v₀, ?_, rfl⟩
          rw [mem_equalCountBinLang_iff, ← count_map_binToTri_a, ← count_map_binToTri_b]
          exact hcnt
        · exact False.elim (hdead_acc hrest)
        · exact False.elim (hdead_acc hrest)
  · rintro ⟨_, rfl, _, hmap, rfl⟩
    obtain ⟨w₀, hw₀, rfl⟩ := mem_language_map_iff.mp hmap
    have hcnt : (w₀.map binToTri).count .a = (w₀.map binToTri).count .b := by
      rw [count_map_binToTri_a, count_map_binToTri_b]
      exact mem_equalCountBinLang_iff.mp hw₀
    have hfirst : cEqROWJFA.Step (.s0, [.c] ++ w₀.map binToTri) (.q0, w₀.map binToTri) := by
      simpa using ROWJFA.Step.jump (A := cEqROWJFA) (x := []) (a := .c) (y := w₀.map binToTri)
        (by simp [cEqROWJFA, cEqRules]) (by simp)
    refine ⟨.q0, by simp [cEqROWJFA], Relation.ReflTransGen.head hfirst ?_⟩
    exact (hcompl _ _ rfl (not_mem_c_map_binToTri w₀)).1 hcnt

/-- `(c {w ∈ {a, b}* | |w|_a = |w|_b})^R ∉ GRCOWJ` (Proposition 8(3) core). -/
theorem cEqBinLang_reverse_not_isGRCOWJ : ¬ IsGRCOWJ cEqBinLang.reverse := by
  have hrev_eq : cEqBinLang.reverse =
      Language.map binToTri equalCountBinLang * ({[TriSym.c]} : Language TriSym) := by
    rw [cEqBinLang, language_reverse_mul]
    have hc : ({[TriSym.c]} : Language TriSym).reverse = {[TriSym.c]} := by
      ext w
      change w.reverse = [TriSym.c] ↔ w = [TriSym.c]
      exact ⟨fun h => by simpa using congrArg List.reverse h, fun h => by simp [h]⟩
    have heq : (Language.map binToTri equalCountBinLang).reverse =
        Language.map binToTri equalCountBinLang := by
      rw [language_map_reverse]
      congr 1
      ext w
      simp only [Language.mem_reverse, mem_equalCountBinLang_iff, List.count_reverse]
    rw [hc, heq]
  rw [hrev_eq]
  apply not_isGRCOWJ_of_ternary_end_c
  · intro w hw
    obtain ⟨u, _, _, rfl, rfl⟩ := Language.mem_mul.mp hw
    exact ⟨u, rfl⟩
  · intro w hw
    obtain ⟨_, hu, _, rfl, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨u₀, hu₀, rfl⟩ := mem_language_map_iff.mp hu
    have hca : (TriSym.c == TriSym.a) = false := rfl
    have hcb : (TriSym.c == TriSym.b) = false := rfl
    simp only [List.count_append, List.count_singleton, hca, hcb, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, count_map_binToTri_a, count_map_binToTri_b]
    exact mem_equalCountBinLang_iff.mp hu₀
  · intro n
    refine ⟨List.replicate n .b, fun z hz => by
        rw [(List.mem_replicate.mp hz).2]; decide, ?_⟩
    rw [Language.mem_mul]
    refine ⟨List.replicate n .a ++ List.replicate n .b, ?_, [.c], rfl, rfl⟩
    rw [mem_language_map_iff]
    have hba : binToTri BinSym.a = TriSym.a := rfl
    have hbb : binToTri BinSym.b = TriSym.b := rfl
    refine ⟨List.replicate n .a ++ List.replicate n .b, ?_, by
        simp [List.map_append, List.map_replicate, hba, hbb]⟩
    rw [mem_equalCountBinLang_iff]
    have hab : (BinSym.a == BinSym.b) = false := rfl
    have hba' : (BinSym.b == BinSym.a) = false := rfl
    simp [List.count_append, List.count_replicate, hab, hba']

/-- **Proposition 8(3) (`GRCOWJ`)**: Over any finite alphabet with at least `3` symbols, `GRCOWJ`
is not closed under reversal. -/
theorem GRCOWJ_not_closed_reverse {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ∃ L ∈ GRCOWJ α, L.reverse ∉ GRCOWJ α := by
  obtain ⟨f⟩ := exists_embedding_triSym hcard
  have h1 : IsGRCOWJ cEqBinLang :=
    mem_GRCOWJ.mp (ROWJ_subset_GRCOWJ (mem_ROWJ.mpr cEqBinLang_isROWJ))
  refine ⟨Language.map f cEqBinLang, mem_GRCOWJ.mpr ((isGRCOWJ_map_iff f).mpr h1), ?_⟩
  intro hrev
  rw [language_map_reverse] at hrev
  exact cEqBinLang_reverse_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp (mem_GRCOWJ.mp hrev))

/-- **Proposition 8(3) (`GLCOWJ`)**: Over any finite alphabet with at least `3` symbols, `GLCOWJ`
is not closed under reversal. -/
theorem GLCOWJ_not_closed_reverse {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ∃ L ∈ GLCOWJ α, L.reverse ∉ GLCOWJ α := by
  obtain ⟨L, hL, hnot⟩ := GRCOWJ_not_closed_reverse hcard
  refine ⟨L.reverse, mem_GLCOWJ.mpr (isGLCOWJ_reverse_iff.mpr (mem_GRCOWJ.mp hL)), ?_⟩
  intro hrev
  rw [Language.reverse_reverse] at hrev
  exact hnot (mem_GRCOWJ.mpr (isGRCOWJ_reverse_iff.mpr (mem_GLCOWJ.mp hrev)))

/-- **Proposition 8 (`GRCOWJ`)**: Over any finite alphabet with at least `3` symbols, `GRCOWJ` is
not closed under intersection, concatenation, reversal, or Kleene star. -/
theorem GRCOWJ_non_closure_properties {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    (∃ L₁ ∈ GRCOWJ α, ∃ L₂ ∈ GRCOWJ α, L₁ ⊓ L₂ ∉ GRCOWJ α) ∧
    (∃ L₁ ∈ GRCOWJ α, ∃ L₂ ∈ GRCOWJ α, L₁ * L₂ ∉ GRCOWJ α) ∧
    (∃ L ∈ GRCOWJ α, L.reverse ∉ GRCOWJ α) ∧
    (∃ L ∈ GRCOWJ α, L∗ ∉ GRCOWJ α) :=
  ⟨GRCOWJ_not_closed_inter (by omega), GRCOWJ_not_closed_mul hcard,
   GRCOWJ_not_closed_reverse hcard, GRCOWJ_not_closed_kstar hcard⟩

/-- **Proposition 8 (`GLCOWJ`)**: Over any finite alphabet with at least `3` symbols, `GLCOWJ` is
not closed under intersection, concatenation, reversal, or Kleene star. -/
theorem GLCOWJ_non_closure_properties {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    (∃ L₁ ∈ GLCOWJ α, ∃ L₂ ∈ GLCOWJ α, L₁ ⊓ L₂ ∉ GLCOWJ α) ∧
    (∃ L₁ ∈ GLCOWJ α, ∃ L₂ ∈ GLCOWJ α, L₁ * L₂ ∉ GLCOWJ α) ∧
    (∃ L ∈ GLCOWJ α, L.reverse ∉ GLCOWJ α) ∧
    (∃ L ∈ GLCOWJ α, L∗ ∉ GLCOWJ α) :=
  ⟨GLCOWJ_not_closed_inter (by omega), GLCOWJ_not_closed_mul hcard,
   GLCOWJ_not_closed_reverse hcard, GLCOWJ_not_closed_kstar hcard⟩

end Papers.arxiv_2106_03852
