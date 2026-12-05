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

public import Papers.arxiv_2106_03852.ReversalDuality
import Mathlib.Data.Finset.Image

/-!
# Alphabet-Embedding Transfer Lemmas

This module proves that injective alphabet embeddings `f : α ↪ β` preserve and reflect membership
in `GLCOWJ`, `ROWJ`, `LOWJ`, and preserve membership in `GRLOWJ` and `GLLOWJ`, enabling sharp
separations proved over `BinSym` or `TriSym` to lift to arbitrary finite alphabets of cardinality
at least `2` or `3`.

## Main results

- `mem_language_map_iff` and `language_map_reverse`.
- `isGLCOWJ_map_iff`, `isROWJ_map_iff`, `isLOWJ_map_iff`.
- `GRLOWJFA.mapSym`, `GRLOWJFA.accepts_mapSym`, `isGRLOWJ_map`, `isGLLOWJ_map`.
-/

public section

namespace Papers.arxiv_2106_03852

universe u v w

/-- Membership characterization for `Language.map`. -/
theorem mem_language_map_iff {α : Type u} {β : Type w} {f : α → β} {L : Language α}
    {w : List β} : w ∈ Language.map f L ↔ ∃ u : List α, u ∈ L ∧ u.map f = w :=
  Iff.rfl

/-- `Language.map f` commutes with `Language.reverse`. -/
theorem language_map_reverse {α : Type u} {β : Type w} (f : α → β) (L : Language α) :
    (Language.map f L).reverse = Language.map f L.reverse := by
  ext w
  rw [Language.mem_reverse, mem_language_map_iff, mem_language_map_iff]
  constructor
  · rintro ⟨u, hu, heq⟩
    refine ⟨u.reverse, ?_, ?_⟩
    · rw [Language.mem_reverse, List.reverse_reverse]; exact hu
    · rw [List.map_reverse, heq, List.reverse_reverse]
  · rintro ⟨u, hu, heq⟩
    refine ⟨u.reverse, ?_, ?_⟩
    · rwa [Language.mem_reverse] at hu
    · rw [List.map_reverse, heq]

/-- Mapping a language along an injective alphabet map preserves and reflects `IsGLCOWJ`. -/
theorem isGLCOWJ_map_iff {α : Type u} {β : Type w} (f : α ↪ β) {L : Language α} :
    IsGLCOWJ (Language.map f L) ↔ IsGLCOWJ L := by
  rw [← isGRCOWJ_reverse_iff, language_map_reverse, isGRCOWJ_map_iff, isGRCOWJ_reverse_iff]

/-- Embed a `ROWJFA` along an injective alphabet map. -/
noncomputable def ROWJFA.mapSym {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : ROWJFA α Q) : ROWJFA β Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image (LetterRule.mapSym f)
  deterministic := by
    classical
    intro p a q₁ q₂ h₁ h₂
    obtain ⟨⟨p₁, a₁, q₁'⟩, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨p₂, a₂, q₂'⟩, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    simp only [LetterRule.mapSym_mk, LetterRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, ha, rfl⟩
    have ha' : a₂ = a₁ := f.injective ha
    subst ha'
    exact A.deterministic _ _ q₁' q₂' hr₁ hr₂

/-- The mapped `ROWJFA` has the same start state. -/
@[simp] theorem ROWJFA.mapSym_start {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : ROWJFA α Q) : (A.mapSym f).start = A.start := by cases A; rfl

/-- The mapped `ROWJFA` has the same accepting states. -/
@[simp] theorem ROWJFA.mapSym_accept {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : ROWJFA α Q) : (A.mapSym f).accept = A.accept := by cases A; rfl

/-- Mapping a language along an injective alphabet map preserves and reflects `IsROWJ`. -/
theorem isROWJ_map_iff {α : Type u} {β : Type w} (f : α ↪ β) {L : Language α} :
    IsROWJ (Language.map f L) ↔ IsROWJ L := by
  classical
  rw [isROWJ_iff, isROWJ_iff]
  constructor
  · rintro ⟨Q, hfin, A, hA⟩
    let filtRules : Finset (LetterRule α Q) :=
      A.rules.biUnion fun r =>
        if h : ∃ a₀ : α, f a₀ = r.letter then {LetterRule.mk r.left h.choose r.right} else ∅
    have hmem_filt : ∀ p a₀ q, LetterRule.mk p a₀ q ∈ filtRules ↔
        LetterRule.mk p (f a₀) q ∈ A.rules := by
      intro p a₀ q
      simp only [filtRules, Finset.mem_biUnion]
      constructor
      · rintro ⟨r, hr, hmem⟩
        split_ifs at hmem with hex
        · simp only [Finset.mem_singleton, LetterRule.mk.injEq] at hmem
          rcases hmem with ⟨rfl, ha₀, rfl⟩
          have : f a₀ = r.letter := by rw [ha₀, hex.choose_spec]
          simpa only [this] using hr
        · simp at hmem
      · intro hr
        refine ⟨LetterRule.mk p (f a₀) q, hr, ?_⟩
        have hex : ∃ a : α, f a = f a₀ := ⟨a₀, rfl⟩
        simp only [hex, ↓reduceDIte, Finset.mem_singleton, LetterRule.mk.injEq, true_and, and_true]
        exact (f.injective hex.choose_spec).symm
    let B : ROWJFA α Q :=
      { start := A.start
        accept := A.accept
        rules := filtRules
        deterministic := fun p a₀ q₁ q₂ h₁ h₂ =>
          A.deterministic p (f a₀) q₁ q₂ ((hmem_filt p a₀ q₁).mp h₁) ((hmem_filt p a₀ q₂).mp h₂) }
    refine ⟨Q, hfin, B, ?_⟩
    have hstep_iff : ∀ {p q : Q} {w₁ : List α} {z : List β},
        A.Step (p, w₁.map f) (q, z) ↔ ∃ w₂ : List α, z = w₂.map f ∧ B.Step (p, w₁) (q, w₂) := by
      intro p q w₁ z
      constructor
      · intro h
        generalize hc : (p, w₁.map f) = c₁ at h
        cases h with
        | @jump p' q' a u v hr hs =>
          rcases Prod.mk.inj hc with ⟨rfl, heq⟩
          have hlen : u.length < w₁.length := by
            have := congrArg List.length heq
            simp only [List.length_map, List.length_append, List.length_singleton] at this
            omega
          let u' := w₁.take u.length
          let a' := w₁[u.length]'hlen
          let v' := w₁.drop (u.length + 1)
          have hw₁ : w₁ = u' ++ [a'] ++ v' := by
            have hdrop : w₁.drop u.length = a' :: v' := List.drop_eq_getElem_cons hlen
            have := (List.take_append_drop u.length w₁).symm
            rw [hdrop] at this
            simpa only [u', v', List.append_assoc, List.singleton_append] using this
          have hu' : u'.map f = u := by
            rw [List.map_take, heq, List.append_assoc, List.take_left]
          have ha' : f a' = a := by
            have hget : (w₁.map f)[u.length]? = (u ++ [a] ++ v)[u.length]? := by rw [heq]
            rw [List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some,
              List.append_assoc, List.getElem?_append_right (le_refl _)] at hget
            simpa only [Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
              Option.some.injEq] using hget
          have hv' : v'.map f = v := by
            rw [List.map_drop, heq, List.drop_left' (by simp)]
          subst ha'
          refine ⟨v' ++ u', by rw [List.map_append, hv', hu'], ?_⟩
          rw [hw₁]
          apply ROWJFA.Step.jump ((hmem_filt p a' q).mpr hr)
          intro b hb hact
          rw [ROWJFA.mem_activeLetters_iff] at hact
          obtain ⟨q'', hrb⟩ := hact
          exact hs (f b) (by rw [← hu']; exact List.mem_map_of_mem hb)
            ((A.mem_activeLetters_iff).mpr ⟨q'', (hmem_filt p b q'').mp hrb⟩)
      · rintro ⟨w₂, rfl, h⟩
        cases h with
        | @jump p q a u v hr hs =>
          rw [List.map_append, List.map_append, List.map_singleton, List.map_append]
          apply ROWJFA.Step.jump ((hmem_filt p a q).mp hr)
          intro b hb hact
          rw [ROWJFA.mem_activeLetters_iff] at hact
          obtain ⟨q'', hrb⟩ := hact
          obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
          exact hs b₀ hb₀ ((B.mem_activeLetters_iff).mpr ⟨q'', (hmem_filt p b₀ q'').mpr hrb⟩)
    ext w
    have hmem : w ∈ L ↔ w.map f ∈ Language.map f L := by
      rw [mem_language_map_iff]
      constructor
      · intro hw; exact ⟨w, hw, rfl⟩
      · rintro ⟨w', hw', hEq⟩
        rwa [← List.map_injective_iff.mpr f.injective hEq]
    rw [hmem, ← hA, ROWJFA.mem_accepts_iff, ROWJFA.mem_accepts_iff]
    constructor
    · rintro ⟨qf, hqf, hstar⟩
      refine ⟨qf, hqf, ?_⟩
      have hpush : ∀ {c₁ c₂ : Q × List α}, B.StepStar c₁ c₂ →
          A.StepStar (c₁.1, c₁.2.map f) (c₂.1, c₂.2.map f) := by
        intro c₁ c₂ hs
        induction hs with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hst ih => exact ih.tail ((hstep_iff (w₁ := b.2)).mpr ⟨c.2, rfl, hst⟩)
      simpa only [List.map_nil] using hpush hstar
    · rintro ⟨qf, hqf, hstar⟩
      have hpull : ∀ {c₁ c₂ : Q × List β}, A.StepStar c₁ c₂ →
          ∀ w₁ : List α, c₁.2 = w₁.map f →
            ∃ w₂ : List α, c₂.2 = w₂.map f ∧ B.StepStar (c₁.1, w₁) (c₂.1, w₂) := by
        intro c₁ c₂ hs
        induction hs with
        | refl => intro w₁ hw₁; exact ⟨w₁, hw₁, Relation.ReflTransGen.refl⟩
        | @tail b c _ hst ih =>
          intro w₁ hw₁
          obtain ⟨wb, hwb, hsb⟩ := ih w₁ hw₁
          obtain ⟨wc, hwc, hsc⟩ :=
            (hstep_iff (w₁ := wb)).mp (show A.Step (b.1, wb.map f) (c.1, c.2) by rwa [← hwb])
          exact ⟨wc, hwc, hsb.tail hsc⟩
      obtain ⟨w₂, hw₂, hs₂⟩ := hpull hstar w rfl
      have hw₂nil : w₂ = [] := List.map_eq_nil_iff.mp hw₂.symm
      subst hw₂nil
      exact ⟨qf, hqf, hs₂⟩
  · rintro ⟨Q, hfin, A, rfl⟩
    refine ⟨Q, hfin, A.mapSym f, ?_⟩
    have hrule_iff : ∀ p a q, LetterRule.mk p a q ∈ (A.mapSym f).rules ↔
        ∃ a₀, f a₀ = a ∧ LetterRule.mk p a₀ q ∈ A.rules := by
      intro p a q
      simp only [ROWJFA.mapSym, Finset.mem_image]
      constructor
      · rintro ⟨⟨p', a₀, q'⟩, hr, hEq⟩
        simp only [LetterRule.mapSym_mk, LetterRule.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        exact ⟨a₀, rfl, hr⟩
      · rintro ⟨a₀, rfl, hr⟩
        exact ⟨⟨p, a₀, q⟩, hr, rfl⟩
    have hstep_fwd : ∀ {p q : Q} {w₁ w₂ : List α},
        A.Step (p, w₁) (q, w₂) → (A.mapSym f).Step (p, w₁.map f) (q, w₂.map f) := by
      intro p q w₁ w₂ h
      cases h with
      | @jump p q a u v hr hs =>
        rw [List.map_append, List.map_append, List.map_singleton, List.map_append]
        apply ROWJFA.Step.jump ((hrule_iff p (f a) q).mpr ⟨a, rfl, hr⟩)
        intro b hb hact
        rw [ROWJFA.mem_activeLetters_iff] at hact
        obtain ⟨q', hr'⟩ := hact
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
        obtain ⟨b₁, hb₁, hr₁⟩ := (hrule_iff p (f b₀) q').mp hr'
        have hbb : b₁ = b₀ := f.injective hb₁
        rw [hbb] at hr₁
        exact hs b₀ hb₀ ((A.mem_activeLetters_iff).mpr ⟨q', hr₁⟩)
    have hstep_bwd : ∀ {p q : Q} {w₁ : List α} {z : List β},
        (A.mapSym f).Step (p, w₁.map f) (q, z) →
          ∃ w₂ : List α, z = w₂.map f ∧ A.Step (p, w₁) (q, w₂) := by
      intro p q w₁ z h
      generalize hc : (p, w₁.map f) = c₁ at h
      cases h with
      | @jump p' q' a u v hr hs =>
        rcases Prod.mk.inj hc with ⟨rfl, heq⟩
        have hlen : u.length < w₁.length := by
          have := congrArg List.length heq
          simp only [List.length_map, List.length_append, List.length_singleton] at this
          omega
        let u' := w₁.take u.length
        let a' := w₁[u.length]'hlen
        let v' := w₁.drop (u.length + 1)
        have hw₁ : w₁ = u' ++ [a'] ++ v' := by
          have hdrop : w₁.drop u.length = a' :: v' := List.drop_eq_getElem_cons hlen
          have := (List.take_append_drop u.length w₁).symm
          rw [hdrop] at this
          simpa only [u', v', List.append_assoc, List.singleton_append] using this
        have hu' : u'.map f = u := by rw [List.map_take, heq, List.append_assoc, List.take_left]
        have ha' : f a' = a := by
          have hget : (w₁.map f)[u.length]? = (u ++ [a] ++ v)[u.length]? := by rw [heq]
          rw [List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some,
            List.append_assoc, List.getElem?_append_right (le_refl _)] at hget
          simpa only [Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
            Option.some.injEq] using hget
        have hv' : v'.map f = v := by rw [List.map_drop, heq, List.drop_left' (by simp)]
        obtain ⟨a₀, ha₀, hr₀⟩ := (hrule_iff p a q).mp hr
        have ha_eq : a₀ = a' := f.injective (ha₀.trans ha'.symm)
        rw [ha_eq] at hr₀
        refine ⟨v' ++ u', by rw [List.map_append, hv', hu'], ?_⟩
        rw [hw₁]
        apply ROWJFA.Step.jump hr₀
        intro b hb hact
        rw [ROWJFA.mem_activeLetters_iff] at hact
        obtain ⟨q'', hrb⟩ := hact
        exact hs (f b) (by rw [← hu']; exact List.mem_map_of_mem hb)
          (((A.mapSym f).mem_activeLetters_iff).mpr
            ⟨q'', (hrule_iff p (f b) q'').mpr ⟨b, rfl, hrb⟩⟩)
    have hall_range : ∀ {c₁ c₂ : Q × List β}, (A.mapSym f).StepStar c₁ c₂ →
        (∀ b ∈ c₂.2, b ∈ Set.range f) → ∀ b ∈ c₁.2, b ∈ Set.range f := by
      intro c₁ c₂ hs
      induction hs with
      | refl => exact id
      | @tail b c _ hstep ih =>
        intro hc
        apply ih
        cases hstep with
        | @jump pb qc a u v hr _ =>
          obtain ⟨a₀, rfl, _⟩ := (hrule_iff pb a qc).mp hr
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx
          · exact hc x (List.mem_append_right _ hx)
          · exact ⟨a₀, rfl⟩
          · exact hc x (List.mem_append_left _ hx)
    ext w
    rw [ROWJFA.mem_accepts_iff, mem_language_map_iff, ROWJFA.mapSym_start, ROWJFA.mapSym_accept]
    constructor
    · rintro ⟨qf, hqf, hstar⟩
      have hw_range : ∀ b ∈ w, b ∈ Set.range f := hall_range hstar (by simp)
      have hex : ∃ w₀ : List α, w₀.map f = w := by
        clear hstar
        induction w with
        | nil => exact ⟨[], rfl⟩
        | cons x xs ih =>
          obtain ⟨x₀, rfl⟩ := hw_range x List.mem_cons_self
          obtain ⟨xs₀, rfl⟩ := ih (fun y hy => hw_range y (List.mem_cons_of_mem _ hy))
          exact ⟨x₀ :: xs₀, rfl⟩
      obtain ⟨w₀, rfl⟩ := hex
      refine ⟨w₀, ?_, rfl⟩
      rw [ROWJFA.mem_accepts_iff]
      have hpull : ∀ {c₁ c₂ : Q × List β}, (A.mapSym f).StepStar c₁ c₂ →
          ∀ w₁ : List α, c₁.2 = w₁.map f →
            ∃ w₂ : List α, c₂.2 = w₂.map f ∧ A.StepStar (c₁.1, w₁) (c₂.1, w₂) := by
        intro c₁ c₂ hs
        induction hs with
        | refl => intro w₁ hw₁; exact ⟨w₁, hw₁, Relation.ReflTransGen.refl⟩
        | @tail b c _ hst ih =>
          intro w₁ hw₁
          obtain ⟨wb, hwb, hsb⟩ := ih w₁ hw₁
          obtain ⟨wc, hwc, hsc⟩ := hstep_bwd (show (A.mapSym f).Step (b.1, wb.map f) (c.1, c.2)
            by rwa [← hwb])
          exact ⟨wc, hwc, hsb.tail hsc⟩
      obtain ⟨w₂, hw₂, hs₂⟩ := hpull hstar w₀ rfl
      have hw₂n : w₂ = [] := List.map_eq_nil_iff.mp hw₂.symm
      subst hw₂n
      exact ⟨qf, hqf, hs₂⟩
    · rintro ⟨w₀, hw₀, rfl⟩
      rw [ROWJFA.mem_accepts_iff] at hw₀
      obtain ⟨qf, hqf, hstar⟩ := hw₀
      refine ⟨qf, hqf, ?_⟩
      have hpush : ∀ {c₁ c₂ : Q × List α}, A.StepStar c₁ c₂ →
          (A.mapSym f).StepStar (c₁.1, c₁.2.map f) (c₂.1, c₂.2.map f) := by
        intro c₁ c₂ hs
        induction hs with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hst ih => exact ih.tail (hstep_fwd hst)
      simpa only [List.map_nil] using hpush hstar

/-- Mapping a language along an injective alphabet map preserves and reflects `IsLOWJ`. -/
theorem isLOWJ_map_iff {α : Type u} {β : Type w} (f : α ↪ β) {L : Language α} :
    IsLOWJ (Language.map f L) ↔ IsLOWJ L := by
  rw [← isROWJ_reverse_iff, language_map_reverse, isROWJ_map_iff, isROWJ_reverse_iff]

/-- Embed a `GRLOWJFA` along an injective alphabet map. -/
noncomputable def GRLOWJFA.mapSym {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRLOWJFA α Q) : GRLOWJFA β Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image (JumpingRule.mapSym f)
  nonempty_word := by
    classical
    intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    simpa only [JumpingRule.mapSym_word, ne_eq, List.map_eq_nil_iff] using A.nonempty_word r' hr'
  deterministic := by
    classical
    intro p x q₁ q₂ h₁ h₂
    obtain ⟨⟨p₁, w₁, t₁⟩, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨p₂, w₂, t₂⟩, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    simp only [JumpingRule.mapSym_mk, JumpingRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, hw, rfl⟩
    have hw' : w₂ = w₁ := List.map_injective_iff.mpr f.injective hw
    subst hw'
    exact A.deterministic _ _ t₁ t₂ hr₁ hr₂

/-- The mapped `GRLOWJFA` has the same start state. -/
@[simp] theorem GRLOWJFA.mapSym_start {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRLOWJFA α Q) : (A.mapSym f).start = A.start := by cases A; rfl

/-- The mapped `GRLOWJFA` has the same accepting states. -/
@[simp] theorem GRLOWJFA.mapSym_accept {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRLOWJFA α Q) : (A.mapSym f).accept = A.accept := by cases A; rfl

private lemma map_eq_append_iff' {α β : Type*} (f : α → β) {w : List α} {x y : List β} :
    w.map f = x ++ y ↔ ∃ u v : List α, w = u ++ v ∧ u.map f = x ∧ v.map f = y := by
  constructor
  · intro h
    refine ⟨w.take x.length, w.drop x.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
    · rw [List.map_take, h, List.take_left]
    · rw [List.map_drop, h, List.drop_left]
  · rintro ⟨u, v, rfl, rfl, rfl⟩
    rw [List.map_append]

private lemma map_eq_append3_iff' {α β : Type*} (f : α → β) {w : List α} {x y z : List β} :
    w.map f = x ++ y ++ z ↔
      ∃ u v t : List α, w = u ++ v ++ t ∧ u.map f = x ∧ v.map f = y ∧ t.map f = z := by
  constructor
  · intro h
    obtain ⟨uv, t, rfl, huv, rfl⟩ := (map_eq_append_iff' f).mp h
    obtain ⟨u, v, rfl, rfl, rfl⟩ := (map_eq_append_iff' f).mp huv
    exact ⟨u, v, t, rfl, rfl, rfl, rfl⟩
  · rintro ⟨u, v, t, rfl, rfl, rfl, rfl⟩
    simp [List.map_append]

private lemma infix_map_iff' {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {u v : List α} : u.map f <:+: v.map f ↔ u <:+: v := by
  constructor
  · rintro ⟨s, t, h⟩
    obtain ⟨s', u', t', rfl, _, hu', _⟩ := (map_eq_append3_iff' f).mp h.symm
    have : u' = u := List.map_injective_iff.mpr hf hu'
    subst this
    exact ⟨s', t', rfl⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨s.map f, t.map f, by simp [List.map_append]⟩

/-- Rule membership in `GRLOWJFA.mapSym`. -/
theorem GRLOWJFA.mem_mapSym_rules_iff {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRLOWJFA α Q) {p q : Q} {x : List β} :
    JumpingRule.mk p x q ∈ (A.mapSym f).rules ↔
      ∃ x₀, x₀.map f = x ∧ JumpingRule.mk p x₀ q ∈ A.rules := by
  classical
  simp only [GRLOWJFA.mapSym, Finset.mem_image]
  constructor
  · rintro ⟨⟨p', x₀, q'⟩, hr, hEq⟩
    simp only [JumpingRule.mapSym_mk, JumpingRule.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨x₀, rfl, hr⟩
  · rintro ⟨x₀, rfl, hr⟩
    exact ⟨⟨p, x₀, q⟩, hr, rfl⟩

/-- The mapped `GRLOWJFA` accepts `Language.map f A.accepts`. -/
theorem GRLOWJFA.accepts_mapSym {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRLOWJFA α Q) :
    (A.mapSym f).accepts = Language.map f A.accepts := by
  classical
  have hrule_iff : ∀ p x q, JumpingRule.mk p x q ∈ (A.mapSym f).rules ↔
      ∃ x₀, x₀.map f = x ∧ JumpingRule.mk p x₀ q ∈ A.rules := by
    intro p x q
    simp only [GRLOWJFA.mapSym, Finset.mem_image]
    constructor
    · rintro ⟨⟨p', x₀, q'⟩, hr, hEq⟩
      simp only [JumpingRule.mapSym_mk, JumpingRule.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact ⟨x₀, rfl, hr⟩
    · rintro ⟨x₀, rfl, hr⟩
      exact ⟨⟨p, x₀, q⟩, hr, rfl⟩
  have hstep_fwd : ∀ {l₁ r₁ l₂ r₂ : List α} {p q : Q},
      A.Step (l₁, p, r₁) (l₂, q, r₂) →
        (A.mapSym f).Step (l₁.map f, p, r₁.map f) (l₂.map f, q, r₂.map f) := by
    intro l₁ r₁ l₂ r₂ p q h
    cases h with
    | @delete p q t u x v hr hnear =>
      rw [List.map_append, List.map_append, List.map_append]
      apply GRLOWJFA.Step.delete ((hrule_iff p (x.map f) q).mpr ⟨x, rfl, hr⟩)
      rw [rightNearest_iff] at hnear ⊢
      refine ⟨?_, ?_⟩
      · intro w' hw' hinf
        rw [GRLOWJFA.mem_activeWords_iff] at hw'
        obtain ⟨q', hr'⟩ := hw'
        obtain ⟨w₀, rfl, hr₀⟩ := (hrule_iff p w' q').mp hr'
        exact hnear.1 w₀ ((A.mem_activeWords_iff).mpr ⟨q', hr₀⟩)
          ((infix_map_iff' f.injective).mp hinf)
      · intro u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq
        obtain ⟨u₁', u₂', rfl, rfl, rfl⟩ := (map_eq_append_iff' f).mp hu
        obtain ⟨x₁', x₂', rfl, rfl, rfl⟩ := (map_eq_append_iff' f).mp hx
        have heq' : u₂' ++ x₁' = x₁' ++ x₂' :=
          List.map_injective_iff.mpr f.injective (by simpa only [List.map_append] using heq)
        exact hnear.2 u₁' u₂' x₁' x₂'
          (by simpa only [ne_eq, List.map_eq_nil_iff] using hu₂)
          (by simpa only [ne_eq, List.map_eq_nil_iff] using hx₁) rfl rfl heq'
    | @wrap p x y hx hno =>
      rw [List.map_nil, List.map_append]
      apply GRLOWJFA.Step.wrap (by simpa only [ne_eq, List.map_eq_nil_iff] using hx)
      intro w' hw' hinf
      rw [GRLOWJFA.mem_activeWords_iff] at hw'
      obtain ⟨q', hr'⟩ := hw'
      obtain ⟨w₀, rfl, hr₀⟩ := (hrule_iff p w' q').mp hr'
      exact hno w₀ ((A.mem_activeWords_iff).mpr ⟨q', hr₀⟩) ((infix_map_iff' f.injective).mp hinf)
  have hstep_bwd : ∀ {l₁ r₁ : List α} {p q : Q} {l₂ r₂ : List β},
      (A.mapSym f).Step (l₁.map f, p, r₁.map f) (l₂, q, r₂) →
        ∃ l₂' r₂' : List α, l₂ = l₂'.map f ∧ r₂ = r₂'.map f ∧
          A.Step (l₁, p, r₁) (l₂', q, r₂') := by
    intro l₁ r₁ p q l₂ r₂ h
    generalize hc : (l₁.map f, p, r₁.map f) = c₁ at h
    cases h with
    | @delete p' q' t u x v hr hnear =>
      rcases Prod.mk.inj hc with ⟨ht, hp⟩
      rcases Prod.mk.inj hp with ⟨rfl, hr₁⟩
      obtain ⟨u', x', v', rfl, rfl, rfl, rfl⟩ := (map_eq_append3_iff' f).mp hr₁
      obtain ⟨x₀, hx₀, hr₀⟩ := (hrule_iff p (x'.map f) q).mp hr
      have hx_eq : x₀ = x' := List.map_injective_iff.mpr f.injective hx₀
      rw [hx_eq] at hr₀
      refine ⟨l₁ ++ u', v', by rw [List.map_append, ht], rfl, ?_⟩
      apply GRLOWJFA.Step.delete hr₀
      rw [rightNearest_iff] at hnear ⊢
      refine ⟨?_, ?_⟩
      · intro w₀ hw₀ hinf
        rw [GRLOWJFA.mem_activeWords_iff] at hw₀
        obtain ⟨q'', hr'⟩ := hw₀
        exact hnear.1 (w₀.map f)
          (((A.mapSym f).mem_activeWords_iff).mpr
            ⟨q'', (hrule_iff p (w₀.map f) q'').mpr ⟨w₀, rfl, hr'⟩⟩)
          ((infix_map_iff' f.injective).mpr hinf)
      · intro u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq'
        exact hnear.2 (u₁.map f) (u₂.map f) (x₁.map f) (x₂.map f)
          (by simpa only [ne_eq, List.map_eq_nil_iff] using hu₂)
          (by simpa only [ne_eq, List.map_eq_nil_iff] using hx₁)
          (by rw [hu, List.map_append]) (by rw [hx, List.map_append])
          (by rw [← List.map_append, heq'])
    | @wrap p' x y hx hno =>
      rcases Prod.mk.inj hc with ⟨hx', hp⟩
      rcases Prod.mk.inj hp with ⟨rfl, hy'⟩
      refine ⟨[], l₁ ++ r₁, rfl, by rw [List.map_append, hx', hy'], ?_⟩
      apply GRLOWJFA.Step.wrap (by intro hnil; subst hnil; exact hx hx'.symm)
      intro w₀ hw₀ hinf
      rw [GRLOWJFA.mem_activeWords_iff] at hw₀
      obtain ⟨q'', hr'⟩ := hw₀
      apply hno (w₀.map f)
        (((A.mapSym f).mem_activeWords_iff).mpr
          ⟨q'', (hrule_iff p (w₀.map f) q'').mpr ⟨w₀, rfl, hr'⟩⟩)
      rw [← hy']
      exact (infix_map_iff' f.injective).mpr hinf
  have hall_range : ∀ {c₁ c₂ : List β × Q × List β},
      (A.mapSym f).StepStar c₁ c₂ →
        (∀ a ∈ c₂.1, a ∈ Set.range f) ∧ (∀ a ∈ c₂.2.2, a ∈ Set.range f) →
        (∀ a ∈ c₁.1, a ∈ Set.range f) ∧ (∀ a ∈ c₁.2.2, a ∈ Set.range f) := by
    intro c₁ c₂ hs
    induction hs with
    | refl => exact id
    | @tail b c _ hstep ih =>
      intro ⟨hc1, hc2⟩
      apply ih
      cases hstep with
      | @delete pb qc t u x v hr _ =>
        obtain ⟨x₀, rfl, _⟩ := (hrule_iff pb x qc).mp hr
        refine ⟨fun a ha => hc1 a (List.mem_append_left _ ha), fun a ha => ?_⟩
        simp only [List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact hc1 a (List.mem_append_right _ ha)
        · obtain ⟨a₀, _, rfl⟩ := List.mem_map.mp ha; exact ⟨a₀, rfl⟩
        · exact hc2 a ha
      | @wrap _ x y _ _ =>
        exact ⟨fun a ha => hc2 a (List.mem_append_left _ ha),
          fun a ha => hc2 a (List.mem_append_right _ ha)⟩
  ext w
  rw [GRLOWJFA.mem_accepts_iff, mem_language_map_iff, GRLOWJFA.mapSym_start,
    GRLOWJFA.mapSym_accept]
  constructor
  · rintro ⟨qf, hqf, hstar⟩
    have hw_range : ∀ a ∈ w, a ∈ Set.range f := (hall_range hstar ⟨by simp, by simp⟩).2
    have hex : ∃ w₀ : List α, w₀.map f = w := by
      clear hstar
      induction w with
      | nil => exact ⟨[], rfl⟩
      | cons a t ih =>
        obtain ⟨a₀, rfl⟩ := hw_range a List.mem_cons_self
        obtain ⟨t₀, rfl⟩ := ih (fun b hb => hw_range b (List.mem_cons_of_mem _ hb))
        exact ⟨a₀ :: t₀, rfl⟩
    obtain ⟨w₀, rfl⟩ := hex
    refine ⟨w₀, ?_, rfl⟩
    rw [GRLOWJFA.mem_accepts_iff]
    have hlift : ∀ {c₁ c₂ : List β × Q × List β}, (A.mapSym f).StepStar c₁ c₂ →
        ∀ l₁ r₁ : List α, c₁.1 = l₁.map f → c₁.2.2 = r₁.map f →
          ∃ l₂ r₂ : List α, c₂.1 = l₂.map f ∧ c₂.2.2 = r₂.map f ∧
            A.StepStar (l₁, c₁.2.1, r₁) (l₂, c₂.2.1, r₂) := by
      intro c₁ c₂ hs
      induction hs with
      | refl => intro l₁ r₁ hl hr; exact ⟨l₁, r₁, hl, hr, Relation.ReflTransGen.refl⟩
      | @tail b c _ hstep ih =>
        intro l₁ r₁ hl hr
        obtain ⟨lb, rb, hlb, hrb, hsb⟩ := ih l₁ r₁ hl hr
        have hstep' : (A.mapSym f).Step (lb.map f, b.2.1, rb.map f) (c.1, c.2.1, c.2.2) := by
          simpa only [← hlb, ← hrb] using hstep
        obtain ⟨lc, rc, hlc, hrc, hsc⟩ := hstep_bwd hstep'
        exact ⟨lc, rc, hlc, hrc, hsb.tail hsc⟩
    obtain ⟨l₂, r₂, hl₂, hr₂, hs₂⟩ := hlift hstar [] w₀ rfl rfl
    have hl₂n : l₂ = [] := List.map_eq_nil_iff.mp hl₂.symm
    have hr₂n : r₂ = [] := List.map_eq_nil_iff.mp hr₂.symm
    subst hl₂n; subst hr₂n
    exact ⟨qf, hqf, hs₂⟩
  · rintro ⟨w₀, hw₀, rfl⟩
    rw [GRLOWJFA.mem_accepts_iff] at hw₀
    obtain ⟨qf, hqf, hstar⟩ := hw₀
    refine ⟨qf, hqf, ?_⟩
    have hpush : ∀ {c₁ c₂ : List α × Q × List α}, A.StepStar c₁ c₂ →
        (A.mapSym f).StepStar (c₁.1.map f, c₁.2.1, c₁.2.2.map f)
          (c₂.1.map f, c₂.2.1, c₂.2.2.map f) := by
      intro c₁ c₂ hs
      induction hs with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih => exact ih.tail (hstep_fwd hstep)
    have hp := hpush hstar
    simp only [List.map_nil] at hp
    exact hp

/-- Mapping a language along an injective alphabet map preserves `IsGRLOWJ`. -/
theorem isGRLOWJ_map {α : Type u} {β : Type w} (f : α ↪ β) {L : Language α}
    (h : IsGRLOWJ L) : IsGRLOWJ (Language.map f L) := by
  rw [isGRLOWJ_iff] at h ⊢
  obtain ⟨Q, hfin, A, rfl⟩ := h
  exact ⟨Q, hfin, A.mapSym f, A.accepts_mapSym f⟩

/-- Mapping a language along an injective alphabet map preserves `IsGLLOWJ`. -/
theorem isGLLOWJ_map {α : Type u} {β : Type w} (f : α ↪ β) {L : Language α}
    (h : IsGLLOWJ L) : IsGLLOWJ (Language.map f L) := by
  rw [← isGRLOWJ_reverse_iff, language_map_reverse]
  exact isGRLOWJ_map f (isGRLOWJ_reverse_iff.mpr h)

end Papers.arxiv_2106_03852
