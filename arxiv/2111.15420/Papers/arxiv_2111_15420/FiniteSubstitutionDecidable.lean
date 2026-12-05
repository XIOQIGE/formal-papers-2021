module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Papers.arxiv_2111_15420.FiniteSubstitution
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Decidability of Literal Set-Image Equivalence on `b{0, 1}^*c` (`main.tex:787-810`)

This module proves that under the literal definition of equivalence in `main.tex:787-790`
(`φ(L) = ξ(L)` as a set-image equality), the equivalence problem for finite substitutions
(and in particular `ε`-free finite substitutions) on `L = b{0, 1}^*c` is **decidable**
(`ComputablePred`):

- For any finite substitution `f : FinSubstitution`, `subLangNFA f` constructs an explicit
  `ε`-free finite NFA recognizing `f(b{0, 1}^*c)`, proving regularity
  (`FinSubstitution.isRegular_applyLang_langB01C`, `main.tex:800-802`).
- Determinizing via `NFA.toDFA` and forming the symmetric-difference product DFA bounds the
  shortest distinguishing word by `2 ^ (N₁.numStates + N₂.numStates)` via `DFA.evalFrom_split`.
- Bounded universal quantification over all binary words shorter than this bound yields a
  `PrimrecPred` (hence `ComputablePred`) decision procedure for `ImageEquivOn` on `langB01C`
  (`computablePred_imageEquivOn_langB01C` and `computablePred_epsFree_imageEquivOn_langB01C`).

This establishes that the undecidability result of Theorem 4.1 (`main.tex:807-810`) requires
the pointwise equivalence relation `∀ w ∈ L, φ(w) = ξ(w)` actually proved in `main.tex:854-1067`
(formalized in `FiniteSubstitutionUndecidable.lean`).

## Main results

- `Papers.arxiv_2111_15420.FinSubstitution.isRegular_applyLang_langB01C`: `f(b{0, 1}^*c)` is
  regular for every finite substitution `f`.
- `Papers.arxiv_2111_15420.computablePred_imageEquivOn_langB01C`: literal set-image
  equivalence `φ(b{0, 1}^*c) = ξ(b{0, 1}^*c)` for finite substitutions is decidable.
- `Papers.arxiv_2111_15420.computablePred_epsFree_imageEquivOn_langB01C`: literal set-image
  equivalence `φ(b{0, 1}^*c) = ξ(b{0, 1}^*c)` for `ε`-free finite substitutions is decidable.
-/

public section

namespace Papers.arxiv_2111_15420

private theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem getD_mem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [getD_eq_getElem' l d hi]
  exact List.getElem_mem hi

/-! ### Explicit ε-free finite NFA for `f(b{0, 1}^*c)` -/

/-- A concrete finite ε-free NFA over `Bool` with state space `{0, ..., numStates - 1}`. -/
private structure FinNFA where
  numStates : ℕ
  starts : List ℕ
  accepts : List ℕ
  edges : List (ℕ × Bool × ℕ)

private def FinNFA.equivProd :
    FinNFA ≃ ℕ × List ℕ × List ℕ × List (ℕ × Bool × ℕ) where
  toFun N := (N.numStates, N.starts, N.accepts, N.edges)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instPrimcodableFinNFA : Primcodable FinNFA :=
  Primcodable.ofEquiv _ FinNFA.equivProd

private def FinNFA.IsWellFormed (N : FinNFA) : Prop :=
  (∀ s ∈ N.starts, s < N.numStates) ∧
  (∀ s ∈ N.accepts, s < N.numStates) ∧
  (∀ e ∈ N.edges, e.1 < N.numStates ∧ e.2.2 < N.numStates)

private inductive EdgePath (E : List (ℕ × Bool × ℕ)) : ℕ → List Bool → ℕ → Prop where
  | nil (s : ℕ) : EdgePath E s [] s
  | cons {s₁ s₂ s₃ : ℕ} {a : Bool} {w : List Bool} :
      (s₁, a, s₂) ∈ E → EdgePath E s₂ w s₃ → EdgePath E s₁ (a :: w) s₃

private theorem EdgePath.append {E : List (ℕ × Bool × ℕ)} {s₁ s₂ s₃ : ℕ} {w₁ w₂ : List Bool}
    (h₁ : EdgePath E s₁ w₁ s₂) (h₂ : EdgePath E s₂ w₂ s₃) :
    EdgePath E s₁ (w₁ ++ w₂) s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons he _ ih => exact EdgePath.cons he (ih h₂)

private theorem EdgePath.snoc {E : List (ℕ × Bool × ℕ)} {s₁ s₂ s₃ : ℕ} {w : List Bool} {a : Bool}
    (h : EdgePath E s₁ w s₂) (he : (s₂, a, s₃) ∈ E) :
    EdgePath E s₁ (w ++ [a]) s₃ :=
  h.append (EdgePath.cons he (EdgePath.nil _))

private theorem EdgePath.split {E : List (ℕ × Bool × ℕ)} {s₁ s₃ : ℕ} {w₁ w₂ : List Bool}
    (h : EdgePath E s₁ (w₁ ++ w₂) s₃) :
    ∃ s₂, EdgePath E s₁ w₁ s₂ ∧ EdgePath E s₂ w₂ s₃ := by
  induction w₁ generalizing s₁ with
  | nil => exact ⟨s₁, EdgePath.nil s₁, h⟩
  | cons a w₁ ih =>
    cases h with
    | cons he hrest =>
      rcases ih hrest with ⟨s₂, h₁, h₂⟩
      exact ⟨s₂, EdgePath.cons he h₁, h₂⟩

private theorem EdgePath.mono {E₁ E₂ : List (ℕ × Bool × ℕ)} (hsub : ∀ e ∈ E₁, e ∈ E₂)
    {s₁ s₂ : ℕ} {w : List Bool} (h : EdgePath E₁ s₁ w s₂) :
    EdgePath E₂ s₁ w s₂ := by
  induction h with
  | nil s => exact EdgePath.nil s
  | cons he _ ih => exact EdgePath.cons (hsub _ he) ih

private def FinNFA.stepList (E : List (ℕ × Bool × ℕ)) (S : List ℕ) (a : Bool) : List ℕ :=
  S.flatMap fun s => (E.filter fun e => e.1 == s && e.2.1 == a).map fun e => e.2.2

private theorem mem_stepList_iff (E : List (ℕ × Bool × ℕ)) (S : List ℕ) (a : Bool) (t : ℕ) :
    t ∈ FinNFA.stepList E S a ↔ ∃ s ∈ S, (s, a, t) ∈ E := by
  simp only [FinNFA.stepList, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨s, hs, ⟨u, b, v⟩, ⟨he, hu, hb⟩, hvt⟩
    dsimp only at hu hb hvt
    subst hu; subst hb; subst hvt
    exact ⟨u, hs, he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs, (s, a, t), ⟨he, rfl, rfl⟩, rfl⟩

private def FinNFA.evalList (E : List (ℕ × Bool × ℕ)) (S : List ℕ) (w : List Bool) : List ℕ :=
  w.foldl (FinNFA.stepList E) S

private theorem mem_evalList_iff (E : List (ℕ × Bool × ℕ)) (S : List ℕ) (w : List Bool) (t : ℕ) :
    t ∈ FinNFA.evalList E S w ↔ ∃ s ∈ S, EdgePath E s w t := by
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    simp only [FinNFA.evalList, List.foldl_nil]
    constructor
    · intro ht; exact ⟨t, ht, EdgePath.nil t⟩
    · rintro ⟨s, hs, hp⟩; cases hp; exact hs
  | append_singleton w a ih =>
    simp only [FinNFA.evalList, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [mem_stepList_iff]
    constructor
    · rintro ⟨u, hu, he⟩
      rcases (ih u).mp hu with ⟨s, hs, hp⟩
      exact ⟨s, hs, hp.snoc he⟩
    · rintro ⟨s, hs, hp⟩
      rcases hp.split with ⟨u, hpre, hlast⟩
      cases hlast with
      | cons he hnil =>
        cases hnil
        exact ⟨u, (ih u).mpr ⟨s, hs, hpre⟩, he⟩

private def FinNFA.acceptsBool (N : FinNFA) (w : List Bool) : Bool :=
  (FinNFA.evalList N.edges N.starts w).any fun s => N.accepts.elem s

private theorem FinNFA.acceptsBool_eq_true_iff (N : FinNFA) (w : List Bool) :
    N.acceptsBool w = true ↔ ∃ s ∈ N.starts, ∃ t ∈ N.accepts, EdgePath N.edges s w t := by
  simp only [FinNFA.acceptsBool, List.any_eq_true, List.elem_iff, mem_evalList_iff]
  constructor
  · rintro ⟨t, ⟨s, hs, hp⟩, ht⟩; exact ⟨s, hs, t, ht, hp⟩
  · rintro ⟨s, hs, t, ht, hp⟩; exact ⟨t, ⟨s, hs, hp⟩, ht⟩

private def FinNFA.toMathlibNFA (N : FinNFA) : NFA Bool (Fin N.numStates) where
  step s a := { t | (s.val, a, t.val) ∈ N.edges }
  start := { s | s.val ∈ N.starts }
  accept := { s | s.val ∈ N.accepts }

private theorem FinNFA.mem_evalFrom_toMathlibNFA (N : FinNFA) (hwf : N.IsWellFormed)
    (w : List Bool) (t : Fin N.numStates) :
    t ∈ N.toMathlibNFA.evalFrom N.toMathlibNFA.start w ↔
      ∃ s ∈ N.starts, EdgePath N.edges s w t.val := by
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    simp only [NFA.evalFrom_nil, FinNFA.toMathlibNFA, Set.mem_ofPred_eq]
    constructor
    · intro ht; exact ⟨t.val, ht, EdgePath.nil t.val⟩
    · rintro ⟨s, hs, hp⟩; cases hp; exact hs
  | append_singleton w a ih =>
    rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    constructor
    · rintro ⟨u, hu, he⟩
      rcases (ih u).mp hu with ⟨s, hs, hp⟩
      exact ⟨s, hs, hp.snoc he⟩
    · rintro ⟨s, hs, hp⟩
      rcases hp.split with ⟨u, hpre, hlast⟩
      cases hlast with
      | cons he hnil =>
        cases hnil
        have hult : u < N.numStates := (hwf.2.2 _ he).1
        exact ⟨⟨u, hult⟩, (ih ⟨u, hult⟩).mpr ⟨s, hs, hpre⟩, he⟩

private theorem FinNFA.mem_toMathlibNFA_accepts_iff (N : FinNFA) (hwf : N.IsWellFormed)
    (w : List Bool) :
    w ∈ N.toMathlibNFA.accepts ↔ N.acceptsBool w = true := by
  rw [NFA.mem_accepts, FinNFA.acceptsBool_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hreach⟩
    rcases (N.mem_evalFrom_toMathlibNFA hwf w t).mp hreach with ⟨s, hs, hp⟩
    exact ⟨s, hs, t.val, ht, hp⟩
  · rintro ⟨s, hs, t, ht, hp⟩
    have htlt : t < N.numStates := hwf.2.1 t ht
    exact ⟨⟨t, htlt⟩, ht, (N.mem_evalFrom_toMathlibNFA hwf w ⟨t, htlt⟩).mpr ⟨s, hs, hp⟩⟩

/-- Chain edges from `src` to `dst` reading a nonempty word `w`, using internal states
`base, base + 1, ..., base + w.length - 2`. -/
private def wordEdges (src dst base : ℕ) (w : List Bool) : List (ℕ × Bool × ℕ) :=
  (List.range w.length).map fun i =>
    (if i = 0 then src else base + i - 1, w.getD i false,
      if i + 1 = w.length then dst else base + i)

/-- Chain edges for a list of words `ws`, allocating disjoint internal blocks of width `M`. -/
private def wordListEdges (src dst baseIdx M : ℕ) (ws : List (List Bool)) :
    List (ℕ × Bool × ℕ) :=
  (List.range ws.length).flatMap fun j =>
    wordEdges src dst (3 + (baseIdx + j) * M) (ws.getD j [])

/-- Block stride `M` strictly exceeding every word length in `f`. -/
private def subStride (f : FinSubstitution) : ℕ :=
  (f.imgB ++ (f.imgZero ++ f.imgOne) ++ f.imgC).flatten.length + 1

/-- Explicit ε-free `FinNFA` recognizing `f(b{0, 1}^*c)`. -/
private def subLangNFA (f : FinSubstitution) : FinNFA :=
  let lb := f.imgB
  let lmid := f.imgZero ++ f.imgOne
  let lc := f.imgC
  let M := subStride f
  { numStates := 3 + (lb.length + lmid.length + lc.length) * M
    starts := 0 :: (if [] ∈ lb then [1] else [])
    accepts := 2 :: (if [] ∈ lc then [1] else [])
    edges :=
      wordListEdges 0 1 0 M lb ++
      wordListEdges 1 1 lb.length M lmid ++
      wordListEdges 1 2 (lb.length + lmid.length) M lc }

private theorem length_le_length_flatten {α : Type*} {l : List (List α)} {w : List α}
    (hw : w ∈ l) : w.length ≤ l.flatten.length := by
  induction l with
  | nil => cases hw
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hw with rfl | hxs
    · omega
    · have := ih hxs; omega

private theorem length_lt_subStride_imgB {f : FinSubstitution} {w : List Bool}
    (hw : w ∈ f.imgB) : w.length < subStride f :=
  Nat.lt_succ_of_le (length_le_length_flatten (List.mem_append_left _ (List.mem_append_left _ hw)))

private theorem length_lt_subStride_mid {f : FinSubstitution} {w : List Bool}
    (hw : w ∈ f.imgZero ++ f.imgOne) : w.length < subStride f :=
  Nat.lt_succ_of_le (length_le_length_flatten (List.mem_append_left _ (List.mem_append_right _ hw)))

private theorem length_lt_subStride_imgC {f : FinSubstitution} {w : List Bool}
    (hw : w ∈ f.imgC) : w.length < subStride f :=
  Nat.lt_succ_of_le (length_le_length_flatten (List.mem_append_right _ hw))

private theorem subLangNFA_isWellFormed (f : FinSubstitution) :
    (subLangNFA f).IsWellFormed := by
  set lb := f.imgB
  set lmid := f.imgZero ++ f.imgOne
  set lc := f.imgC
  set M := subStride f
  have hnum : (subLangNFA f).numStates = 3 + (lb.length + lmid.length + lc.length) * M := rfl
  have hword : ∀ (src dst baseIdx : ℕ) (ws : List (List Bool)),
      src < 3 → dst < 3 →
      baseIdx + ws.length ≤ lb.length + lmid.length + lc.length →
      (∀ w ∈ ws, w.length < M) →
      ∀ e ∈ wordListEdges src dst baseIdx M ws,
        e.1 < (subLangNFA f).numStates ∧ e.2.2 < (subLangNFA f).numStates := by
    intro src dst baseIdx ws hsrc hdst hlen hM e he
    rw [hnum]
    simp only [wordListEdges, wordEdges, List.mem_flatMap, List.mem_range, List.mem_map] at he
    rcases he with ⟨j, hj, i, hi, rfl⟩
    have hwlt : (ws.getD j []).length < M := hM _ (getD_mem_of_lt ws [] hj)
    have hmul : (baseIdx + j) * M + M ≤ (lb.length + lmid.length + lc.length) * M := by
      have : (baseIdx + j + 1) * M ≤ (lb.length + lmid.length + lc.length) * M :=
        Nat.mul_le_mul_right M (by omega)
      rw [Nat.add_mul, one_mul] at this
      exact this
    constructor <;> dsimp only <;> split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [hnum]
    simp only [subLangNFA, List.mem_cons] at hs
    rcases hs with rfl | hs
    · omega
    · split_ifs at hs with h
      · simp only [List.mem_singleton] at hs; subst hs; omega
      · cases hs
  · intro s hs
    rw [hnum]
    simp only [subLangNFA, List.mem_cons] at hs
    rcases hs with rfl | hs
    · omega
    · split_ifs at hs with h
      · simp only [List.mem_singleton] at hs; subst hs; omega
      · cases hs
  · intro e he
    simp only [subLangNFA, List.mem_append] at he
    rcases he with (he | he) | he
    · exact hword 0 1 0 lb (by omega) (by omega) (by omega)
        (fun _ hw => length_lt_subStride_imgB hw) e he
    · exact hword 1 1 lb.length lmid (by omega) (by omega) (by omega)
        (fun _ hw => length_lt_subStride_mid hw) e he
    · exact hword 1 2 (lb.length + lmid.length) lc (by omega) (by omega) (by omega)
        (fun _ hw => length_lt_subStride_imgC hw) e he

private theorem edgePath_wordEdges (src dst base : ℕ) (w : List Bool) (hw : w ≠ []) :
    EdgePath (wordEdges src dst base w) src w dst := by
  have haux : ∀ k : ℕ, k < w.length →
      EdgePath (wordEdges src dst base w) (if k = 0 then src else base + k - 1) (w.drop k) dst := by
    intro k hk
    have hrec : ∀ d : ℕ, ∀ k : ℕ, w.length - k = d → k < w.length →
        EdgePath (wordEdges src dst base w)
          (if k = 0 then src else base + k - 1) (w.drop k) dst := by
      intro d
      induction d with
      | zero => intro k hd hk; omega
      | succ d ih =>
        intro k hd hk
        have hdrop : w.drop k = w.getD k false :: w.drop (k + 1) := by
          rw [getD_eq_getElem' w false hk, List.drop_eq_getElem_cons hk]
        rw [hdrop]
        have hedge : (if k = 0 then src else base + k - 1, w.getD k false,
            if k + 1 = w.length then dst else base + k) ∈ wordEdges src dst base w := by
          simp only [wordEdges, List.mem_map, List.mem_range]
          exact ⟨k, hk, rfl⟩
        by_cases hlast : k + 1 = w.length
        · have hnil : w.drop (k + 1) = [] := by
            rw [List.drop_eq_nil_iff]; omega
          rw [hnil]
          simp only [hlast, ↓reduceIte] at hedge
          exact EdgePath.cons hedge (EdgePath.nil dst)
        · simp only [hlast, ↓reduceIte] at hedge
          have hnext := ih (k + 1) (by omega) (by omega)
          have hne0 : k + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte] at hnext
          have hsub : base + (k + 1) - 1 = base + k := by omega
          rw [hsub] at hnext
          exact EdgePath.cons hedge hnext
    exact hrec (w.length - k) k rfl hk
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  simpa using haux 0 hpos

private theorem mem_applyLang_langB01C_iff (f : FinSubstitution) (u : List Bool) :
    u ∈ f.toSubstitution.applyLang langB01C ↔
      ∃ ub ∈ f.imgB, ∃ ms : List (List Bool),
        (∀ m ∈ ms, m ∈ f.imgZero ++ f.imgOne ∧ m ≠ []) ∧
        ∃ uc ∈ f.imgC, u = ub ++ ms.flatten ++ uc := by
  rw [Substitution.mem_applyLang_iff]
  constructor
  · rintro ⟨w, hw, hu⟩
    rw [mem_langB01C_iff] at hw
    rcases hw with ⟨bs, rfl⟩
    rw [wrapB01C_eq, Substitution.lift_cons, Substitution.lift_append,
      Substitution.lift_singleton] at hu
    simp only [Language.mem_mul, FinSubstitution.mem_toSubstitution_letter,
      FinSubstitution.letter_b, FinSubstitution.letter_c] at hu
    rcases hu with ⟨ub, hub, rest, ⟨mid, hmid, uc, huc, rfl⟩, rfl⟩
    rw [Substitution.mem_lift_iff] at hmid
    rcases hmid with ⟨ms, hfa, rfl⟩
    refine ⟨ub, hub, ms.filter fun m => !m.isEmpty, ?_, uc, huc, ?_⟩
    · intro m hm
      simp only [List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hm
      have hmem : m ∈ f.imgZero ++ f.imgOne := by
        have hall : ∀ (xs : List Bool) (ys : List (List Bool)),
            List.Forall₂ (fun a v => v ∈ f.toSubstitution.letter a) (xs.map bitToSubAlpha) ys →
            ∀ y ∈ ys, y ∈ f.imgZero ++ f.imgOne := by
          intro xs ys hfa'
          induction xs generalizing ys with
          | nil => cases hfa'; intro y hy; cases hy
          | cons d xs ih =>
            cases hfa' with
            | cons hd hrest =>
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hys
              · cases d <;> rw [FinSubstitution.mem_toSubstitution_letter] at hd <;>
                  simp_all [bitToSubAlpha_false, bitToSubAlpha_true]
              · exact ih _ hrest y hys
        exact hall bs ms hfa m hm.1
      exact ⟨hmem, hm.2⟩
    · have hflat : (ms.filter fun m => !m.isEmpty).flatten = ms.flatten := by
        clear hfa
        induction ms with
        | nil => rfl
        | cons m ms ih =>
          cases m with
          | nil => simpa using ih
          | cons a m' => simp [ih]
      rw [hflat, List.append_assoc]
  · rintro ⟨ub, hub, ms, hms, uc, huc, rfl⟩
    have hex : ∃ bs : List Bool,
        List.Forall₂ (fun a v => v ∈ f.toSubstitution.letter a) (bs.map bitToSubAlpha) ms := by
      induction ms with
      | nil => exact ⟨[], List.Forall₂.nil⟩
      | cons m ms ih =>
        rcases ih (fun y hy => hms y (List.mem_cons_of_mem _ hy)) with ⟨bs, hfa⟩
        have hm := (hms m List.mem_cons_self).1
        rcases List.mem_append.mp hm with h0 | h1
        · exact ⟨false :: bs,
            List.Forall₂.cons ((FinSubstitution.mem_toSubstitution_letter _ _ _).mpr
              (by simpa [bitToSubAlpha_false] using h0)) hfa⟩
        · exact ⟨true :: bs,
            List.Forall₂.cons ((FinSubstitution.mem_toSubstitution_letter _ _ _).mpr
              (by simpa [bitToSubAlpha_true] using h1)) hfa⟩
    rcases hex with ⟨bs, hfa⟩
    refine ⟨wrapB01C bs, wrapB01C_mem_langB01C bs, ?_⟩
    rw [wrapB01C_eq, Substitution.lift_cons, Substitution.lift_append, Substitution.lift_singleton]
    simp only [Language.mem_mul, FinSubstitution.mem_toSubstitution_letter,
      FinSubstitution.letter_b, FinSubstitution.letter_c]
    have hmid : ms.flatten ∈ f.toSubstitution.lift (bs.map bitToSubAlpha) :=
      (Substitution.mem_lift_iff _ _ _).mpr ⟨ms, hfa, rfl⟩
    refine ⟨ub, hub, ms.flatten ++ uc, ⟨ms.flatten, hmid, uc, huc, rfl⟩, ?_⟩
    rw [List.append_assoc]

private theorem subLangNFA_edge_decomp (f : FinSubstitution)
    {u v : ℕ} {a : Bool} (he : (u, a, v) ∈ (subLangNFA f).edges) :
    (∃ j < f.imgB.length, ∃ i < (f.imgB.getD j []).length,
      u = (if i = 0 then 0 else 3 + j * subStride f + i - 1) ∧
      a = (f.imgB.getD j []).getD i false ∧
      v = (if i + 1 = (f.imgB.getD j []).length then 1 else 3 + j * subStride f + i)) ∨
    (∃ j < (f.imgZero ++ f.imgOne).length, ∃ i < ((f.imgZero ++ f.imgOne).getD j []).length,
      u = (if i = 0 then 1 else 3 + (f.imgB.length + j) * subStride f + i - 1) ∧
      a = ((f.imgZero ++ f.imgOne).getD j []).getD i false ∧
      v = (if i + 1 = ((f.imgZero ++ f.imgOne).getD j []).length then 1
        else 3 + (f.imgB.length + j) * subStride f + i)) ∨
    (∃ j < f.imgC.length, ∃ i < (f.imgC.getD j []).length,
      u = (if i = 0 then 1
        else 3 + (f.imgB.length + (f.imgZero ++ f.imgOne).length + j) * subStride f + i - 1) ∧
      a = (f.imgC.getD j []).getD i false ∧
      v = (if i + 1 = (f.imgC.getD j []).length then 2
        else 3 + (f.imgB.length + (f.imgZero ++ f.imgOne).length + j) * subStride f + i)) := by
  simp only [subLangNFA, List.mem_append, wordListEdges, wordEdges, List.mem_flatMap,
    List.mem_range, List.mem_map, Prod.mk.injEq, Nat.zero_add] at he
  rcases he with (⟨j, hj, i, hi, h1, h2, h3⟩ | ⟨j, hj, i, hi, h1, h2, h3⟩) |
      ⟨j, hj, i, hi, h1, h2, h3⟩
  · left; exact ⟨j, hj, i, hi, h1.symm, h2.symm, h3.symm⟩
  · right; left; exact ⟨j, hj, i, hi, h1.symm, h2.symm, h3.symm⟩
  · right; right; exact ⟨j, hj, i, hi, h1.symm, h2.symm, h3.symm⟩

private theorem divmod_block_eq {M k₁ k₂ r₁ r₂ : ℕ} (hM : 0 < M) (hr₁ : r₁ < M) (hr₂ : r₂ < M)
    (heq : 3 + k₁ * M + r₁ = 3 + k₂ * M + r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  have h1 : k₁ * M + r₁ = k₂ * M + r₂ := by omega
  have hq : (k₁ * M + r₁) / M = (k₂ * M + r₂) / M := congrArg (· / M) h1
  have hr : (k₁ * M + r₁) % M = (k₂ * M + r₂) % M := congrArg (· % M) h1
  rw [Nat.mul_comm k₁ M, Nat.mul_add_div hM, Nat.div_eq_of_lt hr₁, Nat.add_zero,
    Nat.mul_comm k₂ M, Nat.mul_add_div hM, Nat.div_eq_of_lt hr₂, Nat.add_zero] at hq
  rw [Nat.mul_comm k₁ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁,
    Nat.mul_comm k₂ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hr
  exact ⟨hq, hr⟩

private theorem subLangNFA_unique_internal (f : FinSubstitution)
    {idx pos : ℕ} {w : List Bool} {dst : ℕ}
    (hspec :
      (idx < f.imgB.length ∧ w = f.imgB.getD idx [] ∧ dst = 1) ∨
      (f.imgB.length ≤ idx ∧ idx < f.imgB.length + (f.imgZero ++ f.imgOne).length ∧
        w = (f.imgZero ++ f.imgOne).getD (idx - f.imgB.length) [] ∧ dst = 1) ∨
      (f.imgB.length + (f.imgZero ++ f.imgOne).length ≤ idx ∧
        idx < f.imgB.length + (f.imgZero ++ f.imgOne).length + f.imgC.length ∧
        w = f.imgC.getD (idx - f.imgB.length - (f.imgZero ++ f.imgOne).length) [] ∧ dst = 2))
    (hpos : pos + 1 < w.length)
    {a : Bool} {v : ℕ}
    (he : (3 + idx * subStride f + pos, a, v) ∈ (subLangNFA f).edges) :
    a = w.getD (pos + 1) false ∧
    v = (if pos + 2 = w.length then dst else 3 + idx * subStride f + (pos + 1)) := by
  have hMpos : 0 < subStride f := Nat.succ_pos _
  have hwlt : w.length < subStride f := by
    rcases hspec with ⟨hidx, rfl, -⟩ | ⟨hlo, hhi, rfl, -⟩ | ⟨hlo, hhi, rfl, -⟩
    · exact length_lt_subStride_imgB (getD_mem_of_lt _ [] hidx)
    · exact length_lt_subStride_mid (getD_mem_of_lt _ [] (by omega))
    · exact length_lt_subStride_imgC (getD_mem_of_lt _ [] (by omega))
  rcases subLangNFA_edge_decomp f he with
    ⟨j, hj, i, hi, hu, ha, hv⟩ | ⟨j, hj, i, hi, hu, ha, hv⟩ | ⟨j, hj, i, hi, hu, ha, hv⟩
  · have hi0 : i ≠ 0 := by intro h; simp only [h, ↓reduceIte] at hu; omega
    simp only [hi0, ↓reduceIte] at hu
    have hjl : (f.imgB.getD j []).length < subStride f :=
      length_lt_subStride_imgB (getD_mem_of_lt _ [] hj)
    have hdm := divmod_block_eq hMpos (k₁ := idx) (k₂ := j) (r₁ := pos) (r₂ := i - 1)
      (by omega) (by omega) (by omega)
    rcases hdm with ⟨rfl, hpos_eq⟩
    have hi_eq : i = pos + 1 := by omega
    subst hi_eq
    rcases hspec with ⟨-, rfl, rfl⟩ | ⟨hlo, -, -, -⟩ | ⟨hlo, -, -, -⟩
    · exact ⟨ha, hv⟩
    · omega
    · omega
  · have hi0 : i ≠ 0 := by intro h; simp only [h, ↓reduceIte] at hu; omega
    simp only [hi0, ↓reduceIte] at hu
    have hjl : ((f.imgZero ++ f.imgOne).getD j []).length < subStride f :=
      length_lt_subStride_mid (getD_mem_of_lt _ [] hj)
    have hdm := divmod_block_eq hMpos (k₁ := idx) (k₂ := f.imgB.length + j)
      (r₁ := pos) (r₂ := i - 1) (by omega) (by omega) (by omega)
    rcases hdm with ⟨hidx_eq, hpos_eq⟩
    have hi_eq : i = pos + 1 := by omega
    subst hidx_eq; subst hi_eq
    rcases hspec with ⟨hhi, -, -⟩ | ⟨-, -, hw, rfl⟩ | ⟨hlo, -, -, -⟩
    · omega
    · have hj_eq : f.imgB.length + j - f.imgB.length = j := by omega
      rw [hj_eq] at hw; subst hw
      exact ⟨ha, hv⟩
    · omega
  · have hi0 : i ≠ 0 := by intro h; simp only [h, ↓reduceIte] at hu; omega
    simp only [hi0, ↓reduceIte] at hu
    have hjl : (f.imgC.getD j []).length < subStride f :=
      length_lt_subStride_imgC (getD_mem_of_lt _ [] hj)
    have hdm := divmod_block_eq hMpos (k₁ := idx)
      (k₂ := f.imgB.length + (f.imgZero ++ f.imgOne).length + j)
      (r₁ := pos) (r₂ := i - 1) (by omega) (by omega) (by omega)
    rcases hdm with ⟨hidx_eq, hpos_eq⟩
    have hi_eq : i = pos + 1 := by omega
    subst hidx_eq; subst hi_eq
    rcases hspec with ⟨hhi, -, -⟩ | ⟨-, hhi, -, -⟩ | ⟨-, -, hw, rfl⟩
    · omega
    · omega
    · have hj_eq : f.imgB.length + (f.imgZero ++ f.imgOne).length + j - f.imgB.length -
          (f.imgZero ++ f.imgOne).length = j := by omega
      rw [hj_eq] at hw; subst hw
      exact ⟨ha, hv⟩

private theorem subLangNFA_path_from_internal (f : FinSubstitution)
    {idx : ℕ} {w : List Bool} {dst : ℕ}
    (hspec :
      (idx < f.imgB.length ∧ w = f.imgB.getD idx [] ∧ dst = 1) ∨
      (f.imgB.length ≤ idx ∧ idx < f.imgB.length + (f.imgZero ++ f.imgOne).length ∧
        w = (f.imgZero ++ f.imgOne).getD (idx - f.imgB.length) [] ∧ dst = 1) ∨
      (f.imgB.length + (f.imgZero ++ f.imgOne).length ≤ idx ∧
        idx < f.imgB.length + (f.imgZero ++ f.imgOne).length + f.imgC.length ∧
        w = f.imgC.getD (idx - f.imgB.length - (f.imgZero ++ f.imgOne).length) [] ∧ dst = 2))
    {pos : ℕ} (hpos : pos + 1 < w.length) {u : List Bool} {t : ℕ} (ht : t < 3)
    (hp : EdgePath (subLangNFA f).edges (3 + idx * subStride f + pos) u t) :
    ∃ u₂, u = w.drop (pos + 1) ++ u₂ ∧ EdgePath (subLangNFA f).edges dst u₂ t := by
  have hrec : ∀ d : ℕ, ∀ pos u, w.length - 1 - pos = d → pos + 1 < w.length →
      EdgePath (subLangNFA f).edges (3 + idx * subStride f + pos) u t →
      ∃ u₂, u = w.drop (pos + 1) ++ u₂ ∧ EdgePath (subLangNFA f).edges dst u₂ t := by
    intro d
    induction d with
    | zero => intro pos _ hd hpos; omega
    | succ d ih =>
      intro pos u hd hpos hp
      cases hp with
      | nil => omega
      | cons he hrest =>
        obtain ⟨ha, hv⟩ := subLangNFA_unique_internal f hspec hpos he
        subst ha; subst hv
        have hdrop : w.drop (pos + 1) = w.getD (pos + 1) false :: w.drop (pos + 2) := by
          rw [getD_eq_getElem' w false hpos, List.drop_eq_getElem_cons hpos]
        by_cases hlast : pos + 2 = w.length
        · simp only [hlast, ↓reduceIte] at hrest
          have hnil : w.drop (pos + 2) = [] := by rw [List.drop_eq_nil_iff]; omega
          refine ⟨_, ?_, hrest⟩
          rw [hdrop, hnil]; rfl
        · simp only [hlast, ↓reduceIte] at hrest
          rcases ih (pos + 1) _ (by omega) (by omega) hrest with ⟨u₂, hu', hp₂⟩
          refine ⟨u₂, ?_, hp₂⟩
          rw [hdrop, hu']; rfl
  exact hrec (w.length - 1 - pos) pos u rfl hpos hp

private theorem subLangNFA_path_from_one (f : FinSubstitution) :
    ∀ n : ℕ, ∀ u : List Bool, u.length = n → ∀ t : ℕ, (t = 1 ∨ t = 2) →
      EdgePath (subLangNFA f).edges 1 u t →
      (t = 1 ∧ ∃ ms : List (List Bool),
        (∀ m ∈ ms, m ∈ f.imgZero ++ f.imgOne ∧ m ≠ []) ∧ u = ms.flatten) ∨
      (t = 2 ∧ ∃ ms : List (List Bool),
        (∀ m ∈ ms, m ∈ f.imgZero ++ f.imgOne ∧ m ≠ []) ∧
        ∃ uc ∈ f.imgC, uc ≠ [] ∧ u = ms.flatten ++ uc) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hlen t ht hp
    cases hp with
    | nil =>
      left
      exact ⟨rfl, [], (fun _ h => nomatch h), rfl⟩
    | @cons _ v _ a u' he hrest =>
      rcases subLangNFA_edge_decomp f he with
        ⟨j, hj, i, hi, hu, ha, hv⟩ | ⟨j, hj, i, hi, hu, ha, hv⟩ | ⟨j, hj, i, hi, hu, ha, hv⟩
      · split_ifs at hu
        omega
      · have hi0 : i = 0 := by by_contra h; simp only [h, ↓reduceIte] at hu; omega
        subst hi0
        set w := (f.imgZero ++ f.imgOne).getD j []
        have hwmem : w ∈ f.imgZero ++ f.imgOne := getD_mem_of_lt _ [] hj
        have hwne : w ≠ [] := List.ne_nil_of_length_pos hi
        have hdrop0 : w = w.getD 0 false :: w.drop 1 := by
          rw [getD_eq_getElem' w false hi, ← List.drop_eq_getElem_cons hi, List.drop_zero]
        have hstep : ∃ u₂, a :: u' = w ++ u₂ ∧ EdgePath (subLangNFA f).edges 1 u₂ t := by
          by_cases h1 : w.length = 1
          · simp only [Nat.zero_add, h1, ↓reduceIte] at hv
            subst hv; subst ha
            have hnil : w.drop 1 = [] := by rw [List.drop_eq_nil_iff]; omega
            refine ⟨u', ?_, hrest⟩
            rw [hdrop0, hnil]; rfl
          · have h1' : ¬ (1 = w.length) := fun h => h1 h.symm
            simp only [Nat.zero_add, h1', ↓reduceIte] at hv
            subst hv; subst ha
            have hspec :
                (f.imgB.length + j < f.imgB.length ∧ w = f.imgB.getD (f.imgB.length + j) [] ∧
                  (1 : ℕ) = 1) ∨
                (f.imgB.length ≤ f.imgB.length + j ∧
                  f.imgB.length + j < f.imgB.length + (f.imgZero ++ f.imgOne).length ∧
                  w = (f.imgZero ++ f.imgOne).getD (f.imgB.length + j - f.imgB.length) [] ∧
                  (1 : ℕ) = 1) ∨
                (f.imgB.length + (f.imgZero ++ f.imgOne).length ≤ f.imgB.length + j ∧
                  f.imgB.length + j <
                    f.imgB.length + (f.imgZero ++ f.imgOne).length + f.imgC.length ∧
                  w = f.imgC.getD (f.imgB.length + j - f.imgB.length -
                    (f.imgZero ++ f.imgOne).length) [] ∧
                  (1 : ℕ) = 2) :=
              Or.inr (Or.inl ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _, by simp [w], rfl⟩)
            rcases subLangNFA_path_from_internal f hspec (pos := 0) (by omega) (by omega) hrest
              with ⟨u₂, hu', hp₂⟩
            refine ⟨u₂, ?_, hp₂⟩
            rw [hdrop0, hu']; rfl
        rcases hstep with ⟨u₂, hu₂, hp₂⟩
        have hlt : u₂.length < n := by
          have h1 := congrArg List.length hu₂
          have hpos : 0 < w.length := hi
          simp only [List.length_cons, List.length_append] at h1 hlen
          omega
        rcases ih u₂.length hlt u₂ rfl t ht hp₂ with
          ⟨rfl, ms, hms, rfl⟩ | ⟨rfl, ms, hms, uc, huc, hucne, rfl⟩
        · left
          refine ⟨rfl, w :: ms, ?_, by simpa using hu₂⟩
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hms'
          · exact ⟨hwmem, hwne⟩
          · exact hms m hms'
        · right
          refine ⟨rfl, w :: ms, ?_, uc, huc, hucne, by simpa [List.append_assoc] using hu₂⟩
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hms'
          · exact ⟨hwmem, hwne⟩
          · exact hms m hms'
      · have hi0 : i = 0 := by by_contra h; simp only [h, ↓reduceIte] at hu; omega
        subst hi0
        set w := f.imgC.getD j []
        have hwmem : w ∈ f.imgC := getD_mem_of_lt _ [] hj
        have hwne : w ≠ [] := List.ne_nil_of_length_pos hi
        have hdrop0 : w = w.getD 0 false :: w.drop 1 := by
          rw [getD_eq_getElem' w false hi, ← List.drop_eq_getElem_cons hi, List.drop_zero]
        have hstep : ∃ u₂, a :: u' = w ++ u₂ ∧ EdgePath (subLangNFA f).edges 2 u₂ t := by
          by_cases h1 : 1 = w.length
          · simp only [Nat.zero_add, h1, ↓reduceIte] at hv
            subst hv; subst ha
            have hnil : w.drop 1 = [] := by rw [List.drop_eq_nil_iff]; omega
            refine ⟨u', ?_, hrest⟩
            rw [hdrop0, hnil]; rfl
          · simp only [Nat.zero_add, h1, ↓reduceIte] at hv
            subst hv; subst ha
            set idx := f.imgB.length + (f.imgZero ++ f.imgOne).length + j
            have hspec :
                (idx < f.imgB.length ∧ w = f.imgB.getD idx [] ∧ (2 : ℕ) = 1) ∨
                (f.imgB.length ≤ idx ∧ idx < f.imgB.length + (f.imgZero ++ f.imgOne).length ∧
                  w = (f.imgZero ++ f.imgOne).getD (idx - f.imgB.length) [] ∧ (2 : ℕ) = 1) ∨
                (f.imgB.length + (f.imgZero ++ f.imgOne).length ≤ idx ∧
                  idx < f.imgB.length + (f.imgZero ++ f.imgOne).length + f.imgC.length ∧
                  w = f.imgC.getD (idx - f.imgB.length - (f.imgZero ++ f.imgOne).length) [] ∧
                  (2 : ℕ) = 2) :=
              Or.inr (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _, by
                have hj' : idx - f.imgB.length - (f.imgZero ++ f.imgOne).length = j := by omega
                rw [hj'], rfl⟩)
            rcases subLangNFA_path_from_internal f hspec (pos := 0) (by omega) (by omega) hrest
              with ⟨u₂, hu', hp₂⟩
            refine ⟨u₂, ?_, hp₂⟩
            rw [hdrop0, hu']; rfl
        rcases hstep with ⟨u₂, hu₂, hp₂⟩
        cases hp₂ with
        | nil =>
          right
          exact ⟨rfl, [], (fun _ h => nomatch h), w, hwmem, hwne, by simpa using hu₂⟩
        | cons he₂ _ =>
          rcases subLangNFA_edge_decomp f he₂ with
            ⟨_, _, _, _, hu₂', _, _⟩ | ⟨_, _, _, _, hu₂', _, _⟩ | ⟨_, _, _, _, hu₂', _, _⟩ <;>
            split_ifs at hu₂' <;> omega

private theorem subLangNFA_accepts_iff (f : FinSubstitution) (u : List Bool) :
    (subLangNFA f).acceptsBool u = true ↔ u ∈ f.toSubstitution.applyLang langB01C := by
  rw [FinNFA.acceptsBool_eq_true_iff, mem_applyLang_langB01C_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hp⟩
    have hs' : s = 0 ∨ (s = 1 ∧ [] ∈ f.imgB) := by
      simp only [subLangNFA, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact Or.inl rfl
      · split_ifs at hs with h
        · simp only [List.mem_singleton] at hs; exact Or.inr ⟨hs, h⟩
        · cases hs
    have ht' : t = 2 ∨ (t = 1 ∧ [] ∈ f.imgC) := by
      simp only [subLangNFA, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Or.inl rfl
      · split_ifs at ht with h
        · simp only [List.mem_singleton] at ht; exact Or.inr ⟨ht, h⟩
        · cases ht
    have ht12 : t = 1 ∨ t = 2 := by rcases ht' with rfl | ⟨rfl, _⟩ <;> simp
    rcases hs' with rfl | ⟨rfl, hnilB⟩
    · cases hp with
      | nil => omega
      | @cons _ v _ a u' he hrest =>
        rcases subLangNFA_edge_decomp f he with
          ⟨j, hj, i, hi, hu, ha, hv⟩ | ⟨j, hj, i, hi, hu, ha, hv⟩ | ⟨j, hj, i, hi, hu, ha, hv⟩
        · have hi0 : i = 0 := by by_contra h; simp only [h, ↓reduceIte] at hu; omega
          subst hi0
          set w := f.imgB.getD j []
          have hwmem : w ∈ f.imgB := getD_mem_of_lt _ [] hj
          have hdrop0 : w = w.getD 0 false :: w.drop 1 := by
            rw [getD_eq_getElem' w false hi, ← List.drop_eq_getElem_cons hi, List.drop_zero]
          have hstep : ∃ u₂, a :: u' = w ++ u₂ ∧ EdgePath (subLangNFA f).edges 1 u₂ t := by
            by_cases h1 : w.length = 1
            · simp only [Nat.zero_add, h1, ↓reduceIte] at hv
              subst hv; subst ha
              have hnil : w.drop 1 = [] := by rw [List.drop_eq_nil_iff]; omega
              refine ⟨u', ?_, hrest⟩
              rw [hdrop0, hnil]; rfl
            · have h1' : ¬ (1 = w.length) := fun h => h1 h.symm
              simp only [Nat.zero_add, h1', ↓reduceIte] at hv
              subst hv; subst ha
              have hspec :
                  (j < f.imgB.length ∧ w = f.imgB.getD j [] ∧ (1 : ℕ) = 1) ∨
                  (f.imgB.length ≤ j ∧ j < f.imgB.length + (f.imgZero ++ f.imgOne).length ∧
                    w = (f.imgZero ++ f.imgOne).getD (j - f.imgB.length) [] ∧ (1 : ℕ) = 1) ∨
                  (f.imgB.length + (f.imgZero ++ f.imgOne).length ≤ j ∧
                    j < f.imgB.length + (f.imgZero ++ f.imgOne).length + f.imgC.length ∧
                    w = f.imgC.getD (j - f.imgB.length - (f.imgZero ++ f.imgOne).length) [] ∧
                    (1 : ℕ) = 2) :=
                Or.inl ⟨hj, rfl, rfl⟩
              rcases subLangNFA_path_from_internal f hspec (pos := 0) (by omega) (by omega) hrest
                with ⟨u₂, hu', hp₂⟩
              refine ⟨u₂, ?_, hp₂⟩
              rw [hdrop0, hu']; rfl
          rcases hstep with ⟨u₂, hu₂, hp₂⟩
          rcases subLangNFA_path_from_one f u₂.length u₂ rfl t ht12 hp₂ with
            ⟨rfl, ms, hms, rfl⟩ | ⟨rfl, ms, hms, uc, huc, -, rfl⟩
          · rcases ht' with h2 | ⟨-, hnilC⟩
            · omega
            · exact ⟨w, hwmem, ms, hms, [], hnilC, by simpa using hu₂⟩
          · exact ⟨w, hwmem, ms, hms, uc, huc, by simpa [List.append_assoc] using hu₂⟩
        · split_ifs at hu
          omega
        · split_ifs at hu
          omega
    · rcases subLangNFA_path_from_one f u.length u rfl t ht12 hp with
        ⟨rfl, ms, hms, rfl⟩ | ⟨rfl, ms, hms, uc, huc, -, rfl⟩
      · rcases ht' with h2 | ⟨-, hnilC⟩
        · omega
        · exact ⟨[], hnilB, ms, hms, [], hnilC, by simp⟩
      · exact ⟨[], hnilB, ms, hms, uc, huc, by simp⟩
  · rintro ⟨ub, hub, ms, hms, uc, huc, rfl⟩
    have hwordList : ∀ (src dst baseIdx : ℕ) (ws : List (List Bool)) (w : List Bool),
        w ∈ ws → w ≠ [] → EdgePath (wordListEdges src dst baseIdx (subStride f) ws) src w dst := by
      intro src dst baseIdx ws w hw hwne
      rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
      have hsub : ∀ e ∈ wordEdges src dst (3 + (baseIdx + j) * subStride f) (ws.getD j []),
          e ∈ wordListEdges src dst baseIdx (subStride f) ws := by
        intro e he
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, he⟩
      have hget := getD_eq_getElem' ws [] hj
      have hp := (edgePath_wordEdges src dst (3 + (baseIdx + j) * subStride f) (ws.getD j [])
        (by rwa [hget])).mono hsub
      rwa [hget] at hp
    have hmidPath : EdgePath (subLangNFA f).edges 1 ms.flatten 1 := by
      induction ms with
      | nil => exact EdgePath.nil 1
      | cons m ms ih =>
        obtain ⟨hm, hmne⟩ := hms m List.mem_cons_self
        have hstep : EdgePath (subLangNFA f).edges 1 m 1 :=
          (hwordList 1 1 f.imgB.length (f.imgZero ++ f.imgOne) m hm hmne).mono
            fun _ he => List.mem_append_left _ (List.mem_append_right _ he)
        exact hstep.append (ih fun y hy => hms y (List.mem_cons_of_mem _ hy))
    have hstartPath : ∃ s ∈ (subLangNFA f).starts, EdgePath (subLangNFA f).edges s ub 1 := by
      by_cases hube : ub = []
      · subst hube
        exact ⟨1, by simp [subLangNFA, hub], EdgePath.nil 1⟩
      · refine ⟨0, by simp [subLangNFA], ?_⟩
        exact (hwordList 0 1 0 f.imgB ub hub hube).mono fun _ he =>
          List.mem_append_left _ (List.mem_append_left _ he)
    have hendPath : ∃ t ∈ (subLangNFA f).accepts, EdgePath (subLangNFA f).edges 1 uc t := by
      by_cases huce : uc = []
      · subst huce
        exact ⟨1, by simp [subLangNFA, huc], EdgePath.nil 1⟩
      · refine ⟨2, by simp [subLangNFA], ?_⟩
        exact (hwordList 1 2 (f.imgB.length + (f.imgZero ++ f.imgOne).length) f.imgC uc huc
          huce).mono fun _ he => List.mem_append_right _ he
    rcases hstartPath with ⟨s, hs, hps⟩
    rcases hendPath with ⟨t, ht, hpt⟩
    exact ⟨s, hs, t, ht, (hps.append hmidPath).append hpt⟩

/-- Closure of regular languages on `b{0, 1}^*c` under finite substitutions (`main.tex:800-802`):
for any finite substitution `f`, `f(b{0, 1}^*c)` is a regular language. -/
theorem FinSubstitution.isRegular_applyLang_langB01C (f : FinSubstitution) :
    (f.toSubstitution.applyLang langB01C).IsRegular := by
  rw [Language.isRegular_iff]
  refine ⟨Set (Fin (subLangNFA f).numStates), inferInstance, (subLangNFA f).toMathlibNFA.toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  apply Language.ext
  intro u
  rw [(subLangNFA f).mem_toMathlibNFA_accepts_iff (subLangNFA_isWellFormed f),
    subLangNFA_accepts_iff]

/-! ### Bounded product-DFA equivalence test and `ComputablePred` proof -/

private theorem dfa_nonempty_lt_card {α σ : Type*} [Fintype σ] (M : DFA α σ)
    (h : ∃ w, w ∈ M.accepts) :
    ∃ w, w.length < Fintype.card σ ∧ w ∈ M.accepts := by
  rcases h with ⟨w, hw⟩
  have hrec : ∀ n : ℕ, ∀ w : List α, w.length = n → w ∈ M.accepts →
      ∃ u, u.length < Fintype.card σ ∧ u ∈ M.accepts := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hlen hw
      by_cases hlt : w.length < Fintype.card σ
      · exact ⟨w, hlt, hw⟩
      · have hle : Fintype.card σ ≤ w.length := Nat.le_of_not_lt hlt
        rw [DFA.mem_accepts, DFA.eval] at hw
        rcases M.evalFrom_split hle rfl with ⟨q, a, b, c, rfl, -, hbne, ha, hb, hc⟩
        have hshort : (a ++ c).length < n := by
          have hbpos : 0 < b.length := List.length_pos_of_ne_nil hbne
          simp only [List.length_append] at hlen ⊢
          omega
        have hac : a ++ c ∈ M.accepts := by
          rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, ha]
          rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, ha, hb] at hw
          exact hw
        exact ih (a ++ c).length hshort (a ++ c) rfl hac
  exact hrec w.length w rfl hw

private theorem imageEquivOn_iff_bounded (f₁ f₂ : FinSubstitution) :
    Substitution.ImageEquivOn f₁.toSubstitution f₂.toSubstitution langB01C ↔
      ∀ u : List Bool, u.length < 2 ^ ((subLangNFA f₁).numStates + (subLangNFA f₂).numStates) →
        (subLangNFA f₁).acceptsBool u = (subLangNFA f₂).acceptsBool u := by
  set N₁ := subLangNFA f₁
  set N₂ := subLangNFA f₂
  set D₁ := N₁.toMathlibNFA.toDFA
  set D₂ := N₂.toMathlibNFA.toDFA
  have hacc1 : ∀ u, u ∈ D₁.accepts ↔ N₁.acceptsBool u = true := fun u => by
    rw [NFA.toDFA_correct]
    exact N₁.mem_toMathlibNFA_accepts_iff (subLangNFA_isWellFormed f₁) u
  have hacc2 : ∀ u, u ∈ D₂.accepts ↔ N₂.acceptsBool u = true := fun u => by
    rw [NFA.toDFA_correct]
    exact N₂.mem_toMathlibNFA_accepts_iff (subLangNFA_isWellFormed f₂) u
  rw [Substitution.imageEquivOn_iff]
  constructor
  · intro heq u _
    have h1 := subLangNFA_accepts_iff f₁ u
    have h2 := subLangNFA_accepts_iff f₂ u
    have hiff : N₁.acceptsBool u = true ↔ N₂.acceptsBool u = true := by
      rw [h1, h2, heq]
    cases hb1 : N₁.acceptsBool u <;> cases hb2 : N₂.acceptsBool u <;> simp_all
  · intro hall
    apply Language.ext
    intro u
    rw [← subLangNFA_accepts_iff f₁ u, ← subLangNFA_accepts_iff f₂ u]
    by_contra hne
    let Dsym : DFA Bool (Set (Fin N₁.numStates) × Set (Fin N₂.numStates)) :=
      { step p a := (D₁.step p.1 a, D₂.step p.2 a)
        start := (D₁.start, D₂.start)
        accept := { p | (p.1 ∈ D₁.accept) ≠ (p.2 ∈ D₂.accept) } }
    have heval : ∀ w : List Bool, Dsym.eval w = (D₁.eval w, D₂.eval w) := by
      intro w
      have hgen : ∀ s₁ s₂, Dsym.evalFrom (s₁, s₂) w = (D₁.evalFrom s₁ w, D₂.evalFrom s₂ w) := by
        induction w with
        | nil => intro s₁ s₂; rfl
        | cons a w ih => intro s₁ s₂; exact ih (D₁.step s₁ a) (D₂.step s₂ a)
      exact hgen D₁.start D₂.start
    have hsym_acc : ∀ w : List Bool,
        w ∈ Dsym.accepts ↔ N₁.acceptsBool w ≠ N₂.acceptsBool w := by
      intro w
      rw [DFA.mem_accepts, heval]
      change (D₁.eval w ∈ D₁.accept) ≠ (D₂.eval w ∈ D₂.accept) ↔ _
      rw [← DFA.mem_accepts, ← DFA.mem_accepts, hacc1, hacc2]
      cases N₁.acceptsBool w <;> cases N₂.acceptsBool w <;> simp
    have hcard : Fintype.card (Set (Fin N₁.numStates) × Set (Fin N₂.numStates)) =
        2 ^ (N₁.numStates + N₂.numStates) := by
      rw [Fintype.card_prod, Fintype.card_set, Fintype.card_set, Fintype.card_fin,
        Fintype.card_fin, pow_add]
    have hne' : N₁.acceptsBool u ≠ N₂.acceptsBool u := by
      intro h; exact hne (by rw [h])
    rcases dfa_nonempty_lt_card Dsym ⟨u, (hsym_acc u).mpr hne'⟩ with ⟨w, hwlt, hwacc⟩
    rw [hcard] at hwlt
    exact (hsym_acc w).mp hwacc (hall w hwlt)

private def stepBoolWords (ws : List (List Bool)) : List (List Bool) :=
  ws.map (false :: ·) ++ ws.map (true :: ·)

private def allBoolWordsOfLen (n : ℕ) : List (List Bool) :=
  stepBoolWords^[n] [[]]

private theorem mem_allBoolWordsOfLen_iff (n : ℕ) (w : List Bool) :
    w ∈ allBoolWordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [allBoolWordsOfLen]
  | succ n ih =>
    rw [allBoolWordsOfLen, Function.iterate_succ_apply', stepBoolWords, List.mem_append,
      List.mem_map, List.mem_map]
    change (∃ x ∈ allBoolWordsOfLen n, false :: x = w) ∨
      (∃ x ∈ allBoolWordsOfLen n, true :: x = w) ↔ w.length = n + 1
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;>
        simp [(ih x).mp hx]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b w' =>
        have hw' : w' ∈ allBoolWordsOfLen n := (ih w').mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨w', hw', rfl⟩
        · exact Or.inr ⟨w', hw', rfl⟩

private def allBoolWordsLt (n : ℕ) : List (List Bool) :=
  (List.range n).flatMap allBoolWordsOfLen

private theorem mem_allBoolWordsLt_iff (n : ℕ) (w : List Bool) :
    w ∈ allBoolWordsLt n ↔ w.length < n := by
  simp only [allBoolWordsLt, List.mem_flatMap, List.mem_range, mem_allBoolWordsOfLen_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro hlt; exact ⟨w.length, hlt, rfl⟩

private theorem primrec_allBoolWordsLt : Primrec allBoolWordsLt := by
  have hstep : Primrec stepBoolWords :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.id
        (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂)
      (Primrec.list_map Primrec.id
        (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂)
  have hlen : Primrec allBoolWordsOfLen :=
    Primrec.nat_iterate Primrec.id (Primrec.const ([[]] : List (List Bool)))
      (hstep.comp Primrec.snd).to₂
  exact Primrec.list_flatMap Primrec.list_range (hlen.comp Primrec.snd).to₂

private theorem primrec_two_pow : Primrec fun n : ℕ => 2 ^ n := by
  have h : Primrec fun n : ℕ => (fun b => 2 * b)^[n] 1 :=
    (Primrec.nat_iterate Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun _ => rfl
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']

private theorem primrec_wordEdges :
    Primrec fun x : ((ℕ × ℕ) × ℕ) × List Bool => wordEdges x.1.1.1 x.1.1.2 x.1.2 x.2 := by
  have hlen : Primrec fun x : ((ℕ × ℕ) × ℕ) × List Bool => x.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hgetD : Primrec fun y : (((ℕ × ℕ) × ℕ) × List Bool) × ℕ => y.1.2.getD y.2 false := by
    have hlist : Primrec fun y : (((ℕ × ℕ) × ℕ) × List Bool) × ℕ => y.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hopt := Primrec.list_getElem?.comp hlist Primrec.snd
    exact (Primrec.option_getD.comp hopt (Primrec.const false)).of_eq fun y => by
      simp [List.getD_eq_getElem?_getD]
  have hsrc : Primrec fun y : (((ℕ × ℕ) × ℕ) × List Bool) × ℕ =>
      if y.2 = 0 then y.1.1.1.1 else y.1.1.2 + y.2 - 1 :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_sub.comp
        (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.const 1))
  have hdst : Primrec fun y : (((ℕ × ℕ) × ℕ) × List Bool) × ℕ =>
      if y.2 + 1 = y.1.2.length then y.1.1.1.2 else y.1.1.2 + y.2 :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
        (hlen.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact (Primrec.list_map (Primrec.list_range.comp hlen)
    (hsrc.pair (hgetD.pair hdst)).to₂).of_eq fun _ => rfl

private theorem primrec_wordListEdges :
    Primrec fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × List (List Bool)) =>
      wordListEdges x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2 := by
  have hlen : Primrec fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × List (List Bool)) => x.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hgetD : Primrec fun y : ((((ℕ × ℕ) × (ℕ × ℕ)) × List (List Bool))) × ℕ =>
      y.1.2.getD y.2 [] := by
    have hlist : Primrec fun y : ((((ℕ × ℕ) × (ℕ × ℕ)) × List (List Bool))) × ℕ => y.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hopt := Primrec.list_getElem?.comp hlist Primrec.snd
    exact (Primrec.option_getD.comp hopt (Primrec.const ([] : List Bool))).of_eq fun y => by
      simp [List.getD_eq_getElem?_getD]
  have hbase : Primrec fun y : ((((ℕ × ℕ) × (ℕ × ℕ)) × List (List Bool))) × ℕ =>
      3 + (y.1.1.2.1 + y.2) * y.1.1.2.2 :=
    Primrec.nat_add.comp (Primrec.const 3)
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  have harg : Primrec fun y : ((((ℕ × ℕ) × (ℕ × ℕ)) × List (List Bool))) × ℕ =>
      ((y.1.1.1, 3 + (y.1.1.2.1 + y.2) * y.1.1.2.2), y.1.2.getD y.2 []) :=
    ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair hbase).pair hgetD
  exact (Primrec.list_flatMap (Primrec.list_range.comp hlen)
    (primrec_wordEdges.comp harg).to₂).of_eq fun _ => rfl

private theorem primrecPred_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {fx : α → β} {fl : α → List β} (hx : Primrec fx) (hl : Primrec fl) :
    PrimrecPred fun a => fx a ∈ fl a := by
  have hrel : PrimrecRel fun (y : β) (a : α) => y = fx a :=
    Primrec.eq.comp Primrec.fst (hx.comp Primrec.snd)
  exact ((PrimrecRel.exists_mem_list hrel).comp hl Primrec.id).of_eq fun a => by
    simp

private theorem primrec_subLangNFA : Primrec subLangNFA := by
  have hlb := FinSubstitution.primrec_imgB
  have hlmid : Primrec fun f : FinSubstitution => f.imgZero ++ f.imgOne :=
    Primrec.list_append.comp FinSubstitution.primrec_imgZero FinSubstitution.primrec_imgOne
  have hlc := FinSubstitution.primrec_imgC
  have hall : Primrec fun f : FinSubstitution => f.imgB ++ (f.imgZero ++ f.imgOne) ++ f.imgC :=
    Primrec.list_append.comp (Primrec.list_append.comp hlb hlmid) hlc
  have hflat : Primrec fun l : List (List Bool) => l.flatten :=
    (Primrec.list_flatMap (Primrec.id (α := List (List Bool)))
      (Primrec.snd (α := List (List Bool)) (β := List Bool)).to₂).of_eq fun l => by
        simp [List.flatMap_id']
  have hM : Primrec fun f : FinSubstitution => subStride f :=
    (Primrec.nat_add.comp (Primrec.list_length.comp (hflat.comp hall)) (Primrec.const 1)).of_eq
      fun _ => rfl
  have hnum : Primrec fun f : FinSubstitution =>
      3 + (f.imgB.length + (f.imgZero ++ f.imgOne).length + f.imgC.length) * subStride f :=
    Primrec.nat_add.comp (Primrec.const 3)
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.list_length.comp hlb) (Primrec.list_length.comp hlmid))
          (Primrec.list_length.comp hlc))
        hM)
  have hstarts : Primrec fun f : FinSubstitution => 0 :: (if [] ∈ f.imgB then [1] else []) :=
    Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.ite (primrecPred_mem_list (Primrec.const ([] : List Bool)) hlb)
        (Primrec.const [1]) (Primrec.const []))
  have haccepts : Primrec fun f : FinSubstitution => 2 :: (if [] ∈ f.imgC then [1] else []) :=
    Primrec.list_cons.comp (Primrec.const 2)
      (Primrec.ite (primrecPred_mem_list (Primrec.const ([] : List Bool)) hlc)
        (Primrec.const [1]) (Primrec.const []))
  have he1 := primrec_wordListEdges.comp
    ((((Primrec.const (0, 1)).pair ((Primrec.const 0).pair hM))).pair hlb)
  have he2 := primrec_wordListEdges.comp
    ((((Primrec.const (1, 1)).pair ((Primrec.list_length.comp hlb).pair hM))).pair hlmid)
  have he3 := primrec_wordListEdges.comp
    ((((Primrec.const (1, 2)).pair
      ((Primrec.nat_add.comp (Primrec.list_length.comp hlb)
        (Primrec.list_length.comp hlmid)).pair hM))).pair hlc)
  have hedges := Primrec.list_append.comp (Primrec.list_append.comp he1 he2) he3
  exact ((Primrec.of_equiv_symm (e := FinNFA.equivProd)).comp
    (hnum.pair (hstarts.pair (haccepts.pair hedges)))).of_eq fun _ => rfl

private theorem primrec_stepList :
    Primrec fun x : List (ℕ × Bool × ℕ) × List ℕ × Bool =>
      FinNFA.stepList x.1 x.2.1 x.2.2 := by
  have hfilt : Primrec fun y : (List (ℕ × Bool × ℕ) × List ℕ × Bool) × ℕ =>
      y.1.1.filter fun e => e.1 == y.2 && e.2.1 == y.1.2.2 := by
    have hpred : PrimrecRel fun (e : ℕ × Bool × ℕ)
        (y : (List (ℕ × Bool × ℕ) × List ℕ × Bool) × ℕ) =>
        e.1 = y.2 ∧ e.2.1 = y.1.2.2 :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).and
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
    exact ((PrimrecRel.listFilter hpred).comp
      (Primrec.fst.comp Primrec.fst) Primrec.id).of_eq fun y => by
        apply List.filter_congr; intro e _
        cases h1 : (e.1 == y.2) <;> cases h2 : (e.2.1 == y.1.2.2) <;> simp_all
  have hmap : Primrec fun y : (List (ℕ × Bool × ℕ) × List ℕ × Bool) × ℕ =>
      (y.1.1.filter fun e => e.1 == y.2 && e.2.1 == y.1.2.2).map fun e => e.2.2 :=
    Primrec.list_map hfilt (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) hmap.to₂).of_eq fun _ => rfl

private theorem primrec_acceptsBool :
    Primrec fun p : FinNFA × List Bool => p.1.acceptsBool p.2 := by
  have hstarts : Primrec fun N : FinNFA => N.starts :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)
  have haccepts : Primrec fun N : FinNFA => N.accepts :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))
  have hedges : Primrec fun N : FinNFA => N.edges :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))
  have heval : Primrec fun p : FinNFA × List Bool =>
      FinNFA.evalList p.1.edges p.1.starts p.2 := by
    have hstep : Primrec fun x : (FinNFA × List Bool) × (List ℕ × Bool) =>
        FinNFA.stepList x.1.1.edges x.2.1 x.2.2 :=
      primrec_stepList.comp ((hedges.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
    exact (Primrec.list_foldl Primrec.snd (hstarts.comp Primrec.fst) hstep.to₂).of_eq fun _ => rfl
  have hany : PrimrecPred fun p : FinNFA × List Bool =>
      ∃ s ∈ FinNFA.evalList p.1.edges p.1.starts p.2, s ∈ p.1.accepts := by
    have hrel : PrimrecRel fun (s : ℕ) (p : FinNFA × List Bool) => s ∈ p.1.accepts :=
      primrecPred_mem_list Primrec.fst (haccepts.comp (Primrec.fst.comp Primrec.snd))
    exact (PrimrecRel.exists_mem_list hrel).comp heval Primrec.id
  exact hany.decide.of_eq fun p => by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, FinNFA.acceptsBool, List.any_eq_true, List.elem_iff]

/-- Primitive recursiveness of literal set-image equivalence `φ(L) = ξ(L)` on `L = b{0, 1}^*c`. -/
theorem primrecPred_imageEquivOn_langB01C :
    PrimrecPred fun p : FinSubstitution × FinSubstitution =>
      Substitution.ImageEquivOn p.1.toSubstitution p.2.toSubstitution langB01C := by
  have hnum : Primrec fun N : FinNFA => N.numStates :=
    Primrec.fst.comp Primrec.of_equiv
  have hN1 : Primrec fun p : FinSubstitution × FinSubstitution => subLangNFA p.1 :=
    primrec_subLangNFA.comp Primrec.fst
  have hN2 : Primrec fun p : FinSubstitution × FinSubstitution => subLangNFA p.2 :=
    primrec_subLangNFA.comp Primrec.snd
  have hbound : Primrec fun p : FinSubstitution × FinSubstitution =>
      2 ^ ((subLangNFA p.1).numStates + (subLangNFA p.2).numStates) :=
    primrec_two_pow.comp (Primrec.nat_add.comp (hnum.comp hN1) (hnum.comp hN2))
  have hwords : Primrec fun p : FinSubstitution × FinSubstitution =>
      allBoolWordsLt (2 ^ ((subLangNFA p.1).numStates + (subLangNFA p.2).numStates)) :=
    primrec_allBoolWordsLt.comp hbound
  have hrel : PrimrecRel fun (u : List Bool) (p : FinSubstitution × FinSubstitution) =>
      (subLangNFA p.1).acceptsBool u = (subLangNFA p.2).acceptsBool u :=
    Primrec.eq.comp
      (primrec_acceptsBool.comp ((hN1.comp Primrec.snd).pair Primrec.fst))
      (primrec_acceptsBool.comp ((hN2.comp Primrec.snd).pair Primrec.fst))
  refine ((PrimrecRel.forall_mem_list hrel).comp hwords Primrec.id).of_eq fun p => ?_
  rw [imageEquivOn_iff_bounded]
  simp only [mem_allBoolWordsLt_iff, id_eq]

/-- **Case-1 Source Discrepancy (Decidability of literal `φ(L) = ξ(L)` on `L = b{0, 1}^*c`)**:
Under the literal definition of equivalence in `main.tex:787-790` (`φ(L) = ξ(L)`), equivalence of
finite substitutions on `L = b{0, 1}^*c` is **decidable** (`ComputablePred`), even without the
`ε`-free assumption. -/
theorem computablePred_imageEquivOn_langB01C :
    ComputablePred fun p : FinSubstitution × FinSubstitution =>
      Substitution.ImageEquivOn p.1.toSubstitution p.2.toSubstitution langB01C :=
  primrecPred_imageEquivOn_langB01C.computablePred

/-- **Case-1 Source Discrepancy (Decidability of literal `φ(L) = ξ(L)` for `ε`-free finite
substitutions on `L = b{0, 1}^*c`)**: restricting to `ε`-free finite substitutions preserves
decidability of literal set-image equivalence `φ(L) = ξ(L)` (`main.tex:787-790`), demonstrating
that Theorem 4.1 (`main.tex:807-810`) requires the pointwise equivalence `∀ w ∈ L, φ(w) = ξ(w)`
actually established in `main.tex:854-1067`. -/
theorem computablePred_epsFree_imageEquivOn_langB01C :
    ComputablePred fun p : EpsFreeFinSubstitution × EpsFreeFinSubstitution =>
      Substitution.ImageEquivOn p.1.toSubstitution p.2.toSubstitution langB01C := by
  have hprim : PrimrecPred fun p : EpsFreeFinSubstitution × EpsFreeFinSubstitution =>
      Substitution.ImageEquivOn p.1.toSubstitution p.2.toSubstitution langB01C :=
    (primrecPred_imageEquivOn_langB01C.comp
      ((EpsFreeFinSubstitution.primrec_toFin.comp Primrec.fst).pair
        (EpsFreeFinSubstitution.primrec_toFin.comp Primrec.snd))).of_eq fun _ => by
          simp only [EpsFreeFinSubstitution.toSubstitution_eq]
  exact hprim.computablePred

end Papers.arxiv_2111_15420
