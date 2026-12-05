module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08003.StackTreeLevels

/-!
# Binary-Tree Sector Addresses and Corner Monotonicity for `StackTree`

This module defines the counterclockwise binary-tree sector address `sectorKeyAtNode x q`
(`Option (Fin 3 × List Bool)`) of every face `q` incident to an interior vertex `x` of a
`StackTree`, characterizes exact incidence and injectivity, and proves monotonicity of
`sectorBits` around polygon corners of Type-1 and Type-2 faces (`type1_sectorBits_mono`,
`type2_sectorBits_mono`).

## Main definitions

* `Papers.arxiv_2106_08003.bitsLt`, `sectorKeyLt`, `shiftSector`: strict lexicographic sector
  order on `Fin 3 × List Bool` and cyclic shift by `-shift : Fin 3`.
* `Papers.arxiv_2106_08003.sectorBits`, `sectorKeyAtNode`: binary-tree sector address of a
  descendant face `q` incident to a vertex.
* `Papers.arxiv_2106_08003.cycPos`, `tripleCycLo`, `tripleCycHi`: counterclockwise cyclic
  distance and interval endpoints of a triangle around a corner `u`.

## Main results

* `Papers.arxiv_2106_08003.sectorBits_isSome_iff_mem` and
  `Papers.arxiv_2106_08003.sectorKeyAtNode_isSome_iff_mem`: exact incidence characterization.
* `Papers.arxiv_2106_08003.sectorBits_injective` and
  `Papers.arxiv_2106_08003.sectorKeyAtNode_injective`: distinct incident faces have distinct
  sector addresses.
* `Papers.arxiv_2106_08003.type1_sectorBits_mono` and
  `Papers.arxiv_2106_08003.type2_sectorBits_mono`: corner monotonicity of `sectorBits`
  against `tripleCycLo`.
-/

public section

namespace Papers.arxiv_2106_08003

/-! ### 1. Sector Addresses and Lexicographic Order -/

section SectorDefs

/-- Strict lexicographic order on binary-tree sector addresses `List Bool` (`false < true`). -/
@[expose] def bitsLt : List Bool → List Bool → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | b₁ :: r₁, b₂ :: r₂ => (b₁ = false ∧ b₂ = true) ∨ (b₁ = b₂ ∧ bitsLt r₁ r₂)

/-- Strict cyclic sector order on `Fin 3 × List Bool`. -/
@[expose] def sectorKeyLt (k₁ k₂ : Fin 3 × List Bool) : Prop :=
  k₁.1.val < k₂.1.val ∨ (k₁.1 = k₂.1 ∧ bitsLt k₁.2 k₂.2)

/-- Cyclically shift a sector address `(s, bits)` by `-shift` (`Fin 3`). -/
@[expose] def shiftSector (shift : Fin 3) (k : Fin 3 × List Bool) : Fin 3 × List Bool :=
  (k.1 - shift, k.2)

theorem shiftSector_fst (shift : Fin 3) (k : Fin 3 × List Bool) :
    (shiftSector shift k).1 = k.1 - shift := rfl

theorem shiftSector_snd (shift : Fin 3) (k : Fin 3 × List Bool) :
    (shiftSector shift k).2 = k.2 := rfl

theorem shiftSector_mk (shift s : Fin 3) (bits : List Bool) :
    shiftSector shift (s, bits) = (s - shift, bits) := rfl

theorem shiftSector_injective (shift : Fin 3) : Function.Injective (shiftSector shift) := by
  rintro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ h
  simp only [shiftSector, Prod.mk.injEq] at h
  exact Prod.ext (sub_left_injective h.1) h.2

theorem bitsLt_irrefl : ∀ l : List Bool, ¬ bitsLt l l
  | [] => id
  | b :: r => by
    rintro (⟨h1, h2⟩ | ⟨_, h⟩)
    · rw [h1] at h2; cases h2
    · exact bitsLt_irrefl r h

theorem bitsLt_trans : ∀ {l₁ l₂ l₃ : List Bool}, bitsLt l₁ l₂ → bitsLt l₂ l₃ → bitsLt l₁ l₃
  | [], [], _, h, _ => h.elim
  | [], _ :: _, [], _, h => h.elim
  | [], _ :: _, _ :: _, _, _ => trivial
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | b₁ :: r₁, b₂ :: r₂, b₃ :: r₃, h12, h23 => by
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, hr12⟩ <;> rcases h23 with ⟨h2, rfl⟩ | ⟨rfl, hr23⟩
    · cases h2
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨h2, rfl⟩
    · exact Or.inr ⟨rfl, bitsLt_trans hr12 hr23⟩

theorem bitsLt_trichotomy : ∀ l₁ l₂ : List Bool, bitsLt l₁ l₂ ∨ l₁ = l₂ ∨ bitsLt l₂ l₁
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl trivial
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | b₁ :: r₁, b₂ :: r₂ => by
    cases b₁ <;> cases b₂
    · rcases bitsLt_trichotomy r₁ r₂ with h | rfl | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases bitsLt_trichotomy r₁ r₂ with h | rfl | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))

theorem sectorKeyLt_irrefl (k : Fin 3 × List Bool) : ¬ sectorKeyLt k k := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact bitsLt_irrefl _ h

theorem sectorKeyLt_trans {k₁ k₂ k₃ : Fin 3 × List Bool}
    (h12 : sectorKeyLt k₁ k₂) (h23 : sectorKeyLt k₂ k₃) : sectorKeyLt k₁ k₃ := by
  rcases h12 with h1 | ⟨e1, h1⟩ <;> rcases h23 with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, bitsLt_trans h1 h2⟩

theorem sectorKeyLt_trichotomy (k₁ k₂ : Fin 3 × List Bool) :
    sectorKeyLt k₁ k₂ ∨ k₁ = k₂ ∨ sectorKeyLt k₂ k₁ := by
  rcases lt_trichotomy k₁.1.val k₂.1.val with h | h | h
  · exact Or.inl (Or.inl h)
  · have heq : k₁.1 = k₂.1 := Fin.ext h
    rcases bitsLt_trichotomy k₁.2 k₂.2 with hb | hb | hb
    · exact Or.inl (Or.inr ⟨heq, hb⟩)
    · exact Or.inr (Or.inl (Prod.ext heq hb))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hb⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Binary-tree bit path of a face `q` inside a face where our target vertex sits in `slot : Fin 3`
(counterclockwise order `(0, 1, 2)`): `go s` keeps slot `0` with bit `false`; `go (s - 1)` moves to
slot `1` with bit `true`; `go (s + 1)` exits the star of the vertex (`none`). -/
@[expose] def sectorBits : Fin 3 → {t : StackTree} → FacePos t → Option (List Bool)
  | _, _, .here => some []
  | 0, .node _ _ _, .go0 q => (sectorBits 0 q).map (false :: ·)
  | 0, .node _ _ _, .go1 _ => none
  | 0, .node _ _ _, .go2 q => (sectorBits 1 q).map (true :: ·)
  | 1, .node _ _ _, .go0 q => (sectorBits 1 q).map (true :: ·)
  | 1, .node _ _ _, .go1 q => (sectorBits 0 q).map (false :: ·)
  | 1, .node _ _ _, .go2 _ => none
  | 2, .node _ _ _, .go0 _ => none
  | 2, .node _ _ _, .go1 q => (sectorBits 1 q).map (true :: ·)
  | 2, .node _ _ _, .go2 q => (sectorBits 0 q).map (false :: ·)

theorem sectorBits_here (s : Fin 3) {t : StackTree} :
    sectorBits s (.here : FacePos t) = some [] := rfl

theorem sectorBits_zero_go0 {t0 t1 t2 : StackTree} (q : FacePos t0) :
    sectorBits 0 (.go0 q : FacePos (.node t0 t1 t2)) = (sectorBits 0 q).map (false :: ·) := rfl

theorem sectorBits_zero_go1 {t0 t1 t2 : StackTree} (q : FacePos t1) :
    sectorBits 0 (.go1 q : FacePos (.node t0 t1 t2)) = none := rfl

theorem sectorBits_zero_go2 {t0 t1 t2 : StackTree} (q : FacePos t2) :
    sectorBits 0 (.go2 q : FacePos (.node t0 t1 t2)) = (sectorBits 1 q).map (true :: ·) := rfl

theorem sectorBits_one_go0 {t0 t1 t2 : StackTree} (q : FacePos t0) :
    sectorBits 1 (.go0 q : FacePos (.node t0 t1 t2)) = (sectorBits 1 q).map (true :: ·) := rfl

theorem sectorBits_one_go1 {t0 t1 t2 : StackTree} (q : FacePos t1) :
    sectorBits 1 (.go1 q : FacePos (.node t0 t1 t2)) = (sectorBits 0 q).map (false :: ·) := rfl

theorem sectorBits_one_go2 {t0 t1 t2 : StackTree} (q : FacePos t2) :
    sectorBits 1 (.go2 q : FacePos (.node t0 t1 t2)) = none := rfl

theorem sectorBits_two_go0 {t0 t1 t2 : StackTree} (q : FacePos t0) :
    sectorBits 2 (.go0 q : FacePos (.node t0 t1 t2)) = none := rfl

theorem sectorBits_two_go1 {t0 t1 t2 : StackTree} (q : FacePos t1) :
    sectorBits 2 (.go1 q : FacePos (.node t0 t1 t2)) = (sectorBits 1 q).map (true :: ·) := rfl

theorem sectorBits_two_go2 {t0 t1 t2 : StackTree} (q : FacePos t2) :
    sectorBits 2 (.go2 q : FacePos (.node t0 t1 t2)) = (sectorBits 0 q).map (false :: ·) := rfl

/-- Counterclockwise sector address `Fin 3 × List Bool` of a face `q` strictly inside the subtree
where an interior vertex `x` is created (if `q` contains `x` on its boundary). -/
@[expose] def sectorKeyAtNode : {t : StackTree} → (x : StackNode t) → (q : FacePos t) →
    Option (Fin 3 × List Bool)
  | .node _ _ _, .root, .here => none
  | .node _ _ _, .root, .go0 q => (sectorBits 2 q).map (0, ·)
  | .node _ _ _, .root, .go1 q => (sectorBits 2 q).map (1, ·)
  | .node _ _ _, .root, .go2 q => (sectorBits 2 q).map (2, ·)
  | .node _ _ _, .child0 x, .go0 q => sectorKeyAtNode x q
  | .node _ _ _, .child1 x, .go1 q => sectorKeyAtNode x q
  | .node _ _ _, .child2 x, .go2 q => sectorKeyAtNode x q
  | .node _ _ _, .child0 _, .here => none
  | .node _ _ _, .child0 _, .go1 _ => none
  | .node _ _ _, .child0 _, .go2 _ => none
  | .node _ _ _, .child1 _, .here => none
  | .node _ _ _, .child1 _, .go0 _ => none
  | .node _ _ _, .child1 _, .go2 _ => none
  | .node _ _ _, .child2 _, .here => none
  | .node _ _ _, .child2 _, .go0 _ => none
  | .node _ _ _, .child2 _, .go1 _ => none

theorem sectorKeyAtNode_root_here {t0 t1 t2 : StackTree} :
    sectorKeyAtNode (.root : StackNode (.node t0 t1 t2)) .here = none := rfl

theorem sectorKeyAtNode_root_go0 {t0 t1 t2 : StackTree} (q : FacePos t0) :
    sectorKeyAtNode (.root : StackNode (.node t0 t1 t2)) (.go0 q) =
      (sectorBits 2 q).map (0, ·) := rfl

theorem sectorKeyAtNode_root_go1 {t0 t1 t2 : StackTree} (q : FacePos t1) :
    sectorKeyAtNode (.root : StackNode (.node t0 t1 t2)) (.go1 q) =
      (sectorBits 2 q).map (1, ·) := rfl

theorem sectorKeyAtNode_root_go2 {t0 t1 t2 : StackTree} (q : FacePos t2) :
    sectorKeyAtNode (.root : StackNode (.node t0 t1 t2)) (.go2 q) =
      (sectorBits 2 q).map (2, ·) := rfl

theorem sectorKeyAtNode_child0_here {t0 t1 t2 : StackTree} (x : StackNode t0) :
    sectorKeyAtNode (.child0 x : StackNode (.node t0 t1 t2)) .here = none := rfl

theorem sectorKeyAtNode_child0_go0 {t0 t1 t2 : StackTree} (x : StackNode t0) (q : FacePos t0) :
    sectorKeyAtNode (.child0 x : StackNode (.node t0 t1 t2)) (.go0 q) = sectorKeyAtNode x q := rfl

theorem sectorKeyAtNode_child0_go1 {t0 t1 t2 : StackTree} (x : StackNode t0) (q : FacePos t1) :
    sectorKeyAtNode (.child0 x : StackNode (.node t0 t1 t2)) (.go1 q) = none := rfl

theorem sectorKeyAtNode_child0_go2 {t0 t1 t2 : StackTree} (x : StackNode t0) (q : FacePos t2) :
    sectorKeyAtNode (.child0 x : StackNode (.node t0 t1 t2)) (.go2 q) = none := rfl

theorem sectorKeyAtNode_child1_here {t0 t1 t2 : StackTree} (x : StackNode t1) :
    sectorKeyAtNode (.child1 x : StackNode (.node t0 t1 t2)) .here = none := rfl

theorem sectorKeyAtNode_child1_go0 {t0 t1 t2 : StackTree} (x : StackNode t1) (q : FacePos t0) :
    sectorKeyAtNode (.child1 x : StackNode (.node t0 t1 t2)) (.go0 q) = none := rfl

theorem sectorKeyAtNode_child1_go1 {t0 t1 t2 : StackTree} (x : StackNode t1) (q : FacePos t1) :
    sectorKeyAtNode (.child1 x : StackNode (.node t0 t1 t2)) (.go1 q) = sectorKeyAtNode x q := rfl

theorem sectorKeyAtNode_child1_go2 {t0 t1 t2 : StackTree} (x : StackNode t1) (q : FacePos t2) :
    sectorKeyAtNode (.child1 x : StackNode (.node t0 t1 t2)) (.go2 q) = none := rfl

theorem sectorKeyAtNode_child2_here {t0 t1 t2 : StackTree} (x : StackNode t2) :
    sectorKeyAtNode (.child2 x : StackNode (.node t0 t1 t2)) .here = none := rfl

theorem sectorKeyAtNode_child2_go0 {t0 t1 t2 : StackTree} (x : StackNode t2) (q : FacePos t0) :
    sectorKeyAtNode (.child2 x : StackNode (.node t0 t1 t2)) (.go0 q) = none := rfl

theorem sectorKeyAtNode_child2_go1 {t0 t1 t2 : StackTree} (x : StackNode t2) (q : FacePos t1) :
    sectorKeyAtNode (.child2 x : StackNode (.node t0 t1 t2)) (.go1 q) = none := rfl

theorem sectorKeyAtNode_child2_go2 {t0 t1 t2 : StackTree} (x : StackNode t2) (q : FacePos t2) :
    sectorKeyAtNode (.child2 x : StackNode (.node t0 t1 t2)) (.go2 q) = sectorKeyAtNode x q := rfl

private lemma not_memTriple_faceVertsAt {V : Type*} :
    ∀ {r : StackTree} (e1 : StackNode r → V) (p1 q1 r1 z : V),
      z ≠ p1 → z ≠ q1 → z ≠ r1 → (∀ k, z ≠ e1 k) →
      ∀ f : FacePos r, ¬ memTriple z (faceVertsAt e1 p1 q1 r1 f)
  | .leaf, _, _, _, _, _, h1, h2, h3, _, .here => by
    rintro (h | h | h) <;> [exact h1 h; exact h2 h; exact h3 h]
  | .node _ _ _, _, _, _, _, _, h1, h2, h3, _, .here => by
    rintro (h | h | h) <;> [exact h1 h; exact h2 h; exact h3 h]
  | .node _ _ _, _, _, _, _, _, h1, h2, _, he, .go0 f' =>
    not_memTriple_faceVertsAt _ _ _ _ _ h1 h2 (he .root) (fun k ↦ he (.child0 k)) f'
  | .node _ _ _, _, _, _, _, _, _, h2, h3, he, .go1 f' =>
    not_memTriple_faceVertsAt _ _ _ _ _ h2 h3 (he .root) (fun k ↦ he (.child1 k)) f'
  | .node _ _ _, _, _, _, _, _, h1, _, h3, he, .go2 f' =>
    not_memTriple_faceVertsAt _ _ _ _ _ h3 h1 (he .root) (fun k ↦ he (.child2 k)) f'

/-- `sectorBits s q` is `some _` iff the vertex in slot `s` of `(a, b, c)` lies on the boundary of
face `q`. -/
theorem sectorBits_isSome_iff_mem {V : Type*} (s : Fin 3) :
    ∀ {t : StackTree} (embed : StackNode t → V) (a b c : V),
      Function.Injective embed →
      a ≠ b → b ≠ c → c ≠ a →
      (∀ k : StackNode t, embed k ≠ a ∧ embed k ≠ b ∧ embed k ≠ c) →
      ∀ (q : FacePos t),
      let u := match s with | 0 => a | 1 => b | 2 => c
      (sectorBits s q).isSome ↔ memTriple u (faceVertsAt embed a b c q) := by
  intro t
  induction t generalizing s with
  | leaf =>
    intro embed a b c _ _ _ _ _ q; cases q
    fin_cases s <;> simp [sectorBits, faceVertsAt_here, memTriple_mk]
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro embed a b c hinj hab hbc hca hne q
    have h0_inj : Function.Injective (embed ∘ @StackNode.child0 t0 t1 t2) :=
      hinj.comp fun _ _ h ↦ by cases h; rfl
    have h1_inj : Function.Injective (embed ∘ @StackNode.child1 t0 t1 t2) :=
      hinj.comp fun _ _ h ↦ by cases h; rfl
    have h2_inj : Function.Injective (embed ∘ @StackNode.child2 t0 t1 t2) :=
      hinj.comp fun _ _ h ↦ by cases h; rfl
    have h0_ne : ∀ k : StackNode t0, embed (.child0 k) ≠ a ∧ embed (.child0 k) ≠ b ∧
        embed (.child0 k) ≠ embed .root := fun k ↦
      ⟨(hne (.child0 k)).1, (hne (.child0 k)).2.1, hinj.ne (by simp)⟩
    have h1_ne : ∀ k : StackNode t1, embed (.child1 k) ≠ b ∧ embed (.child1 k) ≠ c ∧
        embed (.child1 k) ≠ embed .root := fun k ↦
      ⟨(hne (.child1 k)).2.1, (hne (.child1 k)).2.2, hinj.ne (by simp)⟩
    have h2_ne : ∀ k : StackNode t2, embed (.child2 k) ≠ c ∧ embed (.child2 k) ≠ a ∧
        embed (.child2 k) ≠ embed .root := fun k ↦
      ⟨(hne (.child2 k)).2.2, (hne (.child2 k)).1, hinj.ne (by simp)⟩
    have hra : a ≠ embed .root := (hne .root).1.symm
    have hrb : b ≠ embed .root := (hne .root).2.1.symm
    have hrc : c ≠ embed .root := (hne .root).2.2.symm
    cases q with
    | here => fin_cases s <;> simp [sectorBits, faceVertsAt_here, memTriple_mk]
    | go0 q0 =>
      fin_cases s
      · simpa [sectorBits, faceVertsAt_go0] using ih0 0 (embed ∘ .child0) a b (embed .root) h0_inj
          hab hrb hra.symm h0_ne q0
      · simpa [sectorBits, faceVertsAt_go0] using ih0 1 (embed ∘ .child0) a b (embed .root) h0_inj
          hab hrb hra.symm h0_ne q0
      · simp only [sectorBits, Option.isSome_none, Bool.false_eq_true, faceVertsAt_go0, false_iff]
        exact not_memTriple_faceVertsAt (embed ∘ .child0) a b (embed .root) c hca hbc.symm hrc
          (fun k ↦ (hne (.child0 k)).2.2.symm) q0
    | go1 q1 =>
      fin_cases s
      · simp only [sectorBits, Option.isSome_none, Bool.false_eq_true, faceVertsAt_go1, false_iff]
        exact not_memTriple_faceVertsAt (embed ∘ .child1) b c (embed .root) a hab hca.symm hra
          (fun k ↦ (hne (.child1 k)).1.symm) q1
      · simpa [sectorBits, faceVertsAt_go1] using ih1 0 (embed ∘ .child1) b c (embed .root) h1_inj
          hbc hrc hrb.symm h1_ne q1
      · simpa [sectorBits, faceVertsAt_go1] using ih1 1 (embed ∘ .child1) b c (embed .root) h1_inj
          hbc hrc hrb.symm h1_ne q1
    | go2 q2 =>
      fin_cases s
      · simpa [sectorBits, faceVertsAt_go2] using ih2 1 (embed ∘ .child2) c a (embed .root) h2_inj
          hca hra hrc.symm h2_ne q2
      · simp only [sectorBits, Option.isSome_none, Bool.false_eq_true, faceVertsAt_go2, false_iff]
        exact not_memTriple_faceVertsAt (embed ∘ .child2) c a (embed .root) b hbc hab.symm hrb
          (fun k ↦ (hne (.child2 k)).2.1.symm) q2
      · simpa [sectorBits, faceVertsAt_go2] using ih2 0 (embed ∘ .child2) c a (embed .root) h2_inj
          hca hra hrc.symm h2_ne q2

/-- `sectorKeyAtNode x q` is `some _` iff `embed x` lies on the boundary of face `q`. -/
theorem sectorKeyAtNode_isSome_iff_mem {V : Type*} :
    ∀ {t : StackTree} (embed : StackNode t → V) (a b c : V),
      Function.Injective embed →
      a ≠ b → b ≠ c → c ≠ a →
      (∀ k : StackNode t, embed k ≠ a ∧ embed k ≠ b ∧ embed k ≠ c) →
      ∀ (x : StackNode t) (q : FacePos t),
      (sectorKeyAtNode x q).isSome ↔ memTriple (embed x) (faceVertsAt embed a b c q) := by
  intro t
  induction t with
  | leaf => intro _ _ _ _ _ _ _ _ _ x; exact nomatch x
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro embed a b c hinj hab hbc hca hne x q
    have h0_inj : Function.Injective (embed ∘ @StackNode.child0 t0 t1 t2) :=
      hinj.comp fun _ _ h ↦ by cases h; rfl
    have h1_inj : Function.Injective (embed ∘ @StackNode.child1 t0 t1 t2) :=
      hinj.comp fun _ _ h ↦ by cases h; rfl
    have h2_inj : Function.Injective (embed ∘ @StackNode.child2 t0 t1 t2) :=
      hinj.comp fun _ _ h ↦ by cases h; rfl
    have h0_ne : ∀ k : StackNode t0, embed (.child0 k) ≠ a ∧ embed (.child0 k) ≠ b ∧
        embed (.child0 k) ≠ embed .root := fun k ↦
      ⟨(hne (.child0 k)).1, (hne (.child0 k)).2.1, hinj.ne (by simp)⟩
    have h1_ne : ∀ k : StackNode t1, embed (.child1 k) ≠ b ∧ embed (.child1 k) ≠ c ∧
        embed (.child1 k) ≠ embed .root := fun k ↦
      ⟨(hne (.child1 k)).2.1, (hne (.child1 k)).2.2, hinj.ne (by simp)⟩
    have h2_ne : ∀ k : StackNode t2, embed (.child2 k) ≠ c ∧ embed (.child2 k) ≠ a ∧
        embed (.child2 k) ≠ embed .root := fun k ↦
      ⟨(hne (.child2 k)).2.2, (hne (.child2 k)).1, hinj.ne (by simp)⟩
    have hra : a ≠ embed .root := (hne .root).1.symm
    have hrb : b ≠ embed .root := (hne .root).2.1.symm
    have hrc : c ≠ embed .root := (hne .root).2.2.symm
    cases x with
    | root =>
      cases q with
      | here =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_here,
          memTriple_mk, false_iff, not_or]
        exact hne .root
      | go0 q0 =>
        simpa [sectorKeyAtNode, faceVertsAt_go0] using
          sectorBits_isSome_iff_mem 2 (embed ∘ .child0) a b (embed .root) h0_inj hab hrb hra.symm
            h0_ne q0
      | go1 q1 =>
        simpa [sectorKeyAtNode, faceVertsAt_go1] using
          sectorBits_isSome_iff_mem 2 (embed ∘ .child1) b c (embed .root) h1_inj hbc hrc hrb.symm
            h1_ne q1
      | go2 q2 =>
        simpa [sectorKeyAtNode, faceVertsAt_go2] using
          sectorBits_isSome_iff_mem 2 (embed ∘ .child2) c a (embed .root) h2_inj hca hra hrc.symm
            h2_ne q2
    | child0 x0 =>
      cases q with
      | here =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_here,
          memTriple_mk, false_iff, not_or]
        exact hne (.child0 x0)
      | go0 q0 =>
        exact ih0 (embed ∘ .child0) a b (embed .root) h0_inj hab hrb hra.symm h0_ne x0 q0
      | go1 q1 =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_go1,
          false_iff]
        exact not_memTriple_faceVertsAt (embed ∘ .child1) b c (embed .root) (embed (.child0 x0))
          (hne _).2.1 (hne _).2.2 (hinj.ne (by simp)) (fun _ ↦ hinj.ne (by simp)) q1
      | go2 q2 =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_go2,
          false_iff]
        exact not_memTriple_faceVertsAt (embed ∘ .child2) c a (embed .root) (embed (.child0 x0))
          (hne _).2.2 (hne _).1 (hinj.ne (by simp)) (fun _ ↦ hinj.ne (by simp)) q2
    | child1 x1 =>
      cases q with
      | here =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_here,
          memTriple_mk, false_iff, not_or]
        exact hne (.child1 x1)
      | go0 q0 =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_go0,
          false_iff]
        exact not_memTriple_faceVertsAt (embed ∘ .child0) a b (embed .root) (embed (.child1 x1))
          (hne _).1 (hne _).2.1 (hinj.ne (by simp)) (fun _ ↦ hinj.ne (by simp)) q0
      | go1 q1 =>
        exact ih1 (embed ∘ .child1) b c (embed .root) h1_inj hbc hrc hrb.symm h1_ne x1 q1
      | go2 q2 =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_go2,
          false_iff]
        exact not_memTriple_faceVertsAt (embed ∘ .child2) c a (embed .root) (embed (.child1 x1))
          (hne _).2.2 (hne _).1 (hinj.ne (by simp)) (fun _ ↦ hinj.ne (by simp)) q2
    | child2 x2 =>
      cases q with
      | here =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_here,
          memTriple_mk, false_iff, not_or]
        exact hne (.child2 x2)
      | go0 q0 =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_go0,
          false_iff]
        exact not_memTriple_faceVertsAt (embed ∘ .child0) a b (embed .root) (embed (.child2 x2))
          (hne _).1 (hne _).2.1 (hinj.ne (by simp)) (fun _ ↦ hinj.ne (by simp)) q0
      | go1 q1 =>
        simp only [sectorKeyAtNode, Option.isSome_none, Bool.false_eq_true, faceVertsAt_go1,
          false_iff]
        exact not_memTriple_faceVertsAt (embed ∘ .child1) b c (embed .root) (embed (.child2 x2))
          (hne _).2.1 (hne _).2.2 (hinj.ne (by simp)) (fun _ ↦ hinj.ne (by simp)) q1
      | go2 q2 =>
        exact ih2 (embed ∘ .child2) c a (embed .root) h2_inj hca hra hrc.symm h2_ne x2 q2

/-- Injectivity of `sectorBits` on any two faces: if `sectorBits s q₁ = some b` and
`sectorBits s q₂ = some b`, then `q₁ = q₂`. -/
theorem sectorBits_injective : ∀ {t : StackTree} (s : Fin 3) {q₁ q₂ : FacePos t} {b : List Bool},
    sectorBits s q₁ = some b → sectorBits s q₂ = some b → q₁ = q₂
  | .leaf, _, .here, .here, _, _, _ => rfl
  | .node _ _ _, _, .here, .here, _, _, _ => rfl
  | .node _ _ _, 0, .here, .go0 _, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h1; subst h1; simp [sectorBits] at h2
  | .node _ _ _, 0, .here, .go1 _, _, _, h2 => by simp [sectorBits] at h2
  | .node _ _ _, 0, .here, .go2 _, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h1; subst h1; simp [sectorBits] at h2
  | .node _ _ _, 0, .go0 _, .here, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h2; subst h2; simp [sectorBits] at h1
  | .node _ _ _, 0, .go1 _, .here, _, h1, _ => by simp [sectorBits] at h1
  | .node _ _ _, 0, .go2 _, .here, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h2; subst h2; simp [sectorBits] at h1
  | .node _ _ _, 0, .go0 q₁, .go0 q₂, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨r₁, hr₁, rfl⟩; rcases h2 with ⟨r₂, hr₂, heq⟩
    cases heq; exact congrArg FacePos.go0 (sectorBits_injective 0 hr₁ hr₂)
  | .node _ _ _, 0, .go0 _, .go1 _, _, _, h2 => by simp [sectorBits] at h2
  | .node _ _ _, 0, .go0 _, .go2 _, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, 0, .go1 _, _, _, h1, _ => by simp [sectorBits] at h1
  | .node _ _ _, 0, .go2 _, .go0 _, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, 0, .go2 _, .go1 _, _, _, h2 => by simp [sectorBits] at h2
  | .node _ _ _, 0, .go2 q₁, .go2 q₂, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨r₁, hr₁, rfl⟩; rcases h2 with ⟨r₂, hr₂, heq⟩
    cases heq; exact congrArg FacePos.go2 (sectorBits_injective 1 hr₁ hr₂)
  | .node _ _ _, 1, .here, .go0 _, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h1; subst h1; simp [sectorBits] at h2
  | .node _ _ _, 1, .here, .go1 _, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h1; subst h1; simp [sectorBits] at h2
  | .node _ _ _, 1, .here, .go2 _, _, _, h2 => by simp [sectorBits] at h2
  | .node _ _ _, 1, .go0 _, .here, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h2; subst h2; simp [sectorBits] at h1
  | .node _ _ _, 1, .go1 _, .here, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h2; subst h2; simp [sectorBits] at h1
  | .node _ _ _, 1, .go2 _, .here, _, h1, _ => by simp [sectorBits] at h1
  | .node _ _ _, 1, .go0 q₁, .go0 q₂, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨r₁, hr₁, rfl⟩; rcases h2 with ⟨r₂, hr₂, heq⟩
    cases heq; exact congrArg FacePos.go0 (sectorBits_injective 1 hr₁ hr₂)
  | .node _ _ _, 1, .go0 _, .go1 _, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, 1, .go0 _, .go2 _, _, _, h2 => by simp [sectorBits] at h2
  | .node _ _ _, 1, .go1 _, .go0 _, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, 1, .go1 q₁, .go1 q₂, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨r₁, hr₁, rfl⟩; rcases h2 with ⟨r₂, hr₂, heq⟩
    cases heq; exact congrArg FacePos.go1 (sectorBits_injective 0 hr₁ hr₂)
  | .node _ _ _, 1, .go1 _, .go2 _, _, _, h2 => by simp [sectorBits] at h2
  | .node _ _ _, 1, .go2 _, _, _, h1, _ => by simp [sectorBits] at h1
  | .node _ _ _, 2, .here, .go0 _, _, _, h2 => by simp [sectorBits] at h2
  | .node _ _ _, 2, .here, .go1 _, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h1; subst h1; simp [sectorBits] at h2
  | .node _ _ _, 2, .here, .go2 _, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h1; subst h1; simp [sectorBits] at h2
  | .node _ _ _, 2, .go0 _, _, _, h1, _ => by simp [sectorBits] at h1
  | .node _ _ _, 2, .go1 _, .here, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h2; subst h2; simp [sectorBits] at h1
  | .node _ _ _, 2, .go2 _, .here, _, h1, h2 => by
    simp only [sectorBits, Option.some.injEq] at h2; subst h2; simp [sectorBits] at h1
  | .node _ _ _, 2, .go1 _, .go0 _, _, _, h2 => by simp [sectorBits] at h2
  | .node _ _ _, 2, .go1 q₁, .go1 q₂, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨r₁, hr₁, rfl⟩; rcases h2 with ⟨r₂, hr₂, heq⟩
    cases heq; exact congrArg FacePos.go1 (sectorBits_injective 1 hr₁ hr₂)
  | .node _ _ _, 2, .go1 _, .go2 _, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, 2, .go2 _, .go0 _, _, _, h2 => by simp [sectorBits] at h2
  | .node _ _ _, 2, .go2 _, .go1 _, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, 2, .go2 q₁, .go2 q₂, _, h1, h2 => by
    simp only [sectorBits, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨r₁, hr₁, rfl⟩; rcases h2 with ⟨r₂, hr₂, heq⟩
    cases heq; exact congrArg FacePos.go2 (sectorBits_injective 0 hr₁ hr₂)

/-- Injectivity of `sectorKeyAtNode x` on `FacePos t`. -/
theorem sectorKeyAtNode_injective :
    ∀ {t : StackTree} (x : StackNode t) {q₁ q₂ : FacePos t} {k : Fin 3 × List Bool},
      sectorKeyAtNode x q₁ = some k → sectorKeyAtNode x q₂ = some k → q₁ = q₂
  | .node _ _ _, .root, .here, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .root, _, .here, _, _, h2 => by simp [sectorKeyAtNode] at h2
  | .node _ _ _, .root, .go0 q₁, .go0 q₂, _, h1, h2 => by
    simp only [sectorKeyAtNode, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨b₁, hb₁, rfl⟩; rcases h2 with ⟨b₂, hb₂, heq⟩
    cases heq; exact congrArg FacePos.go0 (sectorBits_injective 2 hb₁ hb₂)
  | .node _ _ _, .root, .go1 q₁, .go1 q₂, _, h1, h2 => by
    simp only [sectorKeyAtNode, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨b₁, hb₁, rfl⟩; rcases h2 with ⟨b₂, hb₂, heq⟩
    cases heq; exact congrArg FacePos.go1 (sectorBits_injective 2 hb₁ hb₂)
  | .node _ _ _, .root, .go2 q₁, .go2 q₂, _, h1, h2 => by
    simp only [sectorKeyAtNode, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨b₁, hb₁, rfl⟩; rcases h2 with ⟨b₂, hb₂, heq⟩
    cases heq; exact congrArg FacePos.go2 (sectorBits_injective 2 hb₁ hb₂)
  | .node _ _ _, .root, .go0 _, .go1 _, _, h1, h2 => by
    simp only [sectorKeyAtNode, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, .root, .go0 _, .go2 _, _, h1, h2 => by
    simp only [sectorKeyAtNode, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, .root, .go1 _, .go0 _, _, h1, h2 => by
    simp only [sectorKeyAtNode, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, .root, .go1 _, .go2 _, _, h1, h2 => by
    simp only [sectorKeyAtNode, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, .root, .go2 _, .go0 _, _, h1, h2 => by
    simp only [sectorKeyAtNode, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, .root, .go2 _, .go1 _, _, h1, h2 => by
    simp only [sectorKeyAtNode, Option.map_eq_some_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; cases heq
  | .node _ _ _, .child0 x, .go0 q₁, .go0 q₂, _, h1, h2 =>
    congrArg FacePos.go0 (sectorKeyAtNode_injective x h1 h2)
  | .node _ _ _, .child1 x, .go1 q₁, .go1 q₂, _, h1, h2 =>
    congrArg FacePos.go1 (sectorKeyAtNode_injective x h1 h2)
  | .node _ _ _, .child2 x, .go2 q₁, .go2 q₂, _, h1, h2 =>
    congrArg FacePos.go2 (sectorKeyAtNode_injective x h1 h2)
  | .node _ _ _, .child0 _, .here, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .child0 _, .go1 _, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .child0 _, .go2 _, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .child0 _, .go0 _, .here, _, _, h2 => by simp [sectorKeyAtNode] at h2
  | .node _ _ _, .child0 _, .go0 _, .go1 _, _, _, h2 => by simp [sectorKeyAtNode] at h2
  | .node _ _ _, .child0 _, .go0 _, .go2 _, _, _, h2 => by simp [sectorKeyAtNode] at h2
  | .node _ _ _, .child1 _, .here, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .child1 _, .go0 _, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .child1 _, .go2 _, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .child1 _, .go1 _, .here, _, _, h2 => by simp [sectorKeyAtNode] at h2
  | .node _ _ _, .child1 _, .go1 _, .go0 _, _, _, h2 => by simp [sectorKeyAtNode] at h2
  | .node _ _ _, .child1 _, .go1 _, .go2 _, _, _, h2 => by simp [sectorKeyAtNode] at h2
  | .node _ _ _, .child2 _, .here, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .child2 _, .go0 _, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .child2 _, .go1 _, _, _, h1, _ => by simp [sectorKeyAtNode] at h1
  | .node _ _ _, .child2 _, .go2 _, .here, _, _, h2 => by simp [sectorKeyAtNode] at h2
  | .node _ _ _, .child2 _, .go2 _, .go0 _, _, _, h2 => by simp [sectorKeyAtNode] at h2
  | .node _ _ _, .child2 _, .go2 _, .go1 _, _, _, h2 => by simp [sectorKeyAtNode] at h2

end SectorDefs

/-! ### 2. Agreement Between Shifted `sectorKeyAtNode` and Counterclockwise Polygon Distance -/

section SectorCycAgreement

/-- Counterclockwise cyclic distance from `uIdx` to `k` on a polygon of size `m`. -/
@[expose] def cycPos (m uIdx k : ℕ) : ℕ :=
  if uIdx ≤ k then k - uIdx else m + k - uIdx

theorem cycPos_of_le {m uIdx k : ℕ} (h : uIdx ≤ k) : cycPos m uIdx k = k - uIdx := by
  simp [cycPos, h]

theorem cycPos_of_gt {m uIdx k : ℕ} (h : k < uIdx) : cycPos m uIdx k = m + k - uIdx := by
  simp [cycPos, Nat.not_le.mpr h]

/-- Given a valuation `pos : V → ℕ` assigning each polygon vertex its cyclic distance from `u`
(with `pos u = 0` and `0 < pos w < m` for `w ≠ u`), the minimum cyclic distance of the two
vertices of a triangle triple `tr` distinct from `u`. -/
@[expose] def tripleCycLo {V : Type*} [DecidableEq V] (pos : V → ℕ) (u : V) (tr : V × V × V) : ℕ :=
  if tr.1 = u then min (pos tr.2.1) (pos tr.2.2)
  else if tr.2.1 = u then min (pos tr.1) (pos tr.2.2)
  else min (pos tr.1) (pos tr.2.1)

theorem tripleCycLo_of_fst {V : Type*} [DecidableEq V] (pos : V → ℕ) (u : V) (tr : V × V × V)
    (h : tr.1 = u) : tripleCycLo pos u tr = min (pos tr.2.1) (pos tr.2.2) := by
  simp [tripleCycLo, h]

theorem tripleCycLo_of_snd {V : Type*} [DecidableEq V] (pos : V → ℕ) (u : V) (tr : V × V × V)
    (h1 : tr.1 ≠ u) (h2 : tr.2.1 = u) : tripleCycLo pos u tr = min (pos tr.1) (pos tr.2.2) := by
  simp [tripleCycLo, h1, h2]

theorem tripleCycLo_of_thd {V : Type*} [DecidableEq V] (pos : V → ℕ) (u : V) (tr : V × V × V)
    (h1 : tr.1 ≠ u) (h2 : tr.2.1 ≠ u) : tripleCycLo pos u tr = min (pos tr.1) (pos tr.2.1) := by
  simp [tripleCycLo, h1, h2]

/-- Maximum cyclic distance of the two vertices of `tr` distinct from `u`. -/
@[expose] def tripleCycHi {V : Type*} [DecidableEq V] (pos : V → ℕ) (u : V) (tr : V × V × V) : ℕ :=
  if tr.1 = u then max (pos tr.2.1) (pos tr.2.2)
  else if tr.2.1 = u then max (pos tr.1) (pos tr.2.2)
  else max (pos tr.1) (pos tr.2.1)


/-- One-directional incidence: if `sectorBits s q = some b`, then the vertex in slot `s` belongs to
`faceVertsAt embed a b c q` (no distinctness assumptions required). -/
theorem memTriple_of_sectorBits_eq_some {V : Type*} :
    ∀ {t : StackTree} (s : Fin 3) (embed : StackNode t → V) (a b c : V)
      {q : FacePos t} {bits : List Bool},
      sectorBits s q = some bits →
      memTriple (match s with | 0 => a | 1 => b | 2 => c) (faceVertsAt embed a b c q)
  | .leaf, s, _, _, _, _, .here, _, _ => by
    fin_cases s <;> simp [faceVertsAt, memTriple]
  | .node _ _ _, s, _, _, _, _, .here, _, _ => by
    fin_cases s <;> simp [faceVertsAt, memTriple]
  | .node _ _ _, 0, embed, a, b, _, .go0 q, _, h => by
    simp only [sectorBits, Option.map_eq_some_iff] at h
    rcases h with ⟨r, hr, _⟩
    exact memTriple_of_sectorBits_eq_some 0 (embed ∘ .child0) a b (embed .root) hr
  | .node _ _ _, 0, _, _, _, _, .go1 _, _, h => by simp [sectorBits] at h
  | .node _ _ _, 0, embed, a, _, c, .go2 q, _, h => by
    simp only [sectorBits, Option.map_eq_some_iff] at h
    rcases h with ⟨r, hr, _⟩
    exact memTriple_of_sectorBits_eq_some 1 (embed ∘ .child2) c a (embed .root) hr
  | .node _ _ _, 1, embed, a, b, _, .go0 q, _, h => by
    simp only [sectorBits, Option.map_eq_some_iff] at h
    rcases h with ⟨r, hr, _⟩
    exact memTriple_of_sectorBits_eq_some 1 (embed ∘ .child0) a b (embed .root) hr
  | .node _ _ _, 1, embed, _, b, c, .go1 q, _, h => by
    simp only [sectorBits, Option.map_eq_some_iff] at h
    rcases h with ⟨r, hr, _⟩
    exact memTriple_of_sectorBits_eq_some 0 (embed ∘ .child1) b c (embed .root) hr
  | .node _ _ _, 1, _, _, _, _, .go2 _, _, h => by simp [sectorBits] at h
  | .node _ _ _, 2, _, _, _, _, .go0 _, _, h => by simp [sectorBits] at h
  | .node _ _ _, 2, embed, _, b, c, .go1 q, _, h => by
    simp only [sectorBits, Option.map_eq_some_iff] at h
    rcases h with ⟨r, hr, _⟩
    exact memTriple_of_sectorBits_eq_some 1 (embed ∘ .child1) b c (embed .root) hr
  | .node _ _ _, 2, embed, a, _, c, .go2 q, _, h => by
    simp only [sectorBits, Option.map_eq_some_iff] at h
    rcases h with ⟨r, hr, _⟩
    exact memTriple_of_sectorBits_eq_some 0 (embed ∘ .child2) c a (embed .root) hr

theorem tripleCycLo_lt_of_bound {V : Type*} [DecidableEq V] (pos : V → ℕ) (u : V)
    {tr : V × V × V} (hmem : memTriple u tr)
    (hne : tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1)
    {M : ℕ} (hbound : ∀ z₁ z₂ : V, z₁ ≠ z₂ → z₁ ≠ u → z₂ ≠ u →
      memTriple z₁ tr → memTriple z₂ tr → min (pos z₁) (pos z₂) < M) :
    tripleCycLo pos u tr < M := by
  rcases hmem with h1 | h2 | h3
  · simp only [tripleCycLo, h1.symm, ↓reduceIte]
    exact hbound tr.2.1 tr.2.2 hne.2.1 (h1 ▸ hne.1.symm) (h1 ▸ hne.2.2)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  · have h1n : tr.1 ≠ u := h2 ▸ hne.1
    simp only [tripleCycLo, h1n, h2.symm, ↓reduceIte]
    exact hbound tr.1 tr.2.2 hne.2.2.symm h1n (h2 ▸ hne.2.1.symm)
      (Or.inl rfl) (Or.inr (Or.inr rfl))
  · have h1n : tr.1 ≠ u := h3 ▸ hne.2.2.symm
    have h2n : tr.2.1 ≠ u := h3 ▸ hne.2.1
    simp only [tripleCycLo, h1n, h2n, ↓reduceIte]
    exact hbound tr.1 tr.2.1 hne.1 h1n h2n (Or.inl rfl) (Or.inr (Or.inl rfl))

theorem le_tripleCycLo_of_bound {V : Type*} [DecidableEq V] (pos : V → ℕ) (u : V)
    {tr : V × V × V} (hmem : memTriple u tr)
    (hne : tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1)
    {M : ℕ} (hbound : ∀ z : V, z ≠ u → memTriple z tr → M ≤ pos z) :
    M ≤ tripleCycLo pos u tr := by
  rcases hmem with h1 | h2 | h3
  · simp only [tripleCycLo, h1.symm, ↓reduceIte]
    exact le_min (hbound tr.2.1 (h1 ▸ hne.1.symm) (Or.inr (Or.inl rfl)))
      (hbound tr.2.2 (h1 ▸ hne.2.2) (Or.inr (Or.inr rfl)))
  · have h1n : tr.1 ≠ u := h2 ▸ hne.1
    simp only [tripleCycLo, h1n, h2.symm, ↓reduceIte]
    exact le_min (hbound tr.1 h1n (Or.inl rfl))
      (hbound tr.2.2 (h2 ▸ hne.2.1.symm) (Or.inr (Or.inr rfl)))
  · have h1n : tr.1 ≠ u := h3 ▸ hne.2.2.symm
    have h2n : tr.2.1 ≠ u := h3 ▸ hne.2.1
    simp only [tripleCycLo, h1n, h2n, ↓reduceIte]
    exact le_min (hbound tr.1 h1n (Or.inl rfl)) (hbound tr.2.1 h2n (Or.inr (Or.inl rfl)))

theorem map_idxOf_inj {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (L : List α) {a : α} :
    (L.map f).idxOf (f a) = L.idxOf a := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    by_cases h : hd = a
    · subst h; simp
    · simp [h, hf.ne h, ih]

/-- Core monotone interval theorem for `sectorBits` inside a Type-1 face `(x, vHi, vLo)` (`slot0 =
true`) or `(vLo, x, vHi)` (`slot0 = false`), when `u` is one of the two polygon corners `vLo` or
`vHi`. -/
theorem type1_sectorBits_mono {V : Type*} [DecidableEq V] (pos : V → ℕ) :
    ∀ (slot0 : Bool) (t : StackTree) (embed : StackNode t → V) (x vHi vLo : V),
      Function.Injective embed →
      (∀ w₁ ∈ type1Verts slot0 t, ∀ w₂ ∈ type1Verts slot0 t,
        (type1Verts slot0 t).idxOf w₁ < (type1Verts slot0 t).idxOf w₂ →
        pos (embed w₁) < pos (embed w₂)) →
      -- Case A: `u = vLo` (slot `2` if `slot0`, slot `0` if `¬slot0`), with `type1Verts < pos vHi`
      ((∀ w ∈ type1Verts slot0 t, pos (embed w) < pos vHi) →
       ∀ q₁ ∈ type1ChildFaces slot0 t, ∀ q₂ ∈ type1ChildFaces slot0 t,
       ∀ b₁ b₂ : List Bool,
         sectorBits (if slot0 then 2 else 0) q₁ = some b₁ →
         sectorBits (if slot0 then 2 else 0) q₂ = some b₂ →
         bitsLt b₁ b₂ →
         let tr₁ := if slot0 then faceVertsAt embed x vHi vLo q₁
           else faceVertsAt embed vLo x vHi q₁
         let tr₂ := if slot0 then faceVertsAt embed x vHi vLo q₂
           else faceVertsAt embed vLo x vHi q₂
         (vLo ≠ vHi ∧ ∀ w ∈ type1Verts slot0 t, embed w ≠ vLo ∧ embed w ≠ vHi) →
         (tr₁.1 ≠ tr₁.2.1 ∧ tr₁.2.1 ≠ tr₁.2.2 ∧ tr₁.2.2 ≠ tr₁.1) →
         (tr₂.1 ≠ tr₂.2.1 ∧ tr₂.2.1 ≠ tr₂.2.2 ∧ tr₂.2.2 ≠ tr₂.1) →
         tripleCycLo pos vLo tr₁ < tripleCycLo pos vLo tr₂) ∧
      -- Case B: `u = vHi` (slot `1` if `slot0`, slot `2` if `¬slot0`), with `pos vLo < type1Verts`
      ((∀ w ∈ type1Verts slot0 t, pos vLo < pos (embed w)) →
       ∀ q₁ ∈ type1ChildFaces slot0 t, ∀ q₂ ∈ type1ChildFaces slot0 t,
       ∀ b₁ b₂ : List Bool,
         sectorBits (if slot0 then 1 else 2) q₁ = some b₁ →
         sectorBits (if slot0 then 1 else 2) q₂ = some b₂ →
         bitsLt b₁ b₂ →
         let tr₁ := if slot0 then faceVertsAt embed x vHi vLo q₁
           else faceVertsAt embed vLo x vHi q₁
         let tr₂ := if slot0 then faceVertsAt embed x vHi vLo q₂
           else faceVertsAt embed vLo x vHi q₂
         (vLo ≠ vHi ∧ ∀ w ∈ type1Verts slot0 t, embed w ≠ vLo ∧ embed w ≠ vHi) →
         (tr₁.1 ≠ tr₁.2.1 ∧ tr₁.2.1 ≠ tr₁.2.2 ∧ tr₁.2.2 ≠ tr₁.1) →
         (tr₂.1 ≠ tr₂.2.1 ∧ tr₂.2.1 ≠ tr₂.2.2 ∧ tr₂.2.2 ≠ tr₂.1) →
         tripleCycLo pos vHi tr₁ < tripleCycLo pos vHi tr₂) := by
  intro slot0 t
  induction t generalizing slot0 with
  | leaf =>
    intro _ _ _ _ _ _
    exact ⟨fun _ _ hq ↦ by simp [type1ChildFaces_leaf] at hq,
      fun _ _ hq ↦ by simp [type1ChildFaces_leaf] at hq⟩
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro embed x vHi vLo hinj hmono
    have hsplit_mono : ∀ {sL sR : StackTree} (fL : StackNode sL → StackNode (.node t0 t1 t2))
        (fR : StackNode sR → StackNode (.node t0 t1 t2))
        (hfL : Function.Injective fL) (hfR : Function.Injective fR)
        (LL : List (StackNode sL)) (LR : List (StackNode sR)),
        type1Verts slot0 (.node t0 t1 t2) = LL.map fL ++ [.root] ++ LR.map fR →
        (∀ a, fL a ≠ .root) → (∀ b, fR b ≠ .root) → (∀ a b, fL a ≠ fR b) →
        (∀ w ∈ LL, pos (embed (fL w)) < pos (embed .root)) ∧
        (∀ w ∈ LR, pos (embed .root) < pos (embed (fR w))) ∧
        (∀ w₁ ∈ LL, ∀ w₂ ∈ LL, LL.idxOf w₁ < LL.idxOf w₂ →
          pos (embed (fL w₁)) < pos (embed (fL w₂))) ∧
        (∀ w₁ ∈ LR, ∀ w₂ ∈ LR, LR.idxOf w₁ < LR.idxOf w₂ →
          pos (embed (fR w₁)) < pos (embed (fR w₂))) := by
      intro sL sR fL fR hfL hfR LL LR hEq hLr hRr hLR
      have hidxL : ∀ w ∈ LL, (type1Verts slot0 (.node t0 t1 t2)).idxOf (fL w) = LL.idxOf w := by
        intro w hw
        rw [hEq, List.append_assoc, List.idxOf_append_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩),
          map_idxOf_inj fL hfL LL]
      have hidxr : (type1Verts slot0 (.node t0 t1 t2)).idxOf .root = LL.length := by
        rw [hEq, List.append_assoc,
          List.idxOf_append_of_notMem (fun hm ↦ by
            rcases List.mem_map.mp hm with ⟨a, _, h⟩; exact hLr a h)]
        simp
      have hidxR : ∀ w ∈ LR,
          (type1Verts slot0 (.node t0 t1 t2)).idxOf (fR w) = LL.length + 1 + LR.idxOf w := by
        intro w hw
        have hnot : fR w ∉ LL.map fL ++ [.root] := by
          simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
          exact ⟨fun ⟨a, _, h⟩ ↦ hLR a w h, hRr w⟩
        rw [hEq, List.idxOf_append_of_notMem hnot, List.length_append, List.length_map,
          List.length_singleton, map_idxOf_inj fR hfR LR]
      have hmemL : ∀ w ∈ LL, fL w ∈ type1Verts slot0 (.node t0 t1 t2) := fun w hw ↦ by
        rw [hEq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
      have hmemR : ∀ w ∈ LR, fR w ∈ type1Verts slot0 (.node t0 t1 t2) := fun w hw ↦ by
        rw [hEq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have hmemr : (@StackNode.root t0 t1 t2) ∈ type1Verts slot0 (.node t0 t1 t2) := by
        rw [hEq]; simp
      refine ⟨fun w hw ↦ hmono (fL w) (hmemL w hw) .root hmemr ?_,
        fun w hw ↦ hmono .root hmemr (fR w) (hmemR w hw) ?_,
        fun w₁ hw₁ w₂ hw₂ hlt ↦ hmono (fL w₁) (hmemL w₁ hw₁) (fL w₂) (hmemL w₂ hw₂) ?_,
        fun w₁ hw₁ w₂ hw₂ hlt ↦ hmono (fR w₁) (hmemR w₁ hw₁) (fR w₂) (hmemR w₂ hw₂) ?_⟩
      · rw [hidxL w hw, hidxr]; exact List.idxOf_lt_length_iff.mpr hw
      · rw [hidxr, hidxR w hw]; omega
      · rw [hidxL w₁ hw₁, hidxL w₂ hw₂]; exact hlt
      · rw [hidxR w₁ hw₁, hidxR w₂ hw₂]; omega
    cases slot0
    · -- `slot0 = false`: `(vLo, x, vHi)`, `type1Verts = t0.child0 ++ [.root] ++ t1.child1`.
      obtain ⟨hL_lt, hR_gt, hL_m, hR_m⟩ := hsplit_mono StackNode.child0 StackNode.child1
        (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
        (type1Verts false t0) (type1Verts true t1) (type1Verts_node_false t0 t1 t2)
        (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
      have hr_mem : (StackNode.root : StackNode (.node t0 t1 t2)) ∈
          type1Verts false (.node t0 t1 t2) := by simp [type1Verts_node_false]
      constructor
      · -- Case A: `u = vLo` (slot 0)
        intro hpos q₁ hq₁ q₂ hq₂ b₁ b₂ hb₁ hb₂ hlt tr₁ tr₂ hdistinct hne1 hne2
        dsimp only [tr₁, tr₂] at hne1 hne2 ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂ hne1 hne2 ⊢
        simp only [type1ChildFaces_node_false, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorBits, Option.map_eq_some_iff] at hb₁ hb₂
        · rcases hb₁ with ⟨r₁, hr₁, rfl⟩; rcases hb₂ with ⟨r₂, hr₂, rfl⟩
          have hrlt : bitsLt r₁ r₂ := by
            rcases hlt with ⟨h1, h2⟩ | ⟨_, h⟩
            · simp at h1 h2
            · exact h
          exact (ih0 false (embed ∘ .child0) x (embed .root) vLo
            (hinj.comp fun _ _ h ↦ by cases h; rfl) hL_m).1
            (fun w hw ↦ hL_lt w hw)
            q1' hq1' q2' hq2' r₁ r₂ hr₁ hr₂ hrlt
            ⟨(hdistinct.2 .root hr_mem).1.symm, fun w hw ↦
              ⟨(hdistinct.2 (.child0 w) (by simp [type1Verts_node_false, hw])).1,
                hinj.ne (by simp)⟩⟩
            hne1 hne2
        · have hlo2 : tripleCycLo pos vLo (faceVertsAt embed vLo x vHi (.go2 .here)) =
              pos (embed .root) := by
            have hr_lt : pos (embed .root) < pos vHi := hpos .root hr_mem
            simp [faceVertsAt_go2, faceVertsAt_here, tripleCycLo, hdistinct.1.symm]; omega
          rw [hlo2]
          rcases hb₁ with ⟨r₁, hr₁, _⟩
          have hmem1 := memTriple_of_sectorBits_eq_some 0 (embed ∘ .child0) vLo x (embed .root) hr₁
          have hvm := type1ChildFaces_verts_mem false t0 (embed ∘ .child0) x (embed .root) vLo
            q1' hq1'
          simp only [Bool.false_eq_true, ↓reduceIte] at hvm
          refine tripleCycLo_lt_of_bound pos vLo hmem1 hne1 fun z₁ z₂ h12 hz1 hz2 hm1 hm2 ↦ ?_
          have hcl : ∀ z, memTriple z (faceVertsAt (embed ∘ .child0) vLo x (embed .root) q1') →
              z ≠ vLo → z = embed .root ∨ pos z < pos (embed .root) := by
            intro z hmz hzn
            have hcl' : z = embed .root ∨ z = vLo ∨
                ∃ w ∈ type1Verts false t0, embed (.child0 w) = z := by
              rcases hmz with rfl | rfl | rfl
              · exact hvm.1
              · exact hvm.2.1
              · exact hvm.2.2
            rcases hcl' with rfl | rfl | ⟨w, hw, rfl⟩
            · exact Or.inl rfl
            · exact (hzn rfl).elim
            · exact Or.inr (hL_lt w hw)
          rcases hcl z₁ hm1 hz1 with rfl | h1 <;> rcases hcl z₂ hm2 hz2 with rfl | h2
          · exact (h12 rfl).elim
          · omega
          · omega
          · omega
        · cases hb₂
        · rcases hb₁ with ⟨_, _, rfl⟩; rcases hb₂ with ⟨_, _, rfl⟩
          rcases hlt with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases hb₁ with ⟨_, h1, rfl⟩; rcases hb₂ with ⟨_, h2, rfl⟩
          simp only [Option.some.injEq] at h1 h2; subst h1; subst h2
          exact (bitsLt_irrefl _ hlt).elim
        · cases hb₂
        · cases hb₁
        · cases hb₁
        · cases hb₁
      · -- Case B: `u = vHi` (slot 2)
        intro hpos q₁ hq₁ q₂ hq₂ b₁ b₂ hb₁ hb₂ hlt tr₁ tr₂ hdistinct hne1 hne2
        dsimp only [tr₁, tr₂] at hne1 hne2 ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂ hne1 hne2 ⊢
        simp only [type1ChildFaces_node_false, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorBits, Option.map_eq_some_iff] at hb₁ hb₂
        · cases hb₁
        · cases hb₁
        · cases hb₁
        · cases hb₂
        · rcases hb₁ with ⟨_, h1, rfl⟩; rcases hb₂ with ⟨_, h2, rfl⟩
          simp only [Option.some.injEq] at h1 h2; subst h1; subst h2
          exact (bitsLt_irrefl _ hlt).elim
        · -- `q₁ = go2 .here`, `q₂ = go1 q2'`: `tr₁` has `min = pos vLo < pos root ≤ min(tr₂)`!
          have hlo1 : tripleCycLo pos vHi (faceVertsAt embed vLo x vHi (.go2 .here)) = pos vLo := by
            have hr_gt : pos vLo < pos (embed .root) := hpos .root hr_mem
            simp [faceVertsAt_go2, faceVertsAt_here, tripleCycLo]; omega
          rw [hlo1]
          rcases hb₂ with ⟨r₂, hr₂, _⟩
          have hmem2 := memTriple_of_sectorBits_eq_some 1 (embed ∘ .child1) x vHi (embed .root) hr₂
          have hvm := type1ChildFaces_verts_mem true t1 (embed ∘ .child1) x vHi (embed .root)
            q2' hq2'
          simp only [↓reduceIte] at hvm
          have hge := le_tripleCycLo_of_bound pos vHi hmem2 hne2 (M := pos (embed .root))
            fun z hzn hmz ↦ by
              have hcl : z = vHi ∨ z = embed .root ∨
                  ∃ w ∈ type1Verts true t1, embed (.child1 w) = z := by
                rcases hmz with rfl | rfl | rfl
                · exact hvm.1
                · exact hvm.2.1
                · exact hvm.2.2
              rcases hcl with rfl | rfl | ⟨w, hw, rfl⟩
              · exact (hzn rfl).elim
              · exact le_rfl
              · exact le_of_lt (hR_gt w hw)
          have hr_gt : pos vLo < pos (embed .root) := hpos .root hr_mem
          exact lt_of_lt_of_le hr_gt hge
        · cases hb₂
        · rcases hb₁ with ⟨_, _, rfl⟩; rcases hb₂ with ⟨_, _, rfl⟩
          rcases hlt with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases hb₁ with ⟨r₁, hr₁, rfl⟩; rcases hb₂ with ⟨r₂, hr₂, rfl⟩
          have hrlt : bitsLt r₁ r₂ := by
            rcases hlt with ⟨h1, h2⟩ | ⟨_, h⟩
            · simp at h1 h2
            · exact h
          exact (ih1 true (embed ∘ .child1) x vHi (embed .root)
            (hinj.comp fun _ _ h ↦ by cases h; rfl) hR_m).2
            (fun w hw ↦ hR_gt w hw)
            q1' hq1' q2' hq2' r₁ r₂ hr₁ hr₂ hrlt
            ⟨(hdistinct.2 .root hr_mem).2, fun w hw ↦
              ⟨hinj.ne (by simp),
                (hdistinct.2 (.child1 w) (by simp [type1Verts_node_false, hw])).2⟩⟩
            hne1 hne2
    · -- `slot0 = true`: `(x, vHi, vLo)`, `type1Verts = t2.child2 ++ [.root] ++ t0.child0`.
      obtain ⟨hL_lt, hR_gt, hL_m, hR_m⟩ := hsplit_mono StackNode.child2 StackNode.child0
        (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
        (type1Verts false t2) (type1Verts true t0) (type1Verts_node_true t0 t1 t2)
        (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
      have hr_mem : (StackNode.root : StackNode (.node t0 t1 t2)) ∈
          type1Verts true (.node t0 t1 t2) := by simp [type1Verts_node_true]
      constructor
      · -- Case A: `u = vLo` (slot 2)
        intro hpos q₁ hq₁ q₂ hq₂ b₁ b₂ hb₁ hb₂ hlt tr₁ tr₂ hdistinct hne1 hne2
        dsimp only [tr₁, tr₂] at hne1 hne2 ⊢
        simp only [↓reduceIte] at hb₁ hb₂ hne1 hne2 ⊢
        simp only [type1ChildFaces_node_true, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorBits, Option.map_eq_some_iff] at hb₁ hb₂
        · rcases hb₁ with ⟨r₁, hr₁, rfl⟩; rcases hb₂ with ⟨r₂, hr₂, rfl⟩
          have hrlt : bitsLt r₁ r₂ := by
            rcases hlt with ⟨h1, h2⟩ | ⟨_, h⟩
            · simp at h1 h2
            · exact h
          exact (ih2 false (embed ∘ .child2) x (embed .root) vLo
            (hinj.comp fun _ _ h ↦ by cases h; rfl) hL_m).1
            (fun w hw ↦ hL_lt w hw)
            q1' hq1' q2' hq2' r₁ r₂ hr₁ hr₂ hrlt
            ⟨(hdistinct.2 .root hr_mem).1.symm, fun w hw ↦
              ⟨(hdistinct.2 (.child2 w) (by simp [type1Verts_node_true, hw])).1,
                hinj.ne (by simp)⟩⟩
            hne1 hne2
        · have hlo2 : tripleCycLo pos vLo (faceVertsAt embed x vHi vLo (.go1 .here)) =
              pos (embed .root) := by
            have hr_lt : pos (embed .root) < pos vHi := hpos .root hr_mem
            simp [faceVertsAt_go1, faceVertsAt_here, tripleCycLo, hdistinct.1.symm]; omega
          rw [hlo2]
          rcases hb₁ with ⟨r₁, hr₁, _⟩
          have hmem1 := memTriple_of_sectorBits_eq_some 0 (embed ∘ .child2) vLo x (embed .root) hr₁
          have hvm := type1ChildFaces_verts_mem false t2 (embed ∘ .child2) x (embed .root) vLo
            q1' hq1'
          simp only [Bool.false_eq_true, ↓reduceIte] at hvm
          refine tripleCycLo_lt_of_bound pos vLo hmem1 hne1 fun z₁ z₂ h12 hz1 hz2 hm1 hm2 ↦ ?_
          have hcl : ∀ z, memTriple z (faceVertsAt (embed ∘ .child2) vLo x (embed .root) q1') →
              z ≠ vLo → z = embed .root ∨ pos z < pos (embed .root) := by
            intro z hmz hzn
            have hcl' : z = embed .root ∨ z = vLo ∨
                ∃ w ∈ type1Verts false t2, embed (.child2 w) = z := by
              rcases hmz with rfl | rfl | rfl
              · exact hvm.1
              · exact hvm.2.1
              · exact hvm.2.2
            rcases hcl' with rfl | rfl | ⟨w, hw, rfl⟩
            · exact Or.inl rfl
            · exact (hzn rfl).elim
            · exact Or.inr (hL_lt w hw)
          rcases hcl z₁ hm1 hz1 with rfl | h1 <;> rcases hcl z₂ hm2 hz2 with rfl | h2
          · exact (h12 rfl).elim
          · omega
          · omega
          · omega
        · cases hb₂
        · rcases hb₁ with ⟨_, _, rfl⟩; rcases hb₂ with ⟨_, _, rfl⟩
          rcases hlt with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases hb₁ with ⟨_, h1, rfl⟩; rcases hb₂ with ⟨_, h2, rfl⟩
          simp only [Option.some.injEq] at h1 h2; subst h1; subst h2
          exact (bitsLt_irrefl _ hlt).elim
        · cases hb₂
        · cases hb₁
        · cases hb₁
        · cases hb₁
      · -- Case B: `u = vHi` (slot 1)
        intro hpos q₁ hq₁ q₂ hq₂ b₁ b₂ hb₁ hb₂ hlt tr₁ tr₂ hdistinct hne1 hne2
        dsimp only [tr₁, tr₂] at hne1 hne2 ⊢
        simp only [↓reduceIte] at hb₁ hb₂ hne1 hne2 ⊢
        simp only [type1ChildFaces_node_true, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorBits, Option.map_eq_some_iff] at hb₁ hb₂
        · cases hb₁
        · cases hb₁
        · cases hb₁
        · cases hb₂
        · rcases hb₁ with ⟨_, h1, rfl⟩; rcases hb₂ with ⟨_, h2, rfl⟩
          simp only [Option.some.injEq] at h1 h2; subst h1; subst h2
          exact (bitsLt_irrefl _ hlt).elim
        · have hlo1 : tripleCycLo pos vHi (faceVertsAt embed x vHi vLo (.go1 .here)) = pos vLo := by
            have hr_gt : pos vLo < pos (embed .root) := hpos .root hr_mem
            simp [faceVertsAt_go1, faceVertsAt_here, tripleCycLo]; omega
          rw [hlo1]
          rcases hb₂ with ⟨r₂, hr₂, _⟩
          have hmem2 := memTriple_of_sectorBits_eq_some 1 (embed ∘ .child0) x vHi (embed .root) hr₂
          have hvm := type1ChildFaces_verts_mem true t0 (embed ∘ .child0) x vHi (embed .root)
            q2' hq2'
          simp only [↓reduceIte] at hvm
          have hge := le_tripleCycLo_of_bound pos vHi hmem2 hne2 (M := pos (embed .root))
            fun z hzn hmz ↦ by
              have hcl : z = vHi ∨ z = embed .root ∨
                  ∃ w ∈ type1Verts true t0, embed (.child0 w) = z := by
                rcases hmz with rfl | rfl | rfl
                · exact hvm.1
                · exact hvm.2.1
                · exact hvm.2.2
              rcases hcl with rfl | rfl | ⟨w, hw, rfl⟩
              · exact (hzn rfl).elim
              · exact le_rfl
              · exact le_of_lt (hR_gt w hw)
          have hr_gt : pos vLo < pos (embed .root) := hpos .root hr_mem
          exact lt_of_lt_of_le hr_gt hge
        · cases hb₂
        · rcases hb₁ with ⟨_, _, rfl⟩; rcases hb₂ with ⟨_, _, rfl⟩
          rcases hlt with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases hb₁ with ⟨r₁, hr₁, rfl⟩; rcases hb₂ with ⟨r₂, hr₂, rfl⟩
          have hrlt : bitsLt r₁ r₂ := by
            rcases hlt with ⟨h1, h2⟩ | ⟨_, h⟩
            · simp at h1 h2
            · exact h
          exact (ih0 true (embed ∘ .child0) x vHi (embed .root)
            (hinj.comp fun _ _ h ↦ by cases h; rfl) hR_m).2
            (fun w hw ↦ hR_gt w hw)
            q1' hq1' q2' hq2' r₁ r₂ hr₁ hr₂ hrlt
            ⟨(hdistinct.2 .root hr_mem).2, fun w hw ↦
              ⟨hinj.ne (by simp),
                (hdistinct.2 (.child0 w) (by simp [type1Verts_node_true, hw])).2⟩⟩
            hne1 hne2

/-- Monotonicity of `sectorBits 2` inside a Type-2 face `(a, b, u)` around `u` (slot 2). -/
theorem type2_sectorBits_mono {V : Type*} [DecidableEq V] (pos : V → ℕ) :
    ∀ (t : StackTree) (embed : StackNode t → V) (a b u : V),
      Function.Injective embed →
      (∀ w₁ ∈ type2Verts t, ∀ w₂ ∈ type2Verts t,
        (type2Verts t).idxOf w₁ < (type2Verts t).idxOf w₂ →
        pos (embed w₁) < pos (embed w₂)) →
      (∀ w ∈ type2Verts t, embed w ≠ u) →
      ∀ q₁ ∈ type2ChildFaces t, ∀ q₂ ∈ type2ChildFaces t,
      ∀ b₁ b₂ : List Bool,
        sectorBits 2 q₁ = some b₁ → sectorBits 2 q₂ = some b₂ → bitsLt b₁ b₂ →
        let tr₁ := faceVertsAt embed a b u q₁
        let tr₂ := faceVertsAt embed a b u q₂
        (tr₁.1 ≠ tr₁.2.1 ∧ tr₁.2.1 ≠ tr₁.2.2 ∧ tr₁.2.2 ≠ tr₁.1) →
        (tr₂.1 ≠ tr₂.2.1 ∧ tr₂.2.1 ≠ tr₂.2.2 ∧ tr₂.2.2 ≠ tr₂.1) →
        tripleCycLo pos u tr₁ < tripleCycLo pos u tr₂ := by
  intro t
  cases t with
  | leaf => intro _ _ _ _ _ _ _ _ hq; simp [type2ChildFaces_leaf] at hq
  | node t0 t1 t2 =>
    intro embed a b u hinj hmono hneu q₁ hq₁ q₂ hq₂ b₁ b₂ hb₁ hb₂ hlt tr₁ tr₂ hne1 hne2
    dsimp only [tr₁, tr₂] at hne1 hne2 ⊢
    set L2 := type1Verts false t2
    set L0 := type2Verts t0
    set L1 := type1Verts true t1
    have hidx2 : ∀ w ∈ L2, (type2Verts (.node t0 t1 t2)).idxOf (.child2 w) = L2.idxOf w := by
      intro w hw
      rw [show type2Verts (.node t0 t1 t2) =
            L2.map .child2 ++ ([.root] ++ L0.map .child0 ++ L1.map .child1)
          by simp [type2Verts_node, L2, L0, L1, List.append_assoc],
        List.idxOf_append_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩),
        map_idxOf_inj StackNode.child2 (fun _ _ h ↦ by cases h; rfl)]
    have hidxr : (type2Verts (.node t0 t1 t2)).idxOf .root = L2.length := by
      rw [show type2Verts (.node t0 t1 t2) =
            L2.map .child2 ++ ([.root] ++ (L0.map .child0 ++ L1.map .child1))
          by simp [type2Verts_node, L2, L0, L1, List.append_assoc],
        List.idxOf_append_of_notMem (fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h)]
      simp
    have hidx1 : ∀ w ∈ L1, (type2Verts (.node t0 t1 t2)).idxOf (.child1 w) =
        L2.length + 1 + L0.length + L1.idxOf w := by
      intro w hw
      have hnot : (StackNode.child1 w : StackNode (.node t0 t1 t2)) ∉
          L2.map .child2 ++ [.root] ++ L0.map .child0 := by
        simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
        refine ⟨⟨?_, fun h ↦ by cases h⟩, ?_⟩ <;> (rintro ⟨_, _, h⟩; cases h)
      rw [show type2Verts (.node t0 t1 t2) =
            (L2.map .child2 ++ [.root] ++ L0.map .child0) ++ L1.map .child1
          by simp [type2Verts_node, L2, L0, L1],
        List.idxOf_append_of_notMem hnot, List.length_append, List.length_append,
        List.length_map, List.length_map, List.length_singleton,
        map_idxOf_inj StackNode.child1 (fun _ _ h ↦ by cases h; rfl)]
    have h2_lt_r : ∀ w ∈ L2, pos (embed (.child2 w)) < pos (embed .root) := fun w hw ↦
      hmono _ (by simp [type2Verts_node, L2, hw]) .root (by simp [type2Verts_node])
        (by rw [hidx2 w hw, hidxr]; exact List.idxOf_lt_length_iff.mpr hw)
    have hr_lt_1 : ∀ w ∈ L1, pos (embed .root) < pos (embed (.child1 w)) := fun w hw ↦
      hmono .root (by simp [type2Verts_node]) _ (by simp [type2Verts_node, L1, hw])
        (by rw [hidxr, hidx1 w hw]; omega)
    have h2_m : ∀ w₁ ∈ L2, ∀ w₂ ∈ L2, L2.idxOf w₁ < L2.idxOf w₂ →
        pos (embed (.child2 w₁)) < pos (embed (.child2 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
      hmono _ (by simp [type2Verts_node, L2, hw₁]) _ (by simp [type2Verts_node, L2, hw₂])
        (by rw [hidx2 w₁ hw₁, hidx2 w₂ hw₂]; exact h)
    have h1_m : ∀ w₁ ∈ L1, ∀ w₂ ∈ L1, L1.idxOf w₁ < L1.idxOf w₂ →
        pos (embed (.child1 w₁)) < pos (embed (.child1 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
      hmono _ (by simp [type2Verts_node, L1, hw₁]) _ (by simp [type2Verts_node, L1, hw₂])
        (by rw [hidx1 w₁ hw₁, hidx1 w₂ hw₂]; omega)
    simp only [type2ChildFaces_node, List.mem_append, List.mem_map] at hq₁ hq₂
    rcases hq₁ with (⟨q1', hq1', rfl⟩ | ⟨q1', hq1', rfl⟩) | ⟨q1', hq1', rfl⟩ <;>
      rcases hq₂ with (⟨q2', hq2', rfl⟩ | ⟨q2', hq2', rfl⟩) | ⟨q2', hq2', rfl⟩
    all_goals simp only [sectorBits, Option.map_eq_some_iff] at hb₁ hb₂
    · rcases hb₁ with ⟨r₁, hr₁, rfl⟩; rcases hb₂ with ⟨r₂, hr₂, rfl⟩
      have hrlt : bitsLt r₁ r₂ := by
        rcases hlt with ⟨h1, h2⟩ | ⟨_, h⟩
        · simp at h1 h2
        · exact h
      exact (type1_sectorBits_mono pos false t2 (embed ∘ .child2) a (embed .root) u
        (hinj.comp fun _ _ h ↦ by cases h; rfl) h2_m).1 h2_lt_r
        q1' hq1' q2' hq2' r₁ r₂ hr₁ hr₂ hrlt
        ⟨(hneu .root (by simp [type2Verts_node])).symm, fun w hw ↦
          ⟨hneu (.child2 w) (by simp [type2Verts_node, hw]), hinj.ne (by simp)⟩⟩
        hne1 hne2
    · cases hb₂
    · -- `q₁ = go2 q1'` (`min < pos root`), `q₂ = go1 q2'` (`min ≥ pos root`)!
      rcases hb₁ with ⟨r₁, hr₁, _⟩; rcases hb₂ with ⟨r₂, hr₂, _⟩
      have hmem1 := memTriple_of_sectorBits_eq_some 0 (embed ∘ .child2) u a (embed .root) hr₁
      have hmem2 := memTriple_of_sectorBits_eq_some 1 (embed ∘ .child1) b u (embed .root) hr₂
      have hvm1 := type1ChildFaces_verts_mem false t2 (embed ∘ .child2) a (embed .root) u q1' hq1'
      have hvm2 := type1ChildFaces_verts_mem true t1 (embed ∘ .child1) b u (embed .root) q2' hq2'
      simp only [Bool.false_eq_true, ↓reduceIte] at hvm1 hvm2
      have h1 : tripleCycLo pos u (faceVertsAt (embed ∘ .child2) u a (embed .root) q1') <
          pos (embed .root) := by
        refine tripleCycLo_lt_of_bound pos u hmem1 hne1 fun z₁ z₂ h12 hz1 hz2 hm1 hm2 ↦ ?_
        have hcl : ∀ z, memTriple z (faceVertsAt (embed ∘ .child2) u a (embed .root) q1') →
            z ≠ u → z = embed .root ∨ pos z < pos (embed .root) := by
          intro z hmz hzn
          have hcl' : z = embed .root ∨ z = u ∨ ∃ w ∈ L2, embed (.child2 w) = z := by
            rcases hmz with rfl | rfl | rfl
            · exact hvm1.1
            · exact hvm1.2.1
            · exact hvm1.2.2
          rcases hcl' with rfl | rfl | ⟨w, hw, rfl⟩
          · exact Or.inl rfl
          · exact (hzn rfl).elim
          · exact Or.inr (h2_lt_r w hw)
        rcases hcl z₁ hm1 hz1 with rfl | ha' <;> rcases hcl z₂ hm2 hz2 with rfl | hb'
        · exact (h12 rfl).elim
        · omega
        · omega
        · omega
      have h2 : pos (embed .root) ≤
          tripleCycLo pos u (faceVertsAt (embed ∘ .child1) b u (embed .root) q2') := by
        refine le_tripleCycLo_of_bound pos u hmem2 hne2 fun z hzn hmz ↦ ?_
        have hcl : z = u ∨ z = embed .root ∨ ∃ w ∈ L1, embed (.child1 w) = z := by
          rcases hmz with rfl | rfl | rfl
          · exact hvm2.1
          · exact hvm2.2.1
          · exact hvm2.2.2
        rcases hcl with rfl | rfl | ⟨w, hw, rfl⟩
        · exact (hzn rfl).elim
        · exact le_rfl
        · exact le_of_lt (hr_lt_1 w hw)
      exact lt_of_lt_of_le h1 h2
    · cases hb₁
    · cases hb₁
    · cases hb₁
    · rcases hb₁ with ⟨_, _, rfl⟩; rcases hb₂ with ⟨_, _, rfl⟩
      rcases hlt with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · cases hb₂
    · rcases hb₁ with ⟨r₁, hr₁, rfl⟩; rcases hb₂ with ⟨r₂, hr₂, rfl⟩
      have hrlt : bitsLt r₁ r₂ := by
        rcases hlt with ⟨h1, h2⟩ | ⟨_, h⟩
        · simp at h1 h2
        · exact h
      exact (type1_sectorBits_mono pos true t1 (embed ∘ .child1) b u (embed .root)
        (hinj.comp fun _ _ h ↦ by cases h; rfl) h1_m).2 hr_lt_1
        q1' hq1' q2' hq2' r₁ r₂ hr₁ hr₂ hrlt
        ⟨hneu .root (by simp [type2Verts_node]), fun w hw ↦
          ⟨hinj.ne (by simp), hneu (.child1 w) (by simp [type2Verts_node, hw])⟩⟩
        hne1 hne2


end SectorCycAgreement

end Papers.arxiv_2106_08003
