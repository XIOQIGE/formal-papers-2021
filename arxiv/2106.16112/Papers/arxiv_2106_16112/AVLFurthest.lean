module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Shaofeng H. -C. Jiang,
   Robert Krauthgamer, Xuan Wu, "Coresets for Clustering with Missing Values", arXiv:2106.16112,
   https://arxiv.org/abs/2106.16112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.AVLTree.Erase
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Furthest-Point Queries on Height-Balanced AVL Trees

This module implements `maximum`, `lowerBound`, `upperBound`, and the 1D furthest-point query
`Furthest(C)` (`main.tex:978-1003`) on `Cslib.DataStructure.AVLTree`, proving exact optimality and
the `O(|C| log n)` internal-node visit bound.
-/

public section

open Cslib.DataStructure

namespace Papers.arxiv_2106_16112

/-! ### Part 1: 1D Extremal & Furthest-Point Queries on `Cslib.DataStructure.AVLTree` -/

section AVLFurthest

variable {β : Type*} [LinearOrder β]

/-- Rightmost maximum element of an AVL tree. -/
def avlMaximum : AVLTree β → Option β
  | .nil => none
  | .node a _ _ .nil => some a
  | .node _ _ _ r => avlMaximum r

/-- Number of internal nodes visited by `avlMaximum`. -/
def avlMaximumVisits : AVLTree β → ℕ
  | .nil => 0
  | .node _ _ _ .nil => 1
  | .node _ _ _ r => 1 + avlMaximumVisits r

/-- Smallest key (in `key : β → ℝ`) among elements of `t` satisfying `θ ≤ key x`. -/
noncomputable def avlLowerBound (key : β → ℝ) (θ : ℝ) : AVLTree β → Option β
  | .nil => none
  | .node a _ l r =>
    if θ ≤ key a then
      match avlLowerBound key θ l with
      | some b => some b
      | none => some a
    else
      avlLowerBound key θ r

/-- Number of internal nodes visited by `avlLowerBound`. -/
noncomputable def avlLowerBoundVisits (key : β → ℝ) (θ : ℝ) : AVLTree β → ℕ
  | .nil => 0
  | .node a _ l r =>
    1 + if θ ≤ key a then avlLowerBoundVisits key θ l else avlLowerBoundVisits key θ r

/-- Largest key (in `key : β → ℝ`) among elements of `t` satisfying `key x ≤ θ`. -/
noncomputable def avlUpperBound (key : β → ℝ) (θ : ℝ) : AVLTree β → Option β
  | .nil => none
  | .node a _ l r =>
    if key a ≤ θ then
      match avlUpperBound key θ r with
      | some b => some b
      | none => some a
    else
      avlUpperBound key θ l

/-- Number of internal nodes visited by `avlUpperBound`. -/
noncomputable def avlUpperBoundVisits (key : β → ℝ) (θ : ℝ) : AVLTree β → ℕ
  | .nil => 0
  | .node a _ l r =>
    1 + if key a ≤ θ then avlUpperBoundVisits key θ r else avlUpperBoundVisits key θ l

omit [LinearOrder β] in
theorem avlMaximumVisits_le_cachedHeight {t : AVLTree β} (hc : AVLTree.HeightConsistent t) :
    avlMaximumVisits t ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlMaximumVisits]
  | node a h l r _ ihr =>
    obtain ⟨rfl, _, hcr⟩ := hc
    cases r with
    | nil => simp [avlMaximumVisits]
    | node b hr rl rr =>
      have hrec := ihr hcr
      simp only [avlMaximumVisits, AVLTree.cachedHeight_node] at hrec ⊢
      omega

omit [LinearOrder β] in
theorem avlLowerBoundVisits_le_cachedHeight (key : β → ℝ) (θ : ℝ) {t : AVLTree β}
    (hc : AVLTree.HeightConsistent t) :
    avlLowerBoundVisits key θ t ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlLowerBoundVisits]
  | node a h l r ihl ihr =>
    obtain ⟨rfl, hcl, hcr⟩ := hc
    simp only [avlLowerBoundVisits, AVLTree.cachedHeight_node]
    split_ifs
    · have := ihl hcl; omega
    · have := ihr hcr; omega

omit [LinearOrder β] in
theorem avlUpperBoundVisits_le_cachedHeight (key : β → ℝ) (θ : ℝ) {t : AVLTree β}
    (hc : AVLTree.HeightConsistent t) :
    avlUpperBoundVisits key θ t ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlUpperBoundVisits]
  | node a h l r ihl ihr =>
    obtain ⟨rfl, hcl, hcr⟩ := hc
    simp only [avlUpperBoundVisits, AVLTree.cachedHeight_node]
    split_ifs
    · have := ihr hcr; omega
    · have := ihl hcl; omega

/-- Minimum element specification on a nonempty ordered AVL tree. -/
theorem avlMinimum_spec {t : AVLTree β} (ho : AVLTree.Ordered t)
    (hne : (AVLTree.elements t).Nonempty) :
    ∃ b, AVLTree.minimum t = some b ∧ b ∈ AVLTree.elements t ∧
      ∀ y ∈ AVLTree.elements t, b ≤ y := by
  induction t with
  | nil => simp at hne
  | node a h l r ihl _ =>
    obtain ⟨hol, hor, hla, har⟩ := ho
    by_cases hl : (AVLTree.elements l).Nonempty
    · obtain ⟨b, hmin, hbm, hle⟩ := ihl hol hl
      refine ⟨b, ?_, ?_, ?_⟩
      · simp [AVLTree.minimum, hmin]
      · exact AVLTree.mem_elements_node.2 (Or.inr (Or.inl hbm))
      · intro y hy
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · exact (hla b hbm).le
        · exact hle y hyl
        · exact ((hla b hbm).trans (har y hyr)).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hl
      have hmin_none : AVLTree.minimum l = none := by
        cases l with
        | nil => rfl
        | node x hx1 hl1 hr1 =>
          exfalso
          have hx : x ∈ AVLTree.elements (AVLTree.node x hx1 hl1 hr1) :=
            AVLTree.mem_elements_node.2 (Or.inl rfl)
          rw [hl] at hx
          exact Finset.notMem_empty x hx
      refine ⟨a, ?_, AVLTree.mem_elements_node.2 (Or.inl rfl), ?_⟩
      · simp [AVLTree.minimum, hmin_none]
      · intro y hy
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · exact le_rfl
        · rw [hl] at hyl; exact absurd hyl (Finset.notMem_empty y)
        · exact (har y hyr).le

/-- Maximum element specification on a nonempty ordered AVL tree. -/
theorem avlMaximum_spec {t : AVLTree β} (ho : AVLTree.Ordered t)
    (hne : (AVLTree.elements t).Nonempty) :
    ∃ b, avlMaximum t = some b ∧ b ∈ AVLTree.elements t ∧
      ∀ y ∈ AVLTree.elements t, y ≤ b := by
  induction t with
  | nil => simp at hne
  | node a h l r _ ihr =>
    obtain ⟨hol, hor, hla, har⟩ := ho
    cases r with
    | nil =>
      refine ⟨a, rfl, AVLTree.mem_elements_node.2 (Or.inl rfl), ?_⟩
      intro y hy
      rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
      · exact le_rfl
      · exact (hla y hyl).le
      · simp at hyr
    | node x hr rl rr =>
      have hrne : (AVLTree.elements (AVLTree.node x hr rl rr)).Nonempty :=
        ⟨x, AVLTree.mem_elements_node.2 (Or.inl rfl)⟩
      obtain ⟨b, hmax, hbm, hge⟩ := ihr hor hrne
      refine ⟨b, hmax, AVLTree.mem_elements_node.2 (Or.inr (Or.inr hbm)), ?_⟩
      intro y hy
      rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
      · exact (har b hbm).le
      · exact ((hla y hyl).trans (har b hbm)).le
      · exact hge y hyr

/-- Exact specification of `avlLowerBound` under `Ordered t` and `Monotone key`. -/
theorem avlLowerBound_spec {key : β → ℝ} (hmono : Monotone key) (θ : ℝ)
    {t : AVLTree β} (ho : AVLTree.Ordered t) :
    match avlLowerBound key θ t with
    | some b => b ∈ AVLTree.elements t ∧ θ ≤ key b ∧
        ∀ y ∈ AVLTree.elements t, θ ≤ key y → key b ≤ key y
    | none => ∀ y ∈ AVLTree.elements t, key y < θ := by
  induction t with
  | nil =>
    simp [avlLowerBound]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hla, har⟩ := ho
    simp only [avlLowerBound]
    split_ifs with ha
    · have hl_spec := ihl hol
      cases hlb : avlLowerBound key θ l with
      | some b =>
        rw [hlb] at hl_spec
        obtain ⟨hbm, hbθ, hbmin⟩ := hl_spec
        refine ⟨AVLTree.mem_elements_node.2 (Or.inr (Or.inl hbm)), hbθ, fun y hy hyθ ↦ ?_⟩
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · exact hmono (hla b hbm).le
        · exact hbmin y hyl hyθ
        · exact hmono ((hla b hbm).trans (har y hyr)).le
      | none =>
        rw [hlb] at hl_spec
        refine ⟨AVLTree.mem_elements_node.2 (Or.inl rfl), ha, fun y hy hyθ ↦ ?_⟩
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · exact le_rfl
        · linarith [hl_spec y hyl]
        · exact hmono (har y hyr).le
    · push Not at ha
      have hr_spec := ihr hor
      cases hrb : avlLowerBound key θ r with
      | some b =>
        rw [hrb] at hr_spec
        obtain ⟨hbm, hbθ, hbmin⟩ := hr_spec
        refine ⟨AVLTree.mem_elements_node.2 (Or.inr (Or.inr hbm)), hbθ, fun y hy hyθ ↦ ?_⟩
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · linarith
        · linarith [hmono (hla y hyl).le]
        · exact hbmin y hyr hyθ
      | none =>
        rw [hrb] at hr_spec
        intro y hy
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · exact ha
        · exact (hmono (hla y hyl).le).trans_lt ha
        · exact hr_spec y hyr

/-- Exact specification of `avlUpperBound` under `Ordered t` and `Monotone key`. -/
theorem avlUpperBound_spec {key : β → ℝ} (hmono : Monotone key) (θ : ℝ)
    {t : AVLTree β} (ho : AVLTree.Ordered t) :
    match avlUpperBound key θ t with
    | some b => b ∈ AVLTree.elements t ∧ key b ≤ θ ∧
        ∀ y ∈ AVLTree.elements t, key y ≤ θ → key y ≤ key b
    | none => ∀ y ∈ AVLTree.elements t, θ < key y := by
  induction t with
  | nil =>
    simp [avlUpperBound]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hla, har⟩ := ho
    simp only [avlUpperBound]
    split_ifs with ha
    · have hr_spec := ihr hor
      cases hrb : avlUpperBound key θ r with
      | some b =>
        rw [hrb] at hr_spec
        obtain ⟨hbm, hbθ, hbmax⟩ := hr_spec
        refine ⟨AVLTree.mem_elements_node.2 (Or.inr (Or.inr hbm)), hbθ, fun y hy hyθ ↦ ?_⟩
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · exact hmono (har b hbm).le
        · exact hmono ((hla y hyl).trans (har b hbm)).le
        · exact hbmax y hyr hyθ
      | none =>
        rw [hrb] at hr_spec
        refine ⟨AVLTree.mem_elements_node.2 (Or.inl rfl), ha, fun y hy hyθ ↦ ?_⟩
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · exact le_rfl
        · exact hmono (hla y hyl).le
        · linarith [hr_spec y hyr]
    · push Not at ha
      have hl_spec := ihl hol
      cases hlb : avlUpperBound key θ l with
      | some b =>
        rw [hlb] at hl_spec
        obtain ⟨hbm, hbθ, hbmax⟩ := hl_spec
        refine ⟨AVLTree.mem_elements_node.2 (Or.inr (Or.inl hbm)), hbθ, fun y hy hyθ ↦ ?_⟩
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · linarith
        · exact hbmax y hyl hyθ
        · linarith [hmono (har y hyr).le]
      | none =>
        rw [hlb] at hl_spec
        intro y hy
        rcases AVLTree.mem_elements_node.1 hy with rfl | hyl | hyr
        · exact ha
        · exact hl_spec y hyl
        · exact ha.trans_le (hmono (har y hyr).le)

/-- 1D distance from `x : ℝ` to a finite set `C ⊆ ℝ` (`0` if `C = ∅`). -/
noncomputable def dist1D (x : ℝ) (C : Finset ℝ) : ℝ :=
  if hC : C.Nonempty then C.inf' hC (fun c ↦ |x - c|) else 0

theorem dist1D_le_abs_sub {x c : ℝ} {C : Finset ℝ} (hc : c ∈ C) :
    dist1D x C ≤ |x - c| := by
  have hC : C.Nonempty := ⟨c, hc⟩
  unfold dist1D
  simp only [hC, ↓reduceDIte]
  exact Finset.inf'_le (fun c ↦ |x - c|) hc

theorem le_dist1D_iff {x r : ℝ} {C : Finset ℝ} (hC : C.Nonempty) :
    r ≤ dist1D x C ↔ ∀ c ∈ C, r ≤ |x - c| := by
  unfold dist1D
  simp only [hC, ↓reduceDIte, Finset.le_inf'_iff]

theorem exists_abs_sub_eq_dist1D (x : ℝ) {C : Finset ℝ} (hC : C.Nonempty) :
    ∃ c ∈ C, |x - c| = dist1D x C := by
  unfold dist1D
  simp only [hC, ↓reduceDIte]
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hC (fun c ↦ |x - c|)
  exact ⟨c, hc, hmin.symm⟩

/-- Candidate elements queried by `Furthest(C)` (`main.tex:997-1003`): `minimum`, `maximum`, and
`upperBound`/`lowerBound` at every midpoint `(c_i + c_{i+1}) / 2` of consecutive sorted centers. -/
noncomputable def furthestCandidates (key : β → ℝ) (t : AVLTree β) (C : Finset ℝ) : List β :=
  let L := C.sort (· ≤ ·)
  let mids := (L.zip L.tail).map fun p ↦ (p.1 + p.2) / 2
  let optList : List (Option β) :=
    [AVLTree.minimum t, avlMaximum t] ++
      mids.flatMap fun m ↦ [avlUpperBound key m t, avlLowerBound key m t]
  optList.filterMap id

/-- Number of AVL tree internal-node visits performed by `Furthest(C)`. -/
noncomputable def furthestQueryVisits (key : β → ℝ) (t : AVLTree β) (C : Finset ℝ) : ℕ :=
  if C.Nonempty then
    let L := C.sort (· ≤ ·)
    let mids := (L.zip L.tail).map fun p ↦ (p.1 + p.2) / 2
    AVLTree.minimumVisits t + avlMaximumVisits t +
      (mids.map fun m ↦ avlUpperBoundVisits key m t + avlLowerBoundVisits key m t).sum
  else
    AVLTree.minimumVisits t

/-- Pick the maximizer of `score : γ → ℝ` from a list of candidates (returning `none` iff empty). -/
noncomputable def argmaxList {γ : Type*} (score : γ → ℝ) : List γ → Option γ
  | [] => none
  | x :: xs =>
    match argmaxList score xs with
    | none => some x
    | some y => if score y ≤ score x then some x else some y

@[simp]
theorem argmaxList_nil {γ : Type*} (score : γ → ℝ) : argmaxList score [] = none := by rfl

theorem argmaxList_spec {γ : Type*} (score : γ → ℝ) (l : List γ) (hl : l ≠ []) :
    ∃ b, argmaxList score l = some b ∧ b ∈ l ∧ ∀ y ∈ l, score y ≤ score b := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, rfl, by simp, fun y hy ↦ by simp only [List.mem_singleton] at hy; rw [hy]⟩
    | cons z zs =>
      obtain ⟨b, harg, hbm, hge⟩ := ih (by simp)
      change ∃ b', (match argmaxList score (z :: zs) with
        | none => some x
        | some y => if score y ≤ score x then some x else some y) = some b' ∧
          b' ∈ x :: z :: zs ∧ ∀ y ∈ x :: z :: zs, score y ≤ score b'
      rw [harg]
      dsimp only
      split_ifs with hcmp
      · refine ⟨x, rfl, by simp, fun y hy ↦ ?_⟩
        rcases List.mem_cons.1 hy with rfl | hys
        · exact le_rfl
        · exact (hge y hys).trans hcmp
      · push Not at hcmp
        refine ⟨b, rfl, List.mem_cons_of_mem x hbm, fun y hy ↦ ?_⟩
        rcases List.mem_cons.1 hy with rfl | hys
        · exact hcmp.le
        · exact hge y hys

/-- Exact 1D furthest-point query `𝒯.Furthest(C)` (`main.tex:990-1003`). -/
noncomputable def furthestQuery (key : β → ℝ) (t : AVLTree β) (C : Finset ℝ) : Option β :=
  if C.Nonempty then
    argmaxList (fun b ↦ dist1D (key b) C) (furthestCandidates key t C)
  else
    AVLTree.minimum t

omit [LinearOrder β] in
/-- Querying an empty AVL tree always returns `none`. -/
@[simp]
theorem furthestQuery_nil (key : β → ℝ) (C : Finset ℝ) :
    furthestQuery key (.nil : AVLTree β) C = none := by
  have hc : furthestCandidates key (.nil : AVLTree β) C = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    simp [furthestCandidates, AVLTree.minimum, avlMaximum, avlUpperBound, avlLowerBound] at hx
  unfold furthestQuery
  split_ifs
  · rw [hc, argmaxList_nil]
  · rfl

/-- Helper: every sorted list `L` with `a ∈ L`, `b ∈ L`, `a < x < b` has adjacent elements
`L[i] ≤ x ≤ L[i+1]` with no element of `L` strictly between `L[i]` and `L[i+1]`. -/
private lemma exists_adj_bracket_of_sorted {L : List ℝ} (hL : L.Pairwise (· ≤ ·)) {x : ℝ}
    (hlo : ∃ c ∈ L, c ≤ x) (hhi : ∃ c ∈ L, x ≤ c) :
    (∃ c ∈ L, c = x) ∨
      ∃ p ∈ L.zip L.tail, p.1 ≤ x ∧ x ≤ p.2 ∧ ∀ c ∈ L, c ≤ p.1 ∨ p.2 ≤ c := by
  induction L with
  | nil =>
    obtain ⟨_, hc, _⟩ := hlo
    simp at hc
  | cons a rest ih =>
    cases rest with
    | nil =>
      obtain ⟨c₁, hc₁, h1⟩ := hlo
      obtain ⟨c₂, hc₂, h2⟩ := hhi
      simp only [List.mem_singleton] at hc₁ hc₂
      subst hc₁; subst hc₂
      exact Or.inl ⟨c₂, by simp, le_antisymm h1 h2⟩
    | cons b tail =>
      have hab : a ≤ b := (List.pairwise_cons.1 hL).1 b (by simp)
      have hrest : (b :: tail).Pairwise (· ≤ ·) := (List.pairwise_cons.1 hL).2
      by_cases hxb : x ≤ b
      · by_cases hax : a ≤ x
        · refine Or.inr ⟨(a, b), by simp, hax, hxb, fun c hc ↦ ?_⟩
          rcases List.mem_cons.1 hc with rfl | hcr
          · exact Or.inl le_rfl
          · rcases List.mem_cons.1 hcr with rfl | hct
            · exact Or.inr le_rfl
            · exact Or.inr ((List.pairwise_cons.1 hrest).1 c hct)
        · push Not at hax
          obtain ⟨c, hc, hcx⟩ := hlo
          rcases List.mem_cons.1 hc with rfl | hcr
          · linarith
          · have hac : a ≤ c := (List.pairwise_cons.1 hL).1 c hcr
            linarith
      · push Not at hxb
        have hlo' : ∃ c ∈ b :: tail, c ≤ x := ⟨b, by simp, hxb.le⟩
        have hhi' : ∃ c ∈ b :: tail, x ≤ c := by
          obtain ⟨c, hc, hxc⟩ := hhi
          rcases List.mem_cons.1 hc with rfl | hcr
          · linarith
          · exact ⟨c, hcr, hxc⟩
        rcases ih hrest hlo' hhi' with ⟨c, hc, rfl⟩ | ⟨p, hp, hp1, hp2, hall⟩
        · exact Or.inl ⟨c, List.mem_cons_of_mem a hc, rfl⟩
        · refine Or.inr ⟨p, List.mem_cons_of_mem (a, b) hp, hp1, hp2, fun c hc ↦ ?_⟩
          rcases List.mem_cons.1 hc with rfl | hcr
          · have hp1_mem : p.1 ∈ b :: tail := (List.of_mem_zip hp).1
            exact Or.inl ((List.pairwise_cons.1 hL).1 p.1 hp1_mem)
          · exact hall c hcr

/-- Correctness of `furthestQuery` (`main.tex:990-1003`): on any nonempty ordered AVL tree `t`
with monotone real key `key`, `furthestQuery key t C` returns an element `b ∈ elements t`
maximizing `y ↦ dist1D (key y) C` over all `y ∈ elements t`. -/
theorem furthestQuery_spec {key : β → ℝ} (hmono : Monotone key) {t : AVLTree β}
    (ho : AVLTree.Ordered t) (hne : (AVLTree.elements t).Nonempty) (C : Finset ℝ) :
    ∃ b, furthestQuery key t C = some b ∧ b ∈ AVLTree.elements t ∧
      ∀ y ∈ AVLTree.elements t, dist1D (key y) C ≤ dist1D (key b) C := by
  by_cases hC : C.Nonempty
  · obtain ⟨bmin, hmin_eq, hmin_mem, hmin_le⟩ := avlMinimum_spec ho hne
    obtain ⟨bmax, hmax_eq, hmax_mem, hmax_ge⟩ := avlMaximum_spec ho hne
    set cands := furthestCandidates key t C
    have hmin_cand : bmin ∈ cands := by
      simp [cands, furthestCandidates, hmin_eq]
    have hmax_cand : bmax ∈ cands := by
      simp [cands, furthestCandidates, hmax_eq]
    have hcands_sub : ∀ b ∈ cands, b ∈ AVLTree.elements t := by
      intro b hb
      simp only [cands, furthestCandidates, List.mem_filterMap, id_eq, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map] at hb
      rcases hb with ⟨o, ho_mem, rfl⟩
      rcases ho_mem with (h1 | h2) | ⟨m, _, hmo⟩
      · rw [hmin_eq] at h1; cases h1; exact hmin_mem
      · rw [hmax_eq] at h2; cases h2; exact hmax_mem
      · rcases hmo with h1 | h2
        · have hs := avlUpperBound_spec hmono m ho
          rw [← h1] at hs
          exact hs.1
        · have hs := avlLowerBound_spec hmono m ho
          rw [← h2] at hs
          exact hs.1
    have hcands_ne : cands ≠ [] := List.ne_nil_of_mem hmin_cand
    obtain ⟨bstar, harg, hbstar_mem, hbstar_max⟩ :=
      argmaxList_spec (fun b ↦ dist1D (key b) C) cands hcands_ne
    refine ⟨bstar, by simp [furthestQuery, hC, cands, harg], hcands_sub bstar hbstar_mem, ?_⟩
    intro y hy
    set L := C.sort (· ≤ ·)
    have hL_sorted : L.Pairwise (· ≤ ·) := C.pairwise_sort (· ≤ ·)
    have hL_mem : ∀ c : ℝ, c ∈ L ↔ c ∈ C := fun c ↦ Finset.mem_sort (· ≤ ·)
    by_cases hlo : ∃ c ∈ L, c ≤ key y
    · by_cases hhi : ∃ c ∈ L, key y ≤ c
      · rcases exists_adj_bracket_of_sorted hL_sorted hlo hhi with
          ⟨c, hcL, hcy⟩ | ⟨p, hp_zip, hp1, hp2, hall⟩
        · have hcC : c ∈ C := (hL_mem c).1 hcL
          have hzero : dist1D (key y) C = 0 := by
            apply le_antisymm
            · exact (dist1D_le_abs_sub hcC).trans_eq (by rw [hcy, sub_self, abs_zero])
            · exact (le_dist1D_iff hC).2 fun _ _ ↦ abs_nonneg _
          rw [hzero]
          exact (le_dist1D_iff hC).2 fun _ _ ↦ abs_nonneg _
        · set m := (p.1 + p.2) / 2
          have hp1C : p.1 ∈ C := (hL_mem p.1).1 (List.of_mem_zip hp_zip).1
          have hp2C : p.2 ∈ C := (hL_mem p.2).1 (List.mem_of_mem_tail (List.of_mem_zip hp_zip).2)
          by_cases hym : key y ≤ m
          · have hub := avlUpperBound_spec hmono m ho
            cases hq : avlUpperBound key m t with
            | none =>
              rw [hq] at hub
              linarith [hub y hy]
            | some b =>
              rw [hq] at hub
              obtain ⟨_, hbm, hbmax⟩ := hub
              have hyb : key y ≤ key b := hbmax y hy hym
              have hb_cand : b ∈ cands := by
                simp only [cands, furthestCandidates, List.mem_filterMap, id_eq, List.mem_append,
                  List.mem_flatMap, List.mem_map]
                exact ⟨some b, Or.inr ⟨m, ⟨p, hp_zip, rfl⟩, by simp [hq]⟩, rfl⟩
              have hle_b : dist1D (key y) C ≤ dist1D (key b) C := by
                rw [le_dist1D_iff hC]
                intro c hc
                have hdy : dist1D (key y) C ≤ key y - p.1 := by
                  have h1 := dist1D_le_abs_sub (x := key y) hp1C
                  rwa [abs_of_nonneg (sub_nonneg.2 hp1)] at h1
                rcases hall c ((hL_mem c).2 hc) with hcp1 | hp2c
                · have hge : key b - c ≥ key y - p.1 := by linarith
                  have hnn : 0 ≤ key b - c := by linarith
                  rw [abs_of_nonneg hnn]
                  linarith
                · have hge : c - key b ≥ key y - p.1 := by dsimp only [m] at hbm hym; linarith
                  have hnn : 0 ≤ c - key b := by dsimp only [m] at hbm; linarith
                  rw [abs_sub_comm, abs_of_nonneg hnn]
                  linarith
              exact hle_b.trans (hbstar_max b hb_cand)
          · push Not at hym
            have hlb := avlLowerBound_spec hmono m ho
            cases hq : avlLowerBound key m t with
            | none =>
              rw [hq] at hlb
              linarith [hlb y hy]
            | some b =>
              rw [hq] at hlb
              obtain ⟨_, hmb, hbmin⟩ := hlb
              have hby : key b ≤ key y := hbmin y hy hym.le
              have hb_cand : b ∈ cands := by
                simp only [cands, furthestCandidates, List.mem_filterMap, id_eq, List.mem_append,
                  List.mem_flatMap, List.mem_map]
                exact ⟨some b, Or.inr ⟨m, ⟨p, hp_zip, rfl⟩, by simp [hq]⟩, rfl⟩
              have hle_b : dist1D (key y) C ≤ dist1D (key b) C := by
                rw [le_dist1D_iff hC]
                intro c hc
                have hdy : dist1D (key y) C ≤ p.2 - key y := by
                  have h1 := dist1D_le_abs_sub (x := key y) hp2C
                  rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hp2)] at h1
                rcases hall c ((hL_mem c).2 hc) with hcp1 | hp2c
                · have hge : key b - c ≥ p.2 - key y := by dsimp only [m] at hmb hym; linarith
                  have hnn : 0 ≤ key b - c := by dsimp only [m] at hmb; linarith
                  rw [abs_of_nonneg hnn]
                  linarith
                · have hge : c - key b ≥ p.2 - key y := by linarith
                  have hnn : 0 ≤ c - key b := by linarith
                  rw [abs_sub_comm, abs_of_nonneg hnn]
                  linarith
              exact hle_b.trans (hbstar_max b hb_cand)
      · -- `∀ c ∈ C, c < key y`: `bmax` dominates `y`.
        push Not at hhi
        have hle_max : dist1D (key y) C ≤ dist1D (key bmax) C := by
          rw [le_dist1D_iff hC]
          intro c hc
          have hcy : c < key y := hhi c ((hL_mem c).2 hc)
          have hyb : key y ≤ key bmax := hmono (hmax_ge y hy)
          have h1 := dist1D_le_abs_sub (x := key y) hc
          rw [abs_of_nonneg (by linarith)] at h1
          rw [abs_of_nonneg (by linarith)]
          linarith
        exact hle_max.trans (hbstar_max bmax hmax_cand)
    · -- `∀ c ∈ C, key y < c`: `bmin` dominates `y`.
      push Not at hlo
      have hle_min : dist1D (key y) C ≤ dist1D (key bmin) C := by
        rw [le_dist1D_iff hC]
        intro c hc
        have hyc : key y < c := hlo c ((hL_mem c).2 hc)
        have hby : key bmin ≤ key y := hmono (hmin_le y hy)
        have h1 := dist1D_le_abs_sub (x := key y) hc
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h1
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      exact hle_min.trans (hbstar_max bmin hmin_cand)
  · obtain ⟨bmin, hmin_eq, hmin_mem, _⟩ := avlMinimum_spec ho hne
    refine ⟨bmin, by simp [furthestQuery, hC, hmin_eq], hmin_mem, fun y _ ↦ ?_⟩
    simp [dist1D, hC]

/-- Helper bound for `List.sum` of uniformly bounded natural numbers. -/
private lemma list_sum_le_length_mul {γ : Type*} (l : List γ) (f : γ → ℕ) (B : ℕ)
    (hf : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hf a (by simp)
    have hxs := ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    nlinarith

omit [LinearOrder β] in
/-- Total AVL visits in `furthestQuery` is at most `2 * max 1 C.card * t.cachedHeight`. -/
theorem furthestQueryVisits_le_cachedHeight (key : β → ℝ) {t : AVLTree β}
    (hc : AVLTree.HeightConsistent t) (C : Finset ℝ) :
    furthestQueryVisits key t C ≤ 2 * max 1 C.card * t.cachedHeight := by
  unfold furthestQueryVisits
  split_ifs with hC
  · set L := C.sort (· ≤ ·)
    have hLlen : L.length = C.card := C.length_sort (· ≤ ·)
    have hCpos : 1 ≤ C.card := Finset.card_pos.2 hC
    have hzip_len : ((L.zip L.tail).map fun p ↦ (p.1 + p.2) / 2).length = C.card - 1 := by
      simp [List.length_map, List.length_zip, List.length_tail, hLlen]
    have hsum_le := list_sum_le_length_mul ((L.zip L.tail).map fun p ↦ (p.1 + p.2) / 2)
      (fun m ↦ avlUpperBoundVisits key m t + avlLowerBoundVisits key m t) (2 * t.cachedHeight)
      (fun m _ ↦ by
        have h1 := avlUpperBoundVisits_le_cachedHeight key m hc
        have h2 := avlLowerBoundVisits_le_cachedHeight key m hc
        omega)
    rw [hzip_len] at hsum_le
    have hmin := AVLTree.minimumVisits_le_cachedHeight hc
    have hmax := avlMaximumVisits_le_cachedHeight hc
    have hmax1 : max 1 C.card = C.card := max_eq_right hCpos
    rw [hmax1]
    have hmul : 2 * t.cachedHeight + (C.card - 1) * (2 * t.cachedHeight) =
        2 * C.card * t.cachedHeight := by
      have : C.card = 1 + (C.card - 1) := by omega
      conv_rhs => rw [this]
      ring
    dsimp only
    omega
  · have hmin := AVLTree.minimumVisits_le_cachedHeight hc
    have h1 : 1 ≤ max 1 C.card := le_max_left 1 C.card
    nlinarith

/-- Logarithmic visit bound for `furthestQuery`:
`furthestQueryVisits key t C ≤ 4 * max 1 C.card * Nat.log 2 ((elements t).card + 1)`. -/
theorem furthestQueryVisits_le_log (key : β → ℝ) {t : AVLTree β} (hv : AVLTree.Valid t)
    (C : Finset ℝ) :
    furthestQueryVisits key t C ≤
      4 * max 1 C.card * Nat.log 2 ((AVLTree.elements t).card + 1) := by
  have h1 := furthestQueryVisits_le_cachedHeight key hv.heightConsistent C
  have h2 := hv.cachedHeight_le_two_mul_log
  calc furthestQueryVisits key t C
      ≤ 2 * max 1 C.card * t.cachedHeight := h1
    _ ≤ 2 * max 1 C.card * (2 * Nat.log 2 ((AVLTree.elements t).card + 1)) :=
        Nat.mul_le_mul_left _ h2
    _ = 4 * max 1 C.card * Nat.log 2 ((AVLTree.elements t).card + 1) := by ring

end AVLFurthest


end Papers.arxiv_2106_16112
