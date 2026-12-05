module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti, Victor Dalmau, "Fractional
   homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint
   Satisfaction Problem", arXiv:2107.02956, https://arxiv.org/abs/2107.02956. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02956.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indecomposable Doubly Stochastic Matrices and `(1) ↔ (3)` of Theorem `le:digraph`

Formalizes Lemma `le:indecomposable` (`main.tex:685-693`), the component decomposition of doubly
stochastic matrices (`main.tex:678-682`), and the equivalence `(1) ↔ (3)` between fractional
isomorphism and common equitable partitions in Theorem `le:digraph` (`main.tex:700-755`).

## Main results

* `indecomposable_mulVec_const`, `indecomposable_matrix_row_col_const`: Lemma `le:indecomposable`.
* `block_doublyStochastic_and_indecomposable`: component decomposition of doubly stochastic
  matrices into indecomposable doubly stochastic blocks.
* `fractionalIso_imp_commonEquitablePartition`: Theorem `le:digraph`, `(1) → (3)`.
* `commonEquitablePartition_imp_fractionalIso`: Theorem `le:digraph`, `(3) → (1)`.
* `fractionalIso_iff_commonEquitablePartition`: Theorem `le:digraph`, `(1) ↔ (3)`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Decomposable and indecomposable matrices -/

/-- A matrix `M ∈ ℝ^{β × α}` is decomposable if `β` and `α` partition into nonempty parts
`(V₁, V₂)` and `(W₁, W₂)` with `M` vanishing on `(V₁ × W₂) ∪ (V₂ × W₁)`. -/
def IsDecomposable {α β : Type*} (M : Matrix β α ℝ) : Prop :=
  ∃ (V₁ V₂ : Set β) (W₁ W₂ : Set α),
    V₁.Nonempty ∧ V₂.Nonempty ∧ W₁.Nonempty ∧ W₂.Nonempty ∧
    Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
    Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = Set.univ ∧
    (∀ v ∈ V₁, ∀ w ∈ W₂, M v w = 0) ∧
    (∀ v ∈ V₂, ∀ w ∈ W₁, M v w = 0)

/-- Characterization of `IsDecomposable`. -/
theorem isDecomposable_iff {α β : Type*} (M : Matrix β α ℝ) :
    IsDecomposable M ↔
      ∃ (V₁ V₂ : Set β) (W₁ W₂ : Set α),
        V₁.Nonempty ∧ V₂.Nonempty ∧ W₁.Nonempty ∧ W₂.Nonempty ∧
        Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
        Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = Set.univ ∧
        (∀ v ∈ V₁, ∀ w ∈ W₂, M v w = 0) ∧
        (∀ v ∈ V₂, ∀ w ∈ W₁, M v w = 0) :=
  Iff.rfl

/-- A matrix is indecomposable if it is not decomposable. -/
def IsIndecomposable {α β : Type*} (M : Matrix β α ℝ) : Prop :=
  ¬IsDecomposable M

/-- Characterization of `IsIndecomposable`. -/
theorem isIndecomposable_iff {α β : Type*} (M : Matrix β α ℝ) :
    IsIndecomposable M ↔ ¬IsDecomposable M :=
  Iff.rfl

/-- The bipartite support graph of a matrix `M : Matrix β α ℝ` on `β ⊕ α`. -/
def supportGraph {α β : Type*} (M : Matrix β α ℝ) : SimpleGraph (β ⊕ α) where
  Adj x y := match x, y with
    | .inl b, .inr a => M b a ≠ 0
    | .inr a, .inl b => M b a ≠ 0
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Adjacency in `supportGraph M` between left and right parts. -/
theorem supportGraph_adj_inl_inr {α β : Type*} (M : Matrix β α ℝ) (b : β) (a : α) :
    (supportGraph M).Adj (.inl b) (.inr a) ↔ M b a ≠ 0 :=
  Iff.rfl

private theorem supportGraph_connected_of_indecomposable {α β : Type*}
    [Fintype α] [Fintype β] [Nonempty β]
    {X : Matrix β α ℝ} (hX : IsDoublyStochastic X) (hind : IsIndecomposable X) :
    (supportGraph X).Connected := by
  have hrow_pos : ∀ b : β, ∃ a : α, X b a ≠ 0 := by
    intro b
    by_contra hall
    push Not at hall
    have hsum : ∑ a : α, X b a = 0 := Finset.sum_eq_zero fun a _ ↦ hall a
    linarith [hX.sum_row b]
  have hcol_pos : ∀ a : α, ∃ b : β, X b a ≠ 0 := by
    intro a
    by_contra hall
    push Not at hall
    have hsum : ∑ b : β, X b a = 0 := Finset.sum_eq_zero fun b _ ↦ hall b
    linarith [hX.sum_col a]
  refine ⟨fun x y ↦ ?_⟩
  by_contra hnot
  let C : Set (β ⊕ α) := {z | (supportGraph X).Reachable x z}
  let V₁ : Set β := {b | Sum.inl b ∈ C}
  let V₂ : Set β := {b | Sum.inl b ∉ C}
  let W₁ : Set α := {a | Sum.inr a ∈ C}
  let W₂ : Set α := {a | Sum.inr a ∉ C}
  have hV₁ : V₁.Nonempty := by
    cases x with
    | inl b => exact ⟨b, SimpleGraph.Reachable.refl _⟩
    | inr a =>
      obtain ⟨b, hb⟩ := hcol_pos a
      exact ⟨b, SimpleGraph.Adj.reachable hb⟩
  have hW₁ : W₁.Nonempty := by
    obtain ⟨b, hb⟩ := hV₁
    obtain ⟨a, ha⟩ := hrow_pos b
    exact ⟨a, hb.trans (SimpleGraph.Adj.reachable ha)⟩
  have hV₂ : V₂.Nonempty := by
    cases y with
    | inl b => exact ⟨b, hnot⟩
    | inr a =>
      obtain ⟨b, hb⟩ := hcol_pos a
      exact ⟨b, fun hrb ↦ hnot (hrb.trans (SimpleGraph.Adj.reachable hb))⟩
  have hW₂ : W₂.Nonempty := by
    obtain ⟨b, hb⟩ := hV₂
    obtain ⟨a, ha⟩ := hrow_pos b
    exact ⟨a, fun hra ↦ hb (hra.trans (SimpleGraph.Adj.reachable ha))⟩
  apply hind
  refine ⟨V₁, V₂, W₁, W₂, hV₁, hV₂, hW₁, hW₂,
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2 h1,
    Set.ext fun b ↦ ⟨fun _ ↦ trivial, fun _ ↦ em (b ∈ V₁)⟩,
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2 h1,
    Set.ext fun a ↦ ⟨fun _ ↦ trivial, fun _ ↦ em (a ∈ W₁)⟩, ?_, ?_⟩
  · intro b hb a ha
    by_contra hne
    exact ha (hb.trans (SimpleGraph.Adj.reachable hne))
  · intro b hb a ha
    by_contra hne
    exact hb (ha.trans (SimpleGraph.Adj.reachable hne))

/-! ### Lemma `le:indecomposable` -/

/-- Rectangular form of Lemma `le:indecomposable` (1): if `X ∈ ℝ^{β × α}` is doubly stochastic
and indecomposable, and `X *ᵥ a = b` and `Xᵀ *ᵥ b = a`, then `a` and `b` are constant with the
same value `c`. -/
theorem indecomposable_mulVec_const_rect {α β : Type*} [Fintype α] [Fintype β]
    {X : Matrix β α ℝ} (hX : IsDoublyStochastic X) (hind : IsIndecomposable X)
    {a : α → ℝ} {b : β → ℝ} (h1 : X *ᵥ a = b) (h2 : Xᵀ *ᵥ b = a) :
    ∃ c : ℝ, (∀ j : α, a j = c) ∧ (∀ i : β, b i = c) := by
  by_cases hβ : Nonempty β
  · classical
    let f : β ⊕ α → ℝ := Sum.elim b a
    have hne : (Finset.univ : Finset (β ⊕ α)).Nonempty :=
      ⟨.inl hβ.some, Finset.mem_univ _⟩
    obtain ⟨z₀, _, hz₀⟩ := Finset.exists_max_image (Finset.univ : Finset (β ⊕ α)) f hne
    set c : ℝ := f z₀
    have hf_le : ∀ z : β ⊕ α, f z ≤ c := fun z ↦ hz₀ z (Finset.mem_univ z)
    have hconn : (supportGraph X).Connected :=
      supportGraph_connected_of_indecomposable hX hind
    have hstep : ∀ x y : β ⊕ α, (supportGraph X).Adj x y → f x = c → f y = c := by
      intro x y hadj hfx
      cases x with
      | inl i =>
        cases y with
        | inl _ => exact hadj.elim
        | inr j =>
          have hpos : 0 < X i j := lt_of_le_of_ne (hX.nonneg i j) (Ne.symm hadj)
          have hbi : b i = c := hfx
          have hbi' : ∑ k : α, X i k * a k = c := by
            have h1i := congrFun h1 i
            simpa only [Matrix.mulVec, dotProduct, hbi] using h1i
          have hsum_eq : ∑ k : α, X i k * (c - a k) = 0 := by
            calc ∑ k : α, X i k * (c - a k)
                = ∑ k : α, (X i k * c - X i k * a k) := by
                    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
              _ = (∑ k : α, X i k) * c - ∑ k : α, X i k * a k := by
                    rw [Finset.sum_sub_distrib, Finset.sum_mul]
              _ = 1 * c - c := by rw [hX.sum_row i, hbi']
              _ = 0 := by ring
          have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset α), 0 ≤ X i k * (c - a k) :=
            fun k _ ↦ mul_nonneg (hX.nonneg i k) (sub_nonneg.2 (hf_le (.inr k)))
          have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hsum_eq j
            (Finset.mem_univ j)
          have hca : c - a j = 0 := (mul_eq_zero.1 hj0).resolve_left (ne_of_gt hpos)
          change a j = c
          linarith
      | inr j =>
        cases y with
        | inr _ => exact hadj.elim
        | inl i =>
          have hpos : 0 < X i j := lt_of_le_of_ne (hX.nonneg i j) (Ne.symm hadj)
          have haj : a j = c := hfx
          have haj' : ∑ k : β, X k j * b k = c := by
            have h2j := congrFun h2 j
            simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, haj] using h2j
          have hsum_eq : ∑ k : β, X k j * (c - b k) = 0 := by
            calc ∑ k : β, X k j * (c - b k)
                = ∑ k : β, (X k j * c - X k j * b k) := by
                    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
              _ = (∑ k : β, X k j) * c - ∑ k : β, X k j * b k := by
                    rw [Finset.sum_sub_distrib, Finset.sum_mul]
              _ = 1 * c - c := by rw [hX.sum_col j, haj']
              _ = 0 := by ring
          have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset β), 0 ≤ X k j * (c - b k) :=
            fun k _ ↦ mul_nonneg (hX.nonneg k j) (sub_nonneg.2 (hf_le (.inl k)))
          have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hsum_eq i
            (Finset.mem_univ i)
          have hcb : c - b i = 0 := (mul_eq_zero.1 hi0).resolve_left (ne_of_gt hpos)
          change b i = c
          linarith
    have hall : ∀ z : β ⊕ α, f z = c := by
      intro z
      obtain ⟨p⟩ := hconn z₀ z
      have hwalk : ∀ {u v : β ⊕ α} (w : (supportGraph X).Walk u v), f u = c → f v = c := by
        intro u v w
        induction w with
        | nil => exact id
        | cons hadj _ ih => intro hu; exact ih (hstep _ _ hadj hu)
      exact hwalk p rfl
    exact ⟨c, fun j ↦ hall (.inr j), fun i ↦ hall (.inl i)⟩
  · have hα : ¬Nonempty α := by
      intro ⟨a₀⟩
      have hcard := hX.card_eq
      have h0 : Fintype.card β = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hβ)
      rw [h0] at hcard
      exact (Fintype.card_pos_iff.2 ⟨a₀⟩).ne' hcard.symm
    exact ⟨0, fun j ↦ (hα ⟨j⟩).elim, fun i ↦ (hβ ⟨i⟩).elim⟩

/-- Lemma `le:indecomposable` (1) (`main.tex:685-688`): if `X ∈ ℝ^{V × V}` is doubly stochastic
and indecomposable, and `X *ᵥ a = b` and `Xᵀ *ᵥ b = a`, then `a = b = c • 1` for some `c ∈ ℝ`. -/
theorem indecomposable_mulVec_const {V : Type*} [Fintype V]
    {X : Matrix V V ℝ} (hX : IsDoublyStochastic X) (hind : IsIndecomposable X)
    {a b : V → ℝ} (h1 : X *ᵥ a = b) (h2 : Xᵀ *ᵥ b = a) :
    ∃ c : ℝ, a = (fun _ ↦ c) ∧ b = (fun _ ↦ c) := by
  obtain ⟨c, ha, hb⟩ := indecomposable_mulVec_const_rect hX hind h1 h2
  exact ⟨c, funext ha, funext hb⟩

/-- Rectangular form of Lemma `le:indecomposable` (2): if `X` and `Y` are doubly stochastic
indecomposable matrices satisfying `X * M₁ = M₂ * Y` and `M₁ * Yᵀ = Xᵀ * M₂`, then `M₁` and
`M₂` have constant row sums `c` and constant column sums `d`. -/
theorem indecomposable_matrix_row_col_const_rect {V V' W W' : Type*}
    [Fintype V] [Fintype V'] [Fintype W] [Fintype W']
    {X : Matrix V' V ℝ} {Y : Matrix W' W ℝ}
    (hX : IsDoublyStochastic X) (hXind : IsIndecomposable X)
    (hY : IsDoublyStochastic Y) (hYind : IsIndecomposable Y)
    {M₁ : Matrix V W ℝ} {M₂ : Matrix V' W' ℝ}
    (hM1 : X * M₁ = M₂ * Y) (hM2 : M₁ * Yᵀ = Xᵀ * M₂) :
    (∃ c : ℝ, M₁ *ᵥ (fun _ ↦ 1) = (fun _ ↦ c) ∧ M₂ *ᵥ (fun _ ↦ 1) = (fun _ ↦ c)) ∧
    (∃ d : ℝ, M₁ᵀ *ᵥ (fun _ ↦ 1) = (fun _ ↦ d) ∧ M₂ᵀ *ᵥ (fun _ ↦ 1) = (fun _ ↦ d)) := by
  have hY1 : Y *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext w'; simp [Matrix.mulVec, dotProduct, hY.sum_row w']
  have hYT1 : Yᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext w; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hY.sum_col w]
  have hX1 : X *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext v'; simp [Matrix.mulVec, dotProduct, hX.sum_row v']
  have hXT1 : Xᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext v; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hX.sum_col v]
  constructor
  · have ha : X *ᵥ (M₁ *ᵥ (fun _ ↦ 1)) = M₂ *ᵥ (fun _ ↦ 1) := by
      rw [Matrix.mulVec_mulVec, hM1, ← Matrix.mulVec_mulVec, hY1]
    have hb : Xᵀ *ᵥ (M₂ *ᵥ (fun _ ↦ 1)) = M₁ *ᵥ (fun _ ↦ 1) := by
      rw [Matrix.mulVec_mulVec, ← hM2, ← Matrix.mulVec_mulVec, hYT1]
    obtain ⟨c, hc1, hc2⟩ := indecomposable_mulVec_const_rect hX hXind ha hb
    exact ⟨c, funext hc1, funext hc2⟩
  · have hM1T : M₁ᵀ * Xᵀ = Yᵀ * M₂ᵀ := by
      simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hM1
    have hM2T : Y * M₁ᵀ = M₂ᵀ * X := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose hM2
    have ha : Y *ᵥ (M₁ᵀ *ᵥ (fun _ ↦ 1)) = M₂ᵀ *ᵥ (fun _ ↦ 1) := by
      rw [Matrix.mulVec_mulVec, hM2T, ← Matrix.mulVec_mulVec, hX1]
    have hb : Yᵀ *ᵥ (M₂ᵀ *ᵥ (fun _ ↦ 1)) = M₁ᵀ *ᵥ (fun _ ↦ 1) := by
      rw [Matrix.mulVec_mulVec, ← hM1T, ← Matrix.mulVec_mulVec, hXT1]
    obtain ⟨d, hd1, hd2⟩ := indecomposable_mulVec_const_rect hY hYind ha hb
    exact ⟨d, funext hd1, funext hd2⟩

/-- Lemma `le:indecomposable` (2) (`main.tex:689-692`): square matrix version. -/
theorem indecomposable_matrix_row_col_const {V W : Type*} [Fintype V] [Fintype W]
    {X : Matrix V V ℝ} {Y : Matrix W W ℝ}
    (hX : IsDoublyStochastic X) (hXind : IsIndecomposable X)
    (hY : IsDoublyStochastic Y) (hYind : IsIndecomposable Y)
    {M₁ M₂ : Matrix V W ℝ}
    (hM1 : X * M₁ = M₂ * Y) (hM2 : M₁ * Yᵀ = Xᵀ * M₂) :
    (∃ c : ℝ, M₁ *ᵥ (fun _ ↦ 1) = (fun _ ↦ c) ∧ M₂ *ᵥ (fun _ ↦ 1) = (fun _ ↦ c)) ∧
    (∃ d : ℝ, M₁ᵀ *ᵥ (fun _ ↦ 1) = (fun _ ↦ d) ∧ M₂ᵀ *ᵥ (fun _ ↦ 1) = (fun _ ↦ d)) :=
  indecomposable_matrix_row_col_const_rect hX hXind hY hYind hM1 hM2

/-! ### Component decomposition helpers -/

/-- Sum over a subtype equals the full sum when the summand vanishes outside the predicate. -/
theorem sum_subtype_eq_sum_of_zero {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) (hzero : ∀ a, ¬p a → f a = 0) :
    (∑ a : {a : α // p a}, f a.1) = ∑ a : α, f a := by
  calc (∑ a : {a : α // p a}, f a.1)
      = ∑ a ∈ Finset.univ.filter p, f a :=
          (Finset.sum_subtype (Finset.univ.filter p)
            (fun a ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ a))) f).symm
    _ = ∑ a ∈ Finset.univ, f a := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
          rw [Finset.mem_filter] at ha
          exact hzero a (fun hp ↦ ha ⟨Finset.mem_univ a, hp⟩)

/-- Every connected component of the bipartite support graph of a doubly stochastic matrix yields
an indecomposable doubly stochastic block. -/
theorem block_doublyStochastic_and_indecomposable {α β : Type*} [Fintype α] [Fintype β]
    {X : Matrix β α ℝ} (hX : IsDoublyStochastic X)
    [DecidableEq (supportGraph X).ConnectedComponent]
    (comp : (supportGraph X).ConnectedComponent) :
    let V := {b : β // (supportGraph X).connectedComponentMk (.inl b) = comp}
    let W := {a : α // (supportGraph X).connectedComponentMk (.inr a) = comp}
    let Xc : Matrix V W ℝ := Matrix.of fun b a ↦ X b.1 a.1
    IsDoublyStochastic Xc ∧ IsIndecomposable Xc := by
  classical
  intro V W Xc
  have hzero_out : ∀ (b : β) (a : α),
      (supportGraph X).connectedComponentMk (.inl b) ≠
      (supportGraph X).connectedComponentMk (.inr a) → X b a = 0 := by
    intro b a hne
    by_contra hnz
    exact hne (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hnz))
  have hDS : IsDoublyStochastic Xc := by
    rw [isDoublyStochastic_iff]
    refine ⟨fun b a ↦ hX.nonneg b.1 a.1, fun b ↦ ?_, fun a ↦ ?_⟩
    · simp only [Xc, Matrix.of_apply]
      rw [sum_subtype_eq_sum_of_zero _ _ fun a ha ↦ hzero_out b.1 a (by rw [b.2]; exact Ne.symm ha)]
      exact hX.sum_row b.1
    · simp only [Xc, Matrix.of_apply]
      rw [sum_subtype_eq_sum_of_zero _ _ fun b hb ↦ hzero_out b a.1 (by rw [a.2]; exact hb)]
      exact hX.sum_col a.1
  have hInd : IsIndecomposable Xc := by
    rintro ⟨V₁, V₂, W₁, W₂, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, _, _, hVd, hVu, hWd, hWu, h12, h21⟩
    have hreach : (supportGraph X).Reachable (.inl b₁.1) (.inl b₂.1) :=
      SimpleGraph.ConnectedComponent.exact (b₁.2.trans b₂.2.symm)
    obtain ⟨p⟩ := hreach
    let inSide1 : ∀ z : β ⊕ α, (supportGraph X).connectedComponentMk z = comp → Prop
      | .inl b, hb => ⟨b, hb⟩ ∈ V₁
      | .inr a, ha => ⟨a, ha⟩ ∈ W₁
    have hstep : ∀ {u v : β ⊕ α} (hadj : (supportGraph X).Adj u v)
        (hu : (supportGraph X).connectedComponentMk u = comp)
        (hv : (supportGraph X).connectedComponentMk v = comp),
        inSide1 u hu → inSide1 v hv := by
      intro u v hadj hu hv h1
      cases u with
      | inl b =>
        cases v with
        | inl _ => exact hadj.elim
        | inr a =>
          have hmem : (⟨a, hv⟩ : W) ∈ W₁ ∪ W₂ := by rw [hWu]; trivial
          rcases hmem with h | h
          · exact h
          · exact (hadj (h12 ⟨b, hu⟩ h1 ⟨a, hv⟩ h)).elim
      | inr a =>
        cases v with
        | inr _ => exact hadj.elim
        | inl b =>
          have hmem : (⟨b, hv⟩ : V) ∈ V₁ ∪ V₂ := by rw [hVu]; trivial
          rcases hmem with h | h
          · exact h
          · exact (hadj (h21 ⟨b, hv⟩ h ⟨a, hu⟩ h1)).elim
    have hwalk : ∀ {u v : β ⊕ α} (w : (supportGraph X).Walk u v)
        (hu : (supportGraph X).connectedComponentMk u = comp)
        (hv : (supportGraph X).connectedComponentMk v = comp),
        inSide1 u hu → inSide1 v hv := by
      intro u v w
      induction w with
      | nil => intro _ _ h; exact h
      | cons hadj _ ih =>
        intro hu hv h1
        have hmid : (supportGraph X).connectedComponentMk _ = comp :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj.symm)).trans hu
        exact ih hmid hv (hstep hadj hu hmid h1)
    have hb₂_in_V₁ : b₂ ∈ V₁ := hwalk p b₁.2 b₂.2 hb₁
    exact Set.disjoint_left.1 hVd hb₂_in_V₁ hb₂
  exact ⟨hDS, hInd⟩

/-- Expressing `Nat.card` of a subtype as a real sum of indicators. -/
theorem card_subtype_eq_sum_indicator {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    (Nat.card {a : α // p a} : ℝ) = ∑ a : α, if p a then (1 : ℝ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finset.sum_boole]

/-- Summing a `0`/`1` indicator over a subtype `{a // p a}` counts `{a // p a ∧ q a}`. -/
theorem sum_subtype_indicator {α : Type*} [Fintype α] (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (∑ a : {a : α // p a}, if q a.1 then (1 : ℝ) else 0) =
      (Nat.card {a : α // p a ∧ q a} : ℝ) := by
  rw [card_subtype_eq_sum_indicator]
  rw [← sum_subtype_eq_sum_of_zero p (fun a ↦ if p a ∧ q a then (1 : ℝ) else 0)]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [a.2]
  · intro a ha; simp [ha]

/-! ### Theorem `le:digraph`: `(1) → (3)` -/

/-- Theorem `le:digraph`, `(1) → (3)` (`main.tex:700-711`): fractional isomorphism implies the
existence of a common equitable partition. -/
theorem fractionalIso_imp_commonEquitablePartition {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : FractionalIso A B) : HasCommonEquitablePartition A B := by
  classical
  rw [fractionalIso_iff] at h
  rcases h with ⟨X, Y, hX, hY, hinter⟩
  let I := (supportGraph X).ConnectedComponent
  let J := (supportGraph Y).ConnectedComponent
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let pA : α → Fin (Fintype.card I) := fun a ↦ eI ((supportGraph X).connectedComponentMk (.inr a))
  let pB : β → Fin (Fintype.card I) := fun b ↦ eI ((supportGraph X).connectedComponentMk (.inl b))
  let qA : Constraint A → Fin (Fintype.card J) :=
    fun c ↦ eJ ((supportGraph Y).connectedComponentMk (.inr c))
  let qB : Constraint B → Fin (Fintype.card J) :=
    fun c ↦ eJ ((supportGraph Y).connectedComponentMk (.inl c))
  have hzeroX : ∀ (b : β) (a : α),
      (supportGraph X).connectedComponentMk (.inl b) ≠
      (supportGraph X).connectedComponentMk (.inr a) → X b a = 0 := by
    intro b a hne
    by_contra hnz
    exact hne (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hnz))
  have hzeroY : ∀ (cB : Constraint B) (cA : Constraint A),
      (supportGraph Y).connectedComponentMk (.inl cB) ≠
      (supportGraph Y).connectedComponentMk (.inr cA) → Y cB cA = 0 := by
    intro cB cA hne
    by_contra hnz
    exact hne (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hnz))
  have hblock : ∀ (ℓ : Label σ) (i : Fin (Fintype.card I)) (j : Fin (Fintype.card J)),
      (∃ c : ℕ,
        (∀ a : α, pA a = i →
          Nat.card {ca : Constraint A // qA ca = j ∧ labelMatrix A a ca = ℓ} = c) ∧
        (∀ b : β, pB b = i →
          Nat.card {cb : Constraint B // qB cb = j ∧ labelMatrix B b cb = ℓ} = c)) ∧
      (∃ d : ℕ,
        (∀ ca : Constraint A, qA ca = j →
          Nat.card {a : α // pA a = i ∧ labelMatrix A a ca = ℓ} = d) ∧
        (∀ cb : Constraint B, qB cb = j →
          Nat.card {b : β // pB b = i ∧ labelMatrix B b cb = ℓ} = d)) := by
    intro ℓ i j
    set ci := eI.symm i
    set cj := eJ.symm j
    let Vi := {b : β // (supportGraph X).connectedComponentMk (.inl b) = ci}
    let Wi := {a : α // (supportGraph X).connectedComponentMk (.inr a) = ci}
    let Vj := {cb : Constraint B // (supportGraph Y).connectedComponentMk (.inl cb) = cj}
    let Wj := {ca : Constraint A // (supportGraph Y).connectedComponentMk (.inr ca) = cj}
    let Xi : Matrix Vi Wi ℝ := Matrix.of fun b a ↦ X b.1 a.1
    let Yj : Matrix Vj Wj ℝ := Matrix.of fun cb ca ↦ Y cb.1 ca.1
    let M₁ : Matrix Wi Wj ℝ := Matrix.of fun a ca ↦ incidenceMatrix A ℓ a.1 ca.1
    let M₂ : Matrix Vi Vj ℝ := Matrix.of fun b cb ↦ incidenceMatrix B ℓ b.1 cb.1
    have ⟨hXiDS, hXiInd⟩ := block_doublyStochastic_and_indecomposable hX ci
    have ⟨hYjDS, hYjInd⟩ := block_doublyStochastic_and_indecomposable hY cj
    have hM1 : Xi * M₁ = M₂ * Yj := by
      ext b ca
      have hfull := congrFun (congrFun (hinter ℓ).1 b.1) ca.1
      simp only [Matrix.mul_apply, Xi, Yj, M₁, M₂, Matrix.of_apply] at hfull ⊢
      have hL : (∑ a : Wi, X b.1 a.1 * incidenceMatrix A ℓ a.1 ca.1) =
          ∑ a : α, X b.1 a * incidenceMatrix A ℓ a ca.1 :=
        sum_subtype_eq_sum_of_zero
          (fun a ↦ (supportGraph X).connectedComponentMk (.inr a) = ci)
          (fun a ↦ X b.1 a * incidenceMatrix A ℓ a ca.1)
          fun a ha ↦ by rw [hzeroX b.1 a (by rw [b.2]; exact Ne.symm ha), zero_mul]
      have hR : (∑ cb : Vj, incidenceMatrix B ℓ b.1 cb.1 * Y cb.1 ca.1) =
          ∑ cb : Constraint B, incidenceMatrix B ℓ b.1 cb * Y cb ca.1 :=
        sum_subtype_eq_sum_of_zero
          (fun cb ↦ (supportGraph Y).connectedComponentMk (.inl cb) = cj)
          (fun cb ↦ incidenceMatrix B ℓ b.1 cb * Y cb ca.1)
          fun cb hcb ↦ by rw [hzeroY cb ca.1 (by rw [ca.2]; exact hcb), mul_zero]
      exact hL.trans (hfull.trans hR.symm)
    have hM2 : M₁ * Yjᵀ = Xiᵀ * M₂ := by
      ext a cb
      have hfull := congrFun (congrFun (hinter ℓ).2 a.1) cb.1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Xi, Yj, M₁, M₂,
        Matrix.of_apply] at hfull ⊢
      have hL : (∑ ca : Wj, incidenceMatrix A ℓ a.1 ca.1 * Y cb.1 ca.1) =
          ∑ ca : Constraint A, incidenceMatrix A ℓ a.1 ca * Y cb.1 ca :=
        sum_subtype_eq_sum_of_zero
          (fun ca ↦ (supportGraph Y).connectedComponentMk (.inr ca) = cj)
          (fun ca ↦ incidenceMatrix A ℓ a.1 ca * Y cb.1 ca)
          fun ca hca ↦ by rw [hzeroY cb.1 ca (by rw [cb.2]; exact Ne.symm hca), mul_zero]
      have hR : (∑ b : Vi, X b.1 a.1 * incidenceMatrix B ℓ b.1 cb.1) =
          ∑ b : β, X b a.1 * incidenceMatrix B ℓ b cb.1 :=
        sum_subtype_eq_sum_of_zero
          (fun b ↦ (supportGraph X).connectedComponentMk (.inl b) = ci)
          (fun b ↦ X b a.1 * incidenceMatrix B ℓ b cb.1)
          fun b hb ↦ by rw [hzeroX b a.1 (by rw [a.2]; exact hb), zero_mul]
      exact hL.trans (hfull.trans hR.symm)
    obtain ⟨⟨cR, hc1, hc2⟩, ⟨dR, hd1, hd2⟩⟩ :=
      indecomposable_matrix_row_col_const_rect hXiDS hXiInd hYjDS hYjInd hM1 hM2
    have hM1_row : ∀ a : Wi,
        (Nat.card {ca : Constraint A // qA ca = j ∧ labelMatrix A a.1 ca = ℓ} : ℝ) = cR := by
      intro a
      have h1 := congrFun hc1 a
      simp only [Matrix.mulVec, dotProduct, M₁, Matrix.of_apply, mul_one] at h1
      have hsum : (∑ ca : Wj, incidenceMatrix A ℓ a.1 ca.1) =
          (Nat.card {ca : Constraint A // qA ca = j ∧ labelMatrix A a.1 ca = ℓ} : ℝ) := by
        simp_rw [incidenceMatrix_apply]
        have hq : ∀ ca : Constraint A,
            ((supportGraph Y).connectedComponentMk (.inr ca) = cj) ↔ qA ca = j :=
          fun ca ↦ ⟨fun h ↦ by simp [qA, h, cj], fun h ↦ eJ.injective (by simpa [qA, cj] using h)⟩
        have hs := sum_subtype_indicator
          (fun ca : Constraint A ↦ (supportGraph Y).connectedComponentMk (.inr ca) = cj)
          (fun ca : Constraint A ↦ labelMatrix A a.1 ca = ℓ)
        refine (Finset.sum_congr rfl fun ca _ ↦ ?_).trans (hs.trans ?_)
        · split_ifs <;> rfl
        · congr 1
          exact Nat.card_congr (Equiv.subtypeEquivRight fun ca ↦ and_congr_left' (hq ca))
      exact hsum.symm.trans h1
    have hM2_row : ∀ b : Vi,
        (Nat.card {cb : Constraint B // qB cb = j ∧ labelMatrix B b.1 cb = ℓ} : ℝ) = cR := by
      intro b
      have h2 := congrFun hc2 b
      simp only [Matrix.mulVec, dotProduct, M₂, Matrix.of_apply, mul_one] at h2
      have hsum : (∑ cb : Vj, incidenceMatrix B ℓ b.1 cb.1) =
          (Nat.card {cb : Constraint B // qB cb = j ∧ labelMatrix B b.1 cb = ℓ} : ℝ) := by
        simp_rw [incidenceMatrix_apply]
        have hq : ∀ cb : Constraint B,
            ((supportGraph Y).connectedComponentMk (.inl cb) = cj) ↔ qB cb = j :=
          fun cb ↦ ⟨fun h ↦ by simp [qB, h, cj], fun h ↦ eJ.injective (by simpa [qB, cj] using h)⟩
        have hs := sum_subtype_indicator
          (fun cb : Constraint B ↦ (supportGraph Y).connectedComponentMk (.inl cb) = cj)
          (fun cb : Constraint B ↦ labelMatrix B b.1 cb = ℓ)
        refine (Finset.sum_congr rfl fun cb _ ↦ ?_).trans (hs.trans ?_)
        · split_ifs <;> rfl
        · congr 1
          exact Nat.card_congr (Equiv.subtypeEquivRight fun cb ↦ and_congr_left' (hq cb))
      exact hsum.symm.trans h2
    have hM1_col : ∀ ca : Wj,
        (Nat.card {a : α // pA a = i ∧ labelMatrix A a ca.1 = ℓ} : ℝ) = dR := by
      intro ca
      have h1 := congrFun hd1 ca
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M₁, Matrix.of_apply,
        mul_one] at h1
      have hsum : (∑ a : Wi, incidenceMatrix A ℓ a.1 ca.1) =
          (Nat.card {a : α // pA a = i ∧ labelMatrix A a ca.1 = ℓ} : ℝ) := by
        simp_rw [incidenceMatrix_apply]
        have hp : ∀ a : α,
            ((supportGraph X).connectedComponentMk (.inr a) = ci) ↔ pA a = i :=
          fun a ↦ ⟨fun h ↦ by simp [pA, h, ci], fun h ↦ eI.injective (by simpa [pA, ci] using h)⟩
        have hs := sum_subtype_indicator
          (fun a : α ↦ (supportGraph X).connectedComponentMk (.inr a) = ci)
          (fun a : α ↦ labelMatrix A a ca.1 = ℓ)
        refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (hs.trans ?_)
        · split_ifs <;> rfl
        · congr 1
          exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ and_congr_left' (hp a))
      exact hsum.symm.trans h1
    have hM2_col : ∀ cb : Vj,
        (Nat.card {b : β // pB b = i ∧ labelMatrix B b cb.1 = ℓ} : ℝ) = dR := by
      intro cb
      have h2 := congrFun hd2 cb
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M₂, Matrix.of_apply,
        mul_one] at h2
      have hsum : (∑ b : Vi, incidenceMatrix B ℓ b.1 cb.1) =
          (Nat.card {b : β // pB b = i ∧ labelMatrix B b cb.1 = ℓ} : ℝ) := by
        simp_rw [incidenceMatrix_apply]
        have hp : ∀ b : β,
            ((supportGraph X).connectedComponentMk (.inl b) = ci) ↔ pB b = i :=
          fun b ↦ ⟨fun h ↦ by simp [pB, h, ci], fun h ↦ eI.injective (by simpa [pB, ci] using h)⟩
        have hs := sum_subtype_indicator
          (fun b : β ↦ (supportGraph X).connectedComponentMk (.inl b) = ci)
          (fun b : β ↦ labelMatrix B b cb.1 = ℓ)
        refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (hs.trans ?_)
        · split_ifs <;> rfl
        · congr 1
          exact Nat.card_congr (Equiv.subtypeEquivRight fun b ↦ and_congr_left' (hp b))
      exact hsum.symm.trans h2
    constructor
    · by_cases hne : Nonempty Wi
      · refine ⟨Nat.card {ca : Constraint A // qA ca = j ∧ labelMatrix A hne.some.1 ca = ℓ},
          fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · have ha' : (supportGraph X).connectedComponentMk (.inr a) = ci :=
            eI.injective (by simpa [pA, ci] using ha)
          exact_mod_cast (hM1_row ⟨a, ha'⟩).trans (hM1_row hne.some).symm
        · have hb' : (supportGraph X).connectedComponentMk (.inl b) = ci :=
            eI.injective (by simpa [pB, ci] using hb)
          exact_mod_cast (hM2_row ⟨b, hb'⟩).trans (hM1_row hne.some).symm
      · have hneV : ¬Nonempty Vi := by
          intro hV
          have hcard := hXiDS.card_eq
          have h0 : Fintype.card Wi = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hne)
          rw [h0] at hcard
          exact (Fintype.card_pos_iff.2 hV).ne' hcard
        refine ⟨0, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · exact (hne ⟨⟨a, eI.injective (by simpa [pA, ci] using ha)⟩⟩).elim
        · exact (hneV ⟨⟨b, eI.injective (by simpa [pB, ci] using hb)⟩⟩).elim
    · by_cases hne : Nonempty Wj
      · refine ⟨Nat.card {a : α // pA a = i ∧ labelMatrix A a hne.some.1 = ℓ},
          fun ca hca ↦ ?_, fun cb hcb ↦ ?_⟩
        · have hca' : (supportGraph Y).connectedComponentMk (.inr ca) = cj :=
            eJ.injective (by simpa [qA, cj] using hca)
          exact_mod_cast (hM1_col ⟨ca, hca'⟩).trans (hM1_col hne.some).symm
        · have hcb' : (supportGraph Y).connectedComponentMk (.inl cb) = cj :=
            eJ.injective (by simpa [qB, cj] using hcb)
          exact_mod_cast (hM2_col ⟨cb, hcb'⟩).trans (hM1_col hne.some).symm
      · have hneV : ¬Nonempty Vj := by
          intro hV
          have hcard := hYjDS.card_eq
          have h0 : Fintype.card Wj = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hne)
          rw [h0] at hcard
          exact (Fintype.card_pos_iff.2 hV).ne' hcard
        refine ⟨0, fun ca hca ↦ ?_, fun cb hcb ↦ ?_⟩
        · exact (hne ⟨⟨ca, eJ.injective (by simpa [qA, cj] using hca)⟩⟩).elim
        · exact (hneV ⟨⟨cb, eJ.injective (by simpa [qB, cj] using hcb)⟩⟩).elim
  let cP : Label σ → Fin (Fintype.card I) → Fin (Fintype.card J) → ℕ :=
    fun ℓ i j ↦ (hblock ℓ i j).1.choose
  let dP : Label σ → Fin (Fintype.card J) → Fin (Fintype.card I) → ℕ :=
    fun ℓ j i ↦ (hblock ℓ i j).2.choose
  let PA : EquitablePartition A (Fin (Fintype.card I)) (Fin (Fintype.card J)) :=
    { elemClass := pA
      constrClass := qA
      cParam := cP
      dParam := dP
      eq_cParam := fun i a ha ℓ j ↦ (hblock ℓ i j).1.choose_spec.1 a ha
      eq_dParam := fun j ca hca ℓ i ↦ (hblock ℓ i j).2.choose_spec.1 ca hca }
  let PB : EquitablePartition B (Fin (Fintype.card I)) (Fin (Fintype.card J)) :=
    { elemClass := pB
      constrClass := qB
      cParam := cP
      dParam := dP
      eq_cParam := fun i b hb ℓ j ↦ (hblock ℓ i j).1.choose_spec.2 b hb
      eq_dParam := fun j cb hcb ℓ i ↦ (hblock ℓ i j).2.choose_spec.2 cb hcb }
  rw [hasCommonEquitablePartition_iff]
  refine ⟨Fintype.card I, Fintype.card J, PA, PB, rfl, rfl, fun i ↦ ?_, fun j ↦ ?_⟩
  · have ⟨hXiDS, _⟩ := block_doublyStochastic_and_indecomposable hX (eI.symm i)
    have hcard := hXiDS.card_eq
    have heA : {a : α // pA a = i} ≃
        {a : α // (supportGraph X).connectedComponentMk (.inr a) = eI.symm i} :=
      Equiv.subtypeEquivRight fun a ↦
        ⟨fun h ↦ eI.injective (by simpa [pA] using h), fun h ↦ by simp [pA, h]⟩
    have heB : {b : β // pB b = i} ≃
        {b : β // (supportGraph X).connectedComponentMk (.inl b) = eI.symm i} :=
      Equiv.subtypeEquivRight fun b ↦
        ⟨fun h ↦ eI.injective (by simpa [pB] using h), fun h ↦ by simp [pB, h]⟩
    rw [Nat.card_congr heA, Nat.card_congr heB, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact hcard.symm
  · have ⟨hYjDS, _⟩ := block_doublyStochastic_and_indecomposable hY (eJ.symm j)
    have hcard := hYjDS.card_eq
    have heA : {c : Constraint A // qA c = j} ≃
        {c : Constraint A // (supportGraph Y).connectedComponentMk (.inr c) = eJ.symm j} :=
      Equiv.subtypeEquivRight fun c ↦
        ⟨fun h ↦ eJ.injective (by simpa [qA] using h), fun h ↦ by simp [qA, h]⟩
    have heB : {c : Constraint B // qB c = j} ≃
        {c : Constraint B // (supportGraph Y).connectedComponentMk (.inl c) = eJ.symm j} :=
      Equiv.subtypeEquivRight fun c ↦
        ⟨fun h ↦ eJ.injective (by simpa [qB] using h), fun h ↦ by simp [qB, h]⟩
    rw [Nat.card_congr heA, Nat.card_congr heB, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact hcard.symm

/-! ### Theorem `le:digraph`: `(3) → (1)` -/

/-- Double-counting identity for an equitable partition: `|P_i| * c^ℓ_{i, j} = |Q_j| * d^ℓ_{j, i}`.
-/
theorem EquitablePartition.double_count {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} [Fintype α] {A : RelStruct σ α} {ι κ : Type*}
    (P : EquitablePartition A ι κ) (ℓ : Label σ) (i : ι) (j : κ) :
    Nat.card {a : α // P.elemClass a = i} * P.cParam ℓ i j =
      Nat.card {c : Constraint A // P.constrClass c = j} * P.dParam ℓ j i := by
  classical
  have hlhs :
      Nat.card {p : α × Constraint A //
        P.elemClass p.1 = i ∧ P.constrClass p.2 = j ∧ labelMatrix A p.1 p.2 = ℓ} =
      Nat.card {a : α // P.elemClass a = i} * P.cParam ℓ i j := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    have hsum : (Finset.univ.filter fun p : α × Constraint A ↦
        P.elemClass p.1 = i ∧ P.constrClass p.2 = j ∧ labelMatrix A p.1 p.2 = ℓ).card =
        ∑ a ∈ Finset.univ.filter (fun a : α ↦ P.elemClass a = i),
          (Finset.univ.filter fun c : Constraint A ↦
            P.constrClass c = j ∧ labelMatrix A a c = ℓ).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun x hx ↦ ?_)
      · simp_all
      · cases p₁; cases p₂; cases h; rfl
      · exact ⟨(x.1, x.2), by simp_all, rfl⟩
    rw [hsum]
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : α ↦ P.elemClass a = i),
        (Finset.univ.filter fun c : Constraint A ↦
          P.constrClass c = j ∧ labelMatrix A a c = ℓ).card = P.cParam ℓ i j := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [← P.eq_cParam i a ha.2 ℓ j, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hrhs :
      Nat.card {p : α × Constraint A //
        P.elemClass p.1 = i ∧ P.constrClass p.2 = j ∧ labelMatrix A p.1 p.2 = ℓ} =
      Nat.card {c : Constraint A // P.constrClass c = j} * P.dParam ℓ j i := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    have hsum : (Finset.univ.filter fun p : α × Constraint A ↦
        P.elemClass p.1 = i ∧ P.constrClass p.2 = j ∧ labelMatrix A p.1 p.2 = ℓ).card =
        ∑ c ∈ Finset.univ.filter (fun c : Constraint A ↦ P.constrClass c = j),
          (Finset.univ.filter fun a : α ↦
            P.elemClass a = i ∧ labelMatrix A a c = ℓ).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun x hx ↦ ?_)
      · simp_all
      · cases p₁; cases p₂; cases h; rfl
      · exact ⟨(x.2, x.1), by simp_all, rfl⟩
    rw [hsum]
    have hconst : ∀ c ∈ Finset.univ.filter (fun c : Constraint A ↦ P.constrClass c = j),
        (Finset.univ.filter fun a : α ↦
          P.elemClass a = i ∧ labelMatrix A a c = ℓ).card = P.dParam ℓ j i := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [← P.eq_dParam j c hc.2 ℓ i, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  exact hlhs.symm.trans hrhs

/-- Theorem `le:digraph`, `(3) → (1)` (`main.tex:736-755`): a common equitable partition implies
fractional isomorphism. -/
theorem commonEquitablePartition_imp_fractionalIso {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : HasCommonEquitablePartition A B) : FractionalIso A B := by
  classical
  rw [hasCommonEquitablePartition_iff] at h
  rcases h with ⟨n, m, PA, PB, hcEq, hdEq, hPcard, hQcard⟩
  let sP : Fin n → ℝ := fun i ↦ (Nat.card {a : α // PA.elemClass a = i} : ℝ)
  let sQ : Fin m → ℝ := fun j ↦ (Nat.card {c : Constraint A // PA.constrClass c = j} : ℝ)
  let X : Matrix β α ℝ :=
    Matrix.of fun b a ↦ if PB.elemClass b = PA.elemClass a then 1 / sP (PA.elemClass a) else 0
  let Y : Matrix (Constraint B) (Constraint A) ℝ :=
    Matrix.of fun cb ca ↦ if PB.constrClass cb = PA.constrClass ca then
      1 / sQ (PA.constrClass ca) else 0
  have hsP_pos_A : ∀ a : α, 0 < sP (PA.elemClass a) := fun a ↦ by
    dsimp only [sP]
    exact_mod_cast (Nat.card_pos_iff (α := {a' : α // PA.elemClass a' = PA.elemClass a})).2
      ⟨⟨⟨a, rfl⟩⟩, inferInstance⟩
  have hsP_pos_B : ∀ b : β, 0 < sP (PB.elemClass b) := fun b ↦ by
    have hpos : 0 < Nat.card {b' : β // PB.elemClass b' = PB.elemClass b} :=
      Nat.card_pos_iff.2 ⟨⟨⟨b, rfl⟩⟩, inferInstance⟩
    rw [← hPcard] at hpos
    dsimp only [sP]
    exact_mod_cast hpos
  have hsQ_pos_A : ∀ c : Constraint A, 0 < sQ (PA.constrClass c) := fun c ↦ by
    dsimp only [sQ]
    exact_mod_cast (Nat.card_pos_iff (α := {c' : Constraint A //
      PA.constrClass c' = PA.constrClass c})).2 ⟨⟨⟨c, rfl⟩⟩, inferInstance⟩
  have hsQ_pos_B : ∀ c : Constraint B, 0 < sQ (PB.constrClass c) := fun c ↦ by
    have hpos : 0 < Nat.card {c' : Constraint B // PB.constrClass c' = PB.constrClass c} :=
      Nat.card_pos_iff.2 ⟨⟨⟨c, rfl⟩⟩, inferInstance⟩
    rw [← hQcard] at hpos
    dsimp only [sQ]
    exact_mod_cast hpos
  have hX : IsDoublyStochastic X := by
    rw [isDoublyStochastic_iff]
    refine ⟨fun b a ↦ ?_, fun b ↦ ?_, fun a ↦ ?_⟩
    · simp only [X, Matrix.of_apply]
      split_ifs
      · positivity
      · exact le_rfl
    · simp only [X, Matrix.of_apply]
      have hrewrite : ∀ a : α,
          (if PB.elemClass b = PA.elemClass a then 1 / sP (PA.elemClass a) else 0) =
          (if PA.elemClass a = PB.elemClass b then (1 : ℝ) else 0) * (1 / sP (PB.elemClass b)) := by
        intro a; split_ifs with h1 h2 <;> simp_all
      simp_rw [hrewrite, ← Finset.sum_mul, ← card_subtype_eq_sum_indicator]
      have hne : sP (PB.elemClass b) ≠ 0 := ne_of_gt (hsP_pos_B b)
      change sP (PB.elemClass b) * (1 / sP (PB.elemClass b)) = 1
      field_simp [hne]
    · simp only [X, Matrix.of_apply]
      have hrewrite : ∀ b : β,
          (if PB.elemClass b = PA.elemClass a then 1 / sP (PA.elemClass a) else 0) =
          (if PB.elemClass b = PA.elemClass a then (1 : ℝ) else 0) * (1 / sP (PA.elemClass a)) := by
        intro b; split_ifs <;> simp
      simp_rw [hrewrite, ← Finset.sum_mul, ← card_subtype_eq_sum_indicator, ← hPcard]
      have hne : sP (PA.elemClass a) ≠ 0 := ne_of_gt (hsP_pos_A a)
      change sP (PA.elemClass a) * (1 / sP (PA.elemClass a)) = 1
      field_simp [hne]
  have hY : IsDoublyStochastic Y := by
    rw [isDoublyStochastic_iff]
    refine ⟨fun cb ca ↦ ?_, fun cb ↦ ?_, fun ca ↦ ?_⟩
    · simp only [Y, Matrix.of_apply]
      split_ifs
      · positivity
      · exact le_rfl
    · simp only [Y, Matrix.of_apply]
      have hrewrite : ∀ ca : Constraint A,
          (if PB.constrClass cb = PA.constrClass ca then 1 / sQ (PA.constrClass ca) else 0) =
          (if PA.constrClass ca = PB.constrClass cb then (1 : ℝ) else 0) *
            (1 / sQ (PB.constrClass cb)) := by
        intro ca; split_ifs with h1 h2 <;> simp_all
      simp_rw [hrewrite, ← Finset.sum_mul, ← card_subtype_eq_sum_indicator]
      have hne : sQ (PB.constrClass cb) ≠ 0 := ne_of_gt (hsQ_pos_B cb)
      change sQ (PB.constrClass cb) * (1 / sQ (PB.constrClass cb)) = 1
      field_simp [hne]
    · simp only [Y, Matrix.of_apply]
      have hrewrite : ∀ cb : Constraint B,
          (if PB.constrClass cb = PA.constrClass ca then 1 / sQ (PA.constrClass ca) else 0) =
          (if PB.constrClass cb = PA.constrClass ca then (1 : ℝ) else 0) *
            (1 / sQ (PA.constrClass ca)) := by
        intro cb; split_ifs <;> simp
      simp_rw [hrewrite, ← Finset.sum_mul, ← card_subtype_eq_sum_indicator, ← hQcard]
      have hne : sQ (PA.constrClass ca) ≠ 0 := ne_of_gt (hsQ_pos_A ca)
      change sQ (PA.constrClass ca) * (1 / sQ (PA.constrClass ca)) = 1
      field_simp [hne]
  rw [fractionalIso_iff]
  refine ⟨X, Y, hX, hY, fun ℓ ↦ ⟨?_, ?_⟩⟩
  · ext b ca
    set i := PB.elemClass b
    set j := PA.constrClass ca
    have hdc : sP i * (PA.cParam ℓ i j : ℝ) = sQ j * (PA.dParam ℓ j i : ℝ) := by
      dsimp only [sP, sQ]
      exact_mod_cast PA.double_count ℓ i j
    simp only [Matrix.mul_apply, X, Y, Matrix.of_apply]
    have hlhs :
        ∑ a : α, (if PB.elemClass b = PA.elemClass a then 1 / sP (PA.elemClass a) else 0) *
          incidenceMatrix A ℓ a ca =
        (PA.dParam ℓ j i : ℝ) / sP i := by
      have hrew : ∀ a : α,
          (if PB.elemClass b = PA.elemClass a then 1 / sP (PA.elemClass a) else 0) *
            incidenceMatrix A ℓ a ca =
          (if PA.elemClass a = i ∧ labelMatrix A a ca = ℓ then (1 : ℝ) else 0) * (1 / sP i) := by
        intro a
        rw [incidenceMatrix_apply]
        by_cases h1 : PA.elemClass a = i <;> by_cases h2 : labelMatrix A a ca = ℓ
        · simp [i, h1, h2]
        · simp [h1, h2]
        · have h1' : PB.elemClass b ≠ PA.elemClass a := fun heq ↦ h1 heq.symm
          simp [h1, h1', h2]
        · have h1' : PB.elemClass b ≠ PA.elemClass a := fun heq ↦ h1 heq.symm
          simp [h1, h1', h2]
      simp_rw [hrew, ← Finset.sum_mul, ← card_subtype_eq_sum_indicator]
      rw [PA.eq_dParam j ca rfl ℓ i, mul_one_div]
    have hrhs :
        ∑ cb : Constraint B, incidenceMatrix B ℓ b cb *
          (if PB.constrClass cb = PA.constrClass ca then 1 / sQ (PA.constrClass ca) else 0) =
        (PB.cParam ℓ i j : ℝ) / sQ j := by
      have hrew : ∀ cb : Constraint B,
          incidenceMatrix B ℓ b cb *
            (if PB.constrClass cb = PA.constrClass ca then 1 / sQ (PA.constrClass ca) else 0) =
          (if PB.constrClass cb = j ∧ labelMatrix B b cb = ℓ then (1 : ℝ) else 0) * (1 / sQ j) := by
        intro cb
        rw [incidenceMatrix_apply]
        by_cases h1 : PB.constrClass cb = j <;> by_cases h2 : labelMatrix B b cb = ℓ
        · simp [j, h1, h2]
        · simp [h1, h2]
        · simp [j, h1, h2]
        · simp [j, h1, h2]
      simp_rw [hrew, ← Finset.sum_mul, ← card_subtype_eq_sum_indicator]
      rw [PB.eq_cParam i b rfl ℓ j, mul_one_div]
    rw [hlhs, hrhs, ← hcEq]
    have hi : sP i ≠ 0 := ne_of_gt (hsP_pos_B b)
    have hj : sQ j ≠ 0 := ne_of_gt (hsQ_pos_A ca)
    field_simp [hi, hj]
    linarith
  · ext a cb
    set i := PA.elemClass a
    set j := PB.constrClass cb
    have hdc : sP i * (PA.cParam ℓ i j : ℝ) = sQ j * (PA.dParam ℓ j i : ℝ) := by
      dsimp only [sP, sQ]
      exact_mod_cast PA.double_count ℓ i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Y, Matrix.of_apply]
    have hlhs :
        ∑ ca : Constraint A, incidenceMatrix A ℓ a ca *
          (if PB.constrClass cb = PA.constrClass ca then 1 / sQ (PA.constrClass ca) else 0) =
        (PA.cParam ℓ i j : ℝ) / sQ j := by
      have hrew : ∀ ca : Constraint A,
          incidenceMatrix A ℓ a ca *
            (if PB.constrClass cb = PA.constrClass ca then 1 / sQ (PA.constrClass ca) else 0) =
          (if PA.constrClass ca = j ∧ labelMatrix A a ca = ℓ then (1 : ℝ) else 0) * (1 / sQ j) := by
        intro ca
        rw [incidenceMatrix_apply]
        by_cases h1 : PA.constrClass ca = j <;> by_cases h2 : labelMatrix A a ca = ℓ
        · simp [j, h1, h2]
        · simp [h1, h2]
        · have h1' : PB.constrClass cb ≠ PA.constrClass ca := fun heq ↦ h1 heq.symm
          simp [h1, h1', h2]
        · have h1' : PB.constrClass cb ≠ PA.constrClass ca := fun heq ↦ h1 heq.symm
          simp [h1, h1', h2]
      simp_rw [hrew, ← Finset.sum_mul, ← card_subtype_eq_sum_indicator]
      rw [PA.eq_cParam i a rfl ℓ j, mul_one_div]
    have hrhs :
        ∑ b : β, (if PB.elemClass b = PA.elemClass a then 1 / sP (PA.elemClass a) else 0) *
          incidenceMatrix B ℓ b cb =
        (PB.dParam ℓ j i : ℝ) / sP i := by
      have hrew : ∀ b : β,
          (if PB.elemClass b = PA.elemClass a then 1 / sP (PA.elemClass a) else 0) *
            incidenceMatrix B ℓ b cb =
          (if PB.elemClass b = i ∧ labelMatrix B b cb = ℓ then (1 : ℝ) else 0) * (1 / sP i) := by
        intro b
        rw [incidenceMatrix_apply]
        by_cases h1 : PB.elemClass b = i <;> by_cases h2 : labelMatrix B b cb = ℓ
        · simp [i, h1, h2]
        · simp [h1, h2]
        · simp [i, h1, h2]
        · simp [i, h1, h2]
      simp_rw [hrew, ← Finset.sum_mul, ← card_subtype_eq_sum_indicator]
      rw [PB.eq_dParam j cb rfl ℓ i, mul_one_div]
    rw [hlhs, hrhs, ← hdEq]
    have hi : sP i ≠ 0 := ne_of_gt (hsP_pos_A a)
    have hj : sQ j ≠ 0 := ne_of_gt (hsQ_pos_B cb)
    field_simp [hi, hj]
    linarith

/-- Equivalence of conditions (1) and (3) in Theorem `le:digraph`. -/
theorem fractionalIso_iff_commonEquitablePartition {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) :
    FractionalIso A B ↔ HasCommonEquitablePartition A B :=
  ⟨fractionalIso_imp_commonEquitablePartition, commonEquitablePartition_imp_fractionalIso⟩

end Papers.arxiv_2107_02956
