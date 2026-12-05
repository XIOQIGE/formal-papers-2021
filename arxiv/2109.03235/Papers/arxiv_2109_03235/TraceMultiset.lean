module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin Stratulat, "E-Cyclist: Implementation
   of an Efficient Validation of FOLID Cyclic Induction Reasoning", arXiv:2109.03235,
   https://arxiv.org/abs/2109.03235, DOI: https://doi.org/10.4204/EPTCS.342.11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.DershowitzManna

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Standard and Trace-Based Multiset Extensions

This module formalizes the standard multiset extension (`<_{mul}`) and the trace-based multiset
extension from Stratulat, *E-Cyclist: Implementation of an Efficient Validation of FOL_ID Cyclic
Induction Reasoning* (`arXiv:2109.03235`, `main.tex:200-208` and `main.tex:474-495`), proves the
exact equivalence of the standard multiset extension with Mathlib's
`Multiset.IsDershowitzMannaLT`, proves monotonicity under root-measure additions
(`main.tex:200-203`), and proves the core bounded-cardinality infinite-progressing-trace theorem
underpinning the soundness of E-Cyclist's local validation criterion.

## Main definitions

* `Papers.arxiv_2109_03235.StandardMultisetLT`: the standard multiset extension
  $B <_{\mathrm{mul}} A$ from `main.tex:485-488`.
* `Papers.arxiv_2109_03235.TraceMultisetLT`: the trace-based multiset extension from
  `main.tex:490-494`.

## Main results

* `Papers.arxiv_2109_03235.standardMultisetLT_iff_isDershowitzMannaLT`: equivalence with
  `Multiset.IsDershowitzMannaLT`.
* `Papers.arxiv_2109_03235.wellFounded_standardMultisetLT`: well-foundedness of
  `StandardMultisetLT` on a well-founded preorder.
* `Papers.arxiv_2109_03235.traceMultisetLT_eq_iff_isDershowitzMannaLT`: specialization of
  `TraceMultisetLT` to `(Eq, (· > ·))` recovers `Multiset.IsDershowitzMannaLT`.
* `Papers.arxiv_2109_03235.TraceMultisetLT.mono_right`: adding elements to the root multiset
  preserves validity (`main.tex:200-203`).
* `Papers.arxiv_2109_03235.exists_infinitelyProgressing_of_traceMultisetLT_chain`: any infinite
  chain of uniformly cardinality-bounded multisets linked by `TraceMultisetLT` admits an infinite
  trace with infinitely many progress points.
-/

public section

namespace Papers.arxiv_2109_03235

/-! ### Standard Multiset Extension -/

/-- The standard multiset extension $B <_{\mathrm{mul}} A$ (`main.tex:485-488`):
there exist finite multisets $X \le A$ and $Y$ such that $X \ne \emptyset$,
$B = (A - X) + Y$, and every $y \in Y$ is strictly smaller than some $x \in X$. -/
def StandardMultisetLT {α : Type*} [Preorder α] [DecidableEq α] (B A : Multiset α) : Prop :=
  ∃ (X Y : Multiset α),
    X ≤ A ∧ X ≠ 0 ∧ B = (A - X) + Y ∧ ∀ y ∈ Y, ∃ x ∈ X, y < x

/-- `StandardMultisetLT` coincides with Mathlib's `Multiset.IsDershowitzMannaLT`. -/
theorem standardMultisetLT_iff_isDershowitzMannaLT {α : Type*} [Preorder α] [DecidableEq α]
    (B A : Multiset α) :
    StandardMultisetLT B A ↔ Multiset.IsDershowitzMannaLT B A := by
  constructor
  · rintro ⟨X, Y, hXA, hXne, hB, hYX⟩
    refine ⟨A - X, Y, X, hXne, hB, ?_, hYX⟩
    exact (tsub_add_cancel_of_le hXA).symm
  · rintro ⟨C, Y, X, hXne, rfl, rfl, hYX⟩
    refine ⟨X, Y, Multiset.le_add_left X C, hXne, ?_, hYX⟩
    rw [add_tsub_cancel_right]

/-- `StandardMultisetLT` is transitive. -/
theorem StandardMultisetLT.trans {α : Type*} [Preorder α] [DecidableEq α] {A B C : Multiset α}
    (h₁ : StandardMultisetLT A B) (h₂ : StandardMultisetLT B C) :
    StandardMultisetLT A C := by
  rw [standardMultisetLT_iff_isDershowitzMannaLT] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Over a well-founded preorder, `StandardMultisetLT` is well-founded. -/
theorem wellFounded_standardMultisetLT {α : Type*} [Preorder α] [DecidableEq α] [WellFoundedLT α] :
    WellFounded (StandardMultisetLT : Multiset α → Multiset α → Prop) := by
  have heq : (StandardMultisetLT : Multiset α → Multiset α → Prop) =
      Multiset.IsDershowitzMannaLT := by
    funext B A
    exact propext (standardMultisetLT_iff_isDershowitzMannaLT B A)
  rw [heq]
  exact Multiset.wellFounded_isDershowitzMannaLT

/-! ### Trace-Based Multiset Extension -/

/-- The trace-based multiset extension (`main.tex:490-494`): `B` (the bud/companion measure)
is smaller than `A` (the root measure) with respect to non-progressing trace relation `Rnp`
and progressing trace relation `Rp` if, after pairwisely deleting pairs `(a, b) ∈ W` linked
by `Rnp`, the remaining sub-multisets `X` and `Y` satisfy `X ≠ 0` and every `y ∈ Y` has some
`x ∈ X` with `Rp x y`. -/
def TraceMultisetLT {α β : Type*} (Rnp Rp : α → β → Prop)
    (B : Multiset β) (A : Multiset α) : Prop :=
  ∃ (W : Multiset (α × β)) (X : Multiset α) (Y : Multiset β),
    (∀ p ∈ W, Rnp p.1 p.2) ∧
    A = W.map Prod.fst + X ∧
    B = W.map Prod.snd + Y ∧
    X ≠ 0 ∧
    ∀ y ∈ Y, ∃ x ∈ X, Rp x y

/-- Characterization of `TraceMultisetLT`. -/
theorem traceMultisetLT_iff {α β : Type*} (Rnp Rp : α → β → Prop)
    (B : Multiset β) (A : Multiset α) :
    TraceMultisetLT Rnp Rp B A ↔
      ∃ (W : Multiset (α × β)) (X : Multiset α) (Y : Multiset β),
        (∀ p ∈ W, Rnp p.1 p.2) ∧
        A = W.map Prod.fst + X ∧
        B = W.map Prod.snd + Y ∧
        X ≠ 0 ∧
        ∀ y ∈ Y, ∃ x ∈ X, Rp x y :=
  Iff.rfl

/-- Specializing `TraceMultisetLT` to equality for non-progressing traces and `(· > ·)` for
progressing traces yields `Multiset.IsDershowitzMannaLT`. -/
theorem traceMultisetLT_eq_iff_isDershowitzMannaLT {α : Type*} [Preorder α] (B A : Multiset α) :
    TraceMultisetLT (α := α) (β := α) Eq (fun x y ↦ y < x) B A ↔
      Multiset.IsDershowitzMannaLT B A := by
  constructor
  · rintro ⟨W, X, Y, hW, hA, hB, hXne, hYX⟩
    have hmap : W.map Prod.snd = W.map Prod.fst := by
      refine Multiset.map_congr rfl fun p hp ↦ (hW p hp).symm
    exact ⟨W.map Prod.fst, Y, X, hXne, hmap ▸ hB, hA, hYX⟩
  · rintro ⟨C, Y, X, hXne, hB, hA, hYX⟩
    refine ⟨C.map (fun c ↦ (c, c)), X, Y, ?_, ?_, ?_, hXne, hYX⟩
    · intro p hp
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hp
      rfl
    · simpa [Multiset.map_map] using hA
    · simpa [Multiset.map_map] using hB

/-- Specializing `TraceMultisetLT` to `(Eq, (· > ·))` recovers `StandardMultisetLT`. -/
theorem traceMultisetLT_eq_iff_standardMultisetLT {α : Type*} [Preorder α] [DecidableEq α]
    (B A : Multiset α) :
    TraceMultisetLT (α := α) (β := α) Eq (fun x y ↦ y < x) B A ↔ StandardMultisetLT B A :=
  (traceMultisetLT_eq_iff_isDershowitzMannaLT B A).trans
    (standardMultisetLT_iff_isDershowitzMannaLT B A).symm

/-- If `TraceMultisetLT Rnp Rp B A`, then `A` is nonempty. -/
theorem TraceMultisetLT.right_ne_zero {α β : Type*} {Rnp Rp : α → β → Prop}
    {B : Multiset β} {A : Multiset α} (h : TraceMultisetLT Rnp Rp B A) : A ≠ 0 := by
  obtain ⟨W, X, _, _, rfl, _, hXne, _⟩ := h
  intro h0
  exact hXne (add_eq_zero.mp h0).2

/-- No multiset is strictly smaller than the empty multiset under `TraceMultisetLT`. -/
@[simp]
theorem not_traceMultisetLT_zero {α β : Type*} (Rnp Rp : α → β → Prop) (B : Multiset β) :
    ¬ TraceMultisetLT Rnp Rp B 0 :=
  fun h ↦ h.right_ne_zero rfl

/-- Monotonicity of `TraceMultisetLT` in the trace relations. -/
theorem TraceMultisetLT.mono_rel {α β : Type*} {Rnp Rnp' Rp Rp' : α → β → Prop}
    {B : Multiset β} {A : Multiset α}
    (hnp : ∀ a b, Rnp a b → Rnp' a b) (hp : ∀ a b, Rp a b → Rp' a b)
    (h : TraceMultisetLT Rnp Rp B A) :
    TraceMultisetLT Rnp' Rp' B A := by
  obtain ⟨W, X, Y, hW, hA, hB, hXne, hYX⟩ := h
  refine ⟨W, X, Y, fun p hmem ↦ hnp p.1 p.2 (hW p hmem), hA, hB, hXne, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hYX y hy
  exact ⟨x, hx, hp x y hxy⟩

/-- Adding a single element to the root multiset preserves `TraceMultisetLT`
(`main.tex:200-203`). -/
theorem TraceMultisetLT.cons_right {α β : Type*} {Rnp Rp : α → β → Prop}
    {B : Multiset β} {A : Multiset α} (a : α) (h : TraceMultisetLT Rnp Rp B A) :
    TraceMultisetLT Rnp Rp B (a ::ₘ A) := by
  obtain ⟨W, X, Y, hW, hA, hB, _, hYX⟩ := h
  refine ⟨W, a ::ₘ X, Y, hW, ?_, hB, Multiset.cons_ne_zero, fun y hy ↦ ?_⟩
  · rw [hA, Multiset.add_cons]
  · obtain ⟨x, hx, hxy⟩ := hYX y hy
    exact ⟨x, Multiset.mem_cons_of_mem hx, hxy⟩

/-- Increasing the root multiset preserves `TraceMultisetLT` (`main.tex:200-203`). -/
theorem TraceMultisetLT.mono_right {α β : Type*} {Rnp Rp : α → β → Prop}
    {B : Multiset β} {A A' : Multiset α} (hAA' : A ≤ A')
    (h : TraceMultisetLT Rnp Rp B A) :
    TraceMultisetLT Rnp Rp B A' := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.mp hAA'
  clear hAA'
  induction D using Multiset.induction_on with
  | empty => simpa using h
  | cons a D ih =>
    rw [Multiset.add_cons]
    exact ih.cons_right a

/-- If `A` is nonempty and every `y ∈ B` admits a progressing trace from some `x ∈ A`,
then `TraceMultisetLT Rnp Rp B A` holds with empty matched part. -/
theorem TraceMultisetLT.of_all_prog {α β : Type*} {Rnp Rp : α → β → Prop}
    {B : Multiset β} {A : Multiset α} (hA : A ≠ 0) (hprog : ∀ y ∈ B, ∃ x ∈ A, Rp x y) :
    TraceMultisetLT Rnp Rp B A :=
  ⟨0, A, B, by simp, by simp, by simp, hA, hprog⟩

/-- Adding a matched non-progressing pair `(a, b)` to both multisets preserves
`TraceMultisetLT`. -/
theorem TraceMultisetLT.cons_nonProg_pair {α β : Type*} {Rnp Rp : α → β → Prop}
    {B : Multiset β} {A : Multiset α} {a : α} {b : β} (hab : Rnp a b)
    (h : TraceMultisetLT Rnp Rp B A) :
    TraceMultisetLT Rnp Rp (b ::ₘ B) (a ::ₘ A) := by
  obtain ⟨W, X, Y, hW, hA, hB, hXne, hYX⟩ := h
  refine ⟨(a, b) ::ₘ W, X, Y, ?_, ?_, ?_, hXne, hYX⟩
  · intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp'
    · exact hab
    · exact hW p hp'
  · rw [Multiset.map_cons, Multiset.cons_add, hA]
  · rw [Multiset.map_cons, Multiset.cons_add, hB]

/-- Adding a target element `b` dominated via a progressing trace by an element `a` duplicated
into the root multiset preserves `TraceMultisetLT` (modeling the duplication step of
`main.tex:204-208`). -/
theorem TraceMultisetLT.cons_prog_pair {α β : Type*} {Rnp Rp : α → β → Prop}
    {B : Multiset β} {A : Multiset α} {a : α} {b : β} (hab : Rp a b)
    (h : TraceMultisetLT Rnp Rp B A) :
    TraceMultisetLT Rnp Rp (b ::ₘ B) (a ::ₘ A) := by
  obtain ⟨W, X, Y, hW, hA, hB, _, hYX⟩ := h
  refine ⟨W, a ::ₘ X, b ::ₘ Y, hW, ?_, ?_, Multiset.cons_ne_zero, fun y hy ↦ ?_⟩
  · rw [hA, Multiset.add_cons]
  · rw [hB, Multiset.add_cons]
  · rcases Multiset.mem_cons.mp hy with rfl | hy'
    · exact ⟨a, Multiset.mem_cons_self a X, hab⟩
    · obtain ⟨x, hx, hxy⟩ := hYX y hy'
      exact ⟨x, Multiset.mem_cons_of_mem hx, hxy⟩

/-! ### Bounded Trace-Forest Infinitely Progressing Branch Theorem -/

section BoundedForest

/-- Composition of backward parent maps `f k : ℕ → ℕ` from level `k + d` down to `k`. -/
private def iterParent (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, w => w
  | k, d + 1, w => iterParent f k d (f (k + d) w)

/-- Whether the backward chain of length `d` from `w` at level `k + d` down to level `k`
contains at least one progressing edge (`p _ _ = true`). -/
private def hasProgAlong (f : ℕ → ℕ → ℕ) (p : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => false
  | k, d + 1, w => p (k + d) w || hasProgAlong f p k d (f (k + d) w)

private theorem iterParent_mem {S : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hf : ∀ k v, v ∈ S (k + 1) → f k v ∈ S k) :
    ∀ (k d w : ℕ), w ∈ S (k + d) → iterParent f k d w ∈ S k
  | _, 0, _, hw => hw
  | k, d + 1, w, hw =>
    iterParent_mem hf k d (f (k + d) w) (hf (k + d) w hw)

private theorem iterParent_add (f : ℕ → ℕ → ℕ) :
    ∀ (k d₁ d₂ w : ℕ),
      iterParent f k (d₁ + d₂) w = iterParent f k d₁ (iterParent f (k + d₁) d₂ w)
  | _, _, 0, _ => rfl
  | k, d₁, d₂ + 1, w => by
    change iterParent f k (d₁ + d₂) (f (k + (d₁ + d₂)) w) =
      iterParent f k d₁ (iterParent f (k + d₁) d₂ (f (k + d₁ + d₂) w))
    rw [← Nat.add_assoc, iterParent_add f k d₁ d₂ (f (k + d₁ + d₂) w)]

private theorem iterParent_succ_left (f : ℕ → ℕ → ℕ) (k d w : ℕ) :
    iterParent f k (d + 1) w = f k (iterParent f (k + 1) d w) := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    change iterParent f k (d + 1) (f (k + (d + 1)) w) =
      f k (iterParent f (k + 1) d (f (k + 1 + d) w))
    have hidx : k + (d + 1) = k + 1 + d := by omega
    rw [hidx]
    exact ih (f (k + 1 + d) w)

private theorem exists_prog_step_of_hasProgAlong (f : ℕ → ℕ → ℕ) (p : ℕ → ℕ → Bool) :
    ∀ (k d w : ℕ),
      hasProgAlong f p k d w = true →
      ∃ j < d, p (k + j) (iterParent f (k + j + 1) (d - (j + 1)) w) = true
  | _, 0, _, h => by simp [hasProgAlong] at h
  | k, d + 1, w, h => by
    simp only [hasProgAlong, Bool.or_eq_true] at h
    rcases h with hp | hrest
    · refine ⟨d, Nat.lt_succ_self d, ?_⟩
      simpa [iterParent] using hp
    · obtain ⟨j, hjd, hj⟩ := exists_prog_step_of_hasProgAlong f p k d (f (k + d) w) hrest
      refine ⟨j, Nat.lt_succ_of_lt hjd, ?_⟩
      have hsub : d + 1 - (j + 1) = (d - (j + 1)) + 1 := by omega
      have hidx : k + j + 1 + (d - (j + 1)) = k + d := by omega
      rw [hsub]
      change p (k + j) (iterParent f (k + j + 1) (d - (j + 1))
        (f (k + j + 1 + (d - (j + 1))) w)) = true
      rw [hidx]
      exact hj

/-- A vertex `u ∈ S k` is *alive* if it has descendants in `S (k + d)` for every `d : ℕ`. -/
private def Alive (S : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) (k u : ℕ) : Prop :=
  u ∈ S k ∧ ∀ d : ℕ, ∃ w ∈ S (k + d), iterParent f k d w = u

private theorem exists_alive {S : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hf : ∀ k v, v ∈ S (k + 1) → f k v ∈ S k)
    (hne : ∀ k, (S k).Nonempty) (k : ℕ) :
    ∃ u, Alive S f k u := by
  classical
  let pick : ℕ → ℕ := fun d ↦ (hne (k + d)).choose
  have hpick : ∀ d, pick d ∈ S (k + d) := fun d ↦ (hne (k + d)).choose_spec
  let g : ℕ → { u // u ∈ S k } :=
    fun d ↦ ⟨iterParent f k d (pick d), iterParent_mem hf k d _ (hpick d)⟩
  obtain ⟨⟨u, hu⟩, hinf⟩ := Finite.exists_infinite_fiber g
  refine ⟨u, hu, fun d ↦ ?_⟩
  have hne_ge : ∃ d' ≥ d, g d' = ⟨u, hu⟩ := by
    by_contra hno
    push Not at hno
    have hsub : g ⁻¹' {⟨u, hu⟩} ⊆ {n : ℕ | n < d} := by
      intro n hn
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
      change n < d
      by_contra hge
      exact hno n (Nat.le_of_not_lt hge) hn
    have hfin : Finite (g ⁻¹' {⟨u, hu⟩}) :=
      Finite.of_injective (fun x ↦ (⟨x.1, hsub x.2⟩ : Fin d))
        (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))
    exact not_finite (g ⁻¹' {⟨u, hu⟩})
  obtain ⟨d', hd', hgd'⟩ := hne_ge
  let δ := d' - d
  have hd_eq : d + δ = d' := Nat.add_sub_of_le hd'
  have hmem : iterParent f (k + d) δ (pick d') ∈ S (k + d) := by
    apply iterParent_mem hf (k + d) δ (pick d')
    rw [Nat.add_assoc, hd_eq]
    exact hpick d'
  refine ⟨iterParent f (k + d) δ (pick d'), hmem, ?_⟩
  rw [← iterParent_add f k d δ (pick d'), hd_eq]
  exact congrArg Subtype.val hgd'

private theorem alive_step {S : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hf : ∀ k v, v ∈ S (k + 1) → f k v ∈ S k)
    {k u : ℕ} (hu : Alive S f k u) :
    ∃ v, f k v = u ∧ Alive S f (k + 1) v := by
  classical
  have hdesc : ∀ d : ℕ, ∃ w ∈ S (k + 1 + d), f k (iterParent f (k + 1) d w) = u := by
    intro d
    obtain ⟨w, hw, hw_eq⟩ := hu.2 (d + 1)
    have hidx : k + (d + 1) = k + 1 + d := by omega
    refine ⟨w, hidx ▸ hw, ?_⟩
    rw [← iterParent_succ_left f k d w, hw_eq]
  let pick : ℕ → ℕ := fun d ↦ Classical.choose (hdesc d)
  have hpick_mem : ∀ d, pick d ∈ S (k + 1 + d) := fun d ↦ (Classical.choose_spec (hdesc d)).1
  have hpick_eq : ∀ d, f k (iterParent f (k + 1) d (pick d)) = u :=
    fun d ↦ (Classical.choose_spec (hdesc d)).2
  let g : ℕ → { v // v ∈ S (k + 1) } :=
    fun d ↦ ⟨iterParent f (k + 1) d (pick d), iterParent_mem hf (k + 1) d _ (hpick_mem d)⟩
  obtain ⟨⟨v, hv⟩, hinf⟩ := Finite.exists_infinite_fiber g
  have hfv : f k v = u := by
    obtain ⟨d, hd⟩ := hinf.nonempty
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hd
    have hval : iterParent f (k + 1) d (pick d) = v := congrArg Subtype.val hd
    rw [← hval]
    exact hpick_eq d
  refine ⟨v, hfv, hv, fun d ↦ ?_⟩
  have hne_ge : ∃ d' ≥ d, g d' = ⟨v, hv⟩ := by
    by_contra hno
    push Not at hno
    have hsub : g ⁻¹' {⟨v, hv⟩} ⊆ {n : ℕ | n < d} := by
      intro n hn
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
      change n < d
      by_contra hge
      exact hno n (Nat.le_of_not_lt hge) hn
    have hfin : Finite (g ⁻¹' {⟨v, hv⟩}) :=
      Finite.of_injective (fun x ↦ (⟨x.1, hsub x.2⟩ : Fin d))
        (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))
    exact not_finite (g ⁻¹' {⟨v, hv⟩})
  obtain ⟨d', hd', hgd'⟩ := hne_ge
  let δ := d' - d
  have hd_eq : d + δ = d' := Nat.add_sub_of_le hd'
  have hmem : iterParent f (k + 1 + d) δ (pick d') ∈ S (k + 1 + d) := by
    apply iterParent_mem hf (k + 1 + d) δ (pick d')
    rw [Nat.add_assoc, hd_eq]
    exact hpick_mem d'
  refine ⟨iterParent f (k + 1 + d) δ (pick d'), hmem, ?_⟩
  rw [← iterParent_add f (k + 1) d δ (pick d'), hd_eq]
  exact congrArg Subtype.val hgd'

/-- Pull back a branch starting at `k₀` to start at `0` by iteratively applying `f`. -/
private def prependBranch (f : ℕ → ℕ → ℕ) (k₀ : ℕ) (γ : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < k₀ then iterParent f n (k₀ - n) (γ 0) else γ (n - k₀)

private theorem prependBranch_mem {S : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hf : ∀ k v, v ∈ S (k + 1) → f k v ∈ S k) (k₀ : ℕ) (γ : ℕ → ℕ)
    (hγ : ∀ i, γ i ∈ S (k₀ + i)) (n : ℕ) :
    prependBranch f k₀ γ n ∈ S n := by
  unfold prependBranch
  split_ifs with h
  · apply iterParent_mem hf n (k₀ - n) (γ 0)
    have hidx : n + (k₀ - n) = k₀ + 0 := by omega
    rw [hidx]
    exact hγ 0
  · have hidx : k₀ + (n - k₀) = n := by omega
    simpa [hidx] using hγ (n - k₀)

private theorem prependBranch_step {f : ℕ → ℕ → ℕ} (k₀ : ℕ) (γ : ℕ → ℕ)
    (hstep : ∀ i, f (k₀ + i) (γ (i + 1)) = γ i) (n : ℕ) :
    f n (prependBranch f k₀ γ (n + 1)) = prependBranch f k₀ γ n := by
  unfold prependBranch
  by_cases h1 : n + 1 < k₀
  · have h0 : n < k₀ := by omega
    simp only [h1, h0, ↓reduceIte]
    have hsub : k₀ - n = (k₀ - (n + 1)) + 1 := by omega
    rw [hsub, iterParent_succ_left]
  · by_cases h0 : n < k₀
    · simp only [h1, h0, ↓reduceIte]
      have hsub : k₀ - n = 1 := by omega
      have hzero : n + 1 - k₀ = 0 := by omega
      rw [hsub, hzero]
      rfl
    · simp only [h1, h0, ↓reduceIte]
      have hsub : n + 1 - k₀ = (n - k₀) + 1 := by omega
      have hidx : k₀ + (n - k₀) = n := by omega
      rw [hsub]
      simpa [hidx] using hstep (n - k₀)

private theorem prependBranch_add (f : ℕ → ℕ → ℕ) (k₀ : ℕ) (γ : ℕ → ℕ) (i : ℕ) :
    prependBranch f k₀ γ (k₀ + i) = γ i := by
  unfold prependBranch
  have hnot : ¬ k₀ + i < k₀ := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Assemble an infinitely progressing branch from progressing blocks `[k i, k (i + 1)]`. -/
private theorem branch_of_progressing_blocks {S : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hf : ∀ k v, v ∈ S (k + 1) → f k v ∈ S k) (p : ℕ → ℕ → Bool)
    (k u : ℕ → ℕ) (hk0 : k 0 = 0) (hstep_lt : ∀ i, k i < k (i + 1))
    (hu_mem : ∀ i, u i ∈ S (k i))
    (hlink : ∀ i, iterParent f (k i) (k (i + 1) - k i) (u (i + 1)) = u i)
    (hprog : ∀ i, hasProgAlong f p (k i) (k (i + 1) - k i) (u (i + 1)) = true) :
    ∃ γ : ℕ → ℕ,
      (∀ n, γ n ∈ S n) ∧
      (∀ n, f n (γ (n + 1)) = γ n) ∧
      (∀ N, ∃ n ≥ N, p n (γ (n + 1)) = true) := by
  classical
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ hstep_lt
  have hk_ge : ∀ i, i ≤ k i := fun i ↦ hk_strict.id_le i
  have hex_block : ∀ n, ∃ i, k i ≤ n ∧ n < k (i + 1) := by
    intro n
    have hex : ∃ i, n < k (i + 1) := ⟨n, lt_of_le_of_lt (hk_ge n) (hstep_lt n)⟩
    let i := Nat.find hex
    have hi_lt : n < k (i + 1) := Nat.find_spec hex
    refine ⟨i, ?_, hi_lt⟩
    cases hi : Nat.find hex with
    | zero =>
      have hi0 : i = 0 := hi
      rw [hi0, hk0]
      exact Nat.zero_le n
    | succ j =>
      have hlt_find : j < Nat.find hex := by rw [hi]; exact Nat.lt_succ_self j
      have hnot : ¬ n < k (j + 1) := Nat.find_min hex hlt_find
      have hieq : i = j + 1 := hi
      rw [hieq]
      exact Nat.le_of_not_lt hnot
  let blk : ℕ → ℕ := fun n ↦ Classical.choose (hex_block n)
  have hblk_le : ∀ n, k (blk n) ≤ n := fun n ↦ (Classical.choose_spec (hex_block n)).1
  have hblk_lt : ∀ n, n < k (blk n + 1) := fun n ↦ (Classical.choose_spec (hex_block n)).2
  have hblk_unique : ∀ n i, k i ≤ n → n < k (i + 1) → blk n = i := by
    intro n i h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : k (blk n + 1) ≤ k i := hk_strict.monotone hlt
      have := hblk_lt n
      omega
    · have : k (i + 1) ≤ k (blk n) := hk_strict.monotone hgt
      have := hblk_le n
      omega
  let γ : ℕ → ℕ := fun n ↦ iterParent f n (k (blk n + 1) - n) (u (blk n + 1))
  have hγ_at_k : ∀ i, γ (k i) = u i := by
    intro i
    dsimp only [γ]
    rw [hblk_unique (k i) i (le_refl _) (hstep_lt i)]
    exact hlink i
  have hγ_in : ∀ i n, k i ≤ n → n < k (i + 1) →
      γ n = iterParent f n (k (i + 1) - n) (u (i + 1)) := by
    intro i n h1 h2
    dsimp only [γ]
    rw [hblk_unique n i h1 h2]
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro n
    dsimp only [γ]
    apply iterParent_mem hf n (k (blk n + 1) - n) (u (blk n + 1))
    have hidx : n + (k (blk n + 1) - n) = k (blk n + 1) := by have := hblk_lt n; omega
    rw [hidx]
    exact hu_mem (blk n + 1)
  · intro n
    let i := blk n
    have hn1 : k i ≤ n := hblk_le n
    have hn2 : n < k (i + 1) := hblk_lt n
    by_cases hlast : n + 1 < k (i + 1)
    · rw [hγ_in i n hn1 hn2, hγ_in i (n + 1) (by omega) hlast]
      have hsub : k (i + 1) - n = (k (i + 1) - (n + 1)) + 1 := by omega
      rw [hsub, iterParent_succ_left]
    · have heq : n + 1 = k (i + 1) := by omega
      rw [hγ_in i n hn1 hn2, heq, hγ_at_k (i + 1)]
      have hsub : k (i + 1) - n = 1 := by omega
      rw [hsub]
      rfl
  · intro N
    obtain ⟨j, hjlt, hjprog⟩ :=
      exists_prog_step_of_hasProgAlong f p (k N) (k (N + 1) - k N) (u (N + 1)) (hprog N)
    refine ⟨k N + j, le_trans (hk_ge N) (Nat.le_add_right _ _), ?_⟩
    by_cases hstrict : k N + j + 1 < k (N + 1)
    · rw [hγ_in N (k N + j + 1) (by omega) hstrict]
      have hsub : k (N + 1) - (k N + j + 1) = k (N + 1) - k N - (j + 1) := by omega
      rw [hsub]
      exact hjprog
    · have heq : k N + j + 1 = k (N + 1) := by omega
      rw [heq, hγ_at_k (N + 1)]
      have hsub : k (N + 1) - k N - (j + 1) = 0 := by omega
      rw [hsub] at hjprog
      exact hjprog

/-- **Core Bounded-Forest Infinitely Progressing Branch Theorem**:
In a layered finite forest `S : ℕ → Finset ℕ` with uniformly bounded layer sizes `(S k).card ≤ B`,
parent maps `f k : ℕ → ℕ` mapping `S (k + 1)` into `S k`, and progress flags `p k : ℕ → Bool`,
if at every layer `k`:
1. `f k` is injective on non-progressing vertices of `S (k + 1)`,
2. non-progressing parents are disjoint from progressing parents, and
3. some vertex of `S k` is not a non-progressing parent,
then there exists an infinite branch `γ : ℕ → ℕ` in `S` with infinitely many progressing edges. -/
private theorem exists_infinitelyProgressing_branch :
    ∀ (B : ℕ) (S : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ → ℕ → Bool),
      (∀ k, (S k).card ≤ B) →
      (∀ k v, v ∈ S (k + 1) → f k v ∈ S k) →
      (∀ k v₁ v₂, v₁ ∈ S (k + 1) → v₂ ∈ S (k + 1) →
        p k v₁ = false → p k v₂ = false → f k v₁ = f k v₂ → v₁ = v₂) →
      (∀ k v₁ v₂, v₁ ∈ S (k + 1) → v₂ ∈ S (k + 1) →
        p k v₁ = false → p k v₂ = true → f k v₁ ≠ f k v₂) →
      (∀ k, ∃ x ∈ S k, ∀ v ∈ S (k + 1), p k v = false → f k v ≠ x) →
      ∃ γ : ℕ → ℕ,
        (∀ k, γ k ∈ S k) ∧
        (∀ k, f k (γ (k + 1)) = γ k) ∧
        (∀ N, ∃ k ≥ N, p k (γ (k + 1)) = true)
  | 0, S, _, _, hB, _, _, _, hne_out => by
    obtain ⟨x, hx, _⟩ := hne_out 0
    have hpos : 0 < (S 0).card := Finset.card_pos.mpr ⟨x, hx⟩
    have hle := hB 0
    omega
  | B + 1, S, f, p, hB, hf, hinj, hdisj, hne_out => by
    classical
    have hne : ∀ k, (S k).Nonempty := fun k ↦ let ⟨x, hx, _⟩ := hne_out k; ⟨x, hx⟩
    by_cases hreach : ∀ k u, Alive S f k u →
        ∃ d > 0, ∃ w, Alive S f (k + d) w ∧
          iterParent f k d w = u ∧ hasProgAlong f p k d w = true
    · -- Case 1: Every alive vertex can reach an alive descendant via a progressing path.
      obtain ⟨u₀, hu₀⟩ := exists_alive hf hne 0
      let step : { s : ℕ × ℕ // Alive S f s.1 s.2 } → { s : ℕ × ℕ // Alive S f s.1 s.2 } :=
        fun ⟨⟨k, u⟩, hu⟩ ↦
          let h := hreach k u hu
          let d := Classical.choose h
          let w := Classical.choose (Classical.choose_spec h).2
          have hw : Alive S f (k + d) w := (Classical.choose_spec (Classical.choose_spec h).2).1
          ⟨⟨k + d, w⟩, hw⟩
      let seq : ℕ → { s : ℕ × ℕ // Alive S f s.1 s.2 } :=
        Nat.rec ⟨⟨0, u₀⟩, hu₀⟩ (fun _ s ↦ step s)
      let ks : ℕ → ℕ := fun i ↦ (seq i).1.1
      let us : ℕ → ℕ := fun i ↦ (seq i).1.2
      have hstep_prop : ∀ i,
          ks i < ks (i + 1) ∧
          iterParent f (ks i) (ks (i + 1) - ks i) (us (i + 1)) = us i ∧
          hasProgAlong f p (ks i) (ks (i + 1) - ks i) (us (i + 1)) = true := by
        intro i
        have hseq_succ : seq (i + 1) = step (seq i) := rfl
        rcases hsi : seq i with ⟨⟨ki, ui⟩, hui⟩
        have hki : ks i = ki := by simp [ks, hsi]
        have hui_eq : us i = ui := by simp [us, hsi]
        have hki1 : ks (i + 1) = ki + Classical.choose (hreach ki ui hui) := by
          simp [ks, hseq_succ, hsi, step]
        have hui1 : us (i + 1) =
            Classical.choose (Classical.choose_spec (hreach ki ui hui)).2 := by
          simp [us, hseq_succ, hsi, step]
        have hd_pos : Classical.choose (hreach ki ui hui) > 0 :=
          (Classical.choose_spec (hreach ki ui hui)).1
        have hspec := Classical.choose_spec (Classical.choose_spec (hreach ki ui hui)).2
        rw [hki, hui_eq, hki1, hui1, Nat.add_sub_cancel_left]
        exact ⟨by omega, hspec.2.1, hspec.2.2⟩
      exact branch_of_progressing_blocks hf p ks us rfl
        (fun i ↦ (hstep_prop i).1)
        (fun i ↦ (seq i).2.1)
        (fun i ↦ (hstep_prop i).2.1)
        (fun i ↦ (hstep_prop i).2.2)
    · -- Case 2: Some alive vertex `(k₀, u₀)` has no progressing path to any alive descendant.
      push Not at hreach
      obtain ⟨k₀, u₀, hu₀, hno⟩ := hreach
      let nextV : ∀ i, { u : ℕ // Alive S f (k₀ + i) u } →
          { u : ℕ // Alive S f (k₀ + (i + 1)) u } := fun i ⟨u, hu⟩ ↦
        let h := alive_step hf hu
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩
      let vSub : ∀ i, { u : ℕ // Alive S f (k₀ + i) u } :=
        Nat.rec ⟨u₀, hu₀⟩ (fun i s ↦ nextV i s)
      let v : ℕ → ℕ := fun i ↦ (vSub i).1
      have hv_alive : ∀ i, Alive S f (k₀ + i) (v i) := fun i ↦ (vSub i).2
      have hv_mem : ∀ i, v i ∈ S (k₀ + i) := fun i ↦ (hv_alive i).1
      have hv_step : ∀ i, f (k₀ + i) (v (i + 1)) = v i := fun i ↦
        (Classical.choose_spec (alive_step hf (vSub i).2)).1
      have hv_iter : ∀ i, iterParent f k₀ i (v i) = u₀ := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih =>
          change iterParent f k₀ i (f (k₀ + i) (v (i + 1))) = u₀
          rw [hv_step i, ih]
      have hv_nonprog : ∀ i, p (k₀ + i) (v (i + 1)) = false := by
        intro i
        have h := hno (i + 1) (Nat.succ_pos i) (v (i + 1)) (hv_alive (i + 1)) (hv_iter (i + 1))
        cases hpi : p (k₀ + i) (v (i + 1)) with
        | false => rfl
        | true =>
          exfalso
          apply h
          simp [hasProgAlong, hpi]
      let S' : ℕ → Finset ℕ := fun i ↦ (S (k₀ + i)).erase (v i)
      let f' : ℕ → ℕ → ℕ := fun i w ↦ f (k₀ + i) w
      let p' : ℕ → ℕ → Bool := fun i w ↦ p (k₀ + i) w
      have hB' : ∀ i, (S' i).card ≤ B := by
        intro i
        have hcard : (S' i).card = (S (k₀ + i)).card - 1 := Finset.card_erase_of_mem (hv_mem i)
        have hle := hB (k₀ + i)
        omega
      have hf' : ∀ i w, w ∈ S' (i + 1) → f' i w ∈ S' i := by
        intro i w hw
        have hw_ne : w ≠ v (i + 1) := (Finset.mem_erase.mp hw).1
        have hw_mem : w ∈ S (k₀ + (i + 1)) := (Finset.mem_erase.mp hw).2
        refine Finset.mem_erase.mpr ⟨?_, hf (k₀ + i) w hw_mem⟩
        intro heq
        cases hpw : p (k₀ + i) w with
        | false =>
          exact hw_ne (hinj (k₀ + i) w (v (i + 1)) hw_mem (hv_mem (i + 1))
            hpw (hv_nonprog i) (heq.trans (hv_step i).symm))
        | true =>
          exact hdisj (k₀ + i) (v (i + 1)) w (hv_mem (i + 1)) hw_mem
            (hv_nonprog i) hpw ((hv_step i).trans heq.symm)
      have hinj' : ∀ i w₁ w₂, w₁ ∈ S' (i + 1) → w₂ ∈ S' (i + 1) →
          p' i w₁ = false → p' i w₂ = false → f' i w₁ = f' i w₂ → w₁ = w₂ :=
        fun i w₁ w₂ h1 h2 ↦
          hinj (k₀ + i) w₁ w₂ (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2
      have hdisj' : ∀ i w₁ w₂, w₁ ∈ S' (i + 1) → w₂ ∈ S' (i + 1) →
          p' i w₁ = false → p' i w₂ = true → f' i w₁ ≠ f' i w₂ :=
        fun i w₁ w₂ h1 h2 ↦
          hdisj (k₀ + i) w₁ w₂ (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2
      have hne_out' : ∀ i, ∃ x ∈ S' i, ∀ w ∈ S' (i + 1), p' i w = false → f' i w ≠ x := by
        intro i
        obtain ⟨x, hx, hx_out⟩ := hne_out (k₀ + i)
        have hxv : x ≠ v i := fun heq ↦
          hx_out (v (i + 1)) (hv_mem (i + 1)) (hv_nonprog i) ((hv_step i).trans heq.symm)
        exact ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩,
          fun w hw ↦ hx_out w (Finset.mem_erase.mp hw).2⟩
      obtain ⟨γ', hγ'_mem, hγ'_step, hγ'_prog⟩ :=
        exists_infinitelyProgressing_branch B S' f' p' hB' hf' hinj' hdisj' hne_out'
      let γ := prependBranch f k₀ γ'
      have hγ'_memS : ∀ i, γ' i ∈ S (k₀ + i) := fun i ↦ (Finset.mem_erase.mp (hγ'_mem i)).2
      refine ⟨γ, prependBranch_mem hf k₀ γ' hγ'_memS, prependBranch_step k₀ γ' hγ'_step, ?_⟩
      intro N
      obtain ⟨i, hiN, hip⟩ := hγ'_prog N
      refine ⟨k₀ + i, by omega, ?_⟩
      have hnext : γ (k₀ + i + 1) = γ' (i + 1) := by
        simpa [γ, Nat.add_assoc] using prependBranch_add f k₀ γ' (i + 1)
      rw [hnext]
      exact hip

end BoundedForest

/-! ### From `TraceMultisetLT` Chains to Infinitely Progressing Traces -/

section MultisetChain

/-- Any `List.Perm l₁ l₂` yields an explicit index bijection `Fin l₁.length ≃ Fin l₂.length`
preserving elements. -/
private theorem perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[e i] = l₁[i] := by
  induction h with
  | nil =>
    exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := fun i ↦
          match i with
          | ⟨0, _⟩ => ⟨0, by simp⟩
          | ⟨n + 1, hn⟩ => ⟨(e ⟨n, Nat.lt_of_succ_lt_succ hn⟩).1 + 1,
              Nat.succ_lt_succ (e ⟨n, Nat.lt_of_succ_lt_succ hn⟩).2⟩
        invFun := fun j ↦
          match j with
          | ⟨0, _⟩ => ⟨0, by simp⟩
          | ⟨n + 1, hn⟩ => ⟨(e.symm ⟨n, Nat.lt_of_succ_lt_succ hn⟩).1 + 1,
              Nat.succ_lt_succ (e.symm ⟨n, Nat.lt_of_succ_lt_succ hn⟩).2⟩
        left_inv := fun i ↦ by
          rcases i with ⟨_ | n, hn⟩
          · rfl
          · apply Fin.ext
            simp
        right_inv := fun j ↦ by
          rcases j with ⟨_ | n, hn⟩
          · rfl
          · apply Fin.ext
            simp }
    refine ⟨e', fun i ↦ ?_⟩
    rcases i with ⟨_ | n, hn⟩
    · rfl
    · exact he ⟨n, Nat.lt_of_succ_lt_succ hn⟩
  | @swap x y l =>
    let e' : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      { toFun := fun i ↦
          match i with
          | ⟨0, _⟩ => ⟨1, by simp⟩
          | ⟨1, _⟩ => ⟨0, by simp⟩
          | ⟨n + 2, hn⟩ => ⟨n + 2, hn⟩
        invFun := fun j ↦
          match j with
          | ⟨0, _⟩ => ⟨1, by simp⟩
          | ⟨1, _⟩ => ⟨0, by simp⟩
          | ⟨n + 2, hn⟩ => ⟨n + 2, hn⟩
        left_inv := fun i ↦ by
          rcases i with ⟨_ | _ | n, hn⟩ <;> rfl
        right_inv := fun j ↦ by
          rcases j with ⟨_ | _ | n, hn⟩ <;> rfl }
    refine ⟨e', fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | n, hn⟩ <;> rfl
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

/-- Given a `TraceMultisetLT` step between two lists `l₀` and `l₁`, construct a backward parent
map `f : ℕ → ℕ` mapping `Finset.range l₁.length` into `Finset.range l₀.length` and a progress
flag `p : ℕ → Bool` satisfying the bounded-forest hypotheses. -/
private theorem exists_parentMap_of_traceMultisetLT {α β : Type*}
    {Rnp Rp : α → β → Prop} {l₀ : List α} {l₁ : List β}
    (h : TraceMultisetLT Rnp Rp (l₁ : Multiset β) (l₀ : Multiset α)) :
    ∃ (f : ℕ → ℕ) (p : ℕ → Bool),
      (∀ j, j < l₁.length → f j < l₀.length) ∧
      (∀ (j : ℕ) (hj : j < l₁.length) (hfj : f j < l₀.length),
        (p j = false → Rnp (l₀[f j]'hfj) (l₁[j]'hj)) ∧
        (p j = true → Rp (l₀[f j]'hfj) (l₁[j]'hj))) ∧
      (∀ j₁ j₂, j₁ < l₁.length → j₂ < l₁.length →
        p j₁ = false → p j₂ = false → f j₁ = f j₂ → j₁ = j₂) ∧
      (∀ j₁ j₂, j₁ < l₁.length → j₂ < l₁.length →
        p j₁ = false → p j₂ = true → f j₁ ≠ f j₂) ∧
      (∃ i < l₀.length, ∀ j, j < l₁.length → p j = false → f j ≠ i) := by
  classical
  obtain ⟨W, X, Y, hW, hA, hB, hXne, hYX⟩ := h
  obtain ⟨wL, rfl⟩ := Quotient.exists_rep W
  obtain ⟨xL, rfl⟩ := Quotient.exists_rep X
  obtain ⟨yL, rfl⟩ := Quotient.exists_rep Y
  have hperm₀ : l₀.Perm (wL.map Prod.fst ++ xL) := Multiset.coe_eq_coe.mp hA
  have hperm₁ : l₁.Perm (wL.map Prod.snd ++ yL) := Multiset.coe_eq_coe.mp hB
  obtain ⟨e₀, he₀⟩ := perm_exists_equiv hperm₀
  obtain ⟨e₁, he₁⟩ := perm_exists_equiv hperm₁
  have hxL_ne : xL ≠ [] := fun h0 ↦ hXne (by simp [h0])
  have hxL_pos : 0 < xL.length := List.length_pos_iff.mpr hxL_ne
  let wLen := wL.length
  have hlen₀ : (wL.map Prod.fst ++ xL).length = wLen + xL.length := by simp [wLen]
  have hlen₁ : (wL.map Prod.snd ++ yL).length = wLen + yL.length := by simp [wLen]
  have hy_dom : ∀ k : Fin yL.length, ∃ idx : Fin xL.length, Rp (xL[idx]) (yL[k]) := by
    intro k
    have hmem : yL[k] ∈ (yL : Multiset β) := Multiset.mem_coe.mpr (List.getElem_mem k.isLt)
    obtain ⟨x, hx, hxy⟩ := hYX (yL[k]) hmem
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp hx)
    exact ⟨⟨idx, hidx_lt⟩, hxy⟩
  let fMid : Fin (wL.map Prod.snd ++ yL).length → Fin (wL.map Prod.fst ++ xL).length :=
    fun j ↦
      if hj : j.1 < wLen then
        ⟨j.1, by omega⟩
      else
        let idx := Classical.choose (hy_dom ⟨j.1 - wLen, by omega⟩)
        ⟨wLen + idx.1, by omega⟩
  let pMid : Fin (wL.map Prod.snd ++ yL).length → Bool :=
    fun j ↦ decide (wLen ≤ j.1)
  let f : ℕ → ℕ := fun j ↦
    if hj : j < l₁.length then (e₀.symm (fMid (e₁ ⟨j, hj⟩))).1 else 0
  let p : ℕ → Bool := fun j ↦
    if hj : j < l₁.length then pMid (e₁ ⟨j, hj⟩) else false
  have hf_lt : ∀ j, j < l₁.length → f j < l₀.length := fun j hj ↦ by
    simp only [f, hj, ↓reduceDIte]
    exact (e₀.symm (fMid (e₁ ⟨j, hj⟩))).2
  refine ⟨f, p, hf_lt, ?_, ?_, ?_, ?_⟩
  · intro j hj hfj
    have hl₀ : l₀[f j]'hfj = (wL.map Prod.fst ++ xL)[fMid (e₁ ⟨j, hj⟩)] := by
      have h1 := he₀ (e₀.symm (fMid (e₁ ⟨j, hj⟩)))
      have hidx : f j = (e₀.symm (fMid (e₁ ⟨j, hj⟩))).1 := by simp [f, hj]
      simpa [hidx] using h1.symm
    have hl₁ : l₁[j]'hj = (wL.map Prod.snd ++ yL)[e₁ ⟨j, hj⟩] := (he₁ ⟨j, hj⟩).symm
    rw [hl₀, hl₁]
    constructor
    · intro hp
      have hlt : (e₁ ⟨j, hj⟩).1 < wLen := by
        simp only [p, hj, ↓reduceDIte, pMid, decide_eq_false_iff_not, not_le] at hp
        exact hp
      have h1 : (wL.map Prod.fst ++ xL)[fMid (e₁ ⟨j, hj⟩)] = (wL[(e₁ ⟨j, hj⟩).1]'hlt).1 := by
        have hfm : (fMid (e₁ ⟨j, hj⟩)).1 = (e₁ ⟨j, hj⟩).1 := by simp [fMid, hlt]
        change (wL.map Prod.fst ++ xL)[(fMid (e₁ ⟨j, hj⟩)).1] = _
        simp only [hfm]
        rw [List.getElem_append_left (by simpa [wLen] using hlt), List.getElem_map]
      have h2 : (wL.map Prod.snd ++ yL)[e₁ ⟨j, hj⟩] = (wL[(e₁ ⟨j, hj⟩).1]'hlt).2 := by
        change (wL.map Prod.snd ++ yL)[(e₁ ⟨j, hj⟩).1] = _
        rw [List.getElem_append_left (by simpa [wLen] using hlt), List.getElem_map]
      rw [h1, h2]
      exact hW (wL[(e₁ ⟨j, hj⟩).1]'hlt) (Multiset.mem_coe.mpr (List.getElem_mem hlt))
    · intro hp
      have hge : wLen ≤ (e₁ ⟨j, hj⟩).1 := by
        simp only [p, hj, ↓reduceDIte, pMid, decide_eq_true_eq] at hp
        exact hp
      have hnotlt : ¬ (e₁ ⟨j, hj⟩).1 < wLen := not_lt.mpr hge
      set idx := Classical.choose (hy_dom ⟨(e₁ ⟨j, hj⟩).1 - wLen, by omega⟩)
      have hspec : Rp (xL[idx]) (yL[(e₁ ⟨j, hj⟩).1 - wLen]'(by omega)) :=
        Classical.choose_spec (hy_dom ⟨(e₁ ⟨j, hj⟩).1 - wLen, by omega⟩)
      have h1 : (wL.map Prod.fst ++ xL)[fMid (e₁ ⟨j, hj⟩)] = xL[idx] := by
        have hfm : (fMid (e₁ ⟨j, hj⟩)).1 = wLen + idx.1 := by simp [fMid, hnotlt, idx]
        change (wL.map Prod.fst ++ xL)[(fMid (e₁ ⟨j, hj⟩)).1] = _
        simp only [hfm]
        rw [List.getElem_append_right (by simp [wLen])]
        simp [wLen]
      have h2 : (wL.map Prod.snd ++ yL)[e₁ ⟨j, hj⟩] = yL[(e₁ ⟨j, hj⟩).1 - wLen]'(by omega) := by
        change (wL.map Prod.snd ++ yL)[(e₁ ⟨j, hj⟩).1] = _
        rw [List.getElem_append_right (by simpa [wLen] using hge)]
        simp [wLen]
      rw [h1, h2]
      exact hspec
  · intro j₁ j₂ hj₁ hj₂ hp₁ hp₂ heq
    have hlt₁ : (e₁ ⟨j₁, hj₁⟩).1 < wLen := by
      simp only [p, hj₁, ↓reduceDIte, pMid, decide_eq_false_iff_not, not_le] at hp₁; exact hp₁
    have hlt₂ : (e₁ ⟨j₂, hj₂⟩).1 < wLen := by
      simp only [p, hj₂, ↓reduceDIte, pMid, decide_eq_false_iff_not, not_le] at hp₂; exact hp₂
    simp only [f, hj₁, hj₂, ↓reduceDIte] at heq
    have hmid : fMid (e₁ ⟨j₁, hj₁⟩) = fMid (e₁ ⟨j₂, hj₂⟩) := e₀.symm.injective (Fin.ext heq)
    have hval : (e₁ ⟨j₁, hj₁⟩).1 = (e₁ ⟨j₂, hj₂⟩).1 := by
      have := congrArg Fin.val hmid
      simpa [fMid, hlt₁, hlt₂] using this
    exact congrArg Fin.val (e₁.injective (Fin.ext hval))
  · intro j₁ j₂ hj₁ hj₂ hp₁ hp₂ heq
    have hlt₁ : (e₁ ⟨j₁, hj₁⟩).1 < wLen := by
      simp only [p, hj₁, ↓reduceDIte, pMid, decide_eq_false_iff_not, not_le] at hp₁; exact hp₁
    have hge₂ : wLen ≤ (e₁ ⟨j₂, hj₂⟩).1 := by
      simp only [p, hj₂, ↓reduceDIte, pMid, decide_eq_true_eq] at hp₂; exact hp₂
    have hnotlt₂ : ¬ (e₁ ⟨j₂, hj₂⟩).1 < wLen := not_lt.mpr hge₂
    simp only [f, hj₁, hj₂, ↓reduceDIte] at heq
    have hmid : fMid (e₁ ⟨j₁, hj₁⟩) = fMid (e₁ ⟨j₂, hj₂⟩) := e₀.symm.injective (Fin.ext heq)
    have hval := congrArg Fin.val hmid
    simp only [fMid, hlt₁, hnotlt₂, ↓reduceDIte] at hval
    omega
  · let i₀ : Fin l₀.length := e₀.symm ⟨wLen, by omega⟩
    refine ⟨i₀.1, i₀.2, fun j hj hp heq ↦ ?_⟩
    have hlt : (e₁ ⟨j, hj⟩).1 < wLen := by
      simp only [p, hj, ↓reduceDIte, pMid, decide_eq_false_iff_not, not_le] at hp; exact hp
    simp only [f, hj, ↓reduceDIte] at heq
    have hmid : fMid (e₁ ⟨j, hj⟩) = ⟨wLen, by omega⟩ := e₀.symm.injective (Fin.ext heq)
    have hval := congrArg Fin.val hmid
    simp only [fMid, hlt, ↓reduceDIte] at hval
    omega

/-- **Bounded `TraceMultisetLT` Chain Soundness**:
Given an infinite sequence of finite multisets `M k : Multiset (Atom k)` with uniformly bounded
cardinality `(M k).card ≤ B`, and trace relations `Rnp k`, `Rp k` such that
`TraceMultisetLT (Rnp k) (Rp k) (M (k + 1)) (M k)` for every `k : ℕ`, there exists an infinite
trace `τ : ∀ k, Atom k` with `τ k ∈ M k` for all `k`, every step following either `Rnp k` or
`Rp k`, and infinitely many steps following the progressing relation `Rp k`. -/
theorem exists_infinitelyProgressing_of_traceMultisetLT_chain
    {Atom : ℕ → Type*} (Rnp Rp : ∀ k, Atom k → Atom (k + 1) → Prop)
    (M : ∀ k, Multiset (Atom k)) (B : ℕ)
    (hB : ∀ k, (M k).card ≤ B)
    (hstep : ∀ k, TraceMultisetLT (Rnp k) (Rp k) (M (k + 1)) (M k)) :
    ∃ τ : ∀ k, Atom k,
      (∀ k, τ k ∈ M k) ∧
      (∀ k, Rnp k (τ k) (τ (k + 1)) ∨ Rp k (τ k) (τ (k + 1))) ∧
      (∀ N, ∃ k ≥ N, Rp k (τ k) (τ (k + 1))) := by
  classical
  let rep : ∀ k, List (Atom k) := fun k ↦ Classical.choose (Quotient.exists_rep (M k))
  have hrep : ∀ k, (rep k : Multiset (Atom k)) = M k :=
    fun k ↦ Classical.choose_spec (Quotient.exists_rep (M k))
  have hlen : ∀ k, (rep k).length ≤ B := fun k ↦ by
    have := hB k
    rw [← hrep k, Multiset.coe_card] at this
    exact this
  have hstep_ex : ∀ k, ∃ (f : ℕ → ℕ) (p : ℕ → Bool),
      (∀ j, j < (rep (k + 1)).length → f j < (rep k).length) ∧
      (∀ (j : ℕ) (hj : j < (rep (k + 1)).length) (hfj : f j < (rep k).length),
        (p j = false → Rnp k ((rep k)[f j]'hfj) ((rep (k + 1))[j]'hj)) ∧
        (p j = true → Rp k ((rep k)[f j]'hfj) ((rep (k + 1))[j]'hj))) ∧
      (∀ j₁ j₂, j₁ < (rep (k + 1)).length → j₂ < (rep (k + 1)).length →
        p j₁ = false → p j₂ = false → f j₁ = f j₂ → j₁ = j₂) ∧
      (∀ j₁ j₂, j₁ < (rep (k + 1)).length → j₂ < (rep (k + 1)).length →
        p j₁ = false → p j₂ = true → f j₁ ≠ f j₂) ∧
      (∃ i < (rep k).length, ∀ j, j < (rep (k + 1)).length → p j = false → f j ≠ i) := by
    intro k
    have hk := hstep k
    rw [← hrep k, ← hrep (k + 1)] at hk
    exact exists_parentMap_of_traceMultisetLT hk
  let f : ℕ → ℕ → ℕ := fun k ↦ Classical.choose (hstep_ex k)
  let p : ℕ → ℕ → Bool := fun k ↦ Classical.choose (Classical.choose_spec (hstep_ex k))
  have hspec : ∀ k,
      (∀ j, j < (rep (k + 1)).length → f k j < (rep k).length) ∧
      (∀ (j : ℕ) (hj : j < (rep (k + 1)).length) (hfj : f k j < (rep k).length),
        (p k j = false → Rnp k ((rep k)[f k j]'hfj) ((rep (k + 1))[j]'hj)) ∧
        (p k j = true → Rp k ((rep k)[f k j]'hfj) ((rep (k + 1))[j]'hj))) ∧
      (∀ j₁ j₂, j₁ < (rep (k + 1)).length → j₂ < (rep (k + 1)).length →
        p k j₁ = false → p k j₂ = false → f k j₁ = f k j₂ → j₁ = j₂) ∧
      (∀ j₁ j₂, j₁ < (rep (k + 1)).length → j₂ < (rep (k + 1)).length →
        p k j₁ = false → p k j₂ = true → f k j₁ ≠ f k j₂) ∧
      (∃ i < (rep k).length, ∀ j, j < (rep (k + 1)).length → p k j = false → f k j ≠ i) :=
    fun k ↦ Classical.choose_spec (Classical.choose_spec (hstep_ex k))
  let S : ℕ → Finset ℕ := fun k ↦ Finset.range (rep k).length
  obtain ⟨γ, hγ_mem, hγ_step, hγ_prog⟩ :=
    exists_infinitelyProgressing_branch B S f p
      (fun k ↦ by simpa [S] using hlen k)
      (fun k v hv ↦ Finset.mem_range.mpr ((hspec k).1 v (Finset.mem_range.mp hv)))
      (fun k v₁ v₂ h1 h2 ↦
        (hspec k).2.2.1 v₁ v₂ (Finset.mem_range.mp h1) (Finset.mem_range.mp h2))
      (fun k v₁ v₂ h1 h2 ↦
        (hspec k).2.2.2.1 v₁ v₂ (Finset.mem_range.mp h1) (Finset.mem_range.mp h2))
      (fun k ↦ by
        obtain ⟨i, hi, hout⟩ := (hspec k).2.2.2.2
        exact ⟨i, Finset.mem_range.mpr hi, fun v hv ↦ hout v (Finset.mem_range.mp hv)⟩)
  have hγ_lt : ∀ k, γ k < (rep k).length := fun k ↦ Finset.mem_range.mp (hγ_mem k)
  refine ⟨fun k ↦ (rep k)[γ k]'(hγ_lt k), ?_, ?_, ?_⟩
  · intro k
    rw [← hrep k]
    exact Multiset.mem_coe.mpr (List.getElem_mem (hγ_lt k))
  · intro k
    have hfk_lt : f k (γ (k + 1)) < (rep k).length := (hspec k).1 (γ (k + 1)) (hγ_lt (k + 1))
    have hrel := (hspec k).2.1 (γ (k + 1)) (hγ_lt (k + 1)) hfk_lt
    cases hpk : p k (γ (k + 1)) with
    | false =>
      left
      have hnp := hrel.1 hpk
      simpa [hγ_step k] using hnp
    | true =>
      right
      have hp := hrel.2 hpk
      simpa [hγ_step k] using hp
  · intro N
    obtain ⟨k, hkN, hpk⟩ := hγ_prog N
    refine ⟨k, hkN, ?_⟩
    have hfk_lt : f k (γ (k + 1)) < (rep k).length := (hspec k).1 (γ (k + 1)) (hγ_lt (k + 1))
    have hp := ((hspec k).2.1 (γ (k + 1)) (hγ_lt (k + 1)) hfk_lt).2 hpk
    simpa [hγ_step k] using hp

end MultisetChain

end Papers.arxiv_2109_03235
