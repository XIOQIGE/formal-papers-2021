module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mislav Blažević, Stefan Canzar, Khaled
   Elbassioni, Domagoj Matijević, "Anti Tai Mapping for Unordered Labeled Trees",
   arXiv:2107.08292, https://arxiv.org/abs/2107.08292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08292.Decomposition

import Mathlib.Data.Finset.Max

/-!
# Dynamic Programming for Maximum-Weight Si-Antimatchings (Theorem 2.3)

This module defines the literal, half-repaired, and sharp repaired dynamic programs of Section 2.2
(Theorem 2.3 / `thmdp`, `main.tex:375-385`) of *Anti Tai Mapping for Unordered Labeled Trees*
(`arXiv:2107.08292`) and proves exact optimality of the repaired dynamic program:

- **Antichain weight primitives**: `maxAntichainWeight`, literal `alphaSum₁`/`alphaSum₂`
  (summing over `[v, v']`), and repaired `alphaMax₁`/`alphaMax₂` (taking the maximum over
  `[v, v']`).
- **Dynamic programs**: `siDPLiteralAux`/`siDPLiteralOpt` (literal Theorem 2.3 recurrence),
  `siDPHalfMaxStrictAux` (half-repaired recurrence for sharpness), and `siDPAux`/`siDPOpt`
  (repaired recurrence using `alphaMax` and permitting `v' ∈ τ(v)`).
- **Exactness (`thmdp_repaired`)**: for all finite rooted trees `(T₁, r₁)`, `(T₂, r₂)` and all
  nonnegative weight functions `w : V₁ → V₂ → R`,
  `maxWeightSiAntimatching hT₁ r₁ hT₂ r₂ w = siDPOpt hT₁ r₁ hT₂ r₂ w`.

Concrete counterexamples refuting both directions of the literal Theorem 2.3 recurrence (and the
half-repaired variant) are proved in `Papers.arxiv_2107_08292.SiAntimatchingCounterexamples`.
-/

public section

namespace Papers.arxiv_2107_08292

open SimpleGraph

section Helpers

variable {α β R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- `maxFinset` over attached product finsets equals `maxFinset` over the plain product. -/
theorem maxFinset_attach_product (s : Finset α) (t : Finset β) (g : α → β → R) :
    maxFinset (s.attach ×ˢ t.attach) (fun p ↦ g p.1.1 p.2.1) =
      maxFinset (s ×ˢ t) (fun p ↦ g p.1 p.2) := by
  by_cases hst : (s ×ˢ t).Nonempty
  · have hst' : (s.attach ×ˢ t.attach).Nonempty := by
      obtain ⟨⟨a, b⟩, hab⟩ := hst
      rw [Finset.mem_product] at hab
      exact ⟨(⟨a, hab.1⟩, ⟨b, hab.2⟩), Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_attach _ _⟩⟩
    rw [maxFinset_eq_sup' hst', maxFinset_eq_sup' hst]
    apply le_antisymm
    · refine Finset.sup'_le hst' _ fun p _ ↦ ?_
      have hmem : (p.1.1, p.2.1) ∈ s ×ˢ t := Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩
      exact Finset.le_sup' (fun q : α × β ↦ g q.1 q.2) hmem
    · refine Finset.sup'_le hst _ fun q hq ↦ ?_
      rw [Finset.mem_product] at hq
      have hmem : (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩) ∈ s.attach ×ˢ t.attach :=
        Finset.mem_product.mpr ⟨Finset.mem_attach s ⟨q.1, hq.1⟩, Finset.mem_attach t ⟨q.2, hq.2⟩⟩
      exact Finset.le_sup' (fun p : {x // x ∈ s} × {y // y ∈ t} ↦ g p.1.1 p.2.1) hmem
  · have hst' : ¬ (s.attach ×ˢ t.attach).Nonempty := by
      rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, _⟩
      exact hst ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩
    rw [maxFinset_of_not_nonempty hst', maxFinset_of_not_nonempty hst]

end Helpers

/-! ### Maximum-Weight Antichain Primitives (`α_sum` and `α_max`) -/

section AntichainWeights

variable {V V₁ V₂ R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Maximum weight of an antichain `A ⊆ τ(x)` in the rooted tree `(T, r)` under vertex weights
`g : V → R`. -/
noncomputable def maxAntichainWeight [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) (g : V → R) : R := by
  classical
  exact maxFinset
    (Finset.univ.filter fun A : Finset V ↦
      (∀ y ∈ A, hT.IsAncestor r x y) ∧ IsAntichain (hT.IsAncestor r) (A : Set V))
    (fun A ↦ ∑ y ∈ A, g y)

/-- `maxAntichainWeight` is nonnegative (the empty antichain has weight `0`). -/
theorem zero_le_maxAntichainWeight [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) (g : V → R) :
    0 ≤ maxAntichainWeight hT r x g := by
  classical
  unfold maxAntichainWeight
  have hempty : (∅ : Finset V) ∈ Finset.univ.filter fun A : Finset V ↦
      (∀ y ∈ A, hT.IsAncestor r x y) ∧ IsAntichain (hT.IsAncestor r) (A : Set V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun _ h ↦ by simp at h⟩
  simpa using le_maxFinset hempty (fun A : Finset V ↦ ∑ y ∈ A, g y)

/-- Every antichain `A ⊆ τ(x)` has total weight at most `maxAntichainWeight hT r x g`. -/
theorem sum_le_maxAntichainWeight [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) (g : V → R) {A : Finset V}
    (hsub : ∀ y ∈ A, hT.IsAncestor r x y)
    (hanti : IsAntichain (hT.IsAncestor r) (A : Set V)) :
    ∑ y ∈ A, g y ≤ maxAntichainWeight hT r x g := by
  classical
  unfold maxAntichainWeight
  exact le_maxFinset (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hsub, hanti⟩)
    (fun B : Finset V ↦ ∑ y ∈ B, g y)

/-- Upper bound criterion for `maxAntichainWeight`. -/
theorem maxAntichainWeight_le [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) (g : V → R) {c : R} (h0 : 0 ≤ c)
    (h : ∀ A : Finset V, (∀ y ∈ A, hT.IsAncestor r x y) →
      IsAntichain (hT.IsAncestor r) (A : Set V) → ∑ y ∈ A, g y ≤ c) :
    maxAntichainWeight hT r x g ≤ c := by
  classical
  unfold maxAntichainWeight
  refine maxFinset_le h0 fun A hA ↦ ?_
  have hspec := (Finset.mem_filter.mp hA).2
  exact h A hspec.1 hspec.2

/-- `maxAntichainWeight hT r x g` is attained by some antichain `A ⊆ τ(x)`. -/
theorem exists_antichain_eq_maxAntichainWeight [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) (g : V → R) :
    ∃ A : Finset V, (∀ y ∈ A, hT.IsAncestor r x y) ∧
      IsAntichain (hT.IsAncestor r) (A : Set V) ∧
      ∑ y ∈ A, g y = maxAntichainWeight hT r x g := by
  classical
  let s := Finset.univ.filter fun A : Finset V ↦
    (∀ y ∈ A, hT.IsAncestor r x y) ∧ IsAntichain (hT.IsAncestor r) (A : Set V)
  have hs : s.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun _ h ↦ by simp at h⟩⟩
  obtain ⟨A, hAs, heq⟩ := exists_mem_maxFinset_eq hs (fun B : Finset V ↦ ∑ y ∈ B, g y)
  have hspec := (Finset.mem_filter.mp hAs).2
  exact ⟨A, hspec.1, hspec.2, heq⟩

/-- Literal `α(x, v, v')` from Theorem 2.3 (`main.tex:376`) on the first tree, weighting each
`y ∈ τ(x)` by `∑_{z ∈ [v, v']} w(y, z)`. -/
noncomputable def alphaSum₁ [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₁) (v v' : V₂) : R :=
  maxAntichainWeight hT₁ r₁ x fun y ↦ ∑ z ∈ pathIntervalFinset hT₂ r₂ v v', w y z

/-- Literal `α(x, u, u')` from Theorem 2.3 (`main.tex:376`) on the second tree. -/
noncomputable def alphaSum₂ [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₂) (u u' : V₁) : R :=
  maxAntichainWeight hT₂ r₂ x fun y ↦ ∑ z ∈ pathIntervalFinset hT₁ r₁ u u', w z y

/-- Repaired `α_max(x, v, v')` on the first tree, weighting each `y ∈ τ(x)` by
`max_{z ∈ [v, v']} w(y, z)`. -/
noncomputable def alphaMax₁ [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₁) (v v' : V₂) : R :=
  maxAntichainWeight hT₁ r₁ x fun y ↦ maxFinset (pathIntervalFinset hT₂ r₂ v v') (fun z ↦ w y z)

/-- Repaired `α_max(x, u, u')` on the second tree, weighting each `y ∈ τ(x)` by
`max_{z ∈ [u, u']} w(z, y)`. -/
noncomputable def alphaMax₂ [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₂) (u u' : V₁) : R :=
  maxAntichainWeight hT₂ r₂ x fun y ↦ maxFinset (pathIntervalFinset hT₁ r₁ u u') (fun z ↦ w z y)

/-- Formula for `alphaSum₁`. -/
theorem alphaSum₁_eq [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₁) (v v' : V₂) :
    alphaSum₁ hT₁ r₁ hT₂ r₂ w x v v' =
      maxAntichainWeight hT₁ r₁ x fun y ↦ ∑ z ∈ pathIntervalFinset hT₂ r₂ v v', w y z := by
  rfl

/-- Formula for `alphaSum₂`. -/
theorem alphaSum₂_eq [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₂) (u u' : V₁) :
    alphaSum₂ hT₁ r₁ hT₂ r₂ w x u u' =
      maxAntichainWeight hT₂ r₂ x fun y ↦ ∑ z ∈ pathIntervalFinset hT₁ r₁ u u', w z y := by
  rfl

/-- Formula for `alphaMax₁`. -/
theorem alphaMax₁_eq [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₁) (v v' : V₂) :
    alphaMax₁ hT₁ r₁ hT₂ r₂ w x v v' =
      maxAntichainWeight hT₁ r₁ x fun y ↦
        maxFinset (pathIntervalFinset hT₂ r₂ v v') (fun z ↦ w y z) := by
  rfl

/-- Formula for `alphaMax₂`. -/
theorem alphaMax₂_eq [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₂) (u u' : V₁) :
    alphaMax₂ hT₁ r₁ hT₂ r₂ w x u u' =
      maxAntichainWeight hT₂ r₂ x fun y ↦
        maxFinset (pathIntervalFinset hT₁ r₁ u u') (fun z ↦ w z y) := by
  rfl

/-- `alphaMax₁` is nonnegative. -/
theorem zero_le_alphaMax₁ [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₁) (v v' : V₂) :
    0 ≤ alphaMax₁ hT₁ r₁ hT₂ r₂ w x v v' :=
  zero_le_maxAntichainWeight hT₁ r₁ x _

/-- `alphaMax₂` is nonnegative. -/
theorem zero_le_alphaMax₂ [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₂) (u u' : V₁) :
    0 ≤ alphaMax₂ hT₁ r₁ hT₂ r₂ w x u u' :=
  zero_le_maxAntichainWeight hT₂ r₂ x _

/-- Realization of `alphaMax₁ hT₁ r₁ hT₂ r₂ w x v v'` by an si-antimatching inside
`τ(x) × [v, v']` whose left projection is an antichain. -/
theorem exists_siAntimatching_alphaMax₁ [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) {x : V₁} {v v' : V₂} (hvv' : hT₂.IsAncestor r₂ v v') :
    ∃ M : Finset (V₁ × V₂),
      IsSiAntimatching hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
      (∀ p ∈ M, hT₁.IsAncestor r₁ x p.1 ∧ p.2 ∈ pathIntervalFinset hT₂ r₂ v v') ∧
      mappingWeight w M = alphaMax₁ hT₁ r₁ hT₂ r₂ w x v v' := by
  classical
  obtain ⟨A, hAsub, hAanti, hAsum⟩ := exists_antichain_eq_maxAntichainWeight hT₁ r₁ x
    (fun y ↦ maxFinset (pathIntervalFinset hT₂ r₂ v v') (fun z ↦ w y z))
  have hI : (pathIntervalFinset hT₂ r₂ v v').Nonempty :=
    ⟨v, (mem_pathIntervalFinset_iff hT₂).mpr ⟨hT₂.isAncestor_refl r₂ v, hvv'⟩⟩
  let pick : V₁ → V₂ := fun y ↦ Classical.choose (exists_mem_maxFinset_eq hI (fun z ↦ w y z))
  have hpick_mem : ∀ y, pick y ∈ pathIntervalFinset hT₂ r₂ v v' :=
    fun y ↦ (Classical.choose_spec (exists_mem_maxFinset_eq hI (fun z ↦ w y z))).1
  have hpick_eq : ∀ y, w y (pick y) = maxFinset (pathIntervalFinset hT₂ r₂ v v') (fun z ↦ w y z) :=
    fun y ↦ (Classical.choose_spec (exists_mem_maxFinset_eq hI (fun z ↦ w y z))).2
  let M : Finset (V₁ × V₂) := A.image (fun y ↦ (y, pick y))
  have hinj : Function.Injective (fun y ↦ (y, pick y)) := fun _ _ h ↦ (Prod.mk.inj h).1
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [isSiAntimatching_iff]
    intro p hp q hq hpq
    simp only [M, Finset.mem_coe, Finset.mem_image] at hp hq
    obtain ⟨y₁, hy₁A, rfl⟩ := hp
    obtain ⟨y₂, hy₂A, rfl⟩ := hq
    have hyne : y₁ ≠ y₂ := fun h ↦ hpq (by subst h; rfl)
    have hnot1 : ¬ TreeComparable hT₁ r₁ y₁ y₂ := by
      rintro (h1 | h2)
      · exact hAanti hy₁A hy₂A hyne h1
      · exact hAanti hy₂A hy₁A (Ne.symm hyne) h2
    have hcomp2 : TreeComparable hT₂ r₂ (pick y₁) (pick y₂) :=
      treeComparable_of_mem_pathInterval hT₂
        ((mem_pathIntervalFinset_iff hT₂).mp (hpick_mem y₁))
        ((mem_pathIntervalFinset_iff hT₂).mp (hpick_mem y₂))
    exact ⟨fun h ↦ (hnot1 h).elim, fun h ↦ (h hcomp2).elim⟩
  · intro p hp
    simp only [M, Finset.mem_image] at hp
    obtain ⟨y, hyA, rfl⟩ := hp
    exact ⟨hAsub y hyA, hpick_mem y⟩
  · rw [mappingWeight_eq_sum, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), alphaMax₁_eq]
    simpa [hpick_eq] using hAsum

/-- Realization of `alphaMax₂ hT₁ r₁ hT₂ r₂ w x u u'` by an si-antimatching inside
`[u, u'] × τ(x)`. -/
theorem exists_siAntimatching_alphaMax₂ [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) {x : V₂} {u u' : V₁} (huu' : hT₁.IsAncestor r₁ u u') :
    ∃ M : Finset (V₁ × V₂),
      IsSiAntimatching hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
      (∀ p ∈ M, p.1 ∈ pathIntervalFinset hT₁ r₁ u u' ∧ hT₂.IsAncestor r₂ x p.2) ∧
      mappingWeight w M = alphaMax₂ hT₁ r₁ hT₂ r₂ w x u u' := by
  classical
  obtain ⟨M', hM', hM'sub, hM'w⟩ :=
    exists_siAntimatching_alphaMax₁ hT₂ r₂ hT₁ r₁ (fun y z ↦ w z y) huu'
  refine ⟨M'.image Prod.swap, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact isSiAntimatching_swap hM'
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨⟨y, z⟩, hyz, rfl⟩ := hp
    have h := hM'sub (y, z) hyz
    exact ⟨h.2, h.1⟩
  · rw [mappingWeight_eq_sum, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    simpa [mappingWeight_eq_sum, alphaMax₂, alphaMax₁] using hM'w

end AntichainWeights

/-! ### Literal and Repaired Dynamic Programs for Theorem 2.3 -/

section DPDefinitions

variable {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
  [AddCommMonoid R] [LinearOrder R]
  {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- **Literal DP table of Theorem 2.3 (`main.tex:378-379`)**: `side = false` evaluates `f(u, v)`
with `u ∈ V₁, v ∈ V₂`, and `side = true` evaluates `f(v, u)` with `v ∈ V₂, u ∈ V₁`. Uses the
literal sum-weighted `α` and restricts `v' ∈ τ(v) \ {v}` (resp. `u' ∈ τ(u) \ {u}`). -/
noncomputable def siDPLiteralAux (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (side : Bool) (u : V₁) (v : V₂) : R :=
  match side with
  | false =>
    max
      (maxFinset ((strictSectorFinset hT₁ r₁ u).attach ×ˢ (strictSectorFinset hT₂ r₂ v).attach)
        fun p ↦
          siDPLiteralAux hT₁ r₁ hT₂ r₂ w true p.1.1 p.2.1 +
            ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1.1),
              ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1.1 x,
                alphaSum₁ hT₁ r₁ hT₂ r₂ w y v p.2.1)
      (maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ alphaSum₁ hT₁ r₁ hT₂ r₂ w u v v')
  | true =>
    max
      (maxFinset ((strictSectorFinset hT₂ r₂ v).attach ×ˢ (strictSectorFinset hT₁ r₁ u).attach)
        fun p ↦
          siDPLiteralAux hT₁ r₁ hT₂ r₂ w false p.2.1 p.1.1 +
            ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1.1),
              ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1.1 x,
                alphaSum₂ hT₁ r₁ hT₂ r₂ w y u p.2.1)
      (maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ alphaSum₂ hT₁ r₁ hT₂ r₂ w v u u')
termination_by (sectorFinset hT₁ r₁ u).card + (sectorFinset hT₂ r₂ v).card
decreasing_by
  · have h1 := card_sectorFinset_lt_of_strictAncestor hT₁
      ((mem_strictSectorFinset_iff hT₁).mp p.1.2)
    have h2 := card_sectorFinset_lt_of_strictAncestor hT₂
      ((mem_strictSectorFinset_iff hT₂).mp p.2.2)
    omega
  · have h1 := card_sectorFinset_lt_of_strictAncestor hT₂
      ((mem_strictSectorFinset_iff hT₂).mp p.1.2)
    have h2 := card_sectorFinset_lt_of_strictAncestor hT₁
      ((mem_strictSectorFinset_iff hT₁).mp p.2.2)
    omega

/-- Top-level value `max (f(r₁, r₂)) (f(r₂, r₁))` of the literal Theorem 2.3 DP. -/
noncomputable def siDPLiteralOpt (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) : R :=
  max (siDPLiteralAux hT₁ r₁ hT₂ r₂ w false r₁ r₂)
    (siDPLiteralAux hT₁ r₁ hT₂ r₂ w true r₁ r₂)

/-- Formula for `siDPLiteralOpt`. -/
theorem siDPLiteralOpt_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) :
    siDPLiteralOpt hT₁ r₁ hT₂ r₂ w =
      max (siDPLiteralAux hT₁ r₁ hT₂ r₂ w false r₁ r₂)
        (siDPLiteralAux hT₁ r₁ hT₂ r₂ w true r₁ r₂) := by
  rfl

/-- Half-repaired DP using `alphaMax` while keeping the literal restriction `v' ∈ τ(v) \ {v}`
(used to verify that relaxing `v' ∈ τ(v)` is independently necessary). -/
noncomputable def siDPHalfMaxStrictAux (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (side : Bool) (u : V₁) (v : V₂) : R :=
  match side with
  | false =>
    max
      (maxFinset ((strictSectorFinset hT₁ r₁ u).attach ×ˢ (strictSectorFinset hT₂ r₂ v).attach)
        fun p ↦
          siDPHalfMaxStrictAux hT₁ r₁ hT₂ r₂ w true p.1.1 p.2.1 +
            ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1.1),
              ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1.1 x,
                alphaMax₁ hT₁ r₁ hT₂ r₂ w y v p.2.1)
      (maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ alphaMax₁ hT₁ r₁ hT₂ r₂ w u v v')
  | true =>
    max
      (maxFinset ((strictSectorFinset hT₂ r₂ v).attach ×ˢ (strictSectorFinset hT₁ r₁ u).attach)
        fun p ↦
          siDPHalfMaxStrictAux hT₁ r₁ hT₂ r₂ w false p.2.1 p.1.1 +
            ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1.1),
              ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1.1 x,
                alphaMax₂ hT₁ r₁ hT₂ r₂ w y u p.2.1)
      (maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ alphaMax₂ hT₁ r₁ hT₂ r₂ w v u u')
termination_by (sectorFinset hT₁ r₁ u).card + (sectorFinset hT₂ r₂ v).card
decreasing_by
  · have h1 := card_sectorFinset_lt_of_strictAncestor hT₁
      ((mem_strictSectorFinset_iff hT₁).mp p.1.2)
    have h2 := card_sectorFinset_lt_of_strictAncestor hT₂
      ((mem_strictSectorFinset_iff hT₂).mp p.2.2)
    omega
  · have h1 := card_sectorFinset_lt_of_strictAncestor hT₂
      ((mem_strictSectorFinset_iff hT₂).mp p.1.2)
    have h2 := card_sectorFinset_lt_of_strictAncestor hT₁
      ((mem_strictSectorFinset_iff hT₁).mp p.2.2)
    omega

/-- Clean unfolding equation for `siDPHalfMaxStrictAux` with `side = false`. -/
theorem siDPHalfMaxStrictAux_false_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (u : V₁) (v : V₂) :
    siDPHalfMaxStrictAux hT₁ r₁ hT₂ r₂ w false u v =
      max
        (maxFinset (strictSectorFinset hT₁ r₁ u ×ˢ strictSectorFinset hT₂ r₂ v) fun p ↦
          siDPHalfMaxStrictAux hT₁ r₁ hT₂ r₂ w true p.1 p.2 +
            ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1),
              ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1 x,
                alphaMax₁ hT₁ r₁ hT₂ r₂ w y v p.2)
        (maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ alphaMax₁ hT₁ r₁ hT₂ r₂ w u v v') := by
  rw [siDPHalfMaxStrictAux]
  congr 1
  exact maxFinset_attach_product (strictSectorFinset hT₁ r₁ u) (strictSectorFinset hT₂ r₂ v)
    fun u' v' ↦ siDPHalfMaxStrictAux hT₁ r₁ hT₂ r₂ w true u' v' +
      ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ u'),
        ∑ y ∈ sideChildrenFin hT₁ r₁ u u' x, alphaMax₁ hT₁ r₁ hT₂ r₂ w y v v'

/-- Clean unfolding equation for `siDPHalfMaxStrictAux` with `side = true`. -/
theorem siDPHalfMaxStrictAux_true_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (u : V₁) (v : V₂) :
    siDPHalfMaxStrictAux hT₁ r₁ hT₂ r₂ w true u v =
      max
        (maxFinset (strictSectorFinset hT₂ r₂ v ×ˢ strictSectorFinset hT₁ r₁ u) fun p ↦
          siDPHalfMaxStrictAux hT₁ r₁ hT₂ r₂ w false p.2 p.1 +
            ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1),
              ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1 x,
                alphaMax₂ hT₁ r₁ hT₂ r₂ w y u p.2)
        (maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ alphaMax₂ hT₁ r₁ hT₂ r₂ w v u u') := by
  rw [siDPHalfMaxStrictAux]
  congr 1
  exact maxFinset_attach_product (strictSectorFinset hT₂ r₂ v) (strictSectorFinset hT₁ r₁ u)
    fun v' u' ↦ siDPHalfMaxStrictAux hT₁ r₁ hT₂ r₂ w false u' v' +
      ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ v'),
        ∑ y ∈ sideChildrenFin hT₂ r₂ v v' x, alphaMax₂ hT₁ r₁ hT₂ r₂ w y u u'

/-- **Repaired DP table for Theorem 2.3**: uses `alphaMax₁`/`alphaMax₂` and allows `v' ∈ τ(v)`
(resp. `u' ∈ τ(u)`) in the recursive branch. Well-founded on `|τ(u)| + |τ(v)|`. -/
noncomputable def siDPAux (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (side : Bool) (u : V₁) (v : V₂) : R :=
  match side with
  | false =>
    max
      (maxFinset ((strictSectorFinset hT₁ r₁ u).attach ×ˢ (sectorFinset hT₂ r₂ v).attach)
        fun p ↦
          siDPAux hT₁ r₁ hT₂ r₂ w true p.1.1 p.2.1 +
            ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1.1),
              ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1.1 x,
                alphaMax₁ hT₁ r₁ hT₂ r₂ w y v p.2.1)
      (maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ alphaMax₁ hT₁ r₁ hT₂ r₂ w u v v')
  | true =>
    max
      (maxFinset ((strictSectorFinset hT₂ r₂ v).attach ×ˢ (sectorFinset hT₁ r₁ u).attach)
        fun p ↦
          siDPAux hT₁ r₁ hT₂ r₂ w false p.2.1 p.1.1 +
            ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1.1),
              ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1.1 x,
                alphaMax₂ hT₁ r₁ hT₂ r₂ w y u p.2.1)
      (maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ alphaMax₂ hT₁ r₁ hT₂ r₂ w v u u')
termination_by (sectorFinset hT₁ r₁ u).card + (sectorFinset hT₂ r₂ v).card
decreasing_by
  · have h1 := card_sectorFinset_lt_of_strictAncestor hT₁
      ((mem_strictSectorFinset_iff hT₁).mp p.1.2)
    have h2 := card_sectorFinset_le_of_isAncestor hT₂
      ((mem_sectorFinset_iff hT₂).mp p.2.2)
    omega
  · have h1 := card_sectorFinset_lt_of_strictAncestor hT₂
      ((mem_strictSectorFinset_iff hT₂).mp p.1.2)
    have h2 := card_sectorFinset_le_of_isAncestor hT₁
      ((mem_sectorFinset_iff hT₁).mp p.2.2)
    omega

/-- Top-level value `max (f_rep(r₁, r₂)) (f_rep(r₂, r₁))` of the repaired Theorem 2.3 DP. -/
noncomputable def siDPOpt (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) : R :=
  max (siDPAux hT₁ r₁ hT₂ r₂ w false r₁ r₂)
    (siDPAux hT₁ r₁ hT₂ r₂ w true r₁ r₂)

/-- Formula for `siDPOpt`. -/
theorem siDPOpt_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) :
    siDPOpt hT₁ r₁ hT₂ r₂ w =
      max (siDPAux hT₁ r₁ hT₂ r₂ w false r₁ r₂)
        (siDPAux hT₁ r₁ hT₂ r₂ w true r₁ r₂) := by
  rfl

/-- Clean unfolding equation for `siDPLiteralAux` with `side = false`. -/
theorem siDPLiteralAux_false_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (u : V₁) (v : V₂) :
    siDPLiteralAux hT₁ r₁ hT₂ r₂ w false u v =
      max
        (maxFinset (strictSectorFinset hT₁ r₁ u ×ˢ strictSectorFinset hT₂ r₂ v) fun p ↦
          siDPLiteralAux hT₁ r₁ hT₂ r₂ w true p.1 p.2 +
            ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1),
              ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1 x,
                alphaSum₁ hT₁ r₁ hT₂ r₂ w y v p.2)
        (maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ alphaSum₁ hT₁ r₁ hT₂ r₂ w u v v') := by
  rw [siDPLiteralAux]
  congr 1
  exact maxFinset_attach_product (strictSectorFinset hT₁ r₁ u) (strictSectorFinset hT₂ r₂ v)
    fun u' v' ↦ siDPLiteralAux hT₁ r₁ hT₂ r₂ w true u' v' +
      ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ u'),
        ∑ y ∈ sideChildrenFin hT₁ r₁ u u' x, alphaSum₁ hT₁ r₁ hT₂ r₂ w y v v'

/-- Clean unfolding equation for `siDPLiteralAux` with `side = true`. -/
theorem siDPLiteralAux_true_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (u : V₁) (v : V₂) :
    siDPLiteralAux hT₁ r₁ hT₂ r₂ w true u v =
      max
        (maxFinset (strictSectorFinset hT₂ r₂ v ×ˢ strictSectorFinset hT₁ r₁ u) fun p ↦
          siDPLiteralAux hT₁ r₁ hT₂ r₂ w false p.2 p.1 +
            ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1),
              ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1 x,
                alphaSum₂ hT₁ r₁ hT₂ r₂ w y u p.2)
        (maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ alphaSum₂ hT₁ r₁ hT₂ r₂ w v u u') := by
  rw [siDPLiteralAux]
  congr 1
  exact maxFinset_attach_product (strictSectorFinset hT₂ r₂ v) (strictSectorFinset hT₁ r₁ u)
    fun v' u' ↦ siDPLiteralAux hT₁ r₁ hT₂ r₂ w false u' v' +
      ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ v'),
        ∑ y ∈ sideChildrenFin hT₂ r₂ v v' x, alphaSum₂ hT₁ r₁ hT₂ r₂ w y u u'

/-- Clean unfolding equation for `siDPAux` with `side = false`. -/
theorem siDPAux_false_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (u : V₁) (v : V₂) :
    siDPAux hT₁ r₁ hT₂ r₂ w false u v =
      max
        (maxFinset (strictSectorFinset hT₁ r₁ u ×ˢ sectorFinset hT₂ r₂ v) fun p ↦
          siDPAux hT₁ r₁ hT₂ r₂ w true p.1 p.2 +
            ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1),
              ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1 x,
                alphaMax₁ hT₁ r₁ hT₂ r₂ w y v p.2)
        (maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ alphaMax₁ hT₁ r₁ hT₂ r₂ w u v v') := by
  rw [siDPAux]
  congr 1
  exact maxFinset_attach_product (strictSectorFinset hT₁ r₁ u) (sectorFinset hT₂ r₂ v)
    fun u' v' ↦ siDPAux hT₁ r₁ hT₂ r₂ w true u' v' +
      ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ u'),
        ∑ y ∈ sideChildrenFin hT₁ r₁ u u' x, alphaMax₁ hT₁ r₁ hT₂ r₂ w y v v'

/-- Clean unfolding equation for `siDPAux` with `side = true`. -/
theorem siDPAux_true_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (u : V₁) (v : V₂) :
    siDPAux hT₁ r₁ hT₂ r₂ w true u v =
      max
        (maxFinset (strictSectorFinset hT₂ r₂ v ×ˢ sectorFinset hT₁ r₁ u) fun p ↦
          siDPAux hT₁ r₁ hT₂ r₂ w false p.2 p.1 +
            ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1),
              ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1 x,
                alphaMax₂ hT₁ r₁ hT₂ r₂ w y u p.2)
        (maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ alphaMax₂ hT₁ r₁ hT₂ r₂ w v u u') := by
  rw [siDPAux]
  congr 1
  exact maxFinset_attach_product (strictSectorFinset hT₂ r₂ v) (sectorFinset hT₁ r₁ u)
    fun v' u' ↦ siDPAux hT₁ r₁ hT₂ r₂ w false u' v' +
      ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ v'),
        ∑ y ∈ sideChildrenFin hT₂ r₂ v v' x, alphaMax₂ hT₁ r₁ hT₂ r₂ w y u u'

/-- `siDPAux` is always nonnegative. -/
theorem zero_le_siDPAux (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (side : Bool) (u : V₁) (v : V₂) :
    0 ≤ siDPAux hT₁ r₁ hT₂ r₂ w side u v := by
  cases side with
  | false =>
    rw [siDPAux_false_eq]
    refine le_trans ?_ (le_max_right _ _)
    exact (zero_le_alphaMax₁ hT₁ r₁ hT₂ r₂ w u v v).trans
      (le_maxFinset ((mem_sectorFinset_iff hT₂).mpr (hT₂.isAncestor_refl r₂ v)) _)
  | true =>
    rw [siDPAux_true_eq]
    refine le_trans ?_ (le_max_right _ _)
    exact (zero_le_alphaMax₂ hT₁ r₁ hT₂ r₂ w v u u).trans
      (le_maxFinset ((mem_sectorFinset_iff hT₁).mpr (hT₁.isAncestor_refl r₁ u)) _)

end DPDefinitions

end Papers.arxiv_2107_08292
