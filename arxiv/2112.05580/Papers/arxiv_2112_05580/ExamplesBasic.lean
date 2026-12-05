module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Tolerances on
   posets", arXiv:2112.05580, https://arxiv.org/abs/2112.05580. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2112_05580.Defs

/-!
# Finite Poset Examples, Non-Lattice Tolerance Posets, and Relative Complementation

This module formalizes the concrete finite poset examples, tolerance and congruence computations,
and relative-complementation analyses from Ivan Chajda and Helmut Länger, *Tolerances on posets*
(`arXiv:2112.05580`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_05580.blockSq`: Cartesian square `s ×ˢ s` of a subset `s : Set α` for
  expressing block decompositions of binary relations.
- `Papers.arxiv_2112_05580.Fig1Poset`, `Fig2Poset`, `Fig4Poset`, `Fig5Poset`,
  `CrownThreePoset`: finite poset carriers with decidable partial orders and pairwise least upper
  bound / greatest lower bound characterizations.
- `Papers.arxiv_2112_05580.fig1Tol1`, `fig1Tol2`, `fig1Tol1_inter_fig1Tol2_notMem_tol`:
  two non-congruence tolerances on `Fig1Poset` whose intersection is not a tolerance because its
  putative blocks fail bi-directedness.
- `Papers.arxiv_2112_05580.fig2Tol1`, `fig2Tol2`, `fig2Tol3`, `fig2Tol4`,
  `not_exists_lub_tol_fig2`, `not_exists_lub_con_fig2`: four congruences on `Fig2Poset` showing
  that neither $(\mathrm{Tol}\,\mathbf{P}, \subseteq)$ nor $(\mathrm{Con}\,\mathbf{P}, \subseteq)$
  need be a lattice.
- `Papers.arxiv_2112_05580.crownThreeNonConTol`, `isRelativelyComplemented_crownThreePoset`,
  `tol_ne_con_crownThreePoset`, `exists_isRelativelyComplemented_tol_ne_con`: a non-congruence
  tolerance on an intrinsically relatively complemented six-element poset.
- `Papers.arxiv_2112_05580.isRelativelyComplemented_fig4Poset`,
  `not_exists_lub_fig4Poset_a_b`: a ten-element relatively complemented poset that is not a
  lattice.
- `Papers.arxiv_2112_05580.fig5C1`–`fig5C8`, `isRelativelyComplemented_fig5Poset`,
  `not_isBiDirected_fig5Poset`, `fig5C6_notMem_tol`, `fig5C7_notMem_tol`, `tol_fig5Poset_eq`,
  `con_fig5Poset_eq`, `con_eq_tol_fig5Poset`: complete classification of tolerances and
  congruences on the four-element crown poset.

## Source correspondence

- Example 4 (lines 146–190, Figure 1): `Fig1Poset`, `fig1Poset_le_iff`,
  `fig1Poset_isLUB_pair_iff`, `fig1Poset_isGLB_pair_iff`, `fig1Tol1`, `fig1Tol2`,
  `fig1Tol1_mem_tol`, `fig1Tol1_notMem_con`, `fig1Tol2_mem_tol`, `fig1Tol2_notMem_con`,
  `fig1Tol1_inter_fig1Tol2_eq`, `not_isBiDirected_fig1_lower`, `not_isBiDirected_fig1_upper`,
  `fig1Tol1_inter_fig1Tol2_notMem_tol`.
- Example 5 (lines 192–227, Figure 2): `Fig2Poset`, `fig2Poset_le_iff`,
  `fig2Poset_isLUB_pair_iff`, `fig2Poset_isGLB_pair_iff`, `fig2Tol1`, `fig2Tol2`, `fig2Tol3`,
  `fig2Tol4`, `fig2Tol1_mem_con`, `fig2Tol2_mem_con`, `fig2Tol3_mem_con`, `fig2Tol4_mem_con`,
  `fig2Tol1_mem_tol`, `fig2Tol2_mem_tol`, `fig2Tol3_mem_tol`, `fig2Tol4_mem_tol`,
  `minimal_tol_upperBound_fig2Tol3`, `minimal_tol_upperBound_fig2Tol4`,
  `minimal_con_upperBound_fig2Tol3`, `minimal_con_upperBound_fig2Tol4`,
  `not_exists_lub_tol_fig2`, `not_exists_lub_con_fig2`.
- Theorem 11 counterexample (lines 102–103, 327–329): `CrownThreePoset`, `crownThreePoset_le_iff`,
  `crownThreePoset_isLUB_pair_iff`, `crownThreePoset_isGLB_pair_iff`, `crownThreeNonConTol`,
  `isRelativelyComplemented_crownThreePoset`, `crownThreeNonConTol_mem_tol`,
  `crownThreeNonConTol_notMem_con`, `tol_ne_con_crownThreePoset`,
  `exists_isRelativelyComplemented_tol_ne_con`.
- Example 12 (lines 340–394, Figure 4): `Fig4Poset`, `fig4Poset_le_iff`,
  `isRelativelyComplemented_fig4Poset`, `not_exists_lub_fig4Poset_a_b`.
- Example 13 (lines 396–471, Figures 5–6): `Fig5Poset`, `fig5Poset_le_iff`,
  `fig5Poset_isLUB_pair_iff`, `fig5Poset_isGLB_pair_iff`, `fig5C1`–`fig5C8`,
  `isRelativelyComplemented_fig5Poset`, `not_isBiDirected_fig5Poset`, `fig5C1_mem_con`,
  `fig5C2_mem_con`, `fig5C3_mem_con`, `fig5C4_mem_con`, `fig5C5_mem_con`, `fig5C8_mem_con`,
  `fig5C6_notMem_tol`, `fig5C6_notMem_con`, `fig5C7_notMem_tol`, `fig5C7_notMem_con`,
  `tol_fig5Poset_eq`, `con_fig5Poset_eq`, `con_eq_tol_fig5Poset`.

## Formalization Notes

1. In Theorem 11 (lines 327–329), relative complementation is defined intrinsically on each closed
   interval subposet $([x, y], \leq)$ (lines 102–103), whereas the proof (lines 332–336) uses
   ambient joins and meets in $\mathbf{P}$. On the six-element poset `CrownThreePoset`, every
   closed interval $[x, y]$ is complemented (`isRelativelyComplemented_crownThreePoset`), yet
   `crownThreeNonConTol` belongs to $\mathrm{Tol}\,\mathbf{P} \setminus \mathrm{Con}\,\mathbf{P}$
   (`tol_ne_con_crownThreePoset`). Theorem 11 holds under ambient relative complementation; see
   `tol_eq_con_of_isAmbientRelativelyComplemented` in `Defs.lean` and
   `README.md#formalization-notes`.
2. In Example 13 (lines 422–432, Figure 6), the relations $C_6 = \{a, c\}^2 \cup \{b, d\}^2$ and
   $C_7 = \{a, d\}^2 \cup \{b, c\}^2$ on the four-element poset of Figure 5 do not preserve
   existing pairwise joins and meets (`fig5C6_notMem_tol`, `fig5C7_notMem_tol`); removing $C_6$
   and $C_7$ yields $\mathrm{Con}\,\mathbf{P} = \mathrm{Tol}\,\mathbf{P} =
   \{C_1, C_2, C_3, C_4, C_5, C_8\}$ (`tol_fig5Poset_eq`, `con_fig5Poset_eq`,
   `con_eq_tol_fig5Poset`).
-/

@[expose] public section

namespace Papers.arxiv_2112_05580

/-! ### Cartesian Square Helper and Pairwise Bound Lemmas -/

/-- The Cartesian square `s ×ˢ s` of a subset `s : Set α`, viewed as a binary relation on `α`. -/
def blockSq {α : Type*} (s : Set α) : Set (α × α) := s ×ˢ s

/-- Unfolding equation for `blockSq`. -/
theorem blockSq_def {α : Type*} (s : Set α) : blockSq s = s ×ˢ s := rfl

@[simp]
theorem mem_blockSq_iff {α : Type*} {s : Set α} {x y : α} :
    (x, y) ∈ blockSq s ↔ x ∈ s ∧ y ∈ s := Iff.rfl

private lemma isRelSymm_blockSq {α : Type*} (s : Set α) : isRelSymm (blockSq s) :=
  isRelSymm_def.mpr fun _ _ hxy ↦ ⟨hxy.2, hxy.1⟩

private lemma isRelSymm_union {α : Type*} {R S : Set (α × α)} (hR : isRelSymm R)
    (hS : isRelSymm S) : isRelSymm (R ∪ S) :=
  isRelSymm_def.mpr fun _ _ h ↦
    h.elim (fun h₁ ↦ Or.inl (isRelSymm_def.mp hR h₁)) (fun h₂ ↦ Or.inr (isRelSymm_def.mp hS h₂))

private lemma isLUB_pair_iff_eq_of_le {P : Type*} [PartialOrder P] {x z w : P} (hxz : x ≤ z) :
    IsLUB {x, z} w ↔ w = z := by
  have hz : IsLUB {x, z} z := ⟨by rintro y (rfl | rfl) <;> [exact hxz; exact le_rfl],
    fun _ hu ↦ hu (Or.inr rfl)⟩
  exact ⟨fun hw ↦ hw.unique hz, fun h ↦ h ▸ hz⟩

private lemma isLUB_pair_iff_eq_of_ge {P : Type*} [PartialOrder P] {x z w : P} (hzx : z ≤ x) :
    IsLUB {x, z} w ↔ w = x := by
  rw [Set.pair_comm]
  exact isLUB_pair_iff_eq_of_le hzx

private lemma not_isLUB_pair_of_no_least {P : Type*} [PartialOrder P] {x z w : P}
    (h : ∀ v : P, x ≤ v → z ≤ v → ∃ u : P, x ≤ u ∧ z ≤ u ∧ ¬ v ≤ u) :
    ¬ IsLUB {x, z} w := fun hw ↦ by
  obtain ⟨u, hxu, hzu, hnot⟩ := h w (hw.1 (Or.inl rfl)) (hw.1 (Or.inr rfl))
  exact hnot (hw.2 (by rintro y (rfl | rfl) <;> assumption))

private lemma not_isGLB_pair_of_no_greatest {P : Type*} [PartialOrder P] {x z m : P}
    (h : ∀ v : P, v ≤ x → v ≤ z → ∃ l : P, l ≤ x ∧ l ≤ z ∧ ¬ l ≤ v) :
    ¬ IsGLB {x, z} m :=
  @not_isLUB_pair_of_no_least Pᵒᵈ _ x z m h

private lemma isLUB_pair_comparable_iff {P : Type*} [PartialOrder P]
    (hinc : ∀ ⦃x z w : P⦄, ¬ x ≤ z → ¬ z ≤ x → ¬ IsLUB {x, z} w) {x z w : P} :
    IsLUB {x, z} w ↔ (x ≤ z ∧ w = z) ∨ (z ≤ x ∧ w = x) := by
  by_cases hxz : x ≤ z
  · rw [isLUB_pair_iff_eq_of_le hxz]
    exact ⟨fun hw ↦ Or.inl ⟨hxz, hw⟩, fun h ↦ h.elim And.right
      (fun ⟨hzx, hw⟩ ↦ hw.trans (le_antisymm hxz hzx))⟩
  · by_cases hzx : z ≤ x
    · rw [isLUB_pair_iff_eq_of_ge hzx]
      exact ⟨fun hw ↦ Or.inr ⟨hzx, hw⟩, fun h ↦ h.elim (fun ⟨h₁, _⟩ ↦ absurd h₁ hxz) And.right⟩
    · simp only [hxz, hzx, false_and, or_self, iff_false]
      exact hinc hxz hzx

private lemma isGLB_pair_comparable_iff {P : Type*} [PartialOrder P]
    (hinc : ∀ ⦃x z m : P⦄, ¬ x ≤ z → ¬ z ≤ x → ¬ IsGLB {x, z} m) {x z m : P} :
    IsGLB {x, z} m ↔ (x ≤ z ∧ m = x) ∨ (z ≤ x ∧ m = z) :=
  (@isLUB_pair_comparable_iff Pᵒᵈ _ (fun _ _ _ h₁ h₂ ↦ hinc h₂ h₁)
    (OrderDual.toDual x) (OrderDual.toDual z) (OrderDual.toDual m)).trans or_comm

private lemma isLUB_pair_extra_iff {P : Type*} [PartialOrder P] {a b top : P}
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) (htop : IsLUB {a, b} top)
    (hinc : ∀ ⦃x z : P⦄, ¬ x ≤ z → ¬ z ≤ x →
      (x = a ∧ z = b) ∨ (x = b ∧ z = a) ∨ ∀ w : P, ¬ IsLUB {x, z} w)
    {x z w : P} :
    IsLUB {x, z} w ↔
      (x ≤ z ∧ w = z) ∨ (z ≤ x ∧ w = x) ∨
        (((x = a ∧ z = b) ∨ (x = b ∧ z = a)) ∧ w = top) := by
  have hnot_eq : ¬ ((x = a ∧ z = b) ∨ (x = b ∧ z = a)) ∨ (¬ x ≤ z ∧ ¬ z ≤ x) := by
    by_cases h : (x = a ∧ z = b) ∨ (x = b ∧ z = a)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr ⟨hab, hba⟩; exact Or.inr ⟨hba, hab⟩]
    · exact Or.inl h
  by_cases hxz : x ≤ z
  · have hn := hnot_eq.resolve_right (fun hc ↦ hc.1 hxz)
    rw [isLUB_pair_iff_eq_of_le hxz]
    simp only [hxz, hn, true_and, false_and, or_false]
    exact ⟨Or.inl, fun h ↦ h.elim id (fun ⟨hzx, hw⟩ ↦ hw.trans (le_antisymm hxz hzx))⟩
  · by_cases hzx : z ≤ x
    · have hn := hnot_eq.resolve_right (fun hc ↦ hc.2 hzx)
      rw [isLUB_pair_iff_eq_of_ge hzx]
      simp only [hxz, hzx, hn, false_and, true_and, false_or, or_false]
    · simp only [hxz, hzx, false_and, false_or]
      rcases hinc hxz hzx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hnone
      · simp only [true_and, true_or]
        exact ⟨fun hw ↦ hw.unique htop, fun h ↦ h ▸ htop⟩
      · simp only [true_and, or_true]
        rw [Set.pair_comm]
        exact ⟨fun hw ↦ hw.unique htop, fun h ↦ h ▸ htop⟩
      · refine ⟨fun hw ↦ absurd hw (hnone w), fun ⟨hp, _⟩ ↦ ?_⟩
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd htop (hnone top)
        · rw [Set.pair_comm] at htop
          exact absurd htop (hnone top)

private lemma isGLB_pair_extra_iff {P : Type*} [PartialOrder P] {a b bot : P}
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) (hbot : IsGLB {a, b} bot)
    (hinc : ∀ ⦃x z : P⦄, ¬ x ≤ z → ¬ z ≤ x →
      (x = a ∧ z = b) ∨ (x = b ∧ z = a) ∨ ∀ m : P, ¬ IsGLB {x, z} m)
    {x z m : P} :
    IsGLB {x, z} m ↔
      (x ≤ z ∧ m = x) ∨ (z ≤ x ∧ m = z) ∨
        (((x = a ∧ z = b) ∨ (x = b ∧ z = a)) ∧ m = bot) :=
  (@isLUB_pair_extra_iff Pᵒᵈ _ (OrderDual.toDual a) (OrderDual.toDual b) (OrderDual.toDual bot)
    hba hab hbot (fun _ _ h₁ h₂ ↦ hinc h₂ h₁)
    (OrderDual.toDual x) (OrderDual.toDual z) (OrderDual.toDual m)).trans
    ⟨fun h ↦ h.elim (Or.inr ∘ Or.inl) (fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inr)),
     fun h ↦ h.elim (Or.inr ∘ Or.inl) (fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inr))⟩

/-! ### Finite Poset Carriers -/

/-- Six-element bounded poset with least element `zero`, greatest element `one`, incomparable
lower elements `a, b`, and incomparable upper elements `c, d` satisfying `{a, b} < {c, d}`. -/
inductive Fig1Poset
  | zero | a | b | c | d | one
  deriving DecidableEq

/-- Enumeration of all six elements of `Fig1Poset`. -/
instance instFintypeFig1Poset : Fintype Fig1Poset :=
  ⟨{.zero, .a, .b, .c, .d, .one}, fun x ↦ by cases x <;> simp⟩

/-- Coordinate embedding of `Fig1Poset` into `Bool × Bool × Bool × Bool`. -/
def fig1PosetCode : Fig1Poset → Bool × Bool × Bool × Bool
  | .zero => (false, false, false, false) | .a => (true, false, false, false)
  | .b => (false, true, false, false) | .c => (true, true, true, false)
  | .d => (true, true, false, true) | .one => (true, true, true, true)

private lemma fig1PosetCode_injective : Function.Injective fig1PosetCode := by decide

/-- Partial order on `Fig1Poset` with `zero < {a, b} < {c, d} < one`. -/
instance instPartialOrderFig1Poset : PartialOrder Fig1Poset where
  le x y := fig1PosetCode x ≤ fig1PosetCode y
  le_refl _ := by exact le_rfl
  le_trans _ _ _ h₁ h₂ := by exact le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := by exact fig1PosetCode_injective (le_antisymm h₁ h₂)

/-- Decidable order relation on `Fig1Poset`. -/
instance instDecidableRelLeFig1Poset : DecidableRel (· ≤ · : Fig1Poset → Fig1Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (fig1PosetCode x ≤ fig1PosetCode y))

@[simp]
theorem fig1Poset_zero_le (x : Fig1Poset) : Fig1Poset.zero ≤ x := by revert x; decide

@[simp]
theorem fig1Poset_le_one (x : Fig1Poset) : x ≤ Fig1Poset.one := by revert x; decide

/-- Explicit characterization of the partial order on `Fig1Poset`. -/
theorem fig1Poset_le_iff {x y : Fig1Poset} :
    x ≤ y ↔ x = y ∨ x = .zero ∨ y = .one ∨ ((x = .a ∨ x = .b) ∧ (y = .c ∨ y = .d)) := by
  revert x y; decide

/-- Characterization of pairwise least upper bounds in `Fig1Poset`: comparable pairs take their
maximum, `{c, d}` has least upper bound `one`, and `{a, b}` has no least upper bound. -/
theorem fig1Poset_isLUB_pair_iff {x z w : Fig1Poset} :
    IsLUB {x, z} w ↔
      (x ≤ z ∧ w = z) ∨ (z ≤ x ∧ w = x) ∨
        (((x = .c ∧ z = .d) ∨ (x = .d ∧ z = .c)) ∧ w = .one) := by
  refine isLUB_pair_extra_iff (by decide) (by decide)
    ⟨by rintro y (rfl | rfl) <;> decide, fun u hu ↦ ?_⟩ (fun x z hxz hzx ↦ ?_)
  · have hc : Fig1Poset.c ≤ u := hu (Or.inl rfl)
    have hd : Fig1Poset.d ≤ u := hu (Or.inr rfl)
    clear hu; revert u hc hd; decide
  · have hcases : (x = .c ∧ z = .d) ∨ (x = .d ∧ z = .c) ∨
        (x = .a ∧ z = .b) ∨ (x = .b ∧ z = .a) := by revert x z hxz hzx; decide
    rcases hcases with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun _ ↦ not_isLUB_pair_of_no_least (by decide))
    · exact Or.inr (Or.inr fun _ ↦ not_isLUB_pair_of_no_least (by decide))

/-- Characterization of pairwise greatest lower bounds in `Fig1Poset`: comparable pairs take their
minimum, `{a, b}` has greatest lower bound `zero`, and `{c, d}` has no greatest lower bound. -/
theorem fig1Poset_isGLB_pair_iff {x z m : Fig1Poset} :
    IsGLB {x, z} m ↔
      (x ≤ z ∧ m = x) ∨ (z ≤ x ∧ m = z) ∨
        (((x = .a ∧ z = .b) ∨ (x = .b ∧ z = .a)) ∧ m = .zero) := by
  refine isGLB_pair_extra_iff (by decide) (by decide)
    ⟨by rintro y (rfl | rfl) <;> decide, fun l hl ↦ ?_⟩ (fun x z hxz hzx ↦ ?_)
  · have ha : l ≤ Fig1Poset.a := hl (Or.inl rfl)
    have hb : l ≤ Fig1Poset.b := hl (Or.inr rfl)
    clear hl; revert l ha hb; decide
  · have hcases : (x = .a ∧ z = .b) ∨ (x = .b ∧ z = .a) ∨
        (x = .c ∧ z = .d) ∨ (x = .d ∧ z = .c) := by revert x z hxz hzx; decide
    rcases hcases with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun _ ↦ not_isGLB_pair_of_no_greatest (by decide))
    · exact Or.inr (Or.inr fun _ ↦ not_isGLB_pair_of_no_greatest (by decide))

/-- Five-element poset with least element `zero`, incomparable middle elements `a, b`, and
incomparable maximal elements `c, d` satisfying `zero < {a, b} < {c, d}`. -/
inductive Fig2Poset
  | zero | a | b | c | d
  deriving DecidableEq

/-- Enumeration of all five elements of `Fig2Poset`. -/
instance instFintypeFig2Poset : Fintype Fig2Poset :=
  ⟨{.zero, .a, .b, .c, .d}, fun x ↦ by cases x <;> simp⟩

/-- Coordinate embedding of `Fig2Poset` into `Bool × Bool × Bool × Bool`. -/
def fig2PosetCode : Fig2Poset → Bool × Bool × Bool × Bool
  | .zero => (false, false, false, false) | .a => (true, false, false, false)
  | .b => (false, true, false, false) | .c => (true, true, true, false)
  | .d => (true, true, false, true)

private lemma fig2PosetCode_injective : Function.Injective fig2PosetCode := by decide

/-- Partial order on `Fig2Poset` with `zero < {a, b} < {c, d}`. -/
instance instPartialOrderFig2Poset : PartialOrder Fig2Poset where
  le x y := fig2PosetCode x ≤ fig2PosetCode y
  le_refl _ := by exact le_rfl
  le_trans _ _ _ h₁ h₂ := by exact le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := by exact fig2PosetCode_injective (le_antisymm h₁ h₂)

/-- Decidable order relation on `Fig2Poset`. -/
instance instDecidableRelLeFig2Poset : DecidableRel (· ≤ · : Fig2Poset → Fig2Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (fig2PosetCode x ≤ fig2PosetCode y))

@[simp]
theorem fig2Poset_zero_le (x : Fig2Poset) : Fig2Poset.zero ≤ x := by revert x; decide

/-- Explicit characterization of the partial order on `Fig2Poset`. -/
theorem fig2Poset_le_iff {x y : Fig2Poset} :
    x ≤ y ↔ x = y ∨ x = .zero ∨ ((x = .a ∨ x = .b) ∧ (y = .c ∨ y = .d)) := by
  revert x y; decide

/-- Characterization of pairwise least upper bounds in `Fig2Poset`: only comparable pairs possess
a least upper bound. -/
theorem fig2Poset_isLUB_pair_iff {x z w : Fig2Poset} :
    IsLUB {x, z} w ↔ (x ≤ z ∧ w = z) ∨ (z ≤ x ∧ w = x) := by
  refine isLUB_pair_comparable_iff fun x z _ hxz hzx ↦ ?_
  have hinc : (x = .a ∧ z = .b) ∨ (x = .b ∧ z = .a) ∨
      (x = .c ∧ z = .d) ∨ (x = .d ∧ z = .c) := by revert x z hxz hzx; decide
  rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact not_isLUB_pair_of_no_least (by decide)

/-- Characterization of pairwise greatest lower bounds in `Fig2Poset`: comparable pairs take their
minimum, `{a, b}` has greatest lower bound `zero`, and `{c, d}` has no greatest lower bound. -/
theorem fig2Poset_isGLB_pair_iff {x z m : Fig2Poset} :
    IsGLB {x, z} m ↔
      (x ≤ z ∧ m = x) ∨ (z ≤ x ∧ m = z) ∨
        (((x = .a ∧ z = .b) ∨ (x = .b ∧ z = .a)) ∧ m = .zero) := by
  refine isGLB_pair_extra_iff (by decide) (by decide)
    ⟨by rintro y (rfl | rfl) <;> decide, fun l hl ↦ ?_⟩ (fun x z hxz hzx ↦ ?_)
  · have ha : l ≤ Fig2Poset.a := hl (Or.inl rfl)
    have hb : l ≤ Fig2Poset.b := hl (Or.inr rfl)
    clear hl; revert l ha hb; decide
  · have hcases : (x = .a ∧ z = .b) ∨ (x = .b ∧ z = .a) ∨
        (x = .c ∧ z = .d) ∨ (x = .d ∧ z = .c) := by revert x z hxz hzx; decide
    rcases hcases with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun _ ↦ not_isGLB_pair_of_no_greatest (by decide))
    · exact Or.inr (Or.inr fun _ ↦ not_isGLB_pair_of_no_greatest (by decide))

/-- Ten-element bounded poset with least element `zero`, greatest element `one`, four atoms
`a, b, c, d`, and four coatoms `ap, bp, cp, dp`, where each atom lies strictly below the three
non-corresponding coatoms. -/
inductive Fig4Poset
  | zero | a | b | c | d | ap | bp | cp | dp | one
  deriving DecidableEq

/-- Enumeration of all ten elements of `Fig4Poset`. -/
instance instFintypeFig4Poset : Fintype Fig4Poset :=
  ⟨{.zero, .a, .b, .c, .d, .ap, .bp, .cp, .dp, .one}, fun x ↦ by cases x <;> simp⟩

/-- Coordinate embedding of `Fig4Poset` into `Bool × Bool × Bool × Bool`. -/
def fig4PosetCode : Fig4Poset → Bool × Bool × Bool × Bool
  | .zero => (false, false, false, false) | .a => (true, false, false, false)
  | .b => (false, true, false, false) | .c => (false, false, true, false)
  | .d => (false, false, false, true) | .ap => (false, true, true, true)
  | .bp => (true, false, true, true) | .cp => (true, true, false, true)
  | .dp => (true, true, true, false) | .one => (true, true, true, true)

private lemma fig4PosetCode_injective : Function.Injective fig4PosetCode := by decide

/-- Partial order on `Fig4Poset` induced by non-corresponding atom-coatom incidence. -/
instance instPartialOrderFig4Poset : PartialOrder Fig4Poset where
  le x y := fig4PosetCode x ≤ fig4PosetCode y
  le_refl _ := by exact le_rfl
  le_trans _ _ _ h₁ h₂ := by exact le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := by exact fig4PosetCode_injective (le_antisymm h₁ h₂)

/-- Decidable order relation on `Fig4Poset`. -/
instance instDecidableRelLeFig4Poset : DecidableRel (· ≤ · : Fig4Poset → Fig4Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (fig4PosetCode x ≤ fig4PosetCode y))

@[simp]
theorem fig4Poset_zero_le (x : Fig4Poset) : Fig4Poset.zero ≤ x := by revert x; decide

@[simp]
theorem fig4Poset_le_one (x : Fig4Poset) : x ≤ Fig4Poset.one := by revert x; decide

/-- Explicit characterization of the partial order on `Fig4Poset`. -/
theorem fig4Poset_le_iff {x y : Fig4Poset} :
    x ≤ y ↔ x = y ∨ x = .zero ∨ y = .one ∨
      (x = .a ∧ (y = .bp ∨ y = .cp ∨ y = .dp)) ∨
      (x = .b ∧ (y = .ap ∨ y = .cp ∨ y = .dp)) ∨
      (x = .c ∧ (y = .ap ∨ y = .bp ∨ y = .dp)) ∨
      (x = .d ∧ (y = .ap ∨ y = .bp ∨ y = .cp)) := by revert x y; decide

/-- Four-element crown poset with two minimal elements `a, b` strictly below two maximal elements
`c, d`. -/
inductive Fig5Poset
  | a | b | c | d
  deriving DecidableEq

/-- Enumeration of all four elements of `Fig5Poset`. -/
instance instFintypeFig5Poset : Fintype Fig5Poset :=
  ⟨{.a, .b, .c, .d}, fun x ↦ by cases x <;> simp⟩

/-- Coordinate embedding of `Fig5Poset` into `Bool × Bool × Bool × Bool`. -/
def fig5PosetCode : Fig5Poset → Bool × Bool × Bool × Bool
  | .a => (true, false, false, false) | .b => (false, true, false, false)
  | .c => (true, true, true, false) | .d => (true, true, false, true)

private lemma fig5PosetCode_injective : Function.Injective fig5PosetCode := by decide

/-- Partial order on `Fig5Poset` satisfying `{a, b} < {c, d}`. -/
instance instPartialOrderFig5Poset : PartialOrder Fig5Poset where
  le x y := fig5PosetCode x ≤ fig5PosetCode y
  le_refl _ := by exact le_rfl
  le_trans _ _ _ h₁ h₂ := by exact le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := by exact fig5PosetCode_injective (le_antisymm h₁ h₂)

/-- Decidable order relation on `Fig5Poset`. -/
instance instDecidableRelLeFig5Poset : DecidableRel (· ≤ · : Fig5Poset → Fig5Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (fig5PosetCode x ≤ fig5PosetCode y))

/-- Explicit characterization of the partial order on `Fig5Poset`. -/
theorem fig5Poset_le_iff {x y : Fig5Poset} :
    x ≤ y ↔ x = y ∨ ((x = .a ∨ x = .b) ∧ (y = .c ∨ y = .d)) := by revert x y; decide

/-- Characterization of pairwise least upper bounds in `Fig5Poset`: only comparable pairs possess
a least upper bound. -/
theorem fig5Poset_isLUB_pair_iff {x z w : Fig5Poset} :
    IsLUB {x, z} w ↔ (x ≤ z ∧ w = z) ∨ (z ≤ x ∧ w = x) := by
  refine isLUB_pair_comparable_iff fun x z _ hxz hzx ↦ ?_
  have hinc : (x = .a ∧ z = .b) ∨ (x = .b ∧ z = .a) ∨
      (x = .c ∧ z = .d) ∨ (x = .d ∧ z = .c) := by revert x z hxz hzx; decide
  rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact not_isLUB_pair_of_no_least (by decide)

/-- Characterization of pairwise greatest lower bounds in `Fig5Poset`: only comparable pairs
possess a greatest lower bound. -/
theorem fig5Poset_isGLB_pair_iff {x z m : Fig5Poset} :
    IsGLB {x, z} m ↔ (x ≤ z ∧ m = x) ∨ (z ≤ x ∧ m = z) := by
  refine isGLB_pair_comparable_iff fun x z _ hxz hzx ↦ ?_
  have hinc : (x = .a ∧ z = .b) ∨ (x = .b ∧ z = .a) ∨
      (x = .c ∧ z = .d) ∨ (x = .d ∧ z = .c) := by revert x z hxz hzx; decide
  rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact not_isGLB_pair_of_no_greatest (by decide)

/-- Six-element three-level poset `{d0, d1} < {m0, m1} < {e0, e1}` consisting of three two-element
antichains stacked in series. -/
inductive CrownThreePoset
  | d0 | d1 | m0 | m1 | e0 | e1
  deriving DecidableEq

/-- Enumeration of all six elements of `CrownThreePoset`. -/
instance instFintypeCrownThreePoset : Fintype CrownThreePoset :=
  ⟨{.d0, .d1, .m0, .m1, .e0, .e1}, fun x ↦ by cases x <;> simp⟩

/-- Coordinate embedding of `CrownThreePoset` into pairs of `Bool` triples. -/
def crownThreePosetCode : CrownThreePoset → (Bool × Bool × Bool) × (Bool × Bool × Bool)
  | .d0 => ((true, false, false), (false, false, false))
  | .d1 => ((false, true, false), (false, false, false))
  | .m0 => ((true, true, true), (false, false, false))
  | .m1 => ((true, true, false), (true, false, false))
  | .e0 => ((true, true, true), (true, true, false))
  | .e1 => ((true, true, true), (true, false, true))

private lemma crownThreePosetCode_injective : Function.Injective crownThreePosetCode := by decide

/-- Partial order on `CrownThreePoset` satisfying `{d0, d1} < {m0, m1} < {e0, e1}`. -/
instance instPartialOrderCrownThreePoset : PartialOrder CrownThreePoset where
  le x y := crownThreePosetCode x ≤ crownThreePosetCode y
  le_refl _ := by exact le_rfl
  le_trans _ _ _ h₁ h₂ := by exact le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := by exact crownThreePosetCode_injective (le_antisymm h₁ h₂)

/-- Decidable order relation on `CrownThreePoset`. -/
instance instDecidableRelLeCrownThreePoset :
    DecidableRel (· ≤ · : CrownThreePoset → CrownThreePoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (crownThreePosetCode x ≤ crownThreePosetCode y))

/-- Explicit characterization of the partial order on `CrownThreePoset`. -/
theorem crownThreePoset_le_iff {x y : CrownThreePoset} :
    x ≤ y ↔ x = y ∨ ((x = .d0 ∨ x = .d1) ∧ (y = .m0 ∨ y = .m1 ∨ y = .e0 ∨ y = .e1)) ∨
      ((x = .m0 ∨ x = .m1) ∧ (y = .e0 ∨ y = .e1)) := by revert x y; decide

private lemma crownThreePoset_incomparable {x z : CrownThreePoset}
    (hxz : ¬ x ≤ z) (hzx : ¬ z ≤ x) :
    ((x = .d0 ∧ z = .d1) ∨ (x = .d1 ∧ z = .d0) ∨ (x = .m0 ∧ z = .m1)) ∨
      ((x = .m1 ∧ z = .m0) ∨ (x = .e0 ∧ z = .e1) ∨ (x = .e1 ∧ z = .e0)) := by
  revert hxz hzx; cases x <;> cases z <;> decide

/-- Characterization of pairwise least upper bounds in `CrownThreePoset`: only comparable pairs
possess a least upper bound. -/
theorem crownThreePoset_isLUB_pair_iff {x z w : CrownThreePoset} :
    IsLUB {x, z} w ↔ (x ≤ z ∧ w = z) ∨ (z ≤ x ∧ w = x) := by
  refine isLUB_pair_comparable_iff fun x z _ hxz hzx ↦ ?_
  rcases crownThreePoset_incomparable hxz hzx with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    exact not_isLUB_pair_of_no_least (by decide)

/-- Characterization of pairwise greatest lower bounds in `CrownThreePoset`: only comparable pairs
possess a greatest lower bound. -/
theorem crownThreePoset_isGLB_pair_iff {x z m : CrownThreePoset} :
    IsGLB {x, z} m ↔ (x ≤ z ∧ m = x) ∨ (z ≤ x ∧ m = z) := by
  refine isGLB_pair_comparable_iff fun x z _ hxz hzx ↦ ?_
  rcases crownThreePoset_incomparable hxz hzx with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    exact not_isGLB_pair_of_no_greatest (by decide)

/-! ### Non-Closure of Tolerances Under Intersection (`Fig1Poset`) -/

private lemma isTolerance_iic_union_ici {P : Type*} [PartialOrder P] {bot top p q : P}
    (hbot : ∀ x : P, bot ≤ x) (htop : ∀ x : P, x ≤ top) (hqp : q ≤ p)
    (hcov : ∀ x : P, x ≤ p ∨ q ≤ x) :
    isTolerance (blockSq (Set.Iic p) ∪ blockSq (Set.Ici q)) := by
  let T := blockSq (Set.Iic p) ∪ blockSq (Set.Ici q)
  have hrefl : isRelRefl T := isRelRefl_def.mpr fun x ↦
    (hcov x).elim (fun hxp ↦ Or.inl ⟨hxp, hxp⟩) (fun hqx ↦ Or.inr ⟨hqx, hqx⟩)
  have hsymm : isRelSymm T := isRelSymm_union (isRelSymm_blockSq _) (isRelSymm_blockSq _)
  refine isTolerance_mk hrefl hsymm (posetToleranceConds_mk ?_ ?_ ?_ ?_)
  · intro x y z u w₁ w₂ hxy hzu hw₁ hw₂
    rcases hxy with ⟨hxp, hyp⟩ | ⟨hqx, hqy⟩
    · rcases hzu with ⟨hzp, hup⟩ | ⟨hqz, hqu⟩
      · refine Or.inl ⟨hw₁.2 ?_, hw₂.2 ?_⟩ <;> (rintro v (rfl | rfl) <;> assumption)
      · exact Or.inr ⟨hqz.trans (hw₁.1 (Or.inr rfl)), hqu.trans (hw₂.1 (Or.inr rfl))⟩
    · exact Or.inr ⟨hqx.trans (hw₁.1 (Or.inl rfl)), hqy.trans (hw₂.1 (Or.inl rfl))⟩
  · intro x y z u m₁ m₂ hxy hzu hm₁ hm₂
    rcases hxy with ⟨hxp, hyp⟩ | ⟨hqx, hqy⟩
    · exact Or.inl ⟨(hm₁.1 (Or.inl rfl)).trans hxp, (hm₂.1 (Or.inl rfl)).trans hyp⟩
    · rcases hzu with ⟨hzp, hup⟩ | ⟨hqz, hqu⟩
      · exact Or.inl ⟨(hm₁.1 (Or.inr rfl)).trans hzp, (hm₂.1 (Or.inr rfl)).trans hup⟩
      · refine Or.inr ⟨hm₁.2 ?_, hm₂.2 ?_⟩ <;> (rintro v (rfl | rfl) <;> assumption)
  · intro _ x y z hxy hyz
    by_cases hyp : y ≤ p
    · by_cases hqy : q ≤ y
      · exact ⟨bot, top, hbot x, hbot y, hbot z, htop x, htop y, htop z,
          Or.inl ⟨hbot p, hyp⟩, Or.inr ⟨hqy, htop q⟩⟩
      · have hxp : x ≤ p := (hxy.resolve_right fun h ↦ hqy h.2).1
        have hzp : z ≤ p := (hyz.resolve_right fun h ↦ hqy h.1).2
        exact ⟨bot, p, hbot x, hbot y, hbot z, hxp, hyp, hzp,
          Or.inl ⟨hbot p, hyp⟩, Or.inl ⟨hyp, le_rfl⟩⟩
    · have hxy' : q ≤ x ∧ q ≤ y := hxy.resolve_left fun h ↦ hyp h.2
      have hyz' : q ≤ y ∧ q ≤ z := hyz.resolve_left fun h ↦ hyp h.1
      exact ⟨q, top, hxy'.1, hxy'.2, hyz'.2, htop x, htop y, htop z,
        Or.inr ⟨le_rfl, hxy'.2⟩, Or.inr ⟨hxy'.2, htop q⟩⟩
  · intro _ x y hxy
    by_cases hb1 : (x, y) ∈ blockSq (Set.Iic p)
    · by_cases hb2 : (x, y) ∈ blockSq (Set.Ici q)
      · refine ⟨q, p, Or.inl ⟨hqp, le_rfl⟩, hb2.1, hb2.2, hb1.1, hb1.2, fun v _ _ ↦ ?_⟩
        exact (hcov v).elim (fun hvp ↦ ⟨Or.inl ⟨hvp, hqp⟩, Or.inl ⟨hvp, le_rfl⟩⟩)
          (fun hqv ↦ ⟨Or.inr ⟨hqv, le_rfl⟩, Or.inr ⟨hqv, hqp⟩⟩)
      · refine ⟨bot, p, Or.inl ⟨hbot p, le_rfl⟩, hbot x, hbot y, hb1.1, hb1.2,
          fun v hvx hvy ↦ ?_⟩
        have hvp : v ≤ p := by
          by_contra hnv
          exact hb2 ⟨(hvx.resolve_left fun h ↦ hnv h.1).2, (hvy.resolve_left fun h ↦ hnv h.1).2⟩
        exact ⟨Or.inl ⟨hvp, hbot p⟩, Or.inl ⟨hvp, le_rfl⟩⟩
    · have hb2 : q ≤ x ∧ q ≤ y := hxy.resolve_left hb1
      refine ⟨q, top, Or.inr ⟨le_rfl, htop q⟩, hb2.1, hb2.2, htop x, htop y,
        fun v hvx hvy ↦ ?_⟩
      have hqv : q ≤ v := by
        by_contra hnv
        exact hb1 ⟨(hvx.resolve_right fun h ↦ hnv h.1).2, (hvy.resolve_right fun h ↦ hnv h.1).2⟩
      exact ⟨Or.inr ⟨hqv, le_rfl⟩, Or.inr ⟨hqv, htop q⟩⟩

/-- First tolerance `{zero, a, b, c}² ∪ {b, c, d, one}²` on `Fig1Poset`. -/
def fig1Tol1 : Set (Fig1Poset × Fig1Poset) :=
  blockSq {.zero, .a, .b, .c} ∪ blockSq {.b, .c, .d, .one}

/-- Unfolding equation for `fig1Tol1`. -/
theorem fig1Tol1_def :
    fig1Tol1 = blockSq {.zero, .a, .b, .c} ∪ blockSq {.b, .c, .d, .one} := by
  rfl

@[simp]
theorem mem_fig1Tol1_iff {x y : Fig1Poset} :
    (x, y) ∈ fig1Tol1 ↔
      (x ∈ ({.zero, .a, .b, .c} : Set Fig1Poset) ∧ y ∈ ({.zero, .a, .b, .c} : Set Fig1Poset)) ∨
        (x ∈ ({.b, .c, .d, .one} : Set Fig1Poset) ∧
          y ∈ ({.b, .c, .d, .one} : Set Fig1Poset)) := by
  rfl

/-- Second tolerance `{zero, a, b, d}² ∪ {a, c, d, one}²` on `Fig1Poset`. -/
def fig1Tol2 : Set (Fig1Poset × Fig1Poset) :=
  blockSq {.zero, .a, .b, .d} ∪ blockSq {.a, .c, .d, .one}

/-- Unfolding equation for `fig1Tol2`. -/
theorem fig1Tol2_def :
    fig1Tol2 = blockSq {.zero, .a, .b, .d} ∪ blockSq {.a, .c, .d, .one} := by
  rfl

@[simp]
theorem mem_fig1Tol2_iff {x y : Fig1Poset} :
    (x, y) ∈ fig1Tol2 ↔
      (x ∈ ({.zero, .a, .b, .d} : Set Fig1Poset) ∧ y ∈ ({.zero, .a, .b, .d} : Set Fig1Poset)) ∨
        (x ∈ ({.a, .c, .d, .one} : Set Fig1Poset) ∧
          y ∈ ({.a, .c, .d, .one} : Set Fig1Poset)) := by
  rfl

/-- `fig1Tol1` is a tolerance on `Fig1Poset`. -/
theorem fig1Tol1_mem_tol : fig1Tol1 ∈ tol Fig1Poset := by
  have heq : fig1Tol1 = blockSq (Set.Iic Fig1Poset.c) ∪ blockSq (Set.Ici Fig1Poset.b) := by
    ext ⟨x, y⟩
    simp only [mem_fig1Tol1_iff, Set.mem_union, mem_blockSq_iff, Set.mem_Iic, Set.mem_Ici,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x y
    decide
  rw [mem_tol_iff, heq]
  exact isTolerance_iic_union_ici fig1Poset_zero_le fig1Poset_le_one (by decide) (by decide)

/-- `fig1Tol1` is not a congruence on `Fig1Poset`. -/
theorem fig1Tol1_notMem_con : fig1Tol1 ∉ con Fig1Poset := by
  intro hcon
  rw [mem_con_iff, isCongruence_def, isRelTrans_def] at hcon
  have h01 : (Fig1Poset.zero, Fig1Poset.one) ∈ fig1Tol1 :=
    hcon.2 (by simp : (.zero, .b) ∈ fig1Tol1) (by simp : (.b, .one) ∈ fig1Tol1)
  simp at h01

/-- `fig1Tol2` is a tolerance on `Fig1Poset`. -/
theorem fig1Tol2_mem_tol : fig1Tol2 ∈ tol Fig1Poset := by
  have heq : fig1Tol2 = blockSq (Set.Iic Fig1Poset.d) ∪ blockSq (Set.Ici Fig1Poset.a) := by
    ext ⟨x, y⟩
    simp only [mem_fig1Tol2_iff, Set.mem_union, mem_blockSq_iff, Set.mem_Iic, Set.mem_Ici,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x y
    decide
  rw [mem_tol_iff, heq]
  exact isTolerance_iic_union_ici fig1Poset_zero_le fig1Poset_le_one (by decide) (by decide)

/-- `fig1Tol2` is not a congruence on `Fig1Poset`. -/
theorem fig1Tol2_notMem_con : fig1Tol2 ∉ con Fig1Poset := by
  intro hcon
  rw [mem_con_iff, isCongruence_def, isRelTrans_def] at hcon
  have h01 : (Fig1Poset.zero, Fig1Poset.one) ∈ fig1Tol2 :=
    hcon.2 (by simp : (.zero, .a) ∈ fig1Tol2) (by simp : (.a, .one) ∈ fig1Tol2)
  simp at h01

/-- Block decomposition of the intersection `fig1Tol1 ∩ fig1Tol2`. -/
theorem fig1Tol1_inter_fig1Tol2_eq :
    fig1Tol1 ∩ fig1Tol2 =
      blockSq {.zero, .a, .b} ∪ blockSq {.a, .c} ∪ blockSq {.b, .d} ∪ blockSq {.c, .d, .one} := by
  ext ⟨x, y⟩
  cases x <;> cases y <;> simp

/-- The lower three-element subset `{zero, a, b}` of `Fig1Poset` is not bi-directed. -/
theorem not_isBiDirected_fig1_lower :
    ¬ isBiDirected ({Fig1Poset.zero, .a, .b} : Set Fig1Poset) := by
  rw [isBiDirected_def]
  intro h
  obtain ⟨u, hu, hau, hbu⟩ := (h (by simp : Fig1Poset.a ∈ _) (by simp : Fig1Poset.b ∈ _)).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  revert u hu hau hbu
  decide

/-- The upper three-element subset `{c, d, one}` of `Fig1Poset` is not bi-directed. -/
theorem not_isBiDirected_fig1_upper :
    ¬ isBiDirected ({Fig1Poset.c, .d, .one} : Set Fig1Poset) := by
  rw [isBiDirected_def]
  intro h
  obtain ⟨z, hz, hzc, hzd⟩ := (h (by simp : Fig1Poset.c ∈ _) (by simp : Fig1Poset.d ∈ _)).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  revert z hz hzc hzd
  decide

/-- The intersection `fig1Tol1 ∩ fig1Tol2` is not a tolerance on `Fig1Poset`. -/
theorem fig1Tol1_inter_fig1Tol2_notMem_tol : fig1Tol1 ∩ fig1Tol2 ∉ tol Fig1Poset := by
  intro htol
  have hne_univ : fig1Tol1 ∩ fig1Tol2 ≠ Set.univ := fun huniv ↦ by
    have h01 : (Fig1Poset.zero, Fig1Poset.one) ∈ fig1Tol1 ∩ fig1Tol2 := huniv ▸ Set.mem_univ _
    simp at h01
  have hTol : isTolerance (fig1Tol1 ∩ fig1Tol2) := mem_tol_iff.mp htol
  have hB : ({Fig1Poset.zero, .a, .b} : Set Fig1Poset) ∈
      blocks Fig1Poset (fig1Tol1 ∩ fig1Tol2) := by
    rw [mem_blocks_iff, isBlock_iff_forall_notMem (isTolerance_refl hTol) (isTolerance_symm hTol)]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      cases x <;> cases y <;> simp_all
    · cases x <;> simp_all
  exact not_isBiDirected_fig1_lower
    (block_isBiDirected_and_ordConnected_of_ne_univ htol hne_univ hB).1

/-! ### Non-Lattice Structure of $(\mathrm{Tol}\,\mathbf{P}, \subseteq)$ and
$(\mathrm{Con}\,\mathbf{P}, \subseteq)$ (`Fig2Poset`) -/

private lemma isCongruence_iic_union_diagRel {P : Type*} [PartialOrder P] {bot p : P}
    (hbot : ∀ x : P, bot ≤ x)
    (hlub : ∀ ⦃x z w : P⦄, IsLUB {x, z} w → (x ≤ z ∧ w = z) ∨ (z ≤ x ∧ w = x)) :
    isCongruence (blockSq (Set.Iic p) ∪ diagRel P) := by
  let T := blockSq (Set.Iic p) ∪ diagRel P
  have hrefl_pt : ∀ x : P, (x, x) ∈ T := fun _ ↦ Or.inr (mem_diagRel_iff.mpr rfl)
  have hrefl : isRelRefl T := isRelRefl_def.mpr hrefl_pt
  have hsymm : isRelSymm T := isRelSymm_union (isRelSymm_blockSq _) isRelSymm_diagRel
  have htrans : isRelTrans T := isRelTrans_def.mpr fun _ _ _ hxy hyz ↦
    hxy.elim (fun ⟨hxp, hyp⟩ ↦ hyz.elim (fun ⟨_, hzp⟩ ↦ Or.inl ⟨hxp, hzp⟩)
      fun hyz_eq ↦ Or.inl ⟨hxp, mem_diagRel_iff.mp hyz_eq ▸ hyp⟩)
      fun hxy_eq ↦ mem_diagRel_iff.mp hxy_eq ▸ hyz
  refine isCongruence_def.mpr ⟨isTolerance_mk hrefl hsymm (posetToleranceConds_mk ?_ ?_ ?_ ?_),
    htrans⟩
  · intro x y z u w₁ w₂ hxy hzu hw₁ hw₂
    rcases hxy with ⟨hxp, hyp⟩ | hxy_eq
    · rcases hzu with ⟨hzp, hup⟩ | hzu_eq
      · refine Or.inl ⟨hw₁.2 ?_, hw₂.2 ?_⟩ <;> (rintro v (rfl | rfl) <;> assumption)
      · rw [mem_diagRel_iff] at hzu_eq
        subst hzu_eq
        by_cases hzp : z ≤ p
        · refine Or.inl ⟨hw₁.2 ?_, hw₂.2 ?_⟩ <;> (rintro v (rfl | rfl) <;> assumption)
        · have hw₁_eq : w₁ = z :=
            (hlub hw₁).elim And.right fun ⟨hzx, _⟩ ↦ absurd (hzx.trans hxp) hzp
          have hw₂_eq : w₂ = z :=
            (hlub hw₂).elim And.right fun ⟨hzy, _⟩ ↦ absurd (hzy.trans hyp) hzp
          exact Or.inr (mem_diagRel_iff.mpr (hw₁_eq.trans hw₂_eq.symm))
    · rw [mem_diagRel_iff] at hxy_eq
      subst hxy_eq
      rcases hzu with ⟨hzp, hup⟩ | hzu_eq
      · by_cases hxp : x ≤ p
        · refine Or.inl ⟨hw₁.2 ?_, hw₂.2 ?_⟩ <;> (rintro v (rfl | rfl) <;> assumption)
        · have hw₁_eq : w₁ = x :=
            (hlub hw₁).elim (fun ⟨hxz, _⟩ ↦ absurd (hxz.trans hzp) hxp) And.right
          have hw₂_eq : w₂ = x :=
            (hlub hw₂).elim (fun ⟨hxu, _⟩ ↦ absurd (hxu.trans hup) hxp) And.right
          exact Or.inr (mem_diagRel_iff.mpr (hw₁_eq.trans hw₂_eq.symm))
      · rw [mem_diagRel_iff] at hzu_eq
        subst hzu_eq
        exact Or.inr (mem_diagRel_iff.mpr (hw₁.unique hw₂))
  · intro x y z u m₁ m₂ hxy hzu hm₁ hm₂
    rcases hxy with ⟨hxp, hyp⟩ | hxy_eq
    · exact Or.inl ⟨(hm₁.1 (Or.inl rfl)).trans hxp, (hm₂.1 (Or.inl rfl)).trans hyp⟩
    · rcases hzu with ⟨hzp, hup⟩ | hzu_eq
      · exact Or.inl ⟨(hm₁.1 (Or.inr rfl)).trans hzp, (hm₂.1 (Or.inr rfl)).trans hup⟩
      · rw [mem_diagRel_iff] at hxy_eq hzu_eq
        subst hxy_eq hzu_eq
        exact Or.inr (mem_diagRel_iff.mpr (hm₁.unique hm₂))
  · intro _ x y z hxy hyz
    by_cases hyp : y ≤ p
    · have hxp : x ≤ p := hxy.elim And.left fun h ↦ (mem_diagRel_iff.mp h).symm ▸ hyp
      have hzp : z ≤ p := hyz.elim And.right fun h ↦ mem_diagRel_iff.mp h ▸ hyp
      exact ⟨bot, p, hbot x, hbot y, hbot z, hxp, hyp, hzp,
        Or.inl ⟨hbot p, hyp⟩, Or.inl ⟨hyp, le_rfl⟩⟩
    · have hxy_eq : x = y := mem_diagRel_iff.mp (hxy.resolve_left fun h ↦ hyp h.2)
      have hyz_eq : y = z := mem_diagRel_iff.mp (hyz.resolve_left fun h ↦ hyp h.1)
      subst hxy_eq hyz_eq
      exact ⟨x, x, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, hrefl_pt x, hrefl_pt x⟩
  · intro _ x y hxy
    rcases hxy with ⟨hxp, hyp⟩ | hxy_eq
    · refine ⟨bot, p, Or.inl ⟨hbot p, le_rfl⟩, hbot x, hbot y, hxp, hyp, fun v hvx _ ↦ ?_⟩
      have hvp : v ≤ p := hvx.elim And.left fun h ↦ (mem_diagRel_iff.mp h).symm ▸ hxp
      exact ⟨Or.inl ⟨hvp, hbot p⟩, Or.inl ⟨hvp, le_rfl⟩⟩
    · rw [mem_diagRel_iff] at hxy_eq
      subst hxy_eq
      exact ⟨x, x, hrefl_pt x, le_rfl, le_rfl, le_rfl, le_rfl, fun _ hvx _ ↦ ⟨hvx, hvx⟩⟩

/-- First congruence `{zero, a}² ∪ {b}² ∪ {c}² ∪ {d}²` on `Fig2Poset`. -/
def fig2Tol1 : Set (Fig2Poset × Fig2Poset) :=
  blockSq {.zero, .a} ∪ blockSq {.b} ∪ blockSq {.c} ∪ blockSq {.d}

/-- Unfolding equation for `fig2Tol1`. -/
theorem fig2Tol1_def :
    fig2Tol1 = blockSq {.zero, .a} ∪ blockSq {.b} ∪ blockSq {.c} ∪ blockSq {.d} := rfl

@[simp]
theorem mem_fig2Tol1_iff {x y : Fig2Poset} :
    (x, y) ∈ fig2Tol1 ↔
      (x ∈ ({.zero, .a} : Set Fig2Poset) ∧ y ∈ ({.zero, .a} : Set Fig2Poset)) ∨ x = y := by
  cases x <;> cases y <;> simp [fig2Tol1_def]

/-- Second congruence `{zero, b}² ∪ {a}² ∪ {c}² ∪ {d}²` on `Fig2Poset`. -/
def fig2Tol2 : Set (Fig2Poset × Fig2Poset) :=
  blockSq {.zero, .b} ∪ blockSq {.a} ∪ blockSq {.c} ∪ blockSq {.d}

/-- Unfolding equation for `fig2Tol2`. -/
theorem fig2Tol2_def :
    fig2Tol2 = blockSq {.zero, .b} ∪ blockSq {.a} ∪ blockSq {.c} ∪ blockSq {.d} := rfl

@[simp]
theorem mem_fig2Tol2_iff {x y : Fig2Poset} :
    (x, y) ∈ fig2Tol2 ↔
      (x ∈ ({.zero, .b} : Set Fig2Poset) ∧ y ∈ ({.zero, .b} : Set Fig2Poset)) ∨ x = y := by
  cases x <;> cases y <;> simp [fig2Tol2_def]

/-- Third congruence `{zero, a, b, c}² ∪ {d}²` on `Fig2Poset`. -/
def fig2Tol3 : Set (Fig2Poset × Fig2Poset) := blockSq {.zero, .a, .b, .c} ∪ blockSq {.d}

/-- Unfolding equation for `fig2Tol3`. -/
theorem fig2Tol3_def : fig2Tol3 = blockSq {.zero, .a, .b, .c} ∪ blockSq {.d} := rfl

@[simp]
theorem mem_fig2Tol3_iff {x y : Fig2Poset} :
    (x, y) ∈ fig2Tol3 ↔
      (x ∈ ({.zero, .a, .b, .c} : Set Fig2Poset) ∧
        y ∈ ({.zero, .a, .b, .c} : Set Fig2Poset)) ∨ (x = .d ∧ y = .d) := Iff.rfl

/-- Fourth congruence `{zero, a, b, d}² ∪ {c}²` on `Fig2Poset`. -/
def fig2Tol4 : Set (Fig2Poset × Fig2Poset) := blockSq {.zero, .a, .b, .d} ∪ blockSq {.c}

/-- Unfolding equation for `fig2Tol4`. -/
theorem fig2Tol4_def : fig2Tol4 = blockSq {.zero, .a, .b, .d} ∪ blockSq {.c} := rfl

@[simp]
theorem mem_fig2Tol4_iff {x y : Fig2Poset} :
    (x, y) ∈ fig2Tol4 ↔
      (x ∈ ({.zero, .a, .b, .d} : Set Fig2Poset) ∧
        y ∈ ({.zero, .a, .b, .d} : Set Fig2Poset)) ∨ (x = .c ∧ y = .c) := Iff.rfl

private lemma fig2_mem_con_of_eq_iic {T : Set (Fig2Poset × Fig2Poset)} (p : Fig2Poset)
    (heq : T = blockSq (Set.Iic p) ∪ diagRel Fig2Poset) : T ∈ con Fig2Poset := by
  rw [mem_con_iff, heq]
  exact isCongruence_iic_union_diagRel fig2Poset_zero_le fun _ _ _ hw ↦
    fig2Poset_isLUB_pair_iff.mp hw

/-- `fig2Tol1` is a congruence on `Fig2Poset`. -/
theorem fig2Tol1_mem_con : fig2Tol1 ∈ con Fig2Poset :=
  fig2_mem_con_of_eq_iic .a (by
    ext ⟨x, y⟩; simp only [mem_fig2Tol1_iff, Set.mem_union, mem_blockSq_iff, Set.mem_Iic,
      mem_diagRel_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x y; decide)

/-- `fig2Tol2` is a congruence on `Fig2Poset`. -/
theorem fig2Tol2_mem_con : fig2Tol2 ∈ con Fig2Poset :=
  fig2_mem_con_of_eq_iic .b (by
    ext ⟨x, y⟩; simp only [mem_fig2Tol2_iff, Set.mem_union, mem_blockSq_iff, Set.mem_Iic,
      mem_diagRel_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x y; decide)

/-- `fig2Tol3` is a congruence on `Fig2Poset`. -/
theorem fig2Tol3_mem_con : fig2Tol3 ∈ con Fig2Poset :=
  fig2_mem_con_of_eq_iic .c (by
    ext ⟨x, y⟩; simp only [mem_fig2Tol3_iff, Set.mem_union, mem_blockSq_iff, Set.mem_Iic,
      mem_diagRel_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x y; decide)

/-- `fig2Tol4` is a congruence on `Fig2Poset`. -/
theorem fig2Tol4_mem_con : fig2Tol4 ∈ con Fig2Poset :=
  fig2_mem_con_of_eq_iic .d (by
    ext ⟨x, y⟩; simp only [mem_fig2Tol4_iff, Set.mem_union, mem_blockSq_iff, Set.mem_Iic,
      mem_diagRel_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x y; decide)

/-- `fig2Tol1` is a tolerance on `Fig2Poset`. -/
theorem fig2Tol1_mem_tol : fig2Tol1 ∈ tol Fig2Poset := mem_tol_of_mem_con fig2Tol1_mem_con

/-- `fig2Tol2` is a tolerance on `Fig2Poset`. -/
theorem fig2Tol2_mem_tol : fig2Tol2 ∈ tol Fig2Poset := mem_tol_of_mem_con fig2Tol2_mem_con

/-- `fig2Tol3` is a tolerance on `Fig2Poset`. -/
theorem fig2Tol3_mem_tol : fig2Tol3 ∈ tol Fig2Poset := mem_tol_of_mem_con fig2Tol3_mem_con

/-- `fig2Tol4` is a tolerance on `Fig2Poset`. -/
theorem fig2Tol4_mem_tol : fig2Tol4 ∈ tol Fig2Poset := mem_tol_of_mem_con fig2Tol4_mem_con

private lemma minimal_tol_upperBound_fig2_aux {M : Set (Fig2Poset × Fig2Poset)}
    (hM : M ∈ tol Fig2Poset) (h1M : fig2Tol1 ⊆ M) (h2M : fig2Tol2 ⊆ M)
    (p q : Fig2Poset) (h0q_not : (Fig2Poset.zero, q) ∉ M)
    (hpq : ∀ v : Fig2Poset, .a ≤ v → .b ≤ v → v = p ∨ v = q)
    (hsub : M ⊆ Set.Icc .zero p ×ˢ Set.Icc .zero p ∪ diagRel Fig2Poset) :
    Minimal (fun T ↦ T ∈ tol Fig2Poset ∧ fig2Tol1 ⊆ T ∧ fig2Tol2 ⊆ T) M := by
  refine ⟨⟨hM, h1M, h2M⟩, fun T ⟨hT, h1T, h2T⟩ hTM ↦ ?_⟩
  have hne : T ≠ Set.univ := fun huniv ↦ h0q_not (hTM (huniv ▸ Set.mem_univ _))
  obtain ⟨_, v, _, _, _, hav, _, hbv, _, h0v⟩ := isTolerance_three (mem_tol_iff.mp hT) hne
    (h1T (by simp : (.a, .zero) ∈ fig2Tol1)) (h2T (by simp : (.zero, .b) ∈ fig2Tol2))
  have hv_eq : v = p := (hpq v hav hbv).resolve_right fun hvq ↦ h0q_not (hTM (hvq ▸ h0v))
  have hicc := icc_prod_subset_of_mem hT (hv_eq ▸ h0v)
  exact fun _ hxy ↦ (hsub hxy).elim (fun h ↦ hicc h) (fun h ↦ diagRel_subset_of_mem_tol hT h)

/-- `fig2Tol3` is a minimal upper bound of `{fig2Tol1, fig2Tol2}` in
$(\mathrm{Tol}\,\mathbf{P}, \subseteq)$. -/
theorem minimal_tol_upperBound_fig2Tol3 :
    Minimal (fun T ↦ T ∈ tol Fig2Poset ∧ fig2Tol1 ⊆ T ∧ fig2Tol2 ⊆ T) fig2Tol3 :=
  minimal_tol_upperBound_fig2_aux fig2Tol3_mem_tol
    (by rintro ⟨x, y⟩ h; cases x <;> cases y <;> simp_all)
    (by rintro ⟨x, y⟩ h; cases x <;> cases y <;> simp_all)
    .c .d (by simp) (by decide)
    (by rintro ⟨x, y⟩ h
        simp only [mem_fig2Tol3_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        simp only [Set.mem_union, Set.mem_prod, Set.mem_Icc, mem_diagRel_iff]; revert x y h; decide)

/-- `fig2Tol4` is a minimal upper bound of `{fig2Tol1, fig2Tol2}` in
$(\mathrm{Tol}\,\mathbf{P}, \subseteq)$. -/
theorem minimal_tol_upperBound_fig2Tol4 :
    Minimal (fun T ↦ T ∈ tol Fig2Poset ∧ fig2Tol1 ⊆ T ∧ fig2Tol2 ⊆ T) fig2Tol4 :=
  minimal_tol_upperBound_fig2_aux fig2Tol4_mem_tol
    (by rintro ⟨x, y⟩ h; cases x <;> cases y <;> simp_all)
    (by rintro ⟨x, y⟩ h; cases x <;> cases y <;> simp_all)
    .d .c (by simp) (by decide)
    (by rintro ⟨x, y⟩ h
        simp only [mem_fig2Tol4_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        simp only [Set.mem_union, Set.mem_prod, Set.mem_Icc, mem_diagRel_iff]; revert x y h; decide)

/-- `fig2Tol3` is a minimal upper bound of `{fig2Tol1, fig2Tol2}` in
$(\mathrm{Con}\,\mathbf{P}, \subseteq)$. -/
theorem minimal_con_upperBound_fig2Tol3 :
    Minimal (fun T ↦ T ∈ con Fig2Poset ∧ fig2Tol1 ⊆ T ∧ fig2Tol2 ⊆ T) fig2Tol3 :=
  ⟨⟨fig2Tol3_mem_con, minimal_tol_upperBound_fig2Tol3.prop.2⟩,
    fun _ hT hle ↦ minimal_tol_upperBound_fig2Tol3.2 ⟨con_subset_tol hT.1, hT.2⟩ hle⟩

/-- `fig2Tol4` is a minimal upper bound of `{fig2Tol1, fig2Tol2}` in
$(\mathrm{Con}\,\mathbf{P}, \subseteq)$. -/
theorem minimal_con_upperBound_fig2Tol4 :
    Minimal (fun T ↦ T ∈ con Fig2Poset ∧ fig2Tol1 ⊆ T ∧ fig2Tol2 ⊆ T) fig2Tol4 :=
  ⟨⟨fig2Tol4_mem_con, minimal_tol_upperBound_fig2Tol4.prop.2⟩,
    fun _ hT hle ↦ minimal_tol_upperBound_fig2Tol4.2 ⟨con_subset_tol hT.1, hT.2⟩ hle⟩

private lemma not_exists_lub_of_two_minimal {α : Type*} [PartialOrder α] {s : Set α}
    {x₁ x₂ m₁ m₂ : α} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    (hm₁ : Minimal (fun t ↦ t ∈ s ∧ x₁ ≤ t ∧ x₂ ≤ t) m₁)
    (hm₂ : Minimal (fun t ↦ t ∈ s ∧ x₁ ≤ t ∧ x₂ ≤ t) m₂) (hne : m₁ ≠ m₂) :
    ¬ ∃ t : s, IsLUB ({⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩} : Set s) t := by
  rintro ⟨t, hLub⟩
  have hx₁t : x₁ ≤ t.1 := hLub.1 (Or.inl rfl)
  have hx₂t : x₂ ≤ t.1 := hLub.1 (Or.inr rfl)
  have htm₁ : t.1 ≤ m₁ := @hLub.2 ⟨m₁, hm₁.prop.1⟩ fun y hy ↦ by
    rcases hy with rfl | rfl <;> [exact hm₁.prop.2.1; exact hm₁.prop.2.2]
  have htm₂ : t.1 ≤ m₂ := @hLub.2 ⟨m₂, hm₂.prop.1⟩ fun y hy ↦ by
    rcases hy with rfl | rfl <;> [exact hm₂.prop.2.1; exact hm₂.prop.2.2]
  exact hne ((le_antisymm htm₁ (hm₁.2 ⟨t.2, hx₁t, hx₂t⟩ htm₁)).symm.trans
    (le_antisymm htm₂ (hm₂.2 ⟨t.2, hx₁t, hx₂t⟩ htm₂)))

private lemma fig2Tol3_ne_fig2Tol4 : fig2Tol3 ≠ fig2Tol4 := fun heq ↦ by
  have hmem : (Fig2Poset.zero, Fig2Poset.c) ∈ fig2Tol4 := heq ▸ (by simp : (.zero, .c) ∈ fig2Tol3)
  simp at hmem

/-- The pair `{fig2Tol1, fig2Tol2}` has no least upper bound in the tolerance poset
`(tol Fig2Poset, ⊆)`. -/
theorem not_exists_lub_tol_fig2 :
    ¬ ∃ T : tol Fig2Poset,
      IsLUB ({⟨fig2Tol1, fig2Tol1_mem_tol⟩, ⟨fig2Tol2, fig2Tol2_mem_tol⟩} : Set (tol Fig2Poset))
        T :=
  not_exists_lub_of_two_minimal fig2Tol1_mem_tol fig2Tol2_mem_tol
    minimal_tol_upperBound_fig2Tol3 minimal_tol_upperBound_fig2Tol4 fig2Tol3_ne_fig2Tol4

/-- The pair `{fig2Tol1, fig2Tol2}` has no least upper bound in the congruence poset
`(con Fig2Poset, ⊆)`. -/
theorem not_exists_lub_con_fig2 :
    ¬ ∃ T : con Fig2Poset,
      IsLUB ({⟨fig2Tol1, fig2Tol1_mem_con⟩, ⟨fig2Tol2, fig2Tol2_mem_con⟩} : Set (con Fig2Poset))
        T :=
  not_exists_lub_of_two_minimal fig2Tol1_mem_con fig2Tol2_mem_con
    minimal_con_upperBound_fig2Tol3 minimal_con_upperBound_fig2Tol4 fig2Tol3_ne_fig2Tol4

/-! ### Intrinsic Relative Complementation Versus Congruences (`CrownThreePoset`) -/

private def crownThreeRelComp (x y q : CrownThreePoset) : CrownThreePoset :=
  if q = x then y else if q = y then x else if q = .m0 then .m1 else .m0

/-- Every closed interval `[x, y]` of `CrownThreePoset` is a complemented poset. -/
theorem isRelativelyComplemented_crownThreePoset :
    isRelativelyComplemented CrownThreePoset := by
  rw [isRelativelyComplemented_iff]
  rintro x y hxy q ⟨hxq, hqy⟩
  refine ⟨crownThreeRelComp x y q, ?_, ?_, ?_⟩
  · simp only [Set.mem_Icc]; revert x y q hxy hxq hqy; decide
  · rintro u ⟨hxu, huy⟩ hqu hfu
    cases x <;> cases y <;> revert q u hxy hxq hqy hxu huy hqu hfu <;> decide
  · rintro l ⟨hxl, hly⟩ hlq hlf
    cases x <;> cases y <;> revert q l hxy hxq hqy hxl hly hlq hlf <;> decide

/-- Non-congruence tolerance `{d0, m0}² ∪ {m0, e0}² ∪ diagRel CrownThreePoset` on
`CrownThreePoset`. -/
def crownThreeNonConTol : Set (CrownThreePoset × CrownThreePoset) :=
  blockSq {.d0, .m0} ∪ blockSq {.m0, .e0} ∪ diagRel CrownThreePoset

/-- Unfolding equation for `crownThreeNonConTol`. -/
theorem crownThreeNonConTol_def :
    crownThreeNonConTol =
      blockSq {.d0, .m0} ∪ blockSq {.m0, .e0} ∪ diagRel CrownThreePoset := rfl

@[simp]
theorem mem_crownThreeNonConTol_iff {x y : CrownThreePoset} :
    (x, y) ∈ crownThreeNonConTol ↔
      (x ∈ ({.d0, .m0} : Set CrownThreePoset) ∧ y ∈ ({.d0, .m0} : Set CrownThreePoset)) ∨
        (x ∈ ({.m0, .e0} : Set CrownThreePoset) ∧ y ∈ ({.m0, .e0} : Set CrownThreePoset)) ∨
        x = y := by
  simp only [crownThreeNonConTol_def, Set.mem_union, mem_blockSq_iff, mem_diagRel_iff, or_assoc]

private lemma crownThree_mem_chain {a q : CrownThreePoset}
    (h : (a, q) ∈ crownThreeNonConTol) (hne : a ≠ q) :
    (a = .d0 ∨ a = .m0 ∨ a = .e0) ∧ (q = .d0 ∨ q = .m0 ∨ q = .e0) := by
  cases a <;> cases q <;> simp_all

private lemma crownThree_no_between {x a q : CrownThreePoset}
    (hax : a ≤ x) (hxq : x ≤ q) (hax_ne : a ≠ x) (hxq_ne : x ≠ q)
    (ha : a = .d0 ∨ a = .m0 ∨ a = .e0) (hq : q = .d0 ∨ q = .m0 ∨ q = .e0) :
    (a, q) ∉ crownThreeNonConTol := by
  simp only [mem_crownThreeNonConTol_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> revert a q hax hxq hax_ne hxq_ne ha hq <;> decide

private lemma crownThree_chain_lt {a q : CrownThreePoset} (haq : a ≤ q) (hne : a ≠ q)
    (ha : a = .d0 ∨ a = .m0 ∨ a = .e0) (hq : q = .d0 ∨ q = .m0 ∨ q = .e0) :
    (a = .d0 ∨ a = .m0) ∧ (q = .m0 ∨ q = .e0) := by
  revert a q haq hne ha hq; decide

private lemma crownThreeNonConTol_mixed {x y z u : CrownThreePoset}
    (hxz : x ≤ z) (huy : u ≤ y)
    (hxy : (x, y) ∈ crownThreeNonConTol) (hzu : (z, u) ∈ crownThreeNonConTol) :
    (z, y) ∈ crownThreeNonConTol ∧ (x, u) ∈ crownThreeNonConTol := by
  by_cases hxz_eq : x = z
  · subst hxz_eq; exact ⟨hxy, hzu⟩
  · by_cases huy_eq : u = y
    · subst huy_eq; exact ⟨hzu, hxy⟩
    · by_cases hxy_eq : x = y
      · subst hxy_eq
        have hzu_ne : z ≠ u := fun h ↦ hxz_eq (le_antisymm hxz (h ▸ huy))
        obtain ⟨hz_c, hu_c⟩ := crownThree_mem_chain hzu hzu_ne
        have huz : (u, z) ∈ crownThreeNonConTol := by
          simpa only [mem_crownThreeNonConTol_iff, and_comm, eq_comm] using hzu
        exact absurd huz (crownThree_no_between huy hxz huy_eq hxz_eq hu_c hz_c)
      · by_cases hzu_eq : z = u
        · subst hzu_eq
          obtain ⟨hx_c, hy_c⟩ := crownThree_mem_chain hxy hxy_eq
          exact absurd hxy (crownThree_no_between hxz huy hxz_eq huy_eq hx_c hy_c)
        · obtain ⟨hx_c, hy_c⟩ := crownThree_mem_chain hxy hxy_eq
          obtain ⟨hz_c, hu_c⟩ := crownThree_mem_chain hzu hzu_eq
          have hxz_dm := crownThree_chain_lt hxz hxz_eq hx_c hz_c
          have huy_dm := crownThree_chain_lt huy huy_eq hu_c hy_c
          exact ⟨mem_crownThreeNonConTol_iff.mpr (Or.inr (Or.inl ⟨hxz_dm.2, huy_dm.2⟩)),
            mem_crownThreeNonConTol_iff.mpr (Or.inl ⟨hxz_dm.1, huy_dm.1⟩)⟩

/-- `crownThreeNonConTol` is a tolerance on `CrownThreePoset`. -/
theorem crownThreeNonConTol_mem_tol : crownThreeNonConTol ∈ tol CrownThreePoset := by
  have hrefl : isRelRefl crownThreeNonConTol :=
    isRelRefl_def.mpr fun _ ↦ Or.inr (mem_diagRel_iff.mpr rfl)
  have hsymm : isRelSymm crownThreeNonConTol :=
    isRelSymm_union (isRelSymm_union (isRelSymm_blockSq _) (isRelSymm_blockSq _)) isRelSymm_diagRel
  refine mem_tol_iff.mpr (isTolerance_mk hrefl hsymm (posetToleranceConds_mk ?_ ?_ ?_ ?_))
  · intro x y z u w₁ w₂ hxy hzu hw₁ hw₂
    rcases crownThreePoset_isLUB_pair_iff.mp hw₁ with ⟨hxz, rfl⟩ | ⟨hzx, rfl⟩ <;>
      rcases crownThreePoset_isLUB_pair_iff.mp hw₂ with ⟨hyu, rfl⟩ | ⟨huy, rfl⟩
    · exact hzu
    · exact (crownThreeNonConTol_mixed hxz huy hxy hzu).1
    · exact (crownThreeNonConTol_mixed hzx hyu hzu hxy).1
    · exact hxy
  · intro x y z u m₁ m₂ hxy hzu hm₁ hm₂
    rcases crownThreePoset_isGLB_pair_iff.mp hm₁ with ⟨hxz, rfl⟩ | ⟨hzx, rfl⟩ <;>
      rcases crownThreePoset_isGLB_pair_iff.mp hm₂ with ⟨hyu, rfl⟩ | ⟨huy, rfl⟩
    · exact hxy
    · exact (crownThreeNonConTol_mixed hxz huy hxy hzu).2
    · exact (crownThreeNonConTol_mixed hzx hyu hzu hxy).2
    · exact hzu
  · intro _ x y z hxy hyz
    simp only [mem_crownThreeNonConTol_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hxy hyz
    cases y with
    | d0 =>
      refine ⟨.d0, .m0, ?_, le_rfl, ?_, ?_, by decide, ?_, by simp, by simp⟩ <;>
        (revert x z hxy hyz; decide)
    | m0 =>
      refine ⟨.d0, .e0, ?_, by decide, ?_, ?_, by decide, ?_, by simp, by simp⟩ <;>
        (revert x z hxy hyz; decide)
    | e0 =>
      refine ⟨.m0, .e0, ?_, by decide, ?_, ?_, le_rfl, ?_, by simp, by simp⟩ <;>
        (revert x z hxy hyz; decide)
    | d1 =>
      have hx : x = .d1 := by revert x hxy; decide
      have hz : z = .d1 := by revert z hyz; decide
      subst hx hz
      exact ⟨.d1, .d1, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by simp, by simp⟩
    | m1 =>
      have hx : x = .m1 := by revert x hxy; decide
      have hz : z = .m1 := by revert z hyz; decide
      subst hx hz
      exact ⟨.m1, .m1, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by simp, by simp⟩
    | e1 =>
      have hx : x = .e1 := by revert x hxy; decide
      have hz : z = .e1 := by revert z hyz; decide
      subst hx hz
      exact ⟨.e1, .e1, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by simp, by simp⟩
  · intro _ x y hxy
    by_cases heq : x = y
    · subst heq; exact ⟨x, x, by simp, le_rfl, le_rfl, le_rfl, le_rfl, fun _ hvx _ ↦ ⟨hvx, hvx⟩⟩
    · simp only [mem_crownThreeNonConTol_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hxy
      rcases hxy with hdm | hme | hdiag
      · refine ⟨.d0, .m0, by simp, ?_, ?_, ?_, ?_, fun v hvx hvy ↦ ?_⟩
        · revert x y hdm; decide
        · revert x y hdm; decide
        · revert x y hdm; decide
        · revert x y hdm; decide
        · cases x <;> cases y <;> cases v <;> simp_all
      · refine ⟨.m0, .e0, by simp, ?_, ?_, ?_, ?_, fun v hvx hvy ↦ ?_⟩
        · revert x y hme; decide
        · revert x y hme; decide
        · revert x y hme; decide
        · revert x y hme; decide
        · cases x <;> cases y <;> cases v <;> simp_all
      · exact absurd hdiag heq

/-- `crownThreeNonConTol` is not a congruence on `CrownThreePoset`. -/
theorem crownThreeNonConTol_notMem_con : crownThreeNonConTol ∉ con CrownThreePoset := by
  intro hcon
  rw [mem_con_iff, isCongruence_def, isRelTrans_def] at hcon
  have hde : (CrownThreePoset.d0, CrownThreePoset.e0) ∈ crownThreeNonConTol :=
    hcon.2 (by simp : (.d0, .m0) ∈ crownThreeNonConTol)
      (by simp : (.m0, .e0) ∈ crownThreeNonConTol)
  simp at hde

/-- On `CrownThreePoset`, the set of tolerances strictly contains the set of congruences. -/
theorem tol_ne_con_crownThreePoset : tol CrownThreePoset ≠ con CrownThreePoset := fun heq ↦
  crownThreeNonConTol_notMem_con (heq ▸ crownThreeNonConTol_mem_tol)

/-- Existence of a relatively complemented poset whose tolerances do not coincide with its
congruences. -/
theorem exists_isRelativelyComplemented_tol_ne_con :
    ∃ (P : Type) (_ : PartialOrder P), isRelativelyComplemented P ∧ tol P ≠ con P :=
  ⟨CrownThreePoset, inferInstance, isRelativelyComplemented_crownThreePoset,
    tol_ne_con_crownThreePoset⟩

/-! ### Non-Lattice Relatively Complemented Poset (`Fig4Poset`) -/

private def fig4RelComp (x y q : Fig4Poset) : Fig4Poset :=
  match x, y with
  | .zero, .one =>
    match q with
    | .a => .ap | .b => .bp | .c => .cp | .d => .dp
    | .ap => .a | .bp => .b | .cp => .c | .dp => .d
    | _ => .zero
  | .zero, .ap => if q = .b then .c else .b
  | .zero, .bp => if q = .a then .c else .a
  | .zero, .cp => if q = .a then .b else .a
  | .zero, .dp => if q = .a then .b else .a
  | .a, .one => if q = .bp then .cp else .bp
  | .b, .one => if q = .ap then .cp else .ap
  | .c, .one => if q = .ap then .bp else .ap
  | .d, .one => if q = .ap then .bp else .ap
  | _, _ => x

private lemma fig4RelComp_spec (x y q : Fig4Poset)
    (hxq : x ≤ q) (hqy : q ≤ y) (hqx : q ≠ x) (hqy_ne : q ≠ y) :
    fig4RelComp x y q ∈ Set.Icc x y ∧
      (∀ u ∈ Set.Icc x y, q ≤ u → fig4RelComp x y q ≤ u → y ≤ u) ∧
      (∀ l ∈ Set.Icc x y, l ≤ q → l ≤ fig4RelComp x y q → l ≤ x) := by
  have hpair : ((x = .zero ∧ y = .one) ∨ (x = .zero ∧ y = .ap) ∨ (x = .zero ∧ y = .bp)) ∨
      ((x = .zero ∧ y = .cp) ∨ (x = .zero ∧ y = .dp) ∨ (x = .a ∧ y = .one)) ∨
      ((x = .b ∧ y = .one) ∨ (x = .c ∧ y = .one) ∨ (x = .d ∧ y = .one)) := by
    cases x <;> revert y q hxq hqy hqx hqy_ne <;> decide
  rcases hpair with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · simp only [Set.mem_Icc]; revert q hxq hqy hqx hqy_ne; decide
    · rintro u ⟨hxu, huy⟩ hqu hfu; revert q u hxq hqy hqx hqy_ne hxu huy hqu hfu; decide
    · rintro l ⟨hxl, hly⟩ hlq hlf; revert q l hxq hqy hqx hqy_ne hxl hly hlq hlf; decide

/-- `Fig4Poset` is relatively complemented. -/
theorem isRelativelyComplemented_fig4Poset : isRelativelyComplemented Fig4Poset := by
  rw [isRelativelyComplemented_iff]
  rintro x y hxy q ⟨hxq, hqy⟩
  by_cases hqx : q = x
  · subst hqx
    exact ⟨y, ⟨hxy, le_rfl⟩, fun _ _ _ hfu ↦ hfu, fun _ _ hlb _ ↦ hlb⟩
  · by_cases hqy_ne : q = y
    · subst hqy_ne
      exact ⟨x, ⟨le_rfl, hxy⟩, fun _ _ hqu _ ↦ hqu, fun _ _ _ hlf ↦ hlf⟩
    · obtain ⟨hf, hup, hlow⟩ := fig4RelComp_spec x y q hxq hqy hqx hqy_ne
      exact ⟨fig4RelComp x y q, hf, hup, hlow⟩

/-- The atoms `a` and `b` in `Fig4Poset` have no least upper bound, so `Fig4Poset` is not a
lattice. -/
theorem not_exists_lub_fig4Poset_a_b : ¬ ∃ w : Fig4Poset, IsLUB {Fig4Poset.a, .b} w :=
  fun ⟨_, hw⟩ ↦ not_isLUB_pair_of_no_least (by decide) hw

/-! ### Complete Tolerance and Congruence Classification on the Four-Element Crown (`Fig5Poset`) -/

/-- Relation $C_1 = \{a\}^2 \cup \{b\}^2 \cup \{c\}^2 \cup \{d\}^2$ on `Fig5Poset`. -/
def fig5C1 : Set (Fig5Poset × Fig5Poset) :=
  blockSq {.a} ∪ blockSq {.b} ∪ blockSq {.c} ∪ blockSq {.d}

/-- Unfolding equation for `fig5C1`. -/
theorem fig5C1_def : fig5C1 = blockSq {.a} ∪ blockSq {.b} ∪ blockSq {.c} ∪ blockSq {.d} := rfl

@[simp]
theorem mem_fig5C1_iff {x y : Fig5Poset} : (x, y) ∈ fig5C1 ↔ x = y := by
  cases x <;> cases y <;> simp [fig5C1_def]

/-- Relation $C_2 = \{a\}^2 \cup \{c\}^2 \cup \{b, d\}^2$ on `Fig5Poset`. -/
def fig5C2 : Set (Fig5Poset × Fig5Poset) := blockSq {.a} ∪ blockSq {.c} ∪ blockSq {.b, .d}

/-- Unfolding equation for `fig5C2`. -/
theorem fig5C2_def : fig5C2 = blockSq {.a} ∪ blockSq {.c} ∪ blockSq {.b, .d} := rfl

@[simp]
theorem mem_fig5C2_iff {x y : Fig5Poset} :
    (x, y) ∈ fig5C2 ↔
      (x ∈ ({.b, .d} : Set Fig5Poset) ∧ y ∈ ({.b, .d} : Set Fig5Poset)) ∨ x = y := by
  cases x <;> cases y <;> simp [fig5C2_def]

/-- Relation $C_3 = \{a\}^2 \cup \{d\}^2 \cup \{b, c\}^2$ on `Fig5Poset`. -/
def fig5C3 : Set (Fig5Poset × Fig5Poset) := blockSq {.a} ∪ blockSq {.d} ∪ blockSq {.b, .c}

/-- Unfolding equation for `fig5C3`. -/
theorem fig5C3_def : fig5C3 = blockSq {.a} ∪ blockSq {.d} ∪ blockSq {.b, .c} := rfl

@[simp]
theorem mem_fig5C3_iff {x y : Fig5Poset} :
    (x, y) ∈ fig5C3 ↔
      (x ∈ ({.b, .c} : Set Fig5Poset) ∧ y ∈ ({.b, .c} : Set Fig5Poset)) ∨ x = y := by
  cases x <;> cases y <;> simp [fig5C3_def]

/-- Relation $C_4 = \{b\}^2 \cup \{c\}^2 \cup \{a, d\}^2$ on `Fig5Poset`. -/
def fig5C4 : Set (Fig5Poset × Fig5Poset) := blockSq {.b} ∪ blockSq {.c} ∪ blockSq {.a, .d}

/-- Unfolding equation for `fig5C4`. -/
theorem fig5C4_def : fig5C4 = blockSq {.b} ∪ blockSq {.c} ∪ blockSq {.a, .d} := rfl

@[simp]
theorem mem_fig5C4_iff {x y : Fig5Poset} :
    (x, y) ∈ fig5C4 ↔
      (x ∈ ({.a, .d} : Set Fig5Poset) ∧ y ∈ ({.a, .d} : Set Fig5Poset)) ∨ x = y := by
  cases x <;> cases y <;> simp [fig5C4_def]

/-- Relation $C_5 = \{b\}^2 \cup \{d\}^2 \cup \{a, c\}^2$ on `Fig5Poset`. -/
def fig5C5 : Set (Fig5Poset × Fig5Poset) := blockSq {.b} ∪ blockSq {.d} ∪ blockSq {.a, .c}

/-- Unfolding equation for `fig5C5`. -/
theorem fig5C5_def : fig5C5 = blockSq {.b} ∪ blockSq {.d} ∪ blockSq {.a, .c} := rfl

@[simp]
theorem mem_fig5C5_iff {x y : Fig5Poset} :
    (x, y) ∈ fig5C5 ↔
      (x ∈ ({.a, .c} : Set Fig5Poset) ∧ y ∈ ({.a, .c} : Set Fig5Poset)) ∨ x = y := by
  cases x <;> cases y <;> simp [fig5C5_def]

/-- Relation $C_6 = \{a, c\}^2 \cup \{b, d\}^2$ on `Fig5Poset`. -/
def fig5C6 : Set (Fig5Poset × Fig5Poset) := blockSq {.a, .c} ∪ blockSq {.b, .d}

/-- Unfolding equation for `fig5C6`. -/
theorem fig5C6_def : fig5C6 = blockSq {.a, .c} ∪ blockSq {.b, .d} := rfl

@[simp]
theorem mem_fig5C6_iff {x y : Fig5Poset} :
    (x, y) ∈ fig5C6 ↔
      (x ∈ ({.a, .c} : Set Fig5Poset) ∧ y ∈ ({.a, .c} : Set Fig5Poset)) ∨
        (x ∈ ({.b, .d} : Set Fig5Poset) ∧ y ∈ ({.b, .d} : Set Fig5Poset)) := Iff.rfl

/-- Relation $C_7 = \{a, d\}^2 \cup \{b, c\}^2$ on `Fig5Poset`. -/
def fig5C7 : Set (Fig5Poset × Fig5Poset) := blockSq {.a, .d} ∪ blockSq {.b, .c}

/-- Unfolding equation for `fig5C7`. -/
theorem fig5C7_def : fig5C7 = blockSq {.a, .d} ∪ blockSq {.b, .c} := rfl

@[simp]
theorem mem_fig5C7_iff {x y : Fig5Poset} :
    (x, y) ∈ fig5C7 ↔
      (x ∈ ({.a, .d} : Set Fig5Poset) ∧ y ∈ ({.a, .d} : Set Fig5Poset)) ∨
        (x ∈ ({.b, .c} : Set Fig5Poset) ∧ y ∈ ({.b, .c} : Set Fig5Poset)) := Iff.rfl

/-- Universal relation $C_8 = \{a, b, c, d\}^2$ on `Fig5Poset`. -/
def fig5C8 : Set (Fig5Poset × Fig5Poset) := blockSq {.a, .b, .c, .d}

/-- Unfolding equation for `fig5C8`. -/
theorem fig5C8_def : fig5C8 = blockSq {.a, .b, .c, .d} := rfl

@[simp]
theorem mem_fig5C8_iff {x y : Fig5Poset} : (x, y) ∈ fig5C8 := by
  cases x <;> cases y <;> simp [fig5C8_def]

/-- `Fig5Poset` is relatively complemented. -/
theorem isRelativelyComplemented_fig5Poset : isRelativelyComplemented Fig5Poset := by
  rw [isRelativelyComplemented_iff]
  rintro x y hxy q ⟨hxq, hqy⟩
  have hcases : q = x ∨ q = y := by revert x y q hxq hqy; decide
  rcases hcases with rfl | rfl
  · exact ⟨y, ⟨hxy, le_rfl⟩, fun _ _ _ hfu ↦ hfu, fun _ _ hlb _ ↦ hlb⟩
  · exact ⟨x, ⟨le_rfl, hxy⟩, fun _ _ hqu _ ↦ hqu, fun _ _ _ hlf ↦ hlf⟩

private lemma fig5_no_lb {z : Fig5Poset} (hza : z ≤ .a) (hzb : z ≤ .b) : False := by
  revert z hza hzb; decide

private lemma fig5_no_ub {v : Fig5Poset} (hcv : .c ≤ v) (hdv : .d ≤ v) : False := by
  revert v hcv hdv; decide

/-- The underlying carrier of `Fig5Poset` is not bi-directed. -/
theorem not_isBiDirected_fig5Poset : ¬ isBiDirected (Set.univ : Set Fig5Poset) := by
  rw [isBiDirected_def]
  intro h
  obtain ⟨z, _, hza, hzb⟩ := (h (Set.mem_univ Fig5Poset.a) (Set.mem_univ Fig5Poset.b)).1
  exact fig5_no_lb hza hzb

private lemma isCongruence_pair_fig5 {p q : Fig5Poset} (hpq : p ≤ q) :
    isCongruence (blockSq {p, q} ∪ diagRel Fig5Poset) := by
  let T := blockSq {p, q} ∪ diagRel Fig5Poset
  have hrefl_pt : ∀ x : Fig5Poset, (x, x) ∈ T := fun _ ↦ Or.inr (mem_diagRel_iff.mpr rfl)
  have hrefl : isRelRefl T := isRelRefl_def.mpr hrefl_pt
  have hsymm : isRelSymm T := isRelSymm_union (isRelSymm_blockSq _) isRelSymm_diagRel
  have htrans : isRelTrans T := isRelTrans_def.mpr fun _ _ _ hxy hyz ↦
    hxy.elim (fun ⟨hx, hy⟩ ↦ hyz.elim (fun ⟨_, hz⟩ ↦ Or.inl ⟨hx, hz⟩)
      fun heq ↦ Or.inl ⟨hx, mem_diagRel_iff.mp heq ▸ hy⟩)
      fun heq ↦ mem_diagRel_iff.mp heq ▸ hyz
  have hmixed : ∀ ⦃x y z u : Fig5Poset⦄, x ≤ z → u ≤ y → (x, y) ∈ T → (z, u) ∈ T →
      (z, y) ∈ T ∧ (x, u) ∈ T := by
    intro x y z u hxz huy hxy hzu
    simp only [T, Set.mem_union, mem_blockSq_iff, mem_diagRel_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hxy hzu ⊢
    cases p <;> cases q <;> cases x <;> revert y z u hpq hxz huy hxy hzu <;> decide
  refine isCongruence_def.mpr ⟨isTolerance_mk hrefl hsymm (posetToleranceConds_mk ?_ ?_ ?_ ?_),
    htrans⟩
  · intro x y z u w₁ w₂ hxy hzu hw₁ hw₂
    rcases fig5Poset_isLUB_pair_iff.mp hw₁ with ⟨hxz, rfl⟩ | ⟨hzx, rfl⟩ <;>
      rcases fig5Poset_isLUB_pair_iff.mp hw₂ with ⟨hyu, rfl⟩ | ⟨huy, rfl⟩
    · exact hzu
    · exact (hmixed hxz huy hxy hzu).1
    · exact (hmixed hzx hyu hzu hxy).1
    · exact hxy
  · intro x y z u m₁ m₂ hxy hzu hm₁ hm₂
    rcases fig5Poset_isGLB_pair_iff.mp hm₁ with ⟨hxz, rfl⟩ | ⟨hzx, rfl⟩ <;>
      rcases fig5Poset_isGLB_pair_iff.mp hm₂ with ⟨hyu, rfl⟩ | ⟨huy, rfl⟩
    · exact hxy
    · exact (hmixed hxz huy hxy hzu).2
    · exact (hmixed hzx hyu hzu hxy).2
    · exact hzu
  · intro _ x y z hxy hyz
    by_cases hy : y ∈ ({p, q} : Set Fig5Poset)
    · have hx : x ∈ ({p, q} : Set Fig5Poset) :=
        hxy.elim And.left fun h ↦ (mem_diagRel_iff.mp h).symm ▸ hy
      have hz : z ∈ ({p, q} : Set Fig5Poset) :=
        hyz.elim And.right fun h ↦ mem_diagRel_iff.mp h ▸ hy
      refine ⟨p, q, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨Or.inl rfl, hy⟩, Or.inl ⟨hy, Or.inr rfl⟩⟩
      all_goals
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          first | exact le_rfl | exact hpq
    · have hxy_eq : x = y := mem_diagRel_iff.mp (hxy.resolve_left fun h ↦ hy h.2)
      have hyz_eq : y = z := mem_diagRel_iff.mp (hyz.resolve_left fun h ↦ hy h.1)
      subst hxy_eq hyz_eq
      exact ⟨x, x, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, hrefl_pt x, hrefl_pt x⟩
  · intro _ x y hxy
    rcases hxy with ⟨hx, hy⟩ | hxy_eq
    · refine ⟨p, q, Or.inl ⟨Or.inl rfl, Or.inr rfl⟩, ?_, ?_, ?_, ?_, fun v hvx _ ↦ ?_⟩
      · rcases hx with rfl | rfl <;> [exact le_rfl; exact hpq]
      · rcases hy with rfl | rfl <;> [exact le_rfl; exact hpq]
      · rcases hx with rfl | rfl <;> [exact hpq; exact le_rfl]
      · rcases hy with rfl | rfl <;> [exact hpq; exact le_rfl]
      · have hv : v ∈ ({p, q} : Set Fig5Poset) :=
          hvx.elim And.left fun h ↦ (mem_diagRel_iff.mp h).symm ▸ hx
        exact ⟨Or.inl ⟨hv, Or.inl rfl⟩, Or.inl ⟨hv, Or.inr rfl⟩⟩
    · rw [mem_diagRel_iff] at hxy_eq
      subst hxy_eq
      exact ⟨x, x, hrefl_pt x, le_rfl, le_rfl, le_rfl, le_rfl, fun _ hvx _ ↦ ⟨hvx, hvx⟩⟩

/-- `fig5C1` is a congruence on `Fig5Poset`. -/
theorem fig5C1_mem_con : fig5C1 ∈ con Fig5Poset :=
  (by ext ⟨x, y⟩; simp : fig5C1 = diagRel Fig5Poset) ▸ diagRel_mem_con

/-- `fig5C2` is a congruence on `Fig5Poset`. -/
theorem fig5C2_mem_con : fig5C2 ∈ con Fig5Poset :=
  mem_con_iff.mpr ((by ext ⟨x, y⟩; simp : fig5C2 = blockSq {.b, .d} ∪ diagRel Fig5Poset) ▸
    isCongruence_pair_fig5 (by decide))

/-- `fig5C3` is a congruence on `Fig5Poset`. -/
theorem fig5C3_mem_con : fig5C3 ∈ con Fig5Poset :=
  mem_con_iff.mpr ((by ext ⟨x, y⟩; simp : fig5C3 = blockSq {.b, .c} ∪ diagRel Fig5Poset) ▸
    isCongruence_pair_fig5 (by decide))

/-- `fig5C4` is a congruence on `Fig5Poset`. -/
theorem fig5C4_mem_con : fig5C4 ∈ con Fig5Poset :=
  mem_con_iff.mpr ((by ext ⟨x, y⟩; simp : fig5C4 = blockSq {.a, .d} ∪ diagRel Fig5Poset) ▸
    isCongruence_pair_fig5 (by decide))

/-- `fig5C5` is a congruence on `Fig5Poset`. -/
theorem fig5C5_mem_con : fig5C5 ∈ con Fig5Poset :=
  mem_con_iff.mpr ((by ext ⟨x, y⟩; simp : fig5C5 = blockSq {.a, .c} ∪ diagRel Fig5Poset) ▸
    isCongruence_pair_fig5 (by decide))

/-- `fig5C8` is a congruence on `Fig5Poset`. -/
theorem fig5C8_mem_con : fig5C8 ∈ con Fig5Poset :=
  (by ext ⟨x, y⟩; simp : fig5C8 = Set.univ) ▸ univ_mem_con

/-- `fig5C6` is not a tolerance on `Fig5Poset`. -/
theorem fig5C6_notMem_tol : fig5C6 ∉ tol Fig5Poset := fun htol ↦ by
  have hdc : (Fig5Poset.d, Fig5Poset.c) ∈ fig5C6 :=
    isTolerance_lub (mem_tol_iff.mp htol) (by simp : (.a, .c) ∈ fig5C6)
      (by simp : (.d, .b) ∈ fig5C6)
      (fig5Poset_isLUB_pair_iff.mpr (Or.inl ⟨by decide, rfl⟩))
      (fig5Poset_isLUB_pair_iff.mpr (Or.inr ⟨by decide, rfl⟩))
  simp at hdc

/-- `fig5C6` is not a congruence on `Fig5Poset`. -/
theorem fig5C6_notMem_con : fig5C6 ∉ con Fig5Poset :=
  fun hcon ↦ fig5C6_notMem_tol (mem_tol_of_mem_con hcon)

/-- `fig5C7` is not a tolerance on `Fig5Poset`. -/
theorem fig5C7_notMem_tol : fig5C7 ∉ tol Fig5Poset := fun htol ↦ by
  have hcd : (Fig5Poset.c, Fig5Poset.d) ∈ fig5C7 :=
    isTolerance_lub (mem_tol_iff.mp htol) (by simp : (.a, .d) ∈ fig5C7)
      (by simp : (.c, .b) ∈ fig5C7)
      (fig5Poset_isLUB_pair_iff.mpr (Or.inl ⟨by decide, rfl⟩))
      (fig5Poset_isLUB_pair_iff.mpr (Or.inr ⟨by decide, rfl⟩))
  simp at hcd

/-- `fig5C7` is not a congruence on `Fig5Poset`. -/
theorem fig5C7_notMem_con : fig5C7 ∉ con Fig5Poset :=
  fun hcon ↦ fig5C7_notMem_tol (mem_tol_of_mem_con hcon)

private lemma fig5_tol_subset_six {T : Set (Fig5Poset × Fig5Poset)} (hT : T ∈ tol Fig5Poset) :
    T ∈ ({fig5C1, fig5C2, fig5C3, fig5C4, fig5C5, fig5C8} : Set (Set (Fig5Poset × Fig5Poset))) := by
  by_cases huniv : T = Set.univ
  · have heq : fig5C8 = Set.univ := by ext ⟨x, y⟩; simp
    simp [huniv, heq]
  · have hTol : isTolerance T := mem_tol_iff.mp hT
    have hrefl := isRelRefl_def.mp (isTolerance_refl hTol)
    have hsymm := isRelSymm_def.mp (isTolerance_symm hTol)
    have h_not_ab : (Fig5Poset.a, Fig5Poset.b) ∉ T := fun hab ↦ by
      obtain ⟨z, _, _, hza, hzb, _⟩ := isTolerance_four hTol huniv hab
      exact fig5_no_lb hza hzb
    have h_not_cd : (Fig5Poset.c, Fig5Poset.d) ∉ T := fun hcd ↦ by
      obtain ⟨_, u, _, _, _, hcu, hdu, _⟩ := isTolerance_four hTol huniv hcd
      exact fig5_no_ub hcu hdu
    have h_not_ac_ad : ¬ ((.a, .c) ∈ T ∧ (.a, .d) ∈ T) := fun ⟨hac, had⟩ ↦ by
      obtain ⟨_, v, _, _, _, hcv, _, hdv, _⟩ := isTolerance_three hTol huniv (hsymm hac) had
      exact fig5_no_ub hcv hdv
    have h_not_bc_bd : ¬ ((.b, .c) ∈ T ∧ (.b, .d) ∈ T) := fun ⟨hbc, hbd⟩ ↦ by
      obtain ⟨_, v, _, _, _, hcv, _, hdv, _⟩ := isTolerance_three hTol huniv (hsymm hbc) hbd
      exact fig5_no_ub hcv hdv
    have h_not_ac_bc : ¬ ((.a, .c) ∈ T ∧ (.b, .c) ∈ T) := fun ⟨hac, hbc⟩ ↦ by
      obtain ⟨u, _, hua, _, hub, _⟩ := isTolerance_three hTol huniv hac (hsymm hbc)
      exact fig5_no_lb hua hub
    have h_not_ad_bd : ¬ ((.a, .d) ∈ T ∧ (.b, .d) ∈ T) := fun ⟨had, hbd⟩ ↦ by
      obtain ⟨u, _, hua, _, hub, _⟩ := isTolerance_three hTol huniv had (hsymm hbd)
      exact fig5_no_lb hua hub
    have h_not_ac_bd : ¬ ((.a, .c) ∈ T ∧ (.b, .d) ∈ T) := fun ⟨hac, hbd⟩ ↦
      h_not_cd (hsymm (isTolerance_lub hTol hac (hsymm hbd)
        (fig5Poset_isLUB_pair_iff.mpr (Or.inl ⟨by decide, rfl⟩))
        (fig5Poset_isLUB_pair_iff.mpr (Or.inr ⟨by decide, rfl⟩))))
    have h_not_ad_bc : ¬ ((.a, .d) ∈ T ∧ (.b, .c) ∈ T) := fun ⟨had, hbc⟩ ↦
      h_not_cd (isTolerance_lub hTol had (hsymm hbc)
        (fig5Poset_isLUB_pair_iff.mpr (Or.inl ⟨by decide, rfl⟩))
        (fig5Poset_isLUB_pair_iff.mpr (Or.inr ⟨by decide, rfl⟩)))
    have hba : (Fig5Poset.b, Fig5Poset.a) ∉ T := fun h ↦ h_not_ab (hsymm h)
    have hdc : (Fig5Poset.d, Fig5Poset.c) ∉ T := fun h ↦ h_not_cd (hsymm h)
    have hca : (Fig5Poset.c, .a) ∈ T ↔ (.a, .c) ∈ T := ⟨fun h ↦ hsymm h, fun h ↦ hsymm h⟩
    have hda : (Fig5Poset.d, .a) ∈ T ↔ (.a, .d) ∈ T := ⟨fun h ↦ hsymm h, fun h ↦ hsymm h⟩
    have hcb : (Fig5Poset.c, .b) ∈ T ↔ (.b, .c) ∈ T := ⟨fun h ↦ hsymm h, fun h ↦ hsymm h⟩
    have hdb : (Fig5Poset.d, .b) ∈ T ↔ (.b, .d) ∈ T := ⟨fun h ↦ hsymm h, fun h ↦ hsymm h⟩
    by_cases hbd : (.b, .d) ∈ T
    · refine Or.inr (Or.inl (Set.ext fun ⟨x, y⟩ ↦ ?_))
      have h1 : (.b, .c) ∉ T := fun h ↦ h_not_bc_bd ⟨h, hbd⟩
      have h2 : (.a, .d) ∉ T := fun h ↦ h_not_ad_bd ⟨h, hbd⟩
      have h3 : (.a, .c) ∉ T := fun h ↦ h_not_ac_bd ⟨h, hbd⟩
      cases x <;> cases y <;> simp [hrefl, h_not_ab, h_not_cd, hba, hdc, hca, hda, hcb, hdb,
        hbd, h1, h2, h3]
    · by_cases hbc : (.b, .c) ∈ T
      · refine Or.inr (Or.inr (Or.inl (Set.ext fun ⟨x, y⟩ ↦ ?_)))
        have h2 : (.a, .d) ∉ T := fun h ↦ h_not_ad_bc ⟨h, hbc⟩
        have h3 : (.a, .c) ∉ T := fun h ↦ h_not_ac_bc ⟨h, hbc⟩
        cases x <;> cases y <;> simp [hrefl, h_not_ab, h_not_cd, hba, hdc, hca, hda, hcb, hdb,
          hbd, hbc, h2, h3]
      · by_cases had : (.a, .d) ∈ T
        · refine Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun ⟨x, y⟩ ↦ ?_))))
          have h3 : (.a, .c) ∉ T := fun h ↦ h_not_ac_ad ⟨h, had⟩
          cases x <;> cases y <;> simp [hrefl, h_not_ab, h_not_cd, hba, hdc, hca, hda, hcb, hdb,
            hbd, hbc, had, h3]
        · by_cases hac : (.a, .c) ∈ T
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun ⟨x, y⟩ ↦ ?_)))))
            cases x <;> cases y <;> simp [hrefl, h_not_ab, h_not_cd, hba, hdc, hca, hda, hcb,
              hdb, hbd, hbc, had, hac]
          · refine Or.inl (Set.ext fun ⟨x, y⟩ ↦ ?_)
            cases x <;> cases y <;> simp [hrefl, h_not_ab, h_not_cd, hba, hdc, hca, hda, hcb,
              hdb, hbd, hbc, had, hac]

/-- Exact classification of all six tolerances on `Fig5Poset`. -/
theorem tol_fig5Poset_eq :
    tol Fig5Poset = {fig5C1, fig5C2, fig5C3, fig5C4, fig5C5, fig5C8} := by
  refine Set.Subset.antisymm (fun _ hT ↦ fig5_tol_subset_six hT) ?_
  rintro T (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [mem_tol_of_mem_con fig5C1_mem_con, mem_tol_of_mem_con fig5C2_mem_con,
    mem_tol_of_mem_con fig5C3_mem_con, mem_tol_of_mem_con fig5C4_mem_con,
    mem_tol_of_mem_con fig5C5_mem_con, mem_tol_of_mem_con fig5C8_mem_con]

/-- Exact classification of all six congruences on `Fig5Poset`. -/
theorem con_fig5Poset_eq :
    con Fig5Poset = {fig5C1, fig5C2, fig5C3, fig5C4, fig5C5, fig5C8} := by
  refine Set.Subset.antisymm (fun _ hT ↦ fig5_tol_subset_six (con_subset_tol hT)) ?_
  rintro T (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [fig5C1_mem_con, fig5C2_mem_con, fig5C3_mem_con, fig5C4_mem_con, fig5C5_mem_con,
    fig5C8_mem_con]

/-- On `Fig5Poset`, the congruences and tolerances coincide. -/
theorem con_eq_tol_fig5Poset : con Fig5Poset = tol Fig5Poset := by
  rw [con_fig5Poset_eq, tol_fig5Poset_eq]

end Papers.arxiv_2112_05580
