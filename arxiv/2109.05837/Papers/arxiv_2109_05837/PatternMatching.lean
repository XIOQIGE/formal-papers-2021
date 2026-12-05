module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostia Chardonnet, Louis Lemonnier, Benoît
   Valiron, "Categorical Semantics of Reversible Pattern-Matching", arXiv:2109.05837,
   https://arxiv.org/abs/2109.05837, DOI: https://doi.org/10.4204/EPTCS.351.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05837.InverseCategory

/-!
# Pattern-Matching Categories and Consistency (`arXiv:2109.05837`, Section 4.1)

This module formalizes strong, linear, and weak non-decomposability (`def:snd`, `def:lnd`,
`def:wnd`), pattern-matching categories (`def:match`), consistency (`def:consis`), and all
correspondence and consistency theorems (`th:thecorresp`, `th:wconsis`, `th:sconsis`, `th:lc`)
from Section 4.1 of Chardonnet, Lemonnier, and Valiron
(`arXiv:2109.05837`).

## Main definitions

- `IsStronglyNonDecomposableLiteral`: literal reading of `def:snd` (without `f ≠ g`),
  proved equivalent to `h = zeroHom A B` in `isStronglyNonDecomposableLiteral_iff_eq_zero`.
- `IsStronglyNonDecomposable`: repaired `def:snd` requiring `f ≠ g`, proved equivalent to
  the paper's characterization `∀ f, ResLE f h → f = 0 ∨ f = h` (`main.tex:1398-1400`).
- `IsLinearlyNonDecomposable` (`def:lnd`), `IsWeaklyNonDecomposable` (`def:wnd`).
- `IsWeaklyPatternMatching`, `IsLinearlyPatternMatching`, `IsStronglyPatternMatching`
  (`def:match`).
- `IsWeaklyConsistent`, `IsLinearlyConsistent`, `IsStronglyConsistent` (`def:consis`).

## Main results

- `isStronglyNonDecomposableLiteral_iff_eq_zero`: collapse of literal `def:snd` to `0`.
- `isStronglyNonDecomposable_iff_le_eq_zero_or_eq`: equivalence of repaired `def:snd` with
  having no strictly smaller morphism other than `0`.
- `snd_implies_lnd`, `lnd_implies_wnd`: Section 4.1 Remark (`snd ⇒ lnd ⇒ wnd`).
- `weaklyPatternMatching_of_consistent`, `linearlyPatternMatching_of_consistent`,
  `stronglyPatternMatching_of_consistent` (`th:thecorresp`).
- `weaklyConsistent_of_patternMatching` (`th:wconsis`).
- `joinInverseCategory_stronglyConsistent` (`th:sconsis`).
- `joinInverseCategory_linearlyConsistent` (`th:lc`).
- `total_preserves_wnd`, `total_preserves_lnd`, `total_preserves_snd`: order-isomorphism
  transfer of non-decomposability along any total morphism out of `A`.
- `patternMatching_finJoin`: pattern-matching selection over finite joins.
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory

universe u v

section NonDecomp

variable {C : Type u} [Category.{v} C]
variable [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]

/-! ### Non-decomposability (`def:snd`, `def:lnd`, `def:wnd`) -/

/-- Literal reading of Definition `def:snd` (`main.tex:1375-1379`): if `h = f ∨ g`, then
`f = 0` or `g = 0`. Since `h = h ∨ h`, this condition holds if and only if `h = 0`
(see `isStronglyNonDecomposableLiteral_iff_eq_zero`). -/
def IsStronglyNonDecomposableLiteral {A B : C} (h : A ⟶ B) : Prop :=
  ∀ (f g : A ⟶ B) (hfg : InvCompat f g), h = binJoin f g hfg →
    f = zeroHom A B ∨ g = zeroHom A B

/-- Collapse of the literal reading of `def:snd`: because `h = h ∨ h`, literal `snd` holds
for a morphism `h` if and only if `h = 0`. -/
theorem isStronglyNonDecomposableLiteral_iff_eq_zero {A B : C} (h : A ⟶ B) :
    IsStronglyNonDecomposableLiteral h ↔ h = zeroHom A B := by
  constructor
  · intro hsnd
    rcases hsnd h h (invCompat_refl h) (binJoin_self h).symm with h0 | h0 <;> exact h0
  · rintro rfl f g hfg heq
    have hf : ResLE f (zeroHom A B) := by
      rw [heq]
      exact le_binJoin_left hfg
    exact Or.inl (eq_zeroHom_of_le hf)

/-- Strongly non-decomposable morphism (`def:snd`, repaired with `f ≠ g` to match
`main.tex:1398-1400`): whenever `h = f ∨ g` with `f ≠ g`, either `f = 0` or `g = 0`. -/
def IsStronglyNonDecomposable {A B : C} (h : A ⟶ B) : Prop :=
  ∀ (f g : A ⟶ B) (hfg : InvCompat f g), f ≠ g → h = binJoin f g hfg →
    f = zeroHom A B ∨ g = zeroHom A B

/-- Equivalence of `IsStronglyNonDecomposable` with the paper's prose characterization
(`main.tex:1398-1400`): a strongly non-decomposable morphism has no morphism strictly less
than itself except `0`. -/
theorem isStronglyNonDecomposable_iff_le_eq_zero_or_eq {A B : C} (h : A ⟶ B) :
    IsStronglyNonDecomposable h ↔ ∀ f : A ⟶ B, ResLE f h → f = zeroHom A B ∨ f = h := by
  constructor
  · intro hsnd f hf
    by_cases hfh : f = h
    · exact Or.inr hfh
    · have hcompat : InvCompat f h := invCompat_of_has_upper_bound hf (resLE_refl h)
      have hjoin : h = binJoin f h hcompat := (binJoin_eq_right_of_le hcompat hf).symm
      rcases hsnd f h hcompat hfh hjoin with hf0 | hh0
      · exact Or.inl hf0
      · rw [hh0] at hf
        exact Or.inl (eq_zeroHom_of_le hf)
  · intro hatom f g hfg hne heq
    have hf : ResLE f h := by rw [heq]; exact le_binJoin_left hfg
    have hg : ResLE g h := by rw [heq]; exact le_binJoin_right hfg
    rcases hatom f hf with rfl | rfl
    · exact Or.inl rfl
    · rcases hatom g hg with rfl | rfl
      · exact Or.inr rfl
      · exact False.elim (hne rfl)

/-- Linearly non-decomposable morphism (`def:lnd`, `main.tex:1381-1385`): any two morphisms
below `h` are comparable under `ResLE`. -/
def IsLinearlyNonDecomposable {A B : C} (h : A ⟶ B) : Prop :=
  ∀ f g : A ⟶ B, ResLE f h → ResLE g h → ResLE f g ∨ ResLE g f

omit [InverseCategory C] [JoinInverseCategory C] in
/-- Characterization of `IsLinearlyNonDecomposable`. -/
theorem isLinearlyNonDecomposable_iff {A B : C} (h : A ⟶ B) :
    IsLinearlyNonDecomposable h ↔
      ∀ f g : A ⟶ B, ResLE f h → ResLE g h → ResLE f g ∨ ResLE g f := Iff.rfl

/-- Weakly non-decomposable morphism (`def:wnd`, `main.tex:1387-1391`): whenever `h = f ∨ g`,
either `f ≤ g` or `g ≤ f`. -/
def IsWeaklyNonDecomposable {A B : C} (h : A ⟶ B) : Prop :=
  ∀ (f g : A ⟶ B) (hfg : InvCompat f g), h = binJoin f g hfg → ResLE f g ∨ ResLE g f

/-- Characterization of `IsWeaklyNonDecomposable`. -/
theorem isWeaklyNonDecomposable_iff {A B : C} (h : A ⟶ B) :
    IsWeaklyNonDecomposable h ↔
      ∀ (f g : A ⟶ B) (hfg : InvCompat f g), h = binJoin f g hfg → ResLE f g ∨ ResLE g f :=
  Iff.rfl

/-- Section 4.1 Remark (`main.tex:1393-1396`): `snd ⇒ lnd`. -/
theorem snd_implies_lnd {A B : C} {h : A ⟶ B} (hs : IsStronglyNonDecomposable h) :
    IsLinearlyNonDecomposable h := by
  rw [isStronglyNonDecomposable_iff_le_eq_zero_or_eq] at hs
  intro f g hf hg
  rcases hs f hf with rfl | rfl
  · exact Or.inl (zeroHom_le g)
  · exact Or.inr hg

/-- Section 4.1 Remark (`main.tex:1393-1396`): `lnd ⇒ wnd`. -/
theorem lnd_implies_wnd {A B : C} {h : A ⟶ B} (hl : IsLinearlyNonDecomposable h) :
    IsWeaklyNonDecomposable h := by
  intro f g hfg heq
  refine hl f g ?_ ?_
  · rw [heq]; exact le_binJoin_left hfg
  · rw [heq]; exact le_binJoin_right hfg

/-- If `h : A ⟶ B` is weakly non-decomposable, then its restriction `res h : A ⟶ A` is also
weakly non-decomposable. -/
theorem res_wnd_of_wnd {A B : C} {h : A ⟶ B} (hw : IsWeaklyNonDecomposable h) :
    IsWeaklyNonDecomposable (res h) := by
  intro s t hst heq
  have hsle : ResLE s (res h) := by rw [heq]; exact le_binJoin_left hst
  have htle : ResLE t (res h) := by rw [heq]; exact le_binJoin_right hst
  have hsres : s = res s := eq_res_of_le_res hsle
  have htres : t = res t := eq_res_of_le_res htle
  have hjoin : h = binJoin (s ≫ h) (t ≫ h) (invCompat_comp_right h hst) := by
    calc h = res h ≫ h := (res_comp_self h).symm
      _ = binJoin s t hst ≫ h := by rw [heq]
      _ = binJoin (s ≫ h) (t ≫ h) (invCompat_comp_right h hst) := binJoin_comp hst h
  rcases hw (s ≫ h) (t ≫ h) (invCompat_comp_right h hst) hjoin with hle | hle
  · left
    have hcomp := resLE_comp_right hle (pinv h)
    simp only [Category.assoc, comp_pinv] at hcomp
    have hsh : s ≫ res h = s := by
      have hs' := (resLE_iff s (res h)).mp hsle
      rwa [← hsres] at hs'
    have hth : t ≫ res h = t := by
      have ht' := (resLE_iff t (res h)).mp htle
      rwa [← htres] at ht'
    rwa [hsh, hth] at hcomp
  · right
    have hcomp := resLE_comp_right hle (pinv h)
    simp only [Category.assoc, comp_pinv] at hcomp
    have hsh : s ≫ res h = s := by
      have hs' := (resLE_iff s (res h)).mp hsle
      rwa [← hsres] at hs'
    have hth : t ≫ res h = t := by
      have ht' := (resLE_iff t (res h)).mp htle
      rwa [← htres] at ht'
    rwa [hsh, hth] at hcomp

end NonDecomp

/-! ### Pattern-matching categories and consistency (`def:match`, `def:consis`) -/

/-- A weakly pattern-matching category (`def:match`, `main.tex:1447-1456`, with inverse
compatibility `f ≍ g` so `f ∨ g` exists). -/
def IsWeaklyPatternMatching (C : Type u) [Category.{v} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C] : Prop :=
  ∀ {A B D : C} (f g : A ⟶ B) (hfg : InvCompat f g) (h : D ⟶ A),
    IsWeaklyNonDecomposable h →
    h ≫ binJoin f g hfg = h ≫ f ∨ h ≫ binJoin f g hfg = h ≫ g

/-- A linearly pattern-matching category (`def:match`, `main.tex:1447-1456`). -/
def IsLinearlyPatternMatching (C : Type u) [Category.{v} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C] : Prop :=
  ∀ {A B D : C} (f g : A ⟶ B) (hfg : InvCompat f g) (h : D ⟶ A),
    IsLinearlyNonDecomposable h →
    h ≫ binJoin f g hfg = h ≫ f ∨ h ≫ binJoin f g hfg = h ≫ g

/-- A strongly pattern-matching category (`def:match`, `main.tex:1447-1456`). -/
def IsStronglyPatternMatching (C : Type u) [Category.{v} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C] : Prop :=
  ∀ {A B D : C} (f g : A ⟶ B) (hfg : InvCompat f g) (h : D ⟶ A),
    IsStronglyNonDecomposable h →
    h ≫ binJoin f g hfg = h ≫ f ∨ h ≫ binJoin f g hfg = h ≫ g

/-- A weakly consistent join inverse category (`def:consis`, `main.tex:1463-1470`):
postcomposition preserves weak non-decomposability (`h wnd ⇒ f ∘ h wnd`, i.e., `h ≫ f wnd`). -/
def IsWeaklyConsistent (C : Type u) [Category.{v} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C] : Prop :=
  ∀ {A B D : C} (h : A ⟶ B) (f : B ⟶ D),
    IsWeaklyNonDecomposable h → IsWeaklyNonDecomposable (h ≫ f)

/-- A linearly consistent restriction category (`def:consis`, `main.tex:1463-1470`). -/
def IsLinearlyConsistent (C : Type u) [Category.{v} C] [RestrictionCategory C] : Prop :=
  ∀ {A B D : C} (h : A ⟶ B) (f : B ⟶ D),
    IsLinearlyNonDecomposable h → IsLinearlyNonDecomposable (h ≫ f)

/-- A strongly consistent join inverse category (`def:consis`, `main.tex:1463-1470`). -/
def IsStronglyConsistent (C : Type u) [Category.{v} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C] : Prop :=
  ∀ {A B D : C} (h : A ⟶ B) (f : B ⟶ D),
    IsStronglyNonDecomposable h → IsStronglyNonDecomposable (h ≫ f)

section PatternMatching

variable {C : Type u} [Category.{v} C]
variable [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]

/-- Characterization of `IsWeaklyPatternMatching`. -/
theorem isWeaklyPatternMatching_iff :
    IsWeaklyPatternMatching C ↔
      ∀ {A B D : C} (f g : A ⟶ B) (hfg : InvCompat f g) (h : D ⟶ A),
        IsWeaklyNonDecomposable h →
        h ≫ binJoin f g hfg = h ≫ f ∨ h ≫ binJoin f g hfg = h ≫ g := Iff.rfl

/-- Characterization of `IsWeaklyConsistent`. -/
theorem isWeaklyConsistent_iff :
    IsWeaklyConsistent C ↔
      ∀ {A B D : C} (h : A ⟶ B) (f : B ⟶ D),
        IsWeaklyNonDecomposable h → IsWeaklyNonDecomposable (h ≫ f) := Iff.rfl

/-! ### Correspondence and Consistency (`th:thecorresp`, `th:wconsis`, `th:sconsis`, `th:lc`) -/

private theorem patternMatching_of_wnd_comp {A B D : C}
    (f g : A ⟶ B) (hfg : InvCompat f g) (h : D ⟶ A)
    (hw : IsWeaklyNonDecomposable (h ≫ binJoin f g hfg)) :
    h ≫ binJoin f g hfg = h ≫ f ∨ h ≫ binJoin f g hfg = h ≫ g := by
  have heq : h ≫ binJoin f g hfg = binJoin (h ≫ f) (h ≫ g) (invCompat_comp_left h hfg) :=
    comp_binJoin h hfg
  rcases hw (h ≫ f) (h ≫ g) (invCompat_comp_left h hfg) heq with hle | hle
  · exact Or.inr (heq.trans (binJoin_eq_right_of_le _ hle))
  · exact Or.inl (heq.trans (binJoin_eq_left_of_le _ hle))

/-- Theorem `th:thecorresp` (weak case, `main.tex:1472-1475`): a weakly consistent join
inverse category is weakly pattern-matching. -/
theorem weaklyPatternMatching_of_consistent (hc : IsWeaklyConsistent C) :
    IsWeaklyPatternMatching C :=
  fun f g hfg h hw ↦ patternMatching_of_wnd_comp f g hfg h (hc h (binJoin f g hfg) hw)

/-- Theorem `th:thecorresp` (linear case, `main.tex:1472-1475`): a linearly consistent join
inverse category is linearly pattern-matching. -/
theorem linearlyPatternMatching_of_consistent (hc : IsLinearlyConsistent C) :
    IsLinearlyPatternMatching C :=
  fun f g hfg h hl ↦
    patternMatching_of_wnd_comp f g hfg h (lnd_implies_wnd (hc h (binJoin f g hfg) hl))

/-- Theorem `th:thecorresp` (strong case, `main.tex:1472-1475`): a strongly consistent join
inverse category is strongly pattern-matching. -/
theorem stronglyPatternMatching_of_consistent (hc : IsStronglyConsistent C) :
    IsStronglyPatternMatching C :=
  fun f g hfg h hs ↦
    patternMatching_of_wnd_comp f g hfg h
      (lnd_implies_wnd (snd_implies_lnd (hc h (binJoin f g hfg) hs)))

/-- Theorem `th:wconsis` (`main.tex:1482-1484`): a weakly pattern-matching category is weakly
consistent. -/
theorem weaklyConsistent_of_patternMatching (hpm : IsWeaklyPatternMatching C) :
    IsWeaklyConsistent C := by
  intro A B D h f hw g₁ g₂ h₁₂ heq
  have hres_wnd : IsWeaklyNonDecomposable (res h) := res_wnd_of_wnd hw
  have hcomp_eq : h ≫ f = res h ≫ binJoin g₁ g₂ h₁₂ := by
    rw [← heq, ← Category.assoc, res_comp_self]
  rcases hpm g₁ g₂ h₁₂ (res h) hres_wnd with hleft | hright
  · right
    have h₁ : h ≫ f = res h ≫ g₁ := hcomp_eq.trans hleft
    have hle₁ : ResLE g₁ (res h ≫ g₁) := by
      rw [← h₁, heq]
      exact le_binJoin_left h₁₂
    have hle₂ : ResLE (res h ≫ g₁) g₁ := comp_res_le g₁ h
    have hg₁ : h ≫ f = g₁ := h₁.trans (resLE_antisymm hle₂ hle₁)
    rw [← hg₁, heq]
    exact le_binJoin_right h₁₂
  · left
    have h₂ : h ≫ f = res h ≫ g₂ := hcomp_eq.trans hright
    have hle₁ : ResLE g₂ (res h ≫ g₂) := by
      rw [← h₂, heq]
      exact le_binJoin_right h₁₂
    have hle₂ : ResLE (res h ≫ g₂) g₂ := comp_res_le g₂ h
    have hg₂ : h ≫ f = g₂ := h₂.trans (resLE_antisymm hle₂ hle₁)
    rw [← hg₂, heq]
    exact le_binJoin_left h₁₂

/-- Equivalence of weak pattern-matching and weak consistency (`th:thecorresp` + `th:wconsis`). -/
theorem weaklyPatternMatching_iff_consistent :
    IsWeaklyPatternMatching C ↔ IsWeaklyConsistent C :=
  ⟨weaklyConsistent_of_patternMatching, weaklyPatternMatching_of_consistent⟩

omit [JoinInverseCategory C] in
private theorem comp_pinv_comp_of_le_comp {A B D : C} {h : A ⟶ B} {f : B ⟶ D} {g : A ⟶ D}
    (hg : ResLE g (h ≫ f)) : g ≫ pinv f ≫ f = g := by
  have hg' := (resLE_iff g (h ≫ f)).mp hg
  calc g ≫ pinv f ≫ f
      = (res g ≫ (h ≫ f)) ≫ pinv f ≫ f := by rw [hg']
    _ = res g ≫ h ≫ (f ≫ pinv f) ≫ f := by simp only [Category.assoc]
    _ = res g ≫ h ≫ res f ≫ f := by rw [comp_pinv]
    _ = res g ≫ (h ≫ f) := by rw [res_comp_self]
    _ = g := hg'

/-- Theorem `th:sconsis` (`main.tex:1543-1545`): every join inverse category is strongly
consistent. -/
theorem joinInverseCategory_stronglyConsistent : IsStronglyConsistent C := by
  intro A B D h f hs
  rw [isStronglyNonDecomposable_iff_le_eq_zero_or_eq] at hs ⊢
  intro g hg
  have hle_h : ResLE (g ≫ pinv f) h := by
    have h1 : ResLE (g ≫ pinv f) (h ≫ f ≫ pinv f) := by
      simpa only [Category.assoc] using resLE_comp_right hg (pinv f)
    have h2 : ResLE (h ≫ res f) h := by
      rw [comp_res]
      exact comp_res_le h (h ≫ f)
    rw [comp_pinv] at h1
    exact resLE_trans h1 h2
  rcases hs (g ≫ pinv f) hle_h with h0 | hfull
  · left
    calc g = g ≫ pinv f ≫ f := (comp_pinv_comp_of_le_comp hg).symm
      _ = (g ≫ pinv f) ≫ f := (Category.assoc _ _ _).symm
      _ = zeroHom A B ≫ f := by rw [h0]
      _ = zeroHom A D := zeroHom_comp f
  · right
    calc g = g ≫ pinv f ≫ f := (comp_pinv_comp_of_le_comp hg).symm
      _ = (g ≫ pinv f) ≫ f := (Category.assoc _ _ _).symm
      _ = h ≫ f := by rw [hfull]

/-- Every join inverse category is strongly pattern-matching. -/
theorem joinInverseCategory_stronglyPatternMatching : IsStronglyPatternMatching C :=
  stronglyPatternMatching_of_consistent joinInverseCategory_stronglyConsistent

omit [JoinInverseCategory C] in
/-- Theorem `th:lc` (`main.tex:1575-1577`): every (join) inverse category is linearly
consistent. -/
theorem joinInverseCategory_linearlyConsistent : IsLinearlyConsistent C := by
  intro A B D h f hl g₁ g₂ hg₁ hg₂
  have hle₁ : ResLE (g₁ ≫ pinv f) h := by
    have h1 : ResLE (g₁ ≫ pinv f) (h ≫ res f) := by
      rw [← comp_pinv]
      simpa only [Category.assoc] using resLE_comp_right hg₁ (pinv f)
    have h2 : ResLE (h ≫ res f) h := by
      rw [comp_res]
      exact comp_res_le h (h ≫ f)
    exact resLE_trans h1 h2
  have hle₂ : ResLE (g₂ ≫ pinv f) h := by
    have h1 : ResLE (g₂ ≫ pinv f) (h ≫ res f) := by
      rw [← comp_pinv]
      simpa only [Category.assoc] using resLE_comp_right hg₂ (pinv f)
    have h2 : ResLE (h ≫ res f) h := by
      rw [comp_res]
      exact comp_res_le h (h ≫ f)
    exact resLE_trans h1 h2
  rcases hl (g₁ ≫ pinv f) (g₂ ≫ pinv f) hle₁ hle₂ with hcmp | hcmp
  · left
    have hstep := resLE_comp_right hcmp f
    simp only [Category.assoc] at hstep
    rwa [comp_pinv_comp_of_le_comp hg₁, comp_pinv_comp_of_le_comp hg₂] at hstep
  · right
    have hstep := resLE_comp_right hcmp f
    simp only [Category.assoc] at hstep
    rwa [comp_pinv_comp_of_le_comp hg₁, comp_pinv_comp_of_le_comp hg₂] at hstep

/-- Every join inverse category is linearly pattern-matching. -/
theorem joinInverseCategory_linearlyPatternMatching : IsLinearlyPatternMatching C :=
  linearlyPatternMatching_of_consistent joinInverseCategory_linearlyConsistent

/-! ### Non-decomposability Transfer Along Total Morphisms and Finite-Join Selection -/

omit [JoinInverseCategory C] in
private theorem total_comp_pinv_cancel {A B : C} {h : A ⟶ B}
    {g : A ⟶ B} (hg : ResLE g h) : (g ≫ pinv h) ≫ h = g := by
  have hg' := (resLE_iff g h).mp hg
  calc (g ≫ pinv h) ≫ h
      = ((res g ≫ h) ≫ pinv h) ≫ h := by rw [hg']
    _ = res g ≫ (h ≫ pinv h) ≫ h := by simp only [Category.assoc]
    _ = res g ≫ res h ≫ h := by rw [comp_pinv]
    _ = res g ≫ h := by rw [res_comp_self]
    _ = g := hg'

/-- Any total morphism `h : A ⟶ B` preserves weak non-decomposability of `𝟙 A`. -/
theorem total_preserves_wnd {A B : C} {h : A ⟶ B} (htot : IsTotal h)
    (hw : IsWeaklyNonDecomposable (𝟙 A)) : IsWeaklyNonDecomposable h := by
  intro f g hfg heq
  have hf : ResLE f h := by rw [heq]; exact le_binJoin_left hfg
  have hg : ResLE g h := by rw [heq]; exact le_binJoin_right hfg
  have h1 : 𝟙 A = binJoin (f ≫ pinv h) (g ≫ pinv h) (invCompat_comp_right (pinv h) hfg) := by
    calc 𝟙 A = res h := htot.eq.symm
      _ = h ≫ pinv h := (comp_pinv h).symm
      _ = binJoin f g hfg ≫ pinv h := by rw [heq]
      _ = binJoin (f ≫ pinv h) (g ≫ pinv h) (invCompat_comp_right (pinv h) hfg) :=
        binJoin_comp hfg (pinv h)
  rcases hw _ _ _ h1 with hle | hle
  · left
    have hstep := resLE_comp_right hle h
    rwa [total_comp_pinv_cancel hf, total_comp_pinv_cancel hg] at hstep
  · right
    have hstep := resLE_comp_right hle h
    rwa [total_comp_pinv_cancel hf, total_comp_pinv_cancel hg] at hstep

omit [JoinInverseCategory C] in
/-- Any morphism `h : A ⟶ B` in an inverse category preserves linear non-decomposability of
`𝟙 A`. -/
theorem total_preserves_lnd {A B : C} {h : A ⟶ B} (hl : IsLinearlyNonDecomposable (𝟙 A)) :
    IsLinearlyNonDecomposable h := by
  simpa only [Category.id_comp] using joinInverseCategory_linearlyConsistent (𝟙 A) h hl

/-- Any total morphism `h : A ⟶ B` preserves strong non-decomposability of `𝟙 A`. -/
theorem total_preserves_snd {A B : C} {h : A ⟶ B} (hs : IsStronglyNonDecomposable (𝟙 A)) :
    IsStronglyNonDecomposable h := by
  simpa only [Category.id_comp] using joinInverseCategory_stronglyConsistent (𝟙 A) h hs

/-- Pattern-matching selection over a nonempty finite inverse-compatible list of morphisms
when composed with a linearly non-decomposable morphism `h` (`main.tex:1656-1661`). -/
theorem patternMatching_finJoin {A B D : C} (l : List (A ⟶ B)) (hne : l ≠ [])
    (hcompat : SetInvCompat {f | f ∈ l}) (h : D ⟶ A) (hl : IsLinearlyNonDecomposable h) :
    ∃ f ∈ l, h ≫ sJoin {f | f ∈ l} hcompat = h ≫ f := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      have hset : ({f | f ∈ [x]} : Set (A ⟶ B)) = {x} := by
        ext f
        simp
      rw [sJoin_congr hcompat (setInvCompat_singleton x) hset, sJoin_singleton]
    | cons y ys =>
      have hxs_compat : SetInvCompat {f | f ∈ y :: ys} :=
        setInvCompat_mono (fun _ hf ↦ List.mem_cons_of_mem x hf) hcompat
      have hx_xs_compat : InvCompat x (sJoin {f | f ∈ y :: ys} hxs_compat) :=
        invCompat_of_has_upper_bound
          (le_sJoin hcompat List.mem_cons_self)
          (sJoin_le hxs_compat fun f hf ↦ le_sJoin hcompat (List.mem_cons_of_mem x hf))
      have hsplit : sJoin {f | f ∈ x :: y :: ys} hcompat =
          binJoin x (sJoin {f | f ∈ y :: ys} hxs_compat) hx_xs_compat := by
        refine sJoin_eq_of_isLUB hcompat ?_ ?_
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact le_binJoin_left hx_xs_compat
          · exact resLE_trans (le_sJoin hxs_compat hmem) (le_binJoin_right hx_xs_compat)
        · intro t ht
          refine binJoin_le hx_xs_compat (ht x List.mem_cons_self) ?_
          exact sJoin_le hxs_compat fun f hf ↦ ht f (List.mem_cons_of_mem x hf)
      rw [hsplit]
      rcases joinInverseCategory_linearlyPatternMatching x
          (sJoin {f | f ∈ y :: ys} hxs_compat) hx_xs_compat h hl with hleft | hright
      · exact ⟨x, List.mem_cons_self, hleft⟩
      · rcases ih (List.cons_ne_nil y ys) hxs_compat with ⟨f, hf, hfeq⟩
        exact ⟨f, List.mem_cons_of_mem x hf, hright.trans hfeq⟩

end PatternMatching

end Papers.arxiv_2109_05837

end
