module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Grätzer, "Atom-generated planar
   lattices", arXiv:2104.13532, https://arxiv.org/abs/2104.13532. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Order.Lattice.PlanarLattice.LeftRight
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Order

/-!
# Small Atom-Generated Planar Lattices and Two-Realizer Diagrams

This module formalizes Sections 1–2 of G. Grätzer, *Atom-generated planar lattices*,
`arXiv:2104.13532v1` (`atomgen.tex`), together with the general
straight-line planar order diagram construction from an injective order-dimension-two realizer on
any lattice, under standard Lean axioms:
1. **Straight-line planar diagrams from injective 2-realizers**:
   `twoRealizerX`, `twoRealizerY`, `planarDiagramOfTwoRealizer`, and `isPlanarOrder_of_twoRealizer`.
2. **Atom-generated lattices and left-to-right atom enumeration**:
   `atoms`, `IsAtomGenerated`, `two_le_card_atoms_of_isAtomGenerated`, `atomOrderIso`,
   `atomEnum`, `leftOf_atomEnum_iff`, and horizontal reflection `atomEnum_reflect`.
3. **Small AGP lattices (Section 2)**:
   the left-right join inequality (`leftRight_inequality`), the 2-atom characterization and witness
   (`agp_two_atoms_orderIso_bool_prod`, `isPlanarOrder_bool_prod`, `isAtomGenerated_bool_prod`,
   `card_atoms_bool_prod`), the 3-atom unit-join lemma (`agp_three_atoms_sup_eq_top`), the four
   canonical 3-atom AGP planar lattice models (`ThreeAtomModel`, `threeAtomPlanarDiagram`,
   `isPlanarOrder_threeAtomModel`, `isAtomGenerated_threeAtomModel`, `card_atoms_threeAtomModel`),
   their complete isomorphism classification (`agp_three_atoms_classification`), and the element
   cardinality bounds `4 ≤ |L| ≤ 8` for `≤ 3` atoms (`agp_le_three_atoms_card_bounds`).

## Main declarations

- `Papers.arxiv_2104_13532.twoRealizerX`, `Papers.arxiv_2104_13532.twoRealizerY`,
  `Papers.arxiv_2104_13532.planarDiagramOfTwoRealizer`,
  `Papers.arxiv_2104_13532.isPlanarOrder_of_twoRealizer`.
- `Papers.arxiv_2104_13532.atoms`, `Papers.arxiv_2104_13532.IsAtomGenerated`,
  `Papers.arxiv_2104_13532.two_le_card_atoms_of_isAtomGenerated`,
  `Papers.arxiv_2104_13532.atomOrderIso`, `Papers.arxiv_2104_13532.atomEnum`,
  `Papers.arxiv_2104_13532.leftOf_atomEnum_iff`, `Papers.arxiv_2104_13532.atomEnum_reflect`.
- `Papers.arxiv_2104_13532.leftRight_inequality`,
  `Papers.arxiv_2104_13532.agp_two_atoms_orderIso_bool_prod`,
  `Papers.arxiv_2104_13532.isPlanarOrder_bool_prod`,
  `Papers.arxiv_2104_13532.isAtomGenerated_bool_prod`,
  `Papers.arxiv_2104_13532.card_atoms_bool_prod`.
- `Papers.arxiv_2104_13532.agp_three_atoms_sup_eq_top_of_leftOf`,
  `Papers.arxiv_2104_13532.agp_three_atoms_sup_eq_top`,
  `Papers.arxiv_2104_13532.ThreeAtomModel`,
  `Papers.arxiv_2104_13532.threeAtomPlanarDiagram`,
  `Papers.arxiv_2104_13532.isPlanarOrder_threeAtomModel`,
  `Papers.arxiv_2104_13532.isAtomGenerated_threeAtomModel`,
  `Papers.arxiv_2104_13532.card_atoms_threeAtomModel`,
  `Papers.arxiv_2104_13532.agp_three_atoms_classification`,
  `Papers.arxiv_2104_13532.agp_le_three_atoms_card_bounds`.

## Source correspondence

Citing `arXiv:2104.13532v1` (`atomgen.tex`):
- Section `` (AGP definitions and order-dimension-two planar diagrams):
  `atoms`, `IsAtomGenerated`, `atomEnum`, `planarDiagramOfTwoRealizer`.
- ``: `leftRight_inequality`.
- Section `` (2-atom AGP): `agp_two_atoms_orderIso_bool_prod`,
  `isPlanarOrder_bool_prod`, `isAtomGenerated_bool_prod`, `card_atoms_bool_prod`.
- ``: `agp_three_atoms_sup_eq_top`, `agp_three_atoms_sup_eq_top_of_leftOf`.
- Section `` & `` (3-atom AGP): `ThreeAtomModel`,
  `threeAtomPlanarDiagram`, `isPlanarOrder_threeAtomModel`, `isAtomGenerated_threeAtomModel`,
  `card_atoms_threeAtomModel`, `agp_three_atoms_classification`, `agp_le_three_atoms_card_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_13532

open PaperLib PaperLib.Order

/-! ### 1. Straight-Line Planar Diagrams from Injective Two-Realizers -/

section TwoRealizerDiagram

/-- Horizontal coordinate `l₁ a - l₂ a` associated with a pair of real-valued functions
`(l₁, l₂)` on a lattice `L`. -/
def twoRealizerX {L : Type*} (l₁ l₂ : L → ℝ) (a : L) : ℝ := l₁ a - l₂ a

/-- Unapplied definitional unfolding of `twoRealizerX`. -/
theorem twoRealizerX_def {L : Type*} (l₁ l₂ : L → ℝ) :
    twoRealizerX l₁ l₂ = fun a ↦ l₁ a - l₂ a := by rfl

@[simp, grind =]
theorem twoRealizerX_apply {L : Type*} (l₁ l₂ : L → ℝ) (a : L) :
    twoRealizerX l₁ l₂ a = l₁ a - l₂ a := by rfl

/-- Vertical coordinate `l₁ a + l₂ a` associated with a pair of real-valued functions
`(l₁, l₂)` on a lattice `L`. -/
def twoRealizerY {L : Type*} (l₁ l₂ : L → ℝ) (a : L) : ℝ := l₁ a + l₂ a

/-- Unapplied definitional unfolding of `twoRealizerY`. -/
theorem twoRealizerY_def {L : Type*} (l₁ l₂ : L → ℝ) :
    twoRealizerY l₁ l₂ = fun a ↦ l₁ a + l₂ a := by rfl

@[simp, grind =]
theorem twoRealizerY_apply {L : Type*} (l₁ l₂ : L → ℝ) (a : L) :
    twoRealizerY l₁ l₂ a = l₁ a + l₂ a := by rfl

private lemma lt_iff_twoRealizer_lt {L : Type*} [PartialOrder L] {l₁ l₂ : L → ℝ}
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y) {a b : L} :
    a < b ↔ l₁ a < l₁ b ∧ l₂ a < l₂ b := by
  refine ⟨fun hab ↦ ?_, fun ⟨h1lt, h2lt⟩ ↦ ?_⟩
  · obtain ⟨hle1, hle2⟩ := (hl a b).mp hab.le
    exact ⟨lt_of_le_of_ne hle1 (h1.ne hab.ne), lt_of_le_of_ne hle2 (h2.ne hab.ne)⟩
  · exact lt_of_le_of_ne ((hl a b).mpr ⟨h1lt.le, h2lt.le⟩) (fun heq ↦ h1lt.ne (heq ▸ rfl))

private lemma twoRealizer_interp {L : Type*} (l₁ l₂ : L → ℝ) {u v : L} {t : ℝ}
    (hy : twoRealizerY l₁ l₂ u ≠ twoRealizerY l₁ l₂ v) :
    let s := (t - twoRealizerY l₁ l₂ u) / (twoRealizerY l₁ l₂ v - twoRealizerY l₁ l₂ u)
    let X := Order.linearEdgeX (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂) u v t
    (t + X) / 2 = (1 - s) * l₁ u + s * l₁ v ∧
      (t - X) / 2 = (1 - s) * l₂ u + s * l₂ v := by
  intro s X
  have hsub : twoRealizerY l₁ l₂ v - twoRealizerY l₁ l₂ u ≠ 0 := sub_ne_zero.mpr hy.symm
  have hs : s * (twoRealizerY l₁ l₂ v - twoRealizerY l₁ l₂ u) = t - twoRealizerY l₁ l₂ u :=
    div_mul_cancel₀ _ hsub
  have ht : t = twoRealizerY l₁ l₂ u + s * (twoRealizerY l₁ l₂ v - twoRealizerY l₁ l₂ u) := by
    linarith
  have hX : X = twoRealizerX l₁ l₂ u + s * (twoRealizerX l₁ l₂ v - twoRealizerX l₁ l₂ u) := by
    rfl
  rw [hX]
  simp only [twoRealizerX_apply, twoRealizerY_apply] at ht ⊢
  constructor <;> linarith

private lemma convex_strict_bounds {a b s : ℝ} (hab : a < b) (hs0 : 0 < s) (hs1 : s < 1) :
    a < (1 - s) * a + s * b ∧ (1 - s) * a + s * b < b := by
  have h1 : 0 < s * (b - a) := mul_pos hs0 (sub_pos.mpr hab)
  have h2 : 0 < (1 - s) * (b - a) := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hab)
  have e1 : (1 - s) * a + s * b = a + s * (b - a) := by ring
  have e2 : (1 - s) * a + s * b = b - (1 - s) * (b - a) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma le_of_pos_mul_eq {s s' d d' : ℝ} (hs : 0 < s) (hd' : 0 ≤ d')
    (hss' : s ≤ s') (heq : s * d = s' * d') : d' ≤ d :=
  le_of_mul_le_mul_left (heq ▸ mul_le_mul_of_nonneg_right hss' hd') hs

private lemma twoRealizer_interp_bounds {L : Type*} [PartialOrder L] {l₁ l₂ : L → ℝ}
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y) {u v : L} (huv : u < v) {t : ℝ}
    (htu : twoRealizerY l₁ l₂ u < t) (htv : t < twoRealizerY l₁ l₂ v) :
    let X := Order.linearEdgeX (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂) u v t
    l₁ u < (t + X) / 2 ∧ (t + X) / 2 < l₁ v ∧
      l₂ u < (t - X) / 2 ∧ (t - X) / 2 < l₂ v := by
  intro X
  obtain ⟨hl1, hl2⟩ := (lt_iff_twoRealizer_lt h1 h2 hl).mp huv
  have hy_lt : twoRealizerY l₁ l₂ u < twoRealizerY l₁ l₂ v := htu.trans htv
  let s := (t - twoRealizerY l₁ l₂ u) / (twoRealizerY l₁ l₂ v - twoRealizerY l₁ l₂ u)
  have hs_pos : 0 < s := div_pos (sub_pos.mpr htu) (sub_pos.mpr hy_lt)
  have hs_lt : s < 1 := (div_lt_one (sub_pos.mpr hy_lt)).mpr (by linarith)
  obtain ⟨hp1, hp2⟩ := twoRealizer_interp l₁ l₂ (t := t) hy_lt.ne
  change l₁ u < (t + X) / 2 ∧ (t + X) / 2 < l₁ v ∧ l₂ u < (t - X) / 2 ∧ (t - X) / 2 < l₂ v
  rw [hp1, hp2]
  obtain ⟨b1, b2⟩ := convex_strict_bounds hl1 hs_pos hs_lt
  obtain ⟨c1, c2⟩ := convex_strict_bounds hl2 hs_pos hs_lt
  exact ⟨b1, b2, c1, c2⟩

private lemma twoRealizer_pos_inj {L : Type*} {l₁ l₂ : L → ℝ} (h1 : Function.Injective l₁) :
    Function.Injective (fun a ↦ (twoRealizerX l₁ l₂ a, twoRealizerY l₁ l₂ a)) := by
  intro a b hab
  have hx : l₁ a - l₂ a = l₁ b - l₂ b := congrArg Prod.fst hab
  have hy : l₁ a + l₂ a = l₁ b + l₂ b := congrArg Prod.snd hab
  exact h1 (by linarith)

private lemma twoRealizer_y_strictMono {L : Type*} [PartialOrder L] {l₁ l₂ : L → ℝ}
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y) {a b : L} (hab : a < b) :
    twoRealizerY l₁ l₂ a < twoRealizerY l₁ l₂ b := by
  obtain ⟨h1lt, h2lt⟩ := (lt_iff_twoRealizer_lt h1 h2 hl).mp hab
  simp only [twoRealizerY_apply]
  linarith

private lemma mul_sub_eq_of_convex_left {a b b' s s' : ℝ}
    (h : (1 - s) * a + s * b = (1 - s') * a + s' * b') :
    s * (b - a) = s' * (b' - a) := by
  have hr : (1 - s) * a + s * b - ((1 - s') * a + s' * b') = s * (b - a) - s' * (b' - a) := by
    ring
  linarith

private lemma mul_sub_eq_of_convex_right {a a' b s s' : ℝ}
    (h : (1 - s) * a + s * b = (1 - s') * a' + s' * b) :
    (1 - s) * (b - a) = (1 - s') * (b - a') := by
  have hr : (1 - s) * a + s * b - ((1 - s') * a' + s' * b) =
      (1 - s') * (b - a') - (1 - s) * (b - a) := by ring
  linarith

private lemma twoRealizer_vertex_avoid {L : Type*} [PartialOrder L] {l₁ l₂ : L → ℝ}
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y)
    ⦃u v : L⦄ (huv : u ⋖ v) (w : L)
    (hyu : twoRealizerY l₁ l₂ u < twoRealizerY l₁ l₂ w)
    (hyv : twoRealizerY l₁ l₂ w < twoRealizerY l₁ l₂ v) :
    twoRealizerX l₁ l₂ w ≠
      Order.linearEdgeX (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂) u v (twoRealizerY l₁ l₂ w) := by
  intro hxw
  obtain ⟨h1u, h1v, h2u, h2v⟩ := twoRealizer_interp_bounds h1 h2 hl huv.lt hyu hyv
  let Xw :=
    Order.linearEdgeX (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂) u v (twoRealizerY l₁ l₂ w)
  change l₁ u < (twoRealizerY l₁ l₂ w + Xw) / 2 at h1u
  change (twoRealizerY l₁ l₂ w + Xw) / 2 < l₁ v at h1v
  change l₂ u < (twoRealizerY l₁ l₂ w - Xw) / 2 at h2u
  change (twoRealizerY l₁ l₂ w - Xw) / 2 < l₂ v at h2v
  have hXw : Xw = twoRealizerX l₁ l₂ w := hxw.symm
  rw [hXw] at h1u h1v h2u h2v
  simp only [twoRealizerX_apply, twoRealizerY_apply] at h1u h1v h2u h2v
  have huw : u < w := (lt_iff_twoRealizer_lt h1 h2 hl).mpr ⟨by linarith, by linarith⟩
  have hwv : w < v := (lt_iff_twoRealizer_lt h1 h2 hl).mpr ⟨by linarith, by linarith⟩
  exact huv.2 huw hwv

private lemma twoRealizer_edges_disjoint {L : Type*} [Lattice L] {l₁ l₂ : L → ℝ}
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y)
    ⦃u v u' v' : L⦄ (huv : u ⋖ v) (huv' : u' ⋖ v') (hne : (u, v) ≠ (u', v')) (t : ℝ)
    (hyu : twoRealizerY l₁ l₂ u < t) (hyv : t < twoRealizerY l₁ l₂ v)
    (hyu' : twoRealizerY l₁ l₂ u' < t) (hyv' : t < twoRealizerY l₁ l₂ v') :
    Order.linearEdgeX (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂) u v t ≠
      Order.linearEdgeX (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂) u' v' t := by
  intro hXeq
  let X := Order.linearEdgeX (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂) u v t
  let X' := Order.linearEdgeX (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂) u' v' t
  have hX' : X' = X := hXeq.symm
  obtain ⟨h1u, h1v, h2u, h2v⟩ := twoRealizer_interp_bounds h1 h2 hl huv.lt hyu hyv
  obtain ⟨h1u', h1v', h2u', h2v'⟩ := twoRealizer_interp_bounds h1 h2 hl huv'.lt hyu' hyv'
  change l₁ u < (t + X) / 2 at h1u; change (t + X) / 2 < l₁ v at h1v
  change l₂ u < (t - X) / 2 at h2u; change (t - X) / 2 < l₂ v at h2v
  change l₁ u' < (t + X') / 2 at h1u'; change (t + X') / 2 < l₁ v' at h1v'
  change l₂ u' < (t - X') / 2 at h2u'; change (t - X') / 2 < l₂ v' at h2v'
  rw [hX'] at h1u' h1v' h2u' h2v'
  have huv_cross : u < v' :=
    (lt_iff_twoRealizer_lt h1 h2 hl).mpr ⟨h1u.trans h1v', h2u.trans h2v'⟩
  have hu'v_cross : u' < v :=
    (lt_iff_twoRealizer_lt h1 h2 hl).mpr ⟨h1u'.trans h1v, h2u'.trans h2v⟩
  let s := (t - twoRealizerY l₁ l₂ u) / (twoRealizerY l₁ l₂ v - twoRealizerY l₁ l₂ u)
  let s' := (t - twoRealizerY l₁ l₂ u') / (twoRealizerY l₁ l₂ v' - twoRealizerY l₁ l₂ u')
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hyu) (sub_pos.mpr (hyu.trans hyv))
  have hs_lt : s < 1 := (div_lt_one (sub_pos.mpr (hyu.trans hyv))).mpr (by linarith)
  have hs'_pos : 0 < s' := div_pos (sub_pos.mpr hyu') (sub_pos.mpr (hyu'.trans hyv'))
  have hs'_lt : s' < 1 := (div_lt_one (sub_pos.mpr (hyu'.trans hyv'))).mpr (by linarith)
  obtain ⟨hp1, hp2⟩ := twoRealizer_interp l₁ l₂ (t := t) (hyu.trans hyv).ne
  obtain ⟨hp1', hp2'⟩ := twoRealizer_interp l₁ l₂ (t := t) (hyu'.trans hyv').ne
  have eq1 : (1 - s) * l₁ u + s * l₁ v = (1 - s') * l₁ u' + s' * l₁ v' := by
    calc (1 - s) * l₁ u + s * l₁ v = (t + X) / 2 := hp1.symm
      _ = (t + X') / 2 := by rw [hX']
      _ = (1 - s') * l₁ u' + s' * l₁ v' := hp1'
  have eq2 : (1 - s) * l₂ u + s * l₂ v = (1 - s') * l₂ u' + s' * l₂ v' := by
    calc (1 - s) * l₂ u + s * l₂ v = (t - X) / 2 := hp2.symm
      _ = (t - X') / 2 := by rw [hX']
      _ = (1 - s') * l₂ u' + s' * l₂ v' := hp2'
  obtain ⟨hl1_uv, hl2_uv⟩ := (lt_iff_twoRealizer_lt h1 h2 hl).mp huv.lt
  obtain ⟨hl1_u'v', hl2_u'v'⟩ := (lt_iff_twoRealizer_lt h1 h2 hl).mp huv'.lt
  rcases huv.eq_or_eq (le_sup_left : u ≤ u ⊔ u') (sup_le huv.le hu'v_cross.le) with hu_eq | hv_eq
  · have hu_eq' : u = u' :=
      (huv'.eq_or_eq (le_sup_right.trans_eq hu_eq) huv_cross.le).resolve_right huv_cross.ne
    subst hu_eq'
    have m1 := mul_sub_eq_of_convex_left eq1
    have m2 := mul_sub_eq_of_convex_left eq2
    rcases le_total s s' with hss' | hs's
    · have d1 := le_of_pos_mul_eq hs_pos (sub_nonneg.mpr hl1_u'v'.le) hss' m1
      have d2 := le_of_pos_mul_eq hs_pos (sub_nonneg.mpr hl2_u'v'.le) hss' m2
      have hv'_le_v : v' ≤ v := (hl v' v).mpr ⟨by linarith, by linarith⟩
      have hv_eq' : v' = v := (huv.eq_or_eq huv_cross.le hv'_le_v).resolve_left huv_cross.ne'
      exact hne (Prod.ext rfl hv_eq'.symm)
    · have d1 := le_of_pos_mul_eq hs'_pos (sub_nonneg.mpr hl1_uv.le) hs's m1.symm
      have d2 := le_of_pos_mul_eq hs'_pos (sub_nonneg.mpr hl2_uv.le) hs's m2.symm
      have hv_le_v' : v ≤ v' := (hl v v').mpr ⟨by linarith, by linarith⟩
      have hv_eq' : v = v' := (huv'.eq_or_eq hu'v_cross.le hv_le_v').resolve_left hu'v_cross.ne'
      exact hne (Prod.ext rfl hv_eq')
  · have hv_le_v' : v ≤ v' := hv_eq ▸ sup_le huv_cross.le huv'.le
    have hv_eq' : v = v' := (huv'.eq_or_eq hu'v_cross.le hv_le_v').resolve_left hu'v_cross.ne'
    subst hv_eq'
    have m1 := mul_sub_eq_of_convex_right eq1
    have m2 := mul_sub_eq_of_convex_right eq2
    rcases le_total (1 - s) (1 - s') with hss' | hs's
    · have d1 := le_of_pos_mul_eq (sub_pos.mpr hs_lt) (sub_nonneg.mpr hl1_u'v'.le) hss' m1
      have d2 := le_of_pos_mul_eq (sub_pos.mpr hs_lt) (sub_nonneg.mpr hl2_u'v'.le) hss' m2
      have hu_le_u' : u ≤ u' := (hl u u').mpr ⟨by linarith, by linarith⟩
      have hu_eq' : u' = u := (huv.eq_or_eq hu_le_u' hu'v_cross.le).resolve_right hu'v_cross.ne
      exact hne (Prod.ext hu_eq'.symm rfl)
    · have d1 := le_of_pos_mul_eq (sub_pos.mpr hs'_lt) (sub_nonneg.mpr hl1_uv.le) hs's m1.symm
      have d2 := le_of_pos_mul_eq (sub_pos.mpr hs'_lt) (sub_nonneg.mpr hl2_uv.le) hs's m2.symm
      have hu'_le_u : u' ≤ u := (hl u' u).mpr ⟨by linarith, by linarith⟩
      have hu_eq' : u = u' := (huv'.eq_or_eq hu'_le_u huv_cross.le).resolve_right huv_cross.ne
      exact hne (Prod.ext hu_eq' rfl)

/-- Constructs a straight-line `Order.PlanarOrderDiagram L` on any lattice `L` equipped with an
injective 2-realizer `(l₁, l₂) : L → ℝ × ℝ` via rotated coordinates
`x a = l₁ a - l₂ a` and `y a = l₁ a + l₂ a`. -/
noncomputable def planarDiagramOfTwoRealizer {L : Type*} [Lattice L] (l₁ l₂ : L → ℝ)
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y) : Order.PlanarOrderDiagram L :=
  Order.PlanarOrderDiagram.ofLinear (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂)
    (by exact twoRealizer_pos_inj h1)
    (by exact twoRealizer_y_strictMono h1 h2 hl)
    (by exact twoRealizer_vertex_avoid h1 h2 hl)
    (by exact twoRealizer_edges_disjoint h1 h2 hl)

@[simp, grind =]
theorem planarDiagramOfTwoRealizer_x {L : Type*} [Lattice L] (l₁ l₂ : L → ℝ)
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y) (a : L) :
    (planarDiagramOfTwoRealizer l₁ l₂ h1 h2 hl).x a = l₁ a - l₂ a := by rfl

@[simp, grind =]
theorem planarDiagramOfTwoRealizer_y {L : Type*} [Lattice L] (l₁ l₂ : L → ℝ)
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y) (a : L) :
    (planarDiagramOfTwoRealizer l₁ l₂ h1 h2 hl).y a = l₁ a + l₂ a := by rfl

@[simp, grind =]
theorem planarDiagramOfTwoRealizer_edgeX {L : Type*} [Lattice L] (l₁ l₂ : L → ℝ)
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y) {u v : L} (h : u ⋖ v) (t : ℝ) :
    (planarDiagramOfTwoRealizer l₁ l₂ h1 h2 hl).edgeX h t =
      Order.linearEdgeX (twoRealizerX l₁ l₂) (twoRealizerY l₁ l₂) u v t := by rfl

/-- Any lattice admitting an injective real 2-realizer is a planar order. -/
theorem isPlanarOrder_of_twoRealizer {L : Type*} [Lattice L] (l₁ l₂ : L → ℝ)
    (h1 : Function.Injective l₁) (h2 : Function.Injective l₂)
    (hl : ∀ x y : L, x ≤ y ↔ l₁ x ≤ l₁ y ∧ l₂ x ≤ l₂ y) : Order.IsPlanarOrder L :=
  ⟨planarDiagramOfTwoRealizer l₁ l₂ h1 h2 hl⟩

end TwoRealizerDiagram

/-! ### 2. Atoms, Atom-Generated Lattices, and Left-to-Right Enumeration -/

section AtomsAndGeneration

/-- The set of atoms `{a : L | IsAtom a}` of a partial order `L` with bottom. -/
def atoms (L : Type*) [PartialOrder L] [OrderBot L] : Set L := {a : L | IsAtom a}

/-- Definitional unfolding of `atoms`. -/
theorem atoms_def (L : Type*) [PartialOrder L] [OrderBot L] :
    atoms L = {a : L | IsAtom a} := by rfl

@[simp, grind =]
theorem mem_atoms_iff {L : Type*} [PartialOrder L] [OrderBot L] {a : L} :
    a ∈ atoms L ↔ IsAtom a := by rfl

/-- Distinct atoms are pairwise incomparable, so `atoms L` is an antichain. -/
theorem isAntichain_atoms (L : Type*) [PartialOrder L] [OrderBot L] :
    IsAntichain (· ≤ ·) (atoms L) :=
  fun _ ha _ hb hne hle ↦ hne ((hb.le_iff_eq ha.ne_bot).mp hle)

/-- A lattice `L` with bottom is **atom-generated** if `Order.sublatticeClosure (atoms L) = ⊤`. -/
def IsAtomGenerated (L : Type*) [Lattice L] [OrderBot L] : Prop :=
  Order.sublatticeClosure (atoms L) = ⊤

/-- Definitional unfolding of `IsAtomGenerated`. -/
theorem isAtomGenerated_def (L : Type*) [Lattice L] [OrderBot L] :
    IsAtomGenerated L = (Order.sublatticeClosure (atoms L) = ⊤) := by rfl

@[simp, grind =]
theorem isAtomGenerated_iff (L : Type*) [Lattice L] [OrderBot L] :
    IsAtomGenerated L ↔ Order.sublatticeClosure (atoms L) = ⊤ := by rfl

/-- Every finite atom-generated lattice has at least two distinct atoms, because neither `∅` nor a
singleton `{a}` (`a ≠ ⊥`) can generate `⊥` under binary joins and meets. -/
theorem two_le_card_atoms_of_isAtomGenerated {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    (hgen : IsAtomGenerated L) : 2 ≤ Nat.card (atoms L) := by
  classical
  rw [isAtomGenerated_iff] at hgen
  let _ : Fintype (atoms L) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  by_contra hlt
  have hbot : (⊥ : L) ∈ Order.sublatticeClosure (atoms L) := hgen ▸ Sublattice.mem_top ⊥
  let e : Fin (Fintype.card (atoms L)) ≃ atoms L := (Fintype.equivFin (atoms L)).symm
  rcases Nat.eq_zero_or_pos (Fintype.card (atoms L)) with h0 | hpos
  · have hemp : atoms L = ∅ := Set.eq_empty_of_forall_notMem fun a ha ↦
      Fin.elim0 (h0 ▸ e.symm ⟨a, ha⟩)
    rw [hemp, Order.sublatticeClosure_empty] at hbot; exact hbot
  · let a0 : atoms L := e ⟨0, hpos⟩
    let M : Sublattice L :=
      ⟨{a0.1}, by rintro _ rfl _ rfl; simp, by rintro _ rfl _ rfl; simp⟩
    have hsubM : atoms L ⊆ M := fun b hb ↦ by
      have hi : e.symm ⟨b, hb⟩ = ⟨0, hpos⟩ := Fin.ext (by omega)
      have heq : (⟨b, hb⟩ : atoms L) = a0 := by simpa [a0] using congrArg e hi
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val heq)
    exact a0.2.ne_bot (Set.mem_singleton_iff.mp (Order.sublatticeClosure_le hsubM hbot)).symm

/-- Every finite atom-generated lattice is nontrivial. -/
theorem nontrivial_of_isAtomGenerated {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    (hgen : IsAtomGenerated L) : Nontrivial L := by
  have hpos : 0 < Nat.card (atoms L) :=
    lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_atoms_of_isAtomGenerated hgen)
  obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨⟨a, ⊥, ha.ne_bot⟩⟩

/-- In any finite bounded atom-generated lattice, no atom equals `⊤`. -/
theorem ne_top_of_isAtom_of_isAtomGenerated {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hgen : IsAtomGenerated L) {a : L} (ha : IsAtom a) : a ≠ ⊤ := by
  classical
  intro htop
  let _ : Fintype (atoms L) := Fintype.ofFinite _
  have h2 : 2 ≤ Fintype.card (atoms L) := by
    rw [← Nat.card_eq_fintype_card]; exact two_le_card_atoms_of_isAtomGenerated hgen
  let e : Fin (Fintype.card (atoms L)) ≃ atoms L := (Fintype.equivFin (atoms L)).symm
  let x := e ⟨0, by omega⟩; let y := e ⟨1, by omega⟩
  have hxy : x.1 ≠ y.1 := fun h ↦ by
    have hfin := congrArg Fin.val (e.injective (Subtype.ext h)); simp at hfin
  rcases eq_or_ne x.1 a with hxa | hxa
  · exact isAntichain_atoms L y.2 ha (hxa ▸ hxy.symm) (htop ▸ le_top)
  · exact isAntichain_atoms L x.2 ha hxa (htop ▸ le_top)

/-- In any bounded atom-generated lattice, the join of a finite set containing all atoms is `⊤`. -/
theorem sup_eq_top_of_atoms_subset {L : Type*} [Lattice L] [BoundedOrder L]
    (hgen : IsAtomGenerated L) {s : Finset L} (hs : atoms L ⊆ (s : Set L)) : s.sup id = ⊤ := by
  rw [isAtomGenerated_iff] at hgen
  let M : Sublattice L :=
    ⟨Set.Iic (s.sup id), fun _ hx _ hy ↦ sup_le hx hy, fun _ hx _ _ ↦ inf_le_of_left_le hx⟩
  have hM : M = ⊤ := (Order.sublatticeClosure_eq_top_iff.mp hgen) M fun a ha ↦
    Finset.le_sup (f := id) (hs ha)
  exact top_le_iff.mp (hM ▸ Sublattice.mem_top ⊤ : (⊤ : L) ∈ M)

end AtomsAndGeneration

section AtomEnumeration

variable {L : Type*} [PartialOrder L] [BoundedOrder L] [Finite L]

private def atomLeftEquiv (D : PlanarOrderDiagram L) :
    {x : PlanarLeftExt D // IsAtom x.val} ≃ atoms L where
  toFun x := ⟨x.1.val, x.2⟩
  invFun a := ⟨PlanarLeftExt.of a.1, a.2⟩
  left_inv x := by ext; simp
  right_inv a := by ext; simp

/-- Order isomorphism between `Fin (Nat.card (atoms L))` and the atoms of `L` ordered by
`PlanarLeftExt D`. -/
noncomputable def atomOrderIso (D : PlanarOrderDiagram L) :
    Fin (Nat.card (atoms L)) ≃o {x : PlanarLeftExt D // IsAtom x.val} := by
  classical
  let _ : Fintype {x : PlanarLeftExt D // IsAtom x.val} := Fintype.ofFinite _
  have hcard : Fintype.card {x : PlanarLeftExt D // IsAtom x.val} = Nat.card (atoms L) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (atomLeftEquiv D)]
  exact Fintype.orderIsoFinOfCardEq _ hcard

/-- Canonical left-to-right enumeration `Fin (Nat.card (atoms L)) → L` of all atoms of `(L, D)`. -/
noncomputable def atomEnum (D : PlanarOrderDiagram L) (i : Fin (Nat.card (atoms L))) : L :=
  (atomOrderIso D i).1.val

/-- Definitional unfolding of `atomEnum`. -/
theorem atomEnum_def (D : PlanarOrderDiagram L) (i : Fin (Nat.card (atoms L))) :
    atomEnum D i = (atomOrderIso D i).1.val := by rfl

/-- Every `atomEnum D i` is an atom of `L`. -/
@[simp]
theorem isAtom_atomEnum (D : PlanarOrderDiagram L) (i : Fin (Nat.card (atoms L))) :
    IsAtom (atomEnum D i) := (atomOrderIso D i).2

/-- Every `atomEnum D i` belongs to `atoms L`. -/
theorem atomEnum_mem_atoms (D : PlanarOrderDiagram L) (i : Fin (Nat.card (atoms L))) :
    atomEnum D i ∈ atoms L := isAtom_atomEnum D i

/-- `atomEnum D` is injective. -/
theorem atomEnum_injective (D : PlanarOrderDiagram L) : Function.Injective (atomEnum D) :=
  fun _ _ hij ↦ (atomOrderIso D).injective (Subtype.ext (PlanarLeftExt.ext hij))

@[simp, grind =]
theorem atomEnum_inj (D : PlanarOrderDiagram L) {i j : Fin (Nat.card (atoms L))} :
    atomEnum D i = atomEnum D j ↔ i = j := (atomEnum_injective D).eq_iff

/-- The range of `atomEnum D` is `atoms L`. -/
@[simp]
theorem range_atomEnum (D : PlanarOrderDiagram L) : Set.range (atomEnum D) = atoms L := by
  ext a; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ isAtom_atomEnum D i, fun ha ↦ ?_⟩
  exact ⟨(atomOrderIso D).symm ⟨PlanarLeftExt.of a, ha⟩, by
    rw [atomEnum_def, OrderIso.apply_symm_apply]⟩

/-- Every atom of `L` equals `atomEnum D i` for some index `i`. -/
theorem exists_atomEnum_eq (D : PlanarOrderDiagram L) {a : L} (ha : IsAtom a) :
    ∃ i : Fin (Nat.card (atoms L)), atomEnum D i = a := by
  rw [← Set.mem_range, range_atomEnum]; exact ha

/-- Left-to-right ordering of `atomEnum D`: `LeftOf D (atomEnum D i) (atomEnum D j) ↔ i < j`. -/
@[simp, grind =]
theorem leftOf_atomEnum_iff (D : PlanarOrderDiagram L) {i j : Fin (Nat.card (atoms L))} :
    Order.LeftOf D (atomEnum D i) (atomEnum D j) ↔ i < j := by
  rw [← (atomOrderIso D).lt_iff_lt, Subtype.mk_lt_mk, PlanarLeftExt.lt_iff]
  change Order.LeftOf D (atomEnum D i) (atomEnum D j) ↔
    atomEnum D i < atomEnum D j ∨ Order.LeftOf D (atomEnum D i) (atomEnum D j)
  exact ⟨Or.inr, fun h ↦ h.elim (fun hlt ↦
    absurd hlt.le (isAntichain_atoms L (isAtom_atomEnum D i) (isAtom_atomEnum D j) hlt.ne)) id⟩

/-- Horizontal reflection reverses `atomEnum` (`i ↦ i.rev`). -/
@[simp]
theorem atomEnum_reflect (D : PlanarOrderDiagram L) (i : Fin (Nat.card (atoms L))) :
    atomEnum D.reflect i = atomEnum D i.rev := by
  let f : Fin (Nat.card (atoms L)) → {x : PlanarLeftExt D.reflect // IsAtom x.val} :=
    fun j ↦ ⟨PlanarLeftExt.of (atomEnum D j.rev), isAtom_atomEnum D j.rev⟩
  have hf_mono : StrictMono f := fun a b hab ↦ by
    rw [Subtype.mk_lt_mk, PlanarLeftExt.lt_iff, PlanarLeftExt.val_of, PlanarLeftExt.val_of,
      leftOf_reflect_iff, leftOf_atomEnum_iff]
    exact Or.inr (Fin.rev_lt_rev.mpr hab)
  have hf_surj : Function.Surjective f := fun ⟨⟨a⟩, ha⟩ ↦ by
    obtain ⟨j, rfl⟩ := exists_atomEnum_eq D ha
    exact ⟨j.rev, Subtype.ext (PlanarLeftExt.ext (congrArg (atomEnum D) (Fin.rev_rev j)))⟩
  have heq : atomOrderIso D.reflect = StrictMono.orderIsoOfSurjective f hf_mono hf_surj :=
    Subsingleton.elim _ _
  rw [atomEnum_def, heq]; rfl

end AtomEnumeration

/-! ### 3. Small AGP Lattices -/

section SmallAGP

private noncomputable def orderIsoOfSurjectiveLE {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : α → β) (hle : ∀ x y, f x ≤ f y ↔ x ≤ y) (hsurj : Function.Surjective f) : α ≃o β where
  toEquiv := Equiv.ofBijective f
    ⟨fun x y h ↦ le_antisymm ((hle x y).mp h.le) ((hle y x).mp h.symm.le), hsurj⟩
  map_rel_iff' := by intro x y; change f x ≤ f y ↔ x ≤ y; exact hle x y

/-- **Left-right inequality**: `LeftOf D a b → LeftOf D b c → b < a ⊔ c`. -/
theorem leftRight_inequality {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (D : PlanarOrderDiagram L) {a b c : L}
    (hab : Order.LeftOf D a b) (hbc : Order.LeftOf D b c) : b < a ⊔ c :=
  Order.czedli_leftRight_lt_sup D hab hbc

/-- Every atom-generated finite bounded lattice with `2` atoms is order-isomorphic (hence
lattice-isomorphic) to `Bool × Bool`. -/
theorem agp_two_atoms_orderIso_bool_prod {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hgen : IsAtomGenerated L) (hcard : Nat.card (atoms L) = 2) :
    Nonempty (L ≃o Bool × Bool) := by
  classical
  let _ : Fintype (atoms L) := Fintype.ofFinite _
  have hfcard : Fintype.card (atoms L) = 2 := by rw [← Nat.card_eq_fintype_card, hcard]
  let e : Fin 2 ≃ atoms L := (Fintype.equivFinOfCardEq hfcard).symm
  let a₁ : L := (e 0).1; let a₂ : L := (e 1).1
  have ha₁ : IsAtom a₁ := (e 0).2; have ha₂ : IsAtom a₂ := (e 1).2
  have hne : a₁ ≠ a₂ := fun h ↦ absurd (e.injective (Subtype.ext h)) (by decide)
  have hatoms : atoms L = {a₁, a₂} := by
    ext x
    refine ⟨fun hx ↦ ?_,
      fun h ↦ h.elim (· ▸ ha₁) (fun h' ↦ Set.mem_singleton_iff.mp h' ▸ ha₂)⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (e.symm ⟨x, hx⟩) with h0 | h1
    · exact Or.inl (congrArg Subtype.val ((e.apply_symm_apply ⟨x, hx⟩).symm.trans (congrArg e h0)))
    · exact Or.inr (Set.mem_singleton_iff.mpr
        (congrArg Subtype.val ((e.apply_symm_apply ⟨x, hx⟩).symm.trans (congrArg e h1))))
  have hsup : a₁ ⊔ a₂ = ⊤ := by
    simpa using sup_eq_top_of_atoms_subset hgen (s := {a₁, a₂}) (by simp [hatoms])
  have hsup' : a₂ ⊔ a₁ = ⊤ := sup_comm a₂ a₁ ▸ hsup
  have hi12 : a₁ ⊓ a₂ = ⊥ := ha₁.inf_eq_bot_of_ne ha₂ hne
  have hi21 : a₂ ⊓ a₁ = ⊥ := inf_comm a₂ a₁ ▸ hi12
  let S : Set L := {⊥, a₁, a₂, ⊤}
  let M : Sublattice L :=
    { carrier := S
      supClosed' := by
        rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> simp [S, hsup, hsup']
      infClosed' := by
        rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> simp [S, hi12, hi21] }
  have hM : M = ⊤ := (Order.sublatticeClosure_eq_top_iff.mp (isAtomGenerated_iff L |>.mp hgen)) M
    (by
      rw [hatoms]; rintro x (rfl | rfl)
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))])
  let f : Bool × Bool → L
    | (false, false) => ⊥ | (true, false) => a₁ | (false, true) => a₂ | (true, true) => ⊤
  have hf_le : ∀ p q : Bool × Bool, f p ≤ f q ↔ p ≤ q := by
    have hn12 : ¬ a₁ ≤ a₂ := isAntichain_atoms L ha₁ ha₂ hne
    have hn21 : ¬ a₂ ≤ a₁ := isAntichain_atoms L ha₂ ha₁ hne.symm
    have hn10 : ¬ a₁ ≤ ⊥ := fun h ↦ ha₁.ne_bot (le_bot_iff.mp h)
    have hn20 : ¬ a₂ ≤ ⊥ := fun h ↦ ha₂.ne_bot (le_bot_iff.mp h)
    have hnt1 : ¬ (⊤ : L) ≤ a₁ :=
      fun h ↦ ne_top_of_isAtom_of_isAtomGenerated hgen ha₁ (top_le_iff.mp h)
    have hnt2 : ¬ (⊤ : L) ≤ a₂ :=
      fun h ↦ ne_top_of_isAtom_of_isAtomGenerated hgen ha₂ (top_le_iff.mp h)
    have hnt0 : ¬ (⊤ : L) ≤ ⊥ := fun h ↦ ha₁.ne_bot (le_bot_iff.mp (le_top.trans h))
    rintro ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
    cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
      simp [f, hn12, hn21, hn10, hn20, hnt1, hnt2, hnt0]
  refine ⟨(orderIsoOfSurjectiveLE f hf_le fun x ↦ ?_).symm⟩
  have hxS : x ∈ S := by change x ∈ (M : Set L); rw [hM]; trivial
  rcases hxS with rfl | rfl | rfl | rfl
  exacts [⟨(false, false), rfl⟩, ⟨(true, false), rfl⟩, ⟨(false, true), rfl⟩, ⟨(true, true), rfl⟩]

private def boolProdL1 : Bool × Bool → ℕ
  | (false, false) => 0 | (true, false) => 1 | (false, true) => 2 | (true, true) => 3

private def boolProdL2 : Bool × Bool → ℕ
  | (false, false) => 0 | (false, true) => 1 | (true, false) => 2 | (true, true) => 3

/-- The four-element Boolean lattice `Bool × Bool` is a planar order. -/
theorem isPlanarOrder_bool_prod : Order.IsPlanarOrder (Bool × Bool) := by
  refine isPlanarOrder_of_twoRealizer (fun p ↦ (boolProdL1 p : ℝ)) (fun p ↦ (boolProdL2 p : ℝ))
    (Nat.cast_injective.comp ?_) (Nat.cast_injective.comp ?_) ?_
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [boolProdL1] at h ⊢
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [boolProdL2] at h ⊢
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Nat.cast_le]
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

private lemma isAtom_bool_prod_iff (p : Bool × Bool) :
    IsAtom p ↔ p = (true, false) ∨ p = (false, true) := by
  rcases p with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · exact iff_of_false (fun h ↦ h.ne_bot rfl) (by decide)
  · refine iff_of_true ⟨by decide, ?_⟩ (by decide)
    rintro ⟨c₁, c₂⟩ hlt
    rw [lt_iff_le_not_ge] at hlt
    cases c₁ <;> cases c₂ <;> first | rfl | exact absurd hlt (by decide)
  · refine iff_of_true ⟨by decide, ?_⟩ (by decide)
    rintro ⟨c₁, c₂⟩ hlt
    rw [lt_iff_le_not_ge] at hlt
    cases c₁ <;> cases c₂ <;> first | rfl | exact absurd hlt (by decide)
  · refine iff_of_false (fun h ↦ ?_) (by decide)
    have hbot := h.2 (true, false) (lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩)
    exact Bool.noConfusion (congrArg Prod.fst hbot)

/-- `Bool × Bool` has exactly `2` atoms. -/
theorem card_atoms_bool_prod : Nat.card (atoms (Bool × Bool)) = 2 := by
  let e : Fin 2 ≃ atoms (Bool × Bool) :=
    { toFun := fun i ↦ if i = 0 then ⟨(true, false), (isAtom_bool_prod_iff _).mpr (Or.inl rfl)⟩
        else ⟨(false, true), (isAtom_bool_prod_iff _).mpr (Or.inr rfl)⟩
      invFun := fun a ↦ if a.1 = (true, false) then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨p, hp⟩ ↦ by
        rcases (isAtom_bool_prod_iff p).mp hp with rfl | rfl <;> rfl }
  rw [Nat.card_congr e.symm, Nat.card_fin]

/-- `Bool × Bool` is atom-generated. -/
theorem isAtomGenerated_bool_prod : IsAtomGenerated (Bool × Bool) := by
  rw [isAtomGenerated_iff, Order.sublatticeClosure_eq_top_iff_forall_mem]
  have ha₁ : ((true, false) : Bool × Bool) ∈ Order.sublatticeClosure (atoms (Bool × Bool)) :=
    Order.subset_sublatticeClosure _ ((isAtom_bool_prod_iff _).mpr (Or.inl rfl))
  have ha₂ : ((false, true) : Bool × Bool) ∈ Order.sublatticeClosure (atoms (Bool × Bool)) :=
    Order.subset_sublatticeClosure _ ((isAtom_bool_prod_iff _).mpr (Or.inr rfl))
  rintro ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · exact (Order.sublatticeClosure (atoms (Bool × Bool))).inf_mem ha₁ ha₂
  · exact ha₂
  · exact ha₁
  · exact (Order.sublatticeClosure (atoms (Bool × Bool))).sup_mem ha₁ ha₂

private lemma atoms_eq_triple_of_card_three {L : Type*} [PartialOrder L] [BoundedOrder L]
    [Finite L] (D : PlanarOrderDiagram L) (hcard : Nat.card (atoms L) = 3) :
    atoms L = {atomEnum D ⟨0, by omega⟩, atomEnum D ⟨1, by omega⟩, atomEnum D ⟨2, by omega⟩} := by
  let i0 : Fin (Nat.card (atoms L)) := ⟨0, by omega⟩
  let i1 : Fin (Nat.card (atoms L)) := ⟨1, by omega⟩
  let i2 : Fin (Nat.card (atoms L)) := ⟨2, by omega⟩
  change atoms L = {atomEnum D i0, atomEnum D i1, atomEnum D i2}
  rw [← range_atomEnum D]
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
    · exact Or.inl (by rw [← hi, show i = i0 from Fin.ext h])
    · exact Or.inr (Or.inl (by rw [← hi, show i = i1 from Fin.ext h]))
    · exact Or.inr (Or.inr (by rw [← hi, show i = i2 from Fin.ext h]))
  · rintro (rfl | rfl | rfl); exacts [⟨i0, rfl⟩, ⟨i1, rfl⟩, ⟨i2, rfl⟩]

/-- In an atom-generated planar lattice with `3` atoms `a₁, a₂, a₃` ordered from left to right,
`a₁ ⊔ a₃ = ⊤`. -/
theorem agp_three_atoms_sup_eq_top_of_leftOf {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) {a₁ a₂ a₃ : L}
    (hatoms : atoms L = {a₁, a₂, a₃})
    (h12 : Order.LeftOf D a₁ a₂) (h23 : Order.LeftOf D a₂ a₃) : a₁ ⊔ a₃ = ⊤ := by
  classical
  have h123 : a₁ ⊔ a₂ ⊔ a₃ = ⊤ := by
    simpa [sup_assoc] using sup_eq_top_of_atoms_subset hgen (s := {a₁, a₂, a₃}) (by simp [hatoms])
  exact top_le_iff.mp (h123 ▸ sup_le (sup_le le_sup_left (leftRight_inequality D h12 h23).le)
    le_sup_right)

/-- Canonical `atomEnum` form of the 3-atom unit-join lemma: in a 3-atom AGP planar lattice, the
join of the leftmost atom and the rightmost atom is `⊤`. -/
theorem agp_three_atoms_sup_eq_top {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) (hcard : Nat.card (atoms L) = 3) :
    atomEnum D ⟨0, by omega⟩ ⊔ atomEnum D ⟨2, by omega⟩ = ⊤ := by
  refine agp_three_atoms_sup_eq_top_of_leftOf D hgen (a₂ := atomEnum D ⟨1, by omega⟩)
    (atoms_eq_triple_of_card_three D hcard) ?_ ?_
  · rw [leftOf_atomEnum_iff, Fin.mk_lt_mk]; omega
  · rw [leftOf_atomEnum_iff, Fin.mk_lt_mk]; omega

/-- Subset mask on `Fin 8` selecting the four isomorphism classes (`k = 0, 1, 2, 3`, of sizes
`5, 6, 7, 8`) of 3-atom AGP planar lattices. -/
def threeAtomMask (k : Fin 4) (x : Fin 8) : Bool :=
  match k with
  | 0 => x != 4 && x != 5 && x != 6
  | 1 => x != 4 && x != 6
  | 2 => x != 4
  | 3 => true

/-- Boolean order relation on `Fin 8` inducing the four 3-atom AGP lattice models. -/
def threeAtomLe8 (a b : Fin 8) : Bool :=
  a == 0 || b == 7 || a == b ||
    (b == 4 && a == 2) ||
    (b == 5 && (a == 1 || a == 2 || a == 4)) ||
    (b == 6 && (a == 2 || a == 3 || a == 4))

/-- Binary join operation on `Fin 8` for the `k`-th 3-atom AGP lattice model. -/
def threeAtomSup (k : Fin 4) (a b : Fin 8) : Fin 8 :=
  let s : Fin 8 :=
    if threeAtomLe8 a b then b
    else if threeAtomLe8 b a then a
    else if threeAtomLe8 a 5 && threeAtomLe8 b 5 then 5
    else if threeAtomLe8 a 6 && threeAtomLe8 b 6 then 6
    else 7
  match k with
  | 0 => if s == 4 || s == 5 || s == 6 then 7 else s
  | 1 => if s == 4 then 5 else if s == 6 then 7 else s
  | 2 => if s == 4 then 5 else s
  | 3 => s

/-- Binary meet operation on `Fin 8` for the `k`-th 3-atom AGP lattice model. -/
def threeAtomInf (k : Fin 4) (a b : Fin 8) : Fin 8 :=
  let m : Fin 8 :=
    if threeAtomLe8 a b then a
    else if threeAtomLe8 b a then b
    else if threeAtomLe8 4 a && threeAtomLe8 4 b then 4
    else if threeAtomLe8 2 a && threeAtomLe8 2 b then 2
    else 0
  if k == 3 then m else if m == 4 then 2 else if threeAtomMask k m then m else 0

/-- First linear extension `Fin 8 → ℕ` of `threeAtomLe8` realizing the 3-atom AGP planar
diagrams. -/
def threeAtomL1 : Fin 8 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 4 => 3 | 5 => 4 | 3 => 5 | 6 => 6 | 7 => 7

/-- Second linear extension `Fin 8 → ℕ` of `threeAtomLe8` realizing the 3-atom AGP planar
diagrams. -/
def threeAtomL2 : Fin 8 → ℕ
  | 0 => 0 | 3 => 1 | 2 => 2 | 4 => 3 | 6 => 4 | 1 => 5 | 5 => 6 | 7 => 7

/-- The four canonical finite lattice models (`k : Fin 4`, having `5, 6, 7, 8` elements)
representing all isomorphism classes of 3-atom AGP planar lattices. -/
@[ext]
structure ThreeAtomModel (k : Fin 4) where
  /-- Underlying code in `Fin 8`. -/
  val : Fin 8
  /-- Membership in the `k`-th model mask. -/
  prop : threeAtomMask k val = true
  deriving DecidableEq

namespace ThreeAtomModel

private lemma threeAtomLe8_refl (a : Fin 8) : threeAtomLe8 a a = true := by fin_cases a <;> decide
private lemma threeAtomLe8_trans (a : Fin 8) :
    ∀ b c : Fin 8, threeAtomLe8 a b = true → threeAtomLe8 b c = true →
      threeAtomLe8 a c = true := by fin_cases a <;> decide
private lemma threeAtomLe8_antisymm :
    ∀ a b : Fin 8, threeAtomLe8 a b = true → threeAtomLe8 b a = true → a = b := by decide

private lemma threeAtomMask_bot (k : Fin 4) : threeAtomMask k 0 = true := by fin_cases k <;> decide
private lemma threeAtomMask_top (k : Fin 4) : threeAtomMask k 7 = true := by fin_cases k <;> decide

private lemma threeAtomMask_sup (k : Fin 4) (a : Fin 8) :
    ∀ b : Fin 8, threeAtomMask k (threeAtomSup k a b) = true := by
  fin_cases k <;> fin_cases a <;> decide

private lemma threeAtomMask_inf (k : Fin 4) (a : Fin 8) :
    ∀ b : Fin 8, threeAtomMask k (threeAtomInf k a b) = true := by
  fin_cases k <;> fin_cases a <;> decide

private lemma threeAtomSup_le_left (k : Fin 4) (a : Fin 8) :
    ∀ b : Fin 8, threeAtomMask k a = true → threeAtomMask k b = true →
      threeAtomLe8 a (threeAtomSup k a b) = true := by
  fin_cases k <;> fin_cases a <;> decide

private lemma threeAtomSup_le_right (k : Fin 4) (a : Fin 8) :
    ∀ b : Fin 8, threeAtomMask k a = true → threeAtomMask k b = true →
      threeAtomLe8 b (threeAtomSup k a b) = true := by
  fin_cases k <;> fin_cases a <;> decide

private lemma threeAtomSup_least (k : Fin 4) (a : Fin 8) :
    ∀ b c : Fin 8, threeAtomMask k a = true → threeAtomMask k b = true →
      threeAtomMask k c = true → threeAtomLe8 a c = true → threeAtomLe8 b c = true →
      threeAtomLe8 (threeAtomSup k a b) c = true := by
  fin_cases k <;> fin_cases a <;> decide

private lemma threeAtomInf_le_left (k : Fin 4) (a : Fin 8) :
    ∀ b : Fin 8, threeAtomMask k a = true → threeAtomMask k b = true →
      threeAtomLe8 (threeAtomInf k a b) a = true := by
  fin_cases k <;> fin_cases a <;> decide

private lemma threeAtomInf_le_right (k : Fin 4) (a : Fin 8) :
    ∀ b : Fin 8, threeAtomMask k a = true → threeAtomMask k b = true →
      threeAtomLe8 (threeAtomInf k a b) b = true := by
  fin_cases k <;> fin_cases a <;> decide

private lemma threeAtomInf_greatest (k : Fin 4) (a : Fin 8) :
    ∀ b c : Fin 8, threeAtomMask k a = true → threeAtomMask k b = true →
      threeAtomMask k c = true → threeAtomLe8 a b = true → threeAtomLe8 a c = true →
      threeAtomLe8 a (threeAtomInf k b c) = true := by
  fin_cases k <;> fin_cases a <;> decide

instance instFintype (k : Fin 4) : Fintype (ThreeAtomModel k) :=
  Fintype.ofEquiv {x : Fin 8 // threeAtomMask k x = true}
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Induced lattice structure on `ThreeAtomModel k`. -/
instance instLattice (k : Fin 4) : Lattice (ThreeAtomModel k) where
  le x y := threeAtomLe8 x.val y.val = true
  le_refl x := by exact threeAtomLe8_refl x.val
  le_trans x y z := by exact threeAtomLe8_trans x.val y.val z.val
  le_antisymm x y h1 h2 := by exact ThreeAtomModel.ext (threeAtomLe8_antisymm x.val y.val h1 h2)
  sup x y := ⟨threeAtomSup k x.val y.val, by exact threeAtomMask_sup k x.val y.val⟩
  le_sup_left x y := by exact threeAtomSup_le_left k x.val y.val x.prop y.prop
  le_sup_right x y := by exact threeAtomSup_le_right k x.val y.val x.prop y.prop
  sup_le x y z := by exact threeAtomSup_least k x.val y.val z.val x.prop y.prop z.prop
  inf x y := ⟨threeAtomInf k x.val y.val, by exact threeAtomMask_inf k x.val y.val⟩
  inf_le_left x y := by exact threeAtomInf_le_left k x.val y.val x.prop y.prop
  inf_le_right x y := by exact threeAtomInf_le_right k x.val y.val x.prop y.prop
  le_inf x y z := by exact threeAtomInf_greatest k x.val y.val z.val x.prop y.prop z.prop

/-- Bounded order structure on `ThreeAtomModel k` with `⊥ = 0` and `⊤ = 7`. -/
instance instBoundedOrder (k : Fin 4) : BoundedOrder (ThreeAtomModel k) where
  bot := ⟨0, by exact threeAtomMask_bot k⟩
  bot_le x := by exact (by decide : ∀ a : Fin 8, threeAtomLe8 0 a = true) x.val
  top := ⟨7, by exact threeAtomMask_top k⟩
  le_top x := by exact (by decide : ∀ a : Fin 8, threeAtomLe8 a 7 = true) x.val

@[simp, grind =]
theorem le_iff (k : Fin 4) (x y : ThreeAtomModel k) :
    x ≤ y ↔ threeAtomLe8 x.val y.val = true := by rfl

@[simp, grind =]
theorem bot_val (k : Fin 4) : (⊥ : ThreeAtomModel k).val = 0 := by rfl

@[simp, grind =]
theorem top_val (k : Fin 4) : (⊤ : ThreeAtomModel k).val = 7 := by rfl

@[simp, grind =]
theorem sup_val (k : Fin 4) (x y : ThreeAtomModel k) :
    (x ⊔ y).val = threeAtomSup k x.val y.val := by rfl

@[simp, grind =]
theorem inf_val (k : Fin 4) (x y : ThreeAtomModel k) :
    (x ⊓ y).val = threeAtomInf k x.val y.val := by rfl

/-- Cardinality of `ThreeAtomModel k` is `k.1 + 5` (`5, 6, 7, 8`). -/
theorem card_eq (k : Fin 4) : Nat.card (ThreeAtomModel k) = k.1 + 5 := by
  rw [Nat.card_eq_fintype_card]; fin_cases k <;> decide

end ThreeAtomModel

private lemma threeAtomL1_injective : Function.Injective threeAtomL1 := by decide
private lemma threeAtomL2_injective : Function.Injective threeAtomL2 := by decide

private lemma threeAtomLe8_iff_realizer :
    ∀ a b : Fin 8, threeAtomLe8 a b = true ↔
      threeAtomL1 a ≤ threeAtomL1 b ∧ threeAtomL2 a ≤ threeAtomL2 b := by decide

/-- Explicit straight-line planar order diagram on each `ThreeAtomModel k` (`k : Fin 4`). -/
noncomputable def threeAtomPlanarDiagram (k : Fin 4) :
    Order.PlanarOrderDiagram (ThreeAtomModel k) :=
  planarDiagramOfTwoRealizer (fun x ↦ (threeAtomL1 x.val : ℝ)) (fun x ↦ (threeAtomL2 x.val : ℝ))
    (by exact Nat.cast_injective.comp (threeAtomL1_injective.comp fun _ _ h ↦ ThreeAtomModel.ext h))
    (by exact Nat.cast_injective.comp (threeAtomL2_injective.comp fun _ _ h ↦ ThreeAtomModel.ext h))
    (fun x y ↦ by simp [Nat.cast_le, threeAtomLe8_iff_realizer])

/-- Every `ThreeAtomModel k` is a planar lattice. -/
theorem isPlanarOrder_threeAtomModel (k : Fin 4) : Order.IsPlanarOrder (ThreeAtomModel k) :=
  ⟨threeAtomPlanarDiagram k⟩

/-- An element of `ThreeAtomModel k` is an atom iff its underlying code in `Fin 8` is `1`, `2`,
or `3`. -/
theorem isAtom_threeAtomModel_iff (k : Fin 4) (x : ThreeAtomModel k) :
    IsAtom x ↔ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by
  let a₂ : ThreeAtomModel k := ⟨2, by fin_cases k <;> decide⟩
  rcases x with ⟨v, hv⟩
  simp only []
  fin_cases v
  · exact iff_of_false (fun h ↦ h.ne_bot (ThreeAtomModel.ext rfl)) (by simp)
  · refine iff_of_true ⟨fun h ↦ by have e := congrArg ThreeAtomModel.val h; simp at e, ?_⟩ (by simp)
    rintro ⟨u, hu⟩ hlt
    have hle : threeAtomLe8 u 1 = true := hlt.le
    have hnge : ¬ threeAtomLe8 1 u = true := hlt.not_ge
    fin_cases u <;> first | exact ThreeAtomModel.ext rfl | exact absurd hle (by decide) |
      exact absurd rfl hnge
  · refine iff_of_true ⟨fun h ↦ by have e := congrArg ThreeAtomModel.val h; simp at e, ?_⟩ (by simp)
    rintro ⟨u, hu⟩ hlt
    have hle : threeAtomLe8 u 2 = true := hlt.le
    have hnge : ¬ threeAtomLe8 2 u = true := hlt.not_ge
    fin_cases u <;> first | exact ThreeAtomModel.ext rfl | exact absurd hle (by decide) |
      exact absurd rfl hnge
  · refine iff_of_true ⟨fun h ↦ by have e := congrArg ThreeAtomModel.val h; simp at e, ?_⟩ (by simp)
    rintro ⟨u, hu⟩ hlt
    have hle : threeAtomLe8 u 3 = true := hlt.le
    have hnge : ¬ threeAtomLe8 3 u = true := hlt.not_ge
    fin_cases u <;> first | exact ThreeAtomModel.ext rfl | exact absurd hle (by decide) |
      exact absurd rfl hnge
  · refine iff_of_false (fun h ↦ ?_) (by simp)
    have hbot := congrArg ThreeAtomModel.val (h.2 a₂ (lt_iff_le_not_ge.mpr ⟨rfl, Bool.noConfusion⟩))
    simp [a₂] at hbot
  · refine iff_of_false (fun h ↦ ?_) (by simp)
    have hbot := congrArg ThreeAtomModel.val (h.2 a₂ (lt_iff_le_not_ge.mpr ⟨rfl, Bool.noConfusion⟩))
    simp [a₂] at hbot
  · refine iff_of_false (fun h ↦ ?_) (by simp)
    have hbot := congrArg ThreeAtomModel.val (h.2 a₂ (lt_iff_le_not_ge.mpr ⟨rfl, Bool.noConfusion⟩))
    simp [a₂] at hbot
  · refine iff_of_false (fun h ↦ ?_) (by simp)
    have hbot := congrArg ThreeAtomModel.val (h.2 a₂ (lt_iff_le_not_ge.mpr ⟨rfl, Bool.noConfusion⟩))
    simp [a₂] at hbot

/-- Every `ThreeAtomModel k` has exactly `3` atoms. -/
theorem card_atoms_threeAtomModel (k : Fin 4) : Nat.card (atoms (ThreeAtomModel k)) = 3 := by
  have hm1 : threeAtomMask k 1 = true := by fin_cases k <;> decide
  have hm2 : threeAtomMask k 2 = true := by fin_cases k <;> decide
  have hm3 : threeAtomMask k 3 = true := by fin_cases k <;> decide
  let a₁ : atoms (ThreeAtomModel k) :=
    ⟨⟨1, hm1⟩, (isAtom_threeAtomModel_iff k ⟨1, hm1⟩).mpr (Or.inl rfl)⟩
  let a₂ : atoms (ThreeAtomModel k) :=
    ⟨⟨2, hm2⟩, (isAtom_threeAtomModel_iff k ⟨2, hm2⟩).mpr (Or.inr (Or.inl rfl))⟩
  let a₃ : atoms (ThreeAtomModel k) :=
    ⟨⟨3, hm3⟩, (isAtom_threeAtomModel_iff k ⟨3, hm3⟩).mpr (Or.inr (Or.inr rfl))⟩
  let e : Fin 3 ≃ atoms (ThreeAtomModel k) :=
    { toFun := fun | 0 => a₁ | 1 => a₂ | 2 => a₃
      invFun := fun a ↦ if a.1.val = 1 then 0 else if a.1.val = 2 then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases (isAtom_threeAtomModel_iff k x).mp hx with h | h | h <;>
          exact Subtype.ext (ThreeAtomModel.ext (by simp [a₁, a₂, a₃, h])) }
  rw [Nat.card_congr e.symm, Nat.card_fin]

/-- Every `ThreeAtomModel k` is atom-generated. -/
theorem isAtomGenerated_threeAtomModel (k : Fin 4) : IsAtomGenerated (ThreeAtomModel k) := by
  rw [isAtomGenerated_iff, Order.sublatticeClosure_eq_top_iff_forall_mem]
  have hm1 : threeAtomMask k 1 = true := by fin_cases k <;> decide
  have hm2 : threeAtomMask k 2 = true := by fin_cases k <;> decide
  have hm3 : threeAtomMask k 3 = true := by fin_cases k <;> decide
  let C := Order.sublatticeClosure (atoms (ThreeAtomModel k))
  let x₁ : ThreeAtomModel k := ⟨1, hm1⟩
  let x₂ : ThreeAtomModel k := ⟨2, hm2⟩
  let x₃ : ThreeAtomModel k := ⟨3, hm3⟩
  have h1 : x₁ ∈ C :=
    Order.subset_sublatticeClosure _ ((isAtom_threeAtomModel_iff k x₁).mpr (Or.inl rfl))
  have h2 : x₂ ∈ C :=
    Order.subset_sublatticeClosure _ ((isAtom_threeAtomModel_iff k x₂).mpr (Or.inr (Or.inl rfl)))
  have h3 : x₃ ∈ C :=
    Order.subset_sublatticeClosure _ ((isAtom_threeAtomModel_iff k x₃).mpr (Or.inr (Or.inr rfl)))
  rintro ⟨v, hv⟩
  fin_cases k <;> fin_cases v <;> try exact absurd hv Bool.noConfusion
  all_goals first
    | exact show x₁ ⊓ x₂ ∈ C from C.inf_mem h1 h2
    | exact h1
    | exact h2
    | exact h3
    | exact show (x₁ ⊔ x₂) ⊓ (x₂ ⊔ x₃) ∈ C from C.inf_mem (C.sup_mem h1 h2) (C.sup_mem h2 h3)
    | exact show x₁ ⊔ x₂ ∈ C from C.sup_mem h1 h2
    | exact show x₂ ⊔ x₃ ∈ C from C.sup_mem h2 h3
    | exact show x₁ ⊔ x₃ ∈ C from C.sup_mem h1 h3

private def threeAtomArr {L : Type*} [Lattice L] [BoundedOrder L] (a₁ a₂ a₃ : L) : Fin 8 → L
  | 0 => ⊥ | 1 => a₁ | 2 => a₂ | 3 => a₃
  | 4 => (a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃) | 5 => a₁ ⊔ a₂ | 6 => a₂ ⊔ a₃ | 7 => ⊤

private lemma fin8_cases : ∀ i : Fin 8,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide

private lemma agp_three_atoms_mem_range {L : Type*} [Lattice L] [BoundedOrder L]
    (hgen : IsAtomGenerated L) {a₁ a₂ a₃ : L}
    (ha₁ : IsAtom a₁) (ha₂ : IsAtom a₂) (ha₃ : IsAtom a₃)
    (hatoms : atoms L = {a₁, a₂, a₃}) (h13_top : a₁ ⊔ a₃ = ⊤) (x : L) :
    x ∈ Set.range (threeAtomArr a₁ a₂ a₃) := by
  let arr := threeAtomArr a₁ a₂ a₃
  have ha₂_b : a₂ ≤ (a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃) := le_inf le_sup_right le_sup_left
  have hu3 : (a₁ ⊔ a₂) ⊔ a₃ = ⊤ := by
    calc (a₁ ⊔ a₂) ⊔ a₃ = a₂ ⊔ (a₁ ⊔ a₃) := by ac_rfl
    _ = ⊤ := by rw [h13_top, sup_top_eq]
  have hv1 : a₁ ⊔ (a₂ ⊔ a₃) = ⊤ := by
    calc a₁ ⊔ (a₂ ⊔ a₃) = a₂ ⊔ (a₁ ⊔ a₃) := by ac_rfl
    _ = ⊤ := by rw [h13_top, sup_top_eq]
  have huv : (a₁ ⊔ a₂) ⊔ (a₂ ⊔ a₃) = ⊤ :=
    top_le_iff.mp (hu3 ▸ sup_le le_sup_left (le_sup_right.trans le_sup_right))
  have hb1 : a₁ ⊔ ((a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃)) = a₁ ⊔ a₂ :=
    le_antisymm (sup_le le_sup_left inf_le_left) (sup_le le_sup_left (ha₂_b.trans le_sup_right))
  have hb3 : a₃ ⊔ ((a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃)) = a₂ ⊔ a₃ :=
    le_antisymm (sup_le le_sup_right inf_le_right) (sup_le (ha₂_b.trans le_sup_right) le_sup_left)
  have hsup_lt : ∀ {i j : Fin 8}, i < j → ∃ m : Fin 8, arr i ⊔ arr j = arr m := fun {i j} hij ↦ by
    rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨j, bot_sup_eq _⟩
    · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hij (by decide)
      exacts [⟨5, rfl⟩, ⟨7, h13_top⟩, ⟨5, hb1⟩, ⟨5, sup_eq_right.mpr le_sup_left⟩,
        ⟨7, hv1⟩, ⟨7, sup_top_eq _⟩]
    · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hij (by decide)
      exacts [⟨6, rfl⟩, ⟨4, sup_eq_right.mpr ha₂_b⟩, ⟨5, sup_eq_right.mpr le_sup_right⟩,
        ⟨6, sup_eq_right.mpr le_sup_left⟩, ⟨7, sup_top_eq _⟩]
    · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hij (by decide)
      exacts [⟨6, hb3⟩, ⟨7, sup_comm a₃ (a₁ ⊔ a₂) ▸ hu3⟩, ⟨6, sup_eq_right.mpr le_sup_right⟩,
        ⟨7, sup_top_eq _⟩]
    · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hij (by decide)
      exacts [⟨5, sup_eq_right.mpr inf_le_left⟩, ⟨6, sup_eq_right.mpr inf_le_right⟩,
        ⟨7, sup_top_eq _⟩]
    · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hij (by decide)
      exacts [⟨7, huv⟩, ⟨7, sup_top_eq _⟩]
    · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hij (by decide)
      exact ⟨7, sup_top_eq _⟩
    · exact absurd hij (by omega)
  have hatom_inf : ∀ (i : Fin 8) (hi : IsAtom (arr i)) (y : L),
      ∃ m : Fin 8, arr i ⊓ y = arr m := fun i hi _ ↦
    (hi.le_iff.mp inf_le_left).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨i, h⟩
  have hinf_lt : ∀ {i j : Fin 8}, i < j → ∃ m : Fin 8, arr i ⊓ arr j = arr m := fun {i j} hij ↦ by
    rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, bot_inf_eq _⟩
    · exact hatom_inf 1 ha₁ _
    · exact hatom_inf 2 ha₂ _
    · exact hatom_inf 3 ha₃ _
    · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hij (by decide)
      exacts [⟨4, inf_eq_left.mpr inf_le_left⟩, ⟨4, inf_eq_left.mpr inf_le_right⟩,
        ⟨4, inf_top_eq _⟩]
    · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hij (by decide)
      exacts [⟨4, rfl⟩, ⟨5, inf_top_eq _⟩]
    · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hij (by decide)
      exact ⟨6, inf_top_eq _⟩
    · exact absurd hij (by omega)
  let M : Sublattice L :=
    { carrier := Set.range arr
      supClosed' := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; rcases lt_trichotomy i j with hij | rfl | hji
        · obtain ⟨m, hm⟩ := hsup_lt hij; exact ⟨m, hm.symm⟩
        · exact ⟨i, (sup_idem _).symm⟩
        · obtain ⟨m, hm⟩ := hsup_lt hji; exact ⟨m, (sup_comm (arr i) (arr j) ▸ hm).symm⟩
      infClosed' := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; rcases lt_trichotomy i j with hij | rfl | hji
        · obtain ⟨m, hm⟩ := hinf_lt hij; exact ⟨m, hm.symm⟩
        · exact ⟨i, (inf_idem _).symm⟩
        · obtain ⟨m, hm⟩ := hinf_lt hji; exact ⟨m, (inf_comm (arr i) (arr j) ▸ hm).symm⟩ }
  have hM : M = ⊤ := (Order.sublatticeClosure_eq_top_iff.mp (isAtomGenerated_iff L |>.mp hgen)) M
    (by rw [hatoms]; rintro z (rfl | rfl | rfl); exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
  exact (hM ▸ Sublattice.mem_top x : x ∈ M)

private lemma threeAtomArr_le_iff_guarded {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hgen : IsAtomGenerated L) {a₁ a₂ a₃ : L}
    (ha₁ : IsAtom a₁) (ha₂ : IsAtom a₂) (ha₃ : IsAtom a₃)
    (h12 : a₁ ≠ a₂) (h23 : a₂ ≠ a₃) (h13 : a₁ ≠ a₃) (h13_top : a₁ ⊔ a₃ = ⊤)
    {i j : Fin 8}
    (hu : i = 4 ∨ j = 4 ∨ i = 5 ∨ j = 5 → a₁ ⊔ a₂ ≠ ⊤)
    (hv : i = 4 ∨ j = 4 ∨ i = 6 ∨ j = 6 → a₂ ⊔ a₃ ≠ ⊤)
    (hb : i = 4 ∨ j = 4 → (a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃) ≠ a₂) :
    threeAtomArr a₁ a₂ a₃ i ≤ threeAtomArr a₁ a₂ a₃ j ↔ threeAtomLe8 i j = true := by
  have ha₂_b : a₂ ≤ (a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃) := le_inf le_sup_right le_sup_left
  have hu3 : (a₁ ⊔ a₂) ⊔ a₃ = ⊤ := by
    calc (a₁ ⊔ a₂) ⊔ a₃ = a₂ ⊔ (a₁ ⊔ a₃) := by ac_rfl
    _ = ⊤ := by rw [h13_top, sup_top_eq]
  have hv1 : (a₂ ⊔ a₃) ⊔ a₁ = ⊤ := by
    calc (a₂ ⊔ a₃) ⊔ a₁ = a₂ ⊔ (a₁ ⊔ a₃) := by ac_rfl
    _ = ⊤ := by rw [h13_top, sup_top_eq]
  have hn_a3u : a₁ ⊔ a₂ ≠ ⊤ → ¬ a₃ ≤ a₁ ⊔ a₂ :=
    fun hnt h ↦ hnt (top_le_iff.mp (hu3 ▸ sup_le le_rfl h))
  have hn_a1v : a₂ ⊔ a₃ ≠ ⊤ → ¬ a₁ ≤ a₂ ⊔ a₃ :=
    fun hnt h ↦ hnt (top_le_iff.mp (hv1 ▸ sup_le le_rfl h))
  have hn12 := isAntichain_atoms L ha₁ ha₂ h12; have hn21 := isAntichain_atoms L ha₂ ha₁ h12.symm
  have hn23 := isAntichain_atoms L ha₂ ha₃ h23; have hn32 := isAntichain_atoms L ha₃ ha₂ h23.symm
  have hn13 := isAntichain_atoms L ha₁ ha₃ h13; have hn31 := isAntichain_atoms L ha₃ ha₁ h13.symm
  have hn1t := ne_top_of_isAtom_of_isAtomGenerated hgen ha₁
  have hn2t := ne_top_of_isAtom_of_isAtomGenerated hgen ha₂
  have hn3t := ne_top_of_isAtom_of_isAtomGenerated hgen ha₃
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true bot_le (by fin_cases j <;> rfl)
  · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [iff_of_false (fun h ↦ ha₁.ne_bot (le_bot_iff.mp h)) Bool.noConfusion,
      iff_of_true le_rfl rfl, iff_of_false hn12 Bool.noConfusion,
      iff_of_false hn13 Bool.noConfusion,
      iff_of_false (fun h ↦ hn_a1v (hv (Or.inr (Or.inl rfl))) (h.trans inf_le_right))
        Bool.noConfusion,
      iff_of_true le_sup_left rfl,
      iff_of_false (hn_a1v (hv (Or.inr (Or.inr (Or.inr rfl))))) Bool.noConfusion,
      iff_of_true le_top rfl]
  · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [iff_of_false (fun h ↦ ha₂.ne_bot (le_bot_iff.mp h)) Bool.noConfusion,
      iff_of_false hn21 Bool.noConfusion, iff_of_true le_rfl rfl,
      iff_of_false hn23 Bool.noConfusion, iff_of_true ha₂_b rfl, iff_of_true le_sup_right rfl,
      iff_of_true le_sup_left rfl, iff_of_true le_top rfl]
  · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [iff_of_false (fun h ↦ ha₃.ne_bot (le_bot_iff.mp h)) Bool.noConfusion,
      iff_of_false hn31 Bool.noConfusion, iff_of_false hn32 Bool.noConfusion,
      iff_of_true le_rfl rfl,
      iff_of_false (fun h ↦ hn_a3u (hu (Or.inr (Or.inl rfl))) (h.trans inf_le_left))
        Bool.noConfusion,
      iff_of_false (hn_a3u (hu (Or.inr (Or.inr (Or.inr rfl))))) Bool.noConfusion,
      iff_of_true le_sup_right rfl, iff_of_true le_top rfl]
  · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [iff_of_false (fun h ↦ ha₂.ne_bot (le_bot_iff.mp (ha₂_b.trans h))) Bool.noConfusion,
      iff_of_false (fun h ↦ hn21 (ha₂_b.trans h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hb (Or.inl rfl) (le_antisymm h ha₂_b)) Bool.noConfusion,
      iff_of_false (fun h ↦ hn23 (ha₂_b.trans h)) Bool.noConfusion,
      iff_of_true le_rfl rfl, iff_of_true inf_le_left rfl, iff_of_true inf_le_right rfl,
      iff_of_true le_top rfl]
  · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [iff_of_false (fun h ↦ ha₁.ne_bot (le_bot_iff.mp (le_sup_left.trans h)))
        Bool.noConfusion,
      iff_of_false (fun h ↦ hn21 (le_sup_right.trans h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hn12 (le_sup_left.trans h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hn13 (le_sup_left.trans h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hn_a1v (hv (Or.inr (Or.inl rfl)))
        (le_sup_left.trans (h.trans inf_le_right))) Bool.noConfusion,
      iff_of_true le_rfl rfl,
      iff_of_false (fun h ↦ hn_a1v (hv (Or.inr (Or.inr (Or.inr rfl)))) (le_sup_left.trans h))
        Bool.noConfusion,
      iff_of_true le_top rfl]
  · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [iff_of_false (fun h ↦ ha₂.ne_bot (le_bot_iff.mp (le_sup_left.trans h)))
        Bool.noConfusion,
      iff_of_false (fun h ↦ hn21 (le_sup_left.trans h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hn32 (le_sup_right.trans h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hn23 (le_sup_left.trans h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hn_a3u (hu (Or.inr (Or.inl rfl)))
        (le_sup_right.trans (h.trans inf_le_left))) Bool.noConfusion,
      iff_of_false (fun h ↦ hn_a3u (hu (Or.inr (Or.inr (Or.inr rfl)))) (le_sup_right.trans h))
        Bool.noConfusion,
      iff_of_true le_rfl rfl, iff_of_true le_top rfl]
  · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [iff_of_false (fun h ↦ ha₁.ne_bot (le_bot_iff.mp (le_top.trans h))) Bool.noConfusion,
      iff_of_false (fun h ↦ hn1t (top_le_iff.mp h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hn2t (top_le_iff.mp h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hn3t (top_le_iff.mp h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hu (Or.inr (Or.inl rfl)) (top_le_iff.mp (h.trans inf_le_left)))
        Bool.noConfusion,
      iff_of_false (fun h ↦ hu (Or.inr (Or.inr (Or.inr rfl))) (top_le_iff.mp h)) Bool.noConfusion,
      iff_of_false (fun h ↦ hv (Or.inr (Or.inr (Or.inr rfl))) (top_le_iff.mp h)) Bool.noConfusion,
      iff_of_true le_rfl rfl]

private lemma agp_three_atoms_iso_of_atoms {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hgen : IsAtomGenerated L) {a₁ a₂ a₃ : L}
    (ha₁ : IsAtom a₁) (ha₂ : IsAtom a₂) (ha₃ : IsAtom a₃)
    (h12 : a₁ ≠ a₂) (h23 : a₂ ≠ a₃) (h13 : a₁ ≠ a₃)
    (hatoms : atoms L = {a₁, a₂, a₃}) (h13_top : a₁ ⊔ a₃ = ⊤)
    (h_not_u_top_only : ¬ (a₁ ⊔ a₂ = ⊤ ∧ a₂ ⊔ a₃ ≠ ⊤)) :
    ∃ k : Fin 4, Nonempty (L ≃o ThreeAtomModel k) := by
  have no456 : ∀ {x : ThreeAtomModel 0}, x.val ≠ 4 ∧ x.val ≠ 5 ∧ x.val ≠ 6 := fun {x} ↦ by
    rcases x with ⟨v, hv⟩; fin_cases v <;> simp [threeAtomMask] at hv ⊢
  have no46 : ∀ {x : ThreeAtomModel 1}, x.val ≠ 4 ∧ x.val ≠ 6 := fun {x} ↦ by
    rcases x with ⟨v, hv⟩; fin_cases v <;> simp [threeAtomMask] at hv ⊢
  have no4 : ∀ {x : ThreeAtomModel 2}, x.val ≠ 4 := fun {x} ↦ by
    rcases x with ⟨v, hv⟩; fin_cases v <;> simp [threeAtomMask] at hv ⊢
  by_cases hu_top : a₁ ⊔ a₂ = ⊤
  · have hv_top : a₂ ⊔ a₃ = ⊤ := Classical.not_not.mp fun hv ↦ h_not_u_top_only ⟨hu_top, hv⟩
    refine ⟨0, ⟨(orderIsoOfSurjectiveLE (fun x : ThreeAtomModel 0 ↦ threeAtomArr a₁ a₂ a₃ x.val)
      (fun x y ↦ threeAtomArr_le_iff_guarded hgen ha₁ ha₂ ha₃ h12 h23 h13 h13_top
        (fun h ↦ h.elim (fun e ↦ (no456.1 e).elim) fun h' ↦ h'.elim (fun e ↦ (no456.1 e).elim)
          fun h'' ↦ h''.elim (fun e ↦ (no456.2.1 e).elim) fun e ↦ (no456.2.1 e).elim)
        (fun h ↦ h.elim (fun e ↦ (no456.1 e).elim) fun h' ↦ h'.elim (fun e ↦ (no456.1 e).elim)
          fun h'' ↦ h''.elim (fun e ↦ (no456.2.2 e).elim) fun e ↦ (no456.2.2 e).elim)
        (fun h ↦ h.elim (fun e ↦ (no456.1 e).elim) fun e ↦ (no456.1 e).elim))
      fun z ↦ ?_).symm⟩⟩
    obtain ⟨m, rfl⟩ := agp_three_atoms_mem_range hgen ha₁ ha₂ ha₃ hatoms h13_top z
    fin_cases m
    exacts [⟨⟨0, rfl⟩, rfl⟩, ⟨⟨1, rfl⟩, rfl⟩, ⟨⟨2, rfl⟩, rfl⟩, ⟨⟨3, rfl⟩, rfl⟩,
      ⟨⟨7, rfl⟩, by simp [threeAtomArr, hu_top, hv_top]⟩, ⟨⟨7, rfl⟩, hu_top.symm⟩,
      ⟨⟨7, rfl⟩, hv_top.symm⟩, ⟨⟨7, rfl⟩, rfl⟩]
  · by_cases hv_top : a₂ ⊔ a₃ = ⊤
    · refine ⟨1, ⟨(orderIsoOfSurjectiveLE (fun x : ThreeAtomModel 1 ↦ threeAtomArr a₁ a₂ a₃ x.val)
        (fun x y ↦ threeAtomArr_le_iff_guarded hgen ha₁ ha₂ ha₃ h12 h23 h13 h13_top
          (fun _ ↦ hu_top)
          (fun h ↦ h.elim (fun e ↦ (no46.1 e).elim) fun h' ↦ h'.elim (fun e ↦ (no46.1 e).elim)
            fun h'' ↦ h''.elim (fun e ↦ (no46.2 e).elim) fun e ↦ (no46.2 e).elim)
          (fun h ↦ h.elim (fun e ↦ (no46.1 e).elim) fun e ↦ (no46.1 e).elim))
        fun z ↦ ?_).symm⟩⟩
      obtain ⟨m, rfl⟩ := agp_three_atoms_mem_range hgen ha₁ ha₂ ha₃ hatoms h13_top z
      fin_cases m
      exacts [⟨⟨0, rfl⟩, rfl⟩, ⟨⟨1, rfl⟩, rfl⟩, ⟨⟨2, rfl⟩, rfl⟩, ⟨⟨3, rfl⟩, rfl⟩,
        ⟨⟨5, rfl⟩, by simp [threeAtomArr, hv_top]⟩, ⟨⟨5, rfl⟩, rfl⟩,
        ⟨⟨7, rfl⟩, hv_top.symm⟩, ⟨⟨7, rfl⟩, rfl⟩]
    · by_cases hb_eq : (a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃) = a₂
      · refine ⟨2, ⟨(orderIsoOfSurjectiveLE
          (fun x : ThreeAtomModel 2 ↦ threeAtomArr a₁ a₂ a₃ x.val)
          (fun x y ↦ threeAtomArr_le_iff_guarded hgen ha₁ ha₂ ha₃ h12 h23 h13 h13_top
            (fun _ ↦ hu_top) (fun _ ↦ hv_top)
            (fun h ↦ h.elim (fun e ↦ (no4 e).elim) fun e ↦ (no4 e).elim))
          fun z ↦ ?_).symm⟩⟩
        obtain ⟨m, rfl⟩ := agp_three_atoms_mem_range hgen ha₁ ha₂ ha₃ hatoms h13_top z
        fin_cases m
        exacts [⟨⟨0, rfl⟩, rfl⟩, ⟨⟨1, rfl⟩, rfl⟩, ⟨⟨2, rfl⟩, rfl⟩, ⟨⟨3, rfl⟩, rfl⟩,
          ⟨⟨2, rfl⟩, hb_eq.symm⟩, ⟨⟨5, rfl⟩, rfl⟩, ⟨⟨6, rfl⟩, rfl⟩, ⟨⟨7, rfl⟩, rfl⟩]
      · refine ⟨3, ⟨(orderIsoOfSurjectiveLE
          (fun x : ThreeAtomModel 3 ↦ threeAtomArr a₁ a₂ a₃ x.val)
          (fun x y ↦ threeAtomArr_le_iff_guarded hgen ha₁ ha₂ ha₃ h12 h23 h13 h13_top
            (fun _ ↦ hu_top) (fun _ ↦ hv_top) (fun _ ↦ hb_eq))
          fun z ↦ ?_).symm⟩⟩
        obtain ⟨m, rfl⟩ := agp_three_atoms_mem_range hgen ha₁ ha₂ ha₃ hatoms h13_top z
        exact ⟨⟨m, rfl⟩, rfl⟩

/-- **Four-case classification of 3-atom AGP planar lattices**: every finite bounded atom-generated
planar lattice `L` with `3` atoms is order-isomorphic (hence lattice-isomorphic) to
`ThreeAtomModel k` for a unique `k : Fin 4`, and `Nat.card L ∈ ({5, 6, 7, 8} : Set ℕ)`. -/
theorem agp_three_atoms_classification {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) (hcard : Nat.card (atoms L) = 3) :
    (∃! k : Fin 4, Nonempty (L ≃o ThreeAtomModel k)) ∧
      Nat.card L ∈ ({5, 6, 7, 8} : Set ℕ) := by
  let a₁ := atomEnum D ⟨0, by omega⟩
  let a₂ := atomEnum D ⟨1, by omega⟩
  let a₃ := atomEnum D ⟨2, by omega⟩
  have ha₁ := isAtom_atomEnum D ⟨0, by omega⟩
  have ha₂ := isAtom_atomEnum D ⟨1, by omega⟩
  have ha₃ := isAtom_atomEnum D ⟨2, by omega⟩
  have h12 : a₁ ≠ a₂ := fun h ↦ by have e := congrArg Fin.val ((atomEnum_inj D).mp h); simp at e
  have h23 : a₂ ≠ a₃ := fun h ↦ by have e := congrArg Fin.val ((atomEnum_inj D).mp h); simp at e
  have h13 : a₁ ≠ a₃ := fun h ↦ by have e := congrArg Fin.val ((atomEnum_inj D).mp h); simp at e
  have hatoms := atoms_eq_triple_of_card_three D hcard
  have h13_top := agp_three_atoms_sup_eq_top D hgen hcard
  have hex_iso : ∃ k : Fin 4, Nonempty (L ≃o ThreeAtomModel k) := by
    by_cases hswap : a₁ ⊔ a₂ = ⊤ ∧ a₂ ⊔ a₃ ≠ ⊤
    · have hatoms' : atoms L = {a₃, a₂, a₁} := by
        ext x; rw [hatoms]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact agp_three_atoms_iso_of_atoms hgen ha₃ ha₂ ha₁ h23.symm h12.symm h13.symm hatoms'
        (sup_comm a₃ a₁ ▸ h13_top) (fun ⟨h32, _⟩ ↦ hswap.2 (sup_comm a₂ a₃ ▸ h32))
    · exact agp_three_atoms_iso_of_atoms hgen ha₁ ha₂ ha₃ h12 h23 h13 hatoms h13_top hswap
  obtain ⟨k, ⟨e⟩⟩ := hex_iso
  have hcardL : Nat.card L = k.1 + 5 := by
    rw [Nat.card_congr e.toEquiv, ThreeAtomModel.card_eq]
  refine ⟨⟨k, ⟨e⟩, fun k' ⟨e'⟩ ↦ ?_⟩, ?_⟩
  · have hcardL' : Nat.card L = k'.1 + 5 := by
      rw [Nat.card_congr e'.toEquiv, ThreeAtomModel.card_eq]
    exact Fin.ext (by omega)
  · fin_cases k <;> simp [hcardL]

/-- Every finite bounded atom-generated planar lattice with at most `3` atoms has between `4` and
`8` elements (`4` when `|atoms L| = 2`, and `5, 6, 7`, or `8` when `|atoms L| = 3`). -/
theorem agp_le_three_atoms_card_bounds {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) (hcard : Nat.card (atoms L) ≤ 3) :
    4 ≤ Nat.card L ∧ Nat.card L ≤ 8 := by
  have h2 := two_le_card_atoms_of_isAtomGenerated hgen
  rcases (by omega : Nat.card (atoms L) = 2 ∨ Nat.card (atoms L) = 3) with hc2 | hc3
  · obtain ⟨e⟩ := agp_two_atoms_orderIso_bool_prod hgen hc2
    have h4 : Nat.card L = 4 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; decide
    omega
  · have hmem := (agp_three_atoms_classification D hgen hc3).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h <;> omega

end SmallAGP

end Papers.arxiv_2104_13532
end
