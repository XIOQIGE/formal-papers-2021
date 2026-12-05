module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Markova, C. Martínez, R. L.
   Rodrigues, "Algebras of length one", arXiv:2108.04109, https://arxiv.org/abs/2108.04109.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Algebra.Length.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Characteristic-Two Congruence and Basis Infrastructure

Shared congruence modulo `1_A`, characteristic-two arithmetic helpers, and basis construction lemmas
for Section 4 of O. V. Markova, C. Martínez, and R. L. Rodrigues, *Algebras of length one*
(`arXiv:2108.04109`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2108.04109».congOne`: congruence modulo `F · 1_A`, with reflexivity, symmetry,
  transitivity, linearity, finite-sum, and scalar-shift API.

## Source correspondence

- `main.tex`, Section 4 (Notation and congruence modulo `1_A`).
-/

public section

namespace Papers.arxiv_2108_04109

/-! ### 1. Congruence modulo `1_A` -/

section CongOne

variable (F : Type*) {A : Type*} [CommSemiring F] [NonAssocRing A] [Module F A]

/-- Congruence modulo `F · 1_A`: `a ≡ b` iff `a - b ∈ Submodule.span F {1}`. -/
@[expose]
def congOne (a b : A) : Prop :=
  a - b ∈ Submodule.span F {(1 : A)}

/-- Definitional unfolding of `congOne`. -/
theorem congOne_def (a b : A) :
    congOne F a b = (a - b ∈ Submodule.span F {(1 : A)}) := rfl

/-- Characterization of `congOne`. -/
@[simp, grind =]
theorem congOne_iff (a b : A) :
    congOne F a b ↔ a - b ∈ Submodule.span F {(1 : A)} := Iff.rfl

variable {F}

/-- Explicit scalar witness characterization of `congOne F a b`. -/
theorem congOne_iff_exists {a b : A} :
    congOne F a b ↔ ∃ r : F, a - b = r • (1 : A) := by
  rw [congOne_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

/-- Reflexivity of `congOne`. -/
theorem congOne_refl (a : A) : congOne F a a := by rw [congOne_iff, sub_self]; exact zero_mem _

/-- Transitivity of `congOne`. -/
theorem congOne_trans {a b c : A} (hab : congOne F a b) (hbc : congOne F b c) :
    congOne F a c := by
  rw [congOne_iff] at hab hbc ⊢; rw [← sub_add_sub_cancel a b c]; exact add_mem hab hbc

/-- Compatibility of `congOne` with addition. -/
theorem congOne_add {a₁ a₂ b₁ b₂ : A} (h₁ : congOne F a₁ b₁) (h₂ : congOne F a₂ b₂) :
    congOne F (a₁ + a₂) (b₁ + b₂) := by
  rw [congOne_iff] at h₁ h₂ ⊢
  rw [show (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) by abel]; exact add_mem h₁ h₂

/-- Compatibility of `congOne` with scalar multiplication. -/
theorem congOne_smul (r : F) {a b : A} (h : congOne F a b) :
    congOne F (r • a) (r • b) := by
  rw [congOne_iff] at h ⊢; rw [← smul_sub]; exact Submodule.smul_mem _ r h

/-- Right addition of `r • 1` preserves `congOne`. -/
theorem congOne_add_smul_one (a : A) (r : F) : congOne F (a + r • (1 : A)) a := by
  rw [congOne_iff, add_sub_cancel_left]; exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩

/-- Left addition of `r • 1` preserves `congOne`. -/
theorem congOne_smul_one_add (r : F) (a : A) : congOne F (r • (1 : A) + a) a := by
  rw [add_comm]; exact congOne_add_smul_one a r

end CongOne

section CongOneRing

variable {F A : Type*} [CommRing F] [NonAssocRing A] [Module F A]

/-- Symmetry of `congOne`. -/
theorem congOne_symm {a b : A} (h : congOne F a b) : congOne F b a := by
  rcases congOne_iff_exists.mp h with ⟨r, hr⟩
  exact congOne_iff_exists.mpr ⟨-r, by rw [← neg_sub a b, hr, neg_smul]⟩

/-- Compatibility of `congOne` with subtraction. -/
theorem congOne_sub {a₁ a₂ b₁ b₂ : A} (h₁ : congOne F a₁ b₁) (h₂ : congOne F a₂ b₂) :
    congOne F (a₁ - a₂) (b₁ - b₂) := by
  rcases congOne_iff_exists.mp h₁ with ⟨r₁, hr₁⟩
  rcases congOne_iff_exists.mp h₂ with ⟨r₂, hr₂⟩
  exact congOne_iff_exists.mpr
    ⟨r₁ - r₂, by rw [show (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) by abel,
      hr₁, hr₂, sub_smul]⟩

/-- Compatibility of `congOne` with negation. -/
theorem congOne_neg {a b : A} (h : congOne F a b) : congOne F (-a) (-b) := by
  rcases congOne_iff_exists.mp h with ⟨r, hr⟩
  exact congOne_iff_exists.mpr ⟨-r, by rw [show (-a) - (-b) = -(a - b) by abel, hr, neg_smul]⟩

/-- Compatibility of `congOne` with finite sums. -/
theorem congOne_sum {ι : Type*} (s : Finset ι) {f g : ι → A}
    (h : ∀ i ∈ s, congOne F (f i) (g i)) :
    congOne F (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congOne_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Two elements `a, b` satisfy `congOne F a b` if and only if they have the same non-zero
coordinates in any basis whose `0`-th vector is `1`. -/
theorem congOne_iff_repr_eq {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A)
    (hb0 : b 0 = 1) {x y : A} :
    congOne F x y ↔ ∀ i : Fin n, i ≠ 0 → b.repr x i = b.repr y i := by
  rw [congOne_iff_exists]; constructor
  · rintro ⟨r, hr⟩ i hi
    have hrepr := congrArg (fun z ↦ b.repr z i) hr
    rw [map_sub, Finsupp.sub_apply, ← hb0, map_smul, b.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, ite_eq_right (fun h ↦ absurd h hi.symm)] at hrepr
    exact sub_eq_zero.mp hrepr
  · intro h; refine ⟨b.repr (x - y) 0, ?_⟩
    conv_lhs => rw [← b.sum_repr (x - y)]
    rw [Finset.sum_eq_single 0]
    · rw [hb0]
    · intro i _ hi
      rw [show b.repr (x - y) i = 0 by rw [map_sub, Finsupp.sub_apply, h i hi, sub_self],
        zero_smul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))

/-- Membership in `Submodule.span F {1, a}` in terms of `congOne`. -/
theorem mem_span_one_single_iff_congOne {K E : Type*} [Field K] [NonAssocRing E]
    [Module K E] {a z : E} :
    z ∈ Submodule.span K ({1, a} : Set E) ↔ ∃ α : K, congOne K z (α • a) := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨r, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨α, rfl⟩
    exact ⟨α, congOne_iff_exists.mpr ⟨r, by abel⟩⟩
  · rintro ⟨α, hz⟩; rcases congOne_iff_exists.mp hz with ⟨r, hr⟩
    exact ⟨r, α • a, Submodule.smul_mem _ _ (Submodule.subset_span rfl), by rw [← hr]; abel⟩

/-- Membership in `Submodule.span F {1, a, b}` in terms of `congOne`. -/
theorem mem_span_one_pair_iff_congOne {K E : Type*} [Field K] [NonAssocRing E]
    [Module K E] {a b z : E} :
    z ∈ Submodule.span K ({1, a, b} : Set E) ↔ ∃ α β : K, congOne K z (α • a + β • b) := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨r, y, hy, rfl⟩
    rw [Submodule.mem_span_insert] at hy
    rcases hy with ⟨α, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨β, rfl⟩
    exact ⟨α, β, congOne_iff_exists.mpr ⟨r, by abel⟩⟩
  · rintro ⟨α, β, hz⟩; rcases congOne_iff_exists.mp hz with ⟨r, hr⟩
    refine ⟨r, α • a + β • b, Submodule.mem_span_insert.mpr
      ⟨α, β • b, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩, by rw [← hr]; abel⟩

end CongOneRing

/-! ### 2. Characteristic-2 arithmetic, scalar-shift reduction, and basis helpers -/

section Helpers

/-- Over a field of characteristic `2`, `x + x = 0` for any `Module F M` element. -/
theorem add_self_eq_zero_of_charTwo {F M : Type*} [Field F] [CharP F 2]
    [AddCommGroup M] [Module F M] (x : M) : x + x = 0 := by
  have h2 : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  calc x + x = ((1 : F) + 1) • x := by rw [add_smul, one_smul]
    _ = ((2 : ℕ) : F) • x := by norm_num
    _ = 0 := by rw [h2, zero_smul]

/-- In characteristic `2`, `x = y` iff `x + y = 0`. -/
theorem eq_iff_add_eq_zero_of_charTwo (F : Type*) {M : Type*} [Field F] [CharP F 2]
    [AddCommGroup M] [Module F M] {x y : M} : x = y ↔ x + y = 0 := by
  constructor
  · rintro rfl; exact add_self_eq_zero_of_charTwo (F := F) x
  · intro h
    calc x = x + (y + y) := by rw [add_self_eq_zero_of_charTwo (F := F) y, add_zero]
      _ = y := by rw [← add_assoc, h, zero_add]

/-- Over a proper extension of `F₂`, there exists a scalar different from `0` and `1`. -/
theorem exists_ne_zero_ne_one {F : Type*} [Field F]
    (hF : 2 < Nat.card F ∨ Infinite F) : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have hinj : Function.Injective (fun x : F ↦ decide (x = 0)) := by
    intro x y hxy
    rcases em (x = 0) with rfl | hx <;> rcases em (y = 0) with rfl | hy
    · rfl
    · simp [hy] at hxy
    · simp [hx] at hxy
    · rw [h x hx, h y hy]
  have hfin : Finite F := Finite.of_injective _ hinj
  have hle : Nat.card F ≤ 2 := by
    have := Nat.card_le_card_of_injective _ hinj
    simpa using this
  rcases hF with hgt | hinf
  · omega
  · exact hinf.false

/-- Over a field of characteristic `2`, squaring respects `congOne`. -/
theorem congOne_sq_of_congOne {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {x y : A}
    (h : congOne F x y) : congOne F (x * x) (y * y) := by
  rcases congOne_iff_exists.mp h with ⟨r, hr⟩
  rw [(eq_add_of_sub_eq hr).trans (add_comm _ _)]
  have hexp : (y + r • (1 : A)) * (y + r • (1 : A)) = y * y + (r * r) • (1 : A) := by
    calc (y + r • (1 : A)) * (y + r • (1 : A))
        = y * y + (r • y + r • y) + (r * r) • (1 : A) := by
          simp only [add_mul, mul_add]
          simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]; abel
      _ = y * y + (r * r) • (1 : A) := by
          rw [add_self_eq_zero_of_charTwo (F := F) (r • y), add_zero]
  rw [hexp]; exact congOne_add_smul_one _ _

/-- Over a field of characteristic `2`, `congOne F x y` preserves `congOne F (x * x) x`. -/
theorem congOne_sq_self_congr {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {x y : A}
    (h : congOne F x y) : congOne F (x * x) x ↔ congOne F (y * y) y :=
  ⟨fun hx ↦ congOne_trans (congOne_symm (congOne_sq_of_congOne h)) (congOne_trans hx h),
    fun hy ↦ congOne_trans (congOne_sq_of_congOne h) (congOne_trans hy (congOne_symm h))⟩

/-- Scalar-shift formula for products: if `x * y ≡ z`, then
`(x + s • 1) * (y + t • 1) ≡ z + t • x + s • y`. -/
theorem congOne_shift_mul {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {x y z : A} (s t : F)
    (h : congOne F (x * y) z) :
    congOne F ((x + s • (1 : A)) * (y + t • (1 : A))) (z + t • x + s • y) := by
  have hexp : (x + s • (1 : A)) * (y + t • (1 : A)) =
      (x * y + t • x + s • y) + (s * t) • (1 : A) := by
    simp only [add_mul, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_comm s t]; abel
  rw [hexp]
  exact congOne_trans (congOne_add_smul_one _ (s * t))
    (congOne_add (congOne_add h (congOne_refl (t • x))) (congOne_refl (s • y)))

/-- Expansion of `(x + y) * (x + y)` modulo `1`. -/
theorem congOne_add_sq {F A : Type*} [CommRing F] [NonAssocRing A] [Module F A]
    {x y a b c d : A} (hxx : congOne F (x * x) a) (hxy : congOne F (x * y) b)
    (hyx : congOne F (y * x) c) (hyy : congOne F (y * y) d) :
    congOne F ((x + y) * (x + y)) (a + b + c + d) := by
  have hexp : (x + y) * (x + y) = x * x + x * y + y * x + y * y := by
    simp only [add_mul, mul_add]; abel
  rw [hexp]; exact congOne_add (congOne_add (congOne_add hxx hxy) hyx) hyy

/-- Scalar-shift invariance for `(x * y) ∈ span {1, x, y}`. -/
theorem mul_mem_span_of_shift {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {x y : A} (r s : F)
    (h : (x - r • (1 : A)) * (y - s • (1 : A)) ∈
      Submodule.span F ({1, x - r • (1 : A), y - s • (1 : A)} : Set A)) :
    x * y ∈ Submodule.span F ({1, x, y} : Set A) := by
  rcases mem_span_one_pair_iff_congOne.mp h with ⟨α, β, hcong⟩
  rcases congOne_iff_exists.mp hcong with ⟨c, hc⟩
  have hxy' : (x - r • (1 : A)) * (y - s • (1 : A)) =
      c • (1 : A) + α • (x - r • (1 : A)) + β • (y - s • (1 : A)) := by rw [← hc]; abel
  have hprod : x * y = (c - r * s - α * r - β * s) • (1 : A) +
      (s + α) • x + (r + β) • y := by
    calc x * y = (r • (1 : A) + (x - r • (1 : A))) * (s • (1 : A) + (y - s • (1 : A))) := by
          conv_lhs => rw [show x = r • (1 : A) + (x - r • (1 : A)) by abel,
            show y = s • (1 : A) + (y - s • (1 : A)) by abel]
      _ = (r * s) • (1 : A) + r • (y - s • (1 : A)) + s • (x - r • (1 : A)) +
            (c • (1 : A) + α • (x - r • (1 : A)) + β • (y - s • (1 : A))) := by
          rw [← hxy']; simp only [add_mul, mul_add]
          simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_comm s r]
          abel
      _ = _ := by module
  exact mem_span_one_pair_iff_congOne.mpr
    ⟨s + α, r + β, congOne_iff_exists.mpr ⟨c - r * s - α * r - β * s, by rw [hprod]; abel⟩⟩

/-- Existence of a basis of `A` of size `n = finrank F A` whose `0`-th vector is `1`. -/
theorem exists_basis_fin_zero_eq_one {F A : Type*} [Field F] [NonAssocRing A]
    [Module F A] [FiniteDimensional F A] {n : ℕ} [NeZero n]
    (hdim : Module.finrank F A = n) :
    ∃ b : Module.Basis (Fin n) F A, b 0 = 1 := by
  classical
  have hnt : Nontrivial A :=
    Module.nontrivial_of_finrank_pos (R := F) (hdim ▸ Nat.pos_of_ne_zero (NeZero.ne n))
  let W : Submodule F A := Submodule.span F {(1 : A)}
  rcases Submodule.exists_isCompl W with ⟨Q, hQ⟩
  have hWdim : Module.finrank F W = 1 := finrank_span_singleton (one_ne_zero : (1 : A) ≠ 0)
  have hsum := Submodule.finrank_add_eq_of_isCompl hQ
  let bQ := Module.finBasisOfFinrankEq F Q (by omega : Module.finrank F Q = n - 1)
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  let eFin : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
  let v0 : Fin ((n - 1) + 1) → A := Fin.cons (1 : A) fun j ↦ (bQ j : A)
  have hli0 : LinearIndependent F v0 := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_succ] at hc
    have hc' : c 0 • (1 : A) + ∑ j : Fin (n - 1), c j.succ • (bQ j : A) = 0 := by
      simpa [v0] using hc
    have hboth : c 0 • (1 : A) ∈ W ⊓ Q :=
      ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        (eq_neg_of_add_eq_zero_left hc') ▸ Submodule.neg_mem Q
          (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bQ j).2)⟩
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at hboth
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hboth).resolve_right one_ne_zero
    rw [hc0, zero_smul, zero_add] at hc'
    have hcQ := Fintype.linearIndependent_iff.mp bQ.linearIndependent _
      (Subtype.ext (by simpa using hc') : (∑ j : Fin (n - 1), c j.succ • bQ j) = 0)
    exact Fin.cases hc0 (fun j ↦ hcQ j)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (hli0.comp eFin eFin.injective)
    (by simp [hdim]), by simp [v0, eFin]⟩

/-- Shift every non-zero basis vector `b i` by `s i • 1` while preserving `b 0 = 1`. -/
noncomputable def basisShiftOne {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) (hb0 : b 0 = 1)
    (s : Fin n → F) : Module.Basis (Fin n) F A := by
  classical
  let v : Fin n → A := fun i ↦ if i = 0 then 1 else b i + s i • (1 : A)
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = 0
    · subst hi; rw [hb0]; exact Submodule.subset_span ⟨0, by simp [v]⟩
    · rw [show b i = v i - s i • v 0 by simp [v, hi]]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  have hfd : FiniteDimensional F A := Module.Finite.of_basis b
  exact basisOfTopLeSpanOfCardEqFinrank v hspan (by simp [Module.finrank_eq_card_basis b])

/-- Zero-th vector of `basisShiftOne` equals `1`. -/
theorem basisShiftOne_zero {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) (hb0 : b 0 = 1) (s : Fin n → F) :
    basisShiftOne b hb0 s 0 = 1 := by simp [basisShiftOne]

/-- Nonzero basis vectors of `basisShiftOne`. -/
theorem basisShiftOne_apply_ne {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) (hb0 : b 0 = 1) (s : Fin n → F)
    {i : Fin n} (hi : i ≠ 0) :
    basisShiftOne b hb0 s i = b i + s i • (1 : A) := by simp [basisShiftOne, hi]

/-- Rescale each basis vector `b i` by a non-zero scalar `u i`. -/
noncomputable def basisScaleOne {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} (b : Module.Basis (Fin n) F A) (u : Fin n → F) (hu : ∀ i, u i ≠ 0) :
    Module.Basis (Fin n) F A :=
  b.unitsSMul (fun i ↦ Units.mk0 (u i) (hu i))

/-- Value of `basisScaleOne` at `i`. -/
theorem basisScaleOne_apply {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} (b : Module.Basis (Fin n) F A) (u : Fin n → F) (hu : ∀ i, u i ≠ 0)
    (i : Fin n) : basisScaleOne b u hu i = u i • b i := by
  simp [basisScaleOne, Module.Basis.unitsSMul_apply]

/-- Construct a `Fin 3` basis from `{1, v₁, v₂}` when `{b 1, b 2} ⊆ span {1, v₁, v₂}`. -/
noncomputable def basisFinThreeOfSpan {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    (b : Module.Basis (Fin 3) F A) (hb0 : b 0 = 1) (v₁ v₂ : A)
    (hb1 : b 1 ∈ Submodule.span F ({1, v₁, v₂} : Set A))
    (hb2 : b 2 ∈ Submodule.span F ({1, v₁, v₂} : Set A)) :
    Module.Basis (Fin 3) F A := by
  classical
  let v : Fin 3 → A := ![1, v₁, v₂]
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [← b.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    have hset : Set.range v = ({1, v₁, v₂} : Set A) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, v]
      tauto
    rw [hset]
    fin_cases i
    · change b 0 ∈ Submodule.span F ({1, v₁, v₂} : Set A)
      rw [hb0]; exact Submodule.subset_span (by simp)
    · exact hb1
    · exact hb2
  have hfd : FiniteDimensional F A := Module.Finite.of_basis b
  exact basisOfTopLeSpanOfCardEqFinrank v hspan (by simp [Module.finrank_eq_card_basis b])

/-- Zero-th vector of `basisFinThreeOfSpan`. -/
theorem basisFinThreeOfSpan_zero {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    (b : Module.Basis (Fin 3) F A) (hb0 : b 0 = 1) (v₁ v₂ : A)
    {hb1 : b 1 ∈ Submodule.span F ({1, v₁, v₂} : Set A)}
    {hb2 : b 2 ∈ Submodule.span F ({1, v₁, v₂} : Set A)} :
    basisFinThreeOfSpan b hb0 v₁ v₂ hb1 hb2 0 = 1 := by simp [basisFinThreeOfSpan]

/-- First vector of `basisFinThreeOfSpan`. -/
theorem basisFinThreeOfSpan_one {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    (b : Module.Basis (Fin 3) F A) (hb0 : b 0 = 1) (v₁ v₂ : A)
    {hb1 : b 1 ∈ Submodule.span F ({1, v₁, v₂} : Set A)}
    {hb2 : b 2 ∈ Submodule.span F ({1, v₁, v₂} : Set A)} :
    basisFinThreeOfSpan b hb0 v₁ v₂ hb1 hb2 1 = v₁ := by simp [basisFinThreeOfSpan]

/-- Second vector of `basisFinThreeOfSpan`. -/
theorem basisFinThreeOfSpan_two {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    (b : Module.Basis (Fin 3) F A) (hb0 : b 0 = 1) (v₁ v₂ : A)
    {hb1 : b 1 ∈ Submodule.span F ({1, v₁, v₂} : Set A)}
    {hb2 : b 2 ∈ Submodule.span F ({1, v₁, v₂} : Set A)} :
    basisFinThreeOfSpan b hb0 v₁ v₂ hb1 hb2 2 = v₂ := by simp [basisFinThreeOfSpan]

/-- Shift `b 1` by `s • 1` and `b 2` by `t • 1` in characteristic `2`, recording all four
products modulo `1`. -/
theorem shift_basis_charTwo_mul {F A : Type*} [Field F] [CharP F 2] [NonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (b : Module.Basis (Fin 3) F A) (hb0 : b 0 = 1) (δ₂ δ₃ β₂ β₂s β₃ β₃s s t : F)
    (hδ2 : δ₂ = 0 ∨ δ₂ = 1) (hδ3 : δ₃ = 0 ∨ δ₃ = 1)
    (h11 : congOne F (b 1 * b 1) (δ₂ • b 1)) (h22 : congOne F (b 2 * b 2) (δ₃ • b 2))
    (h12 : congOne F (b 1 * b 2) (β₂ • b 1 + β₃s • b 2))
    (h21 : congOne F (b 2 * b 1) (β₃ • b 2 + β₂s • b 1)) :
    let a := basisShiftOne b hb0 (fun i : Fin 3 ↦ if i = 1 then s else t)
    a 0 = 1 ∧ congOne F (a 1 * a 1) (δ₂ • a 1) ∧ congOne F (a 2 * a 2) (δ₃ • a 2) ∧
      congOne F (a 1 * a 2) ((β₂ + t) • a 1 + (β₃s + s) • a 2) ∧
      congOne F (a 2 * a 1) ((β₃ + s) • a 2 + (β₂s + t) • a 1) := by
  intro a
  have ha0 := basisShiftOne_zero b hb0 (fun i : Fin 3 ↦ if i = 1 then s else t)
  have ha1 : a 1 = b 1 + s • (1 : A) := by
    simpa [a] using basisShiftOne_apply_ne b hb0
      (fun i : Fin 3 ↦ if i = 1 then s else t) (by decide : (1 : Fin 3) ≠ 0)
  have ha2 : a 2 = b 2 + t • (1 : A) := by
    simpa [a] using basisShiftOne_apply_ne b hb0
      (fun i : Fin 3 ↦ if i = 1 then s else t) (by decide : (2 : Fin 3) ≠ 0)
  refine ⟨ha0, ?_, ?_, ?_, ?_⟩
  · rw [ha1]; rcases hδ2 with rfl | rfl
    · exact congOne_trans (congOne_sq_of_congOne (congOne_add_smul_one _ _))
        (by simpa using h11)
    · simpa using (congOne_sq_self_congr (congOne_add_smul_one (b 1) s)).mpr (by simpa using h11)
  · rw [ha2]; rcases hδ3 with rfl | rfl
    · exact congOne_trans (congOne_sq_of_congOne (congOne_add_smul_one _ _))
        (by simpa using h22)
    · simpa using (congOne_sq_self_congr (congOne_add_smul_one (b 2) t)).mpr (by simpa using h22)
  · rw [ha1, ha2]
    have heq : (β₂ • b 1 + β₃s • b 2) + t • b 1 + s • b 2 =
        (β₂ + t) • b 1 + (β₃s + s) • b 2 := by module
    have hrhs := congOne_add (congOne_smul (β₂ + t) (congOne_add_smul_one (b 1) s))
      (congOne_smul (β₃s + s) (congOne_add_smul_one (b 2) t))
    exact congOne_trans (congOne_trans (congOne_shift_mul s t h12)
      (by rw [heq]; exact congOne_refl _)) (congOne_symm hrhs)
  · rw [ha2, ha1]
    have heq : (β₃ • b 2 + β₂s • b 1) + s • b 2 + t • b 1 =
        (β₃ + s) • b 2 + (β₂s + t) • b 1 := by module
    have hrhs := congOne_add (congOne_smul (β₃ + s) (congOne_add_smul_one (b 2) t))
      (congOne_smul (β₂s + t) (congOne_add_smul_one (b 1) s))
    exact congOne_trans (congOne_trans (congOne_shift_mul t s h21)
      (by rw [heq]; exact congOne_refl _)) (congOne_symm hrhs)

/-- A non-zero basis vector `b i` (`i ≠ 0`) does not belong to `F · 1` when `b 0 = 1`. -/
theorem not_mem_span_one_of_basis_ne {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) (hb0 : b 0 = 1) {i : Fin n} (hi : i ≠ 0) :
    b i ∉ Submodule.span F {(1 : A)} := fun hmem ↦ by
  have h0 : congOne F (b i) 0 := (congOne_iff F _ _).mpr (by simpa using hmem)
  have hrepr := (congOne_iff_repr_eq b hb0).mp h0 i hi
  simp [b.repr_self] at hrepr

/-- A non-zero basis vector `b i` (`i ≠ 0`) is not congruent to `0` modulo `1` when `b 0 = 1`. -/
theorem not_congOne_zero_of_basis_ne {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) (hb0 : b 0 = 1) {i : Fin n} (hi : i ≠ 0) :
    ¬ congOne F (b i) 0 := fun h0 ↦
  not_mem_span_one_of_basis_ne b hb0 hi (by simpa [congOne_iff] using h0)

end Helpers

end Papers.arxiv_2108_04109
