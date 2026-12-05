module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, Shuangjian Guo, "Twisted
   relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras",
   arXiv:2102.09752v1, https://arxiv.org/abs/2102.09752. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Bimodule
public import PaperLib.Algebra.NonAssociative.Leibniz.Cohomology
public import PaperLib.Algebra.NonAssociative.Leibniz.Ideal
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Twisted Relative Rota–Baxter Operators on Left Leibniz Algebras

This module formalizes Sections 1 and 2 of Apurba Das and Shuangjian Guo, *Twisted relative
Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras* (`arXiv:2102.09752v1`), in Lean
with standard axioms over an arbitrary commutative ring `R` without finite-dimensionality
restrictions.

## Main declarations

- `Papers.«arxiv-2102.09752».rhoLeft`, `Papers.«arxiv-2102.09752».rhoRight`: operator-valued left
  and right representation maps `L →ₗ[R] Module.End R V` of a `LeibnizBimodule` and identities.
- `Papers.«arxiv-2102.09752».LPCochain`, `Papers.«arxiv-2102.09752».lpDifferential`,
  `Papers.«arxiv-2102.09752».lpDifferential_comp_lpDifferential`,
  `Papers.«arxiv-2102.09752».lpCocycle`, `Papers.«arxiv-2102.09752».lpCoboundary`,
  `Papers.«arxiv-2102.09752».LPCohomology`: all-degree Loday–Pirashvili cochain complex and
  cohomology `R`-modules, with low-degree `R`-linear equivalences to `HL0`, `HL1`, `HL2`.
- `Papers.«arxiv-2102.09752».IsRelativeRotaBaxterOp`,
  `Papers.«arxiv-2102.09752».IsTwistedRotaBaxterOp`,
  `Papers.«arxiv-2102.09752».IsTwistedRotaBaxterHom`,
  `Papers.«arxiv-2102.09752».IsLeibnizNijenhuisOp`,
  `Papers.«arxiv-2102.09752».NijenhuisDeformed`, `Papers.«arxiv-2102.09752».TwistedSemidirect`,
  `Papers.«arxiv-2102.09752».graphSubalgebra`, `Papers.«arxiv-2102.09752».InducedLeibniz`:
  `H`-twisted relative Rota–Baxter operators, Nijenhuis-deformed left Leibniz algebras, graph
  characterization inside `L ltimes_H V`, and induced left Leibniz algebras.
- `Papers.«arxiv-2102.09752».d2_add_d1`, `Papers.«arxiv-2102.09752».semidirectShearEquiv`,
  `Papers.«arxiv-2102.09752».cochainModifiedOp`,
  `Papers.«arxiv-2102.09752».IsAdmissibleOneCocycle`, `Papers.«arxiv-2102.09752».gaugeTransform`,
  `Papers.«arxiv-2102.09752».gaugeInducedEquiv`: `1`-cochain shear isomorphism, `1`-cochain
  modification, and gauge transformations by `K`-admissible `1`-cocycles.

## Source correspondence

- `main.tex`, Introduction Eq. (1) and Section 1: `rhoLeft`,
  `rhoRight`, `LPCochain`, `lpDifferential`, `lpDifferential_comp_lpDifferential`, `LPCohomology`.
- `main.tex`, Section 2 and Subsection 2.1: `IsTwistedRotaBaxterOp`,
  `IsLeibnizNijenhuisOp`, `NijenhuisDeformed`, `IsTwistedRotaBaxterHom`, `TwistedSemidirect`,
  `isTwistedRotaBaxterOp_iff_graph_lie_mem`, `InducedLeibniz`, `semidirectShearEquiv`,
  `cochainModifiedOp`, `IsAdmissibleOneCocycle`, `gaugeTransform`, `gaugeInducedEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2102_09752

universe u v w w₁ w₂

/-! ### Section 1: Representations and all-degree Loday–Pirashvili cohomology -/

section Representations

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Operator-form left representation map `ρ^L : L →ₗ[R] Module.End R V` of a Leibniz bimodule. -/
def rhoLeft (B : LeibnizBimodule R L V) : L →ₗ[R] Module.End R V := B.lact

/-- Applying `rhoLeft B x` to `v` evaluates `B.lact x v`. -/
@[simp, grind =] theorem rhoLeft_apply (B : LeibnizBimodule R L V) (x : L) (v : V) :
    rhoLeft B x v = B.lact x v := rfl

/-- Operator-form right representation map `ρ^R : L →ₗ[R] Module.End R V` (`v ↦ B.ract v x`). -/
def rhoRight (B : LeibnizBimodule R L V) : L →ₗ[R] Module.End R V := B.ract.flip

/-- Applying `rhoRight B x` to `v` evaluates `B.ract v x`. -/
@[simp, grind =] theorem rhoRight_apply (B : LeibnizBimodule R L V) (x : L) (v : V) :
    rhoRight B x v = B.ract v x := rfl

/-- First operator identity `ρ^L(⁅x, y⁆) = ρ^L(x) ∘ₗ ρ^L(y) - ρ^L(y) ∘ₗ ρ^L(x)`. -/
theorem rhoLeft_lie (B : LeibnizBimodule R L V) (x y : L) :
    rhoLeft B ⁅x, y⁆ = (rhoLeft B x).comp (rhoLeft B y) - (rhoLeft B y).comp (rhoLeft B x) := by
  ext v; simp only [rhoLeft_apply, LinearMap.sub_apply, LinearMap.comp_apply, B.lact_lact x y v,
    add_sub_cancel_right]

/-- Second operator identity `ρ^R(⁅x, y⁆) = ρ^L(x) ∘ₗ ρ^R(y) - ρ^R(y) ∘ₗ ρ^L(x)`. -/
theorem rhoRight_lie_sub (B : LeibnizBimodule R L V) (x y : L) :
    rhoRight B ⁅x, y⁆ = (rhoLeft B x).comp (rhoRight B y) - (rhoRight B y).comp (rhoLeft B x) := by
  ext v; simp only [rhoRight_apply, rhoLeft_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    B.lact_ract x y v, add_sub_cancel_left]

/-- Third operator identity `ρ^R(⁅x, y⁆) = ρ^L(x) ∘ₗ ρ^R(y) + ρ^R(y) ∘ₗ ρ^R(x)`. -/
theorem rhoRight_lie_add (B : LeibnizBimodule R L V) (x y : L) :
    rhoRight B ⁅x, y⁆ = (rhoLeft B x).comp (rhoRight B y) + (rhoRight B y).comp (rhoRight B x) := by
  ext v; simp only [rhoRight_apply, rhoLeft_apply, LinearMap.add_apply, LinearMap.comp_apply,
    B.ract_lie x y v, add_comm]

/-- Assembles a `LeibnizBimodule R L V` from `ρL, ρR : L →ₗ[R] Module.End R V` satisfying the three
representation identities. -/
def leibnizBimoduleOfEnd (ρL ρR : L →ₗ[R] Module.End R V)
    (hLL : ∀ x y : L, ρL ⁅x, y⁆ = (ρL x).comp (ρL y) - (ρL y).comp (ρL x))
    (hLR : ∀ x y : L, ρR ⁅x, y⁆ = (ρL x).comp (ρR y) - (ρR y).comp (ρL x))
    (hRR : ∀ x y : L, ρR ⁅x, y⁆ = (ρL x).comp (ρR y) + (ρR y).comp (ρR x)) :
    LeibnizBimodule R L V where
  lact := ρL
  ract := ρR.flip
  lact_lact x y v := by
    have h := LinearMap.congr_fun (hLL x y) v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h; rw [h]; abel
  lact_ract x y v := by
    have h := LinearMap.congr_fun (hLR x y) v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
    change ρL x (ρR y v) = ρR y (ρL x v) + ρR ⁅x, y⁆ v; rw [h]; abel
  ract_lie x y v := by
    have h := LinearMap.congr_fun (hRR x y) v
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at h
    change ρR ⁅x, y⁆ v = ρR y (ρR x v) + ρL x (ρR y v); rw [h, add_comm]

/-- Left action of `leibnizBimoduleOfEnd` recovers `ρL`. -/
@[simp] theorem rhoLeft_leibnizBimoduleOfEnd (ρL ρR : L →ₗ[R] Module.End R V)
    (hLL hLR hRR) : rhoLeft (leibnizBimoduleOfEnd ρL ρR hLL hLR hRR) = ρL := rfl

/-- Right action of `leibnizBimoduleOfEnd` recovers `ρR`. -/
@[simp] theorem rhoRight_leibnizBimoduleOfEnd (ρL ρR : L →ₗ[R] Module.End R V)
    (hLL hLR hRR) : rhoRight (leibnizBimoduleOfEnd ρL ρR hLL hLR hRR) = ρR := rfl

/-- On `LeibnizBimodule.adjoint R L`, `rhoLeft` is `y ↦ ⁅x, y⁆`. -/
@[simp] theorem rhoLeft_adjoint_apply (x y : L) :
    rhoLeft (LeibnizBimodule.adjoint R L) x y = ⁅x, y⁆ := rfl

/-- On `LeibnizBimodule.adjoint R L`, `rhoRight` is `y ↦ ⁅y, x⁆`. -/
@[simp] theorem rhoRight_adjoint_apply (x y : L) :
    rhoRight (LeibnizBimodule.adjoint R L) x y = ⁅y, x⁆ := rfl

end Representations

section LodayPirashviliCohomology

/-- Space `C^n(L, V)` of `n`-cochains of `L` with coefficients in `V`, modeled as `R`-multilinear
maps `(Fin n → L) →ₘₗ[R] V`. -/
abbrev LPCochain (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] (n : ℕ) : Type (max v w) :=
  MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

private theorem removeNth_update_of_lt {n : ℕ} {α : Type*} (x : Fin (n + 1) → α)
    {i j : Fin (n + 1)} (hij : i < j) (w : α) :
    i.removeNth (Function.update x j w) =
      Function.update (i.removeNth x) (j.pred (Fin.ne_zero_of_lt hij)) w := by
  ext k
  change Function.update x j w (i.succAbove k) =
    Function.update (i.removeNth x) (j.pred (Fin.ne_zero_of_lt hij)) w k
  have hsucc : i.succAbove (j.pred (Fin.ne_zero_of_lt hij)) = j := by
    have hlt : i ≤ (j.pred (Fin.ne_zero_of_lt hij)).castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hlt, Fin.succ_pred]
  by_cases hk : k = j.pred (Fin.ne_zero_of_lt hij)
  · subst hk; rw [hsucc, Function.update_self, Function.update_self]
  · have hne : i.succAbove k ≠ j := by rw [← hsucc]; exact Fin.succAbove_right_injective.ne hk
    rw [Function.update_of_ne hne, Function.update_of_ne hk]; rfl

private theorem removeNth_update_self {n : ℕ} {α : Type*} (x : Fin (n + 1) → α)
    (p : Fin (n + 1)) (z : α) : p.removeNth (Function.update x p z) = p.removeNth x := by
  ext k; exact Function.update_of_ne (Fin.succAbove_ne p k) _ _

private theorem removeNth_update_succAbove {n : ℕ} {α : Type*} (x : Fin (n + 1) → α)
    (p : Fin (n + 1)) (k : Fin n) (z : α) :
    p.removeNth (Function.update x (p.succAbove k) z) = Function.update (p.removeNth x) k z := by
  ext j; by_cases hj : j = k
  · subst hj; change Function.update x _ z _ = _; rw [Function.update_self, Function.update_self]
  · change Function.update x _ z _ = _
    rw [Function.update_of_ne (Fin.succAbove_right_injective.ne hj), Function.update_of_ne hj]; rfl

private theorem leftActTerm_map_update_add (B : LeibnizBimodule R L V) {n : ℕ}
    (f : LPCochain R L V n) (p m : Fin (n + 1)) (x : Fin (n + 1) → L) (a b : L) :
    B.lact (Function.update x m (a + b) p) (f (p.removeNth (Function.update x m (a + b)))) =
      B.lact (Function.update x m a p) (f (p.removeNth (Function.update x m a))) +
        B.lact (Function.update x m b p) (f (p.removeNth (Function.update x m b))) := by
  by_cases hmp : m = p
  · subst hmp; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hmp; simp

private theorem leftActTerm_map_update_smul (B : LeibnizBimodule R L V) {n : ℕ}
    (f : LPCochain R L V n) (p m : Fin (n + 1)) (x : Fin (n + 1) → L) (c : R) (a : L) :
    B.lact (Function.update x m (c • a) p) (f (p.removeNth (Function.update x m (c • a)))) =
      c • B.lact (Function.update x m a p) (f (p.removeNth (Function.update x m a))) := by
  by_cases hmp : m = p
  · subst hmp; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hmp; simp

private theorem rightActTerm_map_update_add (B : LeibnizBimodule R L V) {n : ℕ}
    (f : LPCochain R L V n) (m : Fin (n + 1)) (x : Fin (n + 1) → L) (a b : L) :
    B.ract (f (Fin.init (Function.update x m (a + b)))) (Function.update x m (a + b) (Fin.last n)) =
      B.ract (f (Fin.init (Function.update x m a))) (Function.update x m a (Fin.last n)) +
        B.ract (f (Fin.init (Function.update x m b))) (Function.update x m b (Fin.last n)) := by
  cases m using Fin.lastCases with
  | last => simp
  | cast k => simp [Function.update_of_ne (Fin.castSucc_lt_last k).ne']

private theorem rightActTerm_map_update_smul (B : LeibnizBimodule R L V) {n : ℕ}
    (f : LPCochain R L V n) (m : Fin (n + 1)) (x : Fin (n + 1) → L) (c : R) (a : L) :
    B.ract (f (Fin.init (Function.update x m (c • a)))) (Function.update x m (c • a) (Fin.last n)) =
      c • B.ract (f (Fin.init (Function.update x m a))) (Function.update x m a (Fin.last n)) := by
  cases m using Fin.lastCases with
  | last => simp
  | cast k => simp [Function.update_of_ne (Fin.castSucc_lt_last k).ne']

private theorem bracketTerm_map_update_add {n : ℕ} (f : LPCochain R L V n)
    {i j : Fin (n + 1)} (hij : i < j) (m : Fin (n + 1)) (x : Fin (n + 1) → L) (a b : L) :
    f (i.removeNth (Function.update (Function.update x m (a + b)) j
        ⁅Function.update x m (a + b) i, Function.update x m (a + b) j⁆)) =
      f (i.removeNth (Function.update (Function.update x m a) j
          ⁅Function.update x m a i, Function.update x m a j⁆)) +
        f (i.removeNth (Function.update (Function.update x m b) j
          ⁅Function.update x m b i, Function.update x m b j⁆)) := by
  let j' : Fin n := j.pred (Fin.ne_zero_of_lt hij)
  by_cases hmi : m = i
  · subst hmi
    simp only [removeNth_update_of_lt _ hij, removeNth_update_self, Function.update_self,
      Function.update_of_ne hij.ne', LeftLeibnizRing.add_lie, f.map_update_add]
  · by_cases hmj : m = j
    · subst hmj
      simp only [Function.update_self, Function.update_of_ne hij.ne, Function.update_idem,
        removeNth_update_of_lt x hij, LeftLeibnizRing.lie_add, f.map_update_add]
    · obtain ⟨m', rfl⟩ := Fin.exists_succAbove_eq hmi
      have hm'j' : m' ≠ j' := by
        intro heq; apply hmj; subst heq
        have hlt : i ≤ j'.castSucc := by
          rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hlt, Fin.succ_pred]
      simp only [removeNth_update_of_lt _ hij, removeNth_update_succAbove,
        Function.update_of_ne (Ne.symm hmi), Function.update_of_ne (Ne.symm hmj)]
      rw [Function.update_comm hm'j', Function.update_comm hm'j', Function.update_comm hm'j',
        f.map_update_add]

private theorem bracketTerm_map_update_smul {n : ℕ} (f : LPCochain R L V n)
    {i j : Fin (n + 1)} (hij : i < j) (m : Fin (n + 1)) (x : Fin (n + 1) → L) (c : R) (a : L) :
    f (i.removeNth (Function.update (Function.update x m (c • a)) j
        ⁅Function.update x m (c • a) i, Function.update x m (c • a) j⁆)) =
      c • f (i.removeNth (Function.update (Function.update x m a) j
          ⁅Function.update x m a i, Function.update x m a j⁆)) := by
  let j' : Fin n := j.pred (Fin.ne_zero_of_lt hij)
  by_cases hmi : m = i
  · subst hmi
    simp only [removeNth_update_of_lt _ hij, removeNth_update_self, Function.update_self,
      Function.update_of_ne hij.ne', LeftLeibnizAlgebra.smul_lie, f.map_update_smul,
      RingHom.id_apply]
  · by_cases hmj : m = j
    · subst hmj
      simp only [Function.update_self, Function.update_of_ne hij.ne, Function.update_idem,
        removeNth_update_of_lt x hij, LeftLeibnizAlgebra.lie_smul, f.map_update_smul,
        RingHom.id_apply]
    · obtain ⟨m', rfl⟩ := Fin.exists_succAbove_eq hmi
      have hm'j' : m' ≠ j' := by
        intro heq; apply hmj; subst heq
        have hlt : i ≤ j'.castSucc := by
          rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hlt, Fin.succ_pred]
      simp only [removeNth_update_of_lt _ hij, removeNth_update_succAbove,
        Function.update_of_ne (Ne.symm hmi), Function.update_of_ne (Ne.symm hmj)]
      rw [Function.update_comm hm'j', Function.update_comm hm'j', f.map_update_smul,
        RingHom.id_apply]

/-- All-degree Loday–Pirashvili coboundary operator `∂^n : C^n(L, V) →ₗ[R] C^{n+1}(L, V)`. -/
def lpDifferential (B : LeibnizBimodule R L V) (n : ℕ) :
    LPCochain R L V n →ₗ[R] LPCochain R L V (n + 1) where
  toFun f := MultilinearMap.mk'
    (fun x ↦
      (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • B.lact (x i.castSucc) (f (i.castSucc.removeNth x))) +
        (-1 : ℤ) ^ (n + 1) • B.ract (f (Fin.init x)) (x (Fin.last n)) +
        ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
          (-1 : ℤ) ^ ((p.1.1 : ℕ) + 1) •
            f (p.1.1.removeNth (Function.update x p.1.2 ⁅x p.1.1, x p.1.2⁆)))
    (fun x m a b ↦ by
      simp only [leftActTerm_map_update_add, rightActTerm_map_update_add, zsmul_add,
        Finset.sum_add_distrib]
      have hbr : (∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
          (-1 : ℤ) ^ ((p.1.1 : ℕ) + 1) •
            f (p.1.1.removeNth (Function.update (Function.update x m (a + b)) p.1.2
              ⁅Function.update x m (a + b) p.1.1, Function.update x m (a + b) p.1.2⁆))) =
        (∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
          (-1 : ℤ) ^ ((p.1.1 : ℕ) + 1) • f (p.1.1.removeNth (Function.update (Function.update x m a)
            p.1.2 ⁅Function.update x m a p.1.1, Function.update x m a p.1.2⁆))) +
        (∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
          (-1 : ℤ) ^ ((p.1.1 : ℕ) + 1) • f (p.1.1.removeNth (Function.update (Function.update x m b)
            p.1.2 ⁅Function.update x m b p.1.1, Function.update x m b p.1.2⁆))) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [bracketTerm_map_update_add f p.2 m x a b, zsmul_add]
      rw [hbr]; abel)
    (fun x m c a ↦ by
      simp only [RingHom.id_apply, leftActTerm_map_update_smul, rightActTerm_map_update_smul,
        smul_add, Finset.smul_sum, smul_comm (_ : ℤ) c]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [bracketTerm_map_update_smul f p.2 m x c a, smul_comm (_ : ℤ) c])
  map_add' f g := by
    ext x; simp only [MultilinearMap.mk'_apply, add_apply, map_add, LinearMap.add_apply, zsmul_add,
      Finset.sum_add_distrib]; abel
  map_smul' r f := by
    ext x; simp only [MultilinearMap.mk'_apply, RingHom.id_apply, smul_apply, map_smul,
      LinearMap.smul_apply, smul_add, Finset.smul_sum, smul_comm (_ : ℤ) r]

/-- Pointwise evaluation formula for `lpDifferential`. -/
@[simp] theorem lpDifferential_apply (B : LeibnizBimodule R L V) (n : ℕ)
    (f : LPCochain R L V n) (x : Fin (n + 1) → L) : lpDifferential B n f x =
      (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • B.lact (x i.castSucc) (f (i.castSucc.removeNth x))) +
        (-1 : ℤ) ^ (n + 1) • B.ract (f (Fin.init x)) (x (Fin.last n)) +
        ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}, (-1 : ℤ) ^ ((p.1.1 : ℕ) + 1) •
          f (p.1.1.removeNth (Function.update x p.1.2 ⁅x p.1.1, x p.1.2⁆)) := rfl

private def lpContract (x : L) (m : ℕ) : LPCochain R L V (m + 1) →ₗ[R] LPCochain R L V m :=
  { toFun := fun f ↦ f.curryLeft x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem lpContract_apply (x : L) (m : ℕ) (f : LPCochain R L V (m + 1)) (y : Fin m → L) :
    lpContract x m f y = f (Fin.cons x y) := rfl

private theorem lpCochain_ext_contract {m : ℕ} {f g : LPCochain R L V (m + 1)}
    (h : ∀ x : L, lpContract x m f = lpContract x m g) : f = g := by
  ext z; rw [← Fin.cons_self_tail z]; exact DFunLike.congr_fun (h (z 0)) (Fin.tail z)

private theorem lpContract_add_left (x y : L) (m : ℕ) (f : LPCochain R L V (m + 1)) :
    lpContract (x + y) m f = lpContract x m f + lpContract y m f := f.curryLeft.map_add x y

private def lpLieDeriv (B : LeibnizBimodule R L V) (x : L) (m : ℕ) :
    LPCochain R L V m →ₗ[R] LPCochain R L V m where
  toFun f := (B.lact x).compMultilinearMap f - ∑ k : Fin m, f.compLinearMap
    (Function.update (fun _ : Fin m ↦ LinearMap.id) k (LeftLeibnizAlgebra.bracketBil R L x))
  map_add' f g := by
    ext y; simp only [sub_apply, add_apply, _root_.sum_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, map_add, Finset.sum_add_distrib]; abel
  map_smul' r f := by
    ext y; simp only [RingHom.id_apply, sub_apply, smul_apply, _root_.sum_apply,
      LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply, map_smul, smul_sub,
      Finset.smul_sum]

private theorem lpLieDeriv_apply (B : LeibnizBimodule R L V) (x : L) (m : ℕ)
    (f : LPCochain R L V m) (y : Fin m → L) :
    lpLieDeriv B x m f y = B.lact x (f y) - ∑ k : Fin m, f (Function.update y k ⁅x, y k⁆) := by
  simp only [lpLieDeriv, LinearMap.coe_mk, AddHom.coe_mk, sub_apply, _root_.sum_apply,
    LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ congrArg f (funext fun i ↦ ?_)
  by_cases hi : i = k
  · subst hi; simp
  · simp [Function.update_of_ne hi]

private theorem update_cons_succ_eq {n : ℕ} {α : Type*} (z : α) (y : Fin n → α) (k : Fin n)
    (w : α) : Function.update (Fin.cons (α := fun _ ↦ α) z y) k.succ w =
      Fin.cons (α := fun _ ↦ α) z (Function.update y k w) := by
  ext j; cases j using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero k).symm, Fin.cons_zero, Fin.cons_zero]
  | succ j' =>
    by_cases hj : j' = k
    · subst hj; rw [Function.update_self, Fin.cons_succ, Function.update_self]
    · rw [Function.update_of_ne (Fin.succ_injective _ |>.ne hj), Fin.cons_succ, Fin.cons_succ,
        Function.update_of_ne hj]

private theorem lpContract_lpLieDeriv (B : LeibnizBimodule R L V) (x z : L) (m : ℕ)
    (f : LPCochain R L V (m + 1)) : lpContract z m (lpLieDeriv B x (m + 1) f) =
      lpLieDeriv B x m (lpContract z m f) - lpContract ⁅x, z⁆ m f := by
  ext y; simp only [lpContract_apply, lpLieDeriv_apply, sub_apply]; rw [Fin.sum_univ_succ]
  have h0 : Function.update (Fin.cons (α := fun _ ↦ L) z y) 0
      ⁅x, Fin.cons (α := fun _ ↦ L) z y 0⁆ = Fin.cons (α := fun _ ↦ L) ⁅x, z⁆ y := by
    simp [Fin.update_cons_zero]
  simp only [h0, Fin.cons_succ, update_cons_succ_eq]; abel

private theorem lpLieDeriv_comm (B : LeibnizBimodule R L V) (m : ℕ) :
    ∀ (x y : L) (f : LPCochain R L V m),
      lpLieDeriv B x m (lpLieDeriv B y m f) - lpLieDeriv B y m (lpLieDeriv B x m f) =
        lpLieDeriv B ⁅x, y⁆ m f := by
  induction m with
  | zero =>
    intro x y f; ext z; simp only [sub_apply, lpLieDeriv_apply, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, B.lact_lact x y (f z), add_sub_cancel_right]
  | succ m ih =>
    intro x y f; apply lpCochain_ext_contract; intro z
    simp only [map_sub, lpContract_lpLieDeriv]
    have hcomm := ih x y (lpContract z m f)
    have hleib : lpContract ⁅x, ⁅y, z⁆⁆ m f =
        lpContract ⁅⁅x, y⁆, z⁆ m f + lpContract ⁅y, ⁅x, z⁆⁆ m f := by
      rw [leibniz_lie x y z, lpContract_add_left]
    rw [hleib, ← hcomm]; abel

private def splitLtPairsEquiv (m : ℕ) :
    Fin (m + 1) ⊕ {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2} ≃
      {p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2} where
  toFun
    | Sum.inl k => ⟨(0, k.succ), Fin.succ_pos k⟩
    | Sum.inr ⟨(i', j'), hij⟩ => ⟨(i'.succ, j'.succ), Fin.succ_lt_succ_iff.mpr hij⟩
  invFun p :=
    if hi : p.1.1 = 0 then Sum.inl (p.1.2.pred (Fin.ne_zero_of_lt p.2))
    else Sum.inr ⟨(p.1.1.pred hi, p.1.2.pred (Fin.ne_zero_of_lt p.2)), by
      rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]
      have hlt : (p.1.1 : ℕ) < p.1.2 := p.2
      have hpos : 0 < (p.1.1 : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi); omega⟩
  left_inv x := by rcases x with k | ⟨⟨i', j'⟩, hij⟩ <;> simp [Fin.succ_ne_zero]
  right_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl (0 : Fin (m + 2)) hij).elim
      | succ k => simp
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero i'.succ hij).elim
      | succ j' => simp [Fin.succ_ne_zero]

private theorem neg_one_pow_succ_zsmul {α : Type*} [AddCommGroup α] (k : ℕ) (a : α) :
    (-1 : ℤ) ^ (k + 1) • a = -((-1 : ℤ) ^ k • a) := by rw [pow_succ, mul_neg_one, neg_smul]

private theorem lpContract_lpDifferential (B : LeibnizBimodule R L V) (x : L) (m : ℕ)
    (f : LPCochain R L V (m + 1)) :
    lpContract x (m + 1) (lpDifferential B (m + 1) f) =
      lpLieDeriv B x (m + 1) f - lpDifferential B m (lpContract x m f) := by
  ext y; simp only [lpContract_apply, lpDifferential_apply, lpLieDeriv_apply, sub_apply]
  rw [Fin.sum_univ_succ]
  have hrem0 : (0 : Fin (m + 2)).removeNth (Fin.cons (α := fun _ ↦ L) x y) = y := by ext k; rfl
  have hrems : ∀ i : Fin m,
      i.castSucc.succ.removeNth (Fin.cons (α := fun _ ↦ L) x y) =
        Fin.cons (α := fun _ ↦ L) x (i.castSucc.removeNth y) := fun i ↦ by
    ext k; cases k using Fin.cases with
    | zero =>
      change Fin.cons (α := fun _ ↦ L) x y (i.castSucc.succ.succAbove 0) = x
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos _), Fin.castSucc_zero, Fin.cons_zero]
    | succ k' =>
      change Fin.cons (α := fun _ ↦ L) x y (i.castSucc.succ.succAbove k'.succ) = _
      rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]; rfl
  have hinit : Fin.init (Fin.cons (α := fun _ ↦ L) x y) =
      Fin.cons (α := fun _ ↦ L) x (Fin.init y) := by ext k; cases k using Fin.cases <;> rfl
  have hlast : Fin.cons (α := fun _ ↦ L) x y (Fin.last (m + 1)) = y (Fin.last m) := rfl
  rw [← (splitLtPairsEquiv m).sum_comp, Fintype.sum_sum_type]
  have hpair0 : ∀ k : Fin (m + 1),
      (0 : Fin (m + 2)).removeNth
        (Function.update (Fin.cons (α := fun _ ↦ L) x y) k.succ ⁅x, y k⁆) =
        Function.update y k ⁅x, y k⁆ := fun k ↦ by
    ext j; change Function.update (Fin.cons (α := fun _ ↦ L) x y) k.succ ⁅x, y k⁆ j.succ = _
    rw [update_cons_succ_eq]; rfl
  have hpairs : ∀ q : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2},
      q.1.1.succ.removeNth
        (Function.update (Fin.cons (α := fun _ ↦ L) x y) q.1.2.succ ⁅y q.1.1, y q.1.2⁆) =
        Fin.cons (α := fun _ ↦ L) x
          (q.1.1.removeNth (Function.update y q.1.2 ⁅y q.1.1, y q.1.2⁆)) := fun q ↦ by
    ext j; cases j using Fin.cases with
    | zero =>
      change Function.update (Fin.cons (α := fun _ ↦ L) x y) q.1.2.succ ⁅y q.1.1, y q.1.2⁆
        (q.1.1.succ.succAbove 0) = x
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos q.1.1), Fin.castSucc_zero,
        Function.update_of_ne (Fin.succ_ne_zero q.1.2).symm, Fin.cons_zero]
    | succ j' =>
      change Function.update (Fin.cons (α := fun _ ↦ L) x y) q.1.2.succ ⁅y q.1.1, y q.1.2⁆
        (q.1.1.succ.succAbove j'.succ) = _
      rw [Fin.succ_succAbove_succ, update_cons_succ_eq, Fin.cons_succ, Fin.cons_succ]; rfl
  simp only [splitLtPairsEquiv, Equiv.coe_fn_mk, Fin.castSucc_zero, Fin.castSucc_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add, neg_one_pow_succ_zsmul,
    pow_zero, one_smul, Finset.sum_neg_distrib, hrem0, hrems, hinit, hlast, hpair0, hpairs]; abel

private theorem lpDifferential_lieDeriv_and_sq_zero (B : LeibnizBimodule R L V) :
    ∀ m : ℕ,
      (∀ (x : L) (f : LPCochain R L V m),
        lpDifferential B m (lpLieDeriv B x m f) = lpLieDeriv B x (m + 1) (lpDifferential B m f)) ∧
      (∀ f : LPCochain R L V m, lpDifferential B (m + 1) (lpDifferential B m f) = 0) := by
  intro m; induction m with
  | zero =>
    have hemp : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} := ⟨fun ⟨⟨_, _⟩, hij⟩ ↦ by omega⟩
    have hcomm : ∀ (x : L) (f : LPCochain R L V 0),
        lpDifferential B 0 (lpLieDeriv B x 0 f) =
          lpLieDeriv B x 1 (lpDifferential B 0 f) := by
      intro x f; ext y
      have hinit_upd : Fin.init (Function.update y 0 ⁅x, y 0⁆) = Fin.init y :=
        Subsingleton.elim _ _
      simp only [lpDifferential_apply, lpLieDeriv_apply, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, zero_add, add_zero, neg_one_pow_succ_zsmul, pow_zero, one_smul,
        Fin.sum_univ_one, hinit_upd, map_neg]
      change -(B.ract (B.lact x (f (Fin.init y))) (y 0)) =
        -(B.lact x (B.ract (f (Fin.init y)) (y 0))) - -(B.ract (f (Fin.init y)) ⁅x, y 0⁆)
      rw [B.lact_ract x (y 0) (f (Fin.init y))]; abel
    refine ⟨hcomm, fun f ↦ ?_⟩
    apply lpCochain_ext_contract; intro x
    rw [map_zero, lpContract_lpDifferential, ← hcomm, sub_eq_zero]; ext y
    have hu : Fin.init (Fin.cons (α := fun _ ↦ L) x (Fin.init y)) = Fin.init y :=
      Subsingleton.elim _ _
    simp only [lpDifferential_apply, lpLieDeriv_apply, lpContract_apply, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, zero_add, add_zero, neg_one_pow_succ_zsmul, pow_zero, one_smul,
      hu, map_neg, LinearMap.neg_apply, neg_neg]
    change -(B.ract (B.lact x (f (Fin.init y))) (y 0)) = B.ract (B.ract (f (Fin.init y)) x) (y 0)
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← LinearMap.map_add₂]; exact B.ract_lact_add_ract x (y 0) (f (Fin.init y))
  | succ k ih =>
    rcases ih with ⟨ihComm, ihSq⟩
    have hcomm : ∀ (x : L) (f : LPCochain R L V (k + 1)),
        lpDifferential B (k + 1) (lpLieDeriv B x (k + 1) f) =
          lpLieDeriv B x (k + 2) (lpDifferential B (k + 1) f) := by
      intro x f; apply lpCochain_ext_contract; intro z
      rw [lpContract_lpDifferential, lpContract_lpLieDeriv, map_sub, ihComm,
        lpContract_lpLieDeriv, lpContract_lpDifferential, lpContract_lpDifferential, map_sub]
      have hlie' : lpLieDeriv B x (k + 1) (lpLieDeriv B z (k + 1) f) =
          lpLieDeriv B ⁅x, z⁆ (k + 1) f + lpLieDeriv B z (k + 1) (lpLieDeriv B x (k + 1) f) :=
        sub_eq_iff_eq_add.mp (lpLieDeriv_comm B (k + 1) x z f)
      rw [hlie']; abel
    refine ⟨hcomm, fun f ↦ ?_⟩
    apply lpCochain_ext_contract; intro x
    rw [map_zero, lpContract_lpDifferential, lpContract_lpDifferential, map_sub, hcomm, ihSq,
      sub_zero, sub_self]

/-- Fundamental cochain complex identity `∂^{n+1} ∘ ∂^n = 0` in every degree `n : ℕ`. -/
@[simp] theorem lpDifferential_comp_lpDifferential (B : LeibnizBimodule R L V) (n : ℕ) :
    (lpDifferential B (n + 1)).comp (lpDifferential B n) = 0 := by
  ext f x; exact DFunLike.congr_fun ((lpDifferential_lieDeriv_and_sq_zero B n).2 f) x

/-- Pointwise cochain complex identity `lpDifferential B (n + 1) (lpDifferential B n f) = 0`. -/
@[simp] theorem lpDifferential_lpDifferential_apply (B : LeibnizBimodule R L V) (n : ℕ)
    (f : LPCochain R L V n) : lpDifferential B (n + 1) (lpDifferential B n f) = 0 :=
  (lpDifferential_lieDeriv_and_sq_zero B n).2 f

/-- Submodule `Z^n(L, V) = ker ∂^n` of Loday–Pirashvili `n`-cocycles. -/
def lpCocycle (B : LeibnizBimodule R L V) (n : ℕ) : Submodule R (LPCochain R L V n) :=
  LinearMap.ker (lpDifferential B n)

/-- Membership in `lpCocycle B n` is equivalent to `lpDifferential B n f = 0`. -/
@[simp, grind =] theorem mem_lpCocycle_iff (B : LeibnizBimodule R L V) (n : ℕ)
    (f : LPCochain R L V n) : f ∈ lpCocycle B n ↔ lpDifferential B n f = 0 := Iff.rfl

/-- Submodule `B^n(L, V)` of Loday–Pirashvili `n`-coboundaries. -/
def lpCoboundary (B : LeibnizBimodule R L V) : (n : ℕ) → Submodule R (LPCochain R L V n)
  | 0 => ⊥
  | m + 1 => LinearMap.range (lpDifferential B m)

/-- In degree `0`, `lpCoboundary B 0 = ⊥`. -/
@[simp] theorem lpCoboundary_zero (B : LeibnizBimodule R L V) : lpCoboundary B 0 = ⊥ := rfl

/-- In degree `m + 1`, `lpCoboundary B (m + 1)` is `LinearMap.range (lpDifferential B m)`. -/
@[simp] theorem lpCoboundary_succ (B : LeibnizBimodule R L V) (m : ℕ) :
    lpCoboundary B (m + 1) = LinearMap.range (lpDifferential B m) := rfl

/-- Every Loday–Pirashvili `n`-coboundary is an `n`-cocycle (`B^n(L, V) ≤ Z^n(L, V)`). -/
theorem lpCoboundary_le_lpCocycle (B : LeibnizBimodule R L V) :
    ∀ n : ℕ, lpCoboundary B n ≤ lpCocycle B n
  | 0 => bot_le
  | m + 1 => by rintro _ ⟨g, rfl⟩; exact lpDifferential_lpDifferential_apply B m g

/-- Degree-`n` Loday–Pirashvili cohomology `R`-module `H^n(L, V) = Z^n(L, V) / B^n(L, V)`. -/
def LPCohomology (B : LeibnizBimodule R L V) (n : ℕ) : Type (max v w) :=
  lpCocycle B n ⧸ (lpCoboundary B n).comap (lpCocycle B n).subtype

/-- Additive commutative group instance on `LPCohomology B n`. -/
instance instAddCommGroupLPCohomology (B : LeibnizBimodule R L V) (n : ℕ) :
    AddCommGroup (LPCohomology B n) := Submodule.Quotient.addCommGroup _

/-- `R`-module instance on `LPCohomology B n`. -/
instance instModuleLPCohomology (B : LeibnizBimodule R L V) (n : ℕ) :
    Module R (LPCohomology B n) := Submodule.Quotient.module _

/-- Cohomology class `[f] ∈ H^n(L, V)` of an `n`-cocycle `f`. -/
def mkLPCohomology (B : LeibnizBimodule R L V) (n : ℕ) (f : LPCochain R L V n)
    (hf : lpDifferential B n f = 0) : LPCohomology B n := Submodule.Quotient.mk ⟨f, hf⟩

/-- A cocycle `f` represents `0` in `LPCohomology B n` iff `f ∈ lpCoboundary B n`. -/
@[simp] theorem mkLPCohomology_eq_zero_iff (B : LeibnizBimodule R L V) (n : ℕ)
    (f : LPCochain R L V n) (hf : lpDifferential B n f = 0) :
    mkLPCohomology B n f hf = 0 ↔ f ∈ lpCoboundary B n := Submodule.Quotient.mk_eq_zero _

/-- Two `n`-cocycles define the same class in `LPCohomology B n` iff `f - g ∈ lpCoboundary B n`. -/
theorem mkLPCohomology_eq_iff (B : LeibnizBimodule R L V) (n : ℕ) (f g : LPCochain R L V n)
    (hf : lpDifferential B n f = 0) (hg : lpDifferential B n g = 0) :
    mkLPCohomology B n f hf = mkLPCohomology B n g hg ↔ f - g ∈ lpCoboundary B n :=
  Submodule.Quotient.eq _

/-- Canonical `R`-linear equivalence `LPCochain R L V 0 ≃ₗ[R] V`. -/
def lpCochainZeroEquiv : LPCochain R L V 0 ≃ₗ[R] V where
  toFun f := f ![]
  invFun v := MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ L) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext x; exact congrArg f (Subsingleton.elim ![] x)
  right_inv _ := rfl

/-- Evaluating `lpCochainZeroEquiv f` yields `f ![]`. -/
@[simp] theorem lpCochainZeroEquiv_apply (f : LPCochain R L V 0) : lpCochainZeroEquiv f = f ![] :=
  rfl

/-- Evaluating `lpCochainZeroEquiv.symm v` on any `0`-tuple yields `v`. -/
@[simp] theorem lpCochainZeroEquiv_symm_apply (v : V) (x : Fin 0 → L) :
    (lpCochainZeroEquiv (R := R) (L := L)).symm v x = v := rfl

/-- Canonical `R`-linear equivalence `LPCochain R L V 1 ≃ₗ[R] (L →ₗ[R] V)`. -/
def lpCochainOneEquiv : LPCochain R L V 1 ≃ₗ[R] (L →ₗ[R] V) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 1 ↦ L) V).trans
    (.congrRight lpCochainZeroEquiv)

/-- Evaluating `lpCochainOneEquiv f x` evaluates `f ![x]`. -/
@[simp] theorem lpCochainOneEquiv_apply (f : LPCochain R L V 1) (x : L) :
    lpCochainOneEquiv f x = f ![x] := by change f (Fin.cons x ![]) = f ![x]; rfl

/-- Evaluating `lpCochainOneEquiv.symm g y` evaluates `g (y 0)`. -/
@[simp] theorem lpCochainOneEquiv_symm_apply (g : L →ₗ[R] V) (y : Fin 1 → L) :
    lpCochainOneEquiv.symm g y = g (y 0) := rfl

/-- Canonical `R`-linear equivalence `LPCochain R L V 2 ≃ₗ[R] (L →ₗ[R] L →ₗ[R] V)`. -/
def lpCochainTwoEquiv : LPCochain R L V 2 ≃ₗ[R] (L →ₗ[R] L →ₗ[R] V) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 2 ↦ L) V).trans
    (.congrRight lpCochainOneEquiv)

/-- Evaluating `lpCochainTwoEquiv f x y` evaluates `f ![x, y]`. -/
@[simp] theorem lpCochainTwoEquiv_apply (f : LPCochain R L V 2) (x y : L) :
    lpCochainTwoEquiv f x y = f ![x, y] := by change f (Fin.cons x ![y]) = f ![x, y]; rfl

/-- Evaluating `lpCochainTwoEquiv.symm H z` evaluates `H (z 0) (z 1)`. -/
@[simp] theorem lpCochainTwoEquiv_symm_apply (H : L →ₗ[R] L →ₗ[R] V) (z : Fin 2 → L) :
    lpCochainTwoEquiv.symm H z = H (z 0) (z 1) := rfl

/-- Canonical `R`-linear equivalence `LPCochain R L V 3 ≃ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] V)`. -/
def lpCochainThreeEquiv : LPCochain R L V 3 ≃ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] V) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 3 ↦ L) V).trans
    (.congrRight lpCochainTwoEquiv)

/-- Evaluating `lpCochainThreeEquiv f x y z` evaluates `f ![x, y, z]`. -/
@[simp] theorem lpCochainThreeEquiv_apply (f : LPCochain R L V 3) (x y z : L) :
    lpCochainThreeEquiv f x y z = f ![x, y, z] := by
  change f (Fin.cons x ![y, z]) = f ![x, y, z]; rfl

/-- Evaluating `lpCochainThreeEquiv.symm Φ w` evaluates `Φ (w 0) (w 1) (w 2)`. -/
@[simp] theorem lpCochainThreeEquiv_symm_apply (Φ : L →ₗ[R] L →ₗ[R] L →ₗ[R] V) (w : Fin 3 → L) :
    lpCochainThreeEquiv.symm Φ w = Φ (w 0) (w 1) (w 2) := rfl

/-- Degree-`0` differential compatibility: `lpDifferential B 0` corresponds to `B.d0`. -/
theorem lpCochainOneEquiv_lpDifferential_zero (B : LeibnizBimodule R L V) (f : LPCochain R L V 0) :
    lpCochainOneEquiv (lpDifferential B 0 f) = B.d0 (lpCochainZeroEquiv f) := by
  ext x; have hemp : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} := ⟨fun ⟨⟨_, _⟩, hij⟩ ↦ by omega⟩
  have hinit : Fin.init ![x] = ![] := Subsingleton.elim _ _; simp [lpDifferential_apply, hinit]

/-- Degree-`1` differential compatibility: `lpDifferential B 1` corresponds to `B.d1`. -/
theorem lpCochainTwoEquiv_lpDifferential_one (B : LeibnizBimodule R L V) (f : LPCochain R L V 1) :
    lpCochainTwoEquiv (lpDifferential B 1 f) = B.d1 (lpCochainOneEquiv f) := by
  ext x y; have hemp : IsEmpty {q : Fin 1 × Fin 1 // q.1 < q.2} := ⟨fun ⟨⟨_, _⟩, hij⟩ ↦ by omega⟩
  simp only [lpCochainTwoEquiv_apply, LeibnizBimodule.d1_apply, lpCochainOneEquiv_apply,
    lpDifferential_apply, Fin.sum_univ_one]
  rw [← (splitLtPairsEquiv 0).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_empty]
  have hrem0 : (0 : Fin 2).removeNth ![x, y] = ![y] := by ext k; fin_cases k; rfl
  have hinit : Fin.init ![x, y] = ![x] := by ext k; fin_cases k; rfl
  have hlast : (![x, y] : Fin 2 → L) (Fin.last 1) = y := rfl
  have hbr : (0 : Fin 2).removeNth (Function.update ![x, y] 1 ⁅x, y⁆) = ![⁅x, y⁆] := by
    ext k; fin_cases k; rfl
  simp only [Fin.castSucc_zero, Fin.val_zero, neg_one_pow_succ_zsmul, pow_zero, one_smul,
    Matrix.cons_val_zero, hrem0, hinit, hlast, splitLtPairsEquiv, Equiv.coe_fn_mk,
    Fin.succ_zero_eq_one, zero_add, Matrix.cons_val_one, hbr, add_zero, neg_neg]; abel

/-- Degree-`2` differential compatibility: `lpDifferential B 2` corresponds to `B.d2`. -/
theorem lpCochainThreeEquiv_lpDifferential_two (B : LeibnizBimodule R L V) (f : LPCochain R L V 2) :
    lpCochainThreeEquiv (lpDifferential B 2 f) = B.d2 (lpCochainTwoEquiv f) := by
  ext x y z; have hemp : IsEmpty {q : Fin 1 × Fin 1 // q.1 < q.2} := ⟨fun ⟨⟨_, _⟩, hij⟩ ↦ by omega⟩
  simp only [lpCochainThreeEquiv_apply, LeibnizBimodule.d2_apply, lpCochainTwoEquiv_apply,
    lpDifferential_apply, Fin.sum_univ_two]
  rw [← (splitLtPairsEquiv 1).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_two,
    ← (splitLtPairsEquiv 0).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_empty]
  have hrem0 : (0 : Fin 3).removeNth ![x, y, z] = ![y, z] := by ext k; fin_cases k <;> rfl
  have hrem1 : (1 : Fin 3).removeNth ![x, y, z] = ![x, z] := by ext k; fin_cases k <;> rfl
  have hinit : Fin.init ![x, y, z] = ![x, y] := by ext k; fin_cases k <;> rfl
  have hlast : (![x, y, z] : Fin 3 → L) (Fin.last 2) = z := rfl
  have hb01 : (0 : Fin 3).removeNth (Function.update ![x, y, z] 1 ⁅x, y⁆) = ![⁅x, y⁆, z] := by
    ext k; fin_cases k <;> rfl
  have hb02 : (0 : Fin 3).removeNth (Function.update ![x, y, z] 2 ⁅x, z⁆) = ![y, ⁅x, z⁆] := by
    ext k; fin_cases k <;> rfl
  have hb12 : (1 : Fin 3).removeNth (Function.update ![x, y, z] 2 ⁅y, z⁆) = ![x, ⁅y, z⁆] := by
    ext k; fin_cases k <;> rfl
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.val_zero, Fin.val_one,
    neg_one_pow_succ_zsmul, pow_zero, one_smul, neg_neg, Matrix.cons_val_zero,
    Matrix.cons_val_one, hrem0, hrem1, hinit, hlast, splitLtPairsEquiv, Equiv.coe_fn_mk,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_add,
    show (![x, y, z] : Fin 3 → L) 2 = z from rfl, hb01, hb02, hb12, add_zero]; abel

/-- Explicit `6`-term characterization of Loday–Pirashvili `2`-cocycles `H : L →ₗ[R] L →ₗ[R] V`. -/
theorem d2_eq_zero_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) :
    B.d2 H = 0 ↔ ∀ x y z : L,
      B.lact x (H y z) - B.lact y (H x z) - B.ract (H x y) z -
        H ⁅x, y⁆ z - H y ⁅x, z⁆ + H x ⁅y, z⁆ = 0 := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · have hxyz : B.d2 H x y z = 0 := by simp [h]
    rw [LeibnizBimodule.d2_apply] at hxyz; rw [← hxyz]; abel
  · ext x y z; rw [LeibnizBimodule.d2_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, ← h x y z]; abel

/-- `R`-linear equivalence `LPCohomology B 0 ≃ₗ[R] B.HL0`. -/
def lpCohomologyZeroEquiv (B : LeibnizBimodule R L V) : LPCohomology B 0 ≃ₗ[R] B.HL0 := by
  have hbot : (lpCoboundary B 0).comap (lpCocycle B 0).subtype = ⊥ := by
    rw [lpCoboundary_zero, Submodule.comap_bot, LinearMap.ker_eq_bot]; exact Subtype.val_injective
  refine (Submodule.quotEquivOfEqBot _ hbot).trans
    { toFun := fun f ↦ ⟨lpCochainZeroEquiv f.1, by
        have hf := congrArg lpCochainOneEquiv f.2
        rwa [map_zero, lpCochainOneEquiv_lpDifferential_zero] at hf⟩
      invFun := fun v ↦ ⟨lpCochainZeroEquiv.symm v.1, lpCochainOneEquiv.injective <| by
        rw [map_zero, lpCochainOneEquiv_lpDifferential_zero, LinearEquiv.apply_symm_apply]
        exact v.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add lpCochainZeroEquiv _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul lpCochainZeroEquiv _ _)
      left_inv := fun f ↦ Subtype.ext (lpCochainZeroEquiv.symm_apply_apply f.1)
      right_inv := fun v ↦ Subtype.ext (lpCochainZeroEquiv.apply_symm_apply v.1) }

/-- `R`-linear equivalence `LPCohomology B 1 ≃ₗ[R] B.HL1`. -/
def lpCohomologyOneEquiv (B : LeibnizBimodule R L V) : LPCohomology B 1 ≃ₗ[R] B.HL1 := by
  let eCocycle : lpCocycle B 1 ≃ₗ[R] LinearMap.ker B.d1 :=
    { toFun := fun f ↦ ⟨lpCochainOneEquiv f.1, by
        have hf := congrArg lpCochainTwoEquiv f.2
        rwa [map_zero, lpCochainTwoEquiv_lpDifferential_one] at hf⟩
      invFun := fun g ↦ ⟨lpCochainOneEquiv.symm g.1, lpCochainTwoEquiv.injective <| by
        rw [map_zero, lpCochainTwoEquiv_lpDifferential_one, LinearEquiv.apply_symm_apply]
        exact g.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add lpCochainOneEquiv _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul lpCochainOneEquiv _ _)
      left_inv := fun f ↦ Subtype.ext (lpCochainOneEquiv.symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext (lpCochainOneEquiv.apply_symm_apply g.1) }
  refine Submodule.Quotient.equiv _ _ eCocycle ?_; ext ⟨f, hf⟩; constructor
  · rintro ⟨⟨f', hf'⟩, ⟨g, hg⟩, hEq⟩; refine ⟨lpCochainZeroEquiv g, ?_⟩
    have hval : lpCochainOneEquiv f' = f := congrArg Subtype.val hEq
    have hg' : lpDifferential B 0 g = f' := hg
    change B.d0 (lpCochainZeroEquiv g) = f
    rw [← hval, ← hg', lpCochainOneEquiv_lpDifferential_zero]
  · rintro ⟨v, hv⟩
    refine ⟨eCocycle.symm ⟨f, hf⟩, ⟨lpCochainZeroEquiv.symm v, lpCochainOneEquiv.injective ?_⟩,
      eCocycle.apply_symm_apply ⟨f, hf⟩⟩
    rw [lpCochainOneEquiv_lpDifferential_zero, LinearEquiv.apply_symm_apply]
    change B.d0 v = lpCochainOneEquiv (lpCochainOneEquiv.symm f)
    rw [LinearEquiv.apply_symm_apply]; exact hv

/-- `R`-linear equivalence `LPCohomology B 2 ≃ₗ[R] B.HL2`. -/
def lpCohomologyTwoEquiv (B : LeibnizBimodule R L V) : LPCohomology B 2 ≃ₗ[R] B.HL2 := by
  let eCocycle : lpCocycle B 2 ≃ₗ[R] B.Cocycle2 :=
    { toFun := fun f ↦ ⟨lpCochainTwoEquiv f.1, by
        have hf := congrArg lpCochainThreeEquiv f.2
        rwa [map_zero, lpCochainThreeEquiv_lpDifferential_two] at hf⟩
      invFun := fun g ↦ ⟨lpCochainTwoEquiv.symm g.1, lpCochainThreeEquiv.injective <| by
        rw [map_zero, lpCochainThreeEquiv_lpDifferential_two, LinearEquiv.apply_symm_apply]
        exact g.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add lpCochainTwoEquiv _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul lpCochainTwoEquiv _ _)
      left_inv := fun f ↦ Subtype.ext (lpCochainTwoEquiv.symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext (lpCochainTwoEquiv.apply_symm_apply g.1) }
  refine Submodule.Quotient.equiv _ B.coboundary2Submodule eCocycle ?_; ext ⟨f, hf⟩; constructor
  · rintro ⟨⟨f', hf'⟩, ⟨g, hg⟩, hEq⟩; refine ⟨lpCochainOneEquiv g, ?_⟩
    have hval : lpCochainTwoEquiv f' = f := congrArg Subtype.val hEq
    have hg' : lpDifferential B 1 g = f' := hg
    change B.d1 (lpCochainOneEquiv g) = f
    rw [← hval, ← hg', lpCochainTwoEquiv_lpDifferential_one]
  · rintro ⟨h, hh⟩
    refine ⟨eCocycle.symm ⟨f, hf⟩, ⟨lpCochainOneEquiv.symm h, lpCochainTwoEquiv.injective ?_⟩,
      eCocycle.apply_symm_apply ⟨f, hf⟩⟩
    rw [lpCochainTwoEquiv_lpDifferential_one, LinearEquiv.apply_symm_apply]
    change B.d1 h = lpCochainTwoEquiv (lpCochainTwoEquiv.symm f)
    rw [LinearEquiv.apply_symm_apply]; exact hh

end LodayPirashviliCohomology

/-! ### Section 2: Twisted relative Rota–Baxter operators, examples, and graph/induced algebras -/

section DefinitionsAndBasicExamples

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Relative Rota–Baxter operator `K : V →ₗ[R] L` on `L` with respect to `B`. -/
def IsRelativeRotaBaxterOp (B : LeibnizBimodule R L V) (K : V →ₗ[R] L) : Prop :=
  ∀ u v : V, ⁅K u, K v⁆ = K (B.lact (K u) v + B.ract u (K v))

/-- Definitional equality unfolding `IsRelativeRotaBaxterOp`. -/
theorem isRelativeRotaBaxterOp_def (B : LeibnizBimodule R L V) (K : V →ₗ[R] L) :
    IsRelativeRotaBaxterOp B K = ∀ u v : V, ⁅K u, K v⁆ = K (B.lact (K u) v + B.ract u (K v)) := rfl

/-- Pointwise characterization of `IsRelativeRotaBaxterOp B K`. -/
@[simp, grind =] theorem isRelativeRotaBaxterOp_iff (B : LeibnizBimodule R L V) (K : V →ₗ[R] L) :
    IsRelativeRotaBaxterOp B K ↔
      ∀ u v : V, ⁅K u, K v⁆ = K (B.lact (K u) v + B.ract u (K v)) := Iff.rfl

/-- An `R`-linear map `K : V →ₗ[R] L` is an `H`-twisted relative Rota–Baxter operator if
`⁅K u, K v⁆ = K (B.lact (K u) v + B.ract u (K v) + H (K u) (K v))` for all `u, v : V`. -/
def IsTwistedRotaBaxterOp (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : Prop :=
  ∀ u v : V, ⁅K u, K v⁆ = K (B.lact (K u) v + B.ract u (K v) + H (K u) (K v))

/-- Definitional equality unfolding `IsTwistedRotaBaxterOp`. -/
theorem isTwistedRotaBaxterOp_def (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : IsTwistedRotaBaxterOp B H K =
      ∀ u v : V, ⁅K u, K v⁆ = K (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) := rfl

/-- Pointwise characterization of `IsTwistedRotaBaxterOp B H K`. -/
@[simp, grind =] theorem isTwistedRotaBaxterOp_iff (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L) : IsTwistedRotaBaxterOp B H K ↔
      ∀ u v : V, ⁅K u, K v⁆ = K (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) := Iff.rfl

/-- Operator-form characterization of `IsTwistedRotaBaxterOp` via `rhoLeft` and `rhoRight`. -/
theorem isTwistedRotaBaxterOp_iff_rho (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : IsTwistedRotaBaxterOp B H K ↔
      ∀ u v : V, ⁅K u, K v⁆ = K (rhoLeft B (K u) v + rhoRight B (K v) u + H (K u) (K v)) := Iff.rfl

/-- Relative Rota–Baxter operators coincide with `0`-twisted relative Rota–Baxter operators. -/
theorem isTwistedRotaBaxterOp_zero_iff (B : LeibnizBimodule R L V) (K : V →ₗ[R] L) :
    IsTwistedRotaBaxterOp B 0 K ↔ IsRelativeRotaBaxterOp B K := by
  simp [IsTwistedRotaBaxterOp, IsRelativeRotaBaxterOp]

/-- For any invertible `1`-cochain `h : L ≃ₗ[R] V`, `-B.d1 h.toLinearMap` is a `2`-cocycle. -/
@[simp] theorem d2_neg_d1_eq_zero (B : LeibnizBimodule R L V) (h : L ≃ₗ[R] V) :
    B.d2 (-B.d1 h.toLinearMap) = 0 := by rw [map_neg, B.d2_d1_apply, neg_zero]

/-- Explicit evaluation of `-B.d1 h.toLinearMap` on `(h.symm u, h.symm v)` for `h : L ≃ₗ[R] V`. -/
theorem neg_d1_symm_apply (B : LeibnizBimodule R L V) (h : L ≃ₗ[R] V) (u v : V) :
    (-B.d1 h.toLinearMap) (h.symm u) (h.symm v) =
      -B.lact (h.symm u) v - B.ract u (h.symm v) + h ⁅h.symm u, h.symm v⁆ := by
  simp only [LinearMap.neg_apply, LeibnizBimodule.d1_apply, LinearEquiv.coe_coe,
    h.apply_symm_apply]; abel

/-- For any invertible `1`-cochain `h : L ≃ₗ[R] V`, `h.symm.toLinearMap` is a
`(-B.d1 h.toLinearMap)`-twisted relative Rota–Baxter operator. -/
theorem isTwistedRotaBaxterOp_symm_neg_d1 (B : LeibnizBimodule R L V) (h : L ≃ₗ[R] V) :
    IsTwistedRotaBaxterOp B (-B.d1 h.toLinearMap) h.symm.toLinearMap := by
  intro u v; simp only [LinearEquiv.coe_coe]; rw [neg_d1_symm_apply]
  have hcancel : B.lact (h.symm u) v + B.ract u (h.symm v) +
      (-B.lact (h.symm u) v - B.ract u (h.symm v) + h ⁅h.symm u, h.symm v⁆) =
      h ⁅h.symm u, h.symm v⁆ := by abel
  rw [hcancel, h.symm_apply_apply]

end DefinitionsAndBasicExamples

section NijenhuisExample

/-- Nijenhuis operator `N : L →ₗ[R] L` on a left Leibniz `R`-algebra `L`. -/
class IsLeibnizNijenhuisOp {R : Type u} {L : Type v} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] (N : L →ₗ[R] L) : Prop where
  /-- Nijenhuis identity `⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆)`. -/
  map_lie_nijenhuis (x y : L) : ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆)

section NijenhuisGeneral

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Characterizing equivalence for `IsLeibnizNijenhuisOp N`. -/
theorem isLeibnizNijenhuisOp_def (N : L →ₗ[R] L) :
    IsLeibnizNijenhuisOp N ↔ ∀ x y : L, ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) :=
  ⟨fun h ↦ h.map_lie_nijenhuis, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `IsLeibnizNijenhuisOp N`. -/
@[simp, grind =] theorem isLeibnizNijenhuisOp_iff {N : L →ₗ[R] L} :
    IsLeibnizNijenhuisOp N ↔ ∀ x y : L, ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) :=
  isLeibnizNijenhuisOp_def N

/-- The zero endomorphism is a Nijenhuis operator on every left Leibniz `R`-algebra. -/
instance instIsLeibnizNijenhuisOpZero : IsLeibnizNijenhuisOp (0 : L →ₗ[R] L) where
  map_lie_nijenhuis _ _ := by simp

/-- The identity endomorphism is a Nijenhuis operator on every left Leibniz `R`-algebra. -/
instance instIsLeibnizNijenhuisOpId : IsLeibnizNijenhuisOp (LinearMap.id : L →ₗ[R] L) where
  map_lie_nijenhuis _ _ := by simp

/-- Type synonym `L_N` equipping `L` with the Nijenhuis-deformed bracket. -/
def NijenhuisDeformed (_N : L →ₗ[R] L) : Type v := L

namespace NijenhuisDeformed

/-- Canonical equivalence `L ≃ NijenhuisDeformed N`. -/
def ofDeformed (N : L →ₗ[R] L) : L ≃ NijenhuisDeformed N := Equiv.refl L

/-- Additive group structure on `NijenhuisDeformed N` inherited from `L`. -/
instance instAddCommGroup (N : L →ₗ[R] L) : AddCommGroup (NijenhuisDeformed N) :=
  inferInstanceAs (AddCommGroup L)

/-- `R`-module structure on `NijenhuisDeformed N` inherited from `L`. -/
instance instModule (N : L →ₗ[R] L) : Module R (NijenhuisDeformed N) :=
  inferInstanceAs (Module R L)

/-- Identity `R`-linear map `Id : L →ₗ[R] NijenhuisDeformed N`. -/
def idMap (N : L →ₗ[R] L) : L →ₗ[R] NijenhuisDeformed N :=
  { toFun := ofDeformed N, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Deformed bracket `⁅x, y⁆_N = ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆` on `NijenhuisDeformed N`. -/
instance instBracket (N : L →ₗ[R] L) : Bracket (NijenhuisDeformed N) (NijenhuisDeformed N) where
  bracket x y := ofDeformed N (⁅N ((ofDeformed N).symm x), (ofDeformed N).symm y⁆ +
    ⁅(ofDeformed N).symm x, N ((ofDeformed N).symm y)⁆ -
    N ⁅(ofDeformed N).symm x, (ofDeformed N).symm y⁆)

/-- Evaluating `(ofDeformed N).symm` on `0` gives `0`. -/
@[simp, grind =] theorem symm_zero (N : L →ₗ[R] L) : (ofDeformed N).symm 0 = 0 := rfl

/-- `(ofDeformed N).symm` preserves addition. -/
@[simp, grind =] theorem symm_add (N : L →ₗ[R] L) (x y : NijenhuisDeformed N) :
    (ofDeformed N).symm (x + y) = (ofDeformed N).symm x + (ofDeformed N).symm y := rfl

/-- `(ofDeformed N).symm` preserves negation. -/
@[simp, grind =] theorem symm_neg (N : L →ₗ[R] L) (x : NijenhuisDeformed N) :
    (ofDeformed N).symm (-x) = -(ofDeformed N).symm x := rfl

/-- `(ofDeformed N).symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (N : L →ₗ[R] L) (r : R) (x : NijenhuisDeformed N) :
    (ofDeformed N).symm (r • x) = r • (ofDeformed N).symm x := rfl

/-- Evaluating `(ofDeformed N).symm` on `idMap N x` gives `x`. -/
@[simp, grind =] theorem symm_idMap (N : L →ₗ[R] L) (x : L) :
    (ofDeformed N).symm (idMap N x) = x := rfl

/-- Deformed bracket formula under `(ofDeformed N).symm`. -/
@[simp, grind =] theorem symm_lie (N : L →ₗ[R] L) (x y : NijenhuisDeformed N) :
    (ofDeformed N).symm ⁅x, y⁆ = ⁅N ((ofDeformed N).symm x), (ofDeformed N).symm y⁆ +
      ⁅(ofDeformed N).symm x, N ((ofDeformed N).symm y)⁆ -
      N ⁅(ofDeformed N).symm x, (ofDeformed N).symm y⁆ := rfl

/-- Deformed `LeftLeibnizRing` structure on `NijenhuisDeformed N`. -/
instance instLeftLeibnizRing (N : L →ₗ[R] L) [hN : IsLeibnizNijenhuisOp N] :
    LeftLeibnizRing (NijenhuisDeformed N) where
  add_lie x y z := (ofDeformed N).symm.injective <| by
    simp only [symm_lie, symm_add, map_add, LeftLeibnizRing.add_lie]; abel
  lie_add x y z := (ofDeformed N).symm.injective <| by
    simp only [symm_lie, symm_add, map_add, LeftLeibnizRing.lie_add]; abel
  leibniz_lie x y z := (ofDeformed N).symm.injective <| by
    let a := (ofDeformed N).symm x; let b := (ofDeformed N).symm y; let c := (ofDeformed N).symm z
    have hNbc : N ((ofDeformed N).symm ⁅y, z⁆) = ⁅N b, N c⁆ := (hN.map_lie_nijenhuis b c).symm
    have hNab : N ((ofDeformed N).symm ⁅x, y⁆) = ⁅N a, N b⁆ := (hN.map_lie_nijenhuis a b).symm
    have hNac : N ((ofDeformed N).symm ⁅x, z⁆) = ⁅N a, N c⁆ := (hN.map_lie_nijenhuis a c).symm
    change ⁅N a, ⁅N b, c⁆ + ⁅b, N c⁆ - N ⁅b, c⁆⁆ + ⁅a, N ((ofDeformed N).symm ⁅y, z⁆)⁆ -
        N ⁅a, ⁅N b, c⁆ + ⁅b, N c⁆ - N ⁅b, c⁆⁆ =
      (⁅N ((ofDeformed N).symm ⁅x, y⁆), c⁆ + ⁅⁅N a, b⁆ + ⁅a, N b⁆ - N ⁅a, b⁆, N c⁆ -
          N ⁅⁅N a, b⁆ + ⁅a, N b⁆ - N ⁅a, b⁆, c⁆) +
        (⁅N b, ⁅N a, c⁆ + ⁅a, N c⁆ - N ⁅a, c⁆⁆ + ⁅b, N ((ofDeformed N).symm ⁅x, z⁆)⁆ -
          N ⁅b, ⁅N a, c⁆ + ⁅a, N c⁆ - N ⁅a, c⁆⁆)
    rw [hNbc, hNab, hNac]
    simp only [LeftLeibnizRing.lie_sub, LeftLeibnizRing.lie_add, LeftLeibnizRing.sub_lie,
      LeftLeibnizRing.add_lie, map_sub, map_add]
    rw [hN.map_lie_nijenhuis a ⁅b, c⁆, hN.map_lie_nijenhuis ⁅a, b⁆ c,
      hN.map_lie_nijenhuis b ⁅a, c⁆]
    simp only [map_sub, map_add]
    rw [leibniz_lie (N a) (N b) c, leibniz_lie (N a) b (N c), leibniz_lie a (N b) (N c),
      leibniz_lie (N a) b c, leibniz_lie a (N b) c, leibniz_lie a b (N c), leibniz_lie a b c]
    simp only [map_add]; abel

/-- Deformed `LeftLeibnizAlgebra R` structure on `NijenhuisDeformed N`. -/
instance instLeftLeibnizAlgebra (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N] :
    LeftLeibnizAlgebra R (NijenhuisDeformed N) where
  smul_lie r x y := (ofDeformed N).symm.injective <| by
    simp only [symm_lie, symm_smul, map_smul, LeftLeibnizAlgebra.smul_lie, smul_sub, smul_add]
  lie_smul r x y := (ofDeformed N).symm.injective <| by
    simp only [symm_lie, symm_smul, map_smul, LeftLeibnizAlgebra.lie_smul, smul_sub, smul_add]

end NijenhuisDeformed

/-- A Nijenhuis operator `N` defines a left Leibniz algebra homomorphism `L_N → L`. -/
def nijenhuisToTargetHom (N : L →ₗ[R] L) [hN : IsLeibnizNijenhuisOp N] :
    LeibnizHom R (NijenhuisDeformed N) L where
  toLinearMap :=
    { toFun := fun x ↦ N ((NijenhuisDeformed.ofDeformed N).symm x)
      map_add' := fun _ _ ↦ map_add N _ _, map_smul' := fun r _ ↦ map_smul N r _ }
  map_lie' _ _ := (hN.map_lie_nijenhuis _ _).symm

/-- Applying `nijenhuisToTargetHom N` evaluates `N`. -/
@[simp] theorem nijenhuisToTargetHom_apply (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N]
    (x : NijenhuisDeformed N) :
    nijenhuisToTargetHom N x = N ((NijenhuisDeformed.ofDeformed N).symm x) := rfl

/-- Representation of `NijenhuisDeformed N` on `L` via `⁅N x, y⁆` and `⁅y, N x⁆`. -/
def nijenhuisBimodule (N : L →ₗ[R] L) [hN : IsLeibnizNijenhuisOp N] :
    LeibnizBimodule R (NijenhuisDeformed N) L where
  lact := (LeftLeibnizAlgebra.bracketBil R L).comp (nijenhuisToTargetHom N).toLinearMap
  ract := (LeftLeibnizAlgebra.bracketBil R L).compl₂ (nijenhuisToTargetHom N).toLinearMap
  lact_lact x y w := by
    change ⁅nijenhuisToTargetHom N x, ⁅nijenhuisToTargetHom N y, w⁆⁆ =
      ⁅nijenhuisToTargetHom N ⁅x, y⁆, w⁆ + ⁅nijenhuisToTargetHom N y, ⁅nijenhuisToTargetHom N x, w⁆⁆
    rw [LeibnizHom.map_lie, leibniz_lie]
  lact_ract x y w := by
    change ⁅nijenhuisToTargetHom N x, ⁅w, nijenhuisToTargetHom N y⁆⁆ =
      ⁅⁅nijenhuisToTargetHom N x, w⁆, nijenhuisToTargetHom N y⁆ + ⁅w, nijenhuisToTargetHom N ⁅x, y⁆⁆
    rw [LeibnizHom.map_lie, leibniz_lie]
  ract_lie x y w := by
    change ⁅w, nijenhuisToTargetHom N ⁅x, y⁆⁆ =
      ⁅⁅w, nijenhuisToTargetHom N x⁆, nijenhuisToTargetHom N y⁆ +
        ⁅nijenhuisToTargetHom N x, ⁅w, nijenhuisToTargetHom N y⁆⁆
    rw [LeibnizHom.map_lie, leibniz_lie]

/-- Left action of `nijenhuisBimodule N` evaluates `⁅N x, y⁆`. -/
@[simp] theorem nijenhuisBimodule_lact_apply (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N]
    (x : NijenhuisDeformed N) (y : L) :
    (nijenhuisBimodule N).lact x y = ⁅N ((NijenhuisDeformed.ofDeformed N).symm x), y⁆ := rfl

/-- Right action of `nijenhuisBimodule N` evaluates `⁅y, N x⁆`. -/
@[simp] theorem nijenhuisBimodule_ract_apply (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N]
    (y : L) (x : NijenhuisDeformed N) :
    (nijenhuisBimodule N).ract y x = ⁅y, N ((NijenhuisDeformed.ofDeformed N).symm x)⁆ := rfl

/-- Bilinear `2`-cochain `H : L_N × L_N → L` given by `H(x, y) = -N ⁅x, y⁆`. -/
def nijenhuisCocycle (N : L →ₗ[R] L) : NijenhuisDeformed N →ₗ[R] NijenhuisDeformed N →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ -N ⁅(NijenhuisDeformed.ofDeformed N).symm x,
      (NijenhuisDeformed.ofDeformed N).symm y⁆)
    (fun _ _ _ ↦ by simp only [NijenhuisDeformed.symm_add, LeftLeibnizRing.add_lie, map_add]; abel)
    (fun _ _ _ ↦ by
      simp only [NijenhuisDeformed.symm_smul, LeftLeibnizAlgebra.smul_lie, map_smul, smul_neg])
    (fun _ _ _ ↦ by simp only [NijenhuisDeformed.symm_add, LeftLeibnizRing.lie_add, map_add]; abel)
    (fun _ _ _ ↦ by
      simp only [NijenhuisDeformed.symm_smul, LeftLeibnizAlgebra.lie_smul, map_smul, smul_neg])

/-- Pointwise formula `nijenhuisCocycle N x y = -N ⁅x, y⁆`. -/
@[simp] theorem nijenhuisCocycle_apply (N : L →ₗ[R] L) (x y : NijenhuisDeformed N) :
    nijenhuisCocycle N x y =
      -N ⁅(NijenhuisDeformed.ofDeformed N).symm x, (NijenhuisDeformed.ofDeformed N).symm y⁆ := rfl

/-- `nijenhuisCocycle N` (`H(x, y) = -N ⁅x, y⁆`) is a `2`-cocycle of `NijenhuisDeformed N`. -/
@[simp] theorem d2_nijenhuisCocycle (N : L →ₗ[R] L) [hN : IsLeibnizNijenhuisOp N] :
    (nijenhuisBimodule N).d2 (nijenhuisCocycle N) = 0 := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
  let a := (NijenhuisDeformed.ofDeformed N).symm x
  let b := (NijenhuisDeformed.ofDeformed N).symm y
  let c := (NijenhuisDeformed.ofDeformed N).symm z
  simp only [LeibnizBimodule.d2_apply, LinearMap.zero_apply, nijenhuisBimodule_lact_apply,
    nijenhuisBimodule_ract_apply, nijenhuisCocycle_apply, NijenhuisDeformed.symm_lie,
    LeftLeibnizRing.lie_neg, LeftLeibnizRing.neg_lie]
  change -⁅N a, N ⁅b, c⁆⁆ - -⁅N b, N ⁅a, c⁆⁆ - -⁅N ⁅a, b⁆, N c⁆ -
      -N ⁅⁅N a, b⁆ + ⁅a, N b⁆ - N ⁅a, b⁆, c⁆ + -N ⁅a, ⁅N b, c⁆ + ⁅b, N c⁆ - N ⁅b, c⁆⁆ -
      -N ⁅b, ⁅N a, c⁆ + ⁅a, N c⁆ - N ⁅a, c⁆⁆ = 0
  rw [hN.map_lie_nijenhuis a ⁅b, c⁆, hN.map_lie_nijenhuis b ⁅a, c⁆,
    hN.map_lie_nijenhuis ⁅a, b⁆ c]
  simp only [LeftLeibnizRing.sub_lie, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_sub,
    LeftLeibnizRing.lie_add, map_sub, map_add]
  rw [leibniz_lie (N a) b c, leibniz_lie a (N b) c, leibniz_lie a b (N c), leibniz_lie a b c]
  simp only [map_add]; abel

/-- The identity map `Id : L →ₗ[R] NijenhuisDeformed N` is `(nijenhuisCocycle N)`-twisted. -/
theorem isTwistedRotaBaxterOp_nijenhuis_id (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N] :
    IsTwistedRotaBaxterOp (nijenhuisBimodule N) (nijenhuisCocycle N)
      (NijenhuisDeformed.idMap N) := by
  intro u v; apply (NijenhuisDeformed.ofDeformed N).symm.injective
  simp only [NijenhuisDeformed.symm_lie, NijenhuisDeformed.symm_idMap,
    nijenhuisBimodule_lact_apply, nijenhuisBimodule_ract_apply, nijenhuisCocycle_apply]; abel

end NijenhuisGeneral

section NijenhuisConcreteWitness

/-- Non-scalar unipotent Nijenhuis operator `(a, b) ↦ (a, a + b)` on `CyclicLeibniz R`. -/
def cyclicShearNijenhuis (R : Type u) [CommRing R] : CyclicLeibniz R →ₗ[R] CyclicLeibniz R :=
  { toFun := fun x ↦ CyclicLeibniz.mk x.1 (x.1 + x.2)
    map_add' := fun x y ↦ Prod.ext rfl
      (by change (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2); abel)
    map_smul' := fun r x ↦ Prod.ext rfl (by change r * x.1 + r * x.2 = r * (x.1 + x.2); ring) }

/-- `cyclicShearNijenhuis R` is a Nijenhuis operator on the non-Lie algebra `CyclicLeibniz R`. -/
instance instIsLeibnizNijenhuisOpCyclicShear (R : Type u) [CommRing R] :
    IsLeibnizNijenhuisOp (cyclicShearNijenhuis R) where
  map_lie_nijenhuis x y := Prod.ext (by change (0 : R) = 0 + 0 - 0; ring)
    (by change x.1 * y.1 = (0 + 0 - 0) + (x.1 * y.1 + x.1 * y.1 - (0 + x.1 * y.1)); ring)

end NijenhuisConcreteWitness
end NijenhuisExample

section MorphismsAndGraph

variable {R : Type u} {L : Type v} {V : Type w} {L' : Type w₁} {V' : Type w₂} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable [LeftLeibnizRing L'] [LeftLeibnizAlgebra R L'] [AddCommGroup V'] [Module R V']

/-- Morphism `(φ, ψ)` of twisted relative Rota–Baxter operators `(B, H, K) → (B', H', K')`. -/
def IsTwistedRotaBaxterHom (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (B' : LeibnizBimodule R L' V') (H' : L' →ₗ[R] L' →ₗ[R] V') (K' : V' →ₗ[R] L')
    (φ : LeibnizHom R L L') (ψ : V →ₗ[R] V') : Prop :=
  (φ : L →ₗ[R] L').comp K = K'.comp ψ ∧
    (∀ (x : L) (u : V), ψ (B.lact x u) = B'.lact (φ x) (ψ u)) ∧
    (∀ (x : L) (u : V), ψ (B.ract u x) = B'.ract (ψ u) (φ x)) ∧
    (∀ x y : L, ψ (H x y) = H' (φ x) (φ y))

/-- Definitional equality unfolding `IsTwistedRotaBaxterHom`. -/
theorem isTwistedRotaBaxterHom_def (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (B' : LeibnizBimodule R L' V') (H' : L' →ₗ[R] L' →ₗ[R] V') (K' : V' →ₗ[R] L')
    (φ : LeibnizHom R L L') (ψ : V →ₗ[R] V') :
    IsTwistedRotaBaxterHom B H K B' H' K' φ ψ = ((φ : L →ₗ[R] L').comp K = K'.comp ψ ∧
      (∀ (x : L) (u : V), ψ (B.lact x u) = B'.lact (φ x) (ψ u)) ∧
      (∀ (x : L) (u : V), ψ (B.ract u x) = B'.ract (ψ u) (φ x)) ∧
      (∀ x y : L, ψ (H x y) = H' (φ x) (φ y))) := rfl

/-- Simplification characterization of `IsTwistedRotaBaxterHom`. -/
@[simp, grind =] theorem isTwistedRotaBaxterHom_iff (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L) (B' : LeibnizBimodule R L' V')
    (H' : L' →ₗ[R] L' →ₗ[R] V') (K' : V' →ₗ[R] L') (φ : LeibnizHom R L L') (ψ : V →ₗ[R] V') :
    IsTwistedRotaBaxterHom B H K B' H' K' φ ψ ↔ (φ : L →ₗ[R] L').comp K = K'.comp ψ ∧
      (∀ (x : L) (u : V), ψ (B.lact x u) = B'.lact (φ x) (ψ u)) ∧
      (∀ (x : L) (u : V), ψ (B.ract u x) = B'.ract (ψ u) (φ x)) ∧
      (∀ x y : L, ψ (H x y) = H' (φ x) (φ y)) := Iff.rfl

/-- Identity morphism `(LeibnizHom.id, LinearMap.id)` of twisted relative Rota–Baxter operators. -/
theorem isTwistedRotaBaxterHom_id (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : IsTwistedRotaBaxterHom B H K B H K LeibnizHom.id LinearMap.id :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Morphisms of twisted relative Rota–Baxter operators compose componentwise. -/
theorem IsTwistedRotaBaxterHom.comp {L'' V'' : Type*}
    [LeftLeibnizRing L''] [LeftLeibnizAlgebra R L''] [AddCommGroup V''] [Module R V'']
    {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K : V →ₗ[R] L}
    {B' : LeibnizBimodule R L' V'} {H' : L' →ₗ[R] L' →ₗ[R] V'} {K' : V' →ₗ[R] L'}
    {B'' : LeibnizBimodule R L'' V''} {H'' : L'' →ₗ[R] L'' →ₗ[R] V''} {K'' : V'' →ₗ[R] L''}
    {φ₁ : LeibnizHom R L L'} {ψ₁ : V →ₗ[R] V'} {φ₂ : LeibnizHom R L' L''} {ψ₂ : V' →ₗ[R] V''}
    (h₂ : IsTwistedRotaBaxterHom B' H' K' B'' H'' K'' φ₂ ψ₂)
    (h₁ : IsTwistedRotaBaxterHom B H K B' H' K' φ₁ ψ₁) :
    IsTwistedRotaBaxterHom B H K B'' H'' K'' (φ₂.comp φ₁) (ψ₂.comp ψ₁) :=
  ⟨by rw [LeibnizHom.toLinearMap_comp, LinearMap.comp_assoc, h₁.1, ← LinearMap.comp_assoc, h₂.1,
      LinearMap.comp_assoc],
   fun x u ↦ by simp only [LinearMap.comp_apply, LeibnizHom.comp_apply, h₁.2.1, h₂.2.1],
   fun x u ↦ by simp only [LinearMap.comp_apply, LeibnizHom.comp_apply, h₁.2.2.1, h₂.2.2.1],
   fun x y ↦ by simp only [LinearMap.comp_apply, LeibnizHom.comp_apply, h₁.2.2.2, h₂.2.2.2]⟩

/-- The `H`-twisted semidirect product left Leibniz algebra `L ltimes_H V` on `L × V`. -/
abbrev TwistedSemidirect (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) : Type (max v w) := B.CocycleExt ⟨H, hH⟩

/-- Pair constructor `(x, u)` in `TwistedSemidirect B H hH`. -/
def TwistedSemidirect.mk {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {hH : B.d2 H = 0} (x : L) (u : V) : TwistedSemidirect B H hH := (x, u)

/-- First coordinate of `TwistedSemidirect.mk x u`. -/
@[simp] theorem TwistedSemidirect.fst_mk {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {hH : B.d2 H = 0} (x : L) (u : V) : (TwistedSemidirect.mk (hH := hH) x u).1 = x := rfl

/-- Second coordinate of `TwistedSemidirect.mk x u`. -/
@[simp] theorem TwistedSemidirect.snd_mk {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {hH : B.d2 H = 0} (x : L) (u : V) : (TwistedSemidirect.mk (hH := hH) x u).2 = u := rfl

/-- First coordinate of the `H`-twisted semidirect bracket. -/
@[simp] theorem TwistedSemidirect.fst_lie (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (p q : TwistedSemidirect B H hH) :
    (⁅p, q⁆ : TwistedSemidirect B H hH).1 = ⁅p.1, q.1⁆ := rfl

/-- Second coordinate of the `H`-twisted semidirect bracket. -/
@[simp] theorem TwistedSemidirect.snd_lie (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (p q : TwistedSemidirect B H hH) :
    (⁅p, q⁆ : TwistedSemidirect B H hH).2 = B.lact p.1 q.2 + B.ract p.2 q.1 + H p.1 q.1 := rfl

/-- Graph `R`-linear embedding `u ↦ (K u, u)` from `V` into `TwistedSemidirect B H hH`. -/
def graphLinearMap (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) : V →ₗ[R] TwistedSemidirect B H hH where
  toFun u := (K u, u)
  map_add' u v := Prod.ext (K.map_add u v) rfl
  map_smul' r u := Prod.ext (K.map_smul r u) rfl

/-- First coordinate of `graphLinearMap B H hH K u` is `K u`. -/
@[simp] theorem graphLinearMap_fst (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (u : V) : (graphLinearMap B H hH K u).1 = K u := rfl

/-- Second coordinate of `graphLinearMap B H hH K u` is `u`. -/
@[simp] theorem graphLinearMap_snd (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (u : V) : (graphLinearMap B H hH K u).2 = u := rfl

/-- Graph `R`-submodule `Gr(K) = {(K u, u) | u ∈ V}` inside `TwistedSemidirect B H hH`. -/
def graphSubmodule (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) : Submodule R (TwistedSemidirect B H hH) :=
  LinearMap.range (graphLinearMap B H hH K)

/-- Membership in `graphSubmodule B H hH K` as existence of `u : V` with `(K u, u) = p`. -/
theorem mem_graphSubmodule_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (p : TwistedSemidirect B H hH) :
    p ∈ graphSubmodule B H hH K ↔ ∃ u : V, graphLinearMap B H hH K u = p := Iff.rfl

/-- Equation characterization of `graphSubmodule`: `p ∈ Gr(K)` if and only if `p.1 = K p.2`. -/
@[simp, grind =] theorem mem_graphSubmodule_iff_fst_eq (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (p : TwistedSemidirect B H hH) :
    p ∈ graphSubmodule B H hH K ↔ p.1 = K p.2 :=
  ⟨fun ⟨u, hu⟩ ↦ by rw [← hu]; rfl, fun hp ↦ ⟨p.2, Prod.ext hp.symm rfl⟩⟩

/-- Graph characterization: `K : V →ₗ[R] L` is `H`-twisted iff `Gr(K)` is bracket-closed. -/
theorem isTwistedRotaBaxterOp_iff_graph_lie_mem (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) : IsTwistedRotaBaxterOp B H K ↔
      ∀ x ∈ graphSubmodule B H hH K, ∀ y ∈ graphSubmodule B H hH K,
        ⁅x, y⁆ ∈ graphSubmodule B H hH K := by
  simp only [isTwistedRotaBaxterOp_iff, mem_graphSubmodule_iff_fst_eq, TwistedSemidirect.fst_lie,
    TwistedSemidirect.snd_lie]
  exact ⟨fun hK x hx y hy ↦ by rw [hx, hy]; exact hK x.2 y.2,
    fun hgr u v ↦ hgr (K u, u) rfl (K v, v) rfl⟩

/-- Bundled left Leibniz subalgebra `Gr(K) ≤ L ltimes_H V` attached to `K`. -/
def graphSubalgebra (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) :
    LeftLeibnizSubalgebra R (TwistedSemidirect B H hH) where
  toSubmodule := graphSubmodule B H hH K
  lie_mem' hx hy := (isTwistedRotaBaxterOp_iff_graph_lie_mem B H hH K).mp hK _ hx _ hy

/-- Membership in `graphSubalgebra` reduces to `p.1 = K p.2`. -/
@[simp] theorem mem_graphSubalgebra_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (p : TwistedSemidirect B H hH) : p ∈ graphSubalgebra B H hH K hK ↔ p.1 = K p.2 :=
  mem_graphSubmodule_iff_fst_eq B H hH K p

/-- Type carrier `(V, ⁅·, ·⁆_K)` equipped with the left Leibniz algebra structure induced by `K`. -/
def InducedLeibniz (_B : LeibnizBimodule R L V) (_H : L →ₗ[R] L →ₗ[R] V) (_K : V →ₗ[R] L)
    (_hH : _B.d2 _H = 0) (_hK : IsTwistedRotaBaxterOp _B _H _K) : Type w := V

namespace InducedLeibniz

/-- Canonical equivalence `V ≃ InducedLeibniz B H K hH hK`. -/
def ofInduced (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) : V ≃ InducedLeibniz B H K hH hK :=
  Equiv.refl V

/-- Additive commutative group structure on `InducedLeibniz B H K hH hK`. -/
instance instAddCommGroup (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    AddCommGroup (InducedLeibniz B H K hH hK) := inferInstanceAs (AddCommGroup V)

/-- `R`-module structure on `InducedLeibniz B H K hH hK`. -/
instance instModule (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    Module R (InducedLeibniz B H K hH hK) := inferInstanceAs (Module R V)

/-- Canonical `R`-linear equivalence `V ≃ₗ[R] InducedLeibniz B H K hH hK`. -/
def ofInducedLinear (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) : V ≃ₗ[R] InducedLeibniz B H K hH hK :=
  LinearEquiv.refl R V

/-- Induced bracket `⁅u, v⁆_K = B.lact (K u) v + B.ract u (K v) + H (K u) (K v)`. -/
instance instBracket (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    Bracket (InducedLeibniz B H K hH hK) (InducedLeibniz B H K hH hK) where
  bracket u v := ofInduced B H K hH hK
    (B.lact (K ((ofInduced B H K hH hK).symm u)) ((ofInduced B H K hH hK).symm v) +
      B.ract ((ofInduced B H K hH hK).symm u) (K ((ofInduced B H K hH hK).symm v)) +
      H (K ((ofInduced B H K hH hK).symm u)) (K ((ofInduced B H K hH hK).symm v)))

/-- `(ofInduced B H K hH hK).symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K} :
    (ofInduced B H K hH hK).symm 0 = 0 := rfl

/-- `(ofInduced B H K hH hK).symm` preserves addition. -/
@[simp, grind =] theorem symm_add {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K}
    (u v : InducedLeibniz B H K hH hK) : (ofInduced B H K hH hK).symm (u + v) =
      (ofInduced B H K hH hK).symm u + (ofInduced B H K hH hK).symm v := rfl

/-- `(ofInduced B H K hH hK).symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K}
    (r : R) (u : InducedLeibniz B H K hH hK) :
    (ofInduced B H K hH hK).symm (r • u) = r • (ofInduced B H K hH hK).symm u := rfl

/-- Induced bracket formula under `(ofInduced B H K hH hK).symm`. -/
@[simp, grind =] theorem symm_lie {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K}
    (u v : InducedLeibniz B H K hH hK) : (ofInduced B H K hH hK).symm ⁅u, v⁆ =
      B.lact (K ((ofInduced B H K hH hK).symm u)) ((ofInduced B H K hH hK).symm v) +
        B.ract ((ofInduced B H K hH hK).symm u) (K ((ofInduced B H K hH hK).symm v)) +
        H (K ((ofInduced B H K hH hK).symm u)) (K ((ofInduced B H K hH hK).symm v)) := rfl

/-- `LeftLeibnizRing` instance on `InducedLeibniz B H K hH hK`, deduced via the graph embedding. -/
instance instLeftLeibnizRing (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    LeftLeibnizRing (InducedLeibniz B H K hH hK) where
  add_lie u v w := (ofInduced B H K hH hK).symm.injective <| by
    simp only [symm_lie, symm_add, map_add, LinearMap.add_apply]; abel
  lie_add u v w := (ofInduced B H K hH hK).symm.injective <| by
    simp only [symm_lie, symm_add, map_add]; abel
  leibniz_lie u v w := (ofInduced B H K hH hK).symm.injective <| by
    let u₀ := (ofInduced B H K hH hK).symm u; let v₀ := (ofInduced B H K hH hK).symm v
    let w₀ := (ofInduced B H K hH hK).symm w
    let gu : TwistedSemidirect B H hH := (K u₀, u₀)
    let gv : TwistedSemidirect B H hH := (K v₀, v₀)
    let gw : TwistedSemidirect B H hH := (K w₀, w₀)
    have hleib := congrArg Prod.snd (leibniz_lie gu gv gw)
    change (⁅gu, (⁅gv, gw⁆ : TwistedSemidirect B H hH)⁆ : TwistedSemidirect B H hH).2 =
      (⁅(⁅gu, gv⁆ : TwistedSemidirect B H hH), gw⁆ : TwistedSemidirect B H hH).2 +
        (⁅gv, (⁅gu, gw⁆ : TwistedSemidirect B H hH)⁆ : TwistedSemidirect B H hH).2 at hleib
    simp only [TwistedSemidirect.snd_lie, TwistedSemidirect.fst_lie] at hleib
    dsimp only [gu, gv, gw] at hleib; rw [hK v₀ w₀, hK u₀ v₀, hK u₀ w₀] at hleib
    simpa only [symm_add, symm_lie] using hleib

/-- `LeftLeibnizAlgebra R` instance on `InducedLeibniz B H K hH hK`. -/
instance instLeftLeibnizAlgebra (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    LeftLeibnizAlgebra R (InducedLeibniz B H K hH hK) where
  smul_lie r u v := (ofInduced B H K hH hK).symm.injective <| by
    simp only [symm_lie, symm_smul, map_smul, LinearMap.smul_apply, smul_add]
  lie_smul r u v := (ofInduced B H K hH hK).symm.injective <| by
    simp only [symm_lie, symm_smul, map_smul, smul_add]

end InducedLeibniz

/-- `K` as a left Leibniz algebra homomorphism `InducedLeibniz B H K hH hK → L`. -/
def inducedToTargetHom (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    LeibnizHom R (InducedLeibniz B H K hH hK) L where
  toLinearMap :=
    { toFun := fun u ↦ K ((InducedLeibniz.ofInduced B H K hH hK).symm u)
      map_add' := fun _ _ ↦ map_add K _ _, map_smul' := fun r _ ↦ map_smul K r _ }
  map_lie' _ _ := (hK _ _).symm

/-- Applying `inducedToTargetHom` evaluates `K`. -/
@[simp] theorem inducedToTargetHom_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K)
    (u : InducedLeibniz B H K hH hK) :
    inducedToTargetHom B H K hH hK u = K ((InducedLeibniz.ofInduced B H K hH hK).symm u) := rfl

/-- Left Leibniz algebra isomorphism `InducedLeibniz B H K hH hK ≃ graphSubalgebra B H hH K hK`. -/
def inducedEquivGraph (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    LeibnizEquiv R (InducedLeibniz B H K hH hK) (graphSubalgebra B H hH K hK) where
  toLinearEquiv :=
    { toFun := fun u ↦ ⟨(K ((InducedLeibniz.ofInduced B H K hH hK).symm u),
        (InducedLeibniz.ofInduced B H K hH hK).symm u),
        (mem_graphSubalgebra_iff B H hH K hK _).mpr rfl⟩
      invFun := fun p ↦ InducedLeibniz.ofInduced B H K hH hK p.1.2
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (K.map_add _ _) rfl)
      map_smul' := fun r _ ↦ Subtype.ext (Prod.ext (K.map_smul r _) rfl)
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext <| Prod.ext ((mem_graphSubalgebra_iff B H hH K hK p.1).mp
        p.2).symm rfl }
  map_lie' _ _ := Subtype.ext <| Prod.ext (hK _ _).symm rfl

/-- Second coordinate in `L × V` of `inducedEquivGraph B H K hH hK u` recovers `u`. -/
@[simp] theorem inducedEquivGraph_snd (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K)
    (u : InducedLeibniz B H K hH hK) :
    ((inducedEquivGraph B H K hH hK u : TwistedSemidirect B H hH)).2 =
      (InducedLeibniz.ofInduced B H K hH hK).symm u := rfl

end MorphismsAndGraph

section NewConstructions

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Adding a `1`-coboundary `B.d1 h` to a `2`-cocycle `H` preserves the `2`-cocycle condition. -/
theorem d2_add_d1 (B : LeibnizBimodule R L V) {H : L →ₗ[R] L →ₗ[R] V} (hH : B.d2 H = 0)
    (h : L →ₗ[R] V) : B.d2 (H + B.d1 h) = 0 := by rw [map_add, hH, B.d2_d1_apply, add_zero]

/-- Shear isomorphism `Ψ_h : L ltimes_H V ≃ L ltimes_{H + ∂h} V` sending `(x, u) ↦ (x, u - h x)`. -/
def semidirectShearEquiv (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (h : L →ₗ[R] V) :
    LeibnizEquiv R (TwistedSemidirect B H hH)
      (TwistedSemidirect B (H + B.d1 h) (d2_add_d1 B hH h)) where
  toLinearEquiv :=
    { toFun := fun p ↦ (p.1, p.2 - h p.1), invFun := fun p ↦ (p.1, p.2 + h p.1)
      map_add' := fun p q ↦ Prod.ext rfl <| by
        change (p.2 + q.2) - h (p.1 + q.1) = (p.2 - h p.1) + (q.2 - h q.1); rw [map_add]; abel
      map_smul' := fun r p ↦ Prod.ext rfl <| by
        change r • p.2 - h (r • p.1) = r • (p.2 - h p.1); rw [map_smul, smul_sub]
      left_inv := fun p ↦ Prod.ext rfl (sub_add_cancel p.2 (h p.1))
      right_inv := fun p ↦ Prod.ext rfl (add_sub_cancel_right p.2 (h p.1)) }
  map_lie' p q := Prod.ext rfl <| by
    change (B.lact p.1 q.2 + B.ract p.2 q.1 + H p.1 q.1) - h ⁅p.1, q.1⁆ =
      B.lact p.1 (q.2 - h q.1) + B.ract (p.2 - h p.1) q.1 + (H + B.d1 h) p.1 q.1
    simp only [map_sub, LinearMap.sub_apply, LinearMap.add_apply, LeibnizBimodule.d1_apply]; abel

/-- First coordinate of `semidirectShearEquiv B H hH h p` is `p.1`. -/
@[simp] theorem semidirectShearEquiv_fst (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (h : L →ₗ[R] V) (p : TwistedSemidirect B H hH) :
    (semidirectShearEquiv B H hH h p).1 = p.1 := rfl

/-- Second coordinate of `semidirectShearEquiv B H hH h p` is `p.2 - h p.1`. -/
@[simp] theorem semidirectShearEquiv_snd (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (h : L →ₗ[R] V) (p : TwistedSemidirect B H hH) :
    (semidirectShearEquiv B H hH h p).2 = p.2 - h p.1 := rfl

/-- Explicit `LinearEquiv` form of `1`-cochain modification. -/
theorem isTwistedRotaBaxterOp_comp_symm_of_sub {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} {K : V →ₗ[R] L} (hK : IsTwistedRotaBaxterOp B H K)
    (h : L →ₗ[R] V) (e : V ≃ₗ[R] V) (he : e.toLinearMap = (LinearMap.id : V →ₗ[R] V) - h.comp K) :
    IsTwistedRotaBaxterOp B (H + B.d1 h) (K.comp e.symm.toLinearMap) := by
  intro u v; let u₀ := e.symm u; let v₀ := e.symm v
  have he_apply : ∀ w : V, e w = w - h (K w) := fun w ↦ by
    change e.toLinearMap w = w - h (K w); rw [he]; rfl
  have hu : u = u₀ - h (K u₀) := by rw [← he_apply u₀, e.apply_symm_apply]
  have hv : v = v₀ - h (K v₀) := by rw [← he_apply v₀, e.apply_symm_apply]
  change ⁅K u₀, K v₀⁆ =
    K (e.symm (B.lact (K u₀) v + B.ract u (K v₀) + (H + B.d1 h) (K u₀) (K v₀)))
  have harg : B.lact (K u₀) v + B.ract u (K v₀) + (H + B.d1 h) (K u₀) (K v₀) =
      e (B.lact (K u₀) v₀ + B.ract u₀ (K v₀) + H (K u₀) (K v₀)) := by
    rw [he_apply]; nth_rw 1 [hv, hu]
    simp only [map_sub, LinearMap.sub_apply, LinearMap.add_apply, LeibnizBimodule.d1_apply,
      ← hK u₀ v₀]; abel
  rw [harg, e.symm_apply_apply, hK u₀ v₀]

/-- Modified operator `K ∘ (Id_V - h ∘ K)⁻¹ : V →ₗ[R] L` when `Id_V - h ∘ K` is bijective. -/
noncomputable def cochainModifiedOp (K : V →ₗ[R] L) (h : L →ₗ[R] V)
    (hbij : Function.Bijective ((LinearMap.id : V →ₗ[R] V) - h.comp K)) : V →ₗ[R] L :=
  K.comp (LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) - h.comp K) hbij).symm.toLinearMap

/-- Precomposing `cochainModifiedOp K h hbij` with `Id_V - h ∘ K` recovers `K`. -/
@[simp] theorem cochainModifiedOp_apply_sub (K : V →ₗ[R] L) (h : L →ₗ[R] V)
    (hbij : Function.Bijective ((LinearMap.id : V →ₗ[R] V) - h.comp K)) (u : V) :
    cochainModifiedOp K h hbij (u - h (K u)) = K u := by
  change K ((LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) - h.comp K) hbij).symm
    ((LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) - h.comp K) hbij) u)) = K u
  rw [LinearEquiv.symm_apply_apply]

/-- When `Id_V - h ∘ K` is bijective, `cochainModifiedOp K h hbij` is `(H + B.d1 h)`-twisted. -/
theorem isTwistedRotaBaxterOp_cochainModifiedOp {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} {K : V →ₗ[R] L} (hK : IsTwistedRotaBaxterOp B H K)
    (h : L →ₗ[R] V) (hbij : Function.Bijective ((LinearMap.id : V →ₗ[R] V) - h.comp K)) :
    IsTwistedRotaBaxterOp B (H + B.d1 h) (cochainModifiedOp K h hbij) :=
  isTwistedRotaBaxterOp_comp_symm_of_sub hK h
    (LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) - h.comp K) hbij)
    (LinearMap.ext fun _ ↦ rfl)

/-- `K`-admissible `1`-cocycle `β : L →ₗ[R] V` (`B.d1 β = 0` and `Id_V + β ∘ K` bijective). -/
def IsAdmissibleOneCocycle (B : LeibnizBimodule R L V) (K : V →ₗ[R] L) (β : L →ₗ[R] V) : Prop :=
  B.d1 β = 0 ∧ Function.Bijective ((LinearMap.id : V →ₗ[R] V) + β.comp K)

/-- Definitional equality unfolding `IsAdmissibleOneCocycle`. -/
theorem isAdmissibleOneCocycle_def (B : LeibnizBimodule R L V) (K : V →ₗ[R] L) (β : L →ₗ[R] V) :
    IsAdmissibleOneCocycle B K β =
      (B.d1 β = 0 ∧ Function.Bijective ((LinearMap.id : V →ₗ[R] V) + β.comp K)) := rfl

/-- Simplification characterization of `IsAdmissibleOneCocycle B K β`. -/
@[simp, grind =] theorem isAdmissibleOneCocycle_iff (B : LeibnizBimodule R L V) (K : V →ₗ[R] L)
    (β : L →ₗ[R] V) : IsAdmissibleOneCocycle B K β ↔
      B.d1 β = 0 ∧ Function.Bijective ((LinearMap.id : V →ₗ[R] V) + β.comp K) := Iff.rfl

/-- Gauge transformation `K_β = K ∘ (Id_V + β ∘ K)⁻¹ : V →ₗ[R] L` associated with `β`. -/
noncomputable def gaugeTransform {B : LeibnizBimodule R L V} (K : V →ₗ[R] L) (β : L →ₗ[R] V)
    (hβ : IsAdmissibleOneCocycle B K β) : V →ₗ[R] L :=
  K.comp (LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) + β.comp K) hβ.2).symm.toLinearMap

/-- Evaluating `gaugeTransform K β hβ` on `(Id_V + β ∘ K) u` recovers `K u`. -/
@[simp] theorem gaugeTransform_apply_add {B : LeibnizBimodule R L V} (K : V →ₗ[R] L)
    (β : L →ₗ[R] V) (hβ : IsAdmissibleOneCocycle B K β) (u : V) :
    gaugeTransform K β hβ (u + β (K u)) = K u := by
  change K ((LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) + β.comp K) hβ.2).symm
    ((LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) + β.comp K) hβ.2) u)) = K u
  rw [LinearEquiv.symm_apply_apply]

/-- For any `H`-twisted `K` and `K`-admissible `β`, `gaugeTransform K β hβ` is `H`-twisted. -/
theorem isTwistedRotaBaxterOp_gaugeTransform {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} {K : V →ₗ[R] L} (hK : IsTwistedRotaBaxterOp B H K)
    {β : L →ₗ[R] V} (hβ : IsAdmissibleOneCocycle B K β) :
    IsTwistedRotaBaxterOp B H (gaugeTransform K β hβ) := by
  have hHd1 : H + B.d1 (-β) = H := by rw [map_neg, hβ.1, neg_zero, add_zero]
  rw [← hHd1]
  exact isTwistedRotaBaxterOp_comp_symm_of_sub hK (-β)
    (LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) + β.comp K) hβ.2)
    (LinearMap.ext fun u ↦ by simp [sub_neg_eq_add])

/-- Induced Leibniz algebra isomorphism `Id_V + β ∘ K : (V, ⁅·, ·⁆_K) ≃ (V, ⁅·, ·⁆_{K_β})`. -/
noncomputable def gaugeInducedEquiv (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K)
    (β : L →ₗ[R] V) (hβ : IsAdmissibleOneCocycle B K β) :
    LeibnizEquiv R (InducedLeibniz B H K hH hK)
      (InducedLeibniz B H (gaugeTransform K β hβ) hH
        (isTwistedRotaBaxterOp_gaugeTransform hK hβ)) where
  toLinearEquiv :=
    { toFun := fun u ↦ InducedLeibniz.ofInduced B H (gaugeTransform K β hβ) hH
        (isTwistedRotaBaxterOp_gaugeTransform hK hβ)
        (((LinearMap.id : V →ₗ[R] V) + β.comp K) ((InducedLeibniz.ofInduced B H K hH hK).symm u))
      invFun := fun u ↦ InducedLeibniz.ofInduced B H K hH hK
        ((LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) + β.comp K) hβ.2).symm
          ((InducedLeibniz.ofInduced B H (gaugeTransform K β hβ) hH
            (isTwistedRotaBaxterOp_gaugeTransform hK hβ)).symm u))
      map_add' := fun _ _ ↦ map_add ((LinearMap.id : V →ₗ[R] V) + β.comp K) _ _
      map_smul' := fun r _ ↦ map_smul ((LinearMap.id : V →ₗ[R] V) + β.comp K) r _
      left_inv := fun _ ↦ (LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) + β.comp K)
        hβ.2).symm_apply_apply _
      right_inv := fun _ ↦ (LinearEquiv.ofBijective ((LinearMap.id : V →ₗ[R] V) + β.comp K)
        hβ.2).apply_symm_apply _ }
  map_lie' u v := by
    let u₀ := (InducedLeibniz.ofInduced B H K hH hK).symm u
    let v₀ := (InducedLeibniz.ofInduced B H K hH hK).symm v
    apply (InducedLeibniz.ofInduced B H (gaugeTransform K β hβ) hH
      (isTwistedRotaBaxterOp_gaugeTransform hK hβ)).symm.injective
    change (B.lact (K u₀) v₀ + B.ract u₀ (K v₀) + H (K u₀) (K v₀)) +
        β (K (B.lact (K u₀) v₀ + B.ract u₀ (K v₀) + H (K u₀) (K v₀))) =
      B.lact (gaugeTransform K β hβ (u₀ + β (K u₀))) (v₀ + β (K v₀)) +
        B.ract (u₀ + β (K u₀)) (gaugeTransform K β hβ (v₀ + β (K v₀))) +
        H (gaugeTransform K β hβ (u₀ + β (K u₀))) (gaugeTransform K β hβ (v₀ + β (K v₀)))
    rw [gaugeTransform_apply_add, gaugeTransform_apply_add, ← hK u₀ v₀]
    have hd1 : B.d1 β (K u₀) (K v₀) = 0 := by rw [hβ.1]; rfl
    rw [LeibnizBimodule.d1_apply] at hd1
    have hβlie : β ⁅K u₀, K v₀⁆ = B.lact (K u₀) (β (K v₀)) + B.ract (β (K u₀)) (K v₀) :=
      (sub_eq_zero.mp hd1).symm
    rw [hβlie, map_add, LinearMap.map_add₂]; abel

/-- Underlying evaluation formula `(gaugeInducedEquiv ... u) = u + β (K u)`. -/
@[simp] theorem gaugeInducedEquiv_symm_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K)
    (β : L →ₗ[R] V) (hβ : IsAdmissibleOneCocycle B K β) (u : InducedLeibniz B H K hH hK) :
    (InducedLeibniz.ofInduced B H (gaugeTransform K β hβ) hH
        (isTwistedRotaBaxterOp_gaugeTransform hK hβ)).symm
      (gaugeInducedEquiv B H K hH hK β hβ u) =
      (InducedLeibniz.ofInduced B H K hH hK).symm u +
        β (K ((InducedLeibniz.ofInduced B H K hH hK).symm u)) := rfl

end NewConstructions

end Papers.arxiv_2102_09752
