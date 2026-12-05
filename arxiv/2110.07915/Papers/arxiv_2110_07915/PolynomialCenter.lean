module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import Papers.arxiv_2110_07915.AssociatedSymmetricForm
public import Papers.arxiv_2110_07915.Center
public import TauCeti.RingTheory.LocalRing.Hessian

import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Hessian Centers, Jacobian Ideals, and Variable Elimination

Given `f : MvPolynomial σ k`, this module connects the multilinear center and joint radical of
`associatedSymmetricForm d f` with the Hessian matrix center `Z(f)` and Jacobian ideals:
1. `hessianCenterSubmodule`, `hessianCenter`, and
   `centerAlgEquivHessianCenter : center (associatedSymmetricForm d f) hd ≃ₐ[k] hessianCenter ...`
   (`Z(V, Θ) ≅ Z(f)`).
2. Under standard Lean axioms linear-derivative symmetry (`mem_hessianCenterSubmodule_of_pderiv_eq`,
   `[hlyz2, Lemma 3.10]`) and single-slot / permutation-invariant identities for
   `associatedSymmetricForm` (`associatedSymmetricForm_eq_update_toLin'`).
3. `pderivSpan`, `ker_directionalPDeriv_eq_jointRadical`,
   `jointRadical_associatedSymmetricForm_eq_of_jacobianIdeal_eq`,
   `exists_gl_matrix_pderiv_of_jacobianIdeal_eq` (`\eqref{jac}`),
   `jacobianIdeal_linearSubst_of_isUnit`, degenerate variable elimination on `σ₁ ⊕ σ₂`, and a
   joint non-vacuity and sharpness witness on the binary cubic Fermat form.

## Main declarations

* `hessianCenterSubmodule`, `mem_hessianCenterSubmodule_of_pderiv_eq`,
  `mem_hessianCenterSubmodule_iff_toLin'_mem_centerSubmodule`, `hessianCenter`,
  `centerAlgEquivHessianCenter`, `associatedSymmetricForm_eq_update_toLin'`,
  `associatedSymmetricForm_eq_comp_perm_toLin'`: Hessian center submodule and `k`-subalgebra `Z(f)`,
  isomorphism `Z(V, Θ) ≅ Z(f)`, and linear-derivative symmetry.
* `pderivSpan`, `pderivSpan_eq_of_jacobianIdeal_eq`, `ker_directionalPDeriv_eq_jointRadical`,
  `jointRadical_associatedSymmetricForm_eq_of_jacobianIdeal_eq`,
  `exists_gl_matrix_pderiv_of_jacobianIdeal_eq`, `eq_rename_aeval_sumElim_zero`,
  `eq_rename_and_jacobianIdeal_aeval_sumElim_eq`: Jacobian ideal span, joint radical invariance,
  Equation `\eqref{jac}`, and variable elimination.
* `cubicFermat_jointNondegenerate_and_hessianCenter_witness`: intended-domain non-vacuity and
  sharpness witness on `X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℚ`.

## Source correspondence

Corresponds to `main.tex` (lines 111–116, 386–406):
* Hessian center `Z(f)` and `Z(V, Θ) ≅ Z(f)` (`lines 386–387`): `hessianCenterSubmodule`,
  `hessianCenter`, `centerAlgEquivHessianCenter`.
* Linear-derivative Hessian symmetry and `\eqref{jac}` (`lines 393–403`):
  `mem_hessianCenterSubmodule_of_pderiv_eq`, `exists_gl_matrix_pderiv_of_jacobianIdeal_eq`.
* Reduction `\label{do}` (`lines 390–395`) and binary cubic Fermat witness:
  `eq_rename_and_jacobianIdeal_aeval_sumElim_eq`,
  `cubicFermat_jointNondegenerate_and_hessianCenter_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2110_07915

open MultilinearMap MvPolynomial

/-! ### Private symmetric multilinear helpers -/

section PrivateMultilinearHelpers

private theorem slotRadical_eq_of_isSymmetric {R ι M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {Θ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} (hΘ : Θ.IsSymmetric) (i j : ι) :
    Θ.slotRadical i = Θ.slotRadical j := by
  classical
  have hswap : Θ.domDomCongr (Equiv.swap i j) = Θ :=
    MultilinearMap.ext fun v ↦ hΘ.apply_comp (Equiv.swap i j) v
  have hrad := Θ.slotRadical_domDomCongr (Equiv.swap i j) i
  rw [hswap, Equiv.swap_apply_left] at hrad
  exact hrad.symm

private theorem jointRadical_eq_slotRadical_of_isSymmetric {k V T : Type*} {d : ℕ}
    [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid T] [Module k T]
    {Θ : (Fin d → V) →ₘₗ[k] T} (hΘ : Θ.IsSymmetric) (i₀ : Fin d) :
    jointRadical Θ = Θ.slotRadical i₀ := by
  ext u
  rw [mem_jointRadical_iff]
  exact ⟨fun h ↦ h i₀, fun h i ↦ slotRadical_eq_of_isSymmetric hΘ i i₀ ▸ h⟩

private theorem mem_centerSubmodule_iff_cons_of_isSymmetric {k V T : Type*} {e : ℕ}
    [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid T] [Module k T]
    {Θ : (Fin (e + 2) → V) →ₘₗ[k] T} (hΘ : Θ.IsSymmetric) (φ : Module.End k V) :
    φ ∈ centerSubmodule Θ ↔
      ∀ (x y : V) (w : Fin e → V),
        Θ (Fin.cons (φ x) (Fin.cons y w)) = Θ (Fin.cons x (Fin.cons (φ y) w)) := by
  rw [mem_centerSubmodule_iff]
  refine ⟨fun h x y w ↦ ?_, fun h i j v ↦ ?_⟩
  · let v : Fin (e + 2) → V := Fin.cons x (Fin.cons y w)
    have h0 : Function.update v 0 (φ (v 0)) = Fin.cons (φ x) (Fin.cons y w) := by
      ext s; cases s using Fin.cases <;> simp [v]
    have h1 : Function.update v 1 (φ (v 1)) = Fin.cons x (Fin.cons (φ y) w) := by
      ext s
      cases s using Fin.cases with
      | zero => simp [v]
      | succ s' =>
        cases s' using Fin.cases with
        | zero => simp [v]
        | succ s'' =>
          have hne : (s''.succ.succ : Fin (e + 2)) ≠ 1 := by
            intro h; exact Fin.succ_ne_zero s'' (Fin.succ_inj.mp h)
          rw [Function.update_of_ne hne]
          simp [v]
    simpa only [h0, h1] using h 0 1 v
  · suffices h0 : ∀ l : Fin (e + 2), l ≠ 0 →
        Θ (Function.update v 0 (φ (v 0))) = Θ (Function.update v l (φ (v l))) by
      have hi : Θ (Function.update v i (φ (v i))) = Θ (Function.update v 0 (φ (v 0))) := by
        rcases eq_or_ne i 0 with rfl | hi0
        · rfl
        · exact (h0 i hi0).symm
      have hj : Θ (Function.update v j (φ (v j))) = Θ (Function.update v 0 (φ (v 0))) := by
        rcases eq_or_ne j 0 with rfl | hj0
        · rfl
        · exact (h0 j hj0).symm
      exact hi.trans hj.symm
    intro l hl0
    let π : Equiv.Perm (Fin (e + 2)) := Equiv.swap 1 l
    have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hl0.symm
    have hπ1 : π 1 = l := Equiv.swap_apply_left 1 l
    let u : Fin (e + 2) → V := v ∘ π
    let w : Fin e → V := Fin.tail (Fin.tail u)
    have hlhs : (Function.update v 0 (φ (v 0))) ∘ π = Fin.cons (φ (u 0)) (Fin.cons (u 1) w) := by
      ext s
      cases s using Fin.cases with
      | zero => simp [u, hπ0]
      | succ s' =>
        have hs0 : π s'.succ ≠ 0 := fun hc ↦
          Fin.succ_ne_zero s' (π.injective (hc.trans hπ0.symm))
        cases s' using Fin.cases with
        | zero =>
          change Function.update v 0 (φ (v 0)) (π (Fin.succ 0)) = u 1
          rw [Function.update_of_ne hs0]
          rfl
        | succ s'' =>
          change Function.update v 0 (φ (v 0)) (π s''.succ.succ) = w s''
          rw [Function.update_of_ne hs0]
          rfl
    have hrhs : (Function.update v l (φ (v l))) ∘ π = Fin.cons (u 0) (Fin.cons (φ (u 1)) w) := by
      ext s
      cases s using Fin.cases with
      | zero =>
        have h0l : π 0 ≠ l := hπ0.symm ▸ hl0.symm
        change Function.update v l (φ (v l)) (π 0) = u 0
        rw [Function.update_of_ne h0l]
        rfl
      | succ s' =>
        cases s' using Fin.cases with
        | zero => simp [u, hπ1]
        | succ s'' =>
          have hsl : π s''.succ.succ ≠ l := fun hc ↦
            Fin.succ_ne_zero s'' (Fin.succ_inj.mp (π.injective (hc.trans hπ1.symm)))
          change Function.update v l (φ (v l)) (π s''.succ.succ) = w s''
          rw [Function.update_of_ne hsl]
          rfl
    rw [← hΘ.apply_comp π (Function.update v 0 (φ (v 0))),
      ← hΘ.apply_comp π (Function.update v l (φ (v l))), hlhs, hrhs]
    exact h (u 0) (u 1) w

end PrivateMultilinearHelpers

/-! ### 4. Hessian center `Z(f)`, linear-derivative symmetry, `Z(V, Θ) ≅ Z(f)`, and slot action -/

section HessianCenterCommRing

variable {σ k : Type*} [CommRing k]

/-- Symmetry of the polynomial Hessian matrix `TauCeti.hessian (MvPolynomial.pderiv (R := k)) f`. -/
theorem transpose_hessian_pderiv (f : MvPolynomial σ k) :
    (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f).transpose =
      TauCeti.hessian (MvPolynomial.pderiv (R := k)) f := by
  ext i j
  rw [Matrix.transpose_apply, TauCeti.hessian_apply, TauCeti.hessian_apply, pderiv_comm]

variable [Fintype σ]

/-- The **Hessian center submodule** `Z(f) ≤ Matrix σ σ k` of `f : MvPolynomial σ k`, consisting of
all `σ × σ` matrices `X` over `k` such that `H(f) * X.map C` equals its transpose. -/
def hessianCenterSubmodule (f : MvPolynomial σ k) : Submodule k (Matrix σ σ k) where
  carrier := {X : Matrix σ σ k |
    (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * X.map C).transpose =
      TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * X.map C}
  zero_mem' := by
    change (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f *
      (0 : Matrix σ σ k).map C).transpose = _
    rw [Matrix.map_zero C (_root_.map_zero C), Matrix.mul_zero, Matrix.transpose_zero]
  add_mem' {X Y} hX hY := by
    change (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * (X + Y).map C).transpose = _
    rw [Matrix.map_add C (map_add C) X Y, Matrix.mul_add, Matrix.transpose_add, hX, hY]
  smul_mem' c {X} hX := by
    change (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * (c • X).map C).transpose = _
    have hmap : (c • X).map C =
        (C c : MvPolynomial σ k) • (X.map C : Matrix σ σ (MvPolynomial σ k)) := by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, smul_eq_mul, map_mul]
    have hmul : TauCeti.hessian (MvPolynomial.pderiv (R := k)) f *
          ((C c : MvPolynomial σ k) • (X.map C : Matrix σ σ (MvPolynomial σ k))) =
        (C c : MvPolynomial σ k) •
          (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f *
            (X.map C : Matrix σ σ (MvPolynomial σ k))) :=
      Matrix.mul_smul (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f)
        (C c : MvPolynomial σ k) (X.map C : Matrix σ σ (MvPolynomial σ k))
    rw [hmap, hmul, Matrix.transpose_smul, hX]

theorem hessianCenterSubmodule_def (f : MvPolynomial σ k) :
    (hessianCenterSubmodule f : Set (Matrix σ σ k)) =
      {X : Matrix σ σ k |
        (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * X.map C).transpose =
          TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * X.map C} :=
  rfl

@[simp, grind =]
theorem mem_hessianCenterSubmodule_iff {f : MvPolynomial σ k} {X : Matrix σ σ k} :
    X ∈ hessianCenterSubmodule f ↔
      (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * X.map C).transpose =
        TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * X.map C :=
  Iff.rfl

theorem mem_hessianCenterSubmodule_iff_forall {f : MvPolynomial σ k} {X : Matrix σ σ k} :
    X ∈ hessianCenterSubmodule f ↔
      ∀ r s : σ,
        ∑ l : σ, C (X l s) * pderiv r (pderiv l f) =
          ∑ l : σ, C (X l r) * pderiv s (pderiv l f) := by
  rw [mem_hessianCenterSubmodule_iff, ← Matrix.ext_iff]
  refine forall_congr' fun s ↦ forall_congr' fun r ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.mul_apply, TauCeti.hessian_apply, Matrix.map_apply,
    mul_comm (pderiv _ _)]
  exact eq_comm

/-- If the partial derivatives of `g` are `k`-linear combinations of those of `f` via a matrix `A`,
`∀ i, pderiv i g = ∑ j, C (A j i) * pderiv j f`, then `A ∈ hessianCenterSubmodule f`. -/
theorem mem_hessianCenterSubmodule_of_pderiv_eq {f g : MvPolynomial σ k} {A : Matrix σ σ k}
    (hjac : ∀ i : σ, pderiv i g = ∑ j : σ, C (A j i) * pderiv j f) :
    A ∈ hessianCenterSubmodule f := by
  rw [mem_hessianCenterSubmodule_iff]
  have hentry (r s : σ) :
      (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f *
        (A.map C : Matrix σ σ (MvPolynomial σ k))) r s =
        pderiv r (pderiv s g) := by
    rw [hjac s, _root_.map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.hessian_apply, Matrix.map_apply, pderiv_C_mul, mul_comm]
  ext r i
  rw [Matrix.transpose_apply, hentry i r, hentry r i, pderiv_comm]

end HessianCenterCommRing

section HessianCenterField

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- Over a field `k` with `ringChar k = 0 ∨ d < ringChar k`, a matrix `X : Matrix σ σ k` belongs to
`hessianCenterSubmodule f` for a degree-`d` (`2 ≤ d`) homogeneous polynomial `f` if and only if
`Matrix.toLin' X` belongs to `centerSubmodule (associatedSymmetricForm d f)`. -/
theorem mem_hessianCenterSubmodule_iff_toLin'_mem_centerSubmodule {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hd2 : 2 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    (X : Matrix σ σ k) :
    X ∈ hessianCenterSubmodule f ↔
      Matrix.toLin' X ∈ centerSubmodule (associatedSymmetricForm d f) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hc1 : ((e + 2 : ℕ) : k) ≠ 0 :=
    natCast_ne_zero_of_pos_of_le_of_char_zero_or_lt (by omega) le_rfl hchar
  have hc2 : ((e + 1 : ℕ) : k) ≠ 0 :=
    natCast_ne_zero_of_pos_of_le_of_char_zero_or_lt (by omega) (by omega) hchar
  have hc : ((e + 2 : ℕ) : k)⁻¹ * ((e + 1 : ℕ) : k)⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero hc1) (inv_ne_zero hc2)
  have hchar_e : ringChar k = 0 ∨ e < ringChar k := hchar.imp id (fun h ↦ by omega)
  let Θ := associatedSymmetricForm (e + 2) f
  have hΘsymm : Θ.IsSymmetric := isSymmetric_associatedSymmetricForm (e + 2) f
  rw [mem_centerSubmodule_iff_cons_of_isSymmetric hΘsymm]
  have hbasis :
      (∀ (x y : σ → k) (w : Fin e → (σ → k)),
        Θ (Fin.cons (Matrix.toLin' X x) (Fin.cons y w)) =
          Θ (Fin.cons x (Fin.cons (Matrix.toLin' X y) w))) ↔
      ∀ r s : σ,
        (Θ.curryLeft (Matrix.toLin' X (Pi.single s 1))).curryLeft (Pi.single r 1) =
          (Θ.curryLeft (Pi.single s 1)).curryLeft (Matrix.toLin' X (Pi.single r 1)) := by
    refine ⟨fun h r s ↦ MultilinearMap.ext fun w ↦ h (Pi.single s 1) (Pi.single r 1) w,
      fun h x y w ↦ ?_⟩
    have hx : x = ∑ s : σ, x s • Pi.single s 1 := by ext i; simp [Pi.single_apply]
    have hy : y = ∑ r : σ, y r • Pi.single r 1 := by ext i; simp [Pi.single_apply]
    change (Θ.curryLeft (Matrix.toLin' X x)).curryLeft y w =
      (Θ.curryLeft x).curryLeft (Matrix.toLin' X y) w
    rw [hx, hy]
    simp only [_root_.map_sum, LinearMap.map_smul, sum_apply, smul_apply]
    have hsum_curryLeft' (F : σ → (Fin (e + 1) → σ → k) →ₘₗ[k] k) (z : σ → k) :
        (∑ s : σ, x s • F s).curryLeft z = ∑ s : σ, x s • (F s).curryLeft z := by
      ext v; simp [MultilinearMap.curryLeft_apply, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (y r • ·) ?_
    rw [hsum_curryLeft' (fun s ↦ Θ.curryLeft (Matrix.toLin' X (Pi.single s 1))) (Pi.single r 1),
      hsum_curryLeft' (fun s ↦ Θ.curryLeft (Pi.single s 1)) (Matrix.toLin' X (Pi.single r 1))]
    simp only [sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (x s • ·) (DFunLike.congr_fun (h r s) w)
  rw [hbasis, mem_hessianCenterSubmodule_iff_forall]
  refine forall_congr' fun r ↦ forall_congr' fun s ↦ ?_
  have hlhs :
      (Θ.curryLeft (Matrix.toLin' X (Pi.single s 1))).curryLeft (Pi.single r 1) =
        (((e + 2 : ℕ) : k)⁻¹ * ((e + 1 : ℕ) : k)⁻¹) •
          associatedSymmetricForm e (∑ l : σ, C (X l s) * pderiv r (pderiv l f)) := by
    have hcur1 : Θ.curryLeft (Matrix.toLin' X (Pi.single s 1)) =
        ((e + 2 : ℕ) : k)⁻¹ •
          associatedSymmetricForm (e + 1)
            (directionalPDeriv f (Matrix.toLin' X (Pi.single s 1))) :=
      curryLeft_associatedSymmetricForm (e + 1) f _
    have hcur2 := congrArg (fun M : (Fin (e + 1) → σ → k) →ₘₗ[k] k ↦ M.curryLeft (Pi.single r 1))
      hcur1
    have hcur3 : (((((e + 2 : ℕ) : k)⁻¹ • associatedSymmetricForm (e + 1)
        (directionalPDeriv f (Matrix.toLin' X (Pi.single s 1))))).curryLeft (Pi.single r 1)) =
        ((e + 2 : ℕ) : k)⁻¹ •
          (associatedSymmetricForm (e + 1)
            (directionalPDeriv f (Matrix.toLin' X (Pi.single s 1)))).curryLeft (Pi.single r 1) :=
      rfl
    rw [hcur2, hcur3, curryLeft_associatedSymmetricForm_single, smul_smul]
    congr 1
    have hdir : pderiv r (directionalPDeriv f (Matrix.toLin' X (Pi.single s 1))) =
        ∑ l : σ, C (X l s) * pderiv r (pderiv l f) := by
      simp [directionalPDeriv_apply, _root_.map_sum, Matrix.toLin'_apply]
    rw [hdir]
  have hrhs :
      (Θ.curryLeft (Pi.single s 1)).curryLeft (Matrix.toLin' X (Pi.single r 1)) =
        (((e + 2 : ℕ) : k)⁻¹ * ((e + 1 : ℕ) : k)⁻¹) •
          associatedSymmetricForm e (∑ l : σ, C (X l r) * pderiv s (pderiv l f)) := by
    have hcur1 : Θ.curryLeft (Pi.single s 1) =
        ((e + 2 : ℕ) : k)⁻¹ • associatedSymmetricForm (e + 1) (pderiv s f) :=
      curryLeft_associatedSymmetricForm_single (e + 1) f s
    have hcur2 := congrArg (fun M : (Fin (e + 1) → σ → k) →ₘₗ[k] k ↦
        M.curryLeft (Matrix.toLin' X (Pi.single r 1))) hcur1
    have hcur3 : ((((e + 2 : ℕ) : k)⁻¹ •
        associatedSymmetricForm (e + 1) (pderiv s f)).curryLeft (Matrix.toLin' X (Pi.single r 1))) =
        ((e + 2 : ℕ) : k)⁻¹ •
          (associatedSymmetricForm (e + 1) (pderiv s f)).curryLeft
            (Matrix.toLin' X (Pi.single r 1)) := rfl
    rw [hcur2, hcur3, curryLeft_associatedSymmetricForm, smul_smul]
    congr 1
    have hdir : directionalPDeriv (pderiv s f) (Matrix.toLin' X (Pi.single r 1)) =
        ∑ l : σ, C (X l r) * pderiv s (pderiv l f) := by
      simp [directionalPDeriv_apply, pderiv_comm, Matrix.toLin'_apply]
    rw [hdir]
  have hhom_lhs : (∑ l : σ, C (X l s) * pderiv r (pderiv l f)).IsHomogeneous e :=
    IsHomogeneous.sum _ _ _ fun l _ ↦
      (show (pderiv r (pderiv l f)).IsHomogeneous e by simpa using hf.pderiv.pderiv).C_mul (X l s)
  have hhom_rhs : (∑ l : σ, C (X l r) * pderiv s (pderiv l f)).IsHomogeneous e :=
    IsHomogeneous.sum _ _ _ fun l _ ↦
      (show (pderiv s (pderiv l f)).IsHomogeneous e by simpa using hf.pderiv.pderiv).C_mul (X l r)
  constructor
  · intro h
    rw [hlhs, hrhs, h]
  · intro h
    rw [hlhs, hrhs] at h
    exact eq_of_associatedSymmetricForm_eq hhom_lhs hhom_rhs hchar_e
      (smul_right_injective ((Fin e → σ → k) →ₘₗ[k] k) hc h)

/-- The **Hessian center `k`-subalgebra** `Z(f) ≤ Matrix σ σ k` of a degree-`d` (`3 ≤ d`)
homogeneous polynomial `f` when `ringChar k = 0 ∨ d < ringChar k`, with underlying `k`-submodule
`hessianCenterSubmodule f`. -/
def hessianCenter {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) : Subalgebra k (Matrix σ σ k) where
  __ := hessianCenterSubmodule f
  one_mem' := by
    change (1 : Matrix σ σ k) ∈ hessianCenterSubmodule f
    rw [mem_hessianCenterSubmodule_iff_toLin'_mem_centerSubmodule hf (by omega) hchar,
      Matrix.toLin'_one]
    exact id_mem_centerSubmodule _
  mul_mem' {X Y} hX hY := by
    change X ∈ hessianCenterSubmodule f at hX
    change Y ∈ hessianCenterSubmodule f at hY
    change X * Y ∈ hessianCenterSubmodule f
    rw [mem_hessianCenterSubmodule_iff_toLin'_mem_centerSubmodule hf (by omega) hchar] at hX hY ⊢
    rw [Matrix.toLin'_mul]
    exact mul_mem_centerSubmodule hd hX hY
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine (hessianCenterSubmodule f).smul_mem c ?_
    rw [mem_hessianCenterSubmodule_iff_toLin'_mem_centerSubmodule hf (by omega) hchar,
      Matrix.toLin'_one]
    exact id_mem_centerSubmodule _

@[simp, grind =]
theorem mem_hessianCenter_iff {d : ℕ} {f : MvPolynomial σ k} {hf : f.IsHomogeneous d}
    {hd : 3 ≤ d} {hchar : ringChar k = 0 ∨ d < ringChar k} {X : Matrix σ σ k} :
    X ∈ hessianCenter hf hd hchar ↔
      (TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * X.map C).transpose =
        TauCeti.hessian (MvPolynomial.pderiv (R := k)) f * X.map C :=
  Iff.rfl

@[simp]
theorem toSubmodule_hessianCenter {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) :
    Subalgebra.toSubmodule (hessianCenter hf hd hchar) = hessianCenterSubmodule f :=
  rfl

/-- Canonical `k`-algebra isomorphism `Z(V, Θ) ≃ₐ[k] Z(f)` between the multilinear center of
`associatedSymmetricForm d f` (`3 ≤ d`) and the matrix Hessian center `hessianCenter hf hd hchar`.
-/
noncomputable def centerAlgEquivHessianCenter {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) :
    center (associatedSymmetricForm d f) hd ≃ₐ[k] hessianCenter hf hd hchar where
  toFun φ := ⟨Matrix.toLinAlgEquiv'.symm φ.1, by
    change Matrix.toLinAlgEquiv'.symm φ.1 ∈ hessianCenterSubmodule f
    rw [mem_hessianCenterSubmodule_iff_toLin'_mem_centerSubmodule hf (by omega) hchar]
    have hmem : (φ : Module.End k (σ → k)) ∈ centerSubmodule (associatedSymmetricForm d f) := φ.2
    have hlin : Matrix.toLin' (Matrix.toLinAlgEquiv'.symm (φ : Module.End k (σ → k))) =
        (φ : Module.End k (σ → k)) :=
      Matrix.toLinAlgEquiv'.apply_symm_apply (φ : Module.End k (σ → k))
    rwa [hlin]⟩
  invFun X := ⟨Matrix.toLinAlgEquiv' X.1, by
    rw [mem_center_iff_mem_centerSubmodule]
    exact (mem_hessianCenterSubmodule_iff_toLin'_mem_centerSubmodule hf (by omega) hchar X.1).mp
      X.2⟩
  left_inv φ := Subtype.ext (Matrix.toLinAlgEquiv'.apply_symm_apply φ.1)
  right_inv X := Subtype.ext (Matrix.toLinAlgEquiv'.symm_apply_apply X.1)
  map_mul' φ ψ := Subtype.ext (map_mul Matrix.toLinAlgEquiv'.symm φ.1 ψ.1)
  map_add' φ ψ := Subtype.ext (map_add Matrix.toLinAlgEquiv'.symm φ.1 ψ.1)
  commutes' c := Subtype.ext (AlgEquiv.commutes Matrix.toLinAlgEquiv'.symm c)

@[simp]
theorem coe_centerAlgEquivHessianCenter_apply {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    (φ : center (associatedSymmetricForm d f) hd) :
    ((centerAlgEquivHessianCenter hf hd hchar φ : hessianCenter hf hd hchar) : Matrix σ σ k) =
      Matrix.toLinAlgEquiv'.symm φ.1 :=
  rfl

@[simp]
theorem coe_centerAlgEquivHessianCenter_symm_apply {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    (X : hessianCenter hf hd hchar) :
    (((centerAlgEquivHessianCenter hf hd hchar).symm X :
      center (associatedSymmetricForm d f) hd) : Module.End k (σ → k)) =
        Matrix.toLinAlgEquiv' X.1 :=
  rfl

/-- Single-slot identity from linear partial-derivative relations: if `f` is homogeneous of degree
`d` (`2 ≤ d`), `ringChar k = 0 ∨ d < ringChar k`, and
`∀ i, pderiv i g = ∑ j, C (A j i) * pderiv j f`, then for every slot `r : Fin d` and tuple `v`,
`associatedSymmetricForm d g v` equals `associatedSymmetricForm d f` with `Matrix.toLin' A` applied
in slot `r`. -/
theorem associatedSymmetricForm_eq_update_toLin' {d : ℕ} {f g : MvPolynomial σ k}
    {A : Matrix σ σ k} (hf : f.IsHomogeneous d) (hd : 2 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k)
    (hjac : ∀ i : σ, pderiv i g = ∑ j : σ, C (A j i) * pderiv j f)
    (r : Fin d) (v : Fin d → (σ → k)) :
    associatedSymmetricForm d g v =
      associatedSymmetricForm d f (Function.update v r (Matrix.toLin' A (v r))) := by
  have hA_hess : A ∈ hessianCenterSubmodule f := mem_hessianCenterSubmodule_of_pderiv_eq hjac
  have hA_cent : Matrix.toLin' A ∈ centerSubmodule (associatedSymmetricForm d f) :=
    (mem_hessianCenterSubmodule_iff_toLin'_mem_centerSubmodule hf hd hchar A).mp hA_hess
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [← mem_centerSubmodule_iff.mp hA_cent 0 r v]
  have h0 : Function.update v 0 (Matrix.toLin' A (v 0)) =
      Fin.cons (Matrix.toLin' A (v 0)) (Fin.tail v) := by
    ext s; cases s using Fin.cases <;> simp [Fin.tail]
  have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
  rw [h0]
  conv_lhs => rw [hv]
  change (associatedSymmetricForm (e + 2) g).curryLeft (v 0) (Fin.tail v) =
    (associatedSymmetricForm (e + 2) f).curryLeft (Matrix.toLin' A (v 0)) (Fin.tail v)
  rw [curryLeft_associatedSymmetricForm, curryLeft_associatedSymmetricForm,
    directionalPDeriv_eq_of_pderiv_eq hjac (v 0)]

/-- Full permutation-invariant symmetric-equivalence identity for `(Matrix.toLin' A, id, …, id)`
when `∀ i, pderiv i g = ∑ j, C (A j i) * pderiv j f`: for every reordering `π : Equiv.Perm (Fin d)`
and `v : Fin d → (σ → k)`, applying `Matrix.toLin' A` in the slot where `π s = 0` and `id` in all
other slots sends `associatedSymmetricForm d f` to `associatedSymmetricForm d g`. -/
theorem associatedSymmetricForm_eq_comp_perm_toLin' {d : ℕ} {f g : MvPolynomial σ k}
    {A : Matrix σ σ k} (hf : f.IsHomogeneous d) (hd : 2 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k)
    (hjac : ∀ i : σ, pderiv i g = ∑ j : σ, C (A j i) * pderiv j f)
    (π : Equiv.Perm (Fin d)) (v : Fin d → (σ → k)) :
    associatedSymmetricForm d g v =
      associatedSymmetricForm d f (fun s ↦
        Function.update (fun _ : Fin d ↦ (LinearMap.id : Module.End k (σ → k)))
          ⟨0, by omega⟩ (Matrix.toLin' A) (π s) (v s)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let r : Fin d := π.symm i₀
  have hfun : (fun s ↦
      Function.update (fun _ : Fin d ↦ (LinearMap.id : Module.End k (σ → k)))
        i₀ (Matrix.toLin' A) (π s) (v s)) =
      Function.update v r (Matrix.toLin' A (v r)) := by
    ext s
    rcases eq_or_ne s r with rfl | hsr
    · simp [r]
    · have hπ : π s ≠ i₀ := fun hc ↦ hsr (by rw [← π.symm_apply_apply s, hc])
      simp [hsr, hπ]
  rw [hfun]
  exact associatedSymmetricForm_eq_update_toLin' hf hd hchar hjac r v

end HessianCenterField

/-! ### 5. Jacobian ideal span, joint radical, transition matrix, and variable elimination -/

section JacobianIdealCommRing

/-- The `k`-submodule `E(f) ≤ MvPolynomial σ k` spanned by all first-order partial derivatives
`pderiv i f` (`i : σ`). -/
noncomputable def pderivSpan {σ k : Type*} [CommSemiring k] (f : MvPolynomial σ k) :
    Submodule k (MvPolynomial σ k) :=
  Submodule.span k (Set.range fun i : σ ↦ pderiv i f)

theorem pderivSpan_def {σ k : Type*} [CommSemiring k] (f : MvPolynomial σ k) :
    pderivSpan f = Submodule.span k (Set.range fun i : σ ↦ pderiv i f) :=
  rfl

@[simp]
theorem pderiv_mem_pderivSpan {σ k : Type*} [CommSemiring k] (f : MvPolynomial σ k) (i : σ) :
    pderiv i f ∈ pderivSpan f :=
  Submodule.subset_span ⟨i, rfl⟩

theorem range_directionalPDeriv_eq_pderivSpan {σ k : Type*} [CommSemiring k] [Fintype σ]
    (f : MvPolynomial σ k) :
    LinearMap.range (directionalPDeriv f) = pderivSpan f := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [directionalPDeriv_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      by simpa only [smul_eq_C_mul] using (pderivSpan f).smul_mem (u i) (pderiv_mem_pderivSpan f i)
  · rw [pderivSpan_def, Submodule.span_le, Set.range_subset_iff]
    intro i
    exact ⟨Pi.single i 1, directionalPDeriv_single f i⟩

/-- If two homogeneous polynomials `f` and `g` of the same degree `d` have the same Jacobian ideal,
then their partial derivatives span the same `k`-submodule (`pderivSpan f = pderivSpan g`). -/
theorem pderivSpan_eq_of_jacobianIdeal_eq {σ k : Type*} [CommRing k] {d : ℕ}
    {f g : MvPolynomial σ k} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g) :
    pderivSpan f = pderivSpan g := by
  have hcomp {p : MvPolynomial σ k} (hp : p.IsHomogeneous d) {q : MvPolynomial σ k}
      (hq : q ∈ MvPolynomial.jacobianIdeal p) :
      homogeneousComponent (d - 1) q ∈ pderivSpan p := by
    change q ∈ RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) p at hq
    rw [RingTheory.jacobianIdeal_def, Finsupp.mem_span_range_iff_exists_finsupp] at hq
    obtain ⟨c, rfl⟩ := hq
    rw [Finsupp.sum, _root_.map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_eq_mul, hp.pderiv.homogeneousComponent_mul_right _ (d - 1),
      ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl (d - 1)) h), Nat.sub_self,
      homogeneousComponent_zero, ← smul_eq_C_mul]
    exact (pderivSpan p).smul_mem _ (pderiv_mem_pderivSpan p i)
  have hle {p p' : MvPolynomial σ k} (hp : p.IsHomogeneous d) (hp' : p'.IsHomogeneous d)
      (hJp : MvPolynomial.jacobianIdeal p ≤ MvPolynomial.jacobianIdeal p') :
      pderivSpan p ≤ pderivSpan p' := by
    rw [pderivSpan_def, Submodule.span_le, Set.range_subset_iff]
    intro i
    have hmem : pderiv i p ∈ MvPolynomial.jacobianIdeal p' :=
      hJp (RingTheory.derivation_mem_jacobianIdeal _ p i)
    have hhom : homogeneousComponent (d - 1) (pderiv i p) = pderiv i p :=
      homogeneousComponent_eq_self hp.pderiv
    rw [← hhom]
    exact hcomp hp' hmem
  exact le_antisymm (hle hf hg hJ.le) (hle hg hf hJ.ge)

/-- Under an invertible linear change of variables `M` (`IsUnit M.det`), the Jacobian ideal of
`linearSubst M f` equals `Ideal.map (linearSubst M) (jacobianIdeal f)`. -/
theorem jacobianIdeal_linearSubst_of_isUnit {σ k : Type*} [CommRing k] [Fintype σ] [DecidableEq σ]
    {M : Matrix σ σ k} (hM : IsUnit M.det) (f : MvPolynomial σ k) :
    MvPolynomial.jacobianIdeal (linearSubst M f) =
      Ideal.map (linearSubst M) (MvPolynomial.jacobianIdeal f) := by
  have hle (N : Matrix σ σ k) (p : MvPolynomial σ k) :
      MvPolynomial.jacobianIdeal (linearSubst N p) ≤
        Ideal.map (linearSubst N) (MvPolynomial.jacobianIdeal p) := by
    rw [RingTheory.jacobianIdeal_le_iff]
    intro j
    rw [pderiv_linearSubst]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (RingTheory.derivation_mem_jacobianIdeal _ p i))
  refine le_antisymm (hle M f) ?_
  have hinv_f : linearSubst M⁻¹ (linearSubst M f) = f := by
    rw [← linearSubst_mul_apply, Matrix.mul_nonsing_inv M hM, linearSubst_one, AlgHom.id_apply]
  have hinv_le : MvPolynomial.jacobianIdeal f ≤
      Ideal.map (linearSubst M⁻¹ : MvPolynomial σ k →+* MvPolynomial σ k)
        (MvPolynomial.jacobianIdeal (linearSubst M f)) := by
    calc MvPolynomial.jacobianIdeal f
        = MvPolynomial.jacobianIdeal (linearSubst M⁻¹ (linearSubst M f)) := by rw [hinv_f]
      _ ≤ Ideal.map (linearSubst M⁻¹ : MvPolynomial σ k →+* MvPolynomial σ k)
          (MvPolynomial.jacobianIdeal (linearSubst M f)) := hle M⁻¹ (linearSubst M f)
  have hstep := Ideal.map_mono (f := (linearSubst M : MvPolynomial σ k →+* MvPolynomial σ k))
    hinv_le
  have hcomp : (linearSubst M : MvPolynomial σ k →+* MvPolynomial σ k).comp
      (linearSubst M⁻¹ : MvPolynomial σ k →+* MvPolynomial σ k) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp [RingHom.comp_apply]
    · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, RingHom.id_apply]
      rw [← AlgHom.comp_apply, ← linearSubst_mul, Matrix.nonsing_inv_mul M hM, linearSubst_one,
        AlgHom.id_apply]
  rwa [Ideal.map_map, hcomp, Ideal.map_id] at hstep

/-- Invertible `linearSubst` preserves and reflects equality of Jacobian ideals. -/
theorem jacobianIdeal_linearSubst_eq_iff {σ k : Type*} [CommRing k] [Fintype σ] [DecidableEq σ]
    {M : Matrix σ σ k} (hM : IsUnit M.det) {f g : MvPolynomial σ k} :
    MvPolynomial.jacobianIdeal (linearSubst M f) =
      MvPolynomial.jacobianIdeal (linearSubst M g) ↔
      MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [jacobianIdeal_linearSubst_of_isUnit hM, jacobianIdeal_linearSubst_of_isUnit hM, h]⟩
  have hM_inv : IsUnit M⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hM.ringInverse
  have hmap := congrArg (Ideal.map (linearSubst M⁻¹)) h
  rw [← jacobianIdeal_linearSubst_of_isUnit hM_inv,
    ← jacobianIdeal_linearSubst_of_isUnit hM_inv, ← linearSubst_mul_apply,
    ← linearSubst_mul_apply, Matrix.mul_nonsing_inv M hM, linearSubst_one, AlgHom.id_apply,
    AlgHom.id_apply] at hmap
  exact hmap

/-- If `f : MvPolynomial (σ₁ ⊕ σ₂) k` satisfies `pderiv (Sum.inr j) f = 0` for all `j : σ₂`, then
specializing the `σ₂`-variables to `0` maps `jacobianIdeal f` onto the Jacobian ideal of
`aeval (Sum.elim X 0) f`. -/
theorem jacobianIdeal_aeval_sumElim_zero {σ₁ σ₂ k : Type*} [CommRing k]
    {f : MvPolynomial (σ₁ ⊕ σ₂) k} (hf_inr : ∀ j : σ₂, pderiv (Sum.inr j) f = 0) :
    MvPolynomial.jacobianIdeal (aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) 0) f) =
      Ideal.map (aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) 0))
        (MvPolynomial.jacobianIdeal f) := by
  let π : MvPolynomial (σ₁ ⊕ σ₂) k →ₐ[k] MvPolynomial σ₁ k :=
    aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) 0)
  have hC0 : (C : k →+* MvPolynomial σ₁ k) ∘ (0 : σ₂ → k) = 0 := by ext j; simp
  have hπ_inl (i : σ₁) : π (pderiv (Sum.inl i) f) = pderiv i (π f) := by
    simpa only [π, hC0] using aeval_sumElim_pderiv_inl f (0 : σ₂ → k) i
  change RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) (π f) =
    Ideal.map (π : MvPolynomial (σ₁ ⊕ σ₂) k →+* MvPolynomial σ₁ k)
      (RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) f)
  rw [RingTheory.jacobianIdeal_def, RingTheory.jacobianIdeal_def, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    change pderiv i (π f) ∈ _
    rw [← hπ_inl i]
    exact Ideal.subset_span ⟨pderiv (Sum.inl i) f, ⟨Sum.inl i, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    cases x with
    | inl i =>
      change π (pderiv (Sum.inl i) f) ∈ _
      rw [hπ_inl i]
      exact Ideal.subset_span ⟨i, rfl⟩
    | inr j =>
      change π (pderiv (Sum.inr j) f) ∈ _
      rw [hf_inr j, _root_.map_zero]
      exact Ideal.zero_mem _

end JacobianIdealCommRing

section JacobianIdealField

variable {σ k : Type*} [Field k] [Fintype σ]

/-- For a homogeneous polynomial `f` of degree `d ≥ 1` with `ringChar k = 0 ∨ d < ringChar k`,
`LinearMap.ker (directionalPDeriv f)` coincides with `jointRadical (associatedSymmetricForm d f)`.
-/
theorem ker_directionalPDeriv_eq_jointRadical {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hd1 : 1 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) :
    LinearMap.ker (directionalPDeriv f) = jointRadical (associatedSymmetricForm d f) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have he1 : ((e + 1 : ℕ) : k) ≠ 0 := natCast_ne_zero_of_char_zero_or_lt hd1 hchar
  have hchar_e : ringChar k = 0 ∨ e < ringChar k := hchar.imp id (fun h ↦ by omega)
  rw [jointRadical_eq_slotRadical_of_isSymmetric (isSymmetric_associatedSymmetricForm (e + 1) f) 0,
    MultilinearMap.slotRadical_zero_eq_ker_curryLeft]
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_ker, curryLeft_associatedSymmetricForm,
    smul_eq_zero_iff_right (inv_ne_zero he1)]
  refine ⟨fun hu ↦ by rw [hu, associatedSymmetricForm_zero], fun hu ↦ ?_⟩
  rw [← associatedSymmetricForm_zero (σ := σ) (k := k) e] at hu
  exact eq_of_associatedSymmetricForm_eq
    (show (directionalPDeriv f u).IsHomogeneous e by
      simpa using isHomogeneous_directionalPDeriv hf u)
    (isHomogeneous_zero σ k e) hchar_e hu

/-- If `f` and `g` are homogeneous polynomials of degree `d ≥ 2` with
`ringChar k = 0 ∨ d < ringChar k` and `jacobianIdeal f = jacobianIdeal g`, then their associated
symmetric `d`-linear forms have identical joint radicals. -/
theorem jointRadical_associatedSymmetricForm_eq_of_jacobianIdeal_eq {d : ℕ}
    {f g : MvPolynomial σ k} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) (hd2 : 2 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k)
    (hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g) :
    jointRadical (associatedSymmetricForm d f) = jointRadical (associatedSymmetricForm d g) := by
  have hd1 : 1 ≤ d := by omega
  have hd_sub : ((d - 1 : ℕ) : k) ≠ 0 :=
    natCast_ne_zero_of_pos_of_le_of_char_zero_or_lt (by omega) (by omega) hchar
  rw [← ker_directionalPDeriv_eq_jointRadical hf hd1 hchar,
    ← ker_directionalPDeriv_eq_jointRadical hg hd1 hchar]
  have hspan : pderivSpan f = pderivSpan g := pderivSpan_eq_of_jacobianIdeal_eq hf hg hJ
  have hle {p q : MvPolynomial σ k} (hq : q.IsHomogeneous d)
      (hsp : pderivSpan q ≤ pderivSpan p) :
      LinearMap.ker (directionalPDeriv p) ≤ LinearMap.ker (directionalPDeriv q) := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    let Du : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
      ∑ i : σ, u i • (MvPolynomial.pderiv i).toLinearMap
    have hDu_apply (r : MvPolynomial σ k) : Du r = directionalPDeriv r u := by
      simp [Du, directionalPDeriv_apply, smul_eq_C_mul]
    have hp_ker : pderivSpan p ≤ LinearMap.ker Du := by
      rw [pderivSpan_def, Submodule.span_le, Set.range_subset_iff]
      intro j
      change Du (pderiv j p) = 0
      rw [hDu_apply, ← pderiv_directionalPDeriv_comm, hu, _root_.map_zero]
    have hq_ker : pderivSpan q ≤ LinearMap.ker Du := hsp.trans hp_ker
    have hpderiv_zero (j : σ) : pderiv j (directionalPDeriv q u) = 0 := by
      rw [pderiv_directionalPDeriv_comm, ← hDu_apply]
      exact LinearMap.mem_ker.mp (hq_ker (pderiv_mem_pderivSpan q j))
    have heul := (isHomogeneous_directionalPDeriv hq u).sum_X_mul_pderiv
    simp only [hpderiv_zero, mul_zero, Finset.sum_const_zero] at heul
    have hsmul : ((d - 1 : ℕ) : k) • directionalPDeriv q u = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      exact heul.symm
    exact (smul_eq_zero.mp hsmul).resolve_left hd_sub
  exact le_antisymm (hle hg hspan.ge) (hle hf hspan.le)

/-- **Nondegenerate Jacobian transition matrix**: if `f` and `g` are homogeneous of degree `d ≥ 2`
with `ringChar k = 0 ∨ d < ringChar k`, `IsJointNondegenerate (associatedSymmetricForm d f)`, and
`jacobianIdeal f = jacobianIdeal g`, then `associatedSymmetricForm d g` is also jointly
nondegenerate and there exists `A : (Matrix σ σ k)ˣ` expressing each `pderiv i g` as
`∑ j, C (A.1 j i) * pderiv j f`. -/
theorem exists_gl_matrix_pderiv_of_jacobianIdeal_eq [DecidableEq σ] {d : ℕ}
    {f g : MvPolynomial σ k} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) (hd2 : 2 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k)
    (hnd : IsJointNondegenerate (associatedSymmetricForm d f))
    (hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g) :
    IsJointNondegenerate (associatedSymmetricForm d g) ∧
      ∃ A : (Matrix σ σ k)ˣ,
        ∀ i : σ, pderiv i g = ∑ j : σ, C (A.1 j i) * pderiv j f := by
  have hd1 : 1 ≤ d := by omega
  have hrad_eq := jointRadical_associatedSymmetricForm_eq_of_jacobianIdeal_eq hf hg hd2 hchar hJ
  have hnd_g : IsJointNondegenerate (associatedSymmetricForm d g) := by
    rw [isJointNondegenerate_def, ← hrad_eq]
    exact hnd
  refine ⟨hnd_g, ?_⟩
  have hker_f : LinearMap.ker (directionalPDeriv f) = ⊥ := by
    rw [ker_directionalPDeriv_eq_jointRadical hf hd1 hchar]
    exact hnd
  have hker_g : LinearMap.ker (directionalPDeriv g) = ⊥ := by
    rw [ker_directionalPDeriv_eq_jointRadical hg hd1 hchar]
    exact hnd_g
  have hinj_f : Function.Injective (directionalPDeriv f) := LinearMap.ker_eq_bot.mp hker_f
  have hinj_g : Function.Injective (directionalPDeriv g) := LinearMap.ker_eq_bot.mp hker_g
  have hrng : LinearMap.range (directionalPDeriv g) = LinearMap.range (directionalPDeriv f) := by
    rw [range_directionalPDeriv_eq_pderivSpan, range_directionalPDeriv_eq_pderivSpan,
      pderivSpan_eq_of_jacobianIdeal_eq hg hf hJ.symm]
  let ef : (σ → k) ≃ₗ[k] LinearMap.range (directionalPDeriv f) :=
    LinearEquiv.ofInjective (directionalPDeriv f) hinj_f
  let eg : (σ → k) ≃ₗ[k] LinearMap.range (directionalPDeriv f) :=
    (LinearEquiv.ofInjective (directionalPDeriv g) hinj_g).trans (LinearEquiv.ofEq _ _ hrng)
  let e : (σ → k) ≃ₗ[k] (σ → k) := eg.trans ef.symm
  have he (u : σ → k) : directionalPDeriv f (e u) = directionalPDeriv g u := by
    have hval := congrArg Subtype.val (ef.apply_symm_apply (eg u))
    have hlhs : (ef (ef.symm (eg u))).1 = directionalPDeriv f (e u) := by
      simp [ef, e]
    have hrhs : (eg u).1 = directionalPDeriv g u := by
      simp [eg]
    exact hlhs.symm.trans (hval.trans hrhs)
  let uEnd : (Module.End k (σ → k))ˣ :=
    { val := e.toLinearMap
      inv := e.symm.toLinearMap
      val_inv := LinearMap.ext fun x ↦ e.apply_symm_apply x
      inv_val := LinearMap.ext fun x ↦ e.symm_apply_apply x }
  let A : (Matrix σ σ k)ˣ :=
    Units.map
      (Matrix.toLinAlgEquiv' : Matrix σ σ k ≃ₐ[k] Module.End k (σ → k)).symm.toAlgHom.toMonoidHom
      uEnd
  have htoLin : Matrix.toLin' A.1 = e.toLinearMap := by
    change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm e.toLinearMap) = e.toLinearMap
    exact Matrix.toLinAlgEquiv'.apply_symm_apply e.toLinearMap
  refine ⟨A, fun i ↦ ?_⟩
  have hi := (he (Pi.single i 1)).symm
  rw [directionalPDeriv_single] at hi
  change pderiv i g = _
  rw [hi]
  change directionalPDeriv f (e.toLinearMap (Pi.single i 1)) = _
  rw [← htoLin]
  simp [directionalPDeriv_apply, Matrix.toLin'_apply]

end JacobianIdealField

section VariableElimination

variable {σ₁ σ₂ k : Type*} [Field k]

/-- If `f : MvPolynomial (σ₁ ⊕ σ₂) k` is homogeneous of degree `d` with
`ringChar k = 0 ∨ d < ringChar k` and `pderiv (Sum.inr j) f = 0` for all `j : σ₂`, then `f` is the
pullback along `Sum.inl` of `aeval (Sum.elim X 0) f`. -/
theorem eq_rename_aeval_sumElim_zero {d : ℕ} {f : MvPolynomial (σ₁ ⊕ σ₂) k}
    (hf : f.IsHomogeneous d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    (hf_inr : ∀ j : σ₂, pderiv (Sum.inr j) f = 0) :
    f = rename Sum.inl (aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) 0) f) := by
  have hvars : (f.vars : Set (σ₁ ⊕ σ₂)) ⊆ Set.range Sum.inl := by
    intro x hx
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hx
    obtain ⟨m, hm_supp, hx_supp⟩ := hx
    cases x with
    | inl i => exact ⟨i, rfl⟩
    | inr j =>
      exfalso
      have hmj_pos : 1 ≤ m (Sum.inr j) :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx_supp)
      have hdeg : ∑ y ∈ m.support, m y = d := (hf.degree_eq_sum_deg_support hm_supp).symm
      have hmj_le : m (Sum.inr j) ≤ d := by
        rw [← hdeg]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx_supp
      have hcast : ((m (Sum.inr j) : ℕ) : k) ≠ 0 :=
        natCast_ne_zero_of_pos_of_le_of_char_zero_or_lt hmj_pos hmj_le hchar
      let m' : (σ₁ ⊕ σ₂) →₀ ℕ := m - Finsupp.single (Sum.inr j) 1
      have hm_add : m' + Finsupp.single (Sum.inr j) 1 = m := by
        ext z
        by_cases hz : z = Sum.inr j
        · subst hz; simp [m']; omega
        · simp [m', hz]
      have hm'_val : m' (Sum.inr j) + 1 = m (Sum.inr j) := by
        simp [m']; omega
      have hcoeff := coeff_pderiv f m' (i := Sum.inr j)
      rw [hf_inr j, AddMonoidAlgebra.coeff_zero, hm_add, ← Nat.cast_add_one, hm'_val] at hcoeff
      exact mem_support_iff.mp hm_supp ((mul_eq_zero.mp hcoeff.symm).resolve_right hcast)
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range f Sum.inl Sum.inl_injective hvars
  have haeval :
      aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) (0 : σ₂ → MvPolynomial σ₁ k)) f = q := by
    rw [← hq, aeval_rename]
    have hcomp : Sum.elim (X : σ₁ → MvPolynomial σ₁ k) (0 : σ₂ → MvPolynomial σ₁ k) ∘ Sum.inl =
        X := rfl
    rw [hcomp, aeval_X_left_apply]
  rw [haeval, hq]

/-- Specializing `σ₂`-variables to `0` preserves homogeneity of degree `d`. -/
theorem isHomogeneous_aeval_sumElim_zero {d : ℕ} {f : MvPolynomial (σ₁ ⊕ σ₂) k}
    (hf : f.IsHomogeneous d) :
    (aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) 0) f).IsHomogeneous d := by
  have h : ∀ x : σ₁ ⊕ σ₂,
      ((Sum.elim (X : σ₁ → MvPolynomial σ₁ k) (0 : σ₂ → MvPolynomial σ₁ k)) x).IsHomogeneous
        1 := by
    intro x
    cases x with
    | inl i => exact isHomogeneous_X k i
    | inr _ => exact isHomogeneous_zero σ₁ k 1
  change (aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k)
    (0 : σ₂ → MvPolynomial σ₁ k)) f).IsHomogeneous d
  rw [← one_mul d]
  exact MvPolynomial.IsHomogeneous.aeval hf
    (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) (0 : σ₂ → MvPolynomial σ₁ k)) h

/-- Degenerate variable elimination across equal Jacobian ideals for homogeneous polynomials
`f, g : MvPolynomial (σ₁ ⊕ σ₂) k` of degree `d ≥ 2` with `ringChar k = 0 ∨ d < ringChar k`:
vanishing `σ₂`-derivatives and equality of Jacobian ideals pass to the `σ₁`-specializations. -/
theorem eq_rename_and_jacobianIdeal_aeval_sumElim_eq [Finite σ₁] [Finite σ₂] {d : ℕ}
    {f g : MvPolynomial (σ₁ ⊕ σ₂) k} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hd2 : 2 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    (hf_inr : ∀ j : σ₂, pderiv (Sum.inr j) f = 0)
    (hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g) :
    (∀ j : σ₂, pderiv (Sum.inr j) g = 0) ∧
      f = rename Sum.inl (aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) 0) f) ∧
      g = rename Sum.inl (aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) 0) g) ∧
      MvPolynomial.jacobianIdeal (aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) 0) f) =
        MvPolynomial.jacobianIdeal (aeval (Sum.elim (X : σ₁ → MvPolynomial σ₁ k) 0) g) := by
  classical
  have : Fintype σ₁ := Fintype.ofFinite σ₁
  have : Fintype σ₂ := Fintype.ofFinite σ₂
  have hd1 : 1 ≤ d := by omega
  have hker_eq : LinearMap.ker (directionalPDeriv f) = LinearMap.ker (directionalPDeriv g) := by
    rw [ker_directionalPDeriv_eq_jointRadical hf hd1 hchar,
      ker_directionalPDeriv_eq_jointRadical hg hd1 hchar]
    exact jointRadical_associatedSymmetricForm_eq_of_jacobianIdeal_eq hf hg hd2 hchar hJ
  have hg_inr : ∀ j : σ₂, pderiv (Sum.inr j) g = 0 := fun j ↦ by
    have hmem : Pi.single (Sum.inr j) (1 : k) ∈ LinearMap.ker (directionalPDeriv f) := by
      rw [LinearMap.mem_ker, directionalPDeriv_single, hf_inr j]
    rw [hker_eq, LinearMap.mem_ker, directionalPDeriv_single] at hmem
    exact hmem
  refine ⟨hg_inr, eq_rename_aeval_sumElim_zero hf hchar hf_inr,
    eq_rename_aeval_sumElim_zero hg hchar hg_inr, ?_⟩
  rw [jacobianIdeal_aeval_sumElim_zero hf_inr, jacobianIdeal_aeval_sumElim_zero hg_inr, hJ]

end VariableElimination

/-! ### 6. Intended-domain benchmark witnesses on the binary cubic Fermat form -/

section BenchmarkWitness

/-- Intended-domain joint non-vacuity and sharpness witness on the binary cubic Fermat polynomial
`f = X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℚ` (`d = 3`, `ringChar ℚ = 0`):
`f` is homogeneous of degree `3`, `associatedSymmetricForm 3 f` is jointly nondegenerate, the
diagonal matrix `diag(1, 2)` lies in `hessianCenterSubmodule f`, and the elementary shear
`E₀₁` does not lie in `hessianCenterSubmodule f`. -/
theorem cubicFermat_jointNondegenerate_and_hessianCenter_witness :
    let f : MvPolynomial (Fin 2) ℚ := X 0 ^ 3 + X 1 ^ 3
    f.IsHomogeneous 3 ∧
      IsJointNondegenerate (associatedSymmetricForm 3 f) ∧
      Matrix.diagonal ![1, 2] ∈ hessianCenterSubmodule f ∧
      Matrix.of ![![0, 1], ![0, 0]] ∉ hessianCenterSubmodule f := by
  intro f
  have hf : f.IsHomogeneous 3 :=
    ((isHomogeneous_X ℚ (0 : Fin 2)).pow 3).add ((isHomogeneous_X ℚ (1 : Fin 2)).pow 3)
  have hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl (ringChar.eq_zero)
  have hfbp : f = brieskornPham (![3, 3] : Fin 2 → ℕ) := by
    simp [f, brieskornPham_def, Fin.sum_univ_two]
  have hp0' : pderiv (0 : Fin 2) f = C 3 * X 0 ^ 2 := by
    rw [hfbp, pderiv_brieskornPham]; rfl
  have hp1' : pderiv (1 : Fin 2) f = C 3 * X 1 ^ 2 := by
    rw [hfbp, pderiv_brieskornPham]; rfl
  have hnd : IsJointNondegenerate (associatedSymmetricForm 3 f) := by
    rw [isJointNondegenerate_def,
      ← ker_directionalPDeriv_eq_jointRadical hf (by decide) hchar, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, directionalPDeriv_apply, Fin.sum_univ_two, hp0', hp1'] at hu
    have he0 := congrArg (eval ![1, 0]) hu
    have he1 := congrArg (eval ![0, 1]) hu
    simp at he0 he1
    rw [Submodule.mem_bot]
    ext i
    fin_cases i <;> assumption
  have hpos : Matrix.diagonal ![1, 2] ∈ hessianCenterSubmodule f := by
    rw [mem_hessianCenterSubmodule_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.hessian_apply, hp0', hp1']
  have hneg : Matrix.of ![![(0 : ℚ), 1], ![0, 0]] ∉ hessianCenterSubmodule f := by
    rw [mem_hessianCenterSubmodule_iff]
    intro h
    have h01 := congrArg (fun M ↦ eval ![1, 0] (M 0 1)) h
    simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.hessian_apply, hp0', hp1'] at h01
  exact ⟨hf, hnd, hpos, hneg⟩

end BenchmarkWitness

end Papers.arxiv_2110_07915
