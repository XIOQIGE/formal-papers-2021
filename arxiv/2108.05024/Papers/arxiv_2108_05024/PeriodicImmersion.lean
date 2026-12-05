module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Papers.arxiv_2108_05024.SpectralRadius
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Papers.arxiv_2108_05024.NonCompactC1GS
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Periodic-Point Immersion Criteria, System Isomorphisms, and Nilpotent Delay Systems

This file formalizes Appendix 6.1 and the periodic-point and linear-algebraic foundations of
Section 3 of Grigoryeva, Hart, and Ortega (*Learning strange attractors with reservoir systems*,
`arXiv:2108.05024`) under standard Lean axioms:

1. **Perturbation of singular matrices and linear independence**:
   - `det_sub_smul_ne_zero_of_det_eq_zero_of_det_ne_zero`: invertible perturbation of a singular
     real matrix by a non-singular real matrix via characteristic-polynomial roots.
   - `linearIndependent_add_smul_of_linearIndependent` and
     `exists_pos_forall_linearIndependent_add_smul_complex`: perturbation of vector families to
     linear independence by arbitrarily small positive scalars.
2. **Complexification of real linear maps, periodic points, and spectral series**:
   - `complexifyLinearMap`, `complexifyScalarLinear`, `finrank_complexification`,
     `linearIndependent_of_distinct_eigenvalues`, and `exists_real_dual_complexify_ne_zero`.
   - `periodicPoints`, `returnMFDeriv`, `inv_one_sub_mul_one_sub_pow_eq_geom_sum`, and
     `periodicPoint_spectralRadius_and_hasSum`.
3. **System isomorphisms and Takens lower-shift verification**:
   - `immersion_hypotheses_isomorphism_invariant`: invariance of spectral radius, Krylov
     reachability, and periodic-orbit eigenvector independence under similarity `A' = P A P⁻¹`,
     `C' = P C`.
   - `takensLowerShift`, `takensInputVec`, and `takens_lowerShift_satisfies_immersion_hypotheses`:
     verification of nilpotency, zero spectral radius, canonical-basis reachability, and the exact
     Vandermonde condition `q * n < (2 * q + 1) + n` for periodic-orbit vector independence.
4. **Periodic-point differential injectivity**:
   - `linearGS_unroll`: exact `n`-step recursion for `linearGS`.
   - `injective_mfderiv_linearGS_of_periodic`: injectivity of `mfderiv` of `linearGS` at a
     periodic point from linear independence of the complexified periodic-orbit vectors.

## Main declarations

* `det_sub_smul_ne_zero_of_det_eq_zero_of_det_ne_zero`,
  `linearIndependent_add_smul_of_linearIndependent`,
  `exists_pos_forall_linearIndependent_add_smul_complex`.
* `complexifyLinearMap`, `complexifyScalarLinear`, `periodicPoints`, `returnMFDeriv`,
  `inv_one_sub_mul_one_sub_pow_eq_geom_sum`, `periodicPoint_spectralRadius_and_hasSum`.
* `immersion_hypotheses_isomorphism_invariant`, `takensLowerShift`, `takensInputVec`,
  `takens_lowerShift_satisfies_immersion_hypotheses`.
* `linearGS_unroll`, `injective_mfderiv_linearGS_of_periodic`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Appendix 6.1 (`RC21.tex:1027-1039`, `invertible perturbation`):
    `det_sub_smul_ne_zero_of_det_eq_zero_of_det_ne_zero`,
    `linearIndependent_add_smul_of_linearIndependent`.
  - Section 3 (`RC21.tex:326-341`): `immersion_hypotheses_isomorphism_invariant`,
    `takens_lowerShift_satisfies_immersion_hypotheses`.
  - Section 3 (`RC21.tex:350-356`, eq. `funny inverse for per`):
    `periodicPoints`, `periodicPoint_spectralRadius_and_hasSum`.
  - Section 3 (`RC21.tex:366-384`, `condition for linind`):
    `injective_mfderiv_linearGS_of_periodic`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

open Filter Function Manifold Metric Set Topology
open scoped Manifold NNReal Polynomial

/-! ### 1. Appendix Lemma 6.1: Invertible Perturbations and Linear Independence -/

section InvertiblePerturbation

private theorem det_ne_zero_iff_linearIndependent_rows {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    M.det ≠ 0 ↔ LinearIndependent K (fun i : Fin n ↦ M i) := by
  refine ⟨Matrix.linearIndependent_rows_of_det_ne_zero, fun hli hdet ↦ ?_⟩
  obtain ⟨c, hc_ne, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  rw [Matrix.vecMul_eq_sum] at hvec
  have hc0 : ∀ i : Fin n, c i = 0 := Fintype.linearIndependent_iff.mp hli c hvec
  exact hc_ne (funext hc0)

private theorem exists_pos_forall_not_root_neg_ofReal {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → p.eval (-(ε : ℂ)) ≠ 0 := by
  classical
  let S : Set ℝ := {r : ℝ | 0 < r ∧ (-(r : ℂ)) ∈ p.roots}
  have hS_fin : S.Finite := by
    let f : ℝ → ℂ := fun r ↦ -(r : ℂ)
    have hf : Function.Injective f := fun r₁ r₂ h ↦ Complex.ofReal_injective (neg_inj.mp h)
    have hsub : S ⊆ f ⁻¹' {z : ℂ | z ∈ p.roots} := fun _ hr ↦ hr.2
    exact ((Multiset.finite_toSet p.roots).preimage hf.injOn).subset hsub
  let F : Finset ℝ := hS_fin.toFinset
  by_cases hF : F.Nonempty
  · let δ : ℝ := F.min' hF
    have hδ_mem : δ ∈ S := hS_fin.mem_toFinset.mp (F.min'_mem hF)
    refine ⟨δ, hδ_mem.1, fun ε hε0 hεδ heval ↦ ?_⟩
    have hεS : ε ∈ S := ⟨hε0, (Polynomial.mem_roots hp).mpr heval⟩
    exact not_lt_of_ge (F.min'_le ε (hS_fin.mem_toFinset.mpr hεS)) hεδ
  · refine ⟨1, zero_lt_one, fun ε hε0 _ heval ↦ hF ?_⟩
    exact ⟨ε, hS_fin.mem_toFinset.mpr ⟨hε0, (Polynomial.mem_roots hp).mpr heval⟩⟩

private theorem exists_pos_forall_det_add_smul_one_ne_zero_complex {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      (M + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
  obtain ⟨δ, hδ, hroot⟩ :=
    exists_pos_forall_not_root_neg_ofReal (Matrix.charpoly_monic M).ne_zero
  refine ⟨δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
  have heval := hroot ε hε0 hεδ
  rw [Matrix.eval_charpoly] at heval
  have hmat : Matrix.scalar (Fin n) (-(ε : ℂ)) - M =
      (-1 : ℂ) • (M + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
    split_ifs <;> ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin] at heval
  exact right_ne_zero_of_mul heval

private theorem exists_pos_forall_det_sub_smul_ne_zero_real {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → (A - ε • B).det ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) ℂ := ((-B⁻¹ * A).map Complex.ofRealHom)
  obtain ⟨δ, hδ, hM⟩ := exists_pos_forall_det_add_smul_one_ne_zero_complex M
  refine ⟨δ, hδ, fun ε hε0 hεδ hdet0 ↦ ?_⟩
  have hunitB : IsUnit B.det := Ne.isUnit hB
  have hfac : A - ε • B = (-B) * ((-B⁻¹ * A) + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    calc A - ε • B
        = (B * B⁻¹) * A - B * (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
            rw [Matrix.mul_nonsing_inv B hunitB, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
      _ = (-B) * (-B⁻¹ * A) + (-B) * (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
            rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
              sub_eq_add_neg, Matrix.neg_mul]
      _ = (-B) * ((-B⁻¹ * A) + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
            (Matrix.mul_add _ _ _).symm
  have hdet_fac : ((-B⁻¹ * A) + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 := by
    rw [hfac, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin] at hdet0
    have hnegB : ((-1 : ℝ) ^ n * B.det) ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num)) hB
    exact (mul_eq_zero.mp hdet0).resolve_left hnegB
  have hdet_complex : (M + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
    have hmap : M + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        Complex.ofRealHom.mapMatrix ((-B⁻¹ * A) + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      ext i j
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, map_add, map_mul, Complex.ofRealHom_eq_coe,
        Matrix.neg_mul, Matrix.neg_apply, map_neg]
      rw [← Matrix.map_mul, Matrix.map_apply]
      split_ifs <;> simp
    rw [hmap, ← RingHom.map_det, hdet_fac, map_zero]
  exact hM ε hε0 hεδ hdet_complex

/-- For square real matrices `A` and `B` of the same size with `A.det = 0` and `B.det \neq 0`,
there exists `\varepsilon > 0` such that `(A - \varepsilon \cdot B).det \neq 0`. -/
theorem det_sub_smul_ne_zero_of_det_eq_zero_of_det_ne_zero {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.det = 0) (hB : B.det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ (A - ε • B).det ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact False.elim (one_ne_zero (Matrix.det_isEmpty.symm.trans hA))
  · obtain ⟨δ, hδ, hne⟩ := exists_pos_forall_det_sub_smul_ne_zero_real A B hB
    exact ⟨δ / 2, half_pos hδ, hne (δ / 2) (half_pos hδ) (half_lt_self hδ)⟩

/-- For any two `n`-tuples `v, w` in `EuclideanSpace ℝ (Fin n)` with `w` linearly independent over
`ℝ`, there exists `\varepsilon > 0` such that `i \mapsto v i + \varepsilon \cdot w i` is linearly
independent over `ℝ`. -/
theorem linearIndependent_add_smul_of_linearIndependent {n : ℕ}
    (v w : Fin n → EuclideanSpace ℝ (Fin n)) (hw : LinearIndependent ℝ w) :
    ∃ ε : ℝ, 0 < ε ∧ LinearIndependent ℝ (fun i ↦ v i + ε • w i) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let Mv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ e (v i) j
  let Mw : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ e (w i) j
  have hrow_iff : ∀ u : Fin n → EuclideanSpace ℝ (Fin n),
      LinearIndependent ℝ u ↔
        LinearIndependent ℝ (fun i : Fin n ↦ (Matrix.of fun i' j ↦ e (u i') j) i) := by
    intro u
    exact ⟨fun hu ↦ hu.map' e.toLinearMap (LinearEquiv.ker e.toLinearEquiv),
      fun hu ↦ LinearIndependent.of_comp e.toLinearMap hu⟩
  have hMw_det : (-Mw).det ≠ 0 := by
    rw [Matrix.det_neg, Fintype.card_fin]
    have hdet : Mw.det ≠ 0 := (det_ne_zero_iff_linearIndependent_rows Mw).mpr ((hrow_iff w).mp hw)
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hdet
  by_cases hv : LinearIndependent ℝ v
  · have hMv_det : Mv.det ≠ 0 :=
      (det_ne_zero_iff_linearIndependent_rows Mv).mpr ((hrow_iff v).mp hv)
    have hcont : Continuous (fun ε : ℝ ↦ (Mv + ε • Mw).det) :=
      Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))
    have hev : ∀ᶠ ε : ℝ in 𝓝 0, (Mv + ε • Mw).det ≠ 0 :=
      hcont.continuousAt.eventually_ne (by simpa using hMv_det)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    refine ⟨δ / 2, half_pos hδ, (hrow_iff _).mpr ?_⟩
    have hmat_eq : (Matrix.of fun i j ↦ e (v i + (δ / 2) • w i) j) = Mv + (δ / 2) • Mw := by
      ext i j
      simp [Mv, Mw]
    rw [hmat_eq]
    exact (det_ne_zero_iff_linearIndependent_rows _).mp (hball hmem)
  · have hMv0 : Mv.det = 0 := by
      by_contra hne
      exact hv ((hrow_iff v).mpr ((det_ne_zero_iff_linearIndependent_rows Mv).mp hne))
    obtain ⟨ε, hε, hdet⟩ :=
      det_sub_smul_ne_zero_of_det_eq_zero_of_det_ne_zero Mv (-Mw) hMv0 hMw_det
    refine ⟨ε, hε, (hrow_iff _).mpr ?_⟩
    have hmat_eq : (Matrix.of fun i j ↦ e (v i + ε • w i) j) = Mv - ε • (-Mw) := by
      ext i j
      simp [Mv, Mw, sub_neg_eq_add]
    rw [hmat_eq]
    exact (det_ne_zero_iff_linearIndependent_rows _).mp hdet

/-- For any complex vector space `V` and tuples `u, w : Fin q → V` with `w` linearly independent
over `ℂ`, there exists `\delta > 0` such that `j \mapsto u j + (\varepsilon : ℂ) \cdot w j` is
linearly independent over `ℂ` for every `0 < \varepsilon < \delta`. -/
theorem exists_pos_forall_linearIndependent_add_smul_complex {V : Type*} [AddCommGroup V]
    [Module ℂ V] {q : ℕ} (u w : Fin q → V) (hw : LinearIndependent ℂ w) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ → LinearIndependent ℂ (fun j ↦ u j + (ε : ℂ) • w j) := by
  let p : Submodule ℂ V := Submodule.span ℂ (Set.range w)
  let b : Module.Basis (Fin q) ℂ p := Module.Basis.span hw
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  have hπ_w : ∀ j : Fin q, π (w j) = Pi.single j 1 := by
    intro j
    have hj : π (p.subtype (b j)) = b.equivFun (b j) :=
      LinearMap.congr_fun hπ (b j)
    have hbj : (p.subtype (b j) : V) = w j := by
      change ((Module.Basis.span hw j : p) : V) = w j
      rw [Module.Basis.span_apply]
    rw [hbj] at hj
    ext k
    have hjk := congrFun hj k
    rw [hjk, Module.Basis.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  let M : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j ↦ π (u i) j
  obtain ⟨δ, hδ, hdet⟩ := exists_pos_forall_det_add_smul_one_ne_zero_complex M
  refine ⟨δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
  refine LinearIndependent.of_comp π ?_
  have hmat : (⇑π ∘ fun j : Fin q ↦ u j + (ε : ℂ) • w j) =
      fun j : Fin q ↦ (M + (ε : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)) j := by
    ext j k
    simp [M, hπ_w, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [hmat]
  exact (det_ne_zero_iff_linearIndependent_rows _).mp (hdet ε hε0 hεδ)

end InvertiblePerturbation

/-! ### 2. Complexification of Real Linear Maps and Periodic-Point Spectral Bounds -/

section ComplexificationAndPeriodic

private theorem complexification_sum_re {ι X : Type*} [AddCommGroup X] (s : Finset ι)
    (f : ι → TauCeti.Complexification X) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem complexification_sum_im {ι X : Type*} [AddCommGroup X] (s : Finset ι)
    (f : ι → TauCeti.Complexification X) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Complexification `z \mapsto \langle T(z.\mathrm{re}), T(z.\mathrm{im})\rangle` of a real
linear map `T : X →ₗ[ℝ] Y` on `TauCeti.Complexification`. -/
def complexifyLinearMap {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    TauCeti.Complexification X →ₗ[ℂ] TauCeti.Complexification Y where
  toFun z := ⟨T z.re, T z.im⟩
  map_add' z w := by ext <;> simp
  map_smul' c z := by ext <;> simp

/-- Definitional equality for `complexifyLinearMap`. -/
theorem complexifyLinearMap_def {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) (z : TauCeti.Complexification X) :
    complexifyLinearMap T z = ⟨T z.re, T z.im⟩ := rfl

@[simp]
theorem complexifyLinearMap_apply_re {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) (z : TauCeti.Complexification X) :
    (complexifyLinearMap T z).re = T z.re := rfl

@[simp]
theorem complexifyLinearMap_apply_im {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) (z : TauCeti.Complexification X) :
    (complexifyLinearMap T z).im = T z.im := rfl

@[simp]
theorem complexifyLinearMap_ofReal {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) (x : X) :
    complexifyLinearMap T (TauCeti.Complexification.ofReal x) =
      TauCeti.Complexification.ofReal (T x) := by
  ext <;> simp

@[simp]
theorem complexifyLinearMap_comp {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (T : Y →ₗ[ℝ] Z) (S : X →ₗ[ℝ] Y) :
    complexifyLinearMap (T.comp S) = (complexifyLinearMap T).comp (complexifyLinearMap S) := by
  ext <;> simp

@[simp]
theorem complexifyLinearMap_id {X : Type*} [AddCommGroup X] [Module ℝ X] :
    complexifyLinearMap (LinearMap.id : X →ₗ[ℝ] X) = LinearMap.id := by
  ext <;> simp

/-- On seminormed spaces, `complexifyLinearMap` agrees with `ContinuousLinearMap.complexify`. -/
@[simp]
theorem complexifyLinearMap_toLinearMap {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    complexifyLinearMap T.toLinearMap = T.complexify.toLinearMap := by
  ext z <;> simp

/-- `complexifyLinearMap T` is injective over `ℂ` if and only if `T` is injective over `ℝ`. -/
theorem complexifyLinearMap_injective_iff {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    Function.Injective (complexifyLinearMap T) ↔ Function.Injective T := by
  constructor
  · intro h x₁ x₂ hx
    have hof : complexifyLinearMap T (TauCeti.Complexification.ofReal x₁) =
        complexifyLinearMap T (TauCeti.Complexification.ofReal x₂) := by
      simp [hx]
    simpa using congrArg TauCeti.Complexification.re (h hof)
  · intro h z₁ z₂ hz
    ext
    · exact h (congrArg TauCeti.Complexification.re hz)
    · exact h (congrArg TauCeti.Complexification.im hz)

/-- Complexification of a real linear functional `L : X →ₗ[ℝ] ℝ` valued directly in `ℂ`. -/
def complexifyScalarLinear {X : Type*} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ℝ) : TauCeti.Complexification X →ₗ[ℂ] ℂ where
  toFun z := ⟨L z.re, L z.im⟩
  map_add' z w := by apply Complex.ext <;> simp
  map_smul' c z := by
    apply Complex.ext
    · simp
    · simp; ring

/-- Definitional equality for `complexifyScalarLinear`. -/
theorem complexifyScalarLinear_def {X : Type*} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ℝ) (z : TauCeti.Complexification X) :
    complexifyScalarLinear L z = ⟨L z.re, L z.im⟩ := rfl

@[simp]
theorem complexifyScalarLinear_apply_re {X : Type*} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ℝ) (z : TauCeti.Complexification X) :
    (complexifyScalarLinear L z).re = L z.re := rfl

@[simp]
theorem complexifyScalarLinear_apply_im {X : Type*} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ℝ) (z : TauCeti.Complexification X) :
    (complexifyScalarLinear L z).im = L z.im := rfl

@[simp]
theorem complexifyScalarLinear_comp {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : Y →ₗ[ℝ] ℝ) (T : X →ₗ[ℝ] Y)
    (z : TauCeti.Complexification X) :
    complexifyScalarLinear (L.comp T) z =
      complexifyScalarLinear L (complexifyLinearMap T z) := rfl

/-- An `ℝ`-basis of `W` induces a `ℂ`-basis of `TauCeti.Complexification W`. -/
noncomputable def basisComplexification {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis ι ℝ W) : Module.Basis ι ℂ (TauCeti.Complexification W) :=
  Module.Basis.mk
    (v := fun i ↦ TauCeti.Complexification.ofReal (b i))
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hre : ∑ j : ι, (c j).re • b j = 0 := by
        have h := congrArg TauCeti.Complexification.re hc
        rw [complexification_sum_re] at h
        simpa using h
      have him : ∑ j : ι, (c j).im • b j = 0 := by
        have h := congrArg TauCeti.Complexification.im hc
        rw [complexification_sum_im] at h
        simpa using h
      apply Complex.ext
      · exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hre i
      · exact Fintype.linearIndependent_iff.mp b.linearIndependent _ him i)
    (by
      intro z _
      have hz : z = ∑ i : ι, (⟨b.repr z.re i, b.repr z.im i⟩ : ℂ) •
          TauCeti.Complexification.ofReal (b i) := by
        ext
        · rw [complexification_sum_re]
          simp
        · rw [complexification_sum_im]
          simp
      rw [hz]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- The complex dimension of `TauCeti.Complexification W` equals `Module.finrank ℝ W`. -/
theorem finrank_complexification (W : Type*) [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] :
    FiniteDimensional ℂ (TauCeti.Complexification W) ∧
      Module.finrank ℂ (TauCeti.Complexification W) = Module.finrank ℝ W := by
  let b := basisComplexification (Module.finBasis ℝ W)
  exact ⟨Module.Finite.of_basis b,
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)⟩

/-- Nonzero eigenvectors of a linear endomorphism corresponding to pairwise distinct eigenvalues
are linearly independent. -/
theorem linearIndependent_of_distinct_eigenvalues {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ι : Type*} {T : V →ₗ[K] V} {lam : ι → K} {v : ι → V}
    (hlam : Function.Injective lam) (hv_nz : ∀ i, v i ≠ 0)
    (heig : ∀ i, T (v i) = lam i • v i) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro g hg i hi
    have hT : T (∑ j ∈ insert a s, g j • v j) - lam a • ∑ j ∈ insert a s, g j • v j = 0 := by
      rw [hg, map_zero, smul_zero, sub_self]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hT
    have hterm : ∀ j ∈ insert a s,
        T (g j • v j) - lam a • (g j • v j) = ((lam j - lam a) * g j) • v j := by
      intro j _
      rw [map_smul, heig j, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_insert ha, sub_self, zero_mul, zero_smul,
      zero_add] at hT
    have hgs : ∀ j ∈ s, g j = 0 := by
      intro j hj
      have h0 := ih (fun k ↦ (lam k - lam a) * g k) hT j hj
      have hne : lam j - lam a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (hlam h ▸ hj)
      exact (mul_eq_zero.mp h0).resolve_left hne
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun j hj ↦ by simp [hgs j hj]),
        add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right (hv_nz i)
    · exact hgs i his

/-- For any finite family of nonzero vectors in `TauCeti.Complexification W` (`W` finite-dimensional
over `ℝ`), there exists a real linear functional `L : W →ₗ[ℝ] ℝ` whose complexification is nonzero
on every vector in the family. -/
theorem exists_real_dual_complexify_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {q : ℕ} {v : Fin q → TauCeti.Complexification W}
    (hv : ∀ j : Fin q, v j ≠ 0) :
    ∃ L : W →ₗ[ℝ] ℝ, ∀ j : Fin q, complexifyScalarLinear L (v j) ≠ 0 := by
  classical
  let w : Fin q → W := fun j ↦ if (v j).re ≠ 0 then (v j).re else (v j).im
  have hw_nz : ∀ j : Fin q, w j ≠ 0 := by
    intro j
    dsimp only [w]
    split_ifs with hre
    · exact hre
    · push Not at hre
      intro him
      exact hv j (by ext <;> simp [hre, him])
  suffices hreal : ∀ (m : ℕ) (u : Fin m → W), (∀ j, u j ≠ 0) →
      ∃ L : W →ₗ[ℝ] ℝ, ∀ j : Fin m, L (u j) ≠ 0 by
    obtain ⟨L, hL⟩ := hreal q w hw_nz
    refine ⟨L, fun j hc ↦ ?_⟩
    have hre0 : L (v j).re = 0 := by simpa using congrArg Complex.re hc
    have him0 : L (v j).im = 0 := by simpa using congrArg Complex.im hc
    have hw0 : L (w j) = 0 := by
      dsimp only [w]
      split_ifs <;> assumption
    exact hL j hw0
  let bW := Module.finBasis ℝ W
  intro m
  induction m with
  | zero => exact fun _ _ ↦ ⟨0, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    intro u hu
    obtain ⟨L₀, hL₀⟩ := ih (fun j ↦ u j.castSucc) (fun j ↦ hu j.castSucc)
    by_cases hlast : L₀ (u (Fin.last m)) ≠ 0
    · refine ⟨L₀, Fin.lastCases hlast hL₀⟩
    · push Not at hlast
      have hex_idx : ∃ idx : Fin (Module.finrank ℝ W), bW.repr (u (Fin.last m)) idx ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hu (Fin.last m)
        rw [← bW.sum_repr (u (Fin.last m))]
        simp [hall]
      obtain ⟨idx, hidx⟩ := hex_idx
      let β : W →ₗ[ℝ] ℝ := (bW.repr (u (Fin.last m)) idx)⁻¹ • bW.coord idx
      have hβ_one : β (u (Fin.last m)) = 1 := by
        simp [β, Module.Basis.coord_apply, inv_mul_cancel₀ hidx]
      let bad : Finset ℝ := insert 0
        (Finset.univ.image fun j : Fin m ↦ -L₀ (u j.castSucc) / β (u j.castSucc))
      let t : ℝ := bad.max' (Finset.insert_nonempty 0 _) + 1
      have ht_not_mem : t ∉ bad := by
        intro hmem
        have hle := bad.le_max' t hmem
        dsimp only [t] at hle
        linarith
      have ht_ne : t ≠ 0 := fun h0 ↦ ht_not_mem (h0 ▸ Finset.mem_insert_self 0 _)
      refine ⟨L₀ + t • β, Fin.lastCases ?_ ?_⟩
      · simp [hlast, hβ_one, ht_ne]
      · intro j hsum0
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hsum0
        by_cases hβj : β (u j.castSucc) = 0
        · rw [hβj, mul_zero, add_zero] at hsum0
          exact hL₀ j hsum0
        · have ht_eq : t = -L₀ (u j.castSucc) / β (u j.castSucc) := by
            field_simp [hβj]
            linarith
          exact ht_not_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ht_eq.symm⟩))

section PeriodicDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}

/-- The set of periodic points of a diffeomorphism `\phi` (equilibria have period `1`). -/
def periodicPoints (φ : M ≃ₘ^r⟮I, I⟯ M) : Set M :=
  {m : M | ∃ n : ℕ, 0 < n ∧ (φ.symm^[n]) m = m}

/-- Definitional equality for `periodicPoints`. -/
theorem periodicPoints_def (φ : M ≃ₘ^r⟮I, I⟯ M) :
    periodicPoints φ = {m : M | ∃ n : ℕ, 0 < n ∧ (φ.symm^[n]) m = m} := rfl

/-- Membership characterization for `periodicPoints`. -/
theorem mem_periodicPoints_iff {φ : M ≃ₘ^r⟮I, I⟯ M} {m : M} :
    m ∈ periodicPoints φ ↔ ∃ n : ℕ, 0 < n ∧ (φ.symm^[n]) m = m := Iff.rfl

/-- `periodicPoints φ` coincides with `Function.periodicPts φ.symm`. -/
theorem periodicPoints_eq_periodicPts (φ : M ≃ₘ^r⟮I, I⟯ M) :
    periodicPoints φ = Function.periodicPts (φ.symm : M → M) := rfl

/-- A point `m` is non-periodic if and only if its backward trajectory `t \mapsto \phi^{-t}(m)` is
injective on `ℕ`. -/
theorem notMem_periodicPoints_iff_injective_iterate_symm {φ : M ≃ₘ^r⟮I, I⟯ M} {m : M} :
    m ∉ periodicPoints φ ↔ Function.Injective (fun t : ℕ ↦ (φ.symm^[t]) m) := by
  constructor
  · intro hnot t₁ t₂ heq
    dsimp only at heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exfalso
      apply hnot
      refine ⟨t₂ - t₁, Nat.sub_pos_of_lt hlt, ?_⟩
      have hsplit : t₂ = t₁ + (t₂ - t₁) := (Nat.add_sub_of_le hlt.le).symm
      rw [hsplit, Function.iterate_add_apply] at heq
      exact φ.symm.injective.iterate t₁ heq.symm
    · rfl
    · exfalso
      apply hnot
      refine ⟨t₁ - t₂, Nat.sub_pos_of_lt hgt, ?_⟩
      have hsplit : t₁ = t₂ + (t₁ - t₂) := (Nat.add_sub_of_le hgt.le).symm
      rw [hsplit, Function.iterate_add_apply] at heq
      exact φ.symm.injective.iterate t₂ heq
  · intro hinj ⟨n, hn, hper⟩
    have h0 : n = 0 := hinj (by simpa using hper)
    omega

/-- Return-map differential `T_m(\phi^{-n}) : T_m M \toL[\𝕜] T_m M` cast to `TangentSpace I m`
via `tangentSpaceCast` when `\phi^{-n}(m) = m`. -/
noncomputable def returnMFDeriv (φ : M ≃ₘ^r⟮I, I⟯ M) (n : ℕ) (m : M) :
    TangentSpace I m →L[𝕜] TangentSpace I m :=
  (tangentSpaceCast I ((φ.symm^[n]) m) m).toContinuousLinearMap.comp
    (mfderiv I I (φ.symm^[n]) m)

/-- Definitional equality for `returnMFDeriv`. -/
theorem returnMFDeriv_def (φ : M ≃ₘ^r⟮I, I⟯ M) (n : ℕ) (m : M) :
    returnMFDeriv φ n m =
      (tangentSpaceCast I ((φ.symm^[n]) m) m).toContinuousLinearMap.comp
        (mfderiv I I (φ.symm^[n]) m) := rfl

@[simp]
theorem returnMFDeriv_apply (φ : M ≃ₘ^r⟮I, I⟯ M) (n : ℕ) (m : M) (u : TangentSpace I m) :
    returnMFDeriv φ n m u =
      tangentSpaceCast I ((φ.symm^[n]) m) m (mfderiv I I (φ.symm^[n]) m u) := rfl

end PeriodicDefs

/-- For a real square matrix `A` with `\rho(A) < 1`, `(I - A)⁻¹ (I - A^n) = \sum_{k=0}^{n-1} A^k`
over `ℂ`. -/
theorem inv_one_sub_mul_one_sub_pow_eq_geom_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) (n : ℕ) :
    (1 - A.map Complex.ofRealHom)⁻¹ * (1 - (A.map Complex.ofRealHom) ^ n) =
      ∑ k ∈ Finset.range n, (A.map Complex.ofRealHom) ^ k := by
  let Aℂ : Matrix (Fin N) (Fin N) ℂ := A.map Complex.ofRealHom
  have hgeom : (1 - Aℂ) * ∑ k ∈ Finset.range n, Aℂ ^ k = 1 - Aℂ ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have hunit : IsUnit (1 - Aℂ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_complex Aℂ hρ)
  calc (1 - Aℂ)⁻¹ * (1 - Aℂ ^ n)
      = (1 - Aℂ)⁻¹ * ((1 - Aℂ) * ∑ k ∈ Finset.range n, Aℂ ^ k) := by rw [hgeom]
    _ = ∑ k ∈ Finset.range n, Aℂ ^ k := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- If `\rho(A) < 1`, `m` has period `n \ge n_{min}`, `lam_j` is an eigenvalue of the complexified
return differential `returnMFDeriv \phi n m`, and `\rho(lam_{max} A^{n_{min}}) < 1` where
`\|lam_{max}\|` bounds all eigenvalue moduli at `m`, then `\rho(lam_j A^n) < 1`, `I - lam_j A^n` is
invertible, and `(I - lam_j A^n)⁻¹ = \sum_{k=0}^\infty lam_j^k A^{nk}`. -/
theorem periodicPoint_spectralRadius_and_hasSum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (φ : M ≃ₘ^r⟮I, I⟯ M) {m : M} {n n_min : ℕ} (hn_pos : 0 < n)
    (hm_per : (φ.symm^[n]) m = m)
    (hn_min : ∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n_min ≤ n')
    {lam_j lam_max : ℂ}
    (heig : ∃ v : TauCeti.Complexification (TangentSpace I m), v ≠ 0 ∧
      complexifyLinearMap (returnMFDeriv φ n m).toLinearMap v = lam_j • v)
    (hlam_max : ∀ μ : ℂ, (∃ v : TauCeti.Complexification (TangentSpace I m), v ≠ 0 ∧
      complexifyLinearMap (returnMFDeriv φ n m).toLinearMap v = μ • v) →
      ‖μ‖ ≤ ‖lam_max‖)
    (hmax : spectralRadius ℂ (lam_max • (A.map Complex.ofRealHom) ^ n_min) < 1) :
    spectralRadius ℂ (lam_j • (A.map Complex.ofRealHom) ^ n) < 1 ∧
      IsUnit (1 - lam_j • (A.map Complex.ofRealHom) ^ n) ∧
      HasSum (fun k : ℕ ↦ lam_j ^ k • (A.map Complex.ofRealHom) ^ (n * k))
        (1 - lam_j • (A.map Complex.ofRealHom) ^ n)⁻¹ :=
  spectralRadius_smul_pow_lt_one_of_min A hA (hn_min n hn_pos hm_per) (hlam_max lam_j heig) hmax

end ComplexificationAndPeriodic

/-! ### 3. System Isomorphisms and Takens Lower-Shift Verification -/

section IsomorphismsAndTakens

/-- Invariance of the linear immersion hypotheses under a linear state-space isomorphism
`A' = P A P⁻¹`, `C' = P C` for an invertible matrix `P`. -/
theorem immersion_hypotheses_isomorphism_invariant {N q : ℕ}
    (A P : Matrix (Fin N) (Fin N) ℝ) (C : Fin N → ℝ) (hP : IsUnit P.det)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    {n : ℕ} (lam : Fin q → ℂ)
    (hlam_ρ : ∀ j : Fin q, spectralRadius ℂ (lam j • (A.map Complex.ofRealHom) ^ n) < 1) :
    let A' : Matrix (Fin N) (Fin N) ℝ := P * A * P⁻¹
    let C' : Fin N → ℝ := P.mulVec C
    let Aℂ : Matrix (Fin N) (Fin N) ℂ := A.map Complex.ofRealHom
    let A'ℂ : Matrix (Fin N) (Fin N) ℂ := A'.map Complex.ofRealHom
    let Pℂ : Matrix (Fin N) (Fin N) ℂ := P.map Complex.ofRealHom
    let Cℂ : Fin N → ℂ := fun i ↦ (C i : ℂ)
    let C'ℂ : Fin N → ℂ := fun i ↦ (C' i : ℂ)
    spectralRadius ℂ A'ℂ = spectralRadius ℂ Aℂ ∧
      (LinearIndependent ℝ (fun j : Fin N ↦ (A' ^ j.1).mulVec C') ↔
        LinearIndependent ℝ (fun j : Fin N ↦ (A ^ j.1).mulVec C)) ∧
      (∀ j : Fin q,
        (1 - lam j • A'ℂ ^ n)⁻¹.mulVec ((1 - A'ℂ)⁻¹.mulVec ((1 - A'ℂ ^ n).mulVec C'ℂ)) =
          Pℂ.mulVec ((1 - lam j • Aℂ ^ n)⁻¹.mulVec
            ((1 - Aℂ)⁻¹.mulVec ((1 - Aℂ ^ n).mulVec Cℂ)))) ∧
      (LinearIndependent ℂ (fun j : Fin q ↦
          (1 - lam j • A'ℂ ^ n)⁻¹.mulVec ((1 - A'ℂ)⁻¹.mulVec ((1 - A'ℂ ^ n).mulVec C'ℂ))) ↔
        LinearIndependent ℂ (fun j : Fin q ↦
          (1 - lam j • Aℂ ^ n)⁻¹.mulVec ((1 - Aℂ)⁻¹.mulVec ((1 - Aℂ ^ n).mulVec Cℂ)))) := by
  intro A' C' Aℂ A'ℂ Pℂ Cℂ C'ℂ
  have hP_mul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hpow_real : ∀ k : ℕ, A' ^ k = P * A ^ k * P⁻¹ := by
    intro k
    induction k with
    | zero => simp [hP_mul]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      dsimp only [A']
      calc P * A ^ m * P⁻¹ * (P * A * P⁻¹)
          = P * A ^ m * (P⁻¹ * P) * A * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * (A ^ m * A) * P⁻¹ := by
            rw [hP_inv_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  let Qℂ : Matrix (Fin N) (Fin N) ℂ := P⁻¹.map Complex.ofRealHom
  have hPℂ_mul : Pℂ * Qℂ = 1 := by
    dsimp only [Pℂ, Qℂ]
    rw [← Matrix.map_mul, hP_mul]
    ext i j
    simp [Matrix.one_apply]
  have hPℂ_inv_mul : Qℂ * Pℂ = 1 := by
    dsimp only [Pℂ, Qℂ]
    rw [← Matrix.map_mul, hP_inv_mul]
    ext i j
    simp [Matrix.one_apply]
  let uPℂ : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨Pℂ, Qℂ, hPℂ_mul, hPℂ_inv_mul⟩
  have huP : IsUnit Pℂ := ⟨uPℂ, rfl⟩
  have huQ : IsUnit Qℂ := ⟨uPℂ⁻¹, rfl⟩
  have hA'ℂ_conj : A'ℂ = Pℂ * Aℂ * Qℂ := by
    dsimp only [A'ℂ, A', Aℂ, Pℂ, Qℂ]
    rw [Matrix.map_mul, Matrix.map_mul]
  have hspec_eq : spectrum ℂ A'ℂ = spectrum ℂ Aℂ := by
    ext μ
    simp only [spectrum.mem_iff, hA'ℂ_conj]
    have hconj : algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - Pℂ * Aℂ * Qℂ =
        Pℂ * (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - Aℂ) * Qℂ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPℂ_mul]
    rw [hconj, IsUnit.mul_iff, IsUnit.mul_iff]
    exact not_congr ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨huP, h⟩, huQ⟩⟩
  have hrad_eq : spectralRadius ℂ A'ℂ = spectralRadius ℂ Aℂ := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec_eq]
  have hkrylov : ∀ j : Fin N, (A' ^ j.1).mulVec C' = P.mulVec ((A ^ j.1).mulVec C) := by
    intro j
    dsimp only [C']
    rw [hpow_real j.1, Matrix.mulVec_mulVec, Matrix.mul_assoc, hP_inv_mul, Matrix.mul_one,
      Matrix.mulVec_mulVec]
  have hli_real : LinearIndependent ℝ (fun j : Fin N ↦ (A' ^ j.1).mulVec C') ↔
      LinearIndependent ℝ (fun j : Fin N ↦ (A ^ j.1).mulVec C) := by
    simp_rw [hkrylov]
    exact ⟨fun h ↦ LinearIndependent.of_comp P.mulVecLin h,
      fun h ↦ h.map' P.mulVecLin (by
        ext x
        simp only [LinearMap.mem_ker, Submodule.mem_bot, Matrix.mulVecLin_apply]
        exact ⟨fun hx ↦ by
          have := congrArg P⁻¹.mulVec hx
          rwa [Matrix.mulVec_mulVec, hP_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this,
          fun hx ↦ by simp [hx]⟩)⟩
  have hpow_complex : ∀ k : ℕ, A'ℂ ^ k = Pℂ * Aℂ ^ k * Qℂ := by
    intro k
    have hk := congrArg (Matrix.map · Complex.ofRealHom) (hpow_real k)
    simpa only [A'ℂ, Aℂ, Pℂ, Qℂ, Matrix.map_pow, Matrix.map_mul] using hk
  have hC'ℂ : C'ℂ = Pℂ.mulVec Cℂ := by
    ext i
    simp [C'ℂ, C', Pℂ, Cℂ, Matrix.mulVec, dotProduct]
  have hvec_eq : ∀ j : Fin q,
      (1 - lam j • A'ℂ ^ n)⁻¹.mulVec ((1 - A'ℂ)⁻¹.mulVec ((1 - A'ℂ ^ n).mulVec C'ℂ)) =
        Pℂ.mulVec ((1 - lam j • Aℂ ^ n)⁻¹.mulVec
          ((1 - Aℂ)⁻¹.mulVec ((1 - Aℂ ^ n).mulVec Cℂ))) := by
    intro j
    have hg1 : (1 - A'ℂ)⁻¹.mulVec ((1 - A'ℂ ^ n).mulVec C'ℂ) =
        (∑ k ∈ Finset.range n, A'ℂ ^ k).mulVec C'ℂ := by
      rw [Matrix.mulVec_mulVec]
      exact congrArg (Matrix.mulVec · C'ℂ)
        (inv_one_sub_mul_one_sub_pow_eq_geom_sum A' (hrad_eq.trans_lt hρ) n)
    have hg2 : (1 - Aℂ)⁻¹.mulVec ((1 - Aℂ ^ n).mulVec Cℂ) =
        (∑ k ∈ Finset.range n, Aℂ ^ k).mulVec Cℂ := by
      rw [Matrix.mulVec_mulVec]
      exact congrArg (Matrix.mulVec · Cℂ) (inv_one_sub_mul_one_sub_pow_eq_geom_sum A hρ n)
    rw [hg1, hg2]
    have hsum_eq : (∑ k ∈ Finset.range n, A'ℂ ^ k).mulVec C'ℂ =
        Pℂ.mulVec ((∑ k ∈ Finset.range n, Aℂ ^ k).mulVec Cℂ) := by
      have hmat : (∑ k ∈ Finset.range n, A'ℂ ^ k) =
          Pℂ * (∑ k ∈ Finset.range n, Aℂ ^ k) * Qℂ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ hpow_complex k
      rw [hmat, hC'ℂ, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPℂ_inv_mul, Matrix.mul_one,
        Matrix.mulVec_mulVec]
    rw [hsum_eq]
    have hunit_j : IsUnit (1 - lam j • Aℂ ^ n).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_complex _ (hlam_ρ j))
    have hconj_j : 1 - lam j • A'ℂ ^ n = Pℂ * (1 - lam j • Aℂ ^ n) * Qℂ := by
      rw [hpow_complex n, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPℂ_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    have hunit_j' : IsUnit (1 - lam j • A'ℂ ^ n).det := by
      rw [hconj_j, Matrix.det_mul, Matrix.det_mul, mul_comm Pℂ.det, mul_assoc]
      have hdetP : Pℂ.det * Qℂ.det = 1 := by
        rw [← Matrix.det_mul, hPℂ_mul, Matrix.det_one]
      rw [hdetP, mul_one]
      exact hunit_j
    have hinv_j : (1 - lam j • A'ℂ ^ n)⁻¹ * Pℂ =
        Pℂ * (1 - lam j • Aℂ ^ n)⁻¹ := by
      have hmul : (1 - lam j • A'ℂ ^ n) * (Pℂ * (1 - lam j • Aℂ ^ n)⁻¹) = Pℂ := by
        rw [hconj_j]
        calc Pℂ * (1 - lam j • Aℂ ^ n) * Qℂ * (Pℂ * (1 - lam j • Aℂ ^ n)⁻¹)
            = Pℂ * (1 - lam j • Aℂ ^ n) * (Qℂ * Pℂ) * (1 - lam j • Aℂ ^ n)⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = Pℂ * ((1 - lam j • Aℂ ^ n) * (1 - lam j • Aℂ ^ n)⁻¹) := by
                rw [hPℂ_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Pℂ := by rw [Matrix.mul_nonsing_inv _ hunit_j, Matrix.mul_one]
      calc (1 - lam j • A'ℂ ^ n)⁻¹ * Pℂ
          = (1 - lam j • A'ℂ ^ n)⁻¹ *
              ((1 - lam j • A'ℂ ^ n) * (Pℂ * (1 - lam j • Aℂ ^ n)⁻¹)) := by rw [hmul]
        _ = Pℂ * (1 - lam j • Aℂ ^ n)⁻¹ := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit_j', Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hinv_j, ← Matrix.mulVec_mulVec]
  have hli_complex :
      LinearIndependent ℂ (fun j : Fin q ↦
          (1 - lam j • A'ℂ ^ n)⁻¹.mulVec ((1 - A'ℂ)⁻¹.mulVec ((1 - A'ℂ ^ n).mulVec C'ℂ))) ↔
        LinearIndependent ℂ (fun j : Fin q ↦
          (1 - lam j • Aℂ ^ n)⁻¹.mulVec ((1 - Aℂ)⁻¹.mulVec ((1 - Aℂ ^ n).mulVec Cℂ))) := by
    simp_rw [hvec_eq]
    exact ⟨fun h ↦ LinearIndependent.of_comp Pℂ.mulVecLin h,
      fun h ↦ h.map' Pℂ.mulVecLin (by
        ext x
        simp only [LinearMap.mem_ker, Submodule.mem_bot, Matrix.mulVecLin_apply]
        exact ⟨fun hx ↦ by
          have := congrArg Qℂ.mulVec hx
          rwa [Matrix.mulVec_mulVec, hPℂ_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this,
          fun hx ↦ by simp [hx]⟩)⟩
  exact ⟨hrad_eq, hli_real, hvec_eq, hli_complex⟩

/-- The `N \times N` Takens lower-shift matrix with `1`s on the first subdiagonal. -/
def takensLowerShift (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0

/-- Definitional equality for `takensLowerShift`. -/
theorem takensLowerShift_def (N : ℕ) :
    takensLowerShift N = Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0 := rfl

@[simp]
theorem takensLowerShift_apply {N : ℕ} (i j : Fin N) :
    takensLowerShift N i j = if i.1 = j.1 + 1 then 1 else 0 := rfl

/-- The canonical Takens input vector `(1, 0, \ldots, 0)` in dimension `2 * q + 1`. -/
def takensInputVec (q : ℕ) : Fin (2 * q + 1) → ℝ :=
  Pi.single 0 1

/-- Definitional equality for `takensInputVec`. -/
theorem takensInputVec_def (q : ℕ) :
    takensInputVec q = Pi.single 0 1 := rfl

@[simp]
theorem takensInputVec_apply (q : ℕ) (i : Fin (2 * q + 1)) :
    takensInputVec q i = (Pi.single 0 1 : Fin (2 * q + 1) → ℝ) i := rfl

private theorem takensLowerShift_pow_apply (N k : ℕ) (i j : Fin N) :
    (takensLowerShift N ^ k) i j = if i.1 = j.1 + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, takensLowerShift_apply]
    split_ifs with h
    · have hlt : j.1 + 1 < N := by omega
      rw [Finset.sum_eq_single ⟨j.1 + 1, hlt⟩]
      · have h1 : i.1 = (⟨j.1 + 1, hlt⟩ : Fin N).1 + m := by
          change i.1 = (j.1 + 1) + m
          omega
        simp [h1]
      · intro b _ hb
        have hne : b.1 ≠ j.1 + 1 := fun heq ↦ hb (Fin.ext heq)
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : b.1 = j.1 + 1
      · have ha : i.1 ≠ j.1 + 1 + m := by omega
        simp [hb, ha]
      · simp [hb]

private theorem isUnit_one_sub_of_pow_eq_zero {R : Type*} [Ring R] {x : R} {N : ℕ}
    (hx : x ^ N = 0) :
    IsUnit (1 - x) ∧ (1 - x) * (∑ p ∈ Finset.range N, x ^ p) = 1 := by
  have hgeom : ∀ m : ℕ, (1 - x) * ∑ p ∈ Finset.range m, x ^ p = 1 - x ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have hL : (1 - x) * ∑ p ∈ Finset.range N, x ^ p = 1 := by
    rw [hgeom N, hx, sub_zero]
  have hR : (∑ p ∈ Finset.range N, x ^ p) * (1 - x) = 1 := by
    have hgeomR : ∀ m : ℕ, (∑ p ∈ Finset.range m, x ^ p) * (1 - x) = 1 - x ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
        abel
    rw [hgeomR N, hx, sub_zero]
  exact ⟨⟨⟨1 - x, ∑ p ∈ Finset.range N, x ^ p, hL, hR⟩, rfl⟩, hL⟩

/-- Verification of the immersion hypotheses for the `(2q + 1)`-dimensional Takens lower-shift
system: `A ^ N = 0`, `\rho(A) = 0 < 1`, the Krylov vectors `(A ^ j) C` equal the canonical basis
vectors `e_j` (hence are linearly independent), each periodic-orbit vector has exact coordinates
`i \mapsto \lambda_j^{i / n}`, and for any `0 < n` and distinct eigenvalues `lam : Fin q → ℂ`,
the periodic-orbit vectors are linearly independent over `ℂ` if and only if
`q * n < (2 * q + 1) + n` (holding in particular for all `0 < n \le 2` and failing for
`2 \le q` with `2 * q + 1 \le n`). -/
theorem takens_lowerShift_satisfies_immersion_hypotheses (q : ℕ) :
    let N : ℕ := 2 * q + 1
    let A : Matrix (Fin N) (Fin N) ℝ := takensLowerShift N
    let C : Fin N → ℝ := takensInputVec q
    let Aℂ : Matrix (Fin N) (Fin N) ℂ := A.map Complex.ofRealHom
    let Cℂ : Fin N → ℂ := fun i ↦ (C i : ℂ)
    A ^ N = 0 ∧
      spectralRadius ℂ Aℂ = 0 ∧
      (∀ j : Fin N, (A ^ j.1).mulVec C = Pi.single j 1) ∧
      LinearIndependent ℝ (fun j : Fin N ↦ (A ^ j.1).mulVec C) ∧
      (∀ {n : ℕ}, 0 < n → ∀ (lam : Fin q → ℂ) (j : Fin q) (i : Fin N),
        ((1 - lam j • Aℂ ^ n)⁻¹.mulVec
          (∑ k ∈ Finset.range n, (Aℂ ^ k).mulVec Cℂ)) i = (lam j) ^ (i.1 / n)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ {lam : Fin q → ℂ}, Function.Injective lam →
        (LinearIndependent ℂ (fun j : Fin q ↦
          (1 - lam j • Aℂ ^ n)⁻¹.mulVec
            (∑ k ∈ Finset.range n, (Aℂ ^ k).mulVec Cℂ)) ↔ q * n < N + n)) := by
  intro N A C Aℂ Cℂ
  have hnilp : A ^ N = 0 := by
    ext i j
    rw [takensLowerShift_pow_apply, Matrix.zero_apply]
    split_ifs with h <;> first | rfl | omega
  have hAℂ_pow_apply : ∀ (m : ℕ) (i j : Fin N),
      (Aℂ ^ m) i j = if i.1 = j.1 + m then 1 else 0 := by
    intro m i j
    rw [← Matrix.map_pow, Matrix.map_apply, takensLowerShift_pow_apply]
    split_ifs <;> simp
  have hAℂ_nilp : Aℂ ^ N = 0 := by
    rw [← Matrix.map_pow, hnilp]
    ext i j
    simp
  have hrad : spectralRadius ℂ Aℂ = 0 := by
    have hspec_sub : spectrum ℂ Aℂ ⊆ {0} := by
      intro μ hμ
      by_contra hne0
      rw [Set.mem_singleton_iff] at hne0
      have hpow0 : (μ⁻¹ • Aℂ) ^ N = 0 := by
        rw [smul_pow, hAℂ_nilp, smul_zero]
      have hu1 : IsUnit (1 - μ⁻¹ • Aℂ) := (isUnit_one_sub_of_pow_eq_zero hpow0).1
      have huμ : IsUnit (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - Aℂ) := by
        have hfac : algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - Aℂ =
            (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ) * (1 - μ⁻¹ • Aℂ) := by
          rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
            Matrix.one_mul, smul_smul, mul_inv_cancel₀ hne0, one_smul]
        rw [hfac]
        exact (Ne.isUnit hne0).map (algebraMap ℂ _) |>.mul hu1
      exact hμ huμ
    rw [spectralRadius_eq_of_unital, ← nonpos_iff_eq_zero]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hμ0 : μ = 0 := Set.mem_singleton_iff.mp (hspec_sub hμ)
    simp [hμ0]
  have hkrylov : ∀ j : Fin N, (A ^ j.1).mulVec C = Pi.single j 1 := by
    intro j
    ext i
    simp only [Matrix.mulVec, dotProduct, C, takensInputVec_def]
    rw [Finset.sum_eq_single 0]
    · dsimp only [A]
      rw [takensLowerShift_pow_apply]
      simp [Pi.single_apply, Fin.ext_iff]
    · intro b _ hb
      simp [hb]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ 0))
  have hli_real : LinearIndependent ℝ (fun j : Fin N ↦ (A ^ j.1).mulVec C) := by
    simp_rw [hkrylov]
    have hid : (fun j : Fin N ↦ (Pi.single j 1 : Fin N → ℝ)) =
        fun j : Fin N ↦ (1 : Matrix (Fin N) (Fin N) ℝ) j := by
      ext j k
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hid]
    exact Matrix.linearIndependent_rows_of_det_ne_zero (by simp)
  have hCℂ_mul : ∀ (m : ℕ) (i : Fin N),
      ((Aℂ ^ m).mulVec Cℂ) i = if i.1 = m then 1 else 0 := by
    intro m i
    simp only [Matrix.mulVec, dotProduct, hAℂ_pow_apply, Cℂ, C, takensInputVec_def]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ 0))
  have hcoord : ∀ {n : ℕ}, 0 < n → ∀ (lam : Fin q → ℂ) (j : Fin q) (i : Fin N),
      ((1 - lam j • Aℂ ^ n)⁻¹.mulVec
        (∑ k ∈ Finset.range n, (Aℂ ^ k).mulVec Cℂ)) i = (lam j) ^ (i.1 / n) := by
    intro n hn lam j i
    let B : Matrix (Fin N) (Fin N) ℂ := lam j • Aℂ ^ n
    have hB_nilp : B ^ N = 0 := by
      have hAn_nilp : (Aℂ ^ n) ^ N = 0 := by
        rw [← pow_mul, mul_comm n N, pow_mul, hAℂ_nilp, zero_pow (by dsimp [N]; omega)]
      dsimp only [B]
      rw [smul_pow, hAn_nilp, smul_zero]
    obtain ⟨huB, hgeom⟩ := isUnit_one_sub_of_pow_eq_zero hB_nilp
    have hunit : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det _).mp huB
    have hinv : (1 - B)⁻¹ = ∑ p ∈ Finset.range N, B ^ p := by
      calc (1 - B)⁻¹ = (1 - B)⁻¹ * ((1 - B) * ∑ p ∈ Finset.range N, B ^ p) := by
            rw [hgeom, Matrix.mul_one]
        _ = ∑ p ∈ Finset.range N, B ^ p := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
    change ((1 - B)⁻¹.mulVec (∑ k ∈ Finset.range n, (Aℂ ^ k).mulVec Cℂ)) i = _
    rw [hinv]
    have hsum_vec : ((∑ p ∈ Finset.range N, B ^ p).mulVec
        (∑ k ∈ Finset.range n, (Aℂ ^ k).mulVec Cℂ)) i =
        ∑ p ∈ Finset.range N, ∑ k ∈ Finset.range n,
          (lam j) ^ p * (if i.1 = p * n + k then (1 : ℂ) else 0) := by
      let v_sum : Fin N → ℂ := ∑ k ∈ Finset.range n, (Aℂ ^ k).mulVec Cℂ
      have hsum_mat : ((∑ p ∈ Finset.range N, B ^ p).mulVec v_sum) i =
          ∑ p ∈ Finset.range N, ((B ^ p).mulVec v_sum) i := by
        have hlin : (∑ p ∈ Finset.range N, B ^ p).mulVec v_sum =
            ∑ p ∈ Finset.range N, (B ^ p).mulVec v_sum := by
          ext r
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        exact (congrFun hlin i).trans (Finset.sum_apply i _ _)
      rw [hsum_mat]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hmv_sum : ((B ^ p).mulVec v_sum) i =
          ∑ k ∈ Finset.range n, ((B ^ p).mulVec ((Aℂ ^ k).mulVec Cℂ)) i := by
        have hlin : (B ^ p).mulVec v_sum =
            ∑ k ∈ Finset.range n, (B ^ p).mulVec ((Aℂ ^ k).mulVec Cℂ) :=
          map_sum (B ^ p).mulVecLin _ _
        exact (congrFun hlin i).trans (Finset.sum_apply i _ _)
      rw [hmv_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [B]
      rw [smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_mulVec, ← pow_mul, ← pow_add, mul_comm n p, hCℂ_mul]
    rw [hsum_vec]
    have hp_lt : i.1 / n < N := Nat.lt_of_le_of_lt (Nat.div_le_self i.1 n) i.2
    rw [Finset.sum_eq_single (i.1 / n)]
    · rw [Finset.sum_eq_single (i.1 % n)]
      · have hdiv : (i.1 / n) * n + i.1 % n = i.1 := by
          rw [mul_comm]; exact Nat.div_add_mod i.1 n
        simp [hdiv]
      · intro k hk hkne
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hne_idx : i.1 ≠ (i.1 / n) * n + k := by
          intro heq
          apply hkne
          have hmod := congrArg (· % n) heq
          rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk_lt, eq_comm] at hmod
        simp [hne_idx]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.mod_lt i.1 hn)))
    · intro p _ hpne
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hne_idx : i.1 ≠ p * n + k := by
        intro heq
        apply hpne
        have hdiv := congrArg (· / n) heq
        rwa [mul_comm p n, Nat.mul_add_div hn, Nat.div_eq_of_lt hk_lt, add_zero, eq_comm] at hdiv
      simp [hne_idx]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hp_lt))
  refine ⟨hnilp, hrad, hkrylov, hli_real, hcoord, ?_⟩
  intro n hn lam hlam_inj
  have hfun_eq : (fun j : Fin q ↦
      (1 - lam j • Aℂ ^ n)⁻¹.mulVec (∑ k ∈ Finset.range n, (Aℂ ^ k).mulVec Cℂ)) =
      fun j : Fin q ↦ fun i : Fin N ↦ (lam j) ^ (i.1 / n) := by
    ext j i
    exact hcoord hn lam j i
  rw [hfun_eq]
  constructor
  · intro hli
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · dsimp [N]; omega
    · by_contra hge
      push Not at hge
      let d : ℕ := (N - 1) / n + 1
      have hd_lt_q : d < q := by
        have hN_pos : 0 < N := by dsimp [N]; omega
        have hsub_mul : (q - 1) * n + n = q * n := by
          simpa [Nat.sub_add_cancel hq_pos] using (Nat.add_mul (q - 1) 1 n).symm
        have hlt_mul : N - 1 < (q - 1) * n := by omega
        have hdiv_lt : (N - 1) / n < q - 1 := (Nat.div_lt_iff_lt_mul hn).mpr hlt_mul
        dsimp [d]
        omega
      let g_ind : Fin d → (Fin N → ℂ) :=
        fun r i ↦ if i.1 / n = r.1 then (1 : ℂ) else 0
      let S : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ (Set.range g_ind)
      have hmem_S : ∀ j : Fin q, (fun i : Fin N ↦ (lam j) ^ (i.1 / n)) ∈ S := by
        intro j
        have hexp : (fun i : Fin N ↦ (lam j) ^ (i.1 / n)) =
            ∑ r : Fin d, (lam j) ^ r.1 • g_ind r := by
          ext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g_ind]
          have hi_div : i.1 / n < d := by
            dsimp only [d]
            have hi_le : i.1 ≤ N - 1 := by omega
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hi_le)
          rw [Finset.sum_eq_single ⟨i.1 / n, hi_div⟩]
          · simp
          · intro r _ hr
            have hne : i.1 / n ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        rw [hexp]
        exact Submodule.sum_mem S fun r _ ↦ Submodule.smul_mem S _ (Submodule.subset_span ⟨r, rfl⟩)
      let T_surj : (Fin d → ℂ) →ₗ[ℂ] S :=
        { toFun := fun c ↦ ⟨∑ r : Fin d, c r • g_ind r,
            Submodule.sum_mem S fun r _ ↦ Submodule.smul_mem S _ (Submodule.subset_span ⟨r, rfl⟩)⟩
          map_add' := fun c₁ c₂ ↦ by ext i; simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun a c ↦ by ext i; simp [Finset.smul_sum, smul_smul] }
      let f_S : Fin q → S := fun j ↦ ⟨_, hmem_S j⟩
      have hli_S : LinearIndependent ℂ f_S := LinearIndependent.of_comp S.subtype hli
      have hT_mem : ∀ j : Fin q, ∃ c : Fin d → ℂ, T_surj c = f_S j := fun j ↦
        ⟨fun r ↦ (lam j) ^ r.1, by
          ext i
          simp only [T_surj, LinearMap.coe_mk, AddHom.coe_mk, f_S, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, g_ind]
          have hi_div : i.1 / n < d := by
            dsimp only [d]
            have hi_le : i.1 ≤ N - 1 := by omega
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hi_le)
          rw [Finset.sum_eq_single ⟨i.1 / n, hi_div⟩]
          · simp
          · intro r _ hr
            have hne : i.1 / n ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))⟩
      choose c_map hc_map using hT_mem
      have hli_c : LinearIndependent ℂ c_map := by
        refine LinearIndependent.of_comp T_surj ?_
        have hcomp : T_surj ∘ c_map = f_S := funext hc_map
        rwa [hcomp]
      have hq_le : q ≤ d := by
        simpa using hli_c.fintype_card_le_finrank
      omega
  · intro hqn
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · exact linearIndependent_empty_type
    · have hidx_lt : ∀ r : Fin q, r.1 * n < N := by
        intro r
        have hle1 : r.1 + 1 ≤ q := r.2
        have hmul_le : (r.1 + 1) * n ≤ q * n := Nat.mul_le_mul_right n hle1
        have hexp : (r.1 + 1) * n = r.1 * n + n := Nat.succ_mul r.1 n
        omega
      let π : (Fin N → ℂ) →ₗ[ℂ] (Fin q → ℂ) :=
        { toFun := fun v r ↦ v ⟨r.1 * n, hidx_lt r⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      refine LinearIndependent.of_comp π ?_
      have hvand : (⇑π ∘ fun j : Fin q ↦ fun i : Fin N ↦ (lam j) ^ (i.1 / n)) =
          fun j : Fin q ↦ (Matrix.vandermonde lam) j := by
        ext j r
        simp [π, Matrix.vandermonde, Nat.mul_div_cancel _ hn]
      rw [hvand]
      exact Matrix.linearIndependent_rows_of_det_ne_zero
        (Matrix.det_vandermonde_ne_zero_iff.mpr hlam_inj)

end IsomorphismsAndTakens

/-! ### 4. Periodic-Point Differential Injectivity (Lemma 3.2) -/

section Lemma3_2

/-- Unrolling `linearGS` by `n` backward steps:
`f(x) = \sum_{k=0}^{n-1} \omega(\phi^{-k}(x)) A^k C + A^n f(\phi^{-n}(x))`. -/
theorem linearGS_unroll
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hbdd : BddAbove (Set.range fun y : M ↦ ‖ω y‖)) (n : ℕ) (x : M) :
    linearGS A C φ ω x =
      ∑ k ∈ Finset.range n, ω ((φ.symm^[k]) x) • (matrixCLM A ^ k) C +
        (matrixCLM A ^ n) (linearGS A C φ ω ((φ.symm^[n]) x)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hrec := linearGS_recursion A C φ ω ((φ.symm^[m]) x)
      (linearGS_summable_of_spectralRadius_lt_one A C φ ω hρ hbdd _)
    rw [hrec, map_add, map_smul, Function.iterate_succ_apply', pow_succ, add_comm]
    rfl

/-- **Lemma 3.2 (`condition for linind`)**: Let `m` be a periodic point of `\phi` with period
`n > 0`. Suppose `returnMFDeriv \phi n m` has `q = \mathrm{finrank}_{\mathbb{R}} E` linearly
independent complexified eigenvectors `v_j` with eigenvalues `\lambda_j`, `I - \lambda_j A^n` is
invertible (`\rho(\lambda_j A^n) < 1`), `\omega` is bounded and `C^1`, `linearGS A C \phi \omega`
is differentiable at `m`, and the `q` complex vectors
`\{(I - \lambda_j A^n)⁻¹ \sum_{k=0}^{n-1} (D(\omega \circ \phi^{-k})(m) v_j) A^k C\}_j` are
linearly independent over `ℂ`. Then `mfderiv` of `linearGS A C \phi \omega` at `m` is injective. -/
theorem injective_mfderiv_linearGS_of_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}
    (hr : 1 ≤ r) (φ : M ≃ₘ^r⟮I, I⟯ M)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    {ω : M → ℝ} (hω_cd : ContMDiff I 𝓘(ℝ) 1 ω)
    (hω_bdd : BddAbove (Set.range fun y : M ↦ ‖ω y‖))
    {m : M} {n : ℕ} (hm_per : (φ.symm^[n]) m = m)
    (hf_diff : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (linearGS A C φ ω) m)
    {lam : Fin (Module.finrank ℝ E) → ℂ}
    {v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)}
    (hv_indep : LinearIndependent ℂ v)
    (hv_eig : ∀ j : Fin (Module.finrank ℝ E),
      complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j)
    (hlam_ρ : ∀ j : Fin (Module.finrank ℝ E),
      spectralRadius ℂ (lam j • (A.map Complex.ofRealHom) ^ n) < 1)
    (hvec_indep : LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
      (1 - lam j • (A.map Complex.ofRealHom) ^ n)⁻¹.mulVec
        (∑ k ∈ Finset.range n,
          complexifyScalarLinear (mvfderiv I (ω ∘ (φ.symm^[k])) m).toLinearMap (v j) •
            ((A.map Complex.ofRealHom) ^ k).mulVec (fun i ↦ (C i : ℂ))))) :
    Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (linearGS A C φ ω) m) := by
  rw [← TauCeti.injective_mvfderiv_iff]
  let f := linearGS A C φ ω
  let D : TangentSpace I m →L[ℝ] EuclideanSpace ℝ (Fin N) := mvfderiv I f m
  suffices hD_inj : Function.Injective (complexifyLinearMap D.toLinearMap) from
    (complexifyLinearMap_injective_iff D.toLinearMap).mp hD_inj
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hiter_mdiff : ∀ k : ℕ, MDifferentiable I I (φ.symm^[k]) := fun k ↦ by
    induction k with
    | zero => exact mdifferentiable_id
    | succ l ihl =>
      rw [Function.iterate_succ']
      exact (φ.symm.contMDiff.mdifferentiable hr0).comp ihl
  let term : ℕ → M → EuclideanSpace ℝ (Fin N) :=
    fun k x ↦ ω ((φ.symm^[k]) x) • (matrixCLM A ^ k) C
  let sumTerm : M → EuclideanSpace ℝ (Fin N) := fun x ↦ ∑ k ∈ Finset.range n, term k x
  let remTerm : M → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ (matrixCLM A ^ n) (f ((φ.symm^[n]) x))
  have hunroll : f = sumTerm + remTerm := funext (linearGS_unroll A C φ ω hρ hω_bdd n)
  have hterm_mdiff : ∀ k : ℕ, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (term k) m :=
    fun k ↦ ((hω_cd.mdifferentiable one_ne_zero _).comp m (hiter_mdiff k m)).smul
      mdifferentiableAt_const
  have hsum_mdiff : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) sumTerm m := by
    have : ∀ s : Finset ℕ,
        MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (fun x ↦ ∑ k ∈ s, term k x) m := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using mdifferentiableAt_const
      | @insert a s ha ihs =>
        have h_ins : (fun x ↦ ∑ k ∈ insert a s, term k x) =
            term a + fun x ↦ ∑ k ∈ s, term k x := by
          ext x i
          simp [Finset.sum_insert ha]
        rw [h_ins]
        exact (hterm_mdiff a).add ihs
    exact this (Finset.range n)
  have hf_comp_mdiff : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (f ∘ (φ.symm^[n])) m :=
    (hm_per.symm ▸ hf_diff).comp m (hiter_mdiff n m)
  have hrem_mdiff : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) remTerm m :=
    (matrixCLM A ^ n).mdifferentiableAt.comp m hf_comp_mdiff
  have hD_eq : ∀ u : TangentSpace I m,
      D u = ∑ k ∈ Finset.range n,
          (mvfderiv I (ω ∘ (φ.symm^[k])) m u) • (matrixCLM A ^ k) C +
        (matrixCLM A ^ n) (D (returnMFDeriv φ n m u)) := by
    intro u
    have h1 : D u = mvfderiv I (sumTerm + remTerm) m u := by
      dsimp only [D]
      rw [hunroll]
    rw [h1, mvfderiv_add hsum_mdiff hrem_mdiff, add_apply,
      TauCeti.mvfderiv_fun_sum fun k _ ↦ hterm_mdiff k, sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      let L_k : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight ((matrixCLM A ^ k) C)
      change mvfderiv I (L_k ∘ (ω ∘ (φ.symm^[k]))) m u = _
      rw [L_k.mvfderiv_comp_apply
        ((hω_cd.mdifferentiable one_ne_zero _).comp m (hiter_mdiff k m))]
      dsimp only [L_k]
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    · change mvfderiv I ((matrixCLM A ^ n) ∘ (f ∘ (φ.symm^[n]))) m u = _
      rw [(matrixCLM A ^ n).mvfderiv_comp_apply hf_comp_mdiff]
      congr 1
      have hcomp := mvfderiv_comp_apply m (hm_per.symm ▸ hf_diff) (hiter_mdiff n m) u
      rw [hcomp]
      have hcast : ∀ (y : M) (hy : y = m) (w : TangentSpace I y),
          mvfderiv I f y w = D (tangentSpaceCast I y m w) := by
        rintro y rfl w
        rfl
      exact hcast ((φ.symm^[n]) m) hm_per (mfderiv I I (φ.symm^[n]) m u)
  let e_real := EuclideanSpace.equiv (Fin N) ℝ
  let toCoord : TauCeti.Complexification (EuclideanSpace ℝ (Fin N)) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun z i ↦ ⟨e_real z.re i, e_real z.im i⟩
      map_add' := fun _ _ ↦ by ext i; apply Complex.ext <;> simp
      map_smul' := fun _ _ ↦ by
        ext i
        apply Complex.ext
        · simp
        · simp; ring }
  let Aℂ : Matrix (Fin N) (Fin N) ℂ := A.map Complex.ofRealHom
  let Cℂ : Fin N → ℂ := fun i ↦ (C i : ℂ)
  have hDc_eig : ∀ j : Fin (Module.finrank ℝ E),
      toCoord (complexifyLinearMap D.toLinearMap (v j)) =
        (1 - lam j • Aℂ ^ n)⁻¹.mulVec
          (∑ k ∈ Finset.range n,
            complexifyScalarLinear (mvfderiv I (ω ∘ (φ.symm^[k])) m).toLinearMap (v j) •
              (Aℂ ^ k).mulVec Cℂ) := by
    intro j
    let z := v j
    let y : Fin N → ℂ := toCoord (complexifyLinearMap D.toLinearMap z)
    let W_j : Fin N → ℂ := ∑ k ∈ Finset.range n,
      complexifyScalarLinear (mvfderiv I (ω ∘ (φ.symm^[k])) m).toLinearMap z •
        (Aℂ ^ k).mulVec Cℂ
    have hlin_eq : y = W_j + (lam j • Aℂ ^ n).mulVec y := by
      ext i
      have hre := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ e_real x i) (hD_eq z.re)
      have him := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ e_real x i) (hD_eq z.im)
      have hmat_coord : ∀ (w : EuclideanSpace ℝ (Fin N)),
          e_real ((matrixCLM A ^ n) w) i = ((A ^ n).mulVec (e_real w)) i := by
        intro w
        rw [← matrixCLM_pow, matrixCLM_apply]
        rfl
      have hvec_coord : ∀ (k : ℕ), e_real ((matrixCLM A ^ k) C) i = ((A ^ k).mulVec C.ofLp) i := by
        intro k
        rw [← matrixCLM_pow, matrixCLM_apply]
        rfl
      have hA_mul : ((lam j • Aℂ ^ n).mulVec y) i =
          lam j * ((Aℂ ^ n).mulVec y) i := by
        rw [Matrix.smul_mulVec]
        rfl
      have hA_re_im : ((Aℂ ^ n).mulVec y) i =
          ⟨((A ^ n).mulVec (e_real (D z.re))) i, ((A ^ n).mulVec (e_real (D z.im))) i⟩ := by
        dsimp only [Aℂ]
        rw [← Matrix.map_pow]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, y,
          toCoord, LinearMap.coe_mk, AddHom.coe_mk, complexifyLinearMap_apply_re,
          complexifyLinearMap_apply_im]
        apply Complex.ext <;> simp
      have hW_re : (W_j i).re = ∑ k ∈ Finset.range n,
          mvfderiv I (ω ∘ (φ.symm^[k])) m z.re * ((A ^ k).mulVec C.ofLp) i := by
        have hAk_coord : ∀ k : ℕ, ((Aℂ ^ k).mulVec Cℂ) i = (((A ^ k).mulVec C.ofLp) i : ℂ) := by
          intro k
          dsimp only [Aℂ, Cℂ]
          rw [← Matrix.map_pow]
          simp [Matrix.mulVec, dotProduct]
        dsimp only [W_j]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hAk_coord, Complex.re_sum,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          complexifyScalarLinear_apply_re, ContinuousLinearMap.coe_coe]
      have hW_im : (W_j i).im = ∑ k ∈ Finset.range n,
          mvfderiv I (ω ∘ (φ.symm^[k])) m z.im * ((A ^ k).mulVec C.ofLp) i := by
        have hAk_coord : ∀ k : ℕ, ((Aℂ ^ k).mulVec Cℂ) i = (((A ^ k).mulVec C.ofLp) i : ℂ) := by
          intro k
          dsimp only [Aℂ, Cℂ]
          rw [← Matrix.map_pow]
          simp [Matrix.mulVec, dotProduct]
        dsimp only [W_j]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hAk_coord, Complex.im_sum,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
          complexifyScalarLinear_apply_im, ContinuousLinearMap.coe_coe]
      have hsmul_coord : ∀ (r : ℝ) (k : ℕ),
          e_real (r • (matrixCLM A ^ k) C) i = r * ((A ^ k).mulVec C.ofLp) i := by
        intro r k
        rw [map_smul, Pi.smul_apply, smul_eq_mul, hvec_coord]
      apply Complex.ext
      · simp only [Pi.add_apply, Complex.add_re, hW_re, hA_mul, hA_re_im, Complex.mul_re]
        have hre' : (y i).re = ∑ k ∈ Finset.range n,
            mvfderiv I (ω ∘ (φ.symm^[k])) m z.re * ((A ^ k).mulVec C.ofLp) i +
            ((A ^ n).mulVec (e_real (D (returnMFDeriv φ n m z.re)))) i := by
          change e_real (D z.re) i = _
          rw [hre, map_add, Pi.add_apply, map_sum, Finset.sum_apply, hmat_coord]
          simp_rw [hsmul_coord]
        have hmat_T : ((A ^ n).mulVec (e_real (D (returnMFDeriv φ n m z.re)))) i =
            (lam j).re * ((A ^ n).mulVec (e_real (D z.re))) i -
              (lam j).im * ((A ^ n).mulVec (e_real (D z.im))) i := by
          have heq_vec : e_real (D (returnMFDeriv φ n m z.re)) =
              (lam j).re • e_real (D z.re) - (lam j).im • e_real (D z.im) := by
            have hv_re : returnMFDeriv φ n m z.re =
                (lam j • z).re := congrArg TauCeti.Complexification.re (hv_eig j)
            rw [hv_re, TauCeti.Complexification.smul_re, map_sub, map_smul, map_smul,
              map_sub, map_smul, map_smul]
          rw [heq_vec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
          simp
        linarith
      · simp only [Pi.add_apply, Complex.add_im, hW_im, hA_mul, hA_re_im, Complex.mul_im]
        have him' : (y i).im = ∑ k ∈ Finset.range n,
            mvfderiv I (ω ∘ (φ.symm^[k])) m z.im * ((A ^ k).mulVec C.ofLp) i +
            ((A ^ n).mulVec (e_real (D (returnMFDeriv φ n m z.im)))) i := by
          change e_real (D z.im) i = _
          rw [him, map_add, Pi.add_apply, map_sum, Finset.sum_apply, hmat_coord]
          simp_rw [hsmul_coord]
        have hmat_T : ((A ^ n).mulVec (e_real (D (returnMFDeriv φ n m z.im)))) i =
            (lam j).im * ((A ^ n).mulVec (e_real (D z.re))) i +
              (lam j).re * ((A ^ n).mulVec (e_real (D z.im))) i := by
          have heq_vec : e_real (D (returnMFDeriv φ n m z.im)) =
              (lam j).im • e_real (D z.re) + (lam j).re • e_real (D z.im) := by
            have hv_im : returnMFDeriv φ n m z.im =
                (lam j • z).im := congrArg TauCeti.Complexification.im (hv_eig j)
            rw [hv_im, TauCeti.Complexification.smul_im, map_add, map_smul, map_smul,
              map_add, map_smul, map_smul]
          rw [heq_vec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          simp
        linarith
    have hsub_eq : (1 - lam j • Aℂ ^ n).mulVec y = W_j := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
      exact hlin_eq
    have hunit : IsUnit (1 - lam j • Aℂ ^ n).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_complex _ (hlam_ρ j))
    calc y = (1 - lam j • Aℂ ^ n)⁻¹.mulVec ((1 - lam j • Aℂ ^ n).mulVec y) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (1 - lam j • Aℂ ^ n)⁻¹.mulVec W_j := by rw [hsub_eq]
  have himg_indep : LinearIndependent ℂ
      (fun j : Fin (Module.finrank ℝ E) ↦ complexifyLinearMap D.toLinearMap (v j)) := by
    refine LinearIndependent.of_comp toCoord ?_
    simpa only [Function.comp_def, hDc_eig] using hvec_indep
  have _ : FiniteDimensional ℝ (TangentSpace I m) :=
    FiniteDimensional.of_injective (tangentSpaceCastModel I m).toLinearMap
      (tangentSpaceCastModel I m).injective
  obtain ⟨_, hdim_c⟩ := finrank_complexification (TangentSpace I m)
  have hdim_tan : Module.finrank ℝ (TangentSpace I m) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace m
  let bv : Module.Basis (Fin (Module.finrank ℝ E)) ℂ
      (TauCeti.Complexification (TangentSpace I m)) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_indep (by simp [hdim_c, hdim_tan])
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hsum : ∑ j : Fin (Module.finrank ℝ E),
      bv.repr z j • complexifyLinearMap D.toLinearMap (v j) = 0 := by
    have hmap := map_sum (complexifyLinearMap D.toLinearMap)
      (fun j : Fin (Module.finrank ℝ E) ↦ bv.repr z j • bv j) Finset.univ
    rw [bv.sum_repr z, hz] at hmap
    have hbv : ∀ j : Fin (Module.finrank ℝ E), bv j = v j :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hv_indep _)
    simp only [map_smul, hbv] at hmap
    exact hmap.symm
  have hcoef0 : ∀ j : Fin (Module.finrank ℝ E), bv.repr z j = 0 :=
    Fintype.linearIndependent_iff.mp himg_indep _ hsum
  rw [← bv.sum_repr z]
  simp [hcoef0]

end Lemma3_2

end Papers.arxiv_2108_05024
