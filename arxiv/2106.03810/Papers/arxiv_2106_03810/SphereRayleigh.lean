module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.ComplexSphereMoments
public import PaperLib.Analysis.InnerProductSpace.SymmetricPowerMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.LinearAlgebra.SymmetricPower.CycleIndex
import PaperLib.Analysis.Matrix.NumericalRange
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Complex Sphere Constants, Rayleigh Function, `L^p(S^{2n-1})`, and `Φ'_p`

Foundational sphere normalization constants, continuous Rayleigh maps `f_A(ξ) = ⟨ξ, Aξ⟩`,
`L^p(S^{2n-1})` norms, the centering operator `T(f) = f - ∫ f dσ`, and the induced weakly
unitarily invariant norms `Φ'_p(A) = ‖f_A‖_{L^p}` for `arXiv:2106.03810v1`.

## Main declarations

- Normalization constants: `dnConst`, `cnConst`, `two_mul_sphereNormConst_two`.
- Sphere helpers: `unitarySphere_continuous`, `map_unitarySphere_complexSphereMeasure`,
  `integrable_complexSphere_of_continuous`, `eq_zero_of_complexSphere_ae_zero_of_continuous`.
- Continuous Rayleigh function `f_A`: `rayleighFn`, `rayleighFn_eq_zero_iff`,
  `integral_rayleighFn_eq_trace_div`.
- `L^p(S^{2n-1})` norm and centering: `lpSphereNorm`, `centerOp`, `phiPrime`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.03810v1`).

## Formalization Notes

None in these definitions; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder ComplexStarModule ENNReal
open scoped TensorProduct

namespace Papers.arxiv_2106_03810

/-! ### Shared Sphere & Positivity Helpers -/

/-- Continuity of the unitary sphere action `MeasureTheory.unitarySphere U`. -/
theorem unitarySphere_continuous {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Continuous (unitarySphere U) :=
  continuous_unitarySphere U

/-- Haar invariance of `MeasureTheory.complexSphereMeasure n` under
`MeasureTheory.unitarySphere U`. -/
theorem map_unitarySphere_complexSphereMeasure {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (complexSphereMeasure n).map (unitarySphere U) = complexSphereMeasure n :=
  map_unitaryGroup_complexSphereMeasure U

/-- Integrability of any continuous sphere function with respect to `complexSphereMeasure n`. -/
theorem integrable_complexSphere_of_continuous {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, F)) :
    Integrable f (complexSphereMeasure n) :=
  integrable_complexSphereMeasure_of_continuous f.continuous

/-- If a continuous nonnegative function on `S^{2n-1}` has zero integral against
`complexSphereMeasure n`, then it vanishes everywhere on `S^{2n-1}`. -/
theorem eq_zero_of_complexSphere_ae_zero_of_continuous {n : ℕ}
    {g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hg_nn : ∀ ξ, 0 ≤ g ξ) (hg_cont : Continuous g)
    (hint : ∫ ξ, g ξ ∂(complexSphereMeasure n) = 0) :
    ∀ ξ, g ξ = 0 := by
  have hg_int : Integrable g (complexSphereMeasure n) :=
    integrable_complexSphereMeasure_of_continuous hg_cont
  have hae : g =ᵐ[complexSphereMeasure n] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hint
  intro ξ
  by_contra hne
  have hpos : 0 < g ξ := lt_of_le_of_ne (hg_nn ξ) (Ne.symm hne)
  let U : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := {η | 0 < g η}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
  have hU_zero : complexSphereMeasure n U = 0 :=
    measure_mono_null (fun η (hη : 0 < g η) ↦ ne_of_gt hη) hae
  let e := complexToRealSphereEquiv n
  let V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1) := e.symm ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage e.symm.continuous
  have hV_zero :
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2)) V = 0 := by
    rw [← map_complexToRealSphereEquiv_complexSphereMeasure n,
      Measure.map_apply e.continuous.measurable hV_open.measurableSet]
    have hpre : e ⁻¹' V = U := by ext η; simp [V]
    rw [hpre]
    exact hU_zero
  have hsupp :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2))).support =
        Set.univ :=
    TauCeti.Probability.support_uniformSphereMeasure
  have hmem : e ξ ∈
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2))).support := by
    rw [hsupp]; exact Set.mem_univ _
  have hpos_V :
      0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2)) V :=
    (Measure.mem_support_iff_forall (e ξ)).mp hmem V
      (hV_open.mem_nhds (show e.symm (e ξ) ∈ U by rw [e.symm_apply_apply]; exact hpos))
  exact hpos_V.ne' hV_zero

/-! ### Normalization Constants -/

/-- Normalization factor `d_n = 6 c_{n,3} = n(n+1)(n+2)`. -/
def dnConst (n : ℕ) : ℕ := n * (n + 1) * (n + 2)

/-- Definitional expansion of `dnConst`. -/
theorem dnConst_def (n : ℕ) : dnConst n = n * (n + 1) * (n + 2) := rfl

/-- Positivity of `dnConst n` for `0 < n`. -/
theorem dnConst_pos {n : ℕ} (hn : 0 < n) : 0 < dnConst n := by
  rw [dnConst_def]
  positivity

/-- Identity `d_n = 6 * sphereNormConst n 3` for `0 < n`. -/
theorem dnConst_eq_six_mul_sphereNormConst {n : ℕ} (hn : 0 < n) :
    dnConst n = 6 * sphereNormConst n 3 := by
  set m := n - 1
  have hm : n = m + 1 := (Nat.sub_add_cancel hn).symm
  rw [dnConst_def, sphereNormConst_def, hm]
  have hadd : m + 1 + 3 - 1 = m + 3 := by omega
  rw [hadd]
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := m + 3) (k := 3) (by omega)
  rw [add_tsub_cancel_right] at h1
  have hfac : Nat.factorial (m + 3) =
      (m + 3) * (m + 2) * (m + 1) * Nat.factorial m := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hfac, show Nat.factorial 3 = 6 by decide] at h1
  have hcancel := Nat.mul_right_cancel (Nat.factorial_pos m) (by
    calc ((m + 3).choose 3 * 6) * m.factorial
        = (m + 3).choose 3 * 6 * m.factorial := by ring
      _ = (m + 3) * (m + 2) * (m + 1) * m.factorial := h1)
  calc (m + 1) * (m + 1 + 1) * (m + 1 + 2)
      = (m + 3) * (m + 2) * (m + 1) := by ring
    _ = (m + 3).choose 3 * 6 := hcancel.symm
    _ = 6 * (m + 3).choose 3 := by ring

/-- Normalization factor `c_n = 24 c_{n,4} = n(n+1)(n+2)(n+3)`. -/
def cnConst (n : ℕ) : ℕ := n * (n + 1) * (n + 2) * (n + 3)

/-- Definitional expansion of `cnConst`. -/
theorem cnConst_def (n : ℕ) : cnConst n = n * (n + 1) * (n + 2) * (n + 3) := rfl

/-- Positivity of `cnConst n` for `0 < n`. -/
theorem cnConst_pos {n : ℕ} (hn : 0 < n) : 0 < cnConst n := by
  rw [cnConst_def]
  positivity

/-- Identity `c_n = 24 * sphereNormConst n 4` for `0 < n`. -/
theorem cnConst_eq_twentyFour_mul_sphereNormConst {n : ℕ} (hn : 0 < n) :
    cnConst n = 24 * sphereNormConst n 4 := by
  set m := n - 1
  have hm : n = m + 1 := (Nat.sub_add_cancel hn).symm
  rw [cnConst_def, sphereNormConst_def, hm]
  have hadd : m + 1 + 4 - 1 = m + 4 := by omega
  rw [hadd]
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := m + 4) (k := 4) (by omega)
  rw [add_tsub_cancel_right] at h1
  have hfac : Nat.factorial (m + 4) =
      (m + 4) * (m + 3) * (m + 2) * (m + 1) * Nat.factorial m := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hfac, show Nat.factorial 4 = 24 by decide] at h1
  have hcancel := Nat.mul_right_cancel (Nat.factorial_pos m) (by
    calc ((m + 4).choose 4 * 24) * m.factorial
        = (m + 4).choose 4 * 24 * m.factorial := by ring
      _ = (m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial := h1)
  calc (m + 1) * (m + 1 + 1) * (m + 1 + 2) * (m + 1 + 3)
      = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by ring
    _ = (m + 4).choose 4 * 24 := hcancel.symm
    _ = 24 * (m + 4).choose 4 := by ring

/-- Identity `2 * sphereNormConst n 2 = n * (n + 1)` for `0 < n`. -/
theorem two_mul_sphereNormConst_two {n : ℕ} (hn : 0 < n) :
    2 * sphereNormConst n 2 = n * (n + 1) := by
  set m := n - 1
  have hm : n = m + 1 := (Nat.sub_add_cancel hn).symm
  rw [sphereNormConst_def, hm]
  have hadd : m + 1 + 2 - 1 = m + 2 := by omega
  rw [hadd]
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := m + 2) (k := 2) (by omega)
  rw [add_tsub_cancel_right] at h1
  have hfac : Nat.factorial (m + 2) =
      (m + 2) * (m + 1) * Nat.factorial m := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hfac, show Nat.factorial 2 = 2 by decide] at h1
  have hcancel := Nat.mul_right_cancel (Nat.factorial_pos m) (by
    calc ((m + 2).choose 2 * 2) * m.factorial
        = (m + 2).choose 2 * 2 * m.factorial := by ring
      _ = (m + 2) * (m + 1) * m.factorial := h1)
  calc 2 * (m + 2).choose 2
      = (m + 2).choose 2 * 2 := by ring
    _ = (m + 2) * (m + 1) := hcancel
    _ = (m + 1) * (m + 1 + 1) := by ring

/-! ### Rayleigh Function `f_A`, `L^p(S^{2n-1})`, and Centering `T` -/

/-- The continuous Rayleigh function `f_A(ξ) = ⟨Aξ, ξ⟩` on `S^{2n-1}`, represented in Mathlib's
inner product convention as `⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ`. -/
def rayleighFn (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) where
  toFun ξ := ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ
  continuous_toFun :=
    Continuous.inner continuous_subtype_val
      (A.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val)

/-- Definitional expansion of `rayleighFn`. -/
theorem rayleighFn_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    rayleighFn n A =
      ⟨fun ξ ↦ ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ,
        Continuous.inner continuous_subtype_val
          (A.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val)⟩ :=
  rfl

/-- Evaluation of `rayleighFn` at a unit sphere point `ξ`. -/
@[simp, grind =]
theorem rayleighFn_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    rayleighFn n A ξ = ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ :=
  rfl

/-- Zero matrix gives the zero Rayleigh function. -/
@[simp]
theorem rayleighFn_zero (n : ℕ) : rayleighFn n 0 = 0 := by
  ext ξ
  simp

/-- Identity matrix gives the constant `1` Rayleigh function. -/
@[simp]
theorem rayleighFn_one (n : ℕ) : rayleighFn n 1 = 1 := by
  ext ξ
  have h1 : ‖ξ.val‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  simp only [rayleighFn_apply, ContinuousMap.one_apply]
  change ⟪ξ.val, (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin ξ.val⟫_ℂ = 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    inner_self_eq_norm_sq_to_K, h1]
  norm_num

/-- Additivity of `rayleighFn` in the matrix argument. -/
theorem rayleighFn_add (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    rayleighFn n (A + B) = rayleighFn n A + rayleighFn n B := by
  ext ξ
  simp [map_add Matrix.toEuclideanLin, inner_add_right]

/-- Subtraction property of `rayleighFn`. -/
theorem rayleighFn_sub (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    rayleighFn n (A - B) = rayleighFn n A - rayleighFn n B := by
  ext ξ
  simp [map_sub Matrix.toEuclideanLin, inner_sub_right]

/-- Homogeneity of `rayleighFn` under complex scalar multiplication. -/
theorem rayleighFn_smul (n : ℕ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    rayleighFn n (c • A) = c • rayleighFn n A := by
  ext ξ
  simp [map_smul Matrix.toEuclideanLin, inner_smul_right]

/-- Negation property of `rayleighFn`. -/
theorem rayleighFn_neg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    rayleighFn n (-A) = -rayleighFn n A := by
  ext ξ
  simp [map_neg Matrix.toEuclideanLin, inner_neg_right]

/-- Conjugation property `f_{Aᴴ}(ξ) = star (f_A(ξ))`. -/
theorem rayleighFn_conjTranspose (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    rayleighFn n Aᴴ ξ = star (rayleighFn n A ξ) := by
  simp only [rayleighFn_apply]
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

/-- Unitary conjugation equivariance `f_{U A Uᴴ}(ξ) = f_A(Uᴴ ξ)`. -/
theorem rayleighFn_unitary_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    rayleighFn n ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) ξ =
      rayleighFn n A (unitarySphere (star U) ξ) := by
  simp only [rayleighFn_apply, unitarySphere_val]
  have hmul :
      ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin
          ξ.val =
        (U : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin
          (A.toEuclideanLin (((U : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin ξ.val)) := by
    have h1 :
        ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin =
          (U : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin ∘ₗ
            (A.toEuclideanLin ∘ₗ ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin) := by
      rw [Matrix.mul_assoc]
      change Matrix.toLpLin 2 2 _ =
        Matrix.toLpLin 2 2 _ ∘ₗ (Matrix.toLpLin 2 2 A ∘ₗ Matrix.toLpLin 2 2 _)
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    rw [h1]
    rfl
  rw [hmul, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

/-- Mean Rayleigh value identity `∫ f_A dσ = tr(A) / n` for `0 < n`. -/
theorem integral_rayleighFn_eq_trace_div {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, rayleighFn n A ξ ∂(complexSphereMeasure n) = A.trace / (n : ℂ) := by
  have hray := integral_complexSphere_rayleigh_pow_eq_trace_symm hn A 1
  simp only [pow_one, Nat.add_sub_cancel, Nat.choose_one_right] at hray
  have hsymm :
      LinearMap.trace ℂ (Sym[ℂ]^1 (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin 1) A.toEuclideanLin) =
        A.trace := by
    rw [SymmetricPower.trace_map_eq_sum_partition]
    have hpart_eq : ∀ β : (1 : ℕ).Partition, β.parts = {1} := fun β ↦ by
      have hmem : ∀ m ∈ β.parts, m = 1 := fun m hm ↦ by
        have hpos := β.parts_pos hm
        have hle := Multiset.le_sum_of_mem hm
        rw [β.parts_sum] at hle
        omega
      have hrep : β.parts = Multiset.replicate β.parts.card 1 :=
        Multiset.eq_replicate_card.mpr hmem
      have hsum := congrArg Multiset.sum hrep
      rw [β.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      rw [hrep, ← hsum, Multiset.replicate_one]
    let β0 : (1 : ℕ).Partition :=
      ⟨{1}, fun hi ↦ Multiset.mem_singleton.mp hi ▸ one_pos, by simp⟩
    have huniq : ∀ β : (1 : ℕ).Partition, β = β0 := fun β ↦ by
      rcases β with ⟨p, hp, hs⟩
      have h1 := hpart_eq ⟨p, hp, hs⟩
      dsimp only at h1
      subst h1
      rfl
    rw [Finset.sum_eq_single β0 (fun β _ hne ↦ absurd (huniq β) hne)
      (fun h ↦ absurd (Finset.mem_univ β0) h)]
    have hcent : β0.centralizerProd = 1 := by
      rw [Nat.Partition.centralizerProd_def]
      simp [β0]
    rw [hcent, Nat.cast_one, inv_one, one_mul]
    simp only [β0, Multiset.map_singleton, Multiset.prod_singleton, pow_one]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.trace_toLin_eq A (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ rayleighFn n A ξ) =
      fun ξ ↦ ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ := rfl
  rw [heq, hray, hsymm, div_eq_mul_inv, mul_comm]

/-- Definiteness of `rayleighFn`: `rayleighFn n A = 0 ↔ A = 0`. -/
theorem rayleighFn_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    rayleighFn n A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rayleighFn_zero n⟩
  refine Matrix.forall_inner_toEuclideanLin_eq_zero_iff.mp fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      ⟨(‖x‖ : ℂ)⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          inv_mul_cancel₀ hnorm_pos.ne'])⟩
    have hx_eq : x = (‖x‖ : ℂ) • ξ.val := by
      simp [ξ, smul_smul, Complex.ofReal_ne_zero.mpr hnorm_pos.ne']
    have hξ0 : rayleighFn n A ξ = 0 := congrArg (fun f ↦ f ξ) h
    rw [rayleighFn_apply] at hξ0
    conv_lhs => rw [hx_eq]
    rw [map_smul, inner_smul_left, inner_smul_right, hξ0, mul_zero, mul_zero]

/-- The `L^p(S^{2n-1}, σ)` norm on `C(S^{2n-1}, ℂ)`. -/
def lpSphereNorm (n : ℕ) (p : ℝ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) : ℝ :=
  (∫ ξ, ‖f ξ‖ ^ p ∂(complexSphereMeasure n)) ^ (1 / p)

/-- Definitional expansion of `lpSphereNorm`. -/
theorem lpSphereNorm_def (n : ℕ) (p : ℝ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    lpSphereNorm n p f = (∫ ξ, ‖f ξ‖ ^ p ∂(complexSphereMeasure n)) ^ (1 / p) :=
  rfl

/-- Nonnegativity of `lpSphereNorm`. -/
theorem lpSphereNorm_nonneg (n : ℕ) (p : ℝ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    0 ≤ lpSphereNorm n p f := by
  rw [lpSphereNorm_def]
  exact Real.rpow_nonneg
    (integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg (f ξ)) p) (1 / p)

/-- Value of `lpSphereNorm` at zero function for `0 < p`. -/
@[simp]
theorem lpSphereNorm_zero (n : ℕ) {p : ℝ} (hp : 0 < p) :
    lpSphereNorm n p 0 = 0 := by
  rw [lpSphereNorm_def, one_div]
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

/-- Power identity `(lpSphereNorm n p f) ^ p = ∫ ‖f ξ‖^p dσ` for `0 < p`. -/
theorem lpSphereNorm_rpow_eq (n : ℕ) {p : ℝ} (hp : 0 < p)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    lpSphereNorm n p f ^ p = ∫ ξ, ‖f ξ‖ ^ p ∂(complexSphereMeasure n) := by
  rw [lpSphereNorm_def, one_div]
  exact Real.rpow_inv_rpow
    (integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg (f ξ)) p) hp.ne'

/-- Natural-power identity `(lpSphereNorm n k f) ^ k = ∫ ‖f ξ‖^k dσ` for `0 < k`. -/
theorem lpSphereNorm_pow_nat_eq (n : ℕ) {k : ℕ} (hk : 0 < k)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    lpSphereNorm n (k : ℝ) f ^ k = ∫ ξ, ‖f ξ‖ ^ k ∂(complexSphereMeasure n) := by
  have h := lpSphereNorm_rpow_eq n (Nat.cast_pos.mpr hk) f
  simpa only [Real.rpow_natCast] using h

/-- Scalar homogeneity of `lpSphereNorm` for `0 < p`. -/
theorem lpSphereNorm_smul (n : ℕ) {p : ℝ} (hp : 0 < p) (c : ℂ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    lpSphereNorm n p (c • f) = ‖c‖ * lpSphereNorm n p f := by
  rw [lpSphereNorm_def, lpSphereNorm_def]
  have hint : (∫ ξ, ‖(c • f) ξ‖ ^ p ∂(complexSphereMeasure n)) =
      ‖c‖ ^ p * ∫ ξ, ‖f ξ‖ ^ p ∂(complexSphereMeasure n) := by
    have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ ‖(c • f) ξ‖ ^ p) =
        fun ξ ↦ ‖c‖ ^ p * ‖f ξ‖ ^ p := by
      ext ξ
      simp only [ContinuousMap.smul_apply, smul_eq_mul, norm_mul,
        Real.mul_rpow (norm_nonneg c) (norm_nonneg (f ξ))]
    rw [hfun, integral_const_mul]
  rw [hint, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg (f ξ)) p),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Unitary invariance of `lpSphereNorm` on `C(S^{2n-1}, ℂ)`. -/
theorem lpSphereNorm_comp_unitarySphere {n : ℕ} (p : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    lpSphereNorm n p (f.comp ⟨unitarySphere U, unitarySphere_continuous U⟩) =
      lpSphereNorm n p f := by
  rw [lpSphereNorm_def, lpSphereNorm_def]
  have hmeas : AEStronglyMeasurable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ ‖f ξ‖ ^ p)
      ((complexSphereMeasure n).map (unitarySphere U)) :=
    ((continuous_norm.comp f.continuous).measurable.pow_const p).aestronglyMeasurable
  have himg := integral_map (unitarySphere_continuous U).aemeasurable hmeas
  rw [map_unitarySphere_complexSphereMeasure U] at himg
  congr 1
  exact himg.symm

private lemma lpSphereNorm_eq_norm_toLp {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    lpSphereNorm n p f =
      ‖ContinuousMap.toLp (ENNReal.ofReal p) (complexSphereMeasure n) ℂ f‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [Lp.norm_def,
    MeasureTheory.eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (complexSphereMeasure n) f)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp_pos]) ENNReal.ofReal_ne_top
    f.continuous.aestronglyMeasurable]
  simp only [hp_toReal]
  have hcont : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ ‖f ξ‖ ^ p) :=
    (continuous_norm.comp f.continuous).rpow_const fun _ ↦ Or.inr hp_pos.le
  have hint : Integrable (fun ξ ↦ ‖f ξ‖ ^ p) (complexSphereMeasure n) :=
    integrable_complexSphereMeasure_of_continuous hcont
  have hlint : (∫⁻ ξ, ‖f ξ‖ₑ ^ p ∂(complexSphereMeasure n)) =
      ENNReal.ofReal (∫ ξ, ‖f ξ‖ ^ p ∂(complexSphereMeasure n)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ξ ↦
      Real.rpow_nonneg (norm_nonneg _) p)]
    refine lintegral_congr fun ξ ↦ ?_
    rw [← ofReal_norm (f ξ), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  set I := ∫ ξ, ‖f ξ‖ ^ p ∂(complexSphereMeasure n)
  have hI : 0 ≤ I := integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg (f ξ)) p
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg hI (one_div_nonneg.mpr hp_pos.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), lpSphereNorm_def]

/-- Minkowski's triangle inequality for `lpSphereNorm` when `1 ≤ p`. -/
theorem lpSphereNorm_add_le (n : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    lpSphereNorm n p (f + g) ≤ lpSphereNorm n p f + lpSphereNorm n p g := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  rw [lpSphereNorm_eq_norm_toLp hp (f + g), lpSphereNorm_eq_norm_toLp hp f,
    lpSphereNorm_eq_norm_toLp hp g, map_add]
  exact norm_add_le _ _

/-- Definiteness of `lpSphereNorm` on `C(S^{2n-1}, ℂ)` for `0 < p`. -/
theorem lpSphereNorm_eq_zero_iff {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)} :
    lpSphereNorm n p f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ lpSphereNorm_zero n hp⟩
  have hint0 : ∫ ξ, ‖f ξ‖ ^ p ∂(complexSphereMeasure n) = 0 := by
    rw [← lpSphereNorm_rpow_eq n hp f, h, Real.zero_rpow hp.ne']
  have hcont : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ ‖f ξ‖ ^ p) :=
    (continuous_norm.comp f.continuous).rpow_const fun _ ↦ Or.inr hp.le
  have hall := eq_zero_of_complexSphere_ae_zero_of_continuous
    (fun ξ ↦ Real.rpow_nonneg (norm_nonneg (f ξ)) p) hcont hint0
  ext ξ
  have hξ := hall ξ
  rw [Real.rpow_eq_zero (norm_nonneg (f ξ)) hp.ne'] at hξ
  exact norm_eq_zero.mp hξ

/-- The sphere-centering linear operator `T(f) = f - ∫ f dσ` on `C(S^{2n-1}, ℂ)`. -/
def centerOp (n : ℕ) (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) :=
  f - ContinuousMap.const _ (∫ ξ, f ξ ∂(complexSphereMeasure n))

/-- Definitional expansion of `centerOp`. -/
theorem centerOp_def (n : ℕ) (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    centerOp n f = f - ContinuousMap.const _ (∫ ξ, f ξ ∂(complexSphereMeasure n)) :=
  rfl

/-- Evaluation of `centerOp` at `ξ`. -/
@[simp, grind =]
theorem centerOp_apply (n : ℕ) (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ))
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    centerOp n f ξ = f ξ - ∫ η, f η ∂(complexSphereMeasure n) :=
  rfl

/-- Additivity of `centerOp`. -/
theorem centerOp_add (n : ℕ) (f g : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    centerOp n (f + g) = centerOp n f + centerOp n g := by
  ext ξ
  simp only [centerOp_apply, ContinuousMap.add_apply,
    integral_add (integrable_complexSphere_of_continuous f)
      (integrable_complexSphere_of_continuous g)]
  ring

/-- Scalar homogeneity of `centerOp`. -/
theorem centerOp_smul (n : ℕ) (c : ℂ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    centerOp n (c • f) = c • centerOp n f := by
  ext ξ
  simp only [centerOp_apply, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
  ring

/-- Zero-function value of `centerOp`. -/
@[simp]
theorem centerOp_zero (n : ℕ) : centerOp n 0 = 0 := by
  ext ξ
  simp

/-- Commutation `T(f ∘ U) = (T f) ∘ U` with unitary sphere rotations. -/
theorem centerOp_comp_unitarySphere {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    centerOp n (f.comp ⟨unitarySphere U, unitarySphere_continuous U⟩) =
      (centerOp n f).comp ⟨unitarySphere U, unitarySphere_continuous U⟩ := by
  ext ξ
  simp only [centerOp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  have himg := integral_map (unitarySphere_continuous U).aemeasurable
    f.continuous.aestronglyMeasurable (μ := complexSphereMeasure n)
  rw [map_unitarySphere_complexSphereMeasure U] at himg
  rw [← himg]

/-- The weakly unitarily invariant norm `Φ'_p(A) = ‖f_A‖_{L^p(S^{2n-1})}` induced by
`L^p(S^{2n-1})`. -/
def phiPrime (n : ℕ) (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  lpSphereNorm n p (rayleighFn n A)

/-- Definitional expansion of `phiPrime`. -/
theorem phiPrime_def (n : ℕ) (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n p A = (∫ ξ, ‖rayleighFn n A ξ‖ ^ p ∂(complexSphereMeasure n)) ^ (1 / p) :=
  rfl

/-- Bridge `phiPrime n p A = lpSphereNorm n p (rayleighFn n A)`. -/
theorem phiPrime_eq_lpSphereNorm (n : ℕ) (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n p A = lpSphereNorm n p (rayleighFn n A) :=
  rfl

/-- Nonnegativity of `phiPrime`. -/
theorem phiPrime_nonneg (n : ℕ) (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ phiPrime n p A :=
  lpSphereNorm_nonneg n p (rayleighFn n A)

/-- Value of `phiPrime` at `0`. -/
@[simp]
theorem phiPrime_zero (n : ℕ) {p : ℝ} (hp : 0 < p) : phiPrime n p 0 = 0 := by
  rw [phiPrime_eq_lpSphereNorm, rayleighFn_zero, lpSphereNorm_zero n hp]

/-- Power identity `(phiPrime n p A) ^ p = ∫ |⟨ξ, Aξ⟩|^p dσ` for `0 < p`. -/
theorem phiPrime_rpow_eq (n : ℕ) {p : ℝ} (hp : 0 < p) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n p A ^ p = ∫ ξ, ‖rayleighFn n A ξ‖ ^ p ∂(complexSphereMeasure n) :=
  lpSphereNorm_rpow_eq n hp (rayleighFn n A)

/-- Natural-power identity `(phiPrime n k A) ^ k = ∫ |⟨ξ, Aξ⟩|^k dσ` for `0 < k`. -/
theorem phiPrime_pow_nat_eq (n : ℕ) {k : ℕ} (hk : 0 < k) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n (k : ℝ) A ^ k = ∫ ξ, ‖rayleighFn n A ξ‖ ^ k ∂(complexSphereMeasure n) :=
  lpSphereNorm_pow_nat_eq n hk (rayleighFn n A)

/-- Scalar homogeneity `Φ'_p(c • A) = ‖c‖ * Φ'_p(A)` for `0 < p`. -/
theorem phiPrime_smul (n : ℕ) {p : ℝ} (hp : 0 < p) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n p (c • A) = ‖c‖ * phiPrime n p A := by
  rw [phiPrime_eq_lpSphereNorm, rayleighFn_smul, lpSphereNorm_smul n hp]
  rfl

/-- Triangle inequality for `Φ'_p` when `1 ≤ p`. -/
theorem phiPrime_add_le (n : ℕ) {p : ℝ} (hp : 1 ≤ p) (A B : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n p (A + B) ≤ phiPrime n p A + phiPrime n p B := by
  rw [phiPrime_eq_lpSphereNorm, rayleighFn_add]
  exact lpSphereNorm_add_le n hp (rayleighFn n A) (rayleighFn n B)

/-- Weak unitary invariance `Φ'_p(U A Uᴴ) = Φ'_p(A)`. -/
theorem phiPrime_conj_unitary {n : ℕ} (p : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n p ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      phiPrime n p A := by
  have heq : rayleighFn n
      ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      (rayleighFn n A).comp
        ⟨unitarySphere (star U), unitarySphere_continuous (star U)⟩ := by
    ext ξ
    exact rayleighFn_unitary_conj U A ξ
  rw [phiPrime_eq_lpSphereNorm, heq, lpSphereNorm_comp_unitarySphere p (star U) (rayleighFn n A)]
  rfl

/-- Adjoint invariance `Φ'_p(Aᴴ) = Φ'_p(A)`. -/
@[simp]
theorem phiPrime_conjTranspose (n : ℕ) (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n p Aᴴ = phiPrime n p A := by
  rw [phiPrime_def, phiPrime_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [rayleighFn_conjTranspose, norm_star]

/-- Definiteness `Φ'_p(A) = 0 ↔ A = 0` for `0 < p`. -/
theorem phiPrime_eq_zero_iff {n : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Matrix (Fin n) (Fin n) ℂ} :
    phiPrime n p A = 0 ↔ A = 0 := by
  rw [phiPrime_eq_lpSphereNorm, lpSphereNorm_eq_zero_iff hp, rayleighFn_eq_zero_iff]

/-- Positive semidefinite simplification for `phiPrime`: for `0 ≤ A` (`A.PosSemidef`),
`(phiPrime n p A) ^ p = ∫ (Re ⟨ξ, Aξ⟩)^p dσ`. -/
theorem phiPrime_rpow_of_posSemidef (n : ℕ) {p : ℝ} (hp : 0 < p)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    phiPrime n p A ^ p =
      ∫ ξ, (RCLike.re (rayleighFn n A ξ)) ^ p ∂(complexSphereMeasure n) := by
  rw [phiPrime_rpow_eq n hp A]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hpos : LinearMap.IsPositive A.toEuclideanLin := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  have hconj : starRingEnd ℂ ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ =
      ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ := by
    rw [inner_conj_symm]
    exact hpos.isSymmetric ξ.val ξ.val
  have him : (⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have hreal : rayleighFn n A ξ = (RCLike.re (rayleighFn n A ξ) : ℂ) :=
    Complex.ext rfl (by simp [rayleighFn_apply, him])
  have hnn : 0 ≤ RCLike.re (rayleighFn n A ξ) := by
    rw [rayleighFn_apply, ← inner_conj_symm, RCLike.conj_re]
    exact hpos.re_inner_nonneg_left ξ.val
  have hnorm : ‖rayleighFn n A ξ‖ = RCLike.re (rayleighFn n A ξ) := by
    conv_lhs => rw [hreal]
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hnorm]

end Papers.arxiv_2106_03810

end
