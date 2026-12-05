/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13024.BerryCurvature
public import Papers.arxiv_2110_13024.Defs
public import Papers.arxiv_2110_13024.DegreeAndWeyl
public import Papers.arxiv_2110_13024.DiracWeylPolariton
public import Papers.arxiv_2110_13024.FredholmIndex
public import Papers.arxiv_2110_13024.HermiteLadder
public import Papers.arxiv_2110_13024.ShallowWaterAndErrata
public import Papers.arxiv_2110_13024.SpectralFlow
public import Papers.arxiv_2110_13024.SpinAndBerry
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct

/-!
# Case-1 Source Discrepancy Disproofs for `arXiv:2110.13024v1`

Standard-Lean-axioms disproofs (`propext`, `Classical.choice`, `Quot.sound`) of the remaining 14
verified Case-1 typographical and algebraic discrepancies in Pierre Delplace, *Berry-Chern
monopoles and spectral flows* (`Berry-Chern_monopoles.tex`, `arXiv:2110.13024v1`, CC BY 4.0),
complementing `ShallowWaterAndErrata.lean`, together with the positive verification of the
single-term Berry 2-form sum (`eq:formule_Berry`, L992).
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric MvPolynomial SchwartzMap Set
open scoped ComplexConjugate EuclideanSpace InnerProductSpace Matrix.Norms.Operator Real

namespace Papers.arxiv_2110_13024

/-! ### Shared helpers -/

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' : ℂ) x :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf).congr_deriv (by simp)

private lemma hasFDerivAt_proj_real {f : ℝ → ℝ} {f' : ℝ} (j : Fin 2) (x : Fin 2 → ℝ)
    (hf : HasDerivAt f f' (x j)) : HasFDerivAt (fun y : Fin 2 → ℝ ↦ f (y j))
      (f' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) x :=
  (hf.hasFDerivAt.comp x (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt).congr_fderiv (by ext v; simp [mul_comm])

private lemma southSpinor2D_fderiv (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1)) x ∧
    fderiv ℝ (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1)) x (Pi.single 0 1) =
      ![((-Real.sin (x 0 / 2) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (x 1 : ℂ)),
        ((Real.cos (x 0 / 2) / 2 : ℝ) : ℂ)] ∧
    fderiv ℝ (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1)) x (Pi.single 1 1) =
      ![-Complex.I * (Real.cos (x 0 / 2) : ℂ) * Complex.exp (-Complex.I * (x 1 : ℂ)), 0] := by
  let P (j : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j
  have ofR {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (x 0)) : HasFDerivAt
      (fun y : Fin 2 → ℝ ↦ (f (y 0) : ℂ)) ((f' : ℂ) • (Complex.ofRealCLM.comp (P 0))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_proj_real 0 x hf)).congr_fderiv
      (by ext v; simp [P])
  have he : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Complex.exp (-Complex.I * (y 1 : ℂ)))
      ((-Complex.I * Complex.exp (-Complex.I * (x 1 : ℂ))) • (Complex.ofRealCLM.comp (P 1)))
      x := by simpa [P, smul_smul, mul_comm] using
    ((Complex.ofRealCLM.hasFDerivAt.comp x (P 1).hasFDerivAt).const_smul (-Complex.I)).cexp
  have hl := (hasDerivAt_id (x 0)).div_const 2
  have h0 := ((ofR ((Real.hasDerivAt_cos (x 0 / 2)).comp (x 0) hl)).fun_mul he
    ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ spinHalfSouthSpinor_zero (y 0) (y 1))
  have h1 := (ofR ((Real.hasDerivAt_sin (x 0 / 2)).comp (x 0) hl)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ spinHalfSouthSpinor_one (y 0) (y 1))
  have hpi := (hasFDerivAt_pi (φ := fun i (y : Fin 2 → ℝ) ↦ spinHalfSouthSpinor (y 0) (y 1) i)
    (φ' := fun i ↦ fderiv ℝ (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1) i) x)
    (x := x)).2 (Fin.forall_fin_two.2 ⟨h0.differentiableAt.hasFDerivAt,
      h1.differentiableAt.hasFDerivAt⟩)
  refine ⟨hpi.differentiableAt, ?_, ?_⟩
  · rw [hpi.fderiv]; refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    · simp only [P, ContinuousLinearMap.pi_apply, h0.fderiv, h1.fderiv, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]; norm_num; ring
  · rw [hpi.fderiv]; refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [P, ContinuousLinearMap.pi_apply, h0.fderiv, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]; norm_num; ring
    · simp only [P, ContinuousLinearMap.pi_apply, h1.fderiv, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]; norm_num

private lemma conj_exp_neg_I_mul_self (t : ℝ) : (starRingEnd ℂ)
    (Complex.exp (-Complex.I * (t : ℂ))) * Complex.exp (-Complex.I * (t : ℂ)) = 1 := by
  rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
    show -(-Complex.I) * (t : ℂ) + -Complex.I * (t : ℂ) = 0 by ring, Complex.exp_zero]

private lemma berryConnCoeff_south (x : Fin 2 → ℝ) :
    berryConnCoeff (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1)) 0 x = 0 ∧
    berryConnCoeff (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1)) 1 x =
      Real.cos (x 0 / 2) ^ 2 := by
  have hs := southSpinor2D_fderiv x
  simp only [berryConnCoeff_def, hs.2.1, hs.2.2, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Pi.star_apply, spinHalfSouthSpinor_zero, spinHalfSouthSpinor_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, map_mul, Complex.conj_ofReal, mul_zero, add_zero]
  refine ⟨?_, ?_⟩
  · rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) from fun _ _ _ _ ↦ by ring,
      conj_exp_neg_I_mul_self, mul_one, show (Real.cos (x 0 / 2) : ℂ) *
        ((-Real.sin (x 0 / 2) / 2 : ℝ) : ℂ) + (Real.sin (x 0 / 2) : ℂ) *
        ((Real.cos (x 0 / 2) / 2 : ℝ) : ℂ) = 0 by push_cast; ring, mul_zero, Complex.zero_re]
  · rw [show ∀ a b c d : ℂ, Complex.I * (a * b * (-Complex.I * c * d)) = -(Complex.I * Complex.I)
        * (a * c) * (b * d) from fun _ _ _ _ ↦ by ring, Complex.I_mul_I, conj_exp_neg_I_mul_self,
      neg_neg, one_mul, mul_one, ← sq, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma berryCurvCoeff_south (x : Fin 2 → ℝ) :
    berryCurvCoeff (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1)) 0 1 x =
      -Real.sin (x 0) / 2 := by
  rw [berryCurvCoeff_def, show berryConnCoeff (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1))
    0 = fun _ ↦ 0 from funext fun y ↦ (berryConnCoeff_south y).1, show berryConnCoeff
    (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1)) 1 = fun y ↦ Real.cos (y 0 / 2) ^ 2 from
    funext fun y ↦ (berryConnCoeff_south y).2]
  have hfd := hasFDerivAt_proj_real 0 x (by simpa [pow_one] using
    ((Real.hasDerivAt_cos (x 0 / 2)).comp (x 0) ((hasDerivAt_id (x 0)).div_const 2)).fun_pow 2)
  rw [fderiv_const_apply, zero_apply, sub_zero, hfd.fderiv, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    ← show 2 * (x 0 / 2) = x 0 by ring, Real.sin_two_mul]; ring

private lemma eq_zero_of_deriv_eq_mul_schwartz {β : ℝ} (hβ : 0 < β) {φ : 𝓢(ℝ, ℂ)}
    (hderiv : ∀ y : ℝ, deriv φ y = (β : ℂ) * (y : ℂ) * φ y) : φ = 0 := by
  have hg (y : ℝ) : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (-(β : ℂ) * (t : ℂ) ^ 2 / 2) * φ t) 0 y :=
    ((((by simpa [pow_one, mul_one] using (hasDerivAt_ofReal_comp (hasDerivAt_id' y)).fun_pow 2 :
        HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (y : ℂ)) y).const_mul (-(β : ℂ))).div_const 2
      ).cexp.mul (φ.hasDerivAt y)).congr_deriv (by rw [hderiv y]; ring)
  have hconst (y : ℝ) : Complex.exp (-(β : ℂ) * (y : ℂ) ^ 2 / 2) * φ y = φ 0 := by
    simpa using
      is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) y 0
  have hφ0 : φ 0 = 0 := by
    by_contra hne; let C := SchwartzMap.seminorm ℂ 0 0 φ
    let y := Real.sqrt (2 * ((C + 1) / ‖φ 0‖) / β + 2 / β)
    have hsol := congrArg (‖Complex.exp ((β : ℂ) * (y : ℂ) ^ 2 / 2) * ·‖) (hconst y)
    rw [← mul_assoc, ← Complex.exp_add, show (β : ℂ) * (y : ℂ) ^ 2 / 2 + -(β : ℂ) * (y : ℂ) ^ 2
        / 2 = 0 by ring, Complex.exp_zero, one_mul, norm_mul, show (β : ℂ) * (y : ℂ) ^ 2 / 2 =
        ((β * y ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal] at hsol
    have hpos := norm_pos_iff.mpr hne
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (β * y ^ 2 / 2)) hpos.le
    rw [← hsol, show β * y ^ 2 / 2 = (C + 1) / ‖φ 0‖ + 1 by
      dsimp only [y]; rw [Real.sq_sqrt (by positivity)]; field_simp [hβ.ne'],
      add_mul, add_mul, div_mul_cancel₀ _ hpos.ne'] at hm
    linarith [SchwartzMap.norm_le_seminorm ℂ φ y]
  ext y; exact (mul_eq_zero.mp (hconst y |>.trans hφ0)).resolve_left (Complex.exp_ne_zero _)

private lemma hermiteSchwartzC_zero_ne_zero (x : ℝ) : hermiteSchwartzC 0 x ≠ 0 := by
  rw [hermiteSchwartzC_apply, TauCeti.hermiteFunction_zero]; exact Complex.ofReal_ne_zero.mpr
    (div_ne_zero (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne')

private lemma dilatedHermiteSchwartzC_zero_ne_zero {ℓ : ℝ} (hℓ : ℓ ≠ 0) (x : ℝ) :
    dilatedHermiteSchwartzC ℓ hℓ 0 x ≠ 0 := by
  rw [dilatedHermiteSchwartzC_apply, TauCeti.hermiteFunction_zero]; exact mul_ne_zero (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hℓ)).ne'))
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (Real.exp_pos _).ne'
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'))

private lemma deriv_hermiteSchwartzC_zero (x : ℝ) :
    deriv (hermiteSchwartzC 0) x = -(x : ℂ) * hermiteSchwartzC 0 x := by
  have h := congrArg (· x) annihilOp_hermiteSchwartzC_zero
  rw [annihilOp_apply, zero_apply, mul_eq_zero] at h; linear_combination h.resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))

/-! ### 1–3. Section 2.3.4: Berry Curvature, North Gauge, and Transition Sign -/

/-- **Erratum (`eq:practical_Berry`, L661)**: replacing `|ψ_n⟩` on the right with a repeated
`|ψ_m⟩` yields `0` at `(π/2, 0)` for `H = TauCeti.pauli ∘ unitSphereVec`, whereas `F_{01} = -1/2`.
-/
theorem erratum_L661_practical_berry_rhs_typo :
    let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun x ↦ TauCeti.pauli (unitSphereVec (x 0) (x 1))
    let ψ : Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℂ :=
      ![fun x ↦ spinHalfSouthSpinor (x 0) (x 1),
        fun x ↦ spinHalfMinusSouthSpinor (x 0) (x 1)]
    let E : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun _ ↦ 1, fun _ ↦ -1]
    let x₀ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let l661Rhs : ℝ :=
      (Complex.I * ∑ m ∈ Finset.univ.erase (0 : Fin 2),
        (dotProduct (star (ψ 0 x₀)) (fderiv ℝ H x₀ (Pi.single 0 1) *ᵥ ψ m x₀) *
          dotProduct (star (ψ m x₀)) (fderiv ℝ H x₀ (Pi.single 1 1) *ᵥ ψ m x₀) -
         dotProduct (star (ψ 0 x₀)) (fderiv ℝ H x₀ (Pi.single 1 1) *ᵥ ψ m x₀) *
          dotProduct (star (ψ m x₀)) (fderiv ℝ H x₀ (Pi.single 0 1) *ᵥ ψ m x₀)) /
          ((E 0 x₀ - E m x₀ : ℝ) : ℂ) ^ 2).re
    berryCurvCoeff (ψ 0) 0 1 x₀ = -1 / 2 ∧ l661Rhs = 0 ∧
      l661Rhs ≠ berryCurvCoeff (ψ 0) 0 1 x₀ := by
  intro H ψ E x₀ l661Rhs
  have hcurv : berryCurvCoeff (ψ 0) 0 1 x₀ = -1 / 2 := by
    simp only [ψ, Matrix.cons_val_zero]; rw [berryCurvCoeff_south]; simp [x₀]
  have hs0 := hasFDerivAt_proj_real 0 x₀ (Real.hasDerivAt_sin (x₀ 0))
  have hH_fd := (((hs0.fun_mul (hasFDerivAt_proj_real 1 x₀ (Real.hasDerivAt_cos (x₀ 1)))).smul_const
      (TauCeti.pauli ![1, 0, 0])).fun_add ((hs0.fun_mul (hasFDerivAt_proj_real 1 x₀
        (Real.hasDerivAt_sin (x₀ 1)))).smul_const (TauCeti.pauli ![0, 1, 0]))).fun_add
    ((hasFDerivAt_proj_real 0 x₀ (Real.hasDerivAt_cos (x₀ 0))).smul_const
      (TauCeti.pauli ![0, 0, 1]))
  rw [← show H = fun y : Fin 2 → ℝ ↦ (Real.sin (y 0) * Real.cos (y 1)) • TauCeti.pauli ![1, 0, 0]
      + (Real.sin (y 0) * Real.sin (y 1)) • TauCeti.pauli ![0, 1, 0] +
      (Real.cos (y 0)) • TauCeti.pauli ![0, 0, 1] from funext fun y ↦ by
    dsimp only [H]; rw [show unitSphereVec (y 0) (y 1) =
      (Real.sin (y 0) * Real.cos (y 1)) • ![1, 0, 0] + (Real.sin (y 0) * Real.sin (y 1)) •
      ![0, 1, 0] + (Real.cos (y 0)) • ![0, 0, 1] by ext i; fin_cases i <;> simp]
    simp only [map_add, map_smul]] at hH_fd
  have hz (j : Fin 2) :
      dotProduct (star (ψ 1 x₀)) (fderiv ℝ H x₀ (Pi.single j 1) *ᵥ ψ 1 x₀) = 0 := by
    have hj : (fderiv ℝ H x₀) (Pi.single j 1) =
        ![TauCeti.pauli ![0, 0, -1], TauCeti.pauli ![0, 1, 0]] j :=
      (DFunLike.congr_fun hH_fd.fderiv (Pi.single j 1)).trans
        (by fin_cases j <;> simp [x₀, TauCeti.pauli_apply])
    rw [hj, show ψ 1 x₀ = ![(Real.sin (Real.pi / 4) : ℂ), -(Real.cos (Real.pi / 4) : ℂ)] from
      funext (Fin.forall_fin_two.2 ⟨by simp [ψ, x₀, spinHalfMinusSouthSpinor_zero,
        show Real.pi / 2 / 2 = Real.pi / 4 by ring], by simp [ψ, x₀, spinHalfMinusSouthSpinor_one,
          show Real.pi / 2 / 2 = Real.pi / 4 by ring]⟩),
      show (Real.sin (Real.pi / 4) : ℂ) = (Real.cos (Real.pi / 4) : ℂ) by
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four]]
    fin_cases j <;> simp [TauCeti.pauli_apply, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  have hrhs : l661Rhs = 0 := by dsimp only [l661Rhs]; rw [show (Finset.univ.erase (0 : Fin 2)) = {1}
    from by decide, Finset.sum_singleton, hz 0, hz 1]; simp
  exact ⟨hcurv, hrhs, by rw [hcurv, hrhs]; norm_num⟩

/-- **Erratum (L692)**: constant gauge `χ = π` leaves `A_1 = cos²(θ/2) ≠ -sin²(θ/2)` and keeps
the north pole multivalued, whereas `spinHalfNorthSpinor` (`χ = φ`) gives `A_N = -sin²(θ/2)`. -/
theorem erratum_L692_north_gauge_chi_pi (θ φ : ℝ) :
    let ψS : (Fin 2 → ℝ) → Fin 2 → ℂ := fun x ↦ spinHalfSouthSpinor (x 0) (x 1)
    let ψPi : (Fin 2 → ℝ) → Fin 2 → ℂ :=
      fun x ↦ Complex.exp (Complex.I * (Real.pi : ℂ)) • spinHalfSouthSpinor (x 0) (x 1)
    let ψN : (Fin 2 → ℝ) → Fin 2 → ℂ := fun x ↦ spinHalfNorthSpinor (x 0) (x 1)
    (berryConnCoeff ψPi 1 ![θ, φ] = berryConnCoeff ψS 1 ![θ, φ] ∧
      berryConnCoeff ψPi 1 ![θ, φ] = Real.cos (θ / 2) ^ 2 ∧
      berryConnCoeff ψPi 1 ![θ, φ] ≠ -Real.sin (θ / 2) ^ 2 ∧
      ψPi ![0, Real.pi] ≠ ψPi ![0, 0]) ∧
    (berryConnCoeff ψN 1 ![θ, φ] = -Real.sin (θ / 2) ^ 2 ∧
      ∀ φ' : ℝ, ψN ![0, φ'] = ψN ![0, 0]) := by
  intro ψS ψPi ψN
  have hpi : berryConnCoeff ψPi 1 ![θ, φ] = berryConnCoeff ψS 1 ![θ, φ] := by
    simpa [ψPi, ψS] using berryConnCoeff_gauge_transform (ψ := ψS) (χ := fun _ ↦ Real.pi) 1
      ![θ, φ] (southSpinor2D_fderiv ![θ, φ]).1 (differentiableAt_const Real.pi)
      (spinHalfSouthSpinor_norm_sq θ φ)
  have hcos : berryConnCoeff ψPi 1 ![θ, φ] = Real.cos (θ / 2) ^ 2 := by
    rw [hpi]; simpa [ψS] using (berryConnCoeff_south ![θ, φ]).2
  have hN_conn : berryConnCoeff ψN 1 ![θ, φ] = -Real.sin (θ / 2) ^ 2 := by
    have hχ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 ↦ ℝ) 1) ![θ, φ] := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    rw [show ψN = fun y : Fin 2 → ℝ ↦ Complex.exp (Complex.I * (y 1 : ℂ)) • ψS y from funext fun y
        ↦ spinHalfNorthSpinor_eq_exp_smul_south (y 0) (y 1),
      berryConnCoeff_gauge_transform 1 ![θ, φ] (southSpinor2D_fderiv ![θ, φ]).1
        hχ.differentiableAt (spinHalfSouthSpinor_norm_sq θ φ), hχ.fderiv,
      (berryConnCoeff_south ![θ, φ]).2]
    simp only [Matrix.cons_val_zero, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  refine ⟨⟨hpi, hcos, fun heq ↦ by rw [hcos] at heq; linarith [Real.cos_sq_add_sin_sq (θ / 2)],
    fun heq ↦ spinHalfSouthSpinor_northPole_ne ?_⟩, hN_conn, fun φ' ↦ by
      ext i; fin_cases i <;> simp [ψN]⟩
  dsimp only [ψPi] at heq; rw [show Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 by
    rw [mul_comm, Complex.exp_pi_mul_I], neg_one_smul, neg_one_smul] at heq
  exact (neg_inj.mp heq).symm

/-- **Erratum (`eq:transition_function`, L736)**: `(2π)⁻¹ ∫₀^{2π} (A_S - A_N) dφ = 1`, whereas
`-(2πi)⁻¹ ∫₀^{2π} e^{-iφ} ∂_φ(e^{iφ}) dφ = -1 ≠ 1`. -/
theorem erratum_L736_transition_sign (θ : ℝ) :
    let ψS : (Fin 2 → ℝ) → Fin 2 → ℂ := fun x ↦ spinHalfSouthSpinor (x 0) (x 1)
    let ψN : (Fin 2 → ℝ) → Fin 2 → ℂ := fun x ↦ spinHalfNorthSpinor (x 0) (x 1)
    (∀ φ : ℝ, berryConnCoeff ψS 1 ![θ, φ] - berryConnCoeff ψN 1 ![θ, φ] = 1) ∧
    (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (berryConnCoeff ψS 1 ![θ, φ] - berryConnCoeff ψN 1 ![θ, φ]) = 1 ∧
    -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (φ : ℂ)) *
            deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) φ = -1 ∧
    ((1 : ℝ) : ℂ) ≠ -1 := by
  intro ψS ψN
  have hdiff (φ : ℝ) : berryConnCoeff ψS 1 ![θ, φ] - berryConnCoeff ψN 1 ![θ, φ] = 1 := by
    rw [show berryConnCoeff ψS 1 ![θ, φ] = Real.cos (θ / 2) ^ 2 from
      (berryConnCoeff_south ![θ, φ]).2, (erratum_L692_north_gauge_chi_pi θ φ).2.1]
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hderiv (φ : ℝ) : Complex.exp (-Complex.I * (φ : ℂ)) *
      deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) φ = Complex.I := by
    rw [(((hasDerivAt_ofReal_comp (hasDerivAt_id' φ)).const_mul Complex.I).cexp).deriv,
      mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.exp_add]; simp
  refine ⟨hdiff, ?_, ?_, by norm_num⟩
  · simp only [hdiff, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity)
  · simp_rw [hderiv]; rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]; push_cast
    rw [neg_mul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])]

/-! ### 4–5. Section 2.4: Polariton Toy Model Errata -/

/-- **Erratum (L888)**: for `γ ≠ 0`, replacing `|γ|²` by `|2γ|²` fails `det (H - ω I) = 0`. -/
theorem erratum_L888_polariton_two_gamma (c kx Ω s : ℝ) (hs : s ^ 2 = 1) {γ : ℂ} (hγ : γ ≠ 0) :
    let ωTypo : ℝ :=
      (c * kx + Ω) / 2 + s * Real.sqrt (((c * kx - Ω) / 2) ^ 2 + ‖2 * γ‖ ^ 2)
    Real.sqrt (((c * kx - Ω) / 2) ^ 2 + ‖2 * γ‖ ^ 2) ≠
        Real.sqrt (((c * kx - Ω) / 2) ^ 2 + ‖γ‖ ^ 2) ∧
      (polaritonSymbol c kx Ω γ - (ωTypo : ℂ) • 1).det ≠ 0 := by
  intro ωTypo
  have hgn : 0 < ‖γ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγ)
  have h2g : ‖2 * γ‖ ^ 2 = 4 * ‖γ‖ ^ 2 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow]; norm_num
  have hreal : (c * kx - ωTypo) * (Ω - ωTypo) - ‖γ‖ ^ 2 = 3 * ‖γ‖ ^ 2 := by
    have hsq : Real.sqrt (((c * kx - Ω) / 2) ^ 2 + ‖2 * γ‖ ^ 2) ^ 2 =
        ((c * kx - Ω) / 2) ^ 2 + 4 * ‖γ‖ ^ 2 := by rw [Real.sq_sqrt (by positivity), h2g]
    rw [show (c * kx - ωTypo) * (Ω - ωTypo) - ‖γ‖ ^ 2 = s ^ 2 * Real.sqrt (((c * kx - Ω) / 2) ^ 2 +
        ‖2 * γ‖ ^ 2) ^ 2 - ((c * kx - Ω) / 2) ^ 2 - ‖γ‖ ^ 2 by dsimp only [ωTypo]; ring,
      hs, one_mul, hsq]; ring
  refine ⟨(Real.sqrt_lt_sqrt (by positivity) (by linarith)).ne', ?_⟩
  rw [polaritonSymbol_def, Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, smul_eq_mul, mul_one, mul_zero, sub_zero, star_def]
  rw [mul_comm (starRingEnd ℂ γ) γ, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, show (c * kx - ωTypo : ℂ) * (Ω - ωTypo : ℂ) - (‖γ‖ : ℂ) ^ 2 =
      ((3 * ‖γ‖ ^ 2 : ℝ) : ℂ) by exact_mod_cast hreal]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- **Erratum (L889, L894)**: for `β > 0`, `sgn = 1` hosts the flat mode `![0, φ₀]` and no
nonzero chiral mode `![φ₀, 0]`, while `sgn = -1` hosts `![φ₀, 0]` and no `![0, φ₀]`. -/
theorem erratum_L889_L894_polariton_sign_swap (c kx Ω : ℝ) {β : ℝ} (hβ : 0 < β) :
    (∃ ψ : Fin 2 → 𝓢(ℝ, ℂ), ψ ≠ 0 ∧ polaritonOp c kx Ω β 1 ψ = (Ω : ℂ) • ψ ∧ ψ 0 = 0) ∧
    (∀ (φ₀ : 𝓢(ℝ, ℂ)) (E : ℂ), polaritonOp c kx Ω β 1 ![φ₀, 0] = E • ![φ₀, 0] → φ₀ = 0) ∧
    (∃ ψ : Fin 2 → 𝓢(ℝ, ℂ),
      ψ ≠ 0 ∧ polaritonOp c kx Ω β (-1) ψ = ((c * kx : ℝ) : ℂ) • ψ ∧ ψ 1 = 0) ∧
    (∀ (φ₀ : 𝓢(ℝ, ℂ)) (E : ℂ),
      polaritonOp c kx Ω β (-1) ![0, φ₀] = E • ![0, φ₀] → φ₀ = 0) := by
  refine ⟨?_, fun φ₀ E heig ↦ eq_zero_of_deriv_eq_mul_schwartz hβ fun y ↦ ?_, ?_,
    fun φ₀ E heig ↦ eq_zero_of_deriv_eq_mul_schwartz hβ fun y ↦ ?_⟩
  · obtain ⟨hne, heig⟩ := polaritonOp_flatMode_pos c kx Ω hβ; exact ⟨_, hne, heig, rfl⟩
  · have h1 := congrArg (· y) (congrFun heig 1); simp only [polaritonOp_apply_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, zero_apply, mul_zero, Complex.ofReal_one, one_mul,
      zero_sub, Pi.smul_apply, smul_apply, smul_eq_mul] at h1
    linear_combination (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left Complex.I_ne_zero
  · obtain ⟨hne, heig⟩ := polaritonOp_chiralMode_neg c kx Ω hβ; exact ⟨_, hne, heig, rfl⟩
  · have h0 := congrArg (· y) (congrFun heig 0); simp only [polaritonOp_apply_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_apply, mul_zero, Complex.ofReal_neg,
      Complex.ofReal_one, neg_mul, one_mul, zero_sub, Pi.smul_apply, smul_apply, smul_eq_mul] at h0
    linear_combination (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left Complex.I_ne_zero

/-! ### 6. Section 3.1.2: Berry 2-Form Sum (`eq:formule_Berry`, L992) and Spin Rotation Matrix -/

/-- Exactness of `eq:formule_Berry` (`L992`): summing the single-term Kubo tensor
`T_{ij} = Re(i ∑_{p ≠ n} ⟨ψ_n| ∂_i H |ψ_p⟩ ⟨ψ_p| ∂_j H |ψ_n⟩ / (E_p - E_n)²)` against
`dλ_i ∧ dλ_j` over all ordered pairs `(i, j)` equals the antisymmetrized Berry curvature 2-form
`(1 / 2) ∑_{i, j} F_{ij} dλ_i ∧ dλ_j` with `F_{ij} = T_{ij} - T_{ji}` (no missing factor `1/2`),
evaluating to `F_{01} = -1/2` for spin `1/2` at `(θ, φ) = (π / 2, 0)`. -/
theorem formule_berry_twoForm_eq_half_antisym :
    let d : Fin 2 → (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun i ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
    (∀ T : Fin 2 → Fin 2 → ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2, T i j • (d i).wedge (d j)) =
        ((2 : ℝ)⁻¹) • ∑ i : Fin 2, ∑ j : Fin 2, (T i j - T j i) • (d i).wedge (d j)) ∧
    (let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
        fun y ↦ TauCeti.pauli (unitSphereVec (y 0) (y 1))
     let x₀ : Fin 2 → ℝ := ![Real.pi / 2, 0]
     let ψ₀ : Fin 2 → ℂ := spinHalfSouthSpinor (Real.pi / 2) 0
     let ψ₁ : Fin 2 → ℂ := spinHalfMinusSouthSpinor (Real.pi / 2) 0
     let T : Fin 2 → Fin 2 → ℝ := fun i j ↦
       (Complex.I *
         (dotProduct (star ψ₀) (fderiv ℝ H x₀ (Pi.single i 1) *ᵥ ψ₁) *
          dotProduct (star ψ₁) (fderiv ℝ H x₀ (Pi.single j 1) *ᵥ ψ₀)) /
         ((-1 - 1 : ℝ) : ℂ) ^ 2).re
     (∑ i : Fin 2, ∑ j : Fin 2, T i j • (d i).wedge (d j)) ![Pi.single 0 1, Pi.single 1 1] =
       berryCurvCoeff (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1)) 0 1 x₀ ∧
     (∑ i : Fin 2, ∑ j : Fin 2, T i j • (d i).wedge (d j)) ![Pi.single 0 1, Pi.single 1 1] =
       -1 / 2) := by
  intro d
  refine ⟨fun T ↦ ?_, ?_⟩
  · ext v
    have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv]
    simp only [d, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      Fin.sum_univ_two, smul_eq_mul, Fin.isValue, ContinuousAlternatingMap.wedge_apply_one_one]
    ring
  · intro H x₀ ψ₀ ψ₁ T
    have hs0 := hasFDerivAt_proj_real 0 x₀ (Real.hasDerivAt_sin (x₀ 0))
    have hH_fd := (((hs0.fun_mul (hasFDerivAt_proj_real 1 x₀
        (Real.hasDerivAt_cos (x₀ 1)))).smul_const
        (TauCeti.pauli ![1, 0, 0])).fun_add ((hs0.fun_mul (hasFDerivAt_proj_real 1 x₀
          (Real.hasDerivAt_sin (x₀ 1)))).smul_const (TauCeti.pauli ![0, 1, 0]))).fun_add
      ((hasFDerivAt_proj_real 0 x₀ (Real.hasDerivAt_cos (x₀ 0))).smul_const
        (TauCeti.pauli ![0, 0, 1]))
    rw [← show H = fun y : Fin 2 → ℝ ↦
        (Real.sin (y 0) * Real.cos (y 1)) • TauCeti.pauli ![1, 0, 0] +
        (Real.sin (y 0) * Real.sin (y 1)) • TauCeti.pauli ![0, 1, 0] +
        (Real.cos (y 0)) • TauCeti.pauli ![0, 0, 1] from funext fun y ↦ by
      dsimp only [H]
      rw [show unitSphereVec (y 0) (y 1) =
        (Real.sin (y 0) * Real.cos (y 1)) • ![1, 0, 0] +
        (Real.sin (y 0) * Real.sin (y 1)) • ![0, 1, 0] +
        (Real.cos (y 0)) • ![0, 0, 1] by ext i; fin_cases i <;> simp]
      simp only [map_add, map_smul]] at hH_fd
    have hH0 : fderiv ℝ H x₀ (Pi.single 0 1) = TauCeti.pauli ![0, 0, -1] :=
      (DFunLike.congr_fun hH_fd.fderiv (Pi.single 0 1)).trans (by simp [x₀, TauCeti.pauli_apply])
    have hH1 : fderiv ℝ H x₀ (Pi.single 1 1) = TauCeti.pauli ![0, 1, 0] :=
      (DFunLike.congr_fun hH_fd.fderiv (Pi.single 1 1)).trans (by simp [x₀, TauCeti.pauli_apply])
    let r : ℝ := Real.sqrt 2 / 2
    have hr : (r : ℂ) * (r : ℂ) = 1 / 2 := by
      have hrR : r * r = 1 / 2 := by
        dsimp only [r]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Complex.ofReal_mul, hrR]; norm_num
    have hψ0_eq : ψ₀ = ![(r : ℂ), (r : ℂ)] := by
      ext i; fin_cases i <;> simp [ψ₀, r, spinHalfSouthSpinor_def, Real.cos_pi_div_four,
        Real.sin_pi_div_four, show Real.pi / 2 / 2 = Real.pi / 4 by ring]
    have hψ1_eq : ψ₁ = ![(r : ℂ), -(r : ℂ)] := by
      ext i; fin_cases i <;> simp [ψ₁, r, spinHalfMinusSouthSpinor_def, Real.cos_pi_div_four,
        Real.sin_pi_div_four, show Real.pi / 2 / 2 = Real.pi / 4 by ring]
    have h01 : dotProduct (star ψ₀) (fderiv ℝ H x₀ (Pi.single 0 1) *ᵥ ψ₁) = -1 := by
      rw [hH0, hψ0_eq, hψ1_eq]
      simp [TauCeti.pauli_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.conj_ofReal]
      linear_combination -2 * hr
    have h10 : dotProduct (star ψ₁) (fderiv ℝ H x₀ (Pi.single 0 1) *ᵥ ψ₀) = -1 := by
      rw [hH0, hψ0_eq, hψ1_eq]
      simp [TauCeti.pauli_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.conj_ofReal]
      linear_combination -2 * hr
    have h01_1 : dotProduct (star ψ₀) (fderiv ℝ H x₀ (Pi.single 1 1) *ᵥ ψ₁) = Complex.I := by
      rw [hH1, hψ0_eq, hψ1_eq]
      simp [TauCeti.pauli_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.conj_ofReal]
      linear_combination 2 * Complex.I * hr
    have h10_1 : dotProduct (star ψ₁) (fderiv ℝ H x₀ (Pi.single 1 1) *ᵥ ψ₀) = -Complex.I := by
      rw [hH1, hψ0_eq, hψ1_eq]
      simp [TauCeti.pauli_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.conj_ofReal]
      linear_combination -2 * Complex.I * hr
    have hT01 : T 0 1 = -1 / 4 := by
      dsimp only [T]
      rw [h01, h10_1]
      norm_num [Complex.I_mul_I]
    have hT10 : T 1 0 = 1 / 4 := by
      dsimp only [T]
      rw [h01_1, h10]
      norm_num [Complex.I_mul_I]
    have hval : (∑ i : Fin 2, ∑ j : Fin 2, T i j • (d i).wedge (d j))
        ![Pi.single 0 1, Pi.single 1 1] = -1 / 2 := by
      simp [d, hT01, hT10]
      norm_num
    have hF01 : berryCurvCoeff (fun y : Fin 2 → ℝ ↦ spinHalfSouthSpinor (y 0) (y 1)) 0 1 x₀ =
        -1 / 2 := by
      dsimp only [x₀]; rw [berryCurvCoeff_south]; simp
    exact ⟨hval.trans hF01.symm, hval⟩

private lemma exp_I_mul_neg_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • A) *
      NormedSpace.exp ((Complex.I * (-t : ℂ)) • A) = 1 := by
  rw [show (Complex.I * (-t : ℂ)) • A = -((Complex.I * (t : ℂ)) • A) by simp [neg_smul],
    Matrix.exp_mul_exp_neg]

private lemma hasDerivAt_exp_I_conj {n : ℕ} (A Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (-s : ℂ)) • A) * Z *
        NormedSpace.exp ((Complex.I * (s : ℂ)) • A)) (NormedSpace.exp ((Complex.I * (-t : ℂ)) • A)
        * (-(Complex.I • (A * Z - Z * A))) * NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) t := by
  let B : Matrix (Fin n) (Fin n) ℂ := Complex.I • A
  have hsm (s : ℝ) : s • B = (Complex.I * (s : ℂ)) • A := by
    dsimp only [B]; rw [← Complex.coe_smul, smul_smul, mul_comm (s : ℂ) Complex.I]
  have hsm' (s : ℝ) : s • (-B) = (Complex.I * (-s : ℂ)) • A := by
    rw [smul_neg, hsm, ← neg_smul, mul_neg]
  have hR := (hasDerivAt_exp_smul_const B t).congr_deriv ((Commute.refl B).smul_left t).exp_left.eq
  refine (((hasDerivAt_exp_smul_const (-B) t).mul_const Z).fun_mul hR).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by rw [← hsm' s, ← hsm s]; rfl) |>.congr_deriv ?_
  rw [hsm' t, hsm t, show -(Complex.I • (A * Z - Z * A)) = -(B * Z - Z * B) by
    simp only [B, smul_mul_assoc, mul_smul_comm, smul_sub]]
  simp only [neg_mul, mul_neg, mul_add, add_mul, sub_eq_add_neg, mul_assoc]; abel

private lemma spinRotUEuler_deriv_theta (N : ℕ) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • spinY N) *
        ((-(Real.sin θ : ℂ)) • spinZ N + (Real.cos θ : ℂ) • spinX N) *
        NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N) = spinX N := by
  have hL := hasDerivAt_exp_I_conj (spinY N) (spinZ N) θ
  rw [show -(Complex.I • (spinY N * spinZ N - spinZ N * spinY N)) = spinX N by
    rw [spinY_mul_spinZ_sub, smul_smul, Complex.I_mul_I]; simp] at hL
  have hd := (hL.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (exp_neg_I_smul_spinY_conj_spinZ N s).symm)).unique
    (((hasDerivAt_ofReal_comp (Real.hasDerivAt_cos θ)).smul_const (spinZ N)).fun_add
      ((hasDerivAt_ofReal_comp (Real.hasDerivAt_sin θ)).smul_const (spinX N)))
  have h2 := congrArg (fun M ↦ NormedSpace.exp ((Complex.I * (θ : ℂ)) • spinY N) * M *
    NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N)) hd.symm
  rw [← mul_assoc, ← mul_assoc, exp_I_mul_neg_self, one_mul, mul_assoc (spinX N),
    exp_I_mul_neg_self, mul_one] at h2; simpa [Complex.ofReal_neg, mul_neg] using h2

/-- **Erratum (L1040–1041)**: `spinRotU` (`eq:rotation_spin`) gives `-i ≠ 1` at `(0, π/2)`,
whereas `spinRotUEuler` satisfies L1040–1041 for all `N, θ, φ`. -/
theorem erratum_L1040_spinRotU_vs_euler :
    (spinRotU 1 0 (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∧
    dotProduct
        (star ((spinRotU 1 0 (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single 0 1))
        (deriv (fun t : ℝ ↦ TauCeti.pauli (unitSphereVec t (Real.pi / 2))) 0 *ᵥ
          ((spinRotU 1 0 (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single 1 1)) =
      ((2 : ℂ) • spinY 1) 0 1 ∧
    ((2 : ℂ) • spinY 1) 0 1 = -Complex.I ∧
    ((2 : ℂ) • spinX 1) 0 1 = 1 ∧
    ((2 : ℂ) • spinY 1) 0 1 ≠ ((2 : ℂ) • spinX 1) 0 1 ∧
    ∀ (N : ℕ) (θ φ : ℝ) (m p : Fin (N + 1)),
      let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := spinRotUEuler N θ φ
      dotProduct (star (V *ᵥ Pi.single m 1))
          (deriv (fun t : ℝ ↦ spinDot N (unitSphereVec t φ)) θ *ᵥ (V *ᵥ Pi.single p 1)) =
        spinX N m p ∧
      dotProduct (star (V *ᵥ Pi.single p 1))
          (deriv (fun u : ℝ ↦ spinDot N (unitSphereVec θ u)) φ *ᵥ (V *ᵥ Pi.single m 1)) =
        (Real.sin θ : ℂ) * spinY N p m := by
  have hU1 : (spinRotU 1 0 (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [coe_spinRotU_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdp : deriv (fun t : ℝ ↦ TauCeti.pauli (unitSphereVec t (Real.pi / 2))) 0 =
      (2 : ℂ) • spinY 1 := by
    rw [show (fun t : ℝ ↦ TauCeti.pauli (unitSphereVec t (Real.pi / 2))) = fun t : ℝ ↦ (2 : ℂ) •
        ((Real.sin t : ℂ) • spinY 1 + (Real.cos t : ℂ) • spinZ 1) from funext fun t ↦ by
      rw [← two_smul_spinDot_one]; simp [spinDot_def, unitSphereVec_def]]
    exact ((((hasDerivAt_ofReal_comp (Real.hasDerivAt_sin 0)).smul_const (spinY 1)).fun_add
      ((hasDerivAt_ofReal_comp (Real.hasDerivAt_cos 0)).smul_const (spinZ 1))).const_smul
        (2 : ℂ)).deriv.trans (by simp)
  have hy01 : ((2 : ℂ) • spinY 1) 0 1 = -Complex.I := by
    simp [spinY_apply, spinPlus_apply, spinMinus_apply, spinLadderWeight_def]
    field_simp [Complex.I_ne_zero]
  have hx01 : ((2 : ℂ) • spinX 1) 0 1 = 1 := by
    simp [spinX_apply, spinPlus_apply, spinMinus_apply, spinLadderWeight_def]
  refine ⟨hU1, ?_, hy01, hx01, fun h ↦ by
    have hr := congrArg Complex.re h; rw [hy01, hx01] at hr; simp at hr, ?_⟩
  · rw [hU1, hdp, Matrix.one_mulVec, Matrix.one_mulVec, ← Pi.single_star, star_one,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul,
      Matrix.col_apply]
  intro N θ φ m p V
  have hst (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hH : H.IsHermitian) (t : ℝ) :
      star (NormedSpace.exp ((Complex.I * (-t : ℂ)) • H)) =
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
    change (NormedSpace.exp ((Complex.I * (-t : ℂ)) • H))ᴴ = _
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; congr 1; simp
  have hV_star : star V = NormedSpace.exp ((Complex.I * (θ : ℂ)) • spinY N) *
      NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) := by
    dsimp only [V]; rw [coe_spinRotUEuler, star_mul, hst _ (spinY_isHermitian N) θ,
      hst _ (spinZ_isHermitian N) φ]
  have hconj_dot (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (a b : Fin (N + 1)) : dotProduct
      (star (V *ᵥ Pi.single a 1)) (A *ᵥ (V *ᵥ Pi.single b 1)) = (star V * A * V) a b := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      show Vᴴ *ᵥ (A *ᵥ (V *ᵥ Pi.single b 1)) = (Vᴴ * A * V) *ᵥ Pi.single b 1 by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc], ← Pi.single_star, star_one,
      single_dotProduct, one_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, Matrix.star_eq_conjTranspose]
  have hderiv_theta : deriv (fun t : ℝ ↦ spinDot N (unitSphereVec t φ)) θ =
      NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) * ((Real.cos θ : ℂ) • spinX N +
        (-(Real.sin θ : ℂ)) • spinZ N) * NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) := by
    rw [show (fun t : ℝ ↦ spinDot N (unitSphereVec t φ)) = fun t : ℝ ↦
        NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) * ((Real.cos t : ℂ) • spinZ N +
          (Real.sin t : ℂ) • spinX N) * NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N) from
      funext fun t ↦ (exp_neg_I_smul_spinZ_conj N t φ).symm]
    exact (((((hasDerivAt_ofReal_comp (Real.hasDerivAt_cos θ)).smul_const (spinZ N)).fun_add
      ((hasDerivAt_ofReal_comp (Real.hasDerivAt_sin θ)).smul_const (spinX N))).const_mul
        _).mul_const _).congr_deriv (by simp [add_comm]) |>.deriv
  have hderiv_phi : deriv (fun u : ℝ ↦ spinDot N (unitSphereVec θ u)) φ =
      (Real.sin θ : ℂ) • (NormedSpace.exp ((Complex.I * (-φ : ℂ)) • spinZ N) * spinY N *
        NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N)) := by
    let Zθ := (Real.cos θ : ℂ) • spinZ N + (Real.sin θ : ℂ) • spinX N
    have hzz : spinZ N * Zθ - Zθ * spinZ N = (Real.sin θ : ℂ) • (spinZ N * spinX N -
        spinX N * spinZ N) := by
      simp only [Zθ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
    have hcom : -(Complex.I • (spinZ N * Zθ - Zθ * spinZ N)) = (Real.sin θ : ℂ) • spinY N := by
      rw [hzz, spinZ_mul_spinX_sub, smul_smul, smul_smul, ← neg_smul]; congr 1
      linear_combination -(Real.sin θ : ℂ) * Complex.I_sq
    have hd := hasDerivAt_exp_I_conj (spinZ N) Zθ φ
    rw [hcom, mul_smul_comm, smul_mul_assoc] at hd
    rw [show (fun u : ℝ ↦ spinDot N (unitSphereVec θ u)) = fun u : ℝ ↦
        NormedSpace.exp ((Complex.I * (-u : ℂ)) • spinZ N) * Zθ *
          NormedSpace.exp ((Complex.I * (u : ℂ)) • spinZ N) from
      funext fun u ↦ (exp_neg_I_smul_spinZ_conj N θ u).symm]; exact hd.deriv
  constructor
  · rw [hconj_dot, hderiv_theta, hV_star]; dsimp only [V]; rw [coe_spinRotUEuler]
    simp only [mul_assoc, ← mul_assoc (NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N)),
      exp_I_mul_neg_self, one_mul, add_comm ((Real.cos θ : ℂ) • spinX N)]
    rw [← mul_assoc _ _ (NormedSpace.exp ((Complex.I * (-θ : ℂ)) • spinY N)),
      spinRotUEuler_deriv_theta N θ]
  · rw [hconj_dot, hderiv_phi, hV_star]; dsimp only [V]
    rw [coe_spinRotUEuler, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]; congr 1
    have hc : Commute (NormedSpace.exp ((Complex.I * (θ : ℂ)) • spinY N)) (spinY N) := by
      rw [show (Complex.I * (θ : ℂ)) • spinY N = θ • (Complex.I • spinY N) by
        simp only [smul_smul, ← Complex.coe_smul, mul_comm]]
      exact ((Commute.refl (spinY N)).smul_left Complex.I |>.smul_left θ).exp_left
    simp only [mul_assoc, ← mul_assoc (NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinZ N)),
      exp_I_mul_neg_self, one_mul]
    rw [← mul_assoc _ (spinY N), hc.eq, mul_assoc, exp_I_mul_neg_self, mul_one]

/-! ### 8–11. Section 3.3: Ezawa Preimage Sign, Fredholm Prefactor, Matrix & Ansatz Indices -/

/-- **Erratum (`eq:1324`, `eq:1328`)**: under `λ₁ - i λ₂ = r e^{iθ}` (`L1321`),
`ezawaMap d` has `h_y = -2 r^d sin(d θ)`, so `θ_p = π/(2d) + 2πp/d` gives `(0, -2, 0)` and
`ezawaSphereMap d x_p ≠ eYSphere`. -/
theorem erratum_L1324_L1328_ezawa_hy_and_thetap :
    (∀ (d : ℕ) (r θ z₃ : ℝ), 0 ≤ r →
      ezawaMap d ![r * Real.cos θ, -r * Real.sin θ, z₃] 1 = -2 * r ^ d * Real.sin (d * θ)) ∧
    ezawaMap 1 ![Real.cos (Real.pi / 2), -Real.sin (Real.pi / 2), 0] 1 = -2 ∧
    ezawaMap 1 ![Real.cos (Real.pi / 2), -Real.sin (Real.pi / 2), 0] 1 < 0 ∧
    ∀ {d : ℕ}, 1 ≤ d → ∀ (p : ℕ),
      let θp : ℝ := Real.pi / (2 * (d : ℝ)) + 2 * Real.pi * (p : ℝ) / (d : ℝ)
      let xp : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        ⟨WithLp.toLp 2 ![Real.cos θp, -Real.sin θp, 0], by
          rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp [Real.cos_sq_add_sin_sq]⟩
      ezawaMap d (WithLp.ofLp xp.1) = ![0, -2, 0] ∧
      WithLp.ofLp (ezawaSphereMap d xp : EuclideanSpace ℝ (Fin 3)) = ![0, -1, 0] ∧
      ezawaSphereMap d xp ≠ eYSphere := by
  have hcexp (a : ℝ) : ((Real.cos a : ℝ) : ℂ) - Complex.I * ((-Real.sin a : ℝ) : ℂ) =
      Complex.exp ((a : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hhy (d : ℕ) (r θ z₃ : ℝ) (_ : 0 ≤ r) :
      ezawaMap d ![r * Real.cos θ, -r * Real.sin θ, z₃] 1 = -2 * r ^ d * Real.sin (d * θ) := by
    have hz : ((r * Real.cos θ : ℝ) : ℂ) - Complex.I * ((-r * Real.sin θ : ℝ) : ℂ) =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rw [← hcexp]; push_cast; ring
    simp only [ezawaMap_one, Matrix.cons_val_zero, Matrix.cons_val_one, hz, mul_pow,
      ← Complex.exp_nat_mul]
    rw [show (d : ℕ) * ((θ : ℂ) * Complex.I) = ((d * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; ring
  refine ⟨hhy, by simp, by simp, ?_⟩
  intro d hd p θp xp
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_pow (a b : ℝ) (q : ℕ) (hq : (d : ℝ) * a = b + (q : ℝ) * (2 * Real.pi)) :
      (Complex.exp ((a : ℂ) * Complex.I)) ^ d = Complex.exp ((b : ℂ) * Complex.I) := by
    have hqC : ((d : ℝ) * a : ℝ) * Complex.I = ((b + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) *
        Complex.I := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hq
    rw [← Complex.exp_nat_mul, show (d : ℕ) * ((a : ℂ) * Complex.I) = (b : ℂ) * Complex.I +
        (q : ℕ) * (2 * Real.pi * Complex.I) by push_cast at hqC ⊢; linear_combination hqC,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have h01 : ((WithLp.ofLp xp.1 0 : ℂ) - Complex.I * (WithLp.ofLp xp.1 1 : ℂ)) ^ d =
      Complex.I := by
    have hpow := hexp_pow θp (Real.pi / 2) p (by dsimp only [θp]; field_simp [hd_ne])
    rw [← hcexp θp] at hpow
    simpa [xp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using hpow
  have hez : ezawaMap d (WithLp.ofLp xp.1) = ![0, -2, 0] := by
    ext i; fin_cases i <;> dsimp
    · rw [ezawaMap_zero, h01]; simp
    · rw [ezawaMap_one, h01]; simp
    · rw [ezawaMap_two]; simp [xp]
  have hsphere : WithLp.ofLp (ezawaSphereMap d xp : EuclideanSpace ℝ (Fin 3)) = ![0, -1, 0] := by
    have hnorm : ‖WithLp.toLp 2 (ezawaMap d (WithLp.ofLp xp.1))‖ = 2 := by
      rw [hez, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
    rw [ezawaSphereMap_def, coe_normalizedSphereMap]
    change ‖WithLp.toLp 2 (ezawaMap d (WithLp.ofLp xp.1))‖⁻¹ • ezawaMap d (WithLp.ofLp xp.1) = _
    rw [hnorm, hez]; ext i; fin_cases i <;> norm_num
  refine ⟨hez, hsphere, fun h ↦ ?_⟩
  obtain ⟨_, q, hq⟩ := (ezawaSphereMap_preimage_eYSphere_iff hd xp).1 h
  have hq_pow := congrArg (· ^ d) hq
  have hp := hexp_pow (-Real.pi / (2 * (d : ℝ)) + 2 * Real.pi * (q : ℝ) / (d : ℝ))
    (-Real.pi / 2) q (by field_simp [hd_ne])
  rw [show Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I by
    rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.exp_mul_I, neg_div,
      Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    norm_num] at hp
  push_cast at hp hq_pow; rw [h01, hp] at hq_pow
  exact two_ne_zero (mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hq_pow))

/-- **Erratum (`eq:d2m`–`eq:ddag2m`, L1440, L1442)**: omits `ezawaSpinFactor` (`2 √2 ≠ √2`)
and uses the wrong length-`d` index product (`√2 ≠ √6`). -/
theorem erratum_L1440_L1442_prefactor :
    (ezawaComplexPow 2 1 2 0 (HermiteSobolev.basis 2 2) =
        ((2 * Real.sqrt 2 : ℝ) : ℂ) • hermiteLpC 0 ∧
      ∏ j ∈ Finset.Ico (1 : ℕ) (1 + 1), Real.sqrt ((2 : ℝ) + 2 * 1 * ((j : ℝ) - 1)) =
        Real.sqrt 2 ∧
      ezawaSpinFactor 2 2 0 * Real.sqrt 2 = 2 * Real.sqrt 2 ∧
      (2 * Real.sqrt 2 : ℝ) ≠ Real.sqrt 2) ∧
    (ezawaComplexAdjPow 2 1 2 0 (HermiteSobolev.basis 2 0) =
        ((2 * Real.sqrt 2 : ℝ) : ℂ) • hermiteLpC 2 ∧
      ∏ j ∈ Finset.Ico (1 : ℕ) (1 + 1), Real.sqrt ((0 : ℝ) + 2 * 1 * (j : ℝ)) = Real.sqrt 2) ∧
    (ezawaComplexPow 1 2 1 0 (HermiteSobolev.basis 2 2) =
        ((Real.sqrt 2 : ℝ) : ℂ) • hermiteLpC 0 ∧
      ∏ j ∈ Finset.Ico (1 : ℕ) (2 + 1), Real.sqrt ((2 : ℝ) + 2 * (1 / 2) * ((j : ℝ) - 1)) =
        Real.sqrt 6 ∧
      Real.sqrt 2 ≠ Real.sqrt 6) := by
  have hsingle_ne (N : ℕ) (i : Fin (N + 1)) : singleSpinor i (hermiteSchwartzC 0) ≠ 0 := by
    intro h0; have heq := ezawaComplexPow_eq_toLp_ezawaDiffOp_pow N 0 0 i (by omega) 0
    rw [pow_zero, one_apply_eq_self, h0, Pi.zero_apply, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),
      map_zero, ezawaComplexPow_basis] at heq
    have hdp := congrArg (fun v ↦ ⟪hermiteLpC 0, v⟫_ℂ) heq
    rw [inner_zero_right, inner_smul_right, inner_hermiteLpC] at hdp; simp only [Nat.cast_zero,
      mul_zero, Finset.range_zero, Finset.prod_empty, Real.sqrt_one, mul_one, Nat.sub_self,
      ↓reduceIte] at hdp
    exact (ezawaSpinFactor_pos (N := N) (k := 0) (i := i) (by omega)).ne'
      (Complex.ofReal_eq_zero.mp hdp)
  have hsf2 : ezawaSpinFactor 2 2 0 = 2 := by
    have hstep : (ezawaDiffOp 2 0 ^ 2) (singleSpinor 0 (hermiteSchwartzC 0)) =
        ((spinLadderWeight 2 0 * spinLadderWeight 2 1 : ℝ) : ℂ) •
          singleSpinor 2 (hermiteSchwartzC 0) := by
      rw [pow_two, mul_apply_eq_comp, ezawaDiffOp_singleSpinor (N := 2) 0 (by decide), map_smul,
        show (⟨↑(0 : Fin 3) + 1, _⟩ : Fin 3) = 1 from rfl, pow_zero, one_apply_eq_self,
        ezawaDiffOp_singleSpinor (N := 2) 1 (by decide), smul_smul, pow_zero, one_apply_eq_self,
        Complex.ofReal_mul]; rfl
    rw [ezawaDiffOp_pow_singleSpinor 2 0 2 0 le_rfl (hermiteSchwartzC 0)] at hstep
    rw [Complex.ofReal_inj.mp (smul_left_injective ℂ (hsingle_ne 2 2) hstep),
      spinLadderWeight_def, spinLadderWeight_def]; norm_num [Real.mul_self_sqrt]
  have hsf1 : ezawaSpinFactor 1 1 0 = 1 := by
    have hstep : (ezawaDiffOp 1 0 ^ 1) (singleSpinor 0 (hermiteSchwartzC 0)) =
        (spinLadderWeight 1 0 : ℂ) • singleSpinor 1 (hermiteSchwartzC 0) := by
      rw [pow_one, ezawaDiffOp_singleSpinor (N := 1) 0 (by decide), pow_zero, one_apply_eq_self]
      rfl
    rw [ezawaDiffOp_pow_singleSpinor 1 0 1 0 le_rfl (hermiteSchwartzC 0)] at hstep
    rw [Complex.ofReal_inj.mp (smul_left_injective ℂ (hsingle_ne 1 1) hstep), spinLadderWeight_def]
    norm_num
  have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨⟨?_, by simp, by rw [hsf2], fun h ↦ hs2ne (by linarith)⟩, ⟨?_, by simp⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [ezawaComplexPow_basis 2 1 2 0 2, hsf2]; norm_num [Finset.prod_range_succ]
  · rw [ezawaComplexAdjPow_basis 2 1 2 0 0, hsf2]; norm_num [Finset.prod_range_succ]
  · rw [ezawaComplexPow_basis 1 2 1 0 2, hsf1]; norm_num [Finset.prod_range_succ]
  · rw [Finset.prod_Ico_succ_top (by norm_num), Finset.prod_Ico_succ_top (by norm_num)]
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_one, Nat.cast_ofNat]
    rw [one_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  · intro h; have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- **Erratum (`eq:matrix`, L1576)**: `γ_{-S} = 0` identically, whereas the `(N - 1, N)` entry
of `ezawaSectorMat` equals `ezawaCoupling N d (N * d + n) (N - 1)` (`= 1 ≠ 0` at `1, 1, 0`). -/
theorem erratum_L1576_matrix_gamma_index :
    (∀ N d n : ℕ, let S : ℝ := spinVal N; let mNeg : ℝ := -S
      Real.sqrt (S * (S + 1) - mNeg * (mNeg - 1)) *
        ∏ j ∈ Finset.range d, Real.sqrt ((S + mNeg) * d + n - j) = 0) ∧
    (∀ (N d n : ℕ) (hN : 1 ≤ N) (lam : ℝ),
      ezawaSectorMat N d N (N * d + n) le_rfl (Nat.le_add_right _ _) lam
          ⟨N - 1, by omega⟩ ⟨N, by omega⟩ =
        (ezawaCoupling N d (N * d + n) (N - 1) : ℂ) ∧
      ezawaSectorMat N d N (N * d + n) le_rfl (Nat.le_add_right _ _) lam
          ⟨N, by omega⟩ ⟨N - 1, by omega⟩ =
        (ezawaCoupling N d (N * d + n) (N - 1) : ℂ)) ∧
    ezawaCoupling 1 1 1 0 = 1 ∧ (1 : ℂ) ≠ 0 := by
  refine ⟨fun N d n ↦ ?_, fun N d n hN lam ↦ ?_, ?_, by norm_num⟩
  · dsimp only; rw [show spinVal N * (spinVal N + 1) - (-spinVal N) * (-spinVal N - 1) = 0 by
      ring, Real.sqrt_zero, zero_mul]
  · have h1 : (⟨N - 1, by omega⟩ : Fin (N + 1)) ≠ ⟨N, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    constructor <;> simp [ezawaSectorMat_apply, h1, h1.symm, Nat.sub_add_cancel hN]
  · rw [ezawaCoupling_def, spinLadderWeight_def, Finset.prod_range_one]; norm_num

/-- **Erratum (L1667, L1685, L1694)**: the `d` unpaired `E = S λ` eigenstates `Pi.single 0 |r⟩`
(`r : Fin d`) have `N = 2S` zero components (NOT `2S - 1`). -/
theorem erratum_L1667_L1685_L1694_anzatz_index :
    (∀ {N d : ℕ}, 1 ≤ d → ∀ (r : Fin d) (lam : ℝ),
      (∀ i : Fin (N + 1),
          (Pi.single (0 : Fin (N + 1)) (hermiteSchwartzC r.1) : Fin (N + 1) → 𝓢(ℝ, ℂ)) i = 0 ↔
            i ≠ 0) ∧
        (Finset.univ.erase (0 : Fin (N + 1))).card = N ∧
        (Pi.single (0 : Fin (N + 1)) (hermiteSchwartzC r.1) : Fin (N + 1) → 𝓢(ℝ, ℂ)) ≠ 0 ∧
        ezawaOp N d lam (Pi.single 0 (hermiteSchwartzC r.1)) =
          ((spinVal N * lam : ℝ) : ℂ) • Pi.single 0 (hermiteSchwartzC r.1)) ∧
    (∀ {N : ℕ}, 1 ≤ N → (Finset.univ.erase (0 : Fin (N + 1))).card ≠ N - 1) ∧
    (∀ (N d : ℕ), Function.Injective fun r : Fin d ↦
      (Pi.single (0 : Fin (N + 1)) (hermiteSchwartzC r.1) : Fin (N + 1) → 𝓢(ℝ, ℂ))) ∧
    (∀ lam : ℝ,
      (Pi.single (0 : Fin 2) (hermiteSchwartzC 0) : Fin 2 → 𝓢(ℝ, ℂ)) ≠
          Pi.single 0 (hermiteSchwartzC 1) ∧
        ezawaOp 1 2 lam (Pi.single 0 (hermiteSchwartzC 0)) =
          ((spinVal 1 * lam : ℝ) : ℂ) • Pi.single 0 (hermiteSchwartzC 0) ∧
        ezawaOp 1 2 lam (Pi.single 0 (hermiteSchwartzC 1)) =
          ((spinVal 1 * lam : ℝ) : ℂ) • Pi.single 0 (hermiteSchwartzC 1)) := by
  have hinj (N d : ℕ) : Function.Injective fun r : Fin d ↦
      (Pi.single (0 : Fin (N + 1)) (hermiteSchwartzC r.1) : Fin (N + 1) → 𝓢(ℝ, ℂ)) := by
    intro r₁ r₂ h; dsimp only at h; by_contra hne
    have hip := inner_fockSpinBasis (N := N) r₁.1 r₂.1 0 0; rw [h, inner_fockSpinBasis] at hip
    simp only [↓reduceIte, Prod.mk.injEq, show r₁.1 ≠ r₂.1 from fun he ↦ hne (Fin.ext he),
      false_and] at hip; exact one_ne_zero hip
  refine ⟨fun {N d} _ r lam ↦ ?_, fun {N} hN ↦ ?_, hinj, fun lam ↦ ?_⟩
  · have hum := ezawaOp_unpairedMode N d r lam; rw [hum.1] at hum
    refine ⟨fun i ↦ ?_,
      by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega,
      hum.2.1, hum.2.2⟩
    by_cases hi : i = 0
    · subst hi; simp [hermiteSchwartzC_ne_zero r.1]
    · simp [hi]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  · have h0 := ezawaOp_unpairedMode 1 2 0 lam; have h1 := ezawaOp_unpairedMode 1 2 1 lam
    rw [h0.1] at h0; rw [h1.1] at h1
    exact ⟨fun heq ↦ absurd (@hinj 1 2 0 1 heq) (by decide), h0.2.2, h1.2.2⟩

/-! ### 12–14. Appendices A & B: Weyl Transform, McCoy Induction Term, and Differential Forms -/

/-- **Erratum (`eq:Weyl_transform`, L1827)**: writing `σ((x+x')/2, p)` with free `p` instead of
`ξ` collapses `σ(x, p) = p` to multiplication by `p`, disagreeing with `weylPolyOp (X 1)`. -/
theorem erratum_L1827_weyl_transform_xi :
    (∀ (p x : ℝ) (u : 𝓢(ℝ, ℂ)),
      TauCeti.weylQuantizeValue
        (fun _ : ℝ × ℝ ↦ (p : ℂ) • ContinuousLinearMap.id ℂ ℂ) u x = (p : ℂ) * u x) ∧
    TauCeti.weylQuantizeValue
        (fun _ : ℝ × ℝ ↦ ((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
        (hermiteSchwartzC 0) 1 = 0 ∧
    Analysis.Microlocal.weylPolyOp (X 1) (hermiteSchwartzC 0) 1 ≠ 0 ∧
    TauCeti.weylQuantizeValue
        (fun _ : ℝ × ℝ ↦ ((1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
        (hermiteSchwartzC 0) 0 ≠ 0 ∧
    Analysis.Microlocal.weylPolyOp (X 1) (hermiteSchwartzC 0) 0 = 0 := by
  have hconst (p x : ℝ) (u : 𝓢(ℝ, ℂ)) : TauCeti.weylQuantizeValue
      (fun _ : ℝ × ℝ ↦ (p : ℂ) • ContinuousLinearMap.id ℂ ℂ) u x = (p : ℂ) * u x := by
    rw [TauCeti.weylQuantizeValue_const]; simp
  refine ⟨hconst, by simpa using hconst 0 1 (hermiteSchwartzC 0), ?_, ?_, ?_⟩
  · rw [Analysis.Microlocal.weylPolyOp_X_one, Analysis.Microlocal.momOp_apply,
      deriv_hermiteSchwartzC_zero 1]
    simp only [neg_mul, mul_neg, neg_ne_zero, one_mul, Complex.ofReal_one]
    exact mul_ne_zero Complex.I_ne_zero (hermiteSchwartzC_zero_ne_zero 1)
  · rw [hconst]; simp only [Complex.ofReal_one, one_mul]; exact hermiteSchwartzC_zero_ne_zero 0
  · rw [Analysis.Microlocal.weylPolyOp_X_one, Analysis.Microlocal.momOp_apply,
      deriv_hermiteSchwartzC_zero 0]; simp

/-- **Erratum (`eq:induction`, L1909)**: omitting `i ε / 2` in the `(1, 1)` term leaves
`I / 2 - 1 ≠ 0` at `ε = α = β = 1, m = 2`, failing `moyalStar 1 L L = L²`. -/
theorem erratum_L1909_mccoy_induction_term :
    let L : MvPolynomial (Fin 2) ℂ := (1 : ℂ) • X 0 + (1 : ℂ) • X 1
    ((Complex.I * 1 / 2) * ((2 : ℂ) - 1) * 1 * 1 - 1 * ((2 : ℂ) - 1) * 1) =
        Complex.I / 2 - 1 ∧
      (Complex.I / 2 - 1 : ℂ) ≠ 0 ∧
      L ^ 1 * L + ((Complex.I * 1 / 2) * (1 : ℂ) * 1 * 1) • L ^ 0 -
          ((1 : ℂ) * (1 : ℂ) * 1) • L ^ 0 ≠
        Analysis.Microlocal.moyalStar 1 (L ^ 1) L := by
  intro L; have hne : (Complex.I / 2 - 1 : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  refine ⟨by ring, hne, fun heq ↦ hne ?_⟩
  rw [(moyalStar_linear_pow_right_step 1 1 1 1).2, show (1 + 1 : ℕ) = 2 from rfl] at heq
  simpa [L] using congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℂ))) heq

/-- **Erratum (L1953, L1958, L2014, L2022)**: four differential-form typos in Appendix B:
wrong `(-1)^{n+1}` sign (L1953), `y dz ∧ dy` (L1958), `h_z dh_y ∧ dh_x` (L2014), and missing
`1/2` in the unrestricted sum over `(α, β)` (L2022). -/
theorem erratum_L1953_L1958_L2014_L2022_forms :
    let dx3 : Fin 3 → (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun i ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
    let dx2 : Fin 2 → (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun i ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
    let ex : Fin 3 → ℝ := ![1, 0, 0]
    let ey : Fin 3 → ℝ := ![0, 1, 0]
    let ez : Fin 3 → ℝ := ![0, 0, 1]
    ((-1 : ℝ) ^ (2 + 1) = -1 ∧ (-1 : ℝ) ^ (2 + 1) ≠ (-1 : ℝ) ^ (1 - 1) ∧
      (((-1 : ℝ) ^ (2 + 1) / (4 * Real.pi)) •
        ((1 : ℝ) • (dx3 1).wedge (dx3 2) + (0 : ℝ) • (dx3 0).wedge (dx3 2) +
          (0 : ℝ) • (dx3 0).wedge (dx3 1))) ![ey, ez] = -(4 * Real.pi)⁻¹ ∧
      -(4 * Real.pi)⁻¹ ≠ (4 * Real.pi)⁻¹ * (ex ⬝ᵥ (ey ⨯₃ ez))) ∧
    (((4 * Real.pi)⁻¹ • ((0 : ℝ) • (dx3 1).wedge (dx3 2) + (1 : ℝ) • (dx3 2).wedge (dx3 1) +
        (0 : ℝ) • (dx3 0).wedge (dx3 1))) ![ez, ex] = 0 ∧
      (4 * Real.pi)⁻¹ * (ey ⬝ᵥ (ez ⨯₃ ex)) = (4 * Real.pi)⁻¹ ∧
      (0 : ℝ) ≠ (4 * Real.pi)⁻¹ ∧
      ((4 * Real.pi)⁻¹ • ((0 : ℝ) • (dx3 1).wedge (dx3 2) + (1 : ℝ) • (dx3 2).wedge (dx3 1) +
        (0 : ℝ) • (dx3 0).wedge (dx3 1))) ![ez, ey] = (4 * Real.pi)⁻¹ ∧
      (4 * Real.pi)⁻¹ * (ey ⬝ᵥ (ez ⨯₃ ey)) = 0) ∧
    (((4 * Real.pi)⁻¹ • ((0 : ℝ) • (dx3 1).wedge (dx3 2) + (0 : ℝ) • (dx3 2).wedge (dx3 0) +
        (1 : ℝ) • (dx3 1).wedge (dx3 0))) ![ex, ey] = -(4 * Real.pi)⁻¹ ∧
      (4 * Real.pi)⁻¹ * (ez ⬝ᵥ (ex ⨯₃ ey)) = (4 * Real.pi)⁻¹ ∧
      -(4 * Real.pi)⁻¹ ≠ (4 * Real.pi)⁻¹) ∧
    ((let f : Fin 2 → Fin 2 → ℝ := fun α β ↦ (4 * Real.pi)⁻¹ * (ez ⬝ᵥ (![ex, ey] α ⨯₃ ![ex, ey] β))
      (∑ α : Fin 2, ∑ β : Fin 2, f α β • (dx2 α).wedge (dx2 β))
          ![Pi.single 0 1, Pi.single 1 1] = 2 * (4 * Real.pi)⁻¹ ∧
      (∑ α : Fin 2, ∑ β : Fin 2, f α β • (dx2 α).wedge (dx2 β))
          ![Pi.single 0 1, Pi.single 1 1] *
          TauCeti.integralTopForm stdSphereOrientation TauCeti.sphereAreaForm.1 = 2 ∧
      (2 : ℝ) ≠ (TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation
        (ezawaSphereMap 1) eXSphere : ℝ))) := by
  intro dx3 dx2 ex ey ez
  have hpi : (4 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h1 : (∑ α : Fin 2, ∑ β : Fin 2,
        ((4 * Real.pi)⁻¹ * (ez ⬝ᵥ (![ex, ey] α ⨯₃ ![ex, ey] β))) • (dx2 α).wedge (dx2 β))
      ![Pi.single 0 1, Pi.single 1 1] = 2 * (4 * Real.pi)⁻¹ := by
    simp [dx2, ex, ey, ez, cross_apply, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  refine ⟨⟨by norm_num, by norm_num, by simp [dx3, ey, ez]; ring, fun h ↦ hpi ?_⟩,
    ⟨by simp [dx3, ez, ex], ?_, hpi.symm, by simp [dx3, ey, ez], ?_⟩,
    ⟨by simp [dx3, ex, ey], ?_, fun h ↦ hpi (by linarith)⟩, ⟨h1, ?_, ?_⟩⟩
  · have hdp : ex ⬝ᵥ (ey ⨯₃ ez) = 1 := by
      simp [ex, ey, ez, cross_apply, dotProduct, Fin.sum_univ_three]
    rw [hdp, mul_one] at h; linarith
  · simp [ex, ey, ez, cross_apply, dotProduct, Fin.sum_univ_three]
  · simp [ey, ez, cross_apply, dotProduct, Fin.sum_univ_three]
  · simp [ex, ey, ez, cross_apply, dotProduct, Fin.sum_univ_three]
  · rw [h1, stdSphereOrientation_def, Geometry.Manifold.integralTopForm_sphereAreaForm]
    field_simp [Real.pi_ne_zero]
  · rw [ezawaSphereMap_degree_eXSphere le_rfl]; norm_num

/-! ### 15. Appendix C: Shallow-Water Operator, Parameters, and Kelvin/Yanai Typo Modes -/

private lemma spinMatrixOp_mid_zero (f : 𝓢(ℝ, ℂ)) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) : spinMatrixOp M T ![0, f, 0] 0 = M 0 1 • T f := by
  rw [spinMatrixOp_apply, Fin.sum_univ_three]; simp

private lemma shallowWater_conj_mid {c Ω R : ℝ} (hc : 0 < c) (hΩ : 0 < Ω) (hR : 0 < R)
    (f : 𝓢(ℝ, ℂ)) :
    (spinMatrixOp shallowWaterU (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∘L shallowWaterOp c Ω R 0 ∘L
        spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) ![0, f, 0] 0 =
      -(2 * (Ω : ℂ)) • (Complex.I * (Real.sqrt (c / (2 * Ω * R)) : ℂ)) •
        scaledCreateOp (Real.sqrt (c * R / (2 * Ω))) f := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [shallowWaterOp_conj_shallowWaterU 0 hc hΩ hR]
  simp only [smul_apply, add_apply, sub_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    spinMatrixOp_mid_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    spinPlus_apply, spinMinus_apply, Fin.val_zero, Fin.val_one, Nat.zero_add, ↓reduceIte,
    show ¬((1 : ℕ) + 1 = 0) by omega, spinLadderWeight_def, Nat.cast_zero, zero_smul, smul_zero,
    mul_zero, zero_sub, sub_zero, add_zero, Nat.cast_ofNat]
  rw [show ((0 : ℝ) + 1) * 2 = 2 by norm_num, show c / (2 * Ω) / R = c / (2 * Ω * R) by ring,
    show R * (c / (2 * Ω)) = c * R / (2 * Ω) by ring, smul_neg]
  simp only [smul_smul]; rw [← neg_smul]; congr 1; push_cast; field_simp [hs2]

/-- **Erratum (Appendix C, L2070, L2077, L2090, L2129, L2137)**:
(1) L2070 `(0, 1)` entry lacks `(i / √2)`; (2) L2077 prints `L / R` instead of `√(L / R)`;
(3) L2090 omits `1 / √2`; (4–5) L2129/L2137 antisymmetric `δu = -δh` states are not eigenstates.
-/
theorem erratum_AppendixC_shallowWater :
    (∀ {c Ω R : ℝ}, 0 < c → 0 < Ω → 0 < R →
      let U := spinMatrixOp shallowWaterU (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      let Us := spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      let ψ : Fin 3 → 𝓢(ℝ, ℂ) := ![0, hermiteSchwartzC 1, 0]
      (U ∘L shallowWaterOp c Ω R 0 ∘L Us) ψ 0 0 =
        (Complex.I / (Real.sqrt 2 : ℂ)) * (c : ℂ) * deriv (hermiteSchwartzC 1) 0 ∧
      (U ∘L shallowWaterOp c Ω R 0 ∘L Us) ψ 0 0 ≠ -(c : ℂ) * deriv (hermiteSchwartzC 1) 0 ∧
      (U ∘L shallowWaterOp c Ω R 0 ∘L Us) ψ 0 0 ≠
        Complex.I * (c : ℂ) * deriv (hermiteSchwartzC 1) 0) ∧
    (let c : ℝ := 2; let Ω : ℝ := 1; let R : ℝ := 4; let L : ℝ := c / (2 * Ω)
      L = 1 ∧ L / R = 1 / 4 ∧ Real.sqrt (L / R) = 1 / 2 ∧ L / R ≠ Real.sqrt (L / R)) ∧
    (∀ {c Ω R : ℝ}, 0 < c → 0 < Ω → 0 < R →
      let ℓ : ℝ := Real.sqrt (R * (c / (2 * Ω)))
      let α : ℝ := Real.sqrt (c / (2 * Ω) / R)
      let U := spinMatrixOp shallowWaterU (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      let Us := spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      let Htypo : (Fin 3 → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin 3 → 𝓢(ℝ, ℂ)) :=
        (2 * Ω : ℂ) •
          (-(Complex.I * (α : ℂ)) • spinMatrixOp (spinPlus 2) (scaledCreateOp ℓ) +
            (Complex.I * (α : ℂ)) • spinMatrixOp (spinMinus 2) (scaledAnnihilOp ℓ))
      let ψ : Fin 3 → 𝓢(ℝ, ℂ) := ![0, hermiteSchwartzC 0, 0]
      (U ∘L shallowWaterOp c Ω R 0 ∘L Us) ψ 0 1 ≠ Htypo ψ 0 1) ∧
    (let ℓ : ℝ := Real.sqrt (1 * (1 / (2 * 1)))
      let hℓ : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      let ψK_typo : Fin 3 → 𝓢(ℝ, ℂ) :=
        fun i ↦ ![(1 : ℂ), 0, -1] i • dilatedHermiteSchwartzC ℓ hℓ 0
      ∀ ω : ℂ, shallowWaterOp 1 1 1 1 ψK_typo ≠ ω • ψK_typo) ∧
    (let ℓ : ℝ := Real.sqrt (1 * (1 / (2 * 1)))
      let hℓ : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      let φ₀ := dilatedHermiteSchwartzC ℓ hℓ 0
      let yφ₀ := Analysis.Microlocal.posOp φ₀
      ∀ ψ₁ ω : ℂ, shallowWaterOp 1 1 1 1 ![yφ₀, ψ₁ • φ₀, -yφ₀] ≠
        ω • ![yφ₀, ψ₁ • φ₀, -yφ₀]) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hd1 : deriv (hermiteSchwartzC 1) 0 ≠ 0 := fun hz ↦ by
    have ha := congrArg (· 0) (annihilOp_hermiteSchwartzC 1)
    simp only [annihilOp_apply, smul_apply, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      Nat.sub_self, smul_eq_mul, one_mul, Complex.ofReal_zero, zero_mul, zero_add, hz, mul_zero]
      at ha
    exact hermiteSchwartzC_zero_ne_zero 0 ha.symm
  have hℓ2_std : ((Real.sqrt (1 * (1 / (2 * 1))) : ℝ)⁻¹ : ℂ) ^ 2 = 2 := by
    exact_mod_cast show (Real.sqrt (1 * (1 / (2 * 1))))⁻¹ ^ 2 = 2 by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c Ω R hc hΩ hR U Us ψ
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hval : (U ∘L shallowWaterOp c Ω R 0 ∘L Us) ψ 0 0 =
        (Complex.I / (Real.sqrt 2 : ℂ)) * (c : ℂ) * deriv (hermiteSchwartzC 1) 0 := by
      have hprod : 2 * (Ω : ℂ) * (Real.sqrt (c / (2 * Ω * R)) : ℂ) *
          (Real.sqrt (c * R / (2 * Ω)) : ℂ) = (c : ℂ) := by
        exact_mod_cast (by rw [mul_assoc (2 * Ω), ← Real.sqrt_mul (by positivity), show
          c / (2 * Ω * R) * (c * R / (2 * Ω)) = (c / (2 * Ω)) ^ 2 by field_simp [hR.ne', hΩ.ne'],
          Real.sqrt_sq (by positivity)]; field_simp [hΩ.ne'] :
          2 * Ω * Real.sqrt (c / (2 * Ω * R)) * Real.sqrt (c * R / (2 * Ω)) = c)
      rw [congrArg (· 0) (shallowWater_conj_mid hc hΩ hR (hermiteSchwartzC 1))]
      simp only [smul_apply, smul_eq_mul, scaledCreateOp_apply,
        show hermiteSchwartzC 1 0 = 0 by
          rw [hermiteSchwartzC_apply, TauCeti.hermiteFunction_one_eq]; simp,
        mul_zero, zero_sub]
      rw [← hprod]; ring
    rw [hval]; refine ⟨rfl, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have h0 := (mul_eq_zero.mp (show (Complex.I / (Real.sqrt 2 : ℂ) + 1) * ((c : ℂ) *
        deriv (hermiteSchwartzC 1) 0) = 0 by linear_combination heq)).resolve_right
        (mul_ne_zero hcC hd1)
      have hsq := congrArg (· ^ 2) (add_eq_zero_iff_eq_neg.mp h0)
      rw [div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    · have h0 : (Real.sqrt 2 : ℂ)⁻¹ - 1 = 0 := by
        have h1 : Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ - 1) = 0 := by
          have hmul : (Complex.I * (Real.sqrt 2 : ℂ)⁻¹ - Complex.I) *
              ((c : ℂ) * deriv (hermiteSchwartzC 1) 0) = 0 := by
            rw [div_eq_mul_inv] at heq; linear_combination heq
          have h2 := (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hcC hd1)
          linear_combination h2
        exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
      have hsq := congrArg (· ^ 2) (sub_eq_zero.mp h0)
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), one_pow] at hsq
      norm_num at hsq
  · norm_num [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · intro c Ω R hc hΩ hR ℓ α U Us Htypo ψ heq
    have hsc_ne : scaledCreateOp ℓ (hermiteSchwartzC 0) 1 ≠ 0 := by
      have hℓpos : 0 < ℓ := Real.sqrt_pos.mpr (by positivity)
      rw [scaledCreateOp_apply, deriv_hermiteSchwartzC_zero 1]; push_cast
      rw [show (Real.sqrt 2 : ℂ)⁻¹ * ((ℓ⁻¹ : ℂ) * (1 * hermiteSchwartzC 0 1) -
          (ℓ : ℂ) * (-1 * hermiteSchwartzC 0 1)) =
        (Real.sqrt 2 : ℂ)⁻¹ * ((ℓ⁻¹ : ℂ) + (ℓ : ℂ)) * hermiteSchwartzC 0 1 by ring]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hs2) (by
        exact_mod_cast (add_pos (inv_pos.mpr hℓpos) hℓpos).ne')) (hermiteSchwartzC_zero_ne_zero 1)
    rw [congrArg (· 1) (shallowWater_conj_mid hc hΩ hR (hermiteSchwartzC 0))] at heq
    simp only [smul_apply, add_apply, Pi.smul_apply, Pi.add_apply, Htypo, spinMatrixOp_mid_zero,
      ψ, spinPlus_apply, spinMinus_apply, Fin.val_zero, Fin.val_one, Nat.zero_add, ↓reduceIte,
      show ¬((1 : ℕ) + 1 = 0) by omega, spinLadderWeight_def, Nat.cast_zero, sub_zero,
      Nat.cast_ofNat, zero_smul, zero_apply, smul_eq_mul] at heq
    rw [show ((0 : ℝ) + 1) * 2 = 2 by norm_num, show c / (2 * Ω * R) = c / (2 * Ω) / R by ring,
      show c * R / (2 * Ω) = R * (c / (2 * Ω)) by ring] at heq
    have hne : (2 * (Ω : ℂ) * Complex.I * (Real.sqrt (c / (2 * Ω) / R) : ℂ) *
        scaledCreateOp ℓ (hermiteSchwartzC 0) 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr hΩ.ne')) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')) hsc_ne
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 1 := by
      rw [sub_eq_zero.mp ((mul_eq_zero.mp (show _ * ((Real.sqrt 2 : ℂ) - 1) = 0 by
        dsimp only [ℓ, α] at heq ⊢; linear_combination heq)).resolve_left hne), one_pow]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  · intro ℓ hℓ ψK_typo ω heig
    have h1 := congrArg (· 1) (congrFun heig 1)
    simp only [ψK_typo, shallowWaterOp_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_smul, zero_smul, neg_smul, zero_apply, mul_zero, Pi.smul_apply,
      smul_apply, smul_eq_mul, Complex.ofReal_one, div_one] at h1
    have hd_neg : deriv (⇑(-dilatedHermiteSchwartzC ℓ hℓ 0)) 1 =
        (ℓ⁻¹ : ℂ) ^ 2 * dilatedHermiteSchwartzC ℓ hℓ 0 1 := by
      have hneg : HasDerivAt (⇑(-dilatedHermiteSchwartzC ℓ hℓ 0))
          (-deriv (⇑(dilatedHermiteSchwartzC ℓ hℓ 0)) 1) 1 :=
        ((dilatedHermiteSchwartzC ℓ hℓ 0).hasDerivAt 1).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [hneg.deriv, deriv_dilatedHermiteSchwartzC_zero ℓ hℓ 1]
      dsimp only [ℓ]; push_cast; ring
    rw [hd_neg] at h1
    dsimp only [ℓ] at h1; rw [hℓ2_std] at h1
    exact dilatedHermiteSchwartzC_zero_ne_zero hℓ 1 ((mul_eq_zero.mp
      (show (4 * Complex.I) * dilatedHermiteSchwartzC ℓ hℓ 0 1 = 0 by
        linear_combination h1)).resolve_left (by norm_num [Complex.I_ne_zero]))
  · intro ℓ hℓ φ₀ yφ₀ ψ₁ ω heig
    have hφ1 : φ₀ 1 ≠ 0 := dilatedHermiteSchwartzC_zero_ne_zero hℓ 1
    have hd_yφ : deriv yφ₀ 1 = -φ₀ 1 := by
      rw [show (yφ₀ : ℝ → ℂ) = (fun t : ℝ ↦ (t : ℂ)) * ⇑φ₀ from funext fun z ↦ by simp [yφ₀],
        ((hasDerivAt_ofReal_comp (hasDerivAt_id' 1)).mul (φ₀.hasDerivAt 1)).deriv,
        deriv_dilatedHermiteSchwartzC_zero ℓ hℓ 1]; dsimp only [ℓ]; push_cast; rw [hℓ2_std]; ring
    have hd_smul : deriv (ψ₁ • φ₀) 1 = -(2 : ℂ) * ψ₁ * φ₀ 1 := by
      rw [show (⇑(ψ₁ • φ₀) : ℝ → ℂ) = fun z ↦ ψ₁ * φ₀ z from funext fun z ↦ by simp [smul_eq_mul],
        ((φ₀.hasDerivAt 1).const_mul ψ₁).deriv, deriv_dilatedHermiteSchwartzC_zero ℓ hℓ 1]
      dsimp only [ℓ]; push_cast; rw [hℓ2_std]; ring
    have hc0 := congrArg (· 1) (congrFun heig 0); have hc2 := congrArg (· 1) (congrFun heig 2)
    have hc1 := congrArg (· 1) (congrFun heig 1)
    simp only [shallowWaterOp_apply_zero, shallowWaterOp_apply_two, shallowWaterOp_apply_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, smul_apply, neg_apply,
      Complex.ofReal_one, div_one, one_mul, Pi.smul_apply, smul_eq_mul,
      show yφ₀ 1 = φ₀ 1 by simp [yφ₀], hd_smul] at hc0 hc2 hc1
    have hψ1 : ψ₁ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (show (-4 * Complex.I * ψ₁) * φ₀ 1 = 0
      by linear_combination hc0 + hc2)).resolve_right hφ1)).resolve_left
      (by norm_num [Complex.I_ne_zero])
    have hd_neg_yφ : deriv (⇑(-yφ₀)) 1 = φ₀ 1 := by
      have hneg : HasDerivAt (⇑(-yφ₀)) (-deriv yφ₀ 1) 1 :=
        (yφ₀.hasDerivAt 1).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [hneg.deriv, hd_yφ, neg_neg]
    rw [hψ1, zero_mul, hd_neg_yφ] at hc1
    exact hφ1 ((mul_eq_zero.mp (show (3 * Complex.I) * φ₀ 1 = 0 by
      linear_combination hc1)).resolve_left (by norm_num [Complex.I_ne_zero]))

end Papers.arxiv_2110_13024

end
