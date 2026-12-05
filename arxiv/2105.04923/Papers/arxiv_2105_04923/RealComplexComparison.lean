module

/- Source paper attribution (adapted work):
   Adapted from: Lyle Muller, Ján Mináč, Tung T. Nguyen, "An algebraic approach to the Kuramoto
   model", arXiv:2105.04923 (2021-05-11; Phys. Rev. E 104, L022201, Aug. 2021),
   https://arxiv.org/abs/2105.04923, DOI: 10.1103/PhysRevE.104.L022201. Copyright © 2021
   Lyle Muller, Ján Mináč, Tung T. Nguyen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/;
   https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors or publisher is implied.
-/

public import Papers.arxiv_2105_04923.ComplexReformulation
public import Papers.arxiv_2105_04923.OrderParameter

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Real–Complex Kuramoto Comparison, Non-Equivalence Disproofs, and Sharp Repair

Formalizes the exact comparison between the real Kuramoto ODE (`IsRealKuramotoSol`) and the
complex-valued Kuramoto reformulation (`IsComplexKuramotoSol`) in
`ko1.tex` (Abstract line 84, line 127, lines 185--191, line 216):

1. **Total-phase conservation on symmetric matrices**:
   `hasDerivAt_sum_of_isRealKuramotoSolOn_symm`, `sum_eq_of_isRealKuramotoSol_symm`.
2. **Sharp repair for real/complex coincidence**:
   `isRealKuramotoSolOn_re_of_im_eq`, `isRealKuramotoSol_re_of_im_eq`.
3. **Coupling-mismatch disproof on $K_2$ (`ko1.tex:127`)**:
   `not_isRealKuramotoSolOn_re_k2ComplexKuramotoWitness_of_couplingGamma`,
   `not_isRealKuramotoSol_re_k2ComplexKuramotoWitness_of_couplingGamma`.
4. **Structural non-equivalence disproof on $K_3$ for every coupling constant (`ko1.tex:84,127`)**:
   `k3ComplexKuramotoState`, `k3ComplexKuramotoWitness`, `k3ComplexKuramotoWitness_zero`,
   `exp_k3ComplexKuramotoWitness`, `isComplexKuramotoSol_k3Witness`,
   `re_k3ComplexKuramotoWitness_eq_analyticalPhases`, `re_k3ComplexKuramotoWitness_mem_Ioc`,
   `eq_k3ComplexKuramotoWitness_of_isComplexKuramotoSolOn`,
   `eq_k3ComplexKuramotoWitness_of_isComplexKuramotoSol`,
   `not_isRealKuramotoSolOn_re_k3ComplexKuramotoWitness`,
   `not_isRealKuramotoSol_re_k3ComplexKuramotoWitness`,
   `not_isRealKuramotoSolOn_of_exp_eq_k3Witness`,
   `not_isRealKuramotoSol_of_exp_eq_k3Witness`, `k3NonEquivalence_witness`.
5. **Counterphase equilibrium vs. finite-time zero-crossing escape on $K_{200}$ (`ko1.tex:216`)**:
   `isRealKuramotoSol_const_of_mem_zero_pi`, `k200Counterphase_real_vs_complex_contrast`.
-/

@[expose] public section

namespace Papers.arxiv_2105_04923

open scoped BigOperators Matrix
open Filter Topology

private lemma sum_symm_mul_sin_sub_eq_zero {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (f : V → ℝ) :
    (∑ i : V, ∑ j : V, A i j * Real.sin (f j - f i)) = 0 := by
  have hskew :
      (∑ i : V, ∑ j : V, A i j * Real.sin (f j - f i)) =
        -(∑ i : V, ∑ j : V, A i j * Real.sin (f j - f i)) := by
    calc
      (∑ i : V, ∑ j : V, A i j * Real.sin (f j - f i))
          = ∑ j : V, ∑ i : V, A i j * Real.sin (f j - f i) := Finset.sum_comm
      _ = ∑ j : V, ∑ i : V, -(A j i * Real.sin (f i - f j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hsym : A i j = A j i := (hA.apply i j).symm
            rw [hsym, ← mul_neg, ← Real.sin_neg, neg_sub]
      _ = -(∑ j : V, ∑ i : V, A j i * Real.sin (f i - f j)) := by
            simp_rw [← Finset.sum_neg_distrib]
  linarith

/-! ### Total-phase conservation for the real Kuramoto ODE -/

section PhaseConservation

/-- For a zero-frequency real Kuramoto solution on a symmetric matrix `A`, the total phase
$\sum_i \theta_i(t)$ has zero derivative at every `t ∈ I`. -/
theorem hasDerivAt_sum_of_isRealKuramotoSolOn_symm {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {κ : ℝ} {I : Set ℝ} {θ : ℝ → V → ℝ}
    (hθ : IsRealKuramotoSolOn A 0 κ I θ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∑ i : V, θ s i) 0 t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : V, θ s i)
      (∑ i : V, ((0 : V → ℝ) i + κ * ∑ j : V, A i j * Real.sin (θ t j - θ t i))) t :=
    HasDerivAt.fun_sum fun i _ ↦ hθ t ht i
  refine hsum.congr_deriv ?_
  simp only [Pi.zero_apply, zero_add, ← Finset.mul_sum,
    sum_symm_mul_sin_sub_eq_zero hA (θ t), mul_zero]

/-- Global total-phase conservation: for a global zero-frequency real Kuramoto solution on a
symmetric matrix `A`, $\sum_i \theta_i(t) = \sum_i \theta_i(0)$ for all `t : ℝ`. -/
theorem sum_eq_of_isRealKuramotoSol_symm {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {κ : ℝ} {θ : ℝ → V → ℝ}
    (hθ : IsRealKuramotoSol A 0 κ θ) (t : ℝ) :
    ∑ i : V, θ t i = ∑ i : V, θ 0 i := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ ∑ i : V, θ u i) 0 s := fun s ↦
    hasDerivAt_sum_of_isRealKuramotoSolOn_symm hA
      ((isRealKuramotoSolOn_univ A 0 κ θ).mpr hθ) (Set.mem_univ s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

end PhaseConservation

/-! ### Sharp repair: exact sufficient condition for real/complex coincidence -/

section SharpRepair

/-- **Sharp local repair**: if `θ` solves the complex Kuramoto ODE on `s` with real matrix `A` and
real coupling `γ`, and `(θ t i).im = (θ t j).im` across every active edge `A i j ≠ 0` for all
`t ∈ s`, then `fun t i ↦ (θ t i).re` solves the zero-frequency real Kuramoto ODE on `s` with
coupling `γ`. -/
theorem isRealKuramotoSolOn_re_of_im_eq {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {γ : ℝ} {s : Set ℝ} {θ : ℝ → V → ℂ}
    (hθ : IsComplexKuramotoSolOn (A.map Complex.ofReal) (γ : ℂ) s θ)
    (him : ∀ t ∈ s, ∀ i j : V, A i j ≠ 0 → (θ t i).im = (θ t j).im) :
    IsRealKuramotoSolOn A 0 γ s (fun t i ↦ (θ t i).re) := by
  intro t ht i
  refine (hasDerivAt_re_im_of_isComplexKuramotoSolOn hθ t ht i).1.congr_deriv ?_
  simp only [Pi.zero_apply, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hAij : A i j = 0
  · simp [hAij]
  · rw [him t ht i j hAij, sub_self, Real.exp_zero, mul_one]

/-- **Sharp global repair**: if `θ` solves the complex Kuramoto ODE globally with real matrix `A`
and real coupling `γ`, and `(θ t i).im = (θ t j).im` across every active edge `A i j ≠ 0` for all
`t : ℝ`, then `fun t i ↦ (θ t i).re` solves the zero-frequency real Kuramoto ODE globally with
coupling `γ`. -/
theorem isRealKuramotoSol_re_of_im_eq {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {γ : ℝ} {θ : ℝ → V → ℂ}
    (hθ : IsComplexKuramotoSol (A.map Complex.ofReal) (γ : ℂ) θ)
    (him : ∀ t : ℝ, ∀ i j : V, A i j ≠ 0 → (θ t i).im = (θ t j).im) :
    IsRealKuramotoSol A 0 γ (fun t i ↦ (θ t i).re) := by
  rw [← isRealKuramotoSolOn_univ]
  exact isRealKuramotoSolOn_re_of_im_eq ((isComplexKuramotoSolOn_univ _ _ _).mpr hθ)
    (fun t _ ↦ him t)

end SharpRepair

/-! ### Coupling-mismatch disproof on $K_2$ -/

section K2CouplingMismatch

/-- **Local coupling-mismatch disproof on $K_2$** (`ko1.tex:127`): for any nonzero real coupling
`κ ≠ 0`, `γ = couplingGamma κ = 2 * κ / π`, and any set `s : Set ℝ` containing `0`, the real part
of `k2ComplexKuramotoWitness γ` does not solve the real Kuramoto ODE on `s` with coupling `κ`. -/
theorem not_isRealKuramotoSolOn_re_k2ComplexKuramotoWitness_of_couplingGamma
    {κ : ℝ} (hκ : κ ≠ 0) {s : Set ℝ} (h0 : (0 : ℝ) ∈ s) :
    let γ := couplingGamma κ
    ¬ IsRealKuramotoSolOn ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 0 κ s
      (fun t i ↦ (k2ComplexKuramotoWitness γ t i).re) := by
  intro γ hreal
  have h00 : (k2ComplexKuramotoWitness γ 0 0).re = -(Real.pi / 4) := by
    simp [k2ComplexKuramotoWitness_zero]
  have h01 : (k2ComplexKuramotoWitness γ 0 1).re = Real.pi / 4 := by
    simp [k2ComplexKuramotoWitness_zero]
  have hsin : Real.sin ((k2ComplexKuramotoWitness γ 0 1).re -
      (k2ComplexKuramotoWitness γ 0 0).re) = 1 := by
    rw [h01, h00, show Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsum :
      (∑ j : Fin 2, ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 0 j *
        Real.sin ((k2ComplexKuramotoWitness γ 0 j).re -
          (k2ComplexKuramotoWitness γ 0 0).re)) = 1 := by
    rw [Fin.sum_univ_two]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, ne_eq, not_true_eq_false,
      ↓reduceIte, zero_mul, zero_ne_one, not_false_eq_true, one_mul, zero_add, hsin]
  have hd_real := hreal 0 h0 0
  have hd_γ := (isRealKuramotoSol_re_k2ComplexKuramotoWitness γ).2 0 0
  rw [Pi.zero_apply, zero_add, hsum, mul_one] at hd_real hd_γ
  have hγ_eq_κ : γ = κ := hd_γ.unique hd_real
  have hpi : Real.pi = 2 := by
    dsimp only [γ] at hγ_eq_κ
    rw [couplingGamma_def, div_eq_iff Real.pi_pos.ne'] at hγ_eq_κ
    exact mul_left_cancel₀ hκ (by linarith)
  linarith [Real.pi_gt_three]

/-- **Coupling-mismatch disproof on $K_2$** (`ko1.tex:127`): for any nonzero real coupling
`κ ≠ 0` and `γ = couplingGamma κ = 2 * κ / π`, the real part of `k2ComplexKuramotoWitness γ`
solves the real Kuramoto ODE with coupling `γ`, not `κ`. -/
theorem not_isRealKuramotoSol_re_k2ComplexKuramotoWitness_of_couplingGamma
    {κ : ℝ} (hκ : κ ≠ 0) :
    let γ := couplingGamma κ
    ¬ IsRealKuramotoSol ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 0 κ
      (fun t i ↦ (k2ComplexKuramotoWitness γ t i).re) := fun hreal ↦
  not_isRealKuramotoSolOn_re_k2ComplexKuramotoWitness_of_couplingGamma hκ (Set.mem_univ 0)
    ((isRealKuramotoSolOn_univ _ _ _ _).mpr hreal)

end K2CouplingMismatch

/-! ### Structural non-equivalence disproof on $K_3$ for all couplings -/

section K3NonEquivalence

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private lemma re_ofReal_add_I_mul_ofReal (a b : ℝ) :
    ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by simp

private lemma im_ofReal_add_I_mul_ofReal (a b : ℝ) :
    ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp

private lemma sq_re_add_sq_im_polar {z : ℂ} {r φ : ℝ}
    (hz : z = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :
    z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
  have hre : z.re = r * Real.cos φ := by rw [hz]; simp [mul_comm Complex.I]
  have him : z.im = r * Real.sin φ := by rw [hz]; simp [mul_comm Complex.I]
  rw [hre, him]
  calc
    (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
        = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma polar_cross_eq {z₀ z₂ : ℂ} {r₀ φ₀ r₂ φ₂ : ℝ}
    (hz₀ : z₀ = (r₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)))
    (hz₂ : z₂ = (r₂ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ))) :
    r₀ * r₂ * Real.sin (φ₂ - φ₀) = z₀.re * z₂.im - z₀.im * z₂.re := by
  have h0re : z₀.re = r₀ * Real.cos φ₀ := by rw [hz₀]; simp [mul_comm Complex.I]
  have h0im : z₀.im = r₀ * Real.sin φ₀ := by rw [hz₀]; simp [mul_comm Complex.I]
  have h2re : z₂.re = r₂ * Real.cos φ₂ := by rw [hz₂]; simp [mul_comm Complex.I]
  have h2im : z₂.im = r₂ * Real.sin φ₂ := by rw [hz₂]; simp [mul_comm Complex.I]
  rw [Real.sin_sub, h0re, h0im, h2re, h2im]; ring

private lemma exp_neg_mul_exp_sub (a b : ℝ) :
    Real.exp (-a) * Real.exp (a - b) = Real.exp (-b) := by
  rw [← Real.exp_add]; congr 1; ring

/-- Complex Kuramoto state trajectory $\boldsymbol{x}(t) = \exp(\gamma t A_{K_3})\,\boldsymbol{x}_0$
on $K_3$ starting from $\boldsymbol{x}_0 = (1, 1, \mathrm{i})$, corresponding to initial real phases
$(0, 0, \pi/2)$. -/
noncomputable def k3ComplexKuramotoState (γ : ℝ) (t : ℝ) : Fin 3 → ℂ :=
  complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ) ![1, 1, Complex.I] t

theorem k3ComplexKuramotoState_def (γ t : ℝ) :
    k3ComplexKuramotoState γ t =
      complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
        ![1, 1, Complex.I] t := rfl

@[simp, grind =]
theorem k3ComplexKuramotoState_apply (γ t : ℝ) (i : Fin 3) :
    k3ComplexKuramotoState γ t i =
      complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
        ![1, 1, Complex.I] t i := rfl

private noncomputable def k3StateCoord (γ t : ℝ) (i : Fin 3) : ℂ :=
  let Ep := Real.exp (2 * γ * t)
  let Em := Real.exp (-γ * t)
  if i.val < 2 then
    (((2 * Ep + Em) / 3 : ℝ) : ℂ) + Complex.I * (((Ep - Em) / 3 : ℝ) : ℂ)
  else
    (((2 * Ep - 2 * Em) / 3 : ℝ) : ℂ) + Complex.I * (((Ep + 2 * Em) / 3 : ℝ) : ℂ)

private lemma k3ComplexKuramotoState_eq (γ t : ℝ) (i : Fin 3) :
    k3ComplexKuramotoState γ t i = k3StateCoord γ t i := by
  have hmean : ((3 : ℂ)⁻¹ * ∑ j : Fin 3, (![1, 1, Complex.I] : Fin 3 → ℂ) j) =
      (2 + Complex.I) / 3 := by
    rw [Fin.sum_univ_three, show (![1, 1, Complex.I] : Fin 3 → ℂ) 0 = 1 from rfl,
      show (![1, 1, Complex.I] : Fin 3 → ℂ) 1 = 1 from rfl,
      show (![1, 1, Complex.I] : Fin 3 → ℂ) 2 = Complex.I from rfl]
    ring
  rw [k3ComplexKuramotoState_apply, complexKuramotoState_eq_exp_mul]
  have hprop := exp_smul_completeGraph_adjMatrix_mulVec ((γ : ℂ) * (t : ℂ))
    (![1, 1, Complex.I] : Fin 3 → ℂ) i
  change (NormedSpace.exp (((γ : ℂ) * (t : ℂ)) • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) *ᵥ
      ![1, 1, Complex.I]) i =
    Complex.exp ((γ : ℂ) * (t : ℂ) * ((3 : ℂ) - 1)) *
        ((3 : ℂ)⁻¹ * ∑ j : Fin 3, (![1, 1, Complex.I] : Fin 3 → ℂ) j) +
      Complex.exp (-((γ : ℂ) * (t : ℂ))) *
        ((![1, 1, Complex.I] : Fin 3 → ℂ) i -
          (3 : ℂ)⁻¹ * ∑ j : Fin 3, (![1, 1, Complex.I] : Fin 3 → ℂ) j) at hprop
  have hexp1 : Complex.exp ((γ : ℂ) * (t : ℂ) * ((3 : ℂ) - 1)) =
      ((Real.exp (2 * γ * t) : ℝ) : ℂ) := by
    rw [show (γ : ℂ) * (t : ℂ) * ((3 : ℂ) - 1) = ((2 * γ * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  have hexp2 : Complex.exp (-((γ : ℂ) * (t : ℂ))) = ((Real.exp (-γ * t) : ℝ) : ℂ) := by
    rw [show -((γ : ℂ) * (t : ℂ)) = ((-γ * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  rw [hmean, hexp1, hexp2] at hprop
  rw [hprop]
  rcases fin_three_cases i with rfl | rfl | rfl <;>
  · dsimp only [k3StateCoord]; simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceLT, ↓reduceIte, not_lt_of_ge, le_refl]; push_cast; ring

private lemma k3ComplexKuramotoState_mem_slitPlane (γ t : ℝ) (i : Fin 3) :
    k3ComplexKuramotoState γ t i ∈ Complex.slitPlane := by
  have h1 : 0 < Real.exp (2 * γ * t) := Real.exp_pos _
  have h2 : 0 < Real.exp (-γ * t) := Real.exp_pos _
  rw [k3ComplexKuramotoState_eq γ t i, Complex.mem_slitPlane_iff]
  rcases fin_three_cases i with rfl | rfl | rfl
  · refine Or.inl ?_
    have hre : (k3StateCoord γ t 0).re = (2 * Real.exp (2 * γ * t) + Real.exp (-γ * t)) / 3 :=
      re_ofReal_add_I_mul_ofReal _ _
    linarith
  · refine Or.inl ?_
    have hre : (k3StateCoord γ t 1).re = (2 * Real.exp (2 * γ * t) + Real.exp (-γ * t)) / 3 :=
      re_ofReal_add_I_mul_ofReal _ _
    linarith
  · refine Or.inr ?_
    have him : (k3StateCoord γ t 2).im = (Real.exp (2 * γ * t) + 2 * Real.exp (-γ * t)) / 3 :=
      im_ofReal_add_I_mul_ofReal _ _
    linarith

/-- Global complex Kuramoto phase trajectory on $K_3$ starting at $(0, 0, \pi/2)$, obtained as
the principal-logarithm lift $\theta_i(t) = -\mathrm{i}\log x_i(t)$ of
`complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ) ![1, 1, Complex.I]`. -/
noncomputable def k3ComplexKuramotoWitness (γ : ℝ) (t : ℝ) (i : Fin 3) : ℂ :=
  -Complex.I * Complex.log
    (complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
      ![1, 1, Complex.I] t i)

theorem k3ComplexKuramotoWitness_def (γ t : ℝ) (i : Fin 3) :
    k3ComplexKuramotoWitness γ t i =
      -Complex.I * Complex.log
        (complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
          ![1, 1, Complex.I] t i) := rfl

@[simp, grind =]
theorem k3ComplexKuramotoWitness_apply (γ t : ℝ) (i : Fin 3) :
    k3ComplexKuramotoWitness γ t i =
      -Complex.I * Complex.log
        (complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
          ![1, 1, Complex.I] t i) := rfl

/-- Initial value of `k3ComplexKuramotoWitness γ` at `t = 0`: `(0, 0, π/2)`. -/
@[simp]
theorem k3ComplexKuramotoWitness_zero (γ : ℝ) :
    k3ComplexKuramotoWitness γ 0 = ![0, 0, (Real.pi / 2 : ℂ)] := by
  ext i
  rcases fin_three_cases i with rfl | rfl | rfl
  · rw [k3ComplexKuramotoWitness_apply, complexKuramotoState_zero,
      show (![1, 1, Complex.I] : Fin 3 → ℂ) 0 = 1 from rfl, Complex.log_one, mul_zero]; rfl
  · rw [k3ComplexKuramotoWitness_apply, complexKuramotoState_zero,
      show (![1, 1, Complex.I] : Fin 3 → ℂ) 1 = 1 from rfl, Complex.log_one, mul_zero]; rfl
  · rw [k3ComplexKuramotoWitness_apply, complexKuramotoState_zero,
      show (![1, 1, Complex.I] : Fin 3 → ℂ) 2 = Complex.I from rfl, Complex.log_I]
    calc
      -Complex.I * ((Real.pi : ℂ) / 2 * Complex.I)
          = -(Complex.I * Complex.I) * ((Real.pi : ℂ) / 2) := by ring
      _ = (Real.pi / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
      _ = (![0, 0, (Real.pi / 2 : ℂ)] : Fin 3 → ℂ) 2 := rfl

/-- Exponential lift identity for `k3ComplexKuramotoWitness γ` on $K_3$ for all `t : ℝ`. -/
theorem exp_k3ComplexKuramotoWitness (γ : ℝ) (t : ℝ) (i : Fin 3) :
    Complex.exp (Complex.I * k3ComplexKuramotoWitness γ t i) =
      complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
        ![1, 1, Complex.I] t i := by
  have hne : complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
      ![1, 1, Complex.I] t i ≠ 0 :=
    Complex.slitPlane_ne_zero (k3ComplexKuramotoState_mem_slitPlane γ t i)
  have hmul : Complex.I * k3ComplexKuramotoWitness γ t i =
      Complex.log (complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
        ![1, 1, Complex.I] t i) := by
    rw [k3ComplexKuramotoWitness_apply]
    calc
      Complex.I * (-Complex.I * Complex.log _)
          = -(Complex.I * Complex.I) * Complex.log _ := by ring
      _ = Complex.log _ := by rw [Complex.I_mul_I]; ring
  rw [hmul, Complex.exp_log hne]

/-- `k3ComplexKuramotoWitness γ` is a global solution to the complex Kuramoto ODE on $K_3$ for
every real coupling constant `γ : ℝ`. -/
theorem isComplexKuramotoSol_k3Witness (γ : ℝ) :
    IsComplexKuramotoSol ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
      (k3ComplexKuramotoWitness γ) := by
  have hstate_cont : Continuous
      (complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
        ![1, 1, Complex.I]) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
        ![1, 1, Complex.I] t).continuousAt
  have hcont : Continuous (k3ComplexKuramotoWitness γ) := by
    rw [continuous_pi_iff]
    intro i
    have hci : Continuous fun t : ℝ ↦
        complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
          ![1, 1, Complex.I] t i :=
      (continuous_apply i).comp hstate_cont
    have hlog : Continuous fun t : ℝ ↦
        Complex.log (complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
          ![1, 1, Complex.I] t i) :=
      ContinuousOn.comp_continuous (fun _ hz ↦ (continuousAt_clog hz).continuousWithinAt)
        hci fun t ↦ by
          rw [← k3ComplexKuramotoState_apply]
          exact k3ComplexKuramotoState_mem_slitPlane γ t i
    have hmul : Continuous fun t : ℝ ↦
        -Complex.I * Complex.log
          (complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
            ![1, 1, Complex.I] t i) :=
      continuous_const.mul hlog
    simpa only [k3ComplexKuramotoWitness_apply] using hmul
  exact isComplexKuramotoSol_of_exp_eq hcont (exp_k3ComplexKuramotoWitness γ)

/-- The real part of `k3ComplexKuramotoWitness γ` equals `analyticalPhases` globally on $K_3$. -/
theorem re_k3ComplexKuramotoWitness_eq_analyticalPhases (γ : ℝ) (t : ℝ) (i : Fin 3) :
    (k3ComplexKuramotoWitness γ t i).re =
      analyticalPhases
        (complexKuramotoState ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
          ![1, 1, Complex.I] t) i := by
  rw [k3ComplexKuramotoWitness_apply, analyticalPhases_apply]
  simp [Complex.log_im]

private lemma k3_sum_re_deriv_ne_zero {γ : ℝ} (hγ : γ ≠ 0) {t : ℝ} (ht0 : t ≠ 0) :
    ¬ HasDerivAt (fun u ↦ ∑ i : Fin 3, (k3ComplexKuramotoWitness γ u i).re) 0 t := by
  intro hd_real
  let θ := k3ComplexKuramotoWitness γ
  have hadj_map : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map Complex.ofReal =
      (⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ := by
    ext i j; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hcomplex : IsComplexKuramotoSol (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map Complex.ofReal)
      (γ : ℂ) θ := by rw [hadj_map]; exact isComplexKuramotoSol_k3Witness γ
  have h01_eq : θ t 1 = θ t 0 := by
    have hs01 : k3ComplexKuramotoState γ t 1 = k3ComplexKuramotoState γ t 0 := by
      rw [k3ComplexKuramotoState_eq γ t 1, k3ComplexKuramotoState_eq γ t 0]; rfl
    simpa [θ, k3ComplexKuramotoWitness_apply, k3ComplexKuramotoState_apply] using
      congrArg (fun z : ℂ ↦ -Complex.I * Complex.log z) hs01
  let D : ℝ := 2 * γ *
    (Real.exp ((θ t 0).im - (θ t 2).im) - Real.exp ((θ t 2).im - (θ t 0).im)) *
    Real.sin ((θ t 2).re - (θ t 0).re)
  have hsum_deriv :
      (∑ i : Fin 3, γ * ∑ j : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) i j *
        Real.exp ((θ t i).im - (θ t j).im) * Real.sin ((θ t j).re - (θ t i).re)) = D := by
    have hsin20 : Real.sin ((θ t 0).re - (θ t 2).re) = -Real.sin ((θ t 2).re - (θ t 0).re) := by
      rw [← Real.sin_neg, neg_sub]
    simp only [Fin.sum_univ_three, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, h01_eq]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero, sub_self, Real.sin_zero,
      add_zero, zero_add, Fin.isValue, Fin.reduceEq, not_false_eq_true, one_mul, hsin20]
    dsimp only [D]; ring
  have hd_complex : HasDerivAt (fun u ↦ ∑ i : Fin 3, (θ u i).re) D t := by
    rw [← hsum_deriv]
    exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_re_im_of_isComplexKuramotoSol hcomplex t i).1
  have hD0 : D = 0 := hd_complex.unique hd_real
  let x₀ := k3ComplexKuramotoState γ t 0
  let x₂ := k3ComplexKuramotoState γ t 2
  let r₀ := Real.exp (-(θ t 0).im)
  let r₂ := Real.exp (-(θ t 2).im)
  have hx0_exp : x₀ = (r₀ : ℂ) * Complex.exp (Complex.I * ((θ t 0).re : ℂ)) := by
    dsimp only [x₀]; rw [k3ComplexKuramotoState_apply, ← exp_k3ComplexKuramotoWitness γ t 0]
    exact complexExp_re_im_decomp (θ t 0)
  have hx2_exp : x₂ = (r₂ : ℂ) * Complex.exp (Complex.I * ((θ t 2).re : ℂ)) := by
    dsimp only [x₂]; rw [k3ComplexKuramotoState_apply, ← exp_k3ComplexKuramotoWitness γ t 2]
    exact complexExp_re_im_decomp (θ t 2)
  have hr0_sq : x₀.re ^ 2 + x₀.im ^ 2 = r₀ ^ 2 := sq_re_add_sq_im_polar hx0_exp
  have hr2_sq : x₂.re ^ 2 + x₂.im ^ 2 = r₂ ^ 2 := sq_re_add_sq_im_polar hx2_exp
  have hwronsk := polar_cross_eq hx0_exp hx2_exp
  have hdiff_exp :
      r₀ * r₂ * (Real.exp ((θ t 0).im - (θ t 2).im) - Real.exp ((θ t 2).im - (θ t 0).im)) =
        r₂ ^ 2 - r₀ ^ 2 := by
    calc
      r₀ * r₂ * (Real.exp ((θ t 0).im - (θ t 2).im) - Real.exp ((θ t 2).im - (θ t 0).im))
          = r₂ * (r₀ * Real.exp ((θ t 0).im - (θ t 2).im)) -
              r₀ * (r₂ * Real.exp ((θ t 2).im - (θ t 0).im)) := by ring
      _ = r₂ ^ 2 - r₀ ^ 2 := by
              rw [exp_neg_mul_exp_sub (θ t 0).im (θ t 2).im,
                exp_neg_mul_exp_sub (θ t 2).im (θ t 0).im]; ring
  let Ep := Real.exp (2 * γ * t)
  let Em := Real.exp (-γ * t)
  have hx0_re_val : x₀.re = (2 * Ep + Em) / 3 := by
    dsimp only [x₀]; rw [k3ComplexKuramotoState_eq γ t 0]; exact re_ofReal_add_I_mul_ofReal _ _
  have hx0_im_val : x₀.im = (Ep - Em) / 3 := by
    dsimp only [x₀]; rw [k3ComplexKuramotoState_eq γ t 0]; exact im_ofReal_add_I_mul_ofReal _ _
  have hx2_re_val : x₂.re = (2 * Ep - 2 * Em) / 3 := by
    dsimp only [x₂]; rw [k3ComplexKuramotoState_eq γ t 2]; exact re_ofReal_add_I_mul_ofReal _ _
  have hx2_im_val : x₂.im = (Ep + 2 * Em) / 3 := by
    dsimp only [x₂]; rw [k3ComplexKuramotoState_eq γ t 2]; exact im_ofReal_add_I_mul_ofReal _ _
  have hprod_zero : 2 * γ * (-(2 / 3) * Em * (Ep - Em)) * (Ep * Em) = 0 := by
    have hr_diff : r₂ ^ 2 - r₀ ^ 2 = -(2 / 3) * Em * (Ep - Em) := by
      rw [← hr2_sq, ← hr0_sq, hx0_re_val, hx0_im_val, hx2_re_val, hx2_im_val]; ring
    have hwr_val : x₀.re * x₂.im - x₀.im * x₂.re = Ep * Em := by
      rw [hx0_re_val, hx0_im_val, hx2_re_val, hx2_im_val]; ring
    calc
      2 * γ * (-(2 / 3) * Em * (Ep - Em)) * (Ep * Em)
          = 2 * γ * (r₂ ^ 2 - r₀ ^ 2) * (x₀.re * x₂.im - x₀.im * x₂.re) := by
            rw [hr_diff, hwr_val]
      _ = (r₀ * r₂) ^ 2 * D := by dsimp only [D]; rw [← hdiff_exp, ← hwronsk]; ring
      _ = 0 := by rw [hD0, mul_zero]
  have hEpEm_ne : Ep - Em ≠ 0 := fun hsub ↦
    mul_ne_zero hγ ht0 (by linarith [Real.exp_injective (sub_eq_zero.mp hsub)])
  rcases mul_eq_zero.mp hprod_zero with h1 | hEpEm
  · rcases mul_eq_zero.mp h1 with h2 | hdiff
    · rcases mul_eq_zero.mp h2 with htwo | hγ0
      · norm_num at htwo
      · exact hγ hγ0
    · rcases mul_eq_zero.mp hdiff with h3 | hdiff'
      · rcases mul_eq_zero.mp h3 with hconst | hEm0
        · norm_num at hconst
        · exact Real.exp_ne_zero _ hEm0
      · exact hEpEm_ne hdiff'
  · exact mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _) hEpEm

/-- **Local structural non-equivalence disproof on $K_3$**: for any nonzero `γ : ℝ`, any coupling
constant `κ' : ℝ`, and any set `s : Set ℝ` containing a nonzero time `t ≠ 0`, the real part of
`k3ComplexKuramotoWitness γ` is NOT a solution to the zero-frequency real Kuramoto ODE on `s`
with coupling `κ'`. -/
theorem not_isRealKuramotoSolOn_re_k3ComplexKuramotoWitness {γ : ℝ} (hγ : γ ≠ 0) (κ' : ℝ)
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (ht0 : t ≠ 0) :
    ¬ IsRealKuramotoSolOn ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 κ' s
      (fun u i ↦ (k3ComplexKuramotoWitness γ u i).re) := fun hreal ↦
  k3_sum_re_deriv_ne_zero hγ ht0
    (hasDerivAt_sum_of_isRealKuramotoSolOn_symm ((⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix)
      hreal ht)

/-- **Global structural non-equivalence disproof on $K_3$**: for every nonzero `γ : ℝ` and every
coupling constant `κ' : ℝ`, the real part of `k3ComplexKuramotoWitness γ` fails to satisfy the
global zero-frequency real Kuramoto ODE on $K_3$ with coupling `κ'`. -/
theorem not_isRealKuramotoSol_re_k3ComplexKuramotoWitness {γ : ℝ} (hγ : γ ≠ 0) (κ' : ℝ) :
    ¬ IsRealKuramotoSol ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 κ'
      (fun u i ↦ (k3ComplexKuramotoWitness γ u i).re) := by
  rw [← isRealKuramotoSolOn_univ]
  exact not_isRealKuramotoSolOn_re_k3ComplexKuramotoWitness hγ κ'
    (Set.mem_univ (1 : ℝ)) one_ne_zero

/-- The real part of `k3ComplexKuramotoWitness γ` remains globally within the principal phase
interval `(-π, π]`. -/
theorem re_k3ComplexKuramotoWitness_mem_Ioc (γ t : ℝ) (i : Fin 3) :
    (k3ComplexKuramotoWitness γ t i).re ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [re_k3ComplexKuramotoWitness_eq_analyticalPhases, analyticalPhases_apply]
  exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- **Local uniqueness of the $K_3$ complex Kuramoto lift**: on any preconnected set `s : Set ℝ`
containing `0`, every local complex Kuramoto solution on $K_3$ starting at `(0, 0, π / 2)` coincides
with `k3ComplexKuramotoWitness γ` at every `t ∈ s`. -/
theorem eq_k3ComplexKuramotoWitness_of_isComplexKuramotoSolOn (γ : ℝ) {s : Set ℝ}
    (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s) {θ : ℝ → Fin 3 → ℂ}
    (hθ : IsComplexKuramotoSolOn ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ) s θ)
    (hθ0 : θ 0 = ![0, 0, (Real.pi / 2 : ℂ)]) :
    ∀ t ∈ s, θ t = k3ComplexKuramotoWitness γ t := by
  have hx0 : (fun j : Fin 3 ↦ Complex.exp (Complex.I * θ 0 j)) = ![1, 1, Complex.I] := by
    ext j
    rw [hθ0]
    rcases fin_three_cases j with rfl | rfl | rfl
    · simp
    · simp
    · simp [mul_comm Complex.I, Complex.exp_mul_I]
  have hexp : ∀ t ∈ s, ∀ i : Fin 3,
      Complex.exp (Complex.I * θ t i) =
        Complex.exp (Complex.I * k3ComplexKuramotoWitness γ t i) := by
    intro t ht i
    rw [exp_k3ComplexKuramotoWitness]
    simpa [hx0] using exp_mulVec_of_isComplexKuramotoSolOn hs h0 hθ t ht i
  have hdiff_zero : ∀ i : Fin 3, ∀ t ∈ s,
      HasDerivAt (fun u ↦ θ u i - k3ComplexKuramotoWitness γ u i) 0 t := by
    intro i t ht
    have h1 := hθ t ht i
    have h2 := isComplexKuramotoSol_k3Witness γ t i
    have hderiv_eq :
        (γ : ℂ) * ∑ j : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) i j *
            (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i)) =
          (γ : ℂ) * ∑ j : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) i j *
            (Complex.sin (k3ComplexKuramotoWitness γ t j - k3ComplexKuramotoWitness γ t i) -
              Complex.I *
                Complex.cos (k3ComplexKuramotoWitness γ t j -
                  k3ComplexKuramotoWitness γ t i)) := by
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hmul : Complex.I * (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j -
        θ t i)) =
          Complex.I * (Complex.sin (k3ComplexKuramotoWitness γ t j -
            k3ComplexKuramotoWitness γ t i) -
            Complex.I * Complex.cos (k3ComplexKuramotoWitness γ t j -
              k3ComplexKuramotoWitness γ t i)) := by
        rw [euler_interaction_identity, euler_interaction_identity]
        have hinv : Complex.exp (-Complex.I * θ t i) =
            Complex.exp (-Complex.I * k3ComplexKuramotoWitness γ t i) := by
          have h1' := Complex.exp_neg (Complex.I * θ t i)
          have h2' := Complex.exp_neg (Complex.I * k3ComplexKuramotoWitness γ t i)
          rw [show -Complex.I * θ t i = -(Complex.I * θ t i) by ring,
            show -Complex.I * k3ComplexKuramotoWitness γ t i =
              -(Complex.I * k3ComplexKuramotoWitness γ t i) by ring,
            h1', h2', hexp t ht i]
        rw [hinv, hexp t ht j]
      exact mul_left_cancel₀ Complex.I_ne_zero hmul
    rw [hderiv_eq] at h1
    simpa only [sub_self] using HasDerivAt.fun_sub h1 h2
  intro t ht
  ext i
  have hnorm : ‖(θ t i - k3ComplexKuramotoWitness γ t i) -
      (θ 0 i - k3ComplexKuramotoWitness γ 0 i)‖ ≤ 0 * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hdiff_zero i u hu).hasDerivWithinAt)
      (fun _ _ ↦ norm_zero.le)
      hs.ordConnected.convex h0 ht
  have hconst : θ t i - k3ComplexKuramotoWitness γ t i =
      θ 0 i - k3ComplexKuramotoWitness γ 0 i :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (hnorm.trans_eq (zero_mul _)) (norm_nonneg _)))
  have hz0 : θ 0 i - k3ComplexKuramotoWitness γ 0 i = 0 := by
    rw [hθ0, k3ComplexKuramotoWitness_zero, sub_self]
  exact sub_eq_zero.mp (hconst.trans hz0)

/-- **Uniqueness of the $K_3$ complex Kuramoto lift**: any global complex Kuramoto solution on
$K_3$ starting at $(0, 0, \pi/2)$ coincides identically with `k3ComplexKuramotoWitness γ`. -/
theorem eq_k3ComplexKuramotoWitness_of_isComplexKuramotoSol (γ : ℝ) {θ : ℝ → Fin 3 → ℂ}
    (hθ : IsComplexKuramotoSol ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ) θ)
    (hθ0 : θ 0 = ![0, 0, (Real.pi / 2 : ℂ)]) :
    θ = k3ComplexKuramotoWitness γ := by
  ext t i
  exact congrFun (eq_k3ComplexKuramotoWitness_of_isComplexKuramotoSolOn γ isPreconnected_univ
    (Set.mem_univ 0) ((isComplexKuramotoSolOn_univ _ _ _).mpr hθ) hθ0 t (Set.mem_univ t)) i

/-- **Local phase-circle & rotating-frame structural non-equivalence on $K_3$**: for any nonzero
`γ`, any homogeneous frequency `ω`, any coupling `κ'`, any open set `s : Set ℝ` containing `0` and
some `t ≠ 0`, NO trajectory `ϕ : ℝ → Fin 3 → ℝ` whose unit phasors $e^{\mathrm{i}\phi_i(u)}$ match
the analytical complex Kuramoto phases on $K_3$ on `s` can satisfy the real Kuramoto ODE on `s`. -/
theorem not_isRealKuramotoSolOn_of_exp_eq_k3Witness {γ : ℝ} (hγ : γ ≠ 0) (ω κ' : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s) {t : ℝ} (ht : t ∈ s) (ht0 : t ≠ 0)
    {ϕ : ℝ → Fin 3 → ℝ}
    (hϕ : ∀ u ∈ s, ∀ i : Fin 3,
      Complex.exp (Complex.I * (ϕ u i : ℂ)) =
        Complex.exp (Complex.I * (analyticalPhases (k3ComplexKuramotoState γ u) i : ℂ))) :
    ¬ IsRealKuramotoSolOn ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) (fun _ ↦ ω) κ' s ϕ := by
  intro hreal
  let θ := k3ComplexKuramotoWitness γ
  have hadj_map : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map Complex.ofReal =
      (⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ := by
    ext i j; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hcomplex : IsComplexKuramotoSol (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map Complex.ofReal)
      (γ : ℂ) θ := by rw [hadj_map]; exact isComplexKuramotoSol_k3Witness γ
  have hϕ_eq_re : ∀ u ∈ s, ∀ i : Fin 3,
      Complex.exp (Complex.I * (ϕ u i : ℂ)) = Complex.exp (Complex.I * ((θ u i).re : ℂ)) := by
    intro u hu i
    have h := hϕ u hu i
    rw [k3ComplexKuramotoState_def, ← re_k3ComplexKuramotoWitness_eq_analyticalPhases γ u i] at h
    exact h
  have hd_eq : ∀ u ∈ s, ∀ i : Fin 3,
      HasDerivAt (fun v ↦ (θ v i).re)
        (ω + κ' * ∑ j : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) i j *
          Real.sin (ϕ u j - ϕ u i)) u := by
    intro u hu i
    let dϕ : ℝ := ω + κ' * ∑ j : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) i j *
      Real.sin (ϕ u j - ϕ u i)
    let dθ : ℝ := γ * ∑ j : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) i j *
      Real.exp ((θ u i).im - (θ u j).im) * Real.sin ((θ u j).re - (θ u i).re)
    have h1 : HasDerivAt (fun v ↦ Complex.exp (Complex.I * (ϕ v i : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (ϕ u i : ℂ)) * (dϕ : ℂ)) u := by
      have hre : HasDerivAt (fun v ↦ (ϕ v i : ℂ)) (dϕ : ℂ) u := (hreal u hu i).ofReal_comp
      exact (hre.const_mul Complex.I).cexp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun v ↦ Complex.exp (Complex.I * ((θ v i).re : ℂ)))
        (Complex.I * Complex.exp (Complex.I * ((θ u i).re : ℂ)) * (dθ : ℂ)) u := by
      have hre : HasDerivAt (fun v ↦ ((θ v i).re : ℂ)) (dθ : ℂ) u :=
        (hasDerivAt_re_im_of_isComplexKuramotoSol hcomplex u i).1.ofReal_comp
      exact (hre.const_mul Complex.I).cexp.congr_deriv (by ring)
    have hev : (fun v ↦ Complex.exp (Complex.I * ((θ v i).re : ℂ))) =ᶠ[nhds u]
        (fun v ↦ Complex.exp (Complex.I * (ϕ v i : ℂ))) := by
      filter_upwards [hs.mem_nhds hu] with v hv
      exact (hϕ_eq_re v hv i).symm
    have h1' := h1.congr_of_eventuallyEq hev
    have hc : Complex.I * Complex.exp (Complex.I * ((θ u i).re : ℂ)) * (dϕ : ℂ) =
        Complex.I * Complex.exp (Complex.I * ((θ u i).re : ℂ)) * (dθ : ℂ) := by
      simpa [hϕ_eq_re u hu i] using h1'.unique h2
    have hne : Complex.I * Complex.exp (Complex.I * ((θ u i).re : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    have hd_real_eq : dϕ = dθ := Complex.ofReal_injective (mul_left_cancel₀ hne hc)
    exact (hasDerivAt_re_im_of_isComplexKuramotoSol hcomplex u i).1.congr_deriv hd_real_eq.symm
  have hsum_deriv : ∀ u ∈ s, HasDerivAt (fun v ↦ ∑ i : Fin 3, (θ v i).re) (3 * ω) u := by
    intro u hu
    have hsum : HasDerivAt (fun v ↦ ∑ i : Fin 3, (θ v i).re)
        (∑ i : Fin 3, (ω + κ' * ∑ j : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) i j *
          Real.sin (ϕ u j - ϕ u i))) u := HasDerivAt.fun_sum fun i _ ↦ hd_eq u hu i
    refine hsum.congr_deriv ?_
    have hzero := sum_symm_mul_sin_sub_eq_zero ((⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix) (ϕ u)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hzero, mul_zero, add_zero]
    norm_num
  have hd0 : HasDerivAt (fun v ↦ ∑ i : Fin 3, (θ v i).re) 0 0 := by
    have hc := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦
      (hasDerivAt_re_im_of_isComplexKuramotoSol hcomplex 0 i).1
    refine hc.congr_deriv ?_
    have him0 : ∀ i : Fin 3, (θ 0 i).im = 0 := fun i ↦ by
      change (k3ComplexKuramotoWitness γ 0 i).im = 0
      rw [k3ComplexKuramotoWitness_zero]
      rcases fin_three_cases i with rfl | rfl | rfl <;> simp
    have hzero0 := sum_symm_mul_sin_sub_eq_zero ((⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix)
      (fun i ↦ (θ 0 i).re)
    simp only [him0, sub_self, Real.exp_zero, mul_one, ← Finset.mul_sum, hzero0, mul_zero]
  have hω : ω = 0 := by
    have h3ω : (3 * ω : ℝ) = 0 := (hsum_deriv 0 h0).unique hd0
    linarith
  have hdt : HasDerivAt (fun v ↦ ∑ i : Fin 3, (θ v i).re) 0 t := by
    simpa [hω] using hsum_deriv t ht
  exact k3_sum_re_deriv_ne_zero hγ ht0 hdt

/-- **Phase-circle & rotating-frame structural non-equivalence on $K_3$**: for any nonzero `γ`,
any homogeneous frequency `ω`, and any coupling constant `κ'`, NO trajectory `ϕ : ℝ → Fin 3 → ℝ`
whose unit phasors $e^{\mathrm{i}\phi_i(t)}$ match the analytical complex Kuramoto phases on $K_3$
starting at $(0, 0, \pi/2)$ can satisfy the real Kuramoto ODE. -/
theorem not_isRealKuramotoSol_of_exp_eq_k3Witness {γ : ℝ} (hγ : γ ≠ 0) (ω κ' : ℝ)
    {ϕ : ℝ → Fin 3 → ℝ}
    (hϕ : ∀ t : ℝ, ∀ i : Fin 3,
      Complex.exp (Complex.I * (ϕ t i : ℂ)) =
        Complex.exp (Complex.I * (analyticalPhases (k3ComplexKuramotoState γ t) i : ℂ))) :
    ¬ IsRealKuramotoSol ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) (fun _ ↦ ω) κ' ϕ :=
  fun hreal ↦
    not_isRealKuramotoSolOn_of_exp_eq_k3Witness hγ ω κ' isOpen_univ (Set.mem_univ 0)
      (Set.mem_univ (1 : ℝ)) one_ne_zero (fun u _ i ↦ hϕ u i)
      ((isRealKuramotoSolOn_univ _ _ _ _).mpr hreal)

/-- Concrete non-vacuity witness for structural non-equivalence on $K_3$: with $\kappa = 1$ and
$\gamma = 2/\pi > 0$, `k3ComplexKuramotoWitness γ` is a global complex Kuramoto solution starting
at $(0, 0, \pi/2)$ whose real part fails to satisfy the real Kuramoto ODE on $K_3$ for every
coupling constant `κ' : ℝ` (and no trajectory matching its principal phase mod $2\pi$ satisfies the
real Kuramoto ODE for any homogeneous frequency `ω` or coupling `κ'`). -/
theorem k3NonEquivalence_witness :
    let γ : ℝ := couplingGamma 1
    0 < γ ∧
      k3ComplexKuramotoWitness γ 0 = ![0, 0, (Real.pi / 2 : ℂ)] ∧
      IsComplexKuramotoSol ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ) (γ : ℂ)
        (k3ComplexKuramotoWitness γ) ∧
      (∀ κ' : ℝ,
        ¬ IsRealKuramotoSol ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 κ'
          (fun t i ↦ (k3ComplexKuramotoWitness γ t i).re)) ∧
      (∀ ω κ' : ℝ, ∀ ϕ : ℝ → Fin 3 → ℝ,
        (∀ t : ℝ, ∀ i : Fin 3,
          Complex.exp (Complex.I * (ϕ t i : ℂ)) =
            Complex.exp (Complex.I * (analyticalPhases (k3ComplexKuramotoState γ t) i : ℂ))) →
        ¬ IsRealKuramotoSol ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) (fun _ ↦ ω) κ' ϕ) := by
  intro γ
  have hγ : 0 < γ := by change 0 < couplingGamma 1; rw [couplingGamma_def]; positivity
  exact ⟨hγ, k3ComplexKuramotoWitness_zero γ, isComplexKuramotoSol_k3Witness γ,
    fun κ' ↦ not_isRealKuramotoSol_re_k3ComplexKuramotoWitness hγ.ne' κ',
    fun ω κ' ϕ hϕ ↦ not_isRealKuramotoSol_of_exp_eq_k3Witness hγ.ne' ω κ' hϕ⟩

end K3NonEquivalence

/-! ### Counterphase equilibrium vs. finite-time zero-crossing escape -/

section CounterphaseContrast

/-- Any phase configuration `θ₀ : V → ℝ` taking values in `{0, π}` is an exact stationary solution
of the zero-frequency real Kuramoto ODE for every matrix `A` and coupling `κ`. -/
theorem isRealKuramotoSol_const_of_mem_zero_pi {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (κ : ℝ) {θ₀ : V → ℝ}
    (hθ₀ : ∀ i : V, θ₀ i = 0 ∨ θ₀ i = Real.pi) :
    IsRealKuramotoSol A 0 κ (fun _ ↦ θ₀) := by
  intro t i
  have hsin : ∀ j : V, Real.sin (θ₀ j - θ₀ i) = 0 := fun j ↦ by
    rcases hθ₀ j with hj | hj <;> rcases hθ₀ i with hi | hi <;> simp [hj, hi]
  refine (hasDerivAt_const t (θ₀ i)).congr_deriv ?_
  simp [hsin]

/-- **Counterphase equilibrium vs. analytical escape on $K_{200}$** (`ko1.tex:216`): starting from
150 oscillators at phase `0` and 50 oscillators at phase `π`, the real Kuramoto trajectory remains
permanently stationary with constant order parameter `1 / 2`, whereas in the analytical complex
Kuramoto model every counterphase node `j ≥ 150` hits the origin `0 ∈ ℂ` at finite time
$t^* = \log 3 / (200 \gamma) > 0$ and the analytical order parameter converges to `1`. -/
theorem k200Counterphase_real_vs_complex_contrast (κ : ℝ) :
    let θ₀ : Fin 200 → ℝ := fun j ↦ if j.val < 150 then 0 else Real.pi
    let γ : ℝ := couplingGamma (6 / 200)
    let x₀ : Fin 200 → ℂ := fun j ↦ Complex.exp (Complex.I * (θ₀ j : ℂ))
    let x := complexKuramotoState ((ringGraph 200 100).adjMatrix ℂ) (γ : ℂ) x₀
    let tStar : ℝ := Real.log 3 / (200 * γ)
    IsRealKuramotoSol ((ringGraph 200 100).adjMatrix ℝ) 0 κ (fun _ ↦ θ₀) ∧
      (∀ t : ℝ, Dynamics.kuramotoOrderParam 200 ((fun _ ↦ θ₀) t) = 1 / 2) ∧
      (0 < tStar ∧ ∀ j : Fin 200, 150 ≤ j.val → x tStar j = 0) ∧
      Tendsto (fun t : ℝ ↦ Dynamics.kuramotoOrderParam 200 (analyticalPhases (x t)))
        atTop (𝓝 1) := by
  intro θ₀ γ x₀ x tStar
  obtain ⟨hγ, hmean, -, htend⟩ := k200CounterphaseEscape_witness
  have hmean' : ((200 : ℂ)⁻¹ * ∑ j : Fin 200, x₀ j) = (1 / 2 : ℂ) := hmean
  have hreal : IsRealKuramotoSol ((ringGraph 200 100).adjMatrix ℝ) 0 κ (fun _ ↦ θ₀) :=
    isRealKuramotoSol_const_of_mem_zero_pi ((ringGraph 200 100).adjMatrix ℝ) κ fun i ↦ by
      dsimp only [θ₀]; split_ifs <;> simp
  have horder : ∀ t : ℝ, Dynamics.kuramotoOrderParam 200 ((fun _ ↦ θ₀) t) = 1 / 2 := by
    intro t
    change Dynamics.kuramotoOrderParam 200 θ₀ = 1 / 2
    rw [Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
    have hmf : (((200 : ℝ)⁻¹ : ℂ) * ∑ j : Fin 200, x₀ j) = (1 / 2 : ℂ) := by
      rw [← hmean']; push_cast; rfl
    change ‖(((200 : ℝ)⁻¹ : ℂ) * ∑ j : Fin 200, Complex.exp (Complex.I * (θ₀ j : ℂ)))‖ = 1 / 2
    rw [show (∑ j : Fin 200, Complex.exp (Complex.I * (θ₀ j : ℂ))) = ∑ j : Fin 200, x₀ j from rfl,
      hmf]
    norm_num
  have htStar_pos : 0 < tStar :=
    div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) hγ)
  have hzero_cross : ∀ j : Fin 200, 150 ≤ j.val → x tStar j = 0 := by
    intro j hj
    have hj_not : ¬ j.val < 150 := by omega
    have hx0j : x₀ j = -1 := by simp [x₀, θ₀, hj_not, mul_comm Complex.I]
    have hstate := complexKuramotoState_ringGraph_of_half_le (N := 200) (k := 100) (by omega)
      (γ : ℂ) x₀ tStar j
    change x tStar j = Complex.exp ((γ : ℂ) * (tStar : ℂ) * ((200 : ℂ) - 1)) *
        ((200 : ℂ)⁻¹ * ∑ i : Fin 200, x₀ i) +
      Complex.exp (-((γ : ℂ) * (tStar : ℂ))) *
        (x₀ j - (200 : ℂ)⁻¹ * ∑ i : Fin 200, x₀ i) at hstate
    rw [hstate, hmean', hx0j]
    have hexp_pos : Complex.exp ((γ : ℂ) * (tStar : ℂ) * ((200 : ℂ) - 1)) =
        Complex.exp (-((γ : ℂ) * (tStar : ℂ))) * (3 : ℂ) := by
      have hlog3 : Complex.exp ((Real.log 3 : ℝ) : ℂ) = (3 : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
      have hmulC : (200 : ℂ) * (γ : ℂ) * (tStar : ℂ) = ((Real.log 3 : ℝ) : ℂ) := by
        exact_mod_cast (mul_div_cancel₀ (Real.log 3) (mul_pos (by norm_num) hγ).ne' :
          200 * γ * tStar = Real.log 3)
      rw [show (γ : ℂ) * (tStar : ℂ) * ((200 : ℂ) - 1) =
        -((γ : ℂ) * (tStar : ℂ)) + ((Real.log 3 : ℝ) : ℂ) by rw [← hmulC]; ring,
        Complex.exp_add, hlog3]
    rw [hexp_pos]; ring
  exact ⟨hreal, horder, ⟨htStar_pos, hzero_cross⟩, htend⟩

end CounterphaseContrast

end Papers.arxiv_2105_04923
