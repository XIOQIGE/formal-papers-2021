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

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Papers.arxiv_2105_04923.ComplexReformulation
public import Papers.arxiv_2105_04923.RingGraph

/-!
# Kuramoto Order Parameter and Synchronization Dynamics on Ring and Complete Graphs

This module connects the complex Kuramoto reformulation and ring-graph CDT spectral theory to
the Kuramoto complex mean field and scalar synchronization order parameter $r(t)$ of
`Dynamics.kuramotoMeanField` and `Dynamics.kuramotoOrderParam`.

## Main declarations

1. **Order parameter characterization and phase extraction**:
   - `Papers.arxiv_2105_04923.analyticalPhases`: principal-argument phase extraction
     $\theta_{j,\mathrm{re}}(t) = \arg(x_j(t)) \in (-\pi, \pi]$.
   - `Papers.arxiv_2105_04923.exp_I_mul_analyticalPhases_eq_div_norm`,
     `Papers.arxiv_2105_04923.kuramotoMeanField_analyticalPhases_of_exp`,
     `Papers.arxiv_2105_04923.kuramotoOrderParam_mem_Icc`,
     `Papers.arxiv_2105_04923.sum_sq_norm_sub_exp_I_mul`,
     `Papers.arxiv_2105_04923.kuramotoOrderParam_eq_one_iff`: bounds
     $0 \le \lvert r(t) \rvert \le 1$ and the exact synchronization equivalence
     $\lvert r \rvert = 1$ iff all oscillators share a common phase modulo $2\pi$.
2. **Ring-graph complex Kuramoto propagator**:
   - `Papers.arxiv_2105_04923.complexKuramotoState_ringGraph_eq_dft`,
     `Papers.arxiv_2105_04923.complexKuramotoState_ringGraph_apply`,
     `Papers.arxiv_2105_04923.complexKuramotoState_ringGraph_of_half_le`,
     `Papers.arxiv_2105_04923.mean_complexKuramotoState_ringGraph_of_half_le`.
3. **Asymptotic synchronization, coupling transition, and counterphase escape on $K_N$**:
   - `Papers.arxiv_2105_04923.eventually_complexKuramotoState_ringGraph_ne_zero`,
     `Papers.arxiv_2105_04923.tendsto_normalized_complexKuramotoState_ringGraph`,
     `Papers.arxiv_2105_04923.tendsto_kuramotoMeanField_analyticalPhases_ringGraph`,
     `Papers.arxiv_2105_04923.tendsto_kuramotoOrderParam_analyticalPhases_ringGraph`,
     `Papers.arxiv_2105_04923.balanced_complexKuramotoState_ringGraph`,
     `Papers.arxiv_2105_04923.kuramotoOrderParam_analyticalPhases_ringGraph_couplingGamma_zero`,
     `Papers.arxiv_2105_04923.tendsto_kuramotoOrderParam_analyticalPhases_ringGraph_atTop_kappa`.
4. **Concrete $K_2$, $K_3$, and $K_{200}$ synchronization witnesses**:
   - `Papers.arxiv_2105_04923.kuramotoOrderParam_k2Witness`,
     `Papers.arxiv_2105_04923.tendsto_kuramotoOrderParam_re_k2ComplexKuramotoWitness`,
     `Papers.arxiv_2105_04923.k3Synchronization_witness`,
     `Papers.arxiv_2105_04923.k200CounterphaseEscape_witness`.

## Source correspondence

Corresponds to `ko1.tex` (lines 185--232, Equation (15)):
- Principal argument phase extraction (`lines 191, 231`):
  `Papers.arxiv_2105_04923.analyticalPhases`,
  `Papers.arxiv_2105_04923.exp_I_mul_analyticalPhases_eq_div_norm`,
  `Papers.arxiv_2105_04923.kuramotoMeanField_analyticalPhases_of_exp`.
- Synchronization order parameter $r(t) = N^{-1} \sum_j e^{\mathrm{i}\theta_j(t)}$
  (`lines 227--231`): `Dynamics.kuramotoMeanField`, `Dynamics.kuramotoOrderParam`,
  `Papers.arxiv_2105_04923.kuramotoOrderParam_mem_Icc`,
  `Papers.arxiv_2105_04923.kuramotoOrderParam_eq_one_iff`.
- Ring-graph spectral evaluation of $\boldsymbol{x}(t)$ (`lines 212--213`):
  `Papers.arxiv_2105_04923.complexKuramotoState_ringGraph_eq_dft`,
  `Papers.arxiv_2105_04923.complexKuramotoState_ringGraph_apply`,
  `Papers.arxiv_2105_04923.complexKuramotoState_ringGraph_of_half_le`.
- Synchronization in $K_3$ (`lines 214--215`) and $K_{200}$ without persistent counterphase
  locking (`lines 216--217`, `225--232`):
  `Papers.arxiv_2105_04923.tendsto_kuramotoOrderParam_analyticalPhases_ringGraph`,
  `Papers.arxiv_2105_04923.k3Synchronization_witness`,
  `Papers.arxiv_2105_04923.k200CounterphaseEscape_witness`.
- Fixed-time coupling-strength transition from $\kappa = 0$ to $\kappa \to +\infty$
  (Figure 3, `lines 219--222, 231`):
  `Papers.arxiv_2105_04923.kuramotoOrderParam_analyticalPhases_ringGraph_couplingGamma_zero`,
  `Papers.arxiv_2105_04923.tendsto_kuramotoOrderParam_analyticalPhases_ringGraph_atTop_kappa`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_04923

open scoped BigOperators Matrix
open Filter Topology

/-! ### Phase extraction and exact order-parameter synchronization criteria -/

section OrderParamCharacterization

/-- Principal-argument phase extraction $\theta_{j,\mathrm{re}} = \arg(x_j) \in (-\pi, \pi]$
from a complex Kuramoto state vector `x : V → ℂ`. -/
noncomputable def analyticalPhases {V : Type*} (x : V → ℂ) (i : V) : ℝ :=
  Complex.arg (x i)

theorem analyticalPhases_def {V : Type*} (x : V → ℂ) (i : V) :
    analyticalPhases x i = Complex.arg (x i) := rfl

@[simp, grind =]
theorem analyticalPhases_apply {V : Type*} (x : V → ℂ) (i : V) :
    analyticalPhases x i = Complex.arg (x i) := rfl

/-- At any nonzero complex state `x i ≠ 0`, the unit phase factor $e^{\mathrm{i}\arg(x_i)}$ equals
the radial normalization $x_i / \lVert x_i \rVert$. -/
theorem exp_I_mul_analyticalPhases_eq_div_norm {V : Type*} {x : V → ℂ} {i : V} (hx : x i ≠ 0) :
    Complex.exp (Complex.I * (analyticalPhases x i : ℂ)) = x i / (‖x i‖ : ℂ) := by
  have hnorm : (‖x i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have hpolar := Complex.norm_mul_exp_arg_mul_I (x i)
  rw [eq_div_iff hnorm, mul_comm]
  simp [analyticalPhases_apply, mul_comm Complex.I, hpolar]

/-- When `x j = Complex.exp (Complex.I * θ j)`, the Kuramoto mean field of `analyticalPhases x`
depends only on the real parts `(θ j).re`. -/
theorem kuramotoMeanField_analyticalPhases_of_exp {N : ℕ} (θ : Fin N → ℂ) :
    Dynamics.kuramotoMeanField N (analyticalPhases (fun j ↦ Complex.exp (Complex.I * θ j))) =
      ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * ((θ j).re : ℂ)) := by
  rw [Dynamics.kuramotoMeanField_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [analyticalPhases_apply] using exp_I_mul_arg_eq_of_complexExp (θ j)

/-- The scalar Kuramoto order parameter always lies in `[0, 1]`. -/
theorem kuramotoOrderParam_mem_Icc (n : ℕ) (ϕ : Fin n → ℝ) :
    Dynamics.kuramotoOrderParam n ϕ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Dynamics.kuramotoOrderParam_nonneg n ϕ, Dynamics.kuramotoOrderParam_le_one n ϕ⟩

private lemma norm_exp_I_mul_ofReal (a : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I a

private lemma sq_re_add_sq_im_exp_I_mul (a : ℝ) :
    (Complex.exp (Complex.I * (a : ℂ))).re ^ 2 +
      (Complex.exp (Complex.I * (a : ℂ))).im ^ 2 = 1 := by
  have hnorm := norm_exp_I_mul_ofReal a
  have hsq : ‖Complex.exp (Complex.I * (a : ℂ))‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
  exact hsq

/-- Exact pairwise dispersion identity for unit phasors $u_j = e^{\mathrm{i}\phi_j}$:
$\sum_{i, j} \lVert u_i - u_j \rVert^2 = 2 N^2 - 2 \lVert \sum_j u_j \rVert^2$. -/
theorem sum_sq_norm_sub_exp_I_mul (N : ℕ) (ϕ : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N,
      ‖Complex.exp (Complex.I * (ϕ i : ℂ)) - Complex.exp (Complex.I * (ϕ j : ℂ))‖ ^ 2) =
      2 * (N : ℝ) ^ 2 - 2 * ‖∑ j : Fin N, Complex.exp (Complex.I * (ϕ j : ℂ))‖ ^ 2 := by
  let u : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * (ϕ j : ℂ))
  have hpair : ∀ i j : Fin N,
      ‖u i - u j‖ ^ 2 = 2 - 2 * ((u i).re * (u j).re + (u i).im * (u j).im) := by
    intro i j
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, ← sq]
    have hi := sq_re_add_sq_im_exp_I_mul (ϕ i)
    have hj := sq_re_add_sq_im_exp_I_mul (ϕ j)
    dsimp [u] at hi hj ⊢
    linear_combination hi + hj
  have hsum_sq :
      ‖∑ j : Fin N, u j‖ ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, ((u i).re * (u j).re + (u i).im * (u j).im) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, ← sq, ← sq,
      sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [← Finset.sum_add_distrib]
  calc
    ∑ i : Fin N, ∑ j : Fin N, ‖u i - u j‖ ^ 2
        = ∑ i : Fin N, ∑ j : Fin N, (2 - 2 * ((u i).re * (u j).re + (u i).im * (u j).im)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair i j
    _ = ∑ i : Fin N, ((∑ _j : Fin N, (2 : ℝ)) -
          ∑ j : Fin N, 2 * ((u i).re * (u j).re + (u i).im * (u j).im)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Finset.sum_sub_distrib (f := fun _ : Fin N ↦ (2 : ℝ))
            (g := fun j : Fin N ↦ 2 * ((u i).re * (u j).re + (u i).im * (u j).im))
    _ = (∑ _i : Fin N, ∑ _j : Fin N, (2 : ℝ)) -
          2 * ∑ i : Fin N, ∑ j : Fin N, ((u i).re * (u j).re + (u i).im * (u j).im) := by
          rw [Finset.sum_sub_distrib (f := fun _ : Fin N ↦ ∑ _j : Fin N, (2 : ℝ)),
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
    _ = 2 * (N : ℝ) ^ 2 - 2 * ‖∑ j : Fin N, u j‖ ^ 2 := by
          rw [hsum_sq]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Pairwise synchronization criterion: for a nonempty ensemble `[NeZero N]`, the Kuramoto order
parameter equals `1` if and only if all unit phasors $e^{\mathrm{i}\phi_j}$ coincide. -/
theorem kuramotoOrderParam_eq_one_iff_pairwise (N : ℕ) [NeZero N] (ϕ : Fin N → ℝ) :
    Dynamics.kuramotoOrderParam N ϕ = 1 ↔
      ∀ i j : Fin N,
        Complex.exp (Complex.I * (ϕ i : ℂ)) = Complex.exp (Complex.I * (ϕ j : ℂ)) := by
  let u : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * (ϕ j : ℂ))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hnorm_eq :
      Dynamics.kuramotoOrderParam N ϕ = (N : ℝ)⁻¹ * ‖∑ j : Fin N, u j‖ := by
    rw [Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNpos.le]
  constructor
  · intro h1
    rw [hnorm_eq] at h1
    have hsum_norm : ‖∑ j : Fin N, u j‖ = (N : ℝ) := by
      calc
        ‖∑ j : Fin N, u j‖ = (N : ℝ) * ((N : ℝ)⁻¹ * ‖∑ j : Fin N, u j‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
        _ = (N : ℝ) := by rw [h1, mul_one]
    have hdisp := sum_sq_norm_sub_exp_I_mul N ϕ
    have hdisp0 : ∑ i : Fin N, ∑ j : Fin N, ‖u i - u j‖ ^ 2 = 0 := by
      dsimp [u] at hsum_norm ⊢
      rw [hdisp, hsum_norm, sub_self]
    have hzero_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ∑ j : Fin N, ‖u i - u j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hdisp0
    intro i j
    have hzero_j : ∀ k ∈ (Finset.univ : Finset (Fin N)), ‖u i - u k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp (hzero_i i (Finset.mem_univ i))
    have hij : ‖u i - u j‖ ^ 2 = 0 := hzero_j j (Finset.mem_univ j)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hij))
  · intro hp
    have hsum_eq : ∑ j : Fin N, u j = (N : ℂ) * u 0 := by
      calc
        ∑ j : Fin N, u j = ∑ _j : Fin N, u 0 := Finset.sum_congr rfl fun j _ ↦ hp j 0
        _ = (N : ℂ) * u 0 := by simp
    rw [Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
    change ‖((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, u j‖ = 1
    rw [hsum_eq]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]
    exact norm_exp_I_mul_ofReal (ϕ 0)

/-- Common-phase synchronization criterion: for `[NeZero N]`, `Dynamics.kuramotoOrderParam N ϕ = 1`
if and only if there exists a common phase $\psi \in \mathbb{R}$ such that
$e^{\mathrm{i}\phi_j} = e^{\mathrm{i}\psi}$ for all $j$. -/
theorem kuramotoOrderParam_eq_one_iff (N : ℕ) [NeZero N] (ϕ : Fin N → ℝ) :
    Dynamics.kuramotoOrderParam N ϕ = 1 ↔
      ∃ ψ : ℝ, ∀ j : Fin N,
        Complex.exp (Complex.I * (ϕ j : ℂ)) = Complex.exp (Complex.I * (ψ : ℂ)) := by
  rw [kuramotoOrderParam_eq_one_iff_pairwise N ϕ]
  constructor
  · intro hp
    exact ⟨ϕ 0, fun j ↦ hp j 0⟩
  · rintro ⟨ψ, hψ⟩ i j
    rw [hψ i, hψ j]

end OrderParamCharacterization

/-! ### Ring-graph spectral Kuramoto propagator -/

section RingGraphDynamics

/-- Exact DFT propagator for `complexKuramotoState` on the ring graph `ringGraph N k`. -/
theorem complexKuramotoState_ringGraph_eq_dft {N k : ℕ} [NeZero N] (γ : ℂ) (x₀ : Fin N → ℂ)
    (t : ℝ) :
    complexKuramotoState ((ringGraph N k).adjMatrix ℂ) γ x₀ t =
      Matrix.dftMatrix N *ᵥ
        (Matrix.diagonal (fun r ↦ Complex.exp (γ * (t : ℂ) * (ringGraphEigenvalue N k r : ℂ))) *ᵥ
          ((Matrix.dftMatrix N)ᴴ *ᵥ x₀)) := by
  rw [complexKuramotoState_eq_exp_mul]
  exact exp_smul_ringGraph_adjMatrix_mulVec (γ * (t : ℂ)) x₀

/-- Entrywise inverse-DFT spectral evaluation of `complexKuramotoState` on `ringGraph N k`. -/
theorem complexKuramotoState_ringGraph_apply {N k : ℕ} [NeZero N] (γ : ℂ) (x₀ : Fin N → ℂ)
    (t : ℝ) (i : Fin N) :
    complexKuramotoState ((ringGraph N k).adjMatrix ℂ) γ x₀ t i =
      (N : ℂ)⁻¹ * ∑ j : Fin N, ∑ r : Fin N,
        Complex.exp (γ * (t : ℂ) * (ringGraphEigenvalue N k r : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((j : ℂ) - (i : ℂ)) / (N : ℂ)) *
          x₀ j := by
  rw [complexKuramotoState_eq_exp_mul, Matrix.mulVec, dotProduct]
  simp_rw [exp_smul_ringGraph_adjMatrix_apply (γ * (t : ℂ)) i, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Closed-form complete-graph trajectory for `complexKuramotoState` on `ringGraph N k` whenever
`N / 2 ≤ k`. -/
theorem complexKuramotoState_ringGraph_of_half_le {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k)
    (γ : ℂ) (x₀ : Fin N → ℂ) (t : ℝ) (i : Fin N) :
    let mean₀ : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j
    complexKuramotoState ((ringGraph N k).adjMatrix ℂ) γ x₀ t i =
      Complex.exp (γ * (t : ℂ) * ((N : ℂ) - 1)) * mean₀ +
        Complex.exp (-(γ * (t : ℂ))) * (x₀ i - mean₀) := by
  rw [complexKuramotoState_eq_exp_mul]
  exact exp_smul_ringGraph_adjMatrix_mulVec_of_half_le hk (γ * (t : ℂ)) x₀ i

/-- Exact consensus-mode evolution on `ringGraph N k` in the complete-graph regime `N / 2 ≤ k`:
the spatial mean of `complexKuramotoState` grows purely along the $(N - 1)$ Perron mode. -/
theorem mean_complexKuramotoState_ringGraph_of_half_le {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k)
    (γ : ℂ) (x₀ : Fin N → ℂ) (t : ℝ) :
    let mean₀ : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j
    (N : ℂ)⁻¹ * ∑ i : Fin N, complexKuramotoState ((ringGraph N k).adjMatrix ℂ) γ x₀ t i =
      Complex.exp (γ * (t : ℂ) * ((N : ℂ) - 1)) * mean₀ := by
  intro mean₀
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_zero : ∑ i : Fin N, (x₀ i - mean₀) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    calc
      (∑ i : Fin N, x₀ i) - (N : ℂ) * ((N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j)
          = (∑ i : Fin N, x₀ i) - ((N : ℂ) * (N : ℂ)⁻¹) * ∑ j : Fin N, x₀ j := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hNne, one_mul, sub_self]
  have hsum_state :
      ∑ i : Fin N, complexKuramotoState ((ringGraph N k).adjMatrix ℂ) γ x₀ t i =
        (N : ℂ) * (Complex.exp (γ * (t : ℂ) * ((N : ℂ) - 1)) * mean₀) := by
    calc
      ∑ i : Fin N, complexKuramotoState ((ringGraph N k).adjMatrix ℂ) γ x₀ t i
          = ∑ i : Fin N, (Complex.exp (γ * (t : ℂ) * ((N : ℂ) - 1)) * mean₀ +
              Complex.exp (-(γ * (t : ℂ))) * (x₀ i - mean₀)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact complexKuramotoState_ringGraph_of_half_le hk γ x₀ t i
      _ = (∑ _i : Fin N, Complex.exp (γ * (t : ℂ) * ((N : ℂ) - 1)) * mean₀) +
            Complex.exp (-(γ * (t : ℂ))) * ∑ i : Fin N, (x₀ i - mean₀) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (N : ℂ) * (Complex.exp (γ * (t : ℂ) * ((N : ℂ) - 1)) * mean₀) := by
            rw [hsum_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
  rw [hsum_state, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]

end RingGraphDynamics

/-! ### Asymptotic synchronization and balanced invariance on $K_N$ -/

section AsymptoticSynchronization

private lemma ringGraph_half_le_state_factor {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k)
    (γ : ℝ) (x₀ : Fin N → ℂ) (t : ℝ) (i : Fin N) :
    let mean₀ : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j
    let err : ℂ := ((Real.exp (-(γ * (N : ℝ) * t)) : ℝ) : ℂ) * (x₀ i - mean₀)
    complexKuramotoState ((ringGraph N k).adjMatrix ℂ) (γ : ℂ) x₀ t i =
      ((Real.exp (γ * t * ((N : ℝ) - 1)) : ℝ) : ℂ) * (mean₀ + err) := by
  intro mean₀ err
  rw [complexKuramotoState_ringGraph_of_half_le hk (γ : ℂ) x₀ t i]
  have h1 : Complex.exp ((γ : ℂ) * (t : ℂ) * ((N : ℂ) - 1)) =
      ((Real.exp (γ * t * ((N : ℝ) - 1)) : ℝ) : ℂ) := by
    have harg : (γ : ℂ) * (t : ℂ) * ((N : ℂ) - 1) = ((γ * t * ((N : ℝ) - 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, ← Complex.ofReal_exp]
  have h2 : Complex.exp (-((γ : ℂ) * (t : ℂ))) =
      ((Real.exp (γ * t * ((N : ℝ) - 1)) : ℝ) : ℂ) *
        ((Real.exp (-(γ * (N : ℝ) * t)) : ℝ) : ℂ) := by
    have harg : -((γ : ℂ) * (t : ℂ)) = ((-(γ * t) : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  dsimp only [err]
  rw [h1, h2]
  ring

private lemma tendsto_err_ringGraph_zero {N : ℕ} [NeZero N] {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) :
    Tendsto (fun t : ℝ ↦ ((Real.exp (-(γ * (N : ℝ) * t)) : ℝ) : ℂ) * z) atTop (𝓝 0) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hrate : 0 < γ * (N : ℝ) := mul_pos hγ hNpos
  have hlin : Tendsto (fun t : ℝ ↦ γ * (N : ℝ) * t) atTop atTop :=
    Tendsto.const_mul_atTop hrate tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(γ * (N : ℝ) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hcomplex : Tendsto (fun t : ℝ ↦ ((Real.exp (-(γ * (N : ℝ) * t)) : ℝ) : ℂ))
      atTop (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hexp)
  simpa only [zero_mul] using hcomplex.mul_const z

private lemma tendsto_sum_univ_of_tendsto {α : Type*} [Fintype α] {f : α → ℝ → ℂ} {L : α → ℂ}
    (hf : ∀ a : α, Tendsto (f a) atTop (𝓝 (L a))) :
    Tendsto (fun t : ℝ ↦ ∑ a : α, f a t) atTop (𝓝 (∑ a : α, L a)) := by
  classical
  have hs : ∀ s : Finset α,
      Tendsto (fun t : ℝ ↦ ∑ a ∈ s, f a t) atTop (𝓝 (∑ a ∈ s, L a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hs Finset.univ

/-- For positive real coupling `γ > 0` and nonzero initial mean field `mean₀ ≠ 0` on the complete
ring graph `N / 2 ≤ k`, every complex state coordinate `x_i(t)` stays nonzero for all sufficiently
large `t`. -/
theorem eventually_complexKuramotoState_ringGraph_ne_zero {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k)
    {γ : ℝ} (hγ : 0 < γ) {x₀ : Fin N → ℂ} (hmean : ((N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j) ≠ 0) :
    ∀ᶠ t in atTop, ∀ i : Fin N,
      complexKuramotoState ((ringGraph N k).adjMatrix ℂ) (γ : ℂ) x₀ t i ≠ 0 := by
  let mean₀ : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j
  have hi : ∀ i : Fin N, ∀ᶠ t in atTop,
      complexKuramotoState ((ringGraph N k).adjMatrix ℂ) (γ : ℂ) x₀ t i ≠ 0 := by
    intro i
    have htend : Tendsto
        (fun t : ℝ ↦ mean₀ + ((Real.exp (-(γ * (N : ℝ) * t)) : ℝ) : ℂ) * (x₀ i - mean₀))
        atTop (𝓝 mean₀) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_err_ringGraph_zero (N := N) hγ (x₀ i - mean₀))
    filter_upwards [htend.eventually_ne hmean] with t ht
    rw [ringGraph_half_le_state_factor hk γ x₀ t i]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) ht
  exact Filter.eventually_all.mpr hi

/-- For positive coupling `γ > 0` and nonzero initial mean field `mean₀ ≠ 0` on `ringGraph N k`
(`N / 2 ≤ k`), every node's unit-normalized complex state converges to `mean₀ / ‖mean₀‖` as
`t → +∞` (in particular, no oscillator remains counterphase). -/
theorem tendsto_normalized_complexKuramotoState_ringGraph {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k)
    {γ : ℝ} (hγ : 0 < γ) {x₀ : Fin N → ℂ} (hmean : ((N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j) ≠ 0)
    (i : Fin N) :
    let mean₀ : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j
    let x := complexKuramotoState ((ringGraph N k).adjMatrix ℂ) (γ : ℂ) x₀
    Tendsto (fun t : ℝ ↦ x t i / (‖x t i‖ : ℂ)) atTop (𝓝 (mean₀ / (‖mean₀‖ : ℂ))) := by
  intro mean₀ x
  let f : ℝ → ℂ := fun t ↦
    mean₀ + ((Real.exp (-(γ * (N : ℝ) * t)) : ℝ) : ℂ) * (x₀ i - mean₀)
  have hf : Tendsto f atTop (𝓝 mean₀) := by
    simpa only [f, add_zero] using
      tendsto_const_nhds.add (tendsto_err_ringGraph_zero (N := N) hγ (x₀ i - mean₀))
  have hnorm_f : Tendsto (fun t : ℝ ↦ (‖f t‖ : ℂ)) atTop (𝓝 (‖mean₀‖ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hf)
  have hnorm_ne : (‖mean₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hmean)
  have hdiv : Tendsto (fun t : ℝ ↦ f t / (‖f t‖ : ℂ)) atTop (𝓝 (mean₀ / (‖mean₀‖ : ℂ))) :=
    hf.div hnorm_f hnorm_ne
  refine hdiv.congr fun t ↦ ?_
  have hfac : x t i = ((Real.exp (γ * t * ((N : ℝ) - 1)) : ℝ) : ℂ) * f t :=
    ringGraph_half_le_state_factor hk γ x₀ t i
  have hpos : 0 < Real.exp (γ * t * ((N : ℝ) - 1)) := Real.exp_pos _
  have hnorm_x : (‖x t i‖ : ℂ) =
      ((Real.exp (γ * t * ((N : ℝ) - 1)) : ℝ) : ℂ) * (‖f t‖ : ℂ) := by
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_mul]
  calc
    f t / (‖f t‖ : ℂ)
        = (((Real.exp (γ * t * ((N : ℝ) - 1)) : ℝ) : ℂ) * f t) /
            (((Real.exp (γ * t * ((N : ℝ) - 1)) : ℝ) : ℂ) * (‖f t‖ : ℂ)) :=
          (mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')).symm
    _ = x t i / (‖x t i‖ : ℂ) := by rw [← hfac, ← hnorm_x]

/-- Asymptotic convergence of the analytical Kuramoto mean field to `mean₀ / ‖mean₀‖` on
`ringGraph N k` (`N / 2 ≤ k`, `γ > 0`, `mean₀ ≠ 0`). -/
theorem tendsto_kuramotoMeanField_analyticalPhases_ringGraph {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k)
    {γ : ℝ} (hγ : 0 < γ) {x₀ : Fin N → ℂ} (hmean : ((N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j) ≠ 0) :
    let mean₀ : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j
    let x := complexKuramotoState ((ringGraph N k).adjMatrix ℂ) (γ : ℂ) x₀
    Tendsto (fun t : ℝ ↦ Dynamics.kuramotoMeanField N (analyticalPhases (x t)))
      atTop (𝓝 (mean₀ / (‖mean₀‖ : ℂ))) := by
  intro mean₀ x
  have hev := eventually_complexKuramotoState_ringGraph_ne_zero hk hγ hmean
  have hterm : ∀ i : Fin N,
      Tendsto (fun t : ℝ ↦ Complex.exp (Complex.I * (analyticalPhases (x t) i : ℂ)))
        atTop (𝓝 (mean₀ / (‖mean₀‖ : ℂ))) := by
    intro i
    refine (tendsto_normalized_complexKuramotoState_ringGraph hk hγ hmean i).congr' ?_
    filter_upwards [hev] with t ht
    exact (exp_I_mul_analyticalPhases_eq_div_norm (ht i)).symm
  have hsum : Tendsto
      (fun t : ℝ ↦ ∑ i : Fin N, Complex.exp (Complex.I * (analyticalPhases (x t) i : ℂ)))
      atTop (𝓝 (∑ _i : Fin N, (mean₀ / (‖mean₀‖ : ℂ)))) :=
    tendsto_sum_univ_of_tendsto hterm
  have hlim : ((N : ℝ)⁻¹ : ℂ) * (∑ _i : Fin N, (mean₀ / (‖mean₀‖ : ℂ))) =
      mean₀ / (‖mean₀‖ : ℂ) := by
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
  simpa only [Dynamics.kuramotoMeanField_def, hlim] using hsum.const_mul ((N : ℝ)⁻¹ : ℂ)

/-- **Asymptotic synchronization theorem on `K_N`**: for `N / 2 ≤ k`, positive coupling `γ > 0`,
and nonzero initial mean field `mean₀ ≠ 0`, the Kuramoto order parameter of the analytical phases
converges to `1` as `t → +∞`. -/
theorem tendsto_kuramotoOrderParam_analyticalPhases_ringGraph {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k)
    {γ : ℝ} (hγ : 0 < γ) {x₀ : Fin N → ℂ} (hmean : ((N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j) ≠ 0) :
    let x := complexKuramotoState ((ringGraph N k).adjMatrix ℂ) (γ : ℂ) x₀
    Tendsto (fun t : ℝ ↦ Dynamics.kuramotoOrderParam N (analyticalPhases (x t)))
      atTop (𝓝 1) := by
  intro x
  let mean₀ : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j
  have hnorm_lim : ‖mean₀ / (‖mean₀‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hmean)]
  have hcomp := continuous_norm.continuousAt.tendsto.comp
    (tendsto_kuramotoMeanField_analyticalPhases_ringGraph hk hγ hmean)
  change Tendsto (fun t : ℝ ↦ ‖Dynamics.kuramotoMeanField N (analyticalPhases (x t))‖) atTop (𝓝 1)
  rw [← hnorm_lim]
  exact hcomp

/-- **Balanced zero-mean-field invariant**: if `N / 2 ≤ k` and the initial mean field vanishes
(`mean₀ = 0`), then `x_i(t) = e^{-γ t} x_{0,i}` for all `t : ℝ`. Moreover, for initial unit-circle
phases `x₀ j = exp (I * θ₀ j)`, the analytical order parameter vanishes identically for all `t`. -/
theorem balanced_complexKuramotoState_ringGraph {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k)
    (γ : ℝ) {θ₀ : Fin N → ℝ}
    (hmean : ((N : ℂ)⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (θ₀ j : ℂ))) = 0)
    (t : ℝ) :
    let x₀ : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * (θ₀ j : ℂ))
    let x := complexKuramotoState ((ringGraph N k).adjMatrix ℂ) (γ : ℂ) x₀
    (∀ i : Fin N, x t i = ((Real.exp (-γ * t) : ℝ) : ℂ) * x₀ i) ∧
      Dynamics.kuramotoOrderParam N (analyticalPhases (x t)) = 0 := by
  intro x₀ x
  have hstate : ∀ i : Fin N, x t i = ((Real.exp (-γ * t) : ℝ) : ℂ) * x₀ i := by
    intro i
    have hfull := complexKuramotoState_ringGraph_of_half_le hk (γ : ℂ) x₀ t i
    dsimp only at hfull
    have hmean' : ((N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j) = 0 := hmean
    rw [hmean', mul_zero, zero_add, sub_zero] at hfull
    have hexp : Complex.exp (-((γ : ℂ) * (t : ℂ))) = ((Real.exp (-γ * t) : ℝ) : ℂ) := by
      have harg : -((γ : ℂ) * (t : ℂ)) = ((-γ * t : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp]
    simpa only [x, hexp] using hfull
  refine ⟨hstate, ?_⟩
  have hmf : Dynamics.kuramotoMeanField N (analyticalPhases (x t)) = 0 := by
    rw [Dynamics.kuramotoMeanField_def]
    have hsum : ∑ i : Fin N, Complex.exp (Complex.I * (analyticalPhases (x t) i : ℂ)) =
        ∑ i : Fin N, x₀ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx0_ne : x₀ i ≠ 0 := Complex.exp_ne_zero _
      have hpos : 0 < Real.exp (-γ * t) := Real.exp_pos _
      have hxt_ne : x t i ≠ 0 := by
        rw [hstate i]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hx0_ne
      rw [exp_I_mul_analyticalPhases_eq_div_norm hxt_ne, hstate i, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hpos.ne'),
        show ‖x₀ i‖ = 1 from norm_exp_I_mul_ofReal (θ₀ i), Complex.ofReal_one, div_one]
    rw [hsum]
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using hmean
  rw [Dynamics.kuramotoOrderParam_def, hmf, norm_zero]

/-- At zero coupling strength `κ = 0` (`couplingGamma 0 = 0`), the Kuramoto order parameter of the
analytical phases on `ringGraph N k` remains equal to its initial value for all `t : ℝ`. -/
theorem kuramotoOrderParam_analyticalPhases_ringGraph_couplingGamma_zero
    {N k : ℕ} [NeZero N] (x₀ : Fin N → ℂ) (t : ℝ) :
    Dynamics.kuramotoOrderParam N
      (analyticalPhases (complexKuramotoState ((ringGraph N k).adjMatrix ℂ)
        (couplingGamma 0 : ℂ) x₀ t)) =
      Dynamics.kuramotoOrderParam N (analyticalPhases x₀) := by
  simp [couplingGamma_zero, complexKuramotoState_def, NormedSpace.exp_zero]

/-- **Fixed-time coupling-strength synchronization limit on `K_N`**: for `N / 2 ≤ k`, fixed
positive time `t > 0`, and nonzero initial mean field `mean₀ ≠ 0`, the Kuramoto order parameter of
the analytical phases converges to `1` as the coupling strength `κ → +∞`. -/
theorem tendsto_kuramotoOrderParam_analyticalPhases_ringGraph_atTop_kappa
    {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k) {t : ℝ} (ht : 0 < t)
    {x₀ : Fin N → ℂ} (hmean : ((N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j) ≠ 0) :
    let x := fun κ : ℝ ↦
      complexKuramotoState ((ringGraph N k).adjMatrix ℂ) (couplingGamma κ : ℂ) x₀ t
    Tendsto (fun κ : ℝ ↦ Dynamics.kuramotoOrderParam N (analyticalPhases (x κ)))
      atTop (𝓝 1) := by
  intro x
  have hx_eq : ∀ κ : ℝ,
      x κ = complexKuramotoState ((ringGraph N k).adjMatrix ℂ) (1 : ℂ) x₀
        (couplingGamma κ * t) := by
    intro κ
    have hscalar : (couplingGamma κ : ℂ) * (t : ℂ) = 1 * ((couplingGamma κ * t : ℝ) : ℂ) := by
      push_cast
      ring
    dsimp only [x]
    rw [complexKuramotoState_eq_exp_mul, complexKuramotoState_eq_exp_mul, hscalar]
  have hslope : 0 < 2 * t / Real.pi := by positivity
  have hlin : Tendsto (fun κ : ℝ ↦ (2 * t / Real.pi) * κ) atTop atTop :=
    Tendsto.const_mul_atTop hslope tendsto_id
  have harg : Tendsto (fun κ : ℝ ↦ couplingGamma κ * t) atTop atTop := by
    refine hlin.congr fun κ ↦ ?_
    rw [couplingGamma_def]
    ring
  have htend := (tendsto_kuramotoOrderParam_analyticalPhases_ringGraph hk zero_lt_one hmean).comp
    harg
  exact htend.congr fun κ ↦ by rw [Function.comp_apply, Complex.ofReal_one, ← hx_eq]

end AsymptoticSynchronization

/-! ### Concrete $K_2$, $K_3$, and $K_{200}$ synchronization witnesses -/

section ConcreteWitnesses

/-- Exact closed-form Kuramoto order parameter of the explicit $K_2$ witness:
`Dynamics.kuramotoOrderParam 2 (k2RealKuramotoWitness ω κ t) = 1 / √(1 + exp (-2 * κ * t) ^ 2)`.
In particular, at `t = 0` it equals `√2 / 2`, and for `κ > 0` it converges to `1` as `t → +∞`. -/
theorem kuramotoOrderParam_k2Witness (ω κ t : ℝ) :
    Dynamics.kuramotoOrderParam 2 (k2RealKuramotoWitness ω κ t) =
      1 / Real.sqrt (1 + (Real.exp (-2 * κ * t)) ^ 2) ∧
    Dynamics.kuramotoOrderParam 2 (k2RealKuramotoWitness ω κ 0) = Real.sqrt 2 / 2 ∧
    (0 < κ → Tendsto (fun s : ℝ ↦ Dynamics.kuramotoOrderParam 2 (k2RealKuramotoWitness ω κ s))
      atTop (𝓝 1)) := by
  have hform : ∀ s : ℝ, Dynamics.kuramotoOrderParam 2 (k2RealKuramotoWitness ω κ s) =
      1 / Real.sqrt (1 + (Real.exp (-2 * κ * s)) ^ 2) := by
    intro s
    let α : ℝ := Real.arctan (Real.exp (-2 * κ * s))
    have hshift : (fun j : Fin 2 ↦ k2RealKuramotoWitness ω κ s j + (-(ω * s))) = ![-α, α] := by
      ext j
      fin_cases j
      · simp [k2RealKuramotoWitness_apply_zero, α]; ring
      · simp [k2RealKuramotoWitness_apply_one, α]
    have hinv : Dynamics.kuramotoOrderParam 2 (k2RealKuramotoWitness ω κ s) =
        Dynamics.kuramotoOrderParam 2 ![-α, α] := by
      rw [← Dynamics.kuramotoOrderParam_add_const 2 (k2RealKuramotoWitness ω κ s) (-(ω * s)),
        hshift]
    have hsum_cos :
        (∑ j : Fin 2, Complex.exp (Complex.I * ((![-α, α] j : ℝ) : ℂ))) =
          ((2 * Real.cos α : ℝ) : ℂ) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm Complex.I,
        Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast
      ring
    have hcos_pos : 0 < Real.cos α := by
      rw [Real.cos_arctan]
      positivity
    rw [hinv, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def, hsum_cos]
    have hmf : ((2 : ℝ)⁻¹ : ℂ) * ((2 * Real.cos α : ℝ) : ℂ) = (Real.cos α : ℂ) := by
      push_cast
      ring
    change ‖((2 : ℝ)⁻¹ : ℂ) * ((2 * Real.cos α : ℝ) : ℂ)‖ = _
    rw [hmf, Complex.norm_real, Real.norm_of_nonneg hcos_pos.le, Real.cos_arctan]
  refine ⟨hform t, ?_, ?_⟩
  · rw [hform 0, mul_zero, Real.exp_zero, one_pow, one_add_one_eq_two,
      one_div, inv_eq_iff_eq_inv, inv_div,
      eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
    exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  · intro hκ
    have hrate : 0 < 2 * κ := by linarith
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-2 * κ * s)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun s : ℝ ↦ 2 * κ * s) atTop atTop :=
        Tendsto.const_mul_atTop hrate tendsto_id
      have hcomp : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * κ * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
      simpa only [neg_mul] using hcomp
    have hsqrt : Tendsto (fun s : ℝ ↦ Real.sqrt (1 + (Real.exp (-2 * κ * s)) ^ 2))
        atTop (𝓝 1) := by
      have hsq : Tendsto (fun s : ℝ ↦ 1 + (Real.exp (-2 * κ * s)) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hexp.pow 2)
      have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      simpa only [Function.comp_def, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one]
        using hcomp
    have ht : Tendsto (fun s : ℝ ↦ 1 / Real.sqrt (1 + (Real.exp (-2 * κ * s)) ^ 2))
        atTop (𝓝 1) := by
      have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hsqrt one_ne_zero
      simpa only [Pi.div_def, div_one] using hdiv
    exact ht.congr fun s ↦ (hform s).symm

/-- Exact order-parameter convergence of the explicit complex $K_2$ witness for `γ > 0`. -/
theorem tendsto_kuramotoOrderParam_re_k2ComplexKuramotoWitness {γ : ℝ} (hγ : 0 < γ) :
    Tendsto
      (fun t : ℝ ↦ Dynamics.kuramotoOrderParam 2
        (fun i ↦ (k2ComplexKuramotoWitness γ t i).re))
      atTop (𝓝 1) := by
  have heq :
      ∀ t : ℝ, (fun i ↦ (k2ComplexKuramotoWitness γ t i).re) = k2RealKuramotoWitness 0 γ t :=
    fun t ↦ congrFun (isRealKuramotoSol_re_k2ComplexKuramotoWitness γ).1 t
  simp_rw [heq]
  exact (kuramotoOrderParam_k2Witness 0 γ 0).2.2 hγ

/-- **Concrete $N = 3, k = 1$ ($K_3$) synchronization witness**: with $\kappa = 1$,
$\gamma = 2\kappa / \pi > 0$, and initial phases $(0, \pi/3, -\pi/2)$, the analytical complex
Kuramoto state on `ringGraph 3 1` synchronizes asymptotically with order parameter converging to
`1`. -/
theorem k3Synchronization_witness :
    let γ : ℝ := couplingGamma 1
    let θ₀ : Fin 3 → ℝ := ![0, Real.pi / 3, -(Real.pi / 2)]
    let x₀ : Fin 3 → ℂ := fun j ↦ Complex.exp (Complex.I * (θ₀ j : ℂ))
    let x := complexKuramotoState ((ringGraph 3 1).adjMatrix ℂ) (γ : ℂ) x₀
    0 < γ ∧
      ((3 : ℂ)⁻¹ * ∑ j : Fin 3, x₀ j) ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ Dynamics.kuramotoOrderParam 3 (analyticalPhases (x t)))
        atTop (𝓝 1) := by
  intro γ θ₀ x₀ x
  have hγ : 0 < γ := by
    change 0 < couplingGamma 1
    rw [couplingGamma_def]
    positivity
  have hmean_re : (((3 : ℂ)⁻¹ * ∑ j : Fin 3, x₀ j)).re = 1 / 2 := by
    have hexp_re : ∀ a : ℝ, (Complex.exp (Complex.I * (a : ℂ))).re = Real.cos a := fun a ↦ by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have hsum_re : (∑ j : Fin 3, x₀ j).re = 3 / 2 := by
      simp only [x₀, θ₀, Fin.sum_univ_three, Complex.add_re, hexp_re,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.cos_zero, Real.cos_pi_div_three]
      norm_num
    have hinv : ((3 : ℂ)⁻¹ : ℂ) = ((3⁻¹ : ℝ) : ℂ) := by norm_num
    rw [hinv, Complex.re_ofReal_mul, hsum_re]
    norm_num
  have hmean : ((3 : ℂ)⁻¹ * ∑ j : Fin 3, x₀ j) ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hmean_re
    norm_num at hmean_re
  exact ⟨hγ, hmean, tendsto_kuramotoOrderParam_analyticalPhases_ringGraph
    (N := 3) (k := 1) (by omega) hγ hmean⟩

/-- **Concrete $N = 200, k = 100$ ($K_{200}$) counterphase-escape witness**: with $\kappa = 6/200$,
$\gamma = 2\kappa / \pi > 0$, and an initial state with 150 oscillators at phase `0` and 50
oscillators in exact counterphase at `π`, the initial mean field is `1/2 ≠ 0`, every oscillator
(including every initially counterphase node `j ≥ 150`) aligns to `1` as `t → +∞`, and the
Kuramoto order parameter converges to `1`. -/
theorem k200CounterphaseEscape_witness :
    let γ : ℝ := couplingGamma (6 / 200)
    let θ₀ : Fin 200 → ℝ := fun j ↦ if j.val < 150 then 0 else Real.pi
    let x₀ : Fin 200 → ℂ := fun j ↦ Complex.exp (Complex.I * (θ₀ j : ℂ))
    let x := complexKuramotoState ((ringGraph 200 100).adjMatrix ℂ) (γ : ℂ) x₀
    0 < γ ∧
      ((200 : ℂ)⁻¹ * ∑ j : Fin 200, x₀ j) = (1 / 2 : ℂ) ∧
      (∀ j : Fin 200, Tendsto (fun t : ℝ ↦ x t j / (‖x t j‖ : ℂ)) atTop (𝓝 (1 : ℂ))) ∧
      Tendsto (fun t : ℝ ↦ Dynamics.kuramotoOrderParam 200 (analyticalPhases (x t)))
        atTop (𝓝 1) := by
  intro γ θ₀ x₀ x
  have hγ : 0 < γ := by
    change 0 < couplingGamma (6 / 200)
    rw [couplingGamma_def]
    positivity
  have hsum : ∑ j : Fin 200, x₀ j = (100 : ℂ) := by
    have hsplit : ∀ j : Fin 200,
        x₀ j = if j.val < 150 then (1 : ℂ) else (-1 : ℂ) := by
      intro j
      dsimp only [x₀, θ₀]
      split_ifs <;> simp [mul_comm Complex.I]
    simp_rw [hsplit]
    rw [Finset.sum_ite]
    have hcard1 : (Finset.univ.filter (fun j : Fin 200 ↦ j.val < 150)).card = 150 := by
      have heq : Finset.filter (fun j : Fin 200 ↦ j.val < 150) Finset.univ =
          Finset.image (Fin.castLE (by omega : 150 ≤ 200)) Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨a, -, rfl⟩
        exact a.isLt
      rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
    have hcard2 : (Finset.univ.filter (fun j : Fin 200 ↦ ¬ j.val < 150)).card = 50 := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 200))) (p := fun j ↦ j.val < 150)
      rw [hcard1, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    simp only [Finset.sum_const, hcard1, hcard2, nsmul_eq_mul]
    norm_num
  have hmean : ((200 : ℂ)⁻¹ * ∑ j : Fin 200, x₀ j) = (1 / 2 : ℂ) := by
    rw [hsum]
    norm_num
  have hmean_ne : ((200 : ℂ)⁻¹ * ∑ j : Fin 200, x₀ j) ≠ 0 := by
    rw [hmean]
    norm_num
  have hunit : ((200 : ℂ)⁻¹ * ∑ j : Fin 200, x₀ j) /
      (‖(200 : ℂ)⁻¹ * ∑ j : Fin 200, x₀ j‖ : ℂ) = (1 : ℂ) := by
    rw [hmean]
    norm_num
  refine ⟨hγ, hmean, fun j ↦ ?_, ?_⟩
  · rw [← hunit]
    exact tendsto_normalized_complexKuramotoState_ringGraph (N := 200) (k := 100) (by omega) hγ
      hmean_ne j
  · exact tendsto_kuramotoOrderParam_analyticalPhases_ringGraph (N := 200) (k := 100) (by omega) hγ
      hmean_ne

end ConcreteWitnesses

end Papers.arxiv_2105_04923
