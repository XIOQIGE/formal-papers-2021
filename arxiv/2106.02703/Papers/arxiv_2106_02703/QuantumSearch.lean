module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen E. Allahverdyan, David Petrosyan,
   "Dissipative search of an unstructured database", arXiv:2106.02703,
   https://arxiv.org/abs/2106.02703, DOI: https://doi.org/10.1103/PhysRevA.105.032447. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2106_02703.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Quantum Search Benchmarks, Stinespring Dilation, and Known-Target Rotation

Formalizes Section 1 (Farhi–Gutmann analog quantum search Hamiltonian `H_0 + V`, Eq. `eq:bobo`,
exact `τ = π √N / (2 |ε|)` hitting time, Mandelstam–Tamm energy variance in Appendix D, and
discrete Grover `O(√N)` recall from `CslibFrontier`) and Appendix A.2 (explicit Stinespring
isometry and unitary dilation on `ℋ_N ⊗ ℋ_{N²}` for any column-stochastic diagonal channel,
plus the `O(1)`-time known-target unitary rotation from `|s⟩` to `|w_ℓ⟩`) of A. E. Allahverdyan
and D. Petrosyan, *Dissipative search of an unstructured database*, arXiv:2106.02703.

## Main definitions

* `uniformSuperposition`, `basisKet`: the initial state `|s⟩ = N^{-1/2} ∑_k |w_k⟩` and target
  basis state `|w_ℓ⟩`.
* `farhiGutmannDriver`, `farhiGutmannHamiltonian`: the interaction `V = ε |s⟩⟨s|` (Eq. `eq:bobo`)
  and total analog-search Hamiltonian `H_0 + V`.
* `stinespringIsometry`: explicit isometry `V : ℋ_N → ℋ_N ⊗ ℋ_{N²}` dilating any column-stochastic
  matrix `Q`.
* `knownTargetGenerator`: bounded Hermitian generator `H_rot` rotating `|s⟩` to a known `|w_ℓ⟩`
  in time `arccos(1 / √N) ≤ π / 2`.

## Main results

* `exp_neg_I_smul_mem_unitaryGroup`, `eq_exp_ofReal_smul_mulVec`: unitarity of `e^{-i t H}` for
  Hermitian `H` and uniqueness of complex linear matrix ODEs.
* `farhiGutmann_evolution`, `farhiGutmann_target_prob`, `farhiGutmann_hitting_time`,
  `farhiGutmann_energy_variance`: exact closed-form Farhi–Gutmann dynamics, exact unit target
  probability at `τ = π √N / (2 |ε|)`, and Mandelstam–Tamm variance `ΔH² = ε² (N - 1) / N²`.
* `grover_discrete_quadratic_speedup`: 1:1 recall of discrete Grover's `O(√N)` query-complexity
  theorem from `Cslib.Quantum.grover_success`.
* `stinespringIsometry_isometry`, `stinespringIsometry_realizes_channel`,
  `stinespring_unitary_dilation`: exact Stinespring isometry and unitary dilation on
  `ℋ_N ⊗ ℋ_{N²}` (App. A.2, lines 576–580).
* `knownTarget_rotation_O1_time`: exact `O(1)`-time rotation to a known target state
  (App. A.2, lines 593–595).
-/

public section

namespace Papers.arxiv_2106_02703

open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder
open Matrix

section ComplexPropagator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any Hermitian matrix `H : Matrix ι ι ℂ` and real time `t`, the Schrödinger propagator
`U(t) = exp((-i t) • H)` is unitary (`∈ unitaryGroup ι ℂ`) with `U(t)ᴴ = exp((i t) • H)`. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ ∧
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ =
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  have hdag : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 1
    simp
  have hneg : (Complex.I * (t : ℂ)) • H = -((-Complex.I * (t : ℂ)) • H) := by
    rw [← neg_smul]; congr 1; ring
  have hmul : NormedSpace.exp ((Complex.I * (t : ℂ)) • H) *
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) = 1 := by
    rw [hneg]
    open scoped Matrix.Norms.Operator in
    have h1 := NormedSpace.exp_add_of_commute
      (Commute.neg_left (Commute.refl ((-Complex.I * (t : ℂ)) • H)))
    rw [neg_add_cancel, NormedSpace.exp_zero] at h1
    exact h1.symm
  refine ⟨?_, hdag⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hdag, hmul]

/-- Entrywise real-parameter derivative of the complex matrix exponential
`s ↦ exp((s : ℂ) • A) i j`. -/
theorem hasDerivAt_exp_ofReal_smul_apply (A : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) i j)
      ((NormedSpace.exp ((t : ℂ) • A) * A) i j) t := by
  open scoped Matrix.Norms.Operator in
  have hexp : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A))
      (NormedSpace.exp ((t : ℂ) • A) * A) (t : ℂ) :=
    hasDerivAt_exp_smul_const A (t : ℂ)
  open scoped Matrix.Norms.Operator in
  let eval_ij : Matrix ι ι ℂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := by
        have h1 : Continuous (fun M : Matrix ι ι ℂ ↦ M i) := continuous_apply i
        exact (continuous_apply j).comp h1 }
  open scoped Matrix.Norms.Operator in
  have hcomp : HasDerivAt (fun z : ℂ ↦ eval_ij (NormedSpace.exp (z • A)))
      (eval_ij (NormedSpace.exp ((t : ℂ) • A) * A)) (t : ℂ) :=
    eval_ij.hasFDerivAt.comp_hasDerivAt (t : ℂ) hexp
  exact hcomp.comp_ofReal

/-- Uniqueness for complex linear matrix ODEs on `ℝ`: if `ψ'(s) = A *ᵥ ψ(s)` for all `s : ℝ`,
then `ψ(t) = exp((t : ℂ) • A) *ᵥ ψ(0)` for all `t : ℝ`. -/
theorem eq_exp_ofReal_smul_mulVec (A : Matrix ι ι ℂ) {ψ : ℝ → ι → ℂ}
    (hψ : ∀ s : ℝ, ∀ k : ι, HasDerivAt (fun r ↦ ψ r k) ((A *ᵥ ψ s) k) s) (t : ℝ) :
    ψ t = NormedSpace.exp ((t : ℂ) • A) *ᵥ ψ 0 := by
  let g : ℝ → ι → ℂ := fun s ↦ NormedSpace.exp ((s : ℂ) • (-A)) *ᵥ ψ s
  have hg_const : ∀ k : ι, g t k = g 0 k := by
    intro k
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ g r k) 0 s := by
      intro s
      have hterm : ∀ j ∈ (Finset.univ : Finset ι),
          HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r : ℂ) • (-A)) k j * ψ r j)
            ((NormedSpace.exp ((s : ℂ) • (-A)) * (-A)) k j * ψ s j +
              NormedSpace.exp ((s : ℂ) • (-A)) k j * (A *ᵥ ψ s) j) s := fun j _ ↦
        (hasDerivAt_exp_ofReal_smul_apply (-A) s k j).mul (hψ s j)
      have hsum := HasDerivAt.fun_sum hterm
      have hval : ∑ j : ι,
          ((NormedSpace.exp ((s : ℂ) • (-A)) * (-A)) k j * ψ s j +
            NormedSpace.exp ((s : ℂ) • (-A)) k j * (A *ᵥ ψ s) j) = 0 := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ j : ι, (NormedSpace.exp ((s : ℂ) • (-A)) * (-A)) k j * ψ s j =
            -((NormedSpace.exp ((s : ℂ) • (-A)) * A) *ᵥ ψ s) k := by
          rw [Matrix.mul_neg]
          simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
        have h2 : ∑ j : ι, NormedSpace.exp ((s : ℂ) • (-A)) k j * (A *ᵥ ψ s) j =
            ((NormedSpace.exp ((s : ℂ) • (-A)) * A) *ᵥ ψ s) k := by
          rw [← Matrix.mulVec_mulVec]; rfl
        rw [h1, h2, neg_add_cancel]
      rw [hval] at hsum
      exact hsum
    exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  have hg_eq : g t = ψ 0 := by
    ext k
    rw [hg_const k]
    simp [g, zero_smul, NormedSpace.exp_zero]
  have hmul : NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp ((t : ℂ) • (-A)) = 1 := by
    rw [smul_neg]
    open scoped Matrix.Norms.Operator in
    have h1 := NormedSpace.exp_add_of_commute
      (Commute.neg_right (Commute.refl ((t : ℂ) • A)))
    rw [add_neg_cancel, NormedSpace.exp_zero] at h1
    exact h1.symm
  calc ψ t = (1 : Matrix ι ι ℂ) *ᵥ ψ t := (Matrix.one_mulVec _).symm
    _ = (NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp ((t : ℂ) • (-A))) *ᵥ ψ t := by rw [hmul]
    _ = NormedSpace.exp ((t : ℂ) • A) *ᵥ g t := (Matrix.mulVec_mulVec _ _ _).symm
    _ = NormedSpace.exp ((t : ℂ) • A) *ᵥ ψ 0 := by rw [hg_eq]

end ComplexPropagator

section FarhiGutmannAndGrover

/-- Uniform superposition state `|s⟩ = N^{-1/2} ∑_k |w_k⟩` on `Fin N` (Sec. 1, line 89). -/
noncomputable def uniformSuperposition (N : ℕ) : Fin N → ℂ :=
  fun _ ↦ ((Real.sqrt (N : ℝ) : ℂ))⁻¹

/-- Entrywise formula for `uniformSuperposition`. -/
theorem uniformSuperposition_apply {N : ℕ} (k : Fin N) :
    uniformSuperposition N k = ((Real.sqrt (N : ℝ) : ℂ))⁻¹ := by
  rfl

/-- Computational basis ket `|w_ℓ⟩` on `Fin N`. -/
def basisKet {N : ℕ} (ℓ : Fin N) : Fin N → ℂ :=
  Pi.single ℓ (1 : ℂ)

/-- Entrywise formula for `basisKet`. -/
theorem basisKet_apply {N : ℕ} (ℓ k : Fin N) :
    basisKet ℓ k = (Pi.single ℓ (1 : ℂ) : Fin N → ℂ) k := by
  rfl

/-- Farhi–Gutmann driver interaction `V = ε |s⟩⟨s|` (Sec. 1, Eq. `eq:bobo`). -/
noncomputable def farhiGutmannDriver (N : ℕ) (ε : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun _ _ ↦ (ε : ℂ) / (N : ℂ)

/-- Eq. `eq:bobo`: matrix elements `⟨w_l | V | w_k⟩ = ε / N` for all `l, k`. -/
theorem farhiGutmannDriver_apply {N : ℕ} (ε : ℝ) (l k : Fin N) :
    farhiGutmannDriver N ε l k = (ε : ℂ) / (N : ℂ) := by
  rfl

/-- Total Farhi–Gutmann analog quantum search Hamiltonian `H_FG = H_0 + V = ε (|w_ℓ⟩⟨w_ℓ| + |s⟩⟨s|)`
(Sec. 1, lines 85–95). -/
noncomputable def farhiGutmannHamiltonian (N : ℕ) (ε : ℝ) (ℓ : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  searchHamiltonian (ι := Fin N) ε ℓ + farhiGutmannDriver N ε

/-- Decomposition lemma `H_FG = H_0 + V` for `farhiGutmannHamiltonian`. -/
theorem farhiGutmannHamiltonian_eq {N : ℕ} (ε : ℝ) (ℓ : Fin N) :
    farhiGutmannHamiltonian N ε ℓ =
      searchHamiltonian (ι := Fin N) ε ℓ + farhiGutmannDriver N ε := by
  rfl

/-- `farhiGutmannHamiltonian N ε ℓ` is Hermitian. -/
theorem farhiGutmannHamiltonian_isHermitian {N : ℕ} (ε : ℝ) (ℓ : Fin N) :
    (farhiGutmannHamiltonian N ε ℓ).IsHermitian := by
  unfold farhiGutmannHamiltonian
  refine (searchHamiltonian_isHermitian ε ℓ).add ?_
  ext i j
  simp [farhiGutmannDriver, Matrix.conjTranspose_apply]

/-- Action of `H_FG` on `|s⟩` and `|w_ℓ⟩`: `H_FG |s⟩ = ε |s⟩ + (ε / √N) |w_ℓ⟩` and
`H_FG |w_ℓ⟩ = (ε / √N) |s⟩ + ε |w_ℓ⟩`. -/
private lemma farhiGutmann_action {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (ℓ : Fin N) :
    farhiGutmannHamiltonian N ε ℓ *ᵥ uniformSuperposition N =
        (ε : ℂ) • uniformSuperposition N + ((ε / Real.sqrt (N : ℝ) : ℝ) : ℂ) • basisKet ℓ ∧
      farhiGutmannHamiltonian N ε ℓ *ᵥ basisKet ℓ =
        ((ε / Real.sqrt (N : ℝ) : ℝ) : ℂ) • uniformSuperposition N + (ε : ℂ) • basisKet ℓ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsq_ne : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
  have hsq_mul : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hNpos.le
  constructor
  · ext k
    rw [farhiGutmannHamiltonian, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : (searchHamiltonian ε ℓ *ᵥ uniformSuperposition N) k =
        ((ε / Real.sqrt (N : ℝ) : ℝ) : ℂ) * basisKet ℓ k := by
      rw [searchHamiltonian_eq_diagonal, Matrix.mulVec_diagonal]
      by_cases hk : k = ℓ
      · subst hk; simp [basisKet, uniformSuperposition, div_eq_mul_inv]
      · simp [basisKet, hk]
    have h2 : (farhiGutmannDriver N ε *ᵥ uniformSuperposition N) k =
        (ε : ℂ) * uniformSuperposition N k := by
      simp only [Matrix.mulVec, dotProduct, farhiGutmannDriver, Matrix.of_apply,
        uniformSuperposition, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNne, hsq_ne]
    rw [h1, h2, add_comm]
  · ext k
    rw [farhiGutmannHamiltonian, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : (searchHamiltonian ε ℓ *ᵥ basisKet ℓ) k = (ε : ℂ) * basisKet ℓ k := by
      rw [searchHamiltonian_eq_diagonal, Matrix.mulVec_diagonal]
      by_cases hk : k = ℓ
      · subst hk; simp [basisKet]
      · simp [basisKet, hk]
    have h2 : (farhiGutmannDriver N ε *ᵥ basisKet ℓ) k =
        ((ε / Real.sqrt (N : ℝ) : ℝ) : ℂ) * uniformSuperposition N k := by
      simp only [Matrix.mulVec, dotProduct, farhiGutmannDriver, Matrix.of_apply, basisKet]
      rw [Finset.sum_eq_single ℓ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
      simp only [Pi.single_eq_same, mul_one, uniformSuperposition, Complex.ofReal_div]
      rw [← hsq_mul]
      field_simp [hsq_ne]
    rw [h1, h2, add_comm]

/-- **Exact Farhi–Gutmann Schrödinger Evolution (Sec. 1, lines 95–97)**:
for any `N ≥ 1`, `ε : ℝ`, target `ℓ : Fin N`, and real time `t`,
`e^{-i t H_FG} |s⟩ = e^{-i ε t} (cos(ε t / √N) |s⟩ - i sin(ε t / √N) |w_ℓ⟩)`. -/
theorem farhiGutmann_evolution {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (ℓ : Fin N) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • farhiGutmannHamiltonian N ε ℓ) *ᵥ
        uniformSuperposition N =
      Complex.exp (-Complex.I * ((ε * t : ℝ) : ℂ)) •
        ((Real.cos (ε * t / Real.sqrt (N : ℝ)) : ℂ) • uniformSuperposition N -
          (Complex.I * (Real.sin (ε * t / Real.sqrt (N : ℝ)) : ℂ)) • basisKet ℓ) := by
  let H := farhiGutmannHamiltonian N ε ℓ
  let ω : ℝ := ε / Real.sqrt (N : ℝ)
  let ψ : ℝ → Fin N → ℂ := fun r ↦
    Complex.exp (-Complex.I * ((ε * r : ℝ) : ℂ)) •
      ((Real.cos (ω * r) : ℂ) • uniformSuperposition N -
        (Complex.I * (Real.sin (ω * r) : ℂ)) • basisKet ℓ)
  have hact := farhiGutmann_action hN ε ℓ
  have hode : ∀ s : ℝ, ∀ k : Fin N,
      HasDerivAt (fun r ↦ ψ r k) (((-Complex.I • H) *ᵥ ψ s) k) s := by
    intro s k
    have he : HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * ((ε * r : ℝ) : ℂ)))
        (Complex.exp (-Complex.I * ((ε * s : ℝ) : ℂ)) * (-Complex.I * (ε : ℂ))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -Complex.I * ((ε * r : ℝ) : ℂ))
          (-Complex.I * (ε : ℂ)) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ ((ε * r : ℝ) : ℂ)) (ε : ℂ) s := by
          have hreal : HasDerivAt (fun r : ℝ ↦ ε * r) ε s := by
            simpa using (hasDerivAt_id s).const_mul ε
          exact hreal.ofReal_comp
        simpa using h1.const_mul (-Complex.I)
      exact hlin.cexp
    have hcos : HasDerivAt (fun r : ℝ ↦ (Real.cos (ω * r) : ℂ))
        ((-(Real.sin (ω * s) * ω) : ℝ) : ℂ) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.cos (ω * r)) (-(Real.sin (ω * s) * ω)) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by
          simpa using (hasDerivAt_id s).const_mul ω
        simpa [neg_mul] using hlin.cos
      exact h1.ofReal_comp
    have hsin : HasDerivAt (fun r : ℝ ↦ (Real.sin (ω * r) : ℂ))
        (((Real.cos (ω * s) * ω) : ℝ) : ℂ) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.sin (ω * r)) (Real.cos (ω * s) * ω) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by
          simpa using (hasDerivAt_id s).const_mul ω
        exact hlin.sin
      exact h1.ofReal_comp
    have hbr : HasDerivAt
        (fun r : ℝ ↦ (Real.cos (ω * r) : ℂ) * uniformSuperposition N k -
          Complex.I * (Real.sin (ω * r) : ℂ) * basisKet ℓ k)
        (((-(Real.sin (ω * s) * ω) : ℝ) : ℂ) * uniformSuperposition N k -
          Complex.I * (((Real.cos (ω * s) * ω) : ℝ) : ℂ) * basisKet ℓ k) s :=
      (hcos.mul_const _).sub ((hsin.const_mul Complex.I).mul_const _)
    have hprod := he.mul hbr
    have hfun : (fun r : ℝ ↦ ψ r k) = fun r : ℝ ↦
        Complex.exp (-Complex.I * ((ε * r : ℝ) : ℂ)) *
          ((Real.cos (ω * r) : ℂ) * uniformSuperposition N k -
            Complex.I * (Real.sin (ω * r) : ℂ) * basisKet ℓ k) := by
      ext r; simp [ψ]
    rw [hfun]
    have hval : ((-Complex.I • H) *ᵥ ψ s) k =
        Complex.exp (-Complex.I * ((ε * s : ℝ) : ℂ)) * (-Complex.I * (ε : ℂ)) *
          ((Real.cos (ω * s) : ℂ) * uniformSuperposition N k -
            Complex.I * (Real.sin (ω * s) : ℂ) * basisKet ℓ k) +
        Complex.exp (-Complex.I * ((ε * s : ℝ) : ℂ)) *
          ((((-(Real.sin (ω * s) * ω) : ℝ) : ℂ)) * uniformSuperposition N k -
            Complex.I * (((Real.cos (ω * s) * ω) : ℝ) : ℂ) * basisKet ℓ k) := by
      have hmulvec : (-Complex.I • H) *ᵥ ψ s =
          (-Complex.I * Complex.exp (-Complex.I * ((ε * s : ℝ) : ℂ))) •
            ((Real.cos (ω * s) : ℂ) • (H *ᵥ uniformSuperposition N) -
              (Complex.I * (Real.sin (ω * s) : ℂ)) • (H *ᵥ basisKet ℓ)) := by
        dsimp only [ψ]
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
          Matrix.mulVec_smul, smul_smul]
      rw [hmulvec, hact.1, hact.2]
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_mul, ω]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hval]
    exact hprod
  have huniq := eq_exp_ofReal_smul_mulVec (-Complex.I • H) hode t
  have hψ0 : ψ 0 = uniformSuperposition N := by
    ext k; simp [ψ]
  have hsmul : (t : ℂ) • (-Complex.I • H) = (-Complex.I * (t : ℂ)) • H := by
    rw [smul_smul, mul_comm]
  rw [hψ0, hsmul] at huniq
  have harg : ω * t = ε * t / Real.sqrt (N : ℝ) := by dsimp only [ω]; ring
  simpa only [ψ, harg] using huniq.symm

/-- Exact target occupation probability under Farhi–Gutmann evolution at any time `t`:
`|⟨w_ℓ | e^{-i t H_FG} | s⟩|² = (1 / N) cos²(ε t / √N) + sin²(ε t / √N)`. -/
theorem farhiGutmann_target_prob {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (ℓ : Fin N) (t : ℝ) :
    ‖(NormedSpace.exp ((-Complex.I * (t : ℂ)) • farhiGutmannHamiltonian N ε ℓ) *ᵥ
        uniformSuperposition N) ℓ‖ ^ 2 =
      (N : ℝ)⁻¹ * Real.cos (ε * t / Real.sqrt (N : ℝ)) ^ 2 +
        Real.sin (ε * t / Real.sqrt (N : ℝ)) ^ 2 := by
  rw [farhiGutmann_evolution hN ε ℓ t]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, uniformSuperposition, basisKet,
    Pi.single_eq_same, mul_one]
  rw [norm_mul, mul_pow]
  have hexp_norm : ‖Complex.exp (-Complex.I * ((ε * t : ℝ) : ℂ))‖ = 1 := by
    have hrew : -Complex.I * ((ε * t : ℝ) : ℂ) = ((-(ε * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [hexp_norm, one_pow, one_mul]
  let c : ℝ := Real.cos (ε * t / Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹
  let s : ℝ := -Real.sin (ε * t / Real.sqrt (N : ℝ))
  have hrew : (Real.cos (ε * t / Real.sqrt (N : ℝ)) : ℂ) * ((Real.sqrt (N : ℝ) : ℂ))⁻¹ -
      Complex.I * (Real.sin (ε * t / Real.sqrt (N : ℝ)) : ℂ) = (c : ℂ) + (s : ℂ) * Complex.I := by
    dsimp only [c, s]; push_cast; ring
  rw [hrew, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  dsimp only [c, s]
  rw [mul_pow, inv_pow, Real.sq_sqrt hNpos.le, neg_sq]; ring

/-- **Farhi–Gutmann `O(√N)` Hitting Time (Sec. 1, line 96)**:
at `τ = π √N / (2 |ε|)` (`ε ≠ 0`), the analog quantum search attains unit target probability `1`. -/
theorem farhiGutmann_hitting_time {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : ε ≠ 0) (ℓ : Fin N) :
    let τ := Real.pi * Real.sqrt (N : ℝ) / (2 * |ε|)
    ‖(NormedSpace.exp ((-Complex.I * (τ : ℂ)) • farhiGutmannHamiltonian N ε ℓ) *ᵥ
        uniformSuperposition N) ℓ‖ ^ 2 = 1 := by
  intro τ
  rw [farhiGutmann_target_prob hN ε ℓ τ]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsq : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  rcases lt_or_gt_of_ne hε with hneg | hpos
  · have harg : ε * τ / Real.sqrt (N : ℝ) = -(Real.pi / 2) := by
      dsimp only [τ]
      rw [abs_of_neg hneg]
      field_simp [hsq, hε]
    rw [harg, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  · have harg : ε * τ / Real.sqrt (N : ℝ) = Real.pi / 2 := by
      dsimp only [τ]
      rw [abs_of_pos hpos]
      field_simp [hsq, hε]
    rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

/-- **Mandelstam–Tamm Energy Variance of the Farhi–Gutmann Hamiltonian (Sec. 1 line 102 &
App. D lines 712–713)**: at `|s⟩`,
`ΔH² = ⟨s| H_FG² |s⟩ - ⟨s| H_FG |s⟩² = ε² (N - 1) / N² ≤ ε² / N`. -/
theorem farhiGutmann_energy_variance {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (ℓ : Fin N) :
    let H := farhiGutmannHamiltonian N ε ℓ
    let s := uniformSuperposition N
    let meanH : ℂ := star s ⬝ᵥ (H *ᵥ s)
    let meanH2 : ℂ := star (H *ᵥ s) ⬝ᵥ (H *ᵥ s)
    meanH = (ε * (1 + (N : ℝ)⁻¹) : ℝ) ∧
      meanH2 - meanH ^ 2 = (ε ^ 2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2 : ℝ) := by
  intro H s meanH meanH2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsq_ne : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
  have hsq_mul : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hNpos.le
  have hss : star s ⬝ᵥ s = 1 := by
    simp only [dotProduct, Pi.star_apply, s, uniformSuperposition, star_inv₀, Complex.star_def,
      Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_inv, hsq_mul, mul_inv_cancel₀ hNne]
  have hsw : star s ⬝ᵥ basisKet ℓ = ((Real.sqrt (N : ℝ) : ℂ))⁻¹ := by
    simp only [dotProduct, Pi.star_apply, s, uniformSuperposition, basisKet, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_eq_single ℓ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
    simp
  have hws : star (basisKet ℓ) ⬝ᵥ s = ((Real.sqrt (N : ℝ) : ℂ))⁻¹ := by
    simp only [dotProduct, Pi.star_apply, s, uniformSuperposition, basisKet]
    rw [Finset.sum_eq_single ℓ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
    simp
  have hww : star (basisKet ℓ) ⬝ᵥ basisKet ℓ = 1 := by
    simp only [dotProduct, Pi.star_apply, basisKet]
    rw [Finset.sum_eq_single ℓ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
    simp
  have hact := (farhiGutmann_action hN ε ℓ).1
  have hmean : meanH = (ε * (1 + (N : ℝ)⁻¹) : ℝ) := by
    dsimp only [meanH]
    rw [hact, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hss, hsw]
    push_cast
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, hsq_mul]; ring
  have hmean2 : meanH2 = (ε ^ 2 * (1 + 3 * (N : ℝ)⁻¹) : ℝ) := by
    dsimp only [meanH2, s]
    dsimp only [s] at hss hsw hws
    rw [hact, star_add, star_smul, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, hss, hsw, hws, hww]
    push_cast
    rw [← hsq_mul]
    field_simp [hsq_ne]
    ring
  refine ⟨hmean, ?_⟩
  rw [hmean, hmean2]
  push_cast
  field_simp [hNne]
  ring

/-- **Discrete Grover Quantum Search `O(√N)` Recall (Sec. 1, lines 77–78)**:
direct 1:1 recall of `Cslib.Quantum.grover_success` from `CslibFrontier`. For any database size
`N ≥ 2` and unknown marked item `ℓ : Fin N`, running `⌊π / (4 * groverAngle N)⌋₊ ≤ π √N / 4`
Grover iterations succeeds with probability at least `1 - 1 / N`. -/
theorem grover_discrete_quadratic_speedup {N : ℕ} (hN : 2 ≤ N) (ℓ : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
            (Cslib.Quantum.marked ℓ) ⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊) ℓ ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  Cslib.Quantum.grover_success hN ℓ

end FarhiGutmannAndGrover

section StinespringAndKnownTarget

/-- Explicit Stinespring isometry `V : ℋ_N → ℋ_N ⊗ ℋ_{N²}` for a column-stochastic matrix
`Q : Matrix (Fin N) (Fin N) ℝ` (App. A.2, lines 576–580):
`V_{(k, (a, b)), l} = √(Q_{k l})` if `a = k ∧ b = l`, else `0`. -/
noncomputable def stinespringIsometry {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × (Fin N × Fin N)) (Fin N) ℂ :=
  Matrix.of fun p l ↦
    if p.2 = (p.1, l) then (Real.sqrt (Q p.1 l) : ℂ) else 0

/-- For any column-stochastic matrix `Q`, `stinespringIsometry Q` is an isometry (`Vᴴ * V = 1`). -/
theorem stinespringIsometry_isometry {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.colStochastic ℝ (Fin N)) :
    (stinespringIsometry Q)ᴴ * stinespringIsometry Q = 1 := by
  ext l₁ l₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ p : Fin N × (Fin N × Fin N),
      (stinespringIsometry Q)ᴴ l₁ p * stinespringIsometry Q p l₂ =
        if p.2 = (p.1, l₁) ∧ l₁ = l₂ then (Q p.1 l₁ : ℂ) else 0 := by
    intro ⟨k, a, b⟩
    simp only [Matrix.conjTranspose_apply, stinespringIsometry, Matrix.of_apply]
    by_cases h1 : (a, b) = (k, l₁)
    · by_cases h2 : (a, b) = (k, l₂)
      · have heq : l₁ = l₂ := by
          have := h1.symm.trans h2
          exact (Prod.mk.inj this).2
        subst heq
        simp only [h1, ↓reduceIte, and_self, Complex.star_def, Complex.conj_ofReal]
        exact_mod_cast Real.mul_self_sqrt (hQ.1 k l₁)
      · have hne : l₁ ≠ l₂ := fun heq ↦ h2 (heq ▸ h1)
        simp [h1, hne]
    · simp [h1]
  simp_rw [hterm]
  by_cases h12 : l₁ = l₂
  · subst h12
    simp only [and_true, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : Fin N,
        ∑ ab : Fin N × Fin N, (if ab = (k, l₁) then (Q k l₁ : ℂ) else 0) = (Q k l₁ : ℂ) :=
      fun k ↦ by simp
    simp_rw [hinner]
    have hcol : ∑ k : Fin N, Q k l₁ = 1 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hQ.2 l₁
    exact_mod_cast hcol
  · simp [h12]

/-- The Stinespring isometry realizes the diagonal classical transition channel
`ρ ↦ diag(Q *ᵥ diag(ρ))` via partial trace over the `N²`-dimensional environment `ℋ_{N²}`
(App. A.2, lines 576–580). -/
theorem stinespringIsometry_realizes_channel {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.colStochastic ℝ (Fin N)) (ρ : Matrix (Fin N) (Fin N) ℂ) :
    Cslib.Quantum.partialTraceRight
        (stinespringIsometry Q * ρ * (stinespringIsometry Q)ᴴ) =
      Matrix.diagonal fun k : Fin N ↦ ∑ l : Fin N, (Q k l : ℂ) * ρ l l := by
  ext k₁ k₂
  rw [Cslib.Quantum.partialTraceRight_apply, Matrix.diagonal_apply]
  have hterm : ∀ ab : Fin N × Fin N,
      (stinespringIsometry Q * ρ * (stinespringIsometry Q)ᴴ) (k₁, ab) (k₂, ab) =
        if k₁ = k₂ ∧ ab.1 = k₁ then (Q k₁ ab.2 : ℂ) * ρ ab.2 ab.2 else 0 := by
    intro ⟨a, b⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringIsometry, Matrix.of_apply]
    by_cases ha1 : a = k₁
    · subst ha1
      by_cases hk : a = k₂
      · subst hk
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
            have hsq : (Real.sqrt (Q a b) : ℂ) * (Real.sqrt (Q a b) : ℂ) = (Q a b : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (hQ.1 a b)
            calc (Real.sqrt (Q a b) : ℂ) * ρ b b * (Real.sqrt (Q a b) : ℂ)
                = ((Real.sqrt (Q a b) : ℂ) * (Real.sqrt (Q a b) : ℂ)) * ρ b b := by ring
              _ = (Q a b : ℂ) * ρ b b := by rw [hsq]
          · intro l _ hlb
            have hne : (a, b) ≠ (a, l) := fun h ↦ hlb (Prod.mk.inj h).2.symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro l _ hlb
          have hne : (a, b) ≠ (a, l) := fun h ↦ hlb (Prod.mk.inj h).2.symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ b) h
      · simp only [hk, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hne : (a, b) ≠ (k₂, l) := fun h ↦ hk (Prod.mk.inj h).1
        simp [hne]
    · simp only [ha1, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hzero : ∑ m : Fin N,
          (if (a, b) = (k₁, m) then (Real.sqrt (Q k₁ m) : ℂ) else 0) * ρ m l = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne : (a, b) ≠ (k₁, m) := fun h ↦ ha1 (Prod.mk.inj h).1
        simp [hne]
      rw [hzero, zero_mul]
  simp_rw [hterm, Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [true_and, ↓reduceIte]
    rw [Finset.sum_eq_single k₁ (fun a _ ha ↦ by simp [ha]) (fun h ↦ absurd (Finset.mem_univ k₁) h)]
    simp
  · simp [hk]

/-- **Full Unitary Stinespring Dilation on `ℋ_{N³} = ℋ_N ⊗ ℋ_{N²}` (App. A.2, lines 576–580)**:
for any `N ≥ 1` and any column-stochastic matrix `Q ∈ colStochastic ℝ (Fin N)`, there exists a
unitary operator `U ∈ unitaryGroup (Fin N × (Fin N × Fin N)) ℂ` and a fixed pure environment
state `e₀ : EuclideanSpace ℂ (Fin N × Fin N)` (`‖e₀‖ = 1`) such that for EVERY system state
`ρ : Matrix (Fin N) (Fin N) ℂ`,
`tr_{ℋ_{N²}}(U (ρ ⊗ |e₀⟩⟨e₀|) U†) = diag(Q *ᵥ diag(ρ))`. -/
theorem stinespring_unitary_dilation {N : ℕ} (hN : 1 ≤ N) {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.colStochastic ℝ (Fin N)) :
    let e0 : EuclideanSpace ℂ (Fin N × Fin N) :=
      WithLp.toLp 2 (Pi.single (⟨0, by omega⟩, ⟨0, by omega⟩) (1 : ℂ))
    ‖e0‖ = 1 ∧
      ∃ U : Matrix (Fin N × (Fin N × Fin N)) (Fin N × (Fin N × Fin N)) ℂ,
        U ∈ Matrix.unitaryGroup (Fin N × (Fin N × Fin N)) ℂ ∧
        ∀ ρ : Matrix (Fin N) (Fin N) ℂ,
          Cslib.Quantum.partialTraceRight (U * (ρ ⊗ₖ Cslib.Quantum.pureState e0) * Uᴴ) =
            Matrix.diagonal fun k : Fin N ↦ ∑ l : Fin N, (Q k l : ℂ) * ρ l l := by
  intro e0
  let p0 : Fin N × Fin N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single p0
        (fun q _ hq ↦ by simp [e0, p0, Pi.single_eq_of_ne hq])
        (fun h ↦ absurd (Finset.mem_univ p0) h)]
      simp [e0, p0]
    nlinarith [norm_nonneg e0]
  refine ⟨he0_norm, ?_⟩
  let ι := Fin N × (Fin N × Fin N)
  let V := stinespringIsometry Q
  have hV := stinespringIsometry_isometry hQ
  let s : Set ι := { p : ι | p.2 = p0 }
  let v : ι → EuclideanSpace ℂ ι := fun q ↦ WithLp.toLp 2 fun p ↦ V p q.1
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    simp only [Set.domRestrict_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply]
    have hinner' : ∑ p : ι, (v q₂).ofLp p * star ((v q₁).ofLp p) = (Vᴴ * V) q₁.1 q₂.1 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [v, Matrix.conjTranspose_apply, mul_comm]
    rw [hinner', hV, Matrix.one_apply]
    have hiff : q₁.1 = q₂.1 ↔ (⟨q₁, hq₁⟩ : s) = ⟨q₂, hq₂⟩ := by
      constructor
      · intro h1; exact Subtype.ext (Prod.ext h1 (hq₁.trans hq₂.symm))
      · intro h; exact congrArg (fun x : s ↦ x.1.1) h
    by_cases h : q₁.1 = q₂.1
    · simp [h, hiff.mp h]
    · have hne : (⟨q₁, hq₁⟩ : s) ≠ ⟨q₂, hq₂⟩ := fun heq ↦ h (hiff.mpr heq)
      simp [h, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix ι ι ℂ := Matrix.of fun p q ↦ (b q).ofLp p
  have hU_unit : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext q₁ q₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ p : ι, Uᴴ q₁ p * U p q₂ = ⟪b q₁, b q₂⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [U, Matrix.conjTranspose_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal q₁ q₂]
  refine ⟨U, hU_unit, fun ρ ↦ ?_⟩
  have hU_eq_V : ∀ p : ι, ∀ l : Fin N, U p (l, p0) = V p l := fun p l ↦ by
    have hmem : (l, p0) ∈ s := rfl
    have := hb (l, p0) hmem
    simpa [U, v] using congrArg (fun x : EuclideanSpace ℂ ι ↦ x.ofLp p) this
  have hconj : U * (ρ ⊗ₖ Cslib.Quantum.pureState e0) * Uᴴ = V * ρ * Vᴴ := by
    ext p₁ p₂
    have hL : (U * (ρ ⊗ₖ Cslib.Quantum.pureState e0) * Uᴴ) p₁ p₂ =
        ∑ l₁ : Fin N, ∑ l₂ : Fin N, U p₁ (l₁, p0) * ρ l₁ l₂ * star (U p₂ (l₂, p0)) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Cslib.Quantum.pureState_apply,
        Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type]
      have houter : ∀ l₂ : Fin N,
          ∑ ab₂ : Fin N × Fin N,
            (∑ q₁ : ι, U p₁ q₁ * (ρ q₁.1 l₂ * (e0.ofLp q₁.2 * star (e0.ofLp ab₂)))) *
              star (U p₂ (l₂, ab₂)) =
            (∑ l₁ : Fin N, U p₁ (l₁, p0) * ρ l₁ l₂) * star (U p₂ (l₂, p0)) := by
        intro l₂
        rw [Finset.sum_eq_single p0]
        · congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [Finset.sum_eq_single p0]
          · simp [e0, p0]
          · intro ab₁ _ hab₁; simp [e0, p0, Pi.single_eq_of_ne hab₁]
          · intro h; exact absurd (Finset.mem_univ p0) h
        · intro ab₂ _ hab₂
          have h0 : e0.ofLp ab₂ = 0 := by simp [e0, p0, Pi.single_eq_of_ne hab₂]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ p0) h
      simp_rw [houter, Finset.sum_mul]
      exact Finset.sum_comm
    have hR : (V * ρ * Vᴴ) p₁ p₂ =
        ∑ l₁ : Fin N, ∑ l₂ : Fin N, V p₁ l₁ * ρ l₁ l₂ * star (V p₂ l₂) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hL, hR]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [hU_eq_V p₁ l₁, hU_eq_V p₂ l₂]
  rw [hconj]
  exact stinespringIsometry_realizes_channel hQ ρ

/-- Normalized complement state `|w_ℓ^⊥⟩ = (N - 1)^{-1/2} ∑_{k ≠ ℓ} |w_k⟩` on `Fin N` (`N ≥ 2`). -/
noncomputable def complementKet {N : ℕ} (ℓ : Fin N) : Fin N → ℂ :=
  fun k ↦ if k = ℓ then 0 else ((Real.sqrt ((N : ℝ) - 1) : ℂ))⁻¹

/-- Bounded Hermitian generator `H_rot = i (|w_ℓ⟩⟨w_ℓ^⊥| - |w_ℓ^⊥⟩⟨w_ℓ|)` rotating `|s⟩` directly
to a known target `|w_ℓ⟩` in `O(1)` time (App. A.2, lines 593–595). -/
noncomputable def knownTargetGenerator (N : ℕ) (ℓ : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    Complex.I * (basisKet ℓ j * star (complementKet ℓ k) - complementKet ℓ j * star (basisKet ℓ k))

/-- `knownTargetGenerator N ℓ` is Hermitian. -/
theorem knownTargetGenerator_isHermitian {N : ℕ} (ℓ : Fin N) :
    (knownTargetGenerator N ℓ).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, knownTargetGenerator, Matrix.of_apply,
    star_mul, star_sub, Complex.star_def, Complex.conj_I, starRingEnd_self_apply]
  ring

/-- **Known-Target `O(1)`-Time Unitary Rotation (App. A.2, lines 593–595)**:
if the target `ℓ` is known, the bounded Hermitian Hamiltonian `H_rot` drives `|s⟩` to `|w_ℓ⟩`
in time `t = arccos(1 / √N) ≤ π / 2` independent of `N`. -/
theorem knownTarget_rotation_O1_time {N : ℕ} (hN : 2 ≤ N) (ℓ : Fin N) :
    let θ := Real.arccos ((Real.sqrt (N : ℝ))⁻¹)
    0 < θ ∧ θ ≤ Real.pi / 2 ∧
      NormedSpace.exp ((-Complex.I * (θ : ℂ)) • knownTargetGenerator N ℓ) *ᵥ
        uniformSuperposition N = basisKet ℓ := by
  intro θ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqNm1 : 0 < Real.sqrt ((N : ℝ) - 1) := Real.sqrt_pos.mpr hNm1_pos
  have hinv_pos : 0 < (Real.sqrt (N : ℝ))⁻¹ := inv_pos.mpr hsqN
  have hinv_lt1 : (Real.sqrt (N : ℝ))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hinv_lt1
  have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hinv_pos.le
  refine ⟨hθ_pos, hθ_le, ?_⟩
  let H := knownTargetGenerator N ℓ
  have hcosθ : Real.cos θ = (Real.sqrt (N : ℝ))⁻¹ :=
    Real.cos_arccos (by linarith) hinv_lt1.le
  have hsinθ : Real.sin θ = Real.sqrt ((N : ℝ) - 1) / Real.sqrt (N : ℝ) := by
    rw [Real.sin_arccos, inv_pow, Real.sq_sqrt hNpos.le,
      show 1 - (N : ℝ)⁻¹ = ((N : ℝ) - 1) / (N : ℝ) by field_simp [hNpos.ne'],
      Real.sqrt_div hNm1_pos.le]
  have hs_decomp : uniformSuperposition N =
      ((Real.cos θ : ℂ)) • basisKet ℓ + ((Real.sin θ : ℂ)) • complementKet ℓ := by
    ext k
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hcosθ, hsinθ]
    by_cases hk : k = ℓ
    · subst hk; simp [uniformSuperposition, basisKet, complementKet]
    · simp only [uniformSuperposition, basisKet, complementKet, Pi.single_eq_of_ne hk, hk,
        ↓reduceIte, mul_zero, zero_add]
      push_cast
      have h1 : (Real.sqrt ((N : ℝ) - 1) : ℂ) ≠ 0 := by exact_mod_cast hsqNm1.ne'
      have h2 : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqN.ne'
      field_simp [h1, h2]
  have hH_w : H *ᵥ basisKet ℓ = (-Complex.I) • complementKet ℓ := by
    ext j
    simp only [Matrix.mulVec, dotProduct, H, knownTargetGenerator, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single ℓ (fun k _ hk ↦ by simp [basisKet, Pi.single_eq_of_ne hk])
      (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
    simp only [basisKet, complementKet, Pi.single_eq_same, ↓reduceIte, star_zero, mul_zero,
      zero_sub, star_one, mul_one]
    split_ifs <;> ring
  have hH_perp : H *ᵥ complementKet ℓ = Complex.I • basisKet ℓ := by
    ext j
    simp only [Matrix.mulVec, dotProduct, H, knownTargetGenerator, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul]
    have hsum : ∑ k : Fin N,
        Complex.I * (basisKet ℓ j * star (complementKet ℓ k) -
          complementKet ℓ j * star (basisKet ℓ k)) * complementKet ℓ k =
        Complex.I * basisKet ℓ j * (∑ k : Fin N, star (complementKet ℓ k) * complementKet ℓ k) -
        Complex.I * complementKet ℓ j * (∑ k : Fin N, star (basisKet ℓ k) * complementKet ℓ k) := by
      have hterm : ∀ k : Fin N,
          Complex.I * (basisKet ℓ j * star (complementKet ℓ k) -
            complementKet ℓ j * star (basisKet ℓ k)) * complementKet ℓ k =
          Complex.I * basisKet ℓ j * (star (complementKet ℓ k) * complementKet ℓ k) -
            Complex.I * complementKet ℓ j * (star (basisKet ℓ k) * complementKet ℓ k) :=
        fun k ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum]
    have hnorm : ∑ k : Fin N, star (complementKet ℓ k) * complementKet ℓ k = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
      have h0 : star (complementKet ℓ ℓ) * complementKet ℓ ℓ = 0 := by simp [complementKet]
      rw [h0, zero_add]
      have hc : ∀ k ∈ Finset.univ.erase ℓ,
          star (complementKet ℓ k) * complementKet ℓ k = (((N : ℝ) - 1 : ℂ))⁻¹ := by
        intro k hk
        have hne : k ≠ ℓ := Finset.ne_of_mem_erase hk
        simp only [complementKet, hne, ↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [← mul_inv]
        congr 1
        exact_mod_cast Real.mul_self_sqrt hNm1_pos.le
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ℓ),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; rfl
      have hne : (N : ℂ) - 1 ≠ 0 := by exact_mod_cast hNm1_pos.ne'
      push_cast
      rw [hcast, mul_inv_cancel₀ hne]
    have horth : ∑ k : Fin N, star (basisKet ℓ k) * complementKet ℓ k = 0 := by
      rw [Finset.sum_eq_single ℓ (fun k _ hk ↦ by simp [basisKet, Pi.single_eq_of_ne hk])
        (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
      simp [complementKet]
    rw [hnorm, horth]; ring
  let φ : ℝ → Fin N → ℂ := fun r ↦
    ((Real.cos (θ - r) : ℂ)) • basisKet ℓ + ((Real.sin (θ - r) : ℂ)) • complementKet ℓ
  have hode : ∀ s : ℝ, ∀ k : Fin N,
      HasDerivAt (fun r ↦ φ r k) (((-Complex.I • H) *ᵥ φ s) k) s := by
    intro s k
    have hlin : HasDerivAt (fun r : ℝ ↦ θ - r) (-1 : ℝ) s := by
      simpa using (hasDerivAt_const s θ).fun_sub (hasDerivAt_id s)
    have hcos : HasDerivAt (fun r : ℝ ↦ (Real.cos (θ - r) : ℂ))
        ((Real.sin (θ - s) : ℝ) : ℂ) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.cos (θ - r)) (Real.sin (θ - s)) s := by
        simpa using hlin.cos
      exact h1.ofReal_comp
    have hsin : HasDerivAt (fun r : ℝ ↦ (Real.sin (θ - r) : ℂ))
        ((-Real.cos (θ - s) : ℝ) : ℂ) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.sin (θ - r)) (-Real.cos (θ - s)) s := by
        simpa using hlin.sin
      exact h1.ofReal_comp
    have hd := (hcos.mul_const (basisKet ℓ k)).add (hsin.mul_const (complementKet ℓ k))
    have hval : ((-Complex.I • H) *ᵥ φ s) k =
        (Real.sin (θ - s) : ℂ) * basisKet ℓ k +
          ((-Real.cos (θ - s) : ℝ) : ℂ) * complementKet ℓ k := by
      have hmv : (-Complex.I • H) *ᵥ φ s =
          (-Complex.I) • (((Real.cos (θ - s) : ℂ)) • (H *ᵥ basisKet ℓ) +
            ((Real.sin (θ - s) : ℂ)) • (H *ᵥ complementKet ℓ)) := by
        dsimp only [φ]
        rw [Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      rw [hmv, hH_w, hH_perp]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_neg]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hval]
    exact hd
  have huniq := eq_exp_ofReal_smul_mulVec (-Complex.I • H) hode θ
  have hφ0 : φ 0 = uniformSuperposition N := by
    dsimp only [φ]; rw [sub_zero, hs_decomp]
  have hφθ : φ θ = basisKet ℓ := by
    ext k; simp [φ]
  have hsmul : (θ : ℂ) • (-Complex.I • H) = (-Complex.I * (θ : ℂ)) • H := by
    rw [smul_smul, mul_comm]
  rw [hφ0, hφθ, hsmul] at huniq
  exact huniq.symm

end StinespringAndKnownTarget

end Papers.arxiv_2106_02703
