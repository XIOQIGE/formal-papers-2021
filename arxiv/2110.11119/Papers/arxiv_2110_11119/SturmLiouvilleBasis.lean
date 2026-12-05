module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.SturmLiouvilleForm

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2110_11119.SturmLiouvilleRegularity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sturm--Liouville Eigenbasis, Fourier Coefficients, and Parseval Identities

This module packages the canonical spectral data of the Neumann Sturm--Liouville operator
$A = -\partial_{xx}^2 + V(x)$ on `[0, 1]`, proves the $L^2$ and $H^1$ eigenfunction expansions
and Parseval energy identities, and establishes ground-state pointwise strict positivity, proved in
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.11119».eigenval`, `Papers.«arxiv-2110.11119».eigenfuncH1`,
  `Papers.«arxiv-2110.11119».eigenfuncL2`, `Papers.«arxiv-2110.11119».eigenbasisL2`,
  `Papers.«arxiv-2110.11119».eigenfunc`, `Papers.«arxiv-2110.11119».fourierCoeffL2`,
  `Papers.«arxiv-2110.11119».fourierCoeff`
* `Papers.«arxiv-2110.11119».hasSum_fourierCoeffL2_smul_eigenfuncL2`,
  `Papers.«arxiv-2110.11119».hasSum_fourierCoeffL2_sq`,
  `Papers.«arxiv-2110.11119».hasSum_fourierCoeff_smul_eigenfuncH1`,
  `Papers.«arxiv-2110.11119».hasSum_eigenval_mul_fourierCoeff_sq`
* `Papers.«arxiv-2110.11119».eigenval_zero_le_supPot`,
  `Papers.«arxiv-2110.11119».eigenfunc_zero_pos`,
  `Papers.«arxiv-2110.11119».eigenfuncH1_zero_mem_posH1Set`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 4.1.3 `\label{sssHeig}`, Eq. (9) `\label{cn}`, Eq. (10) `\label{devH}`:
  eigenbasis `(e_n)`, Fourier coefficients `c_n`, spectral expansion, and ground-state positivity.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

open scoped Papers.arxiv_2110_11119

section SpectralDeclarations

private structure SpectralBundle (V : ℝ → ℝ) (hV : IsRegularPosPotential V) where
  basis : HilbertBasis ℕ ℝ L2UnitInterval
  eigval : ℕ → ℝ
  eigvec : ℕ → H1UnitInterval
  eigval_pos : ∀ n, 0 < eigval n
  eigval_mono : Monotone eigval
  eigval_tendsto : Tendsto eigval atTop atTop
  value_eq : ∀ n, TauCeti.W1p.value (eigvec n) = basis n
  weak_eq : ∀ (n : ℕ) (w : H1UnitInterval),
    schrodingerForm V hV (eigvec n) w =
      eigval n * ⟪TauCeti.W1p.value (eigvec n), TauCeti.W1p.value w⟫_ℝ
  ground_pos : ∀ x : Icc (0 : ℝ) 1, 0 < evalH1 (eigvec 0) x

private def spectralBundle (V : ℝ → ℝ) (hV : IsRegularPosPotential V) : SpectralBundle V hV :=
  let h := exists_spectral_normalized hV
  let basis := h.choose
  let h1 := h.choose_spec
  let eigval := h1.choose
  let h2 := h1.choose_spec
  let eigvec := h2.choose
  let hspec := h2.choose_spec
  ⟨basis, eigval, eigvec, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
    hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩

/-- The `n`-th eigenvalue $\mu_n$ of the Neumann Sturm--Liouville operator
$A = -\partial_{xx}^2 + V(x)$ on $[0, 1]$, ordered nondecreasingly (`0 < μ₀ < μ₁ ≤ ⋯ → ∞`).
Returns `0` outside `IsRegularPosPotential V`. -/
def eigenval (V : ℝ → ℝ) (n : ℕ) : ℝ :=
  @dite _ (IsRegularPosPotential V) (Classical.propDecidable _)
    (fun hV ↦ (spectralBundle V hV).eigval n) (fun _ ↦ 0)

/-- The `n`-th normalized Sobolev eigenfunction $e_n \in H^1(0, 1)$ of $A = -\partial_{xx}^2 + V$,
with $e_0 > 0$ everywhere on $[0, 1]$. Returns `0` outside `IsRegularPosPotential V`. -/
def eigenfuncH1 (V : ℝ → ℝ) (n : ℕ) : H1UnitInterval :=
  @dite _ (IsRegularPosPotential V) (Classical.propDecidable _)
    (fun hV ↦ (spectralBundle V hV).eigvec n) (fun _ ↦ 0)

/-- The `n`-th orthonormal `L²(0, 1)` eigenfunction `TauCeti.W1p.value (eigenfuncH1 V n)`. -/
def eigenfuncL2 (V : ℝ → ℝ) (n : ℕ) : L2UnitInterval :=
  TauCeti.W1p.value (eigenfuncH1 V n)

/-- Unfolding identity for `eigenfuncL2`. -/
theorem eigenfuncL2_def (V : ℝ → ℝ) (n : ℕ) :
    eigenfuncL2 V n = TauCeti.W1p.value (eigenfuncH1 V n) := by rfl

/-- Complete orthonormal Hilbert basis of `L²(0, 1)` formed by the Sturm--Liouville eigenfunctions
`eigenfuncL2 V n` for a regular strictly positive potential `V`. -/
def eigenbasisL2 (V : ℝ → ℝ) (hV : IsRegularPosPotential V) :
    HilbertBasis ℕ ℝ L2UnitInterval :=
  (spectralBundle V hV).basis

/-- Pointwise continuous representative $e_n(x)$ of the `n`-th eigenfunction on `[0, 1]`
(extended constantly outside `[0, 1]` via `Set.projIcc 0 1`). -/
def eigenfunc (V : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  evalH1 (eigenfuncH1 V n) (Set.projIcc (0 : ℝ) 1 zero_le_one x)

/-- Unfolding identity for `eigenfunc`. -/
theorem eigenfunc_def (V : ℝ → ℝ) (n : ℕ) :
    eigenfunc V n = fun x ↦ evalH1 (eigenfuncH1 V n) (Set.projIcc (0 : ℝ) 1 zero_le_one x) := by
  rfl

@[simp, grind =]
theorem eigenfunc_apply (V : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    eigenfunc V n x = evalH1 (eigenfuncH1 V n) (Set.projIcc (0 : ℝ) 1 zero_le_one x) := by rfl

/-- Continuous linear `n`-th Fourier coefficient functional $c_n(u) = \int_0^1 e_n(x) u(x)\,dx$
on `L²(0, 1)`. -/
def fourierCoeffL2 (V : ℝ → ℝ) (n : ℕ) : L2UnitInterval →L[ℝ] ℝ :=
  innerSL ℝ (eigenfuncL2 V n)

/-- Unfolding identity for `fourierCoeffL2`. -/
theorem fourierCoeffL2_def (V : ℝ → ℝ) (n : ℕ) :
    fourierCoeffL2 V n = innerSL ℝ (eigenfuncL2 V n) := by rfl

@[simp, grind =]
theorem fourierCoeffL2_apply (V : ℝ → ℝ) (n : ℕ) (u : L2UnitInterval) :
    fourierCoeffL2 V n u = ⟪eigenfuncL2 V n, u⟫_ℝ := by rfl

/-- Continuous linear `n`-th Fourier coefficient functional $c_n(v_0) = \int_0^1 e_n(x) v_0(x)\,dx$
on `H¹(0, 1)`. -/
def fourierCoeff (V : ℝ → ℝ) (n : ℕ) : H1UnitInterval →L[ℝ] ℝ :=
  (fourierCoeffL2 V n).comp TauCeti.W1p.valueL

/-- Unfolding identity for `fourierCoeff`. -/
theorem fourierCoeff_def (V : ℝ → ℝ) (n : ℕ) :
    fourierCoeff V n = (fourierCoeffL2 V n).comp TauCeti.W1p.valueL := by rfl

@[simp, grind =]
theorem fourierCoeff_apply (V : ℝ → ℝ) (n : ℕ) (w : H1UnitInterval) :
    fourierCoeff V n w = ⟪eigenfuncL2 V n, TauCeti.W1p.value w⟫_ℝ := by
  rw [fourierCoeff_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
    fourierCoeffL2_apply]

/-- The `n`-th basis vector of `eigenbasisL2 V hV` equals `eigenfuncL2 V n`. -/
@[simp, grind =]
theorem eigenbasisL2_apply {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    eigenbasisL2 V hV n = eigenfuncL2 V n := by
  rw [eigenbasisL2, eigenfuncL2, eigenfuncH1, dite_eq_left hV]
  exact ((spectralBundle V hV).value_eq n).symm

/-- Representation coordinates in `eigenbasisL2 V hV` coincide with `fourierCoeffL2 V n`. -/
@[simp, grind =]
theorem eigenbasisL2_repr_apply {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u : L2UnitInterval) (n : ℕ) :
    (eigenbasisL2 V hV).repr u n = fourierCoeffL2 V n u := by
  rw [HilbertBasis.repr_apply_apply, eigenbasisL2_apply, fourierCoeffL2_apply]

/-- Integral representation of `fourierCoeffL2 V n u` over `0..1`. -/
theorem fourierCoeffL2_eq_intervalIntegral (V : ℝ → ℝ) (n : ℕ) (u : L2UnitInterval) :
    fourierCoeffL2 V n u = ∫ x in (0 : ℝ)..1, eigenfunc V n x * u x := by
  rw [fourierCoeffL2_apply, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [value_ae_eq_evalH1 (eigenfuncH1 V n)] with x hx
  rw [eigenfuncL2_def, hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real, eigenfunc_apply, mul_comm]

/-- Integral representation of `fourierCoeff V n w` over `0..1`. -/
theorem fourierCoeff_eq_intervalIntegral (V : ℝ → ℝ) (n : ℕ) (w : H1UnitInterval) :
    fourierCoeff V n w =
      ∫ x in (0 : ℝ)..1, eigenfunc V n x * evalH1 w (Set.projIcc 0 1 zero_le_one x) := by
  rw [fourierCoeff_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
    fourierCoeffL2_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [value_ae_eq_evalH1 w] with x hx
  rw [hx]

/-- Strict positivity `0 < eigenval V n` for all `n : ℕ`. -/
theorem eigenval_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    0 < eigenval V n := by
  rw [eigenval, dite_eq_left hV]
  exact (spectralBundle V hV).eigval_pos n

/-- Monotonicity `Monotone (eigenval V)`. -/
theorem monotone_eigenval {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Monotone (eigenval V) := by
  intro m n hmn
  simp only [eigenval, dite_eq_left hV]
  exact (spectralBundle V hV).eigval_mono hmn

/-- Divergence `Tendsto (eigenval V) atTop atTop`. -/
theorem tendsto_eigenval_atTop {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Tendsto (eigenval V) atTop atTop := by
  have heq : eigenval V = (spectralBundle V hV).eigval := funext fun n ↦ by
    rw [eigenval, dite_eq_left hV]
  rw [heq]
  exact (spectralBundle V hV).eigval_tendsto

/-- Orthonormality of `(eigenfuncL2 V n)` in `L²(0, 1)`. -/
theorem orthonormal_eigenfuncL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Orthonormal ℝ (eigenfuncL2 V) := by
  have heq : eigenfuncL2 V = ⇑(eigenbasisL2 V hV) :=
    funext fun n ↦ (eigenbasisL2_apply hV n).symm
  rw [heq]
  exact (eigenbasisL2 V hV).orthonormal

/-- Unit `L²(0, 1)` norm of every eigenfunction `eigenfuncL2 V n`. -/
theorem norm_eigenfuncL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    ‖eigenfuncL2 V n‖ = 1 :=
  (orthonormal_eigenfuncL2 hV).1 n

/-- Orthogonality of distinct `L²(0, 1)` eigenfunctions. -/
theorem inner_eigenfuncL2_eq_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {m n : ℕ}
    (hmn : m ≠ n) : ⟪eigenfuncL2 V m, eigenfuncL2 V n⟫_ℝ = 0 :=
  (orthonormal_eigenfuncL2 hV).2 hmn

/-- Nonvanishing of `eigenfuncH1 V n`. -/
theorem eigenfuncH1_ne_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    eigenfuncH1 V n ≠ 0 := by
  intro h0
  have h1 := norm_eigenfuncL2 hV n
  rw [eigenfuncL2_def, h0, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero] at h1
  norm_num at h1

/-- Weak variational eigenvalue identity
`schrodingerForm V hV (eigenfuncH1 V n) w = eigenval V n * fourierCoeff V n w`. -/
theorem schrodingerForm_eigenfuncH1 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ)
    (w : H1UnitInterval) :
    schrodingerForm V hV (eigenfuncH1 V n) w =
      eigenval V n * ⟪eigenfuncL2 V n, TauCeti.W1p.value w⟫_ℝ := by
  simp only [eigenval, eigenfuncL2, eigenfuncH1, dite_eq_left hV]
  exact (spectralBundle V hV).weak_eq n w

/-- Self-energy of `eigenfuncH1 V n`. -/
theorem schrodingerForm_eigenfuncH1_self {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    schrodingerForm V hV (eigenfuncH1 V n) (eigenfuncH1 V n) = eigenval V n := by
  rw [schrodingerForm_eigenfuncH1 hV n, ← eigenfuncL2_def, real_inner_self_eq_norm_sq,
    norm_eigenfuncL2 hV n, one_pow, mul_one]

/-- Orthogonality of distinct eigenfunctions with respect to `schrodingerForm V hV`. -/
theorem schrodingerForm_eigenfuncH1_eq_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {m n : ℕ}
    (hmn : m ≠ n) :
    schrodingerForm V hV (eigenfuncH1 V m) (eigenfuncH1 V n) = 0 := by
  rw [schrodingerForm_eigenfuncH1 hV m, ← eigenfuncL2_def, inner_eigenfuncL2_eq_zero hV hmn,
    mul_zero]

/-- Eigenvalue lower bound `infPot V ≤ eigenval V n` for every `n : ℕ`. -/
theorem infPot_le_eigenval {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    infPot V ≤ eigenval V n := by
  have h := infPot_mul_norm_value_sq_le_schrodingerForm hV (eigenfuncH1 V n)
  rwa [← eigenfuncL2_def, norm_eigenfuncL2 hV n, one_pow, mul_one,
    schrodingerForm_eigenfuncH1_self hV n] at h

/-- `L²(0, 1)` eigenfunction expansion of any `u : L2UnitInterval`. -/
theorem hasSum_fourierCoeffL2_smul_eigenfuncL2 {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u : L2UnitInterval) :
    HasSum (fun n ↦ fourierCoeffL2 V n u • eigenfuncL2 V n) u := by
  simpa only [eigenbasisL2_repr_apply hV, eigenbasisL2_apply hV] using
    (eigenbasisL2 V hV).hasSum_repr u

/-- `L²(0, 1)` Parseval identity `HasSum (fun n ↦ (fourierCoeffL2 V n u) ^ 2) (‖u‖ ^ 2)`. -/
theorem hasSum_fourierCoeffL2_sq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u : L2UnitInterval) :
    HasSum (fun n ↦ (fourierCoeffL2 V n u) ^ 2) (‖u‖ ^ 2) := by
  have h := (eigenbasisL2 V hV).hasSum_inner_mul_inner u u
  simp only [real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun n ↦ by
    rw [eigenbasisL2_apply hV, fourierCoeffL2_apply, real_inner_comm u, sq]

/-- `L²(0, 1)` Parseval identity in `tsum` form. -/
theorem norm_sq_eq_tsum_fourierCoeffL2_sq {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u : L2UnitInterval) :
    ‖u‖ ^ 2 = ∑' n, (fourierCoeffL2 V n u) ^ 2 :=
  (hasSum_fourierCoeffL2_sq hV u).tsum_eq.symm

/-- `L²(0, 1)` Parseval identity for inner products. -/
theorem hasSum_fourierCoeffL2_mul {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u v : L2UnitInterval) :
    HasSum (fun n ↦ fourierCoeffL2 V n u * fourierCoeffL2 V n v) ⟪u, v⟫_ℝ :=
  ((eigenbasisL2 V hV).hasSum_inner_mul_inner u v).congr_fun fun n ↦ by
    rw [eigenbasisL2_apply hV, fourierCoeffL2_apply, fourierCoeffL2_apply, real_inner_comm u]

/-- Action of `fourierCoeff` on `eigenfuncH1`: Kronecker delta. -/
theorem fourierCoeff_eigenfuncH1 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (m n : ℕ) :
    fourierCoeff V m (eigenfuncH1 V n) = if m = n then 1 else 0 := by
  rw [fourierCoeff_apply, ← eigenfuncL2_def]
  by_cases hmn : m = n
  · subst hmn; simp [norm_eigenfuncL2 hV]
  · simp [hmn, inner_eigenfuncL2_eq_zero hV hmn]

/-- `H¹(0, 1)` convergence of the eigenfunction expansion of any `w : H1UnitInterval`. -/
theorem hasSum_fourierCoeff_smul_eigenfuncH1 {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (w : H1UnitInterval) :
    HasSum (fun n ↦ fourierCoeff V n w • eigenfuncH1 V n) w := by
  have hsum_form : ∀ (A : Finset ℕ),
      schrodingerForm V hV (∑ n ∈ A, fourierCoeff V n w • eigenfuncH1 V n)
        (∑ n ∈ A, fourierCoeff V n w • eigenfuncH1 V n) =
      ∑ n ∈ A, eigenval V n * (fourierCoeff V n w) ^ 2 := fun A ↦
    schrodingerForm_sum_eigen hV A (eigenval V) (eigenfuncH1 V)
      (fun n _ ↦ schrodingerForm_eigenfuncH1_self hV n)
      (fun m _ n _ hmn ↦ schrodingerForm_eigenfuncH1_eq_zero hV hmn) _
  have hbessel : ∀ s : Finset ℕ,
      ∑ n ∈ s, eigenval V n * (fourierCoeff V n w) ^ 2 ≤ schrodingerForm V hV w w := by
    intro s
    set p : H1UnitInterval := ∑ n ∈ s, fourierCoeff V n w • eigenfuncH1 V n
    have hnn : 0 ≤ schrodingerForm V hV (w - p) (w - p) :=
      (isCoercive_schrodingerForm hV).apply_self_nonneg _
    have hcross : schrodingerForm V hV p w =
        ∑ n ∈ s, eigenval V n * (fourierCoeff V n w) ^ 2 := by
      simp only [p, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [schrodingerForm_eigenfuncH1 hV n w, ← fourierCoeff_apply]; ring
    have hexp : schrodingerForm V hV (w - p) (w - p) =
        schrodingerForm V hV w w - 2 * schrodingerForm V hV p w + schrodingerForm V hV p p := by
      simp only [map_sub, sub_apply, schrodingerForm_symm hV w p]; ring
    linarith [hsum_form s]
  have hsumm : Summable (fun n ↦ eigenval V n * (fourierCoeff V n w) ^ 2) :=
    summable_of_sum_le (fun n ↦ mul_nonneg (eigenval_pos hV n).le (sq_nonneg _)) hbessel
  have hcauchy : CauchySeq (fun s : Finset ℕ ↦ ∑ n ∈ s, fourierCoeff V n w • eigenfuncH1 V n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set γ : ℝ := min 1 (infPot V)
    have hγ : 0 < γ := lt_min zero_lt_one hV.infPot_pos
    have htsum : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, eigenval V n * (fourierCoeff V n w) ^ 2)
        atTop (𝓝 (∑' n, eigenval V n * (fourierCoeff V n w) ^ 2)) := hsumm.hasSum
    rw [Metric.tendsto_atTop] at htsum
    obtain ⟨s₀, hs₀⟩ := htsum (γ * ε ^ 2 / 8) (by positivity)
    refine ⟨s₀, fun s hs t ht ↦ ?_⟩
    set u1 : H1UnitInterval := ∑ n ∈ s \ s₀, fourierCoeff V n w • eigenfuncH1 V n
    set u2 : H1UnitInterval := ∑ n ∈ t \ s₀, fourierCoeff V n w • eigenfuncH1 V n
    have hdiff_eq : (∑ n ∈ s, fourierCoeff V n w • eigenfuncH1 V n) -
        (∑ n ∈ t, fourierCoeff V n w • eigenfuncH1 V n) = u1 - u2 := by
      have h1 : (∑ n ∈ s, fourierCoeff V n w • eigenfuncH1 V n) =
          (∑ n ∈ s₀, fourierCoeff V n w • eigenfuncH1 V n) + u1 := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs]
      have h2 : (∑ n ∈ t, fourierCoeff V n w • eigenfuncH1 V n) =
          (∑ n ∈ s₀, fourierCoeff V n w • eigenfuncH1 V n) + u2 := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset ht]
      rw [h1, h2]; abel
    have hpar : schrodingerForm V hV (u1 - u2) (u1 - u2) ≤
        2 * schrodingerForm V hV u1 u1 + 2 * schrodingerForm V hV u2 u2 := by
      have hnn : 0 ≤ schrodingerForm V hV (u1 + u2) (u1 + u2) :=
        (isCoercive_schrodingerForm hV).apply_self_nonneg _
      have h1 : schrodingerForm V hV (u1 - u2) (u1 - u2) =
          schrodingerForm V hV u1 u1 - 2 * schrodingerForm V hV u1 u2 +
            schrodingerForm V hV u2 u2 := by
        simp only [map_sub, sub_apply, schrodingerForm_symm hV u2 u1]; ring
      have h2 : schrodingerForm V hV (u1 + u2) (u1 + u2) =
          schrodingerForm V hV u1 u1 + 2 * schrodingerForm V hV u1 u2 +
            schrodingerForm V hV u2 u2 := by
        simp only [map_add, add_apply, schrodingerForm_symm hV u2 u1]; ring
      linarith
    have htail : ∀ A : Finset ℕ, s₀ ⊆ A →
        ∑ n ∈ A \ s₀, eigenval V n * (fourierCoeff V n w) ^ 2 < γ * ε ^ 2 / 4 := by
      intro A hA
      have hdistA := hs₀ A hA; have hdist0 := hs₀ s₀ le_rfl
      rw [Real.dist_eq] at hdistA hdist0
      have hu : (∑ n ∈ A, eigenval V n * (fourierCoeff V n w) ^ 2) =
          (∑ n ∈ s₀, eigenval V n * (fourierCoeff V n w) ^ 2) +
          ∑ n ∈ A \ s₀, eigenval V n * (fourierCoeff V n w) ^ 2 := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hA]
      linarith [(abs_lt.mp hdistA).2, (abs_lt.mp hdist0).1]
    have hform_lt : schrodingerForm V hV (u1 - u2) (u1 - u2) < γ * ε ^ 2 := by
      rw [hsum_form (s \ s₀), hsum_form (t \ s₀)] at hpar
      linarith [htail s hs, htail t ht]
    have hcoerc := min_one_infPot_mul_norm_sq_le_schrodingerForm hV (u1 - u2)
    rw [dist_eq_norm, hdiff_eq]
    have hsq_lt : ‖u1 - u2‖ ^ 2 < ε ^ 2 := by nlinarith
    nlinarith [norm_nonneg (u1 - u2)]
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_sum : HasSum (fun n ↦ fourierCoeff V n w • eigenfuncH1 V n) u := hu
  have hval_lim : HasSum (fun n ↦ fourierCoeff V n w • eigenfuncL2 V n) (TauCeti.W1p.value u) := by
    have h1 := hu_sum.map TauCeti.W1p.valueL.toAddMonoidHom TauCeti.W1p.valueL.continuous
    have h2 : HasSum (fun n ↦ TauCeti.W1p.valueL (fourierCoeff V n w • eigenfuncH1 V n))
        (TauCeti.W1p.valueL u) := h1
    rw [TauCeti.W1p.valueL_apply] at h2
    exact h2.congr_fun fun n ↦ by rw [map_smul, TauCeti.W1p.valueL_apply, eigenfuncL2_def]
  have hval_w : HasSum (fun n ↦ fourierCoeff V n w • eigenfuncL2 V n) (TauCeti.W1p.value w) :=
    (hasSum_fourierCoeffL2_smul_eigenfuncL2 hV (TauCeti.W1p.value w)).congr_fun fun n ↦ by
      rw [fourierCoeff_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]
  exact (TauCeti.W1p.ext_value (hval_lim.unique hval_w)) ▸ hu_sum

/-- `H¹(0, 1)` energy Parseval identity:
`HasSum (fun n ↦ eigenval V n * (fourierCoeff V n w) ^ 2) (schrodingerForm V hV w w)`. -/
theorem hasSum_eigenval_mul_fourierCoeff_sq {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (w : H1UnitInterval) :
    HasSum (fun n ↦ eigenval V n * (fourierCoeff V n w) ^ 2) (schrodingerForm V hV w w) := by
  let L : H1UnitInterval →L[ℝ] ℝ := (schrodingerForm V hV).flip w
  have hmap : HasSum (fun n ↦ L (fourierCoeff V n w • eigenfuncH1 V n)) (L w) :=
    (hasSum_fourierCoeff_smul_eigenfuncH1 hV w).map L.toAddMonoidHom L.continuous
  refine hmap.congr_fun fun n ↦ ?_
  simp only [L, ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul,
    schrodingerForm_eigenfuncH1 hV n w, ← fourierCoeff_apply]
  ring

/-- `H¹(0, 1)` Rayleigh quotient lower bound. -/
theorem eigenval_zero_mul_norm_value_sq_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (w : H1UnitInterval) :
    eigenval V 0 * ‖TauCeti.W1p.value w‖ ^ 2 ≤ schrodingerForm V hV w w := by
  have hL2 : HasSum (fun n ↦ eigenval V 0 * (fourierCoeff V n w) ^ 2)
      (eigenval V 0 * ‖TauCeti.W1p.value w‖ ^ 2) :=
    ((hasSum_fourierCoeffL2_sq hV (TauCeti.W1p.value w)).mul_left (eigenval V 0)).congr_fun
      fun n ↦ by rw [fourierCoeff_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]
  exact hasSum_le (fun n ↦ mul_le_mul_of_nonneg_right (monotone_eigenval hV (Nat.zero_le n))
    (sq_nonneg _)) hL2 (hasSum_eigenval_mul_fourierCoeff_sq hV w)

/-- Upper bound `eigenval V 0 ≤ supPot V`. -/
theorem eigenval_zero_le_supPot {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    eigenval V 0 ≤ supPot V := by
  have h := eigenval_zero_mul_norm_value_sq_le hV (TauCeti.W1p.const 1)
  have hval1 : ‖TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : H1UnitInterval)‖ ^ 2 = 1 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    have hae : (TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : H1UnitInterval) : ℝ → ℝ) =ᵐ[
        volume.restrict (unitOpenInterval : Set ℝ)] fun _ ↦ (1 : ℝ) := by
      rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ 1
    rw [integral_congr_ae (hae.mono fun x hx ↦ by rw [hx])]
    simp [measureReal_def]
  have hform1 : schrodingerForm V hV (TauCeti.W1p.const 1) (TauCeti.W1p.const 1) ≤ supPot V := by
    rw [schrodingerForm_self_eq, TauCeti.W1p.gradient_const, norm_zero, zero_pow two_ne_zero,
      zero_add]
    have hae : (fun x ↦ V x * TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : H1UnitInterval) x ^ 2)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] V := by
      filter_upwards [value_ae_eq_evalH1 (TauCeti.W1p.const 1)] with x hx
      rw [hx, evalH1_const, ContinuousMap.const_apply, one_pow, mul_one]
    rw [integral_congr_ae hae]
    have hmono := integral_mono_ae
      (hV.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (μ := volume) (s := Ioo (0 : ℝ) 1) (C := supPot V) (hs := by simp))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hV.le_supPot (Ioo_subset_Icc_self hx))
    simpa [measureReal_def] using hmono
  rw [hval1, mul_one] at h
  exact h.trans hform1

/-- Strict positivity `0 < eigenfunc V 0 x` at every point `x ∈ [0, 1]`. -/
theorem eigenfunc_zero_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < eigenfunc V 0 x := by
  rw [eigenfunc_apply, Set.projIcc_of_mem zero_le_one hx, eigenfuncH1, dite_eq_left hV]
  exact (spectralBundle V hV).ground_pos ⟨x, hx⟩

/-- The ground-state eigenfunction `eigenfuncH1 V 0` belongs to `posH1Set`. -/
theorem eigenfuncH1_zero_mem_posH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    eigenfuncH1 V 0 ∈ posH1Set := fun x ↦ by
  simpa only [eigenfunc_apply, Set.projIcc_of_mem zero_le_one x.property] using
    eigenfunc_zero_pos hV x.property

end SpectralDeclarations

end Papers.arxiv_2110_11119
