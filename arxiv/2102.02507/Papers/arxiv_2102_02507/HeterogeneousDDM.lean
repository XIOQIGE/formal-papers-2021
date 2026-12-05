module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héléna Schourick, Damien Tromeur-Dervout, and Laurent Chedot, "Aitken-Schwarz heterogeneous
Domain Decomposition for EMT-TS Simulation", arXiv:2102.02507 (v1),
https://arxiv.org/abs/2102.02507. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AitkenSchwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Papers.arxiv_2102_02507.Modeling

/-!
# Heterogeneous Multi-Rate EMT–TS Schwarz Domain Decomposition (`arXiv:2102.02507`, Section 4)

Formalization of the heterogeneous multi-rate EMT–TS domain decomposition method from Section 4 of
Schourick, Tromeur-Dervout, and Chedot (*Aitken-Schwarz heterogeneous Domain Decomposition for
EMT-TS Simulation*, `arXiv:2102.02507v1`), where the TS subdomain advances by a macro step
`ΔT = m Δt` while the EMT subdomain advances over `m` micro steps gathered into a block
lower-bidiagonal system `ℍ_emt`, coupled through harmonic recombination and extraction transfer
operators and solved by additive or multiplicative heterogeneous Schwarz iteration accelerated by
Aitken's method.

## Main declarations

- **Harmonic transfer operators (Section 4, lines 785–787)**: `HetDdm.tsToEmtTransfer`,
  `HetDdm.tsToEmtTransfer_eq_phasorSignal`, `HetDdm.emtToTsFourierCoeff`,
  `HetDdm.tsToEmtTransfer_add`, `HetDdm.tsToEmtTransfer_smul`,
  `HetDdm.emtToTsFourierCoeff_orthogonality`, `HetDdm.emtToTsFourierCoeff_tsToEmtTransfer`.
- **Multi-step EMT block system `ℍ_emt` and coupling `𝔼_emt^{TS}` (lines 820–843)**:
  `HetDdm.emtBlockMatrix`, `HetDdm.emtCouplingBlockMatrix`, `HetDdm.isUnit_emtBlockMatrix_iff`,
  `HetDdm.emtBlockSystem_iff_steps`, `HetDdm.emtBlockSystem_terminal_duhamel`.
- **Additive & multiplicative heterogeneous Schwarz iterations (lines 846–852)**:
  `HetDdm.CoupledSystem`, `HetDdm.CoupledSystem.additiveStep`,
  `HetDdm.CoupledSystem.additiveStep_eq_iff`, `HetDdm.CoupledSystem.additiveErrorOp`,
  `HetDdm.CoupledSystem.additiveStep_fixed`, `HetDdm.CoupledSystem.additiveStep_sub_fixed`,
  `HetDdm.CoupledSystem.additive_iterate_sub_fixed`,
  `HetDdm.CoupledSystem.aitkenAccel_additive_exact`,
  `HetDdm.CoupledSystem.multiplicativeStep`, `HetDdm.CoupledSystem.multiplicativeStep_eq_iff`,
  `HetDdm.CoupledSystem.multiplicativeErrorOp`, `HetDdm.CoupledSystem.multiplicativeStep_fixed`,
  `HetDdm.CoupledSystem.multiplicativeStep_sub_fixed`,
  `HetDdm.CoupledSystem.multiplicative_iterate_sub_fixed`,
  `HetDdm.CoupledSystem.aitkenAccel_multiplicative_exact`,
  `HetDdm.CoupledSystem.isUnit_one_sub_multiplicativeErrorOp_iff_additive`.
- **Concrete multi-rate non-vacuity witness**: `HetDdm.exists_nondegenerate_coupledSystem`.

## Source correspondence

- `DD26_EMTTS_v1.tex`, Section 4 (``):
  - Transfer operators (lines 785–787): `HetDdm.tsToEmtTransfer`,
    `HetDdm.tsToEmtTransfer_eq_phasorSignal`, `HetDdm.emtToTsFourierCoeff`,
    `HetDdm.emtToTsFourierCoeff_tsToEmtTransfer`.
  - TS macro-step and EMT micro-step equations (lines 789–818) & gathered `(m+1)`-block system
    `ℍ_emt 𝕎_emt = 𝔼_emt^{TS} 𝕎_TS^{N+1}` (lines 820–843): `HetDdm.emtBlockMatrix`,
    `HetDdm.emtCouplingBlockMatrix`, `HetDdm.isUnit_emtBlockMatrix_iff`,
    `HetDdm.emtBlockSystem_iff_steps`, `HetDdm.emtBlockSystem_terminal_duhamel`.
  - Additive/multiplicative heterogeneous Schwarz iteration and Aitken acceleration (lines
    846–870): `HetDdm.CoupledSystem.additiveStep`, `HetDdm.CoupledSystem.additiveStep_eq_iff`,
    `HetDdm.CoupledSystem.additiveStep_sub_fixed`,
    `HetDdm.CoupledSystem.aitkenAccel_additive_exact`, `HetDdm.CoupledSystem.multiplicativeStep`,
    `HetDdm.CoupledSystem.multiplicativeStep_eq_iff`,
    `HetDdm.CoupledSystem.multiplicativeStep_sub_fixed`,
    `HetDdm.CoupledSystem.multiplicative_iterate_sub_fixed`,
    `HetDdm.CoupledSystem.aitkenAccel_multiplicative_exact`.

## Formalization notes

- Minor notational typos in Section 4 (non-substantive): line 796 labels the TS projection block
  `Θ_{emt}` instead of `Θ_{TS}` (corrected in line 850), and line 841 writes `t^{p-1}, t^p` where
  the block size is `m` (matching `w^{m-1}_{emt}, w^m_{emt}` on line 831).
-/

@[expose] public section

namespace Papers.arxiv_2102_02507.HetDdm

open Matrix

/-! ### 1. Dynamic-Phasor Recombination and Discrete Fourier Extraction Operators -/

section TransferOperators

/-- Recombination transfer operator `E_{emt}^{TS}` (Section 4, line 787): given complex harmonic
amplitudes `c : ℤ → ℂ` on a selected harmonic set `I : Finset ℤ`, evaluates the Fourier
recombination `∑ k ∈ I, c k * exp(i * k * ω₀ * t)` at fine time `t`. -/
noncomputable def tsToEmtTransfer (I : Finset ℤ) (ω₀ : ℝ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ I, c k * Complex.exp (Complex.I * ((k : ℝ) * ω₀ * t))

/-- Definitional expansion of `HetDdm.tsToEmtTransfer`. -/
theorem tsToEmtTransfer_def (I : Finset ℤ) (ω₀ : ℝ) (c : ℤ → ℂ) (t : ℝ) :
    tsToEmtTransfer I ω₀ c t = ∑ k ∈ I, c k * Complex.exp (Complex.I * ((k : ℝ) * ω₀ * t)) := rfl

/-- The harmonic recombination transfer operator `HetDdm.tsToEmtTransfer` agrees definitionally
with `LinearDae.phasorSignal` evaluated on constant harmonic envelopes. -/
theorem tsToEmtTransfer_eq_phasorSignal (I : Finset ℤ) (ω₀ : ℝ) (c : ℤ → ℂ) (t : ℝ) :
    tsToEmtTransfer I ω₀ c t = LinearDae.phasorSignal I ω₀ (fun k _ ↦ c k) t := rfl

@[simp, grind =]
theorem tsToEmtTransfer_add (I : Finset ℤ) (ω₀ : ℝ) (c₁ c₂ : ℤ → ℂ) (t : ℝ) :
    tsToEmtTransfer I ω₀ (c₁ + c₂) t =
      tsToEmtTransfer I ω₀ c₁ t + tsToEmtTransfer I ω₀ c₂ t := by
  simp [tsToEmtTransfer_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem tsToEmtTransfer_smul (I : Finset ℤ) (ω₀ : ℝ) (α : ℂ) (c : ℤ → ℂ) (t : ℝ) :
    tsToEmtTransfer I ω₀ (α • c) t = α * tsToEmtTransfer I ω₀ c t := by
  simp [tsToEmtTransfer_def, Finset.mul_sum, mul_assoc]

/-- Discrete Fourier extraction operator `E_{TS}^{emt}` (Section 4, line 785): extracts harmonic
`k : ℤ` from `N` uniform samples `u : Fin N → ℂ` over one fundamental period `T = 2π / ω₀`,
via `(1 / N) ∑ j : Fin N, u j * exp(-2π i k j / N)`. -/
noncomputable def emtToTsFourierCoeff (N : ℕ) (u : Fin N → ℂ) (k : ℤ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j : Fin N, u j * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j.1 : ℂ) / N)

/-- Definitional expansion of `HetDdm.emtToTsFourierCoeff`. -/
theorem emtToTsFourierCoeff_def (N : ℕ) (u : Fin N → ℂ) (k : ℤ) :
    emtToTsFourierCoeff N u k =
      (N : ℂ)⁻¹ * ∑ j : Fin N,
        u j * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j.1 : ℂ) / N) := rfl

/-- Discrete Fourier orthogonality over `N ≥ 1` uniform samples in one period:
`(1 / N) ∑_{j=0}^{N-1} exp(2π i d j / N) = 1` if `N ∣ d` and `0` otherwise. -/
theorem emtToTsFourierCoeff_orthogonality (N : ℕ) (hN : 0 < N) (d : ℤ) :
    (N : ℂ)⁻¹ * ∑ j : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (j.1 : ℂ) / N) =
      if ((N : ℤ) ∣ d) then 1 else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / N)
  have hsum_eq : (∑ j : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (j.1 : ℂ) / N)) =
      ∑ j ∈ Finset.range N, ζ ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (j : ℂ) / N))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hsum_eq]
  by_cases hdiv : (N : ℤ) ∣ d
  · simp only [hdiv, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdiv
    have hζ : ζ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hNc]
      rw [show ζ = Complex.exp (2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / N) from rfl,
        harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ, inv_mul_cancel₀ hNc]
  · simp only [hdiv, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdq : (d : ℂ) = (q : ℂ) * (N : ℂ) := by
        have hmul := congrArg (· * (N : ℂ)) hq
        have hlhs : 2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ) * (N : ℂ) =
            (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hNc]
        have hrhs : (q : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) =
            ((q : ℂ) * (N : ℂ)) * (2 * Real.pi * Complex.I) := by ring
        rw [hlhs, hrhs] at hmul
        exact mul_right_cancel₀ hpi hmul
      have hdqZ : d = (N : ℤ) * q :=
        Int.cast_injective (α := ℂ) (by push_cast; rw [hdq, mul_comm])
      exact hdiv ⟨q, hdqZ⟩
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hNc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ j ∈ Finset.range N, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζN, sub_self]
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne), mul_zero]

/-- **Exact Nyquist round-trip identity (`E_{TS}^{emt} ∘ E_{emt}^{TS} = id`)**: if all selected
harmonics in `I : Finset ℤ` are pairwise distinct modulo `N` (in particular whenever
`I ⊆ {k | 0 ≤ k < N}` or `I ⊆ {k | -N/2 < k ≤ N/2}`), then sampling `tsToEmtTransfer` at the `N`
uniform grid points `t_j = (2π / ω₀) * (j / N)` and applying the DFT extraction
`emtToTsFourierCoeff` recovers every harmonic amplitude `c k` (`k ∈ I`) without information loss. -/
theorem emtToTsFourierCoeff_tsToEmtTransfer (N : ℕ) (hN : 0 < N) (ω₀ : ℝ) (hω₀ : ω₀ ≠ 0)
    (I : Finset ℤ) (hNyquist : ∀ k₁ ∈ I, ∀ k₂ ∈ I, (N : ℤ) ∣ (k₁ - k₂) → k₁ = k₂)
    (c : ℤ → ℂ) {k : ℤ} (hk : k ∈ I) :
    emtToTsFourierCoeff N
        (fun j : Fin N ↦ tsToEmtTransfer I ω₀ c ((2 * Real.pi / ω₀) * ((j.1 : ℝ) / (N : ℝ)))) k =
      c k := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hωc : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀
  rw [emtToTsFourierCoeff_def]
  have hrew : (∑ j : Fin N,
      tsToEmtTransfer I ω₀ c ((2 * Real.pi / ω₀) * ((j.1 : ℝ) / (N : ℝ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j.1 : ℂ) / N)) =
      ∑ l ∈ I, c l * ∑ j : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * ((l - k : ℤ) : ℂ) * (j.1 : ℂ) / N) := by
    simp only [tsToEmtTransfer_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hNc, hωc]
    ring
  rw [hrew, Finset.mul_sum]
  rw [Finset.sum_eq_single k]
  · have horth := emtToTsFourierCoeff_orthogonality N hN (k - k)
    simp only [sub_self, dvd_zero, ↓reduceIte] at horth
    rw [sub_self, ← mul_assoc, mul_comm (N : ℂ)⁻¹ (c k), mul_assoc, horth, mul_one]
  · intro l hl hlk
    have hndiv : ¬ ((N : ℤ) ∣ (l - k)) := fun hd ↦ hlk (hNyquist l hl k hk hd)
    have horth := emtToTsFourierCoeff_orthogonality N hN (l - k)
    simp only [hndiv, ↓reduceIte] at horth
    rw [← mul_assoc, mul_comm (N : ℂ)⁻¹ (c l), mul_assoc, horth, mul_zero]
  · intro hnot; exact absurd hk hnot

end TransferOperators

/-! ### 2. Multi-Step EMT Block Lower-Bidiagonal System (`ℍ_emt` and `𝔼_emt^{TS}`) -/

section EmtBlockDefs

variable {dₑ dₜ R : Type*} [DecidableEq dₑ] [CommRing R]

/-- The `(m + 1) × (m + 1)` multi-step EMT block lower-bidiagonal matrix `ℍ_emt` (Section 4,
lines 822–830): `(0, 0)` block `I`, diagonal blocks `H_emt` at `(1..m)`, subdiagonal blocks
`-Θ_emt` at `(j+1, j)`. -/
def emtBlockMatrix (m : ℕ) (Hₑ Θₑ : Matrix dₑ dₑ R) :
    Matrix (Fin (m + 1) × dₑ) (Fin (m + 1) × dₑ) R :=
  blockLowerBidiag m Hₑ Θₑ

/-- Definitional expansion of `HetDdm.emtBlockMatrix`. -/
theorem emtBlockMatrix_def (m : ℕ) (Hₑ Θₑ : Matrix dₑ dₑ R) :
    emtBlockMatrix m Hₑ Θₑ = blockLowerBidiag m Hₑ Θₑ := rfl

/-- The `(m + 1)`-block diagonal coupling operator `𝔼_emt^{TS}` (Section 4, lines 833–840):
acts as the identity on the initial block `w⁰` and applies `E_emt^{TS}` at each micro step
`1, ..., m`. -/
def emtCouplingBlockMatrix (m : ℕ) (Eₑₜ : Matrix dₑ dₜ R) :
    Matrix (Fin (m + 1) × dₑ) (dₑ ⊕ (Fin m × dₜ)) R :=
  of fun p q ↦
    match q with
    | Sum.inl j => if p.1.1 = 0 then (1 : Matrix dₑ dₑ R) p.2 j else 0
    | Sum.inr (k, j) => if p.1 = k.succ then Eₑₜ p.2 j else 0

/-- Definitional expansion of `HetDdm.emtCouplingBlockMatrix`. -/
theorem emtCouplingBlockMatrix_def (m : ℕ) (Eₑₜ : Matrix dₑ dₜ R) :
    emtCouplingBlockMatrix m Eₑₜ =
      of fun p q ↦
        match q with
        | Sum.inl j => if p.1.1 = 0 then (1 : Matrix dₑ dₑ R) p.2 j else 0
        | Sum.inr (k, j) => if p.1 = k.succ then Eₑₜ p.2 j else 0 := rfl

end EmtBlockDefs

section EmtBlockOps

variable {dₑ dₜ R : Type*} [Fintype dₑ] [Fintype dₜ] [DecidableEq dₑ] [CommRing R]

/-- Block-diagonal right-hand side `𝔼_emt^{TS} *ᵥ (w₀, W_TS)` at block `0` equals `w₀`. -/
@[simp, grind =]
theorem emtCouplingBlockMatrix_mulVec_zero (m : ℕ) (Eₑₜ : Matrix dₑ dₜ R)
    (w₀ : dₑ → R) (W : Fin m × dₜ → R) (i : dₑ) :
    (emtCouplingBlockMatrix m Eₑₜ *ᵥ Sum.elim w₀ W) (0, i) = w₀ i := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ j : dₑ, emtCouplingBlockMatrix m Eₑₜ (0, i) (Sum.inl j) * w₀ j) = w₀ i := by
    have hone : (∑ j : dₑ, (1 : Matrix dₑ dₑ R) i j * w₀ j) = w₀ i := congrFun (one_mulVec w₀) i
    simpa [emtCouplingBlockMatrix_def] using hone
  have h2 : (∑ q : Fin m × dₜ, emtCouplingBlockMatrix m Eₑₜ (0, i) (Sum.inr q) * W q) = 0 :=
    Finset.sum_eq_zero fun ⟨k, _⟩ _ ↦ by
      simp [emtCouplingBlockMatrix_def, (Fin.succ_ne_zero k).symm]
  rw [h1, h2, add_zero]

/-- Block-diagonal right-hand side `𝔼_emt^{TS} *ᵥ (w₀, W_TS)` at micro step `k.succ` equals
`E_emt^{TS} *ᵥ W(t^{k+1})`. -/
@[simp, grind =]
theorem emtCouplingBlockMatrix_mulVec_succ (m : ℕ) (Eₑₜ : Matrix dₑ dₜ R)
    (w₀ : dₑ → R) (W : Fin m × dₜ → R) (k : Fin m) (i : dₑ) :
    (emtCouplingBlockMatrix m Eₑₜ *ᵥ Sum.elim w₀ W) (k.succ, i) =
      (Eₑₜ *ᵥ fun j ↦ W (k, j)) i := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ j : dₑ, emtCouplingBlockMatrix m Eₑₜ (k.succ, i) (Sum.inl j) * w₀ j) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [emtCouplingBlockMatrix_def]
  have h2 : (∑ q : Fin m × dₜ, emtCouplingBlockMatrix m Eₑₜ (k.succ, i) (Sum.inr q) * W q) =
      (Eₑₜ *ᵥ fun j ↦ W (k, j)) i := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · simp [emtCouplingBlockMatrix_def, mulVec, dotProduct]
    · intro b _ hbk
      exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [emtCouplingBlockMatrix_def, hbk.symm]
    · simp
  rw [h1, h2, zero_add]

/-- Invertibility of the gathered EMT block system `ℍ_emt` (for `m ≥ 1`): invertible iff the
single-step EMT matrix `H_emt` is invertible. -/
theorem isUnit_emtBlockMatrix_iff {m : ℕ} (hm : 1 ≤ m) (Hₑ Θₑ : Matrix dₑ dₑ R) :
    IsUnit (emtBlockMatrix m Hₑ Θₑ) ↔ IsUnit Hₑ :=
  isUnit_blockLowerBidiag_iff hm Hₑ Θₑ

/-- Equivalence between the gathered block system `ℍ_emt 𝕎_emt = 𝔼_emt^{TS} (w₀, W_TS)`
(lines 822–843) and the `m` individual EMT Backward Euler micro-steps (lines 805–818) with
initial condition `w⁰ = w₀`. -/
theorem emtBlockSystem_iff_steps (m : ℕ) (Hₑ Θₑ : Matrix dₑ dₑ R) (Eₑₜ : Matrix dₑ dₜ R)
    (w : Fin (m + 1) × dₑ → R) (w₀ : dₑ → R) (W : Fin m × dₜ → R) :
    emtBlockMatrix m Hₑ Θₑ *ᵥ w = emtCouplingBlockMatrix m Eₑₜ *ᵥ Sum.elim w₀ W ↔
      (fun i ↦ w (0, i)) = w₀ ∧
      ∀ k : Fin m,
        Hₑ *ᵥ (fun i ↦ w (k.succ, i)) =
          Θₑ *ᵥ (fun i ↦ w (k.castSucc, i)) + Eₑₜ *ᵥ (fun j ↦ W (k, j)) := by
  constructor
  · intro heq
    refine ⟨funext fun i ↦ ?_, fun k ↦ funext fun i ↦ ?_⟩
    · simpa [emtBlockMatrix_def, blockLowerBidiag_mulVec_zero] using congrFun heq (0, i)
    · have h := congrFun heq (k.succ, i)
      rw [emtBlockMatrix_def, blockLowerBidiag_mulVec_succ,
        emtCouplingBlockMatrix_mulVec_succ] at h
      rw [Pi.add_apply, ← h]; abel
  · rintro ⟨h0, hsteps⟩
    ext ⟨t, i⟩
    refine Fin.cases ?_ (fun k ↦ ?_) t
    · simpa [emtBlockMatrix_def, blockLowerBidiag_mulVec_zero] using congrFun h0 i
    · rw [emtBlockMatrix_def, blockLowerBidiag_mulVec_succ,
        emtCouplingBlockMatrix_mulVec_succ, hsteps k]
      simp

/-- Closed-form Duhamel expansion for the terminal micro-step state `w^m_emt` solving
`ℍ_emt 𝕎_emt = 𝔼_emt^{TS} (w₀, W_TS)`: `w^m_emt` is an affine-linear function of the macro-step
TS interface trajectory `W`. -/
theorem emtBlockSystem_terminal_duhamel (m : ℕ) (Hₑ Θₑ : Matrix dₑ dₑ R) (Eₑₜ : Matrix dₑ dₜ R)
    (hHₑ : IsUnit Hₑ) (w : Fin (m + 1) × dₑ → R) (w₀ : dₑ → R) (W : Fin m × dₜ → R)
    (heq : emtBlockMatrix m Hₑ Θₑ *ᵥ w = emtCouplingBlockMatrix m Eₑₜ *ᵥ Sum.elim w₀ W) :
    (fun i ↦ w (Fin.last m, i)) =
      (Hₑ⁻¹ * Θₑ) ^ m *ᵥ w₀ +
      ∑ j : Fin m,
        (Hₑ⁻¹ * Θₑ) ^ (m - 1 - j.1) *ᵥ (Hₑ⁻¹ *ᵥ (Eₑₜ *ᵥ fun l ↦ W (j, l))) := by
  rw [blockLowerBidiag_duhamel m Hₑ Θₑ hHₑ w
    (emtCouplingBlockMatrix m Eₑₜ *ᵥ Sum.elim w₀ W) heq (Fin.last m)]
  simp only [Fin.val_last, emtCouplingBlockMatrix_mulVec_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsucc : (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
  simp only [hsucc, emtCouplingBlockMatrix_mulVec_succ]

end EmtBlockOps

/-! ### 3. Coupled Heterogeneous EMT–TS Schwarz Iteration and Aitken Acceleration -/

/-- A coupled multi-rate heterogeneous EMT–TS macro-step system (Section 4, lines 848–852):
- TS subdomain equation: `H_TS * w_TS^{N+1} = Θ_TS * w_TS^N + E_TS^{emt} * w_emt^m`,
- EMT multi-step equation: `ℍ_emt * 𝕎_emt = 𝔼_emt^{TS} * (w₀_emt, L_recomb * w_TS^{N+1})`,
where `recomb : Matrix (Fin m × dₜ) dₜ R` is the linear harmonic recombination matrix evaluating
the TS state at the `m` fine steps `t¹, ..., t^m` and `EtsFromEmt : Matrix dₜ (Fin (m+1) × dₑ) R`
acts on the gathered EMT trajectory `𝕎_emt` (subsuming terminal extraction `w^m_emt`). -/
structure CoupledSystem (dₜ dₑ : Type*) (m : ℕ) (R : Type*)
    [Fintype dₜ] [Fintype dₑ] [DecidableEq dₜ] [DecidableEq dₑ] [CommRing R] where
  /-- TS macro-step system matrix `H_TS`. -/
  Hts : Matrix dₜ dₜ R
  /-- TS previous-step projection matrix `Θ_TS`. -/
  ThetaTs : Matrix dₜ dₜ R
  /-- EMT-to-TS coupling matrix `E_TS^{emt}` acting on the gathered EMT trajectory `𝕎_emt`. -/
  EtsFromEmt : Matrix dₜ (Fin (m + 1) × dₑ) R
  /-- EMT single micro-step system matrix `H_emt`. -/
  Hemt : Matrix dₑ dₑ R
  /-- EMT single micro-step projection matrix `Θ_emt`. -/
  ThetaEmt : Matrix dₑ dₑ R
  /-- TS-to-EMT single-step coupling matrix `E_emt^{TS}`. -/
  EemtFromTs : Matrix dₑ dₜ R
  /-- Linear harmonic recombination matrix mapping `w_TS^{N+1}` to `(W(t¹), ..., W(t^m))`. -/
  recomb : Matrix (Fin m × dₜ) dₜ R

namespace CoupledSystem

variable {dₜ dₑ R : Type*} {m : ℕ}
  [Fintype dₜ] [Fintype dₑ] [DecidableEq dₜ] [DecidableEq dₑ] [CommRing R]

/-- The TS-to-EMT gathered forcing matrix
`B_emt = 𝔼_emt^{TS} * [[0], [recomb]] : Matrix (Fin (m+1) × dₑ) dₜ R` mapping `w_TS^{N+1}` to the
RHS contribution on micro-steps `1..m`. -/
def emtForcingFromTs (sys : CoupledSystem dₜ dₑ m R) :
    Matrix (Fin (m + 1) × dₑ) dₜ R :=
  emtCouplingBlockMatrix m sys.EemtFromTs *
    of (fun q j ↦ match q with | Sum.inl _ => 0 | Sum.inr r => sys.recomb r j)

/-- The initial-condition forcing vector `b₀_emt = 𝔼_emt^{TS} *ᵥ (w₀_emt, 0)` on block `0`. -/
def emtInitRhs (sys : CoupledSystem dₜ dₑ m R) (w0Emt : dₑ → R) :
    Fin (m + 1) × dₑ → R :=
  emtCouplingBlockMatrix m sys.EemtFromTs *ᵥ Sum.elim w0Emt 0

/-- Exact coupled heterogeneous EMT–TS macro-step equations (Section 4, lines 849–852 at fixed
point `p = ∞`). -/
def IsExactSolution (sys : CoupledSystem dₜ dₑ m R) (wTsPrev : dₜ → R) (w0Emt : dₑ → R)
    (wTs : dₜ → R) (WEmt : Fin (m + 1) × dₑ → R) : Prop :=
  sys.Hts *ᵥ wTs = sys.ThetaTs *ᵥ wTsPrev + sys.EtsFromEmt *ᵥ WEmt ∧
  emtBlockMatrix m sys.Hemt sys.ThetaEmt *ᵥ WEmt =
    sys.emtInitRhs w0Emt + sys.emtForcingFromTs *ᵥ wTs

/-- Additive heterogeneous Schwarz error operator on the joint state `dₜ ⊕ (Fin (m + 1) × dₑ)`:
`P_add = [[0, H_TS⁻¹ E_TS^{emt}], [ℍ_emt⁻¹ B_emt, 0]]`. -/
noncomputable def additiveErrorOp (sys : CoupledSystem dₜ dₑ m R) :
    Matrix (dₜ ⊕ (Fin (m + 1) × dₑ)) (dₜ ⊕ (Fin (m + 1) × dₑ)) R :=
  fromBlocks 0 (sys.Hts⁻¹ * sys.EtsFromEmt)
    ((emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ * sys.emtForcingFromTs) 0

/-- Definitional expansion of `HetDdm.CoupledSystem.additiveErrorOp`. -/
theorem additiveErrorOp_def (sys : CoupledSystem dₜ dₑ m R) :
    sys.additiveErrorOp =
      fromBlocks 0 (sys.Hts⁻¹ * sys.EtsFromEmt)
        ((emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ * sys.emtForcingFromTs) 0 := rfl

/-- Constant forcing vector `c_add = (H_TS⁻¹ Θ_TS w_TS^N, ℍ_emt⁻¹ b₀_emt)` of the additive
heterogeneous Schwarz iteration. -/
noncomputable def additiveConst (sys : CoupledSystem dₜ dₑ m R)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) :
    dₜ ⊕ (Fin (m + 1) × dₑ) → R :=
  Sum.elim (sys.Hts⁻¹ *ᵥ (sys.ThetaTs *ᵥ wTsPrev))
    ((emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ *ᵥ sys.emtInitRhs w0Emt)

/-- One step of the additive heterogeneous Schwarz iteration (Section 4, lines 849–852):
`w^{p+1} = P_add *ᵥ w^p + c_add`. -/
noncomputable def additiveStep (sys : CoupledSystem dₜ dₑ m R)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R)
    (u : dₜ ⊕ (Fin (m + 1) × dₑ) → R) : dₜ ⊕ (Fin (m + 1) × dₑ) → R :=
  sys.additiveErrorOp *ᵥ u + sys.additiveConst wTsPrev w0Emt

/-- Definitional expansion of `HetDdm.CoupledSystem.additiveStep`. -/
theorem additiveStep_def (sys : CoupledSystem dₜ dₑ m R)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (u : dₜ ⊕ (Fin (m + 1) × dₑ) → R) :
    sys.additiveStep wTsPrev w0Emt u =
      sys.additiveErrorOp *ᵥ u + sys.additiveConst wTsPrev w0Emt := rfl

private theorem eq_inv_mulVec_iff {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]
    {M : Matrix n n S} (hM : IsUnit M) (x b : n → S) :
    x = M⁻¹ *ᵥ b ↔ M *ᵥ x = b := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det _).mp hM
  constructor
  · rintro rfl
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- Block-equation characterization of one additive heterogeneous Schwarz iteration step:
`(w_TS^{p+1}, 𝕎_emt^{p+1}) = T_add(w_TS^p, 𝕎_emt^p)` holds iff the TS macro-step uses `𝕎_emt^p`
and the gathered EMT micro-step system uses `w_TS^p`. -/
theorem additiveStep_eq_iff (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R)
    (wTsCur wTsNext : dₜ → R) (WEmtCur WEmtNext : Fin (m + 1) × dₑ → R) :
    Sum.elim wTsNext WEmtNext = sys.additiveStep wTsPrev w0Emt (Sum.elim wTsCur WEmtCur) ↔
      sys.Hts *ᵥ wTsNext = sys.ThetaTs *ᵥ wTsPrev + sys.EtsFromEmt *ᵥ WEmtCur ∧
      emtBlockMatrix m sys.Hemt sys.ThetaEmt *ᵥ WEmtNext =
        sys.emtInitRhs w0Emt + sys.emtForcingFromTs *ᵥ wTsCur := by
  have hBlk : IsUnit (emtBlockMatrix m sys.Hemt sys.ThetaEmt) :=
    (isUnit_emtBlockMatrix_iff hm sys.Hemt sys.ThetaEmt).mpr hEmt
  rw [additiveStep_def, additiveErrorOp_def, additiveConst, fromBlocks_mulVec]
  simp only [zero_mulVec, zero_add, add_zero]
  have hts_rhs : (sys.Hts⁻¹ * sys.EtsFromEmt) *ᵥ WEmtCur +
      sys.Hts⁻¹ *ᵥ (sys.ThetaTs *ᵥ wTsPrev) =
      sys.Hts⁻¹ *ᵥ (sys.ThetaTs *ᵥ wTsPrev + sys.EtsFromEmt *ᵥ WEmtCur) := by
    rw [← mulVec_mulVec, ← mulVec_add, add_comm (sys.EtsFromEmt *ᵥ WEmtCur)]
  have hemt_rhs : ((emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ * sys.emtForcingFromTs) *ᵥ wTsCur +
      (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ *ᵥ sys.emtInitRhs w0Emt =
      (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ *ᵥ
        (sys.emtInitRhs w0Emt + sys.emtForcingFromTs *ᵥ wTsCur) := by
    rw [← mulVec_mulVec, ← mulVec_add, add_comm (sys.emtForcingFromTs *ᵥ wTsCur)]
  constructor
  · intro h
    have h1 : wTsNext = sys.Hts⁻¹ *ᵥ (sys.ThetaTs *ᵥ wTsPrev + sys.EtsFromEmt *ᵥ WEmtCur) := by
      rw [← hts_rhs]; exact funext fun i ↦ congrFun h (Sum.inl i)
    have h2 : WEmtNext = (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ *ᵥ
        (sys.emtInitRhs w0Emt + sys.emtForcingFromTs *ᵥ wTsCur) := by
      rw [← hemt_rhs]; exact funext fun j ↦ congrFun h (Sum.inr j)
    exact ⟨(eq_inv_mulVec_iff hTs _ _).mp h1, (eq_inv_mulVec_iff hBlk _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    ext (i | j)
    · exact congrFun (((eq_inv_mulVec_iff hTs _ _).mpr h1).trans hts_rhs.symm) i
    · exact congrFun (((eq_inv_mulVec_iff hBlk _ _).mpr h2).trans hemt_rhs.symm) j

/-- Every exact coupled solution `(w_TS^*, 𝕎_emt^*)` is a fixed point of the additive heterogeneous
Schwarz iteration when `H_TS` and `H_emt` are invertible (`m ≥ 1`). -/
theorem additiveStep_fixed (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (wTs : dₜ → R) (WEmt : Fin (m + 1) × dₑ → R)
    (hsol : sys.IsExactSolution wTsPrev w0Emt wTs WEmt) :
    sys.additiveStep wTsPrev w0Emt (Sum.elim wTs WEmt) = Sum.elim wTs WEmt :=
  ((sys.additiveStep_eq_iff hm hTs hEmt wTsPrev w0Emt wTs wTs WEmt WEmt).mpr hsol).symm

/-- One-step pure linear error recurrence for the additive heterogeneous EMT–TS Schwarz iteration:
`T_add(u) - u^* = P_add *ᵥ (u - u^*)`. -/
theorem additiveStep_sub_fixed (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (wTs : dₜ → R) (WEmt : Fin (m + 1) × dₑ → R)
    (hsol : sys.IsExactSolution wTsPrev w0Emt wTs WEmt)
    (u : dₜ ⊕ (Fin (m + 1) × dₑ) → R) :
    sys.additiveStep wTsPrev w0Emt u - Sum.elim wTs WEmt =
      sys.additiveErrorOp *ᵥ (u - Sum.elim wTs WEmt) := by
  have hfix := sys.additiveStep_fixed hm hTs hEmt wTsPrev w0Emt wTs WEmt hsol
  simpa [additiveStep_def] using affineStep_iterate_sub_fixed sys.additiveErrorOp
    (sys.additiveConst wTsPrev w0Emt) (Sum.elim wTs WEmt) u hfix 1

/-- Pure linear error recurrence for the additive heterogeneous EMT–TS Schwarz iteration:
`u^{p} - u^* = P_add ^ p *ᵥ (u^0 - u^*)`. -/
theorem additive_iterate_sub_fixed (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (wTs : dₜ → R) (WEmt : Fin (m + 1) × dₑ → R)
    (hsol : sys.IsExactSolution wTsPrev w0Emt wTs WEmt)
    (u₀ : dₜ ⊕ (Fin (m + 1) × dₑ) → R) (p : ℕ) :
    (sys.additiveStep wTsPrev w0Emt)^[p] u₀ - Sum.elim wTs WEmt =
      sys.additiveErrorOp ^ p *ᵥ (u₀ - Sum.elim wTs WEmt) :=
  affineStep_iterate_sub_fixed sys.additiveErrorOp (sys.additiveConst wTsPrev w0Emt)
    (Sum.elim wTs WEmt) u₀ (sys.additiveStep_fixed hm hTs hEmt wTsPrev w0Emt wTs WEmt hsol) p

/-- Exact Aitken acceleration for the additive heterogeneous EMT–TS Schwarz iteration (Section 4,
Figure 4 right): whenever `1 - P_add` is invertible, Aitken acceleration recovers the exact coupled
solution `(w_TS^*, 𝕎_emt^*)` from any two consecutive iterates `u^p, u^{p+1}`. -/
theorem aitkenAccel_additive_exact (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (hunit : IsUnit (1 - sys.additiveErrorOp))
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (wTs : dₜ → R) (WEmt : Fin (m + 1) × dₑ → R)
    (hsol : sys.IsExactSolution wTsPrev w0Emt wTs WEmt)
    (u₀ : dₜ ⊕ (Fin (m + 1) × dₑ) → R) (p : ℕ) :
    aitkenAccel sys.additiveErrorOp
      ((sys.additiveStep wTsPrev w0Emt)^[p] u₀)
      ((sys.additiveStep wTsPrev w0Emt)^[p + 1] u₀) = Sum.elim wTs WEmt :=
  aitkenAccel_iterate_eq_fixed sys.additiveErrorOp (sys.additiveConst wTsPrev w0Emt)
    (Sum.elim wTs WEmt) u₀ (sys.additiveStep_fixed hm hTs hEmt wTsPrev w0Emt wTs WEmt hsol) hunit p

/-- Multiplicative heterogeneous Schwarz error operator (updating TS first, then EMT using the
updated TS state): `P_mult = [[0, M₁], [0, M₂ M₁]]` where `M₁ = H_TS⁻¹ E_TS^{emt}` and
`M₂ = ℍ_emt⁻¹ B_emt`. -/
noncomputable def multiplicativeErrorOp (sys : CoupledSystem dₜ dₑ m R) :
    Matrix (dₜ ⊕ (Fin (m + 1) × dₑ)) (dₜ ⊕ (Fin (m + 1) × dₑ)) R :=
  let M₁ := sys.Hts⁻¹ * sys.EtsFromEmt
  let M₂ := (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ * sys.emtForcingFromTs
  fromBlocks 0 M₁ 0 (M₂ * M₁)

/-- Definitional expansion of `HetDdm.CoupledSystem.multiplicativeErrorOp`. -/
theorem multiplicativeErrorOp_def (sys : CoupledSystem dₜ dₑ m R) :
    sys.multiplicativeErrorOp =
      fromBlocks 0 (sys.Hts⁻¹ * sys.EtsFromEmt) 0
        (((emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ * sys.emtForcingFromTs) *
          (sys.Hts⁻¹ * sys.EtsFromEmt)) := rfl

/-- Constant forcing vector for the multiplicative heterogeneous Schwarz iteration. -/
noncomputable def multiplicativeConst (sys : CoupledSystem dₜ dₑ m R)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) :
    dₜ ⊕ (Fin (m + 1) × dₑ) → R :=
  let c₁ := sys.Hts⁻¹ *ᵥ (sys.ThetaTs *ᵥ wTsPrev)
  let c₂ := (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ *ᵥ sys.emtInitRhs w0Emt
  let M₂ := (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ * sys.emtForcingFromTs
  Sum.elim c₁ (M₂ *ᵥ c₁ + c₂)

/-- One step of the multiplicative heterogeneous Schwarz iteration (Section 4, line 846). -/
noncomputable def multiplicativeStep (sys : CoupledSystem dₜ dₑ m R)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R)
    (u : dₜ ⊕ (Fin (m + 1) × dₑ) → R) : dₜ ⊕ (Fin (m + 1) × dₑ) → R :=
  sys.multiplicativeErrorOp *ᵥ u + sys.multiplicativeConst wTsPrev w0Emt

/-- Definitional expansion of `HetDdm.CoupledSystem.multiplicativeStep`. -/
theorem multiplicativeStep_def (sys : CoupledSystem dₜ dₑ m R)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (u : dₜ ⊕ (Fin (m + 1) × dₑ) → R) :
    sys.multiplicativeStep wTsPrev w0Emt u =
      sys.multiplicativeErrorOp *ᵥ u + sys.multiplicativeConst wTsPrev w0Emt := rfl

/-- Block-equation characterization of one multiplicative heterogeneous Schwarz iteration step:
`(w_TS^{p+1}, 𝕎_emt^{p+1}) = T_mult(w_TS^p, 𝕎_emt^p)` holds iff the TS macro-step uses `𝕎_emt^p`
and the gathered EMT micro-step system uses the freshly updated TS state `w_TS^{p+1}`. -/
theorem multiplicativeStep_eq_iff (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R)
    (wTsCur wTsNext : dₜ → R) (WEmtCur WEmtNext : Fin (m + 1) × dₑ → R) :
    Sum.elim wTsNext WEmtNext =
        sys.multiplicativeStep wTsPrev w0Emt (Sum.elim wTsCur WEmtCur) ↔
      sys.Hts *ᵥ wTsNext = sys.ThetaTs *ᵥ wTsPrev + sys.EtsFromEmt *ᵥ WEmtCur ∧
      emtBlockMatrix m sys.Hemt sys.ThetaEmt *ᵥ WEmtNext =
        sys.emtInitRhs w0Emt + sys.emtForcingFromTs *ᵥ wTsNext := by
  have hBlk : IsUnit (emtBlockMatrix m sys.Hemt sys.ThetaEmt) :=
    (isUnit_emtBlockMatrix_iff hm sys.Hemt sys.ThetaEmt).mpr hEmt
  let M₁ := sys.Hts⁻¹ * sys.EtsFromEmt
  let M₂ := (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ * sys.emtForcingFromTs
  let c₁ := sys.Hts⁻¹ *ᵥ (sys.ThetaTs *ᵥ wTsPrev)
  let c₂ := (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ *ᵥ sys.emtInitRhs w0Emt
  rw [multiplicativeStep_def, multiplicativeErrorOp_def, multiplicativeConst, fromBlocks_mulVec]
  simp only [zero_mulVec, zero_add]
  have hts_rhs : M₁ *ᵥ WEmtCur + c₁ =
      sys.Hts⁻¹ *ᵥ (sys.ThetaTs *ᵥ wTsPrev + sys.EtsFromEmt *ᵥ WEmtCur) := by
    dsimp [M₁, c₁]; rw [← mulVec_mulVec, ← mulVec_add, add_comm (sys.EtsFromEmt *ᵥ WEmtCur)]
  have hemt_rhs : ∀ x : dₜ → R, M₂ *ᵥ x + c₂ =
      (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ *ᵥ
        (sys.emtInitRhs w0Emt + sys.emtForcingFromTs *ᵥ x) := fun x ↦ by
    dsimp [M₂, c₂]; rw [← mulVec_mulVec, ← mulVec_add, add_comm (sys.emtForcingFromTs *ᵥ x)]
  have hcomb : (M₂ * M₁) *ᵥ WEmtCur + (M₂ *ᵥ c₁ + c₂) = M₂ *ᵥ (M₁ *ᵥ WEmtCur + c₁) + c₂ := by
    rw [← add_assoc, ← mulVec_mulVec, ← mulVec_add]
  constructor
  · intro h
    have h1 : wTsNext = M₁ *ᵥ WEmtCur + c₁ := funext fun i ↦ congrFun h (Sum.inl i)
    have h2 : WEmtNext = M₂ *ᵥ wTsNext + c₂ := by
      have h2' : WEmtNext = (M₂ * M₁) *ᵥ WEmtCur + (M₂ *ᵥ c₁ + c₂) :=
        funext fun j ↦ congrFun h (Sum.inr j)
      rw [h2', hcomb, ← h1]
    exact ⟨(eq_inv_mulVec_iff hTs _ _).mp (h1.trans hts_rhs),
      (eq_inv_mulVec_iff hBlk _ _).mp (h2.trans (hemt_rhs wTsNext))⟩
  · rintro ⟨h1, h2⟩
    have h1' : wTsNext = M₁ *ᵥ WEmtCur + c₁ :=
      ((eq_inv_mulVec_iff hTs _ _).mpr h1).trans hts_rhs.symm
    have h2' : WEmtNext = (M₂ * M₁) *ᵥ WEmtCur + (M₂ *ᵥ c₁ + c₂) := by
      rw [hcomb, ← h1']
      exact ((eq_inv_mulVec_iff hBlk _ _).mpr h2).trans (hemt_rhs wTsNext).symm
    ext (i | j)
    · exact congrFun h1' i
    · exact congrFun h2' j

/-- Every exact coupled solution `(w_TS^*, 𝕎_emt^*)` is a fixed point of the multiplicative
heterogeneous Schwarz iteration. -/
theorem multiplicativeStep_fixed (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (wTs : dₜ → R) (WEmt : Fin (m + 1) × dₑ → R)
    (hsol : sys.IsExactSolution wTsPrev w0Emt wTs WEmt) :
    sys.multiplicativeStep wTsPrev w0Emt (Sum.elim wTs WEmt) = Sum.elim wTs WEmt :=
  ((sys.multiplicativeStep_eq_iff hm hTs hEmt wTsPrev w0Emt wTs wTs WEmt WEmt).mpr hsol).symm

/-- One-step pure linear error recurrence for the multiplicative heterogeneous EMT–TS Schwarz
iteration: `T_mult(u) - u^* = P_mult *ᵥ (u - u^*)`. -/
theorem multiplicativeStep_sub_fixed (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (wTs : dₜ → R) (WEmt : Fin (m + 1) × dₑ → R)
    (hsol : sys.IsExactSolution wTsPrev w0Emt wTs WEmt)
    (u : dₜ ⊕ (Fin (m + 1) × dₑ) → R) :
    sys.multiplicativeStep wTsPrev w0Emt u - Sum.elim wTs WEmt =
      sys.multiplicativeErrorOp *ᵥ (u - Sum.elim wTs WEmt) := by
  have hfix := sys.multiplicativeStep_fixed hm hTs hEmt wTsPrev w0Emt wTs WEmt hsol
  simpa [multiplicativeStep_def] using affineStep_iterate_sub_fixed sys.multiplicativeErrorOp
    (sys.multiplicativeConst wTsPrev w0Emt) (Sum.elim wTs WEmt) u hfix 1

/-- Pure linear error recurrence for the multiplicative heterogeneous EMT–TS Schwarz iteration:
`u^{p} - u^* = P_mult ^ p *ᵥ (u^0 - u^*)`. -/
theorem multiplicative_iterate_sub_fixed (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (wTs : dₜ → R) (WEmt : Fin (m + 1) × dₑ → R)
    (hsol : sys.IsExactSolution wTsPrev w0Emt wTs WEmt)
    (u₀ : dₜ ⊕ (Fin (m + 1) × dₑ) → R) (p : ℕ) :
    (sys.multiplicativeStep wTsPrev w0Emt)^[p] u₀ - Sum.elim wTs WEmt =
      sys.multiplicativeErrorOp ^ p *ᵥ (u₀ - Sum.elim wTs WEmt) :=
  affineStep_iterate_sub_fixed sys.multiplicativeErrorOp (sys.multiplicativeConst wTsPrev w0Emt)
    (Sum.elim wTs WEmt) u₀ (sys.multiplicativeStep_fixed hm hTs hEmt wTsPrev w0Emt wTs WEmt hsol) p

/-- Pure linear error recurrence and exact Aitken acceleration for the multiplicative heterogeneous
EMT–TS Schwarz iteration. -/
theorem aitkenAccel_multiplicative_exact (sys : CoupledSystem dₜ dₑ m R) (hm : 1 ≤ m)
    (hTs : IsUnit sys.Hts) (hEmt : IsUnit sys.Hemt)
    (hunit : IsUnit (1 - sys.multiplicativeErrorOp))
    (wTsPrev : dₜ → R) (w0Emt : dₑ → R) (wTs : dₜ → R) (WEmt : Fin (m + 1) × dₑ → R)
    (hsol : sys.IsExactSolution wTsPrev w0Emt wTs WEmt)
    (u₀ : dₜ ⊕ (Fin (m + 1) × dₑ) → R) (p : ℕ) :
    aitkenAccel sys.multiplicativeErrorOp
      ((sys.multiplicativeStep wTsPrev w0Emt)^[p] u₀)
      ((sys.multiplicativeStep wTsPrev w0Emt)^[p + 1] u₀) = Sum.elim wTs WEmt :=
  aitkenAccel_iterate_eq_fixed sys.multiplicativeErrorOp (sys.multiplicativeConst wTsPrev w0Emt)
    (Sum.elim wTs WEmt) u₀ (sys.multiplicativeStep_fixed hm hTs hEmt wTsPrev w0Emt wTs WEmt hsol)
    hunit p

/-- Exact block-elimination equivalence between the Aitken invertibility conditions for the
multiplicative and additive heterogeneous Schwarz error operators: `1 - P_mult` is invertible iff
`1 - P_add` is invertible. -/
theorem isUnit_one_sub_multiplicativeErrorOp_iff_additive (sys : CoupledSystem dₜ dₑ m R) :
    IsUnit (1 - sys.multiplicativeErrorOp) ↔ IsUnit (1 - sys.additiveErrorOp) := by
  let M₂ := (emtBlockMatrix m sys.Hemt sys.ThetaEmt)⁻¹ * sys.emtForcingFromTs
  let L : Matrix (dₜ ⊕ (Fin (m + 1) × dₑ)) (dₜ ⊕ (Fin (m + 1) × dₑ)) R := fromBlocks 1 0 M₂ 1
  have hL : IsUnit L := isUnit_iff_exists_inv.mpr
    ⟨fromBlocks 1 0 (-M₂) 1, by simp [L, fromBlocks_multiply, fromBlocks_one]⟩
  have hfac : L * (1 - sys.additiveErrorOp) = 1 - sys.multiplicativeErrorOp := by
    rw [mul_sub, mul_one, additiveErrorOp_def, multiplicativeErrorOp_def]
    dsimp only [L, M₂]
    rw [fromBlocks_multiply, ← fromBlocks_one]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [← hfac]
  exact ⟨fun h ↦ isUnit_of_mul_isUnit_right h, fun h ↦ hL.mul h⟩

end CoupledSystem

/-! ### 4. Concrete Multi-Rate Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate multi-rate intended-domain DAE witness on `Fin 1 ⊕ Fin 1` (one differential and
one algebraic variable on both TS and EMT subdomains, `m = 2` EMT micro-steps per TS macro-step,
projection blocks `ThetaTs = ThetaEmt = LinearDae.emtRhsMatrix`, invertible `H_TS`, `H_emt`,
`1 - P_add`, and `1 - P_mult`, with strictly nonzero differential and algebraic exact-solution
components): verifies joint satisfiability of all hypotheses of both
`CoupledSystem.aitkenAccel_additive_exact` and `CoupledSystem.aitkenAccel_multiplicative_exact`. -/
theorem exists_nondegenerate_coupledSystem :
    ∃ (sys : CoupledSystem (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 2 ℝ)
      (wTsPrev w0Emt wTs : Fin 1 ⊕ Fin 1 → ℝ) (WEmt : Fin 3 × (Fin 1 ⊕ Fin 1) → ℝ),
      sys.ThetaTs = LinearDae.emtRhsMatrix ∧
      sys.ThetaEmt = LinearDae.emtRhsMatrix ∧
      IsUnit sys.Hts ∧ IsUnit sys.Hemt ∧
      IsUnit (1 - sys.additiveErrorOp) ∧
      IsUnit (1 - sys.multiplicativeErrorOp) ∧
      sys.IsExactSolution wTsPrev w0Emt wTs WEmt ∧
      wTs (Sum.inl 0) ≠ 0 ∧ wTs (Sum.inr 0) ≠ 0 ∧
      WEmt (Fin.last 2, Sum.inl 0) ≠ 0 ∧ WEmt (Fin.last 2, Sum.inr 0) ≠ 0 := by
  let sys : CoupledSystem (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 2 ℝ :=
    { Hts := LinearDae.emtMatrix (1 : ℝ) !![(-2 : ℝ)] !![(1 : ℝ)] !![(-1 : ℝ)] !![(1 : ℝ)]
      ThetaTs := LinearDae.emtRhsMatrix
      EtsFromEmt :=
        of fun i p ↦ if i = Sum.inl 0 ∧ p = (Fin.last 2, Sum.inl 0) then (1 : ℝ) else 0
      Hemt := LinearDae.emtMatrix (1 : ℝ) !![(0 : ℝ)] !![(1 : ℝ)] !![(-1 : ℝ)] !![(1 : ℝ)]
      ThetaEmt := LinearDae.emtRhsMatrix
      EemtFromTs := LinearDae.emtRhsMatrix
      recomb := of fun p j ↦ if p.2 = j then (1 : ℝ) else 0 }
  have hTs : IsUnit sys.Hts := by
    refine isUnit_iff_exists_inv.mpr
      ⟨fromBlocks !![(1 / 4 : ℝ)] !![(-1 / 4 : ℝ)] !![(1 / 4 : ℝ)] !![(3 / 4 : ℝ)], ?_⟩
    rw [show sys.Hts = fromBlocks (1 - (1 : ℝ) • !![(-2 : ℝ)]) !![1] !![-1] !![1] from rfl,
      fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  have hEmt : IsUnit sys.Hemt := by
    refine isUnit_iff_exists_inv.mpr
      ⟨fromBlocks !![(1 / 2 : ℝ)] !![(-1 / 2 : ℝ)] !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)], ?_⟩
    rw [show sys.Hemt = fromBlocks (1 - (1 : ℝ) • !![(0 : ℝ)]) !![1] !![-1] !![1] from rfl,
      fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  have hHts_mv : ∀ x : Fin 1 ⊕ Fin 1 → ℝ,
      (sys.Hts *ᵥ x) (Sum.inl 0) = 3 * x (Sum.inl 0) + x (Sum.inr 0) ∧
      (sys.Hts *ᵥ x) (Sum.inr 0) = -x (Sum.inl 0) + x (Sum.inr 0) := fun x ↦ by
    constructor
    · simp [sys, LinearDae.emtMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type,
        -mul_eq_mul_right_iff]; ring
    · simp [sys, LinearDae.emtMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type]
  have hHemt_mv : ∀ x : Fin 1 ⊕ Fin 1 → ℝ,
      (sys.Hemt *ᵥ x) (Sum.inl 0) = x (Sum.inl 0) + x (Sum.inr 0) ∧
      (sys.Hemt *ᵥ x) (Sum.inr 0) = -x (Sum.inl 0) + x (Sum.inr 0) := fun x ↦ by
    constructor <;> simp [sys, LinearDae.emtMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type]
  have hTheta_mv : ∀ x : Fin 1 ⊕ Fin 1 → ℝ,
      (LinearDae.emtRhsMatrix *ᵥ x) (Sum.inl 0) = x (Sum.inl 0) ∧
      (LinearDae.emtRhsMatrix *ᵥ x) (Sum.inr 0) = 0 := fun x ↦ by
    constructor <;> simp [LinearDae.emtRhsMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type]
  have hEts_mv : ∀ y : Fin 3 × (Fin 1 ⊕ Fin 1) → ℝ,
      (sys.EtsFromEmt *ᵥ y) (Sum.inl 0) = y (2, Sum.inl 0) ∧
      (sys.EtsFromEmt *ᵥ y) (Sum.inr 0) = 0 := fun y ↦ by
    constructor
    · rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]; simp [sys]
    · rw [mulVec, dotProduct]; simp [sys]
  have hforcing : ∀ x : Fin 1 ⊕ Fin 1 → ℝ,
      sys.emtForcingFromTs *ᵥ x =
        emtCouplingBlockMatrix 2 sys.EemtFromTs *ᵥ
          Sum.elim (0 : Fin 1 ⊕ Fin 1 → ℝ) (fun p : Fin 2 × (Fin 1 ⊕ Fin 1) ↦ x p.2) := fun x ↦ by
    rw [CoupledSystem.emtForcingFromTs, ← mulVec_mulVec]
    congr 1; ext (a | ⟨k, a⟩) <;> simp [sys, mulVec, dotProduct]
  have hΘTs : sys.ThetaTs = LinearDae.emtRhsMatrix := rfl
  have hΘEmt : sys.ThetaEmt = LinearDae.emtRhsMatrix := rfl
  have hEemt : sys.EemtFromTs = LinearDae.emtRhsMatrix := rfl
  let wTsPrev : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![3] ![1]
  let w0Emt : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![1]
  let wTs : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![1]
  let WEmt : Fin 3 × (Fin 1 ⊕ Fin 1) → ℝ := fun _ ↦ 1
  have hsol : sys.IsExactSolution wTsPrev w0Emt wTs WEmt := by
    refine ⟨?_, ?_⟩
    · ext (i | i) <;> (obtain rfl := Fin.eq_zero i)
      · rw [Pi.add_apply, hΘTs, (hHts_mv wTs).1, (hTheta_mv wTsPrev).1, (hEts_mv WEmt).1]
        norm_num [wTs, wTsPrev, WEmt]
      · rw [Pi.add_apply, hΘTs, (hHts_mv wTs).2, (hTheta_mv wTsPrev).2, (hEts_mv WEmt).2]
        norm_num [wTs]
    · rw [CoupledSystem.emtInitRhs, hforcing]
      ext ⟨t, i⟩
      refine Fin.cases ?_ (fun k ↦ ?_) t
      · rw [emtBlockMatrix_def, blockLowerBidiag_mulVec_zero, Pi.add_apply,
          emtCouplingBlockMatrix_mulVec_zero, emtCouplingBlockMatrix_mulVec_zero]
        rcases i with i | i <;> (obtain rfl := Fin.eq_zero i) <;> norm_num [w0Emt, WEmt]
      · rw [emtBlockMatrix_def, blockLowerBidiag_mulVec_succ, Pi.add_apply,
          emtCouplingBlockMatrix_mulVec_succ, emtCouplingBlockMatrix_mulVec_succ, hΘEmt, hEemt]
        rcases i with i | i <;> (obtain rfl := Fin.eq_zero i)
        · rw [(hHemt_mv _).1, (hTheta_mv _).1, (hTheta_mv _).1, (hTheta_mv _).1]
          norm_num [wTs, WEmt]
        · rw [(hHemt_mv _).2, (hTheta_mv _).2, (hTheta_mv _).2, (hTheta_mv _).2]
          norm_num [WEmt]
  have hunit_add : IsUnit (1 - sys.additiveErrorOp) := by
    have hBlk : IsUnit (emtBlockMatrix 2 sys.Hemt sys.ThetaEmt) :=
      (isUnit_emtBlockMatrix_iff (by norm_num) sys.Hemt sys.ThetaEmt).mpr hEmt
    have hinj : Function.Injective (1 - sys.additiveErrorOp).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hfix : sys.additiveErrorOp *ᵥ u = u := by
        change (1 - sys.additiveErrorOp) *ᵥ u = 0 at hu
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at hu; exact hu.symm
      set x := fun i ↦ u (Sum.inl i)
      set y := fun j ↦ u (Sum.inr j)
      have hu_eq : u = Sum.elim x y := by ext (i | j) <;> rfl
      rw [hu_eq, CoupledSystem.additiveErrorOp_def, fromBlocks_mulVec] at hfix
      simp only [zero_mulVec, zero_add, add_zero] at hfix
      have hx : sys.Hts *ᵥ x = sys.EtsFromEmt *ᵥ y :=
        (CoupledSystem.eq_inv_mulVec_iff hTs x _).mp <| by
          rw [mulVec_mulVec]; exact (funext fun i ↦ congrFun hfix (Sum.inl i)).symm
      have hy : emtBlockMatrix 2 sys.Hemt sys.ThetaEmt *ᵥ y = sys.emtForcingFromTs *ᵥ x :=
        (CoupledSystem.eq_inv_mulVec_iff hBlk y _).mp <| by
          rw [mulVec_mulVec]; exact (funext fun j ↦ congrFun hfix (Sum.inr j)).symm
      have hx_inl : 3 * x (Sum.inl 0) + x (Sum.inr 0) = y (2, Sum.inl 0) := by
        have h := congrFun hx (Sum.inl 0); rwa [(hHts_mv x).1, (hEts_mv y).1] at h
      have hx_inr : -x (Sum.inl 0) + x (Sum.inr 0) = 0 := by
        have h := congrFun hx (Sum.inr 0); rwa [(hHts_mv x).2, (hEts_mv y).2] at h
      have hy0 : ∀ i : Fin 1 ⊕ Fin 1, y (0, i) = 0 := fun i ↦ by
        have h := congrFun hy (0, i)
        rwa [emtBlockMatrix_def, blockLowerBidiag_mulVec_zero, hforcing,
          emtCouplingBlockMatrix_mulVec_zero] at h
      have hy_step : ∀ k : Fin 2,
          y (k.succ, Sum.inl 0) + y (k.succ, Sum.inr 0) - y (k.castSucc, Sum.inl 0) =
            x (Sum.inl 0) ∧ -y (k.succ, Sum.inl 0) + y (k.succ, Sum.inr 0) = 0 := fun k ↦ by
        constructor
        · have h := congrFun hy (k.succ, Sum.inl 0)
          rw [emtBlockMatrix_def, blockLowerBidiag_mulVec_succ, hforcing,
            emtCouplingBlockMatrix_mulVec_succ, hΘEmt, hEemt] at h
          rwa [(hHemt_mv _).1, (hTheta_mv _).1, (hTheta_mv x).1] at h
        · have h := congrFun hy (k.succ, Sum.inr 0)
          rw [emtBlockMatrix_def, blockLowerBidiag_mulVec_succ, hforcing,
            emtCouplingBlockMatrix_mulVec_succ, hΘEmt, hEemt] at h
          rwa [(hHemt_mv _).2, (hTheta_mv _).2, (hTheta_mv x).2, sub_zero] at h
      have hy0_inl : y (0, Sum.inl 0) = 0 := hy0 (Sum.inl 0)
      have hy0_inr : y (0, Sum.inr 0) = 0 := hy0 (Sum.inr 0)
      have hy1_inl : y (1, Sum.inl 0) + y (1, Sum.inr 0) - y (0, Sum.inl 0) = x (Sum.inl 0) :=
        (hy_step 0).1
      have hy1_inr : -y (1, Sum.inl 0) + y (1, Sum.inr 0) = 0 := (hy_step 0).2
      have hy2_inl : y (2, Sum.inl 0) + y (2, Sum.inr 0) - y (1, Sum.inl 0) = x (Sum.inl 0) :=
        (hy_step 1).1
      have hy2_inr : -y (2, Sum.inl 0) + y (2, Sum.inr 0) = 0 := (hy_step 1).2
      ext ((i | i) | ⟨t, i | i⟩) <;> fin_cases i
      · change x (Sum.inl 0) = 0; linarith
      · change x (Sum.inr 0) = 0; linarith
      · fin_cases t
        · exact hy0_inl
        · change y (1, Sum.inl 0) = 0; linarith
        · change y (2, Sum.inl 0) = 0; linarith
      · fin_cases t
        · exact hy0_inr
        · change y (1, Sum.inr 0) = 0; linarith
        · change y (2, Sum.inr 0) = 0; linarith
    let e := LinearEquiv.ofBijective (1 - sys.additiveErrorOp).mulVecLin
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    refine isUnit_iff_exists_inv.mpr ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_⟩
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec, one_mulVec]
    have h1 : LinearMap.toMatrix' e.symm.toLinearMap *ᵥ Pi.single j 1 = e.symm (Pi.single j 1) := by
      change Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap) (Pi.single j 1) = _
      rw [Matrix.toLin'_toMatrix']; rfl
    rw [h1]; exact e.apply_symm_apply (Pi.single j 1)
  have hunit_mult : IsUnit (1 - sys.multiplicativeErrorOp) :=
    sys.isUnit_one_sub_multiplicativeErrorOp_iff_additive.mpr hunit_add
  exact ⟨sys, wTsPrev, w0Emt, wTs, WEmt, rfl, rfl, hTs, hEmt, hunit_add, hunit_mult, hsol,
    by norm_num [wTs], by norm_num [wTs], by norm_num [WEmt], by norm_num [WEmt]⟩

end Papers.arxiv_2102_02507.HetDdm
