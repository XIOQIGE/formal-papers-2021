module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey E. Mikhailov, "Periodic Solutions in
   $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems", arXiv:2111.04170,
   https://arxiv.org/abs/2111.04170, DOI: https://doi.org/10.1007/978-3-031-07171-3_16. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04170.Convection

/-!
# Counterexamples for Intermediate Bounds in arXiv:2111.04170

This module constructs explicit, compile-verified counterexamples under standard Lean axioms for
the symbol-bound and non-solenoidal convection discrepancies in Sergey E. Mikhailov,
*Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems*
(`arXiv:2111.04170`, `stat-torus-paper5.tex`; see also
`Papers/arxiv_2111_04170/Errata5DCounterexample.lean` for the 5D Section 6 trilinear pairing
counterexample):

1. **Pressure-divergence constant `C_{pg}` (`\eqref{eq:mik24}`, lines 357–369)**:
   `erratum_mik24_constant_counterexample` exhibits a rank-one perturbed tensor in `n = 10` (`C_𝔸 =
   1/2`, `‖𝔸‖ = 3`, `|ξ|² = 10`, `F = 0`, `G = 1`) giving `‖P‖ = 102 > 12`.
2. **Velocity-divergence constant `C_{ug}` (`\eqref{eq:mik23}`, lines 353–369)**:
   `erratum_mik23_constant_counterexample` exhibits a symmetric relaxed-elliptic tensor in `n = 10`
   (`C_𝔸 = 1/2`, `‖𝔸‖ = 3`, `ξ = (1, …, 1)`, `F = 0`, `G = 1`) solving `StokesSymbolSystem` with
   `‖U‖_{ℓ²}² = 13 / (20 π²) > 8 / (20 π²) = (C_{ug} ‖G‖ / (2π |ξ|))²`.
3. **Non-solenoidal subcritical convection (`\eqref{eq:mik38}`, `\eqref{eq:mik41}`,
   lines 542–573)**:
   `erratum_mik38_41_nonsolenoidal_counterexample` refutes any quadratic `H^{1/4} → H^{-3/2}`
   bound on smooth non-solenoidal fields in `n = 2`.

## Source correspondence

* `stat-torus-paper5.tex` (`\eqref{eq:mik20}`–`\eqref{eq:mik24}`,
  `\eqref{eq:mik38}`, `\eqref{eq:mik41}`): `erratum_mik24_constant_counterexample`,
  `erratum_mik23_constant_counterexample`, `erratum_mik38_41_nonsolenoidal_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_04170

/-- Alternating sign vector `s_k = (-1)^k` on `Fin 10`. -/
@[expose] def altSignVec : Fin 10 → ℝ := fun k ↦ (-1 : ℝ) ^ (k : ℕ)

theorem altSignVec_def : altSignVec = fun k : Fin 10 ↦ (-1 : ℝ) ^ (k : ℕ) := rfl

@[simp] theorem altSignVec_apply (k : Fin 10) : altSignVec k = (-1 : ℝ) ^ (k : ℕ) := rfl

/-- Each entry of `altSignVec` squares to `1`. -/
theorem altSignVec_sq (k : Fin 10) : altSignVec k ^ 2 = 1 := by
  rw [altSignVec_apply, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Each entry of `altSignVec` has absolute value `1`. -/
theorem abs_altSignVec (k : Fin 10) : |altSignVec k| = 1 := by
  simp [altSignVec_apply]

/-- The entries of `altSignVec` sum to `0` over `Fin 10`. -/
theorem sum_altSignVec : ∑ k : Fin 10, altSignVec k = 0 := by
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    altSignVec_apply, Fin.val_zero, Fin.val_succ]
  norm_num

/-- The squared entries of `altSignVec` sum to `10` over `Fin 10`. -/
theorem sum_altSignVec_sq : ∑ k : Fin 10, altSignVec k ^ 2 = 10 := by
  have h : ∀ k : Fin 10, altSignVec k ^ 2 = 1 := altSignVec_sq
  simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

/-- Constant viscosity tensor on `ℝ¹⁰` given by the unit-shear isotropic tensor (`λ = 0`, `μ = 1`)
plus the rank-one perturbation `s_k s_α s_j s_β`. -/
@[expose] def counterexampleTensor : ViscosityTensor 10 :=
  fun k j α β ↦
    isotropicTensor 10 0 1 k j α β + altSignVec k * altSignVec α * altSignVec j * altSignVec β

theorem counterexampleTensor_def :
    counterexampleTensor = fun k j α β ↦
      isotropicTensor 10 0 1 k j α β + altSignVec k * altSignVec α * altSignVec j * altSignVec β :=
  rfl

@[simp] theorem counterexampleTensor_apply (k j α β : Fin 10) :
    counterexampleTensor k j α β =
      isotropicTensor 10 0 1 k j α β + altSignVec k * altSignVec α * altSignVec j * altSignVec β :=
  rfl

/-- `counterexampleTensor` satisfies the major and minor symmetry conditions `\eqref{eq:mik1}`. -/
theorem isSymmetric_counterexampleTensor : IsSymmetric counterexampleTensor := by
  rw [isSymmetric_def]
  intro k j α β
  have hiso := isSymmetric_isotropicTensor 10 0 1
  refine ⟨?_, ?_⟩
  · simp only [counterexampleTensor_apply, hiso.swap_outer k j α β]
    ring
  · simp only [counterexampleTensor_apply, hiso.swap_inner k j α β]
    ring

/-- `counterexampleTensor` satisfies the relaxed ellipticity condition `\eqref{eq:mik2}` with
constant `C_𝔸 = 1 / 2`. -/
theorem isRelaxedElliptic_counterexampleTensor :
    IsRelaxedElliptic counterexampleTensor (1 / 2) := by
  rw [isRelaxedElliptic_def]
  refine ⟨by norm_num, fun ζ hsymm htrace ↦ ?_⟩
  have hiso := (isRelaxedElliptic_isotropicTensor 10 0 zero_lt_one).bound hsymm htrace
  have hconst : (1 / (1 / 2 : ℝ)) = 1 / (1 / (2 * 1 : ℝ)) := by norm_num
  rw [hconst]
  have hsplit :
      (∑ k : Fin 10, ∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
        counterexampleTensor k j α β * ζ k α * ζ j β) =
        (∑ k : Fin 10, ∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
          isotropicTensor 10 0 1 k j α β * ζ k α * ζ j β) +
          ∑ k : Fin 10, ∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
            (altSignVec k * altSignVec α * altSignVec j * altSignVec β) * ζ k α * ζ j β := by
    simp only [counterexampleTensor_apply, add_mul, Finset.sum_add_distrib]
  have hrank1 :
      (∑ k : Fin 10, ∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
        (altSignVec k * altSignVec α * altSignVec j * altSignVec β) * ζ k α * ζ j β) =
        (∑ k : Fin 10, ∑ α : Fin 10, altSignVec k * altSignVec α * ζ k α) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hsplit, hrank1]
  exact le_add_of_le_of_nonneg hiso (sq_nonneg _)

/-- The entrywise maximum norm `tensorNorm counterexampleTensor` equals `3`. -/
theorem tensorNorm_counterexampleTensor : tensorNorm counterexampleTensor = 3 := by
  refine le_antisymm ?_ ?_
  · refine tensorNorm_le (by norm_num) fun k j α β ↦ ?_
    rw [counterexampleTensor_apply]
    refine (abs_add_le _ _).trans ?_
    have hiso_le : |isotropicTensor 10 0 1 k j α β| ≤ 2 := by
      rw [isotropicTensor_def]
      split_ifs <;> norm_num
    have hpert_eq :
        |altSignVec k * altSignVec α * altSignVec j * altSignVec β| = 1 := by
      simp only [abs_mul, abs_altSignVec, mul_one]
    linarith
  · have h0 := abs_apply_le_tensorNorm counterexampleTensor 0 0 0 0
    have hval : counterexampleTensor 0 0 0 0 = 3 := by
      simp only [counterexampleTensor_apply, isotropicTensor_def, altSignVec_apply, Fin.val_zero,
        pow_zero, ↓reduceIte]
      norm_num
    rw [hval, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h0
    exact h0

/-- Nonzero integer wavevector `ξ_k = (-1)^k` in `ℤ¹⁰`. -/
@[expose] def counterexampleMode : Fin 10 → ℤ := fun k ↦ (-1 : ℤ) ^ (k : ℕ)

theorem counterexampleMode_def : counterexampleMode = fun k : Fin 10 ↦ (-1 : ℤ) ^ (k : ℕ) := rfl

@[simp] theorem counterexampleMode_apply (k : Fin 10) :
    counterexampleMode k = (-1 : ℤ) ^ (k : ℕ) :=
  rfl

/-- `counterexampleMode` is nonzero (`ξ ∈ ℤ̇¹⁰`). -/
theorem counterexampleMode_ne_zero : counterexampleMode ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- Real cast of `counterexampleMode k` equals `altSignVec k`. -/
theorem counterexampleMode_cast_real (k : Fin 10) :
    (counterexampleMode k : ℝ) = altSignVec k := by
  simp [counterexampleMode_apply, altSignVec_apply]

/-- Complex cast of `counterexampleMode k` equals `(altSignVec k : ℂ)`. -/
theorem counterexampleMode_cast_complex (k : Fin 10) :
    (counterexampleMode k : ℂ) = (altSignVec k : ℂ) := by
  exact_mod_cast counterexampleMode_cast_real k

/-- Squared Euclidean norm `|ξ|² = 10` of `counterexampleMode`. -/
theorem intNormSq_counterexampleMode : intNormSq counterexampleMode = 10 := by
  rw [intNormSq_def]
  simp only [counterexampleMode_cast_real, sum_altSignVec_sq]

/-- Zero forcing Fourier mode `F = 0` in `ℂ¹⁰`. -/
@[expose] def counterexampleForce : Fin 10 → ℂ := fun _ ↦ 0

theorem counterexampleForce_def : counterexampleForce = fun _ ↦ 0 := rfl

@[simp] theorem counterexampleForce_apply (k : Fin 10) : counterexampleForce k = 0 := rfl

/-- Unit divergence Fourier mode `G = 1` in `ℂ`. -/
@[expose] def counterexampleDiv : ℂ := 1

theorem counterexampleDiv_def : counterexampleDiv = 1 := rfl

/-- Velocity Fourier mode `U_j = s_j / (20 π i)` solving `\eqref{eq:mik20}`–`\eqref{eq:mik21}`. -/
@[expose] def counterexampleVelocity : Fin 10 → ℂ :=
  fun k ↦ (altSignVec k : ℂ) / (20 * Real.pi * Complex.I)

theorem counterexampleVelocity_def :
    counterexampleVelocity = fun k ↦ (altSignVec k : ℂ) / (20 * Real.pi * Complex.I) :=
  rfl

@[simp] theorem counterexampleVelocity_apply (k : Fin 10) :
    counterexampleVelocity k = (altSignVec k : ℂ) / (20 * Real.pi * Complex.I) :=
  rfl

/-- Pressure Fourier mode `P = 102` solving `\eqref{eq:mik20}`–`\eqref{eq:mik21}`. -/
@[expose] def counterexamplePressure : ℂ := 102

theorem counterexamplePressure_def : counterexamplePressure = 102 := rfl

private theorem sum_altSignVec_sq_complex :
    ∑ k : Fin 10, (altSignVec k : ℂ) ^ 2 = 10 := by
  have h : ((∑ k : Fin 10, altSignVec k ^ 2 : ℝ) : ℂ) = (10 : ℂ) := by
    exact_mod_cast sum_altSignVec_sq
  simpa using h

private theorem tensor_contraction_counterexample (k : Fin 10) :
    (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
      (counterexampleTensor k j α β : ℂ) * (altSignVec α : ℂ) * (altSignVec β : ℂ) *
        (altSignVec j : ℂ)) =
      1020 * (altSignVec k : ℂ) := by
  have hterm (j α β : Fin 10) :
      (counterexampleTensor k j α β : ℂ) * (altSignVec α : ℂ) * (altSignVec β : ℂ) *
        (altSignVec j : ℂ) =
        (if α = j then if β = k then (altSignVec α : ℂ) * (altSignVec β : ℂ) * (altSignVec j : ℂ)
          else 0 else 0) +
        (if α = β then if k = j then (altSignVec α : ℂ) * (altSignVec β : ℂ) * (altSignVec j : ℂ)
          else 0 else 0) +
        (altSignVec k : ℂ) * (altSignVec α : ℂ) ^ 2 * (altSignVec β : ℂ) ^ 2 *
          (altSignVec j : ℂ) ^ 2 := by
    simp only [counterexampleTensor_apply, isotropicTensor_def, Complex.ofReal_add,
      Complex.ofReal_mul]
    split_ifs <;> simp <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 :
      (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
        if α = j then if β = k then (altSignVec α : ℂ) * (altSignVec β : ℂ) * (altSignVec j : ℂ)
          else 0 else 0) =
        10 * (altSignVec k : ℂ) := by
    have h1a :
        (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
          if α = j then if β = k then (altSignVec α : ℂ) * (altSignVec β : ℂ) * (altSignVec j : ℂ)
            else 0 else 0) =
          ∑ j : Fin 10, (altSignVec j : ℂ) * (altSignVec k : ℂ) * (altSignVec j : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hb (α : Fin 10) :
          (∑ β : Fin 10, if α = j then if β = k then
            (altSignVec α : ℂ) * (altSignVec β : ℂ) * (altSignVec j : ℂ) else 0 else 0) =
            if j = α then (altSignVec α : ℂ) * (altSignVec k : ℂ) * (altSignVec j : ℂ) else 0 := by
        by_cases h : α = j
        · subst h; simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        · have hne : j ≠ α := Ne.symm h
          simp [h, hne]
      calc
        (∑ α : Fin 10, ∑ β : Fin 10, if α = j then if β = k then
            (altSignVec α : ℂ) * (altSignVec β : ℂ) * (altSignVec j : ℂ) else 0 else 0) =
            ∑ α : Fin 10,
              if j = α then (altSignVec α : ℂ) * (altSignVec k : ℂ) * (altSignVec j : ℂ) else 0 :=
          Finset.sum_congr rfl fun α _ ↦ hb α
        _ = (altSignVec j : ℂ) * (altSignVec k : ℂ) * (altSignVec j : ℂ) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1a]
    have hsq :
        (∑ j : Fin 10, (altSignVec j : ℂ) * (altSignVec k : ℂ) * (altSignVec j : ℂ)) =
          (∑ j : Fin 10, (altSignVec j : ℂ) ^ 2) * (altSignVec k : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq, sum_altSignVec_sq_complex]
  have h2 :
      (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
        if α = β then if k = j then (altSignVec α : ℂ) * (altSignVec β : ℂ) * (altSignVec j : ℂ)
          else 0 else 0) =
        10 * (altSignVec k : ℂ) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsq :
        (∑ j : Fin 10, ∑ α : Fin 10,
          if k = j then (altSignVec α : ℂ) * (altSignVec α : ℂ) * (altSignVec j : ℂ) else 0) =
          (∑ α : Fin 10, (altSignVec α : ℂ) ^ 2) * (altSignVec k : ℂ) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hsq, sum_altSignVec_sq_complex]
  have h3 :
      (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
        (altSignVec k : ℂ) * (altSignVec α : ℂ) ^ 2 * (altSignVec β : ℂ) ^ 2 *
          (altSignVec j : ℂ) ^ 2) =
        1000 * (altSignVec k : ℂ) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_altSignVec_sq_complex]
    ring
  rw [h1, h2, h3]
  ring

/-- `(counterexampleVelocity, counterexamplePressure)` satisfies the momentum Fourier symbol
equation `\eqref{eq:mik20}` at `ξ = counterexampleMode` with zero forcing `counterexampleForce`. -/
theorem counterexample_stokes_momentum (k : Fin 10) :
    (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
      (4 * Real.pi ^ 2 : ℂ) * (counterexampleMode α : ℂ) *
        (counterexampleTensor k j α β : ℂ) * (counterexampleMode β : ℂ) *
        counterexampleVelocity j) +
      (2 * Real.pi : ℂ) * Complex.I * (counterexampleMode k : ℂ) * counterexamplePressure =
      counterexampleForce k := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hfactor :
      (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
        (4 * Real.pi ^ 2 : ℂ) * (counterexampleMode α : ℂ) *
          (counterexampleTensor k j α β : ℂ) * (counterexampleMode β : ℂ) *
          counterexampleVelocity j) =
        ((4 * Real.pi ^ 2 : ℂ) / (20 * Real.pi * Complex.I)) *
          ∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
            (counterexampleTensor k j α β : ℂ) * (altSignVec α : ℂ) * (altSignVec β : ℂ) *
              (altSignVec j : ℂ) := by
    simp only [counterexampleMode_cast_complex, counterexampleVelocity_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hfactor, tensor_contraction_counterexample k, counterexamplePressure_def,
    counterexampleMode_cast_complex, counterexampleForce_apply]
  field_simp [hpi, hI]
  rw [Complex.I_sq]
  ring

/-- `counterexampleVelocity` satisfies the divergence Fourier symbol equation `\eqref{eq:mik21}`
at `ξ = counterexampleMode` with `counterexampleDiv = 1`. -/
theorem counterexample_stokes_div :
    (∑ j : Fin 10, (2 * Real.pi : ℂ) * Complex.I * (counterexampleMode j : ℂ) *
      counterexampleVelocity j) = counterexampleDiv := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hterm (j : Fin 10) :
      (2 * Real.pi : ℂ) * Complex.I * (counterexampleMode j : ℂ) * counterexampleVelocity j =
        ((2 * Real.pi : ℂ) * Complex.I / (20 * Real.pi * Complex.I)) *
          (altSignVec j : ℂ) ^ 2 := by
    simp only [counterexampleMode_cast_complex, counterexampleVelocity_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_altSignVec_sq_complex, counterexampleDiv_def]
  field_simp [hpi, hI]
  norm_num

/-- **Counterexample to `\eqref{eq:mik24}`**: with `C_𝔸 = 1 / 2` and
`‖𝔸‖ = tensorNorm counterexampleTensor = 3`, the paper's stated constants
`C_{pf} = 1 + 2 C_𝔸 ‖𝔸‖ = 4` and `C_{pg} = ‖𝔸‖ (1 + 2 C_𝔸 ‖𝔸‖) = 12` give an upper bound of
`4 · 0 + 12 · 1 = 12` for `(F, G) = (0, 1)`, whereas `‖P‖ = 102`. -/
theorem erratum_mik24_constant_counterexample :
    let cA : ℝ := 1 / 2
    let normA : ℝ := tensorNorm counterexampleTensor
    let cPf : ℝ := 1 + 2 * cA * normA
    let cPg : ℝ := normA * (1 + 2 * cA * normA)
    ¬ (‖counterexamplePressure‖ ≤
        cPf * (0 / (2 * Real.pi * Real.sqrt (intNormSq counterexampleMode))) +
          cPg * ‖counterexampleDiv‖) := by
  dsimp only
  rw [tensorNorm_counterexampleTensor, counterexamplePressure_def, counterexampleDiv_def]
  norm_num

/-! ### 1b. Counterexample to the Velocity-Divergence Constant `C_{ug}` (`\eqref{eq:mik23}`) -/

/-- Constant viscosity tensor on `ℝ¹⁰` refuting the literal `\eqref{eq:mik23}` bound:
`a_{kj}^{αβ} = (δ_{αj} δ_{βk} + δ_{αβ} δ_{kj}) + ((s_k + s_α) / 2) δ_{jβ}`. -/
@[expose] def counterexampleVelTensor : ViscosityTensor 10 :=
  fun k j α β ↦
    isotropicTensor 10 0 1 k j α β +
      ((altSignVec k + altSignVec α) / 2) * (if j = β then 1 else 0)

theorem counterexampleVelTensor_def :
    counterexampleVelTensor = fun k j α β ↦
      isotropicTensor 10 0 1 k j α β +
        ((altSignVec k + altSignVec α) / 2) * (if j = β then 1 else 0) :=
  rfl

@[simp] theorem counterexampleVelTensor_apply (k j α β : Fin 10) :
    counterexampleVelTensor k j α β =
      isotropicTensor 10 0 1 k j α β +
        ((altSignVec k + altSignVec α) / 2) * (if j = β then 1 else 0) :=
  rfl

/-- `counterexampleVelTensor` satisfies the symmetry conditions `\eqref{eq:mik1}`. -/
theorem isSymmetric_counterexampleVelTensor : IsSymmetric counterexampleVelTensor := by
  rw [isSymmetric_def]
  intro k j α β
  have hiso := isSymmetric_isotropicTensor 10 0 1
  refine ⟨?_, ?_⟩
  · simp only [counterexampleVelTensor_apply, hiso.swap_outer k j α β]
    ring
  · simp only [counterexampleVelTensor_apply, hiso.swap_inner k j α β, eq_comm]

/-- `counterexampleVelTensor` satisfies relaxed ellipticity `\eqref{eq:mik2}` with
`C_𝔸 = 1 / 2` (the perturbation pairs with `Matrix.trace ζ = 0`). -/
theorem isRelaxedElliptic_counterexampleVelTensor :
    IsRelaxedElliptic counterexampleVelTensor (1 / 2) := by
  rw [isRelaxedElliptic_def]
  refine ⟨by norm_num, fun ζ hsymm htrace ↦ ?_⟩
  have hiso := (isRelaxedElliptic_isotropicTensor 10 0 zero_lt_one).bound hsymm htrace
  have hconst : (1 / (1 / 2 : ℝ)) = 1 / (1 / (2 * 1 : ℝ)) := by norm_num
  rw [hconst]
  have hsplit :
      (∑ k : Fin 10, ∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
        counterexampleVelTensor k j α β * ζ k α * ζ j β) =
        (∑ k : Fin 10, ∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
          isotropicTensor 10 0 1 k j α β * ζ k α * ζ j β) +
          ∑ k : Fin 10, ∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
            (((altSignVec k + altSignVec α) / 2) * (if j = β then 1 else 0)) *
              ζ k α * ζ j β := by
    simp only [counterexampleVelTensor_apply, add_mul, Finset.sum_add_distrib]
  have hpert :
      (∑ k : Fin 10, ∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
        (((altSignVec k + altSignVec α) / 2) * (if j = β then 1 else 0)) *
          ζ k α * ζ j β) = 0 := by
    have hinner (k j α : Fin 10) :
        (∑ β : Fin 10,
          (((altSignVec k + altSignVec α) / 2) * (if j = β then (1 : ℝ) else 0)) *
            ζ k α * ζ j β) =
          (((altSignVec k + altSignVec α) / 2) * ζ k α) * ζ j j := by
      have hterm (β : Fin 10) :
          (((altSignVec k + altSignVec α) / 2) * (if j = β then (1 : ℝ) else 0)) *
              ζ k α * ζ j β =
            if j = β then ((altSignVec k + altSignVec α) / 2) * ζ k α * ζ j β else 0 := by
        split_ifs <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    have htr : ∑ j : Fin 10, ζ j j = 0 := by simpa [Matrix.trace, Matrix.diag] using htrace
    have hfact :
        (∑ k : Fin 10, ∑ j : Fin 10, ∑ α : Fin 10,
          (((altSignVec k + altSignVec α) / 2) * ζ k α) * ζ j j) =
          (∑ k : Fin 10, ∑ α : Fin 10, ((altSignVec k + altSignVec α) / 2) * ζ k α) *
            ∑ j : Fin 10, ζ j j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfact, htr, mul_zero]
  rw [hsplit, hpert, add_zero]
  exact hiso

/-- The entrywise maximum norm `tensorNorm counterexampleVelTensor` equals `3`. -/
theorem tensorNorm_counterexampleVelTensor : tensorNorm counterexampleVelTensor = 3 := by
  refine le_antisymm ?_ ?_
  · refine tensorNorm_le (by norm_num) fun k j α β ↦ ?_
    rw [counterexampleVelTensor_apply]
    refine (abs_add_le _ _).trans ?_
    have hiso_le : |isotropicTensor 10 0 1 k j α β| ≤ 2 := by
      rw [isotropicTensor_def]
      split_ifs <;> norm_num
    have hpert_le : |((altSignVec k + altSignVec α) / 2) * (if j = β then (1 : ℝ) else 0)| ≤ 1 := by
      rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have h1 : |altSignVec k + altSignVec α| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_altSignVec, abs_altSignVec]; norm_num
      have h2 : |(if j = β then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      nlinarith [abs_nonneg (altSignVec k + altSignVec α),
        abs_nonneg (if j = β then (1 : ℝ) else 0)]
    linarith
  · have h0 := abs_apply_le_tensorNorm counterexampleVelTensor 0 0 0 0
    have hval : counterexampleVelTensor 0 0 0 0 = 3 := by
      simp only [counterexampleVelTensor_apply, isotropicTensor_def, altSignVec_apply, Fin.val_zero,
        pow_zero, ↓reduceIte]
      norm_num
    rw [hval, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h0
    exact h0

/-- All-ones nonzero wavevector `ξ = (1, …, 1)` in `ℤ¹⁰`. -/
@[expose] def onesMode : Fin 10 → ℤ := fun _ ↦ 1

@[simp] theorem onesMode_apply (j : Fin 10) : onesMode j = 1 := rfl

theorem onesMode_ne_zero : onesMode ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

theorem intNormSq_onesMode : intNormSq onesMode = 10 := by
  simp [intNormSq_def]

/-- Exact velocity Fourier mode `U_j = 1 / (20 π i) - s_j / (4 π i)` for the `\eqref{eq:mik23}`
counterexample. -/
@[expose] def velCounterexampleVelocity : Fin 10 → ℂ :=
  fun j ↦ 1 / (20 * Real.pi * Complex.I) - (altSignVec j : ℂ) / (4 * Real.pi * Complex.I)

@[simp] theorem velCounterexampleVelocity_apply (j : Fin 10) :
    velCounterexampleVelocity j =
      1 / (20 * Real.pi * Complex.I) - (altSignVec j : ℂ) / (4 * Real.pi * Complex.I) :=
  rfl

/-- Exact pressure Fourier mode `P = 2` for the `\eqref{eq:mik23}` counterexample. -/
@[expose] def velCounterexamplePressure : ℂ := 2

private lemma sum_velCounterexampleVelocity :
    ∑ j : Fin 10, velCounterexampleVelocity j = 1 / (2 * Real.pi * Complex.I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hsum_alt : ∑ j : Fin 10, (altSignVec j : ℂ) = 0 := by
    have h : ((∑ j : Fin 10, altSignVec j : ℝ) : ℂ) = (0 : ℂ) := by
      exact_mod_cast sum_altSignVec
    simpa using h
  simp only [velCounterexampleVelocity_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hsum_alt, zero_div,
    sub_zero]
  field_simp [hpi, hI]
  norm_num

/-- `(velCounterexampleVelocity, velCounterexamplePressure)` solves `StokesSymbolSystem` for
`counterexampleVelTensor` at `ξ = onesMode` with `F = 0` and `G = 1`. -/
theorem stokesSymbolSystem_velCounterexample :
    StokesSymbolSystem counterexampleVelTensor onesMode velCounterexampleVelocity
      velCounterexamplePressure counterexampleForce counterexampleDiv := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hsum_alt : ∑ α : Fin 10, (altSignVec α : ℂ) = 0 := by
    have h : ((∑ α : Fin 10, altSignVec α : ℝ) : ℂ) = (0 : ℂ) := by
      exact_mod_cast sum_altSignVec
    simpa using h
  rw [stokesSymbolSystem_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hvisc :
        (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
          (4 * Real.pi ^ 2 : ℂ) * (onesMode α : ℂ) * (counterexampleVelTensor k j α β : ℂ) *
            (onesMode β : ℂ) * velCounterexampleVelocity j) =
          -((4 * Real.pi : ℂ) * Complex.I) := by
      have hterm (j α β : Fin 10) :
          (4 * Real.pi ^ 2 : ℂ) * (onesMode α : ℂ) * (counterexampleVelTensor k j α β : ℂ) *
              (onesMode β : ℂ) * velCounterexampleVelocity j =
            (4 * Real.pi ^ 2 : ℂ) *
              (((if α = j then if β = k then velCounterexampleVelocity j else 0 else 0) +
                (if α = β then if k = j then velCounterexampleVelocity j else 0 else 0)) +
                ((altSignVec k + altSignVec α : ℂ) / 2) *
                  (if j = β then velCounterexampleVelocity j else 0)) := by
        simp only [counterexampleVelTensor_apply, isotropicTensor_def, onesMode_apply, Int.cast_one,
          mul_one, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        split_ifs <;> (simp only [Complex.ofReal_zero, Complex.ofReal_one]; ring)
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 :
          (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
            if α = j then if β = k then velCounterexampleVelocity j else 0 else 0) =
            1 / (2 * Real.pi * Complex.I) := by
        have h1a (j α : Fin 10) :
            (∑ β : Fin 10,
              if α = j then if β = k then velCounterexampleVelocity j else 0 else 0) =
              if j = α then velCounterexampleVelocity j else 0 := by
          by_cases h : α = j
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [h1a]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact sum_velCounterexampleVelocity
      have h2 :
          (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
            if α = β then if k = j then velCounterexampleVelocity j else 0 else 0) =
            10 * velCounterexampleVelocity k := by
        have h2a (j α : Fin 10) :
            (∑ β : Fin 10,
              if α = β then if k = j then velCounterexampleVelocity j else 0 else 0) =
              if k = j then velCounterexampleVelocity j else 0 := by
          simp
        simp_rw [h2a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Nat.cast_ofNat]
      have h3 :
          (∑ j : Fin 10, ∑ α : Fin 10, ∑ β : Fin 10,
            ((altSignVec k + altSignVec α : ℂ) / 2) *
              (if j = β then velCounterexampleVelocity j else 0)) =
            5 * (altSignVec k : ℂ) / (2 * Real.pi * Complex.I) := by
        have h3a (j α : Fin 10) :
            (∑ β : Fin 10,
              ((altSignVec k + altSignVec α : ℂ) / 2) *
                (if j = β then velCounterexampleVelocity j else 0)) =
              ((altSignVec k + altSignVec α : ℂ) / 2) * velCounterexampleVelocity j := by
          have hite (β : Fin 10) :
              ((altSignVec k + altSignVec α : ℂ) / 2) *
                (if j = β then velCounterexampleVelocity j else 0) =
                if j = β then
                  ((altSignVec k + altSignVec α : ℂ) / 2) * velCounterexampleVelocity j
                else 0 := by
            split_ifs <;> ring
          simp_rw [hite]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp_rw [h3a, ← Finset.sum_mul]
        have hα : (∑ α : Fin 10, ((altSignVec k + altSignVec α : ℂ) / 2)) =
            5 * (altSignVec k : ℂ) := by
          simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hsum_alt, zero_div, add_zero]
          ring
        simp_rw [hα]
        rw [← Finset.mul_sum, sum_velCounterexampleVelocity]
        ring
      rw [h1, h2, h3, velCounterexampleVelocity_apply]
      field_simp [hpi, hI]
      rw [Complex.I_sq]
      ring
    dsimp only [velCounterexamplePressure]
    rw [hvisc, onesMode_apply, counterexampleForce_apply]
    ring
  · simp only [onesMode_apply, Int.cast_one, mul_one, ← Finset.mul_sum,
      sum_velCounterexampleVelocity, counterexampleDiv_def]
    field_simp [hpi, hI]

/-- **Counterexample to `\eqref{eq:mik23}`**: with `C_𝔸 = 1 / 2` and `‖𝔸‖ = 3`, the literal
constant `C_{ug} = 1 + 2 C_𝔸 ‖𝔸‖ = 4` fails for `counterexampleVelTensor` at `ξ = (1, …, 1)`
(`|ξ|² = 10`, `F = 0`, `G = 1`), where `‖stokesSymbolSolU‖_{ℓ²}² = 13 / (20 π²) > 8 / (20 π²)`. -/
theorem erratum_mik23_constant_counterexample :
    let cA : ℝ := 1 / 2
    let normA : ℝ := tensorNorm counterexampleVelTensor
    let cUf : ℝ := 2 * cA
    let cUg : ℝ := 1 + 2 * cA * normA
    let U := stokesSymbolSolU counterexampleVelTensor
      isSymmetric_counterexampleVelTensor isRelaxedElliptic_counterexampleVelTensor
      onesMode_ne_zero counterexampleForce counterexampleDiv
    ¬ (Real.sqrt (∑ j : Fin 10, ‖U j‖ ^ 2) ≤
        cUf * (Real.sqrt (∑ k : Fin 10, ‖counterexampleForce k‖ ^ 2) /
            ((2 * Real.pi) ^ 2 * intNormSq onesMode)) +
          cUg * (‖counterexampleDiv‖ / (2 * Real.pi * Real.sqrt (intNormSq onesMode)))) := by
  dsimp only
  have huniq := stokesSymbolSystem_unique isSymmetric_counterexampleVelTensor
    isRelaxedElliptic_counterexampleVelTensor onesMode_ne_zero
    stokesSymbolSystem_velCounterexample
  rw [← huniq.1, tensorNorm_counterexampleVelTensor, intNormSq_onesMode, counterexampleDiv_def]
  have hforce : (∑ k : Fin 10, ‖counterexampleForce k‖ ^ 2) = 0 := by simp
  rw [hforce, Real.sqrt_zero, zero_div, mul_zero, zero_add, norm_one]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlhs_sq : ∑ j : Fin 10, ‖velCounterexampleVelocity j‖ ^ 2 = 13 / (20 * Real.pi ^ 2) := by
    have hterm (j : Fin 10) :
        ‖velCounterexampleVelocity j‖ ^ 2 =
          (1 - 5 * altSignVec j) ^ 2 / (400 * Real.pi ^ 2) := by
      have heq : velCounterexampleVelocity j =
          ((1 - 5 * altSignVec j : ℝ) : ℂ) / ((20 * Real.pi : ℝ) * Complex.I) := by
        simp only [velCounterexampleVelocity_apply, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [Complex.ofReal_ne_zero.2 hpi.ne', Complex.I_ne_zero]
        ring
      rw [heq, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 20 * Real.pi),
        Complex.norm_I, mul_one]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    have hsum : ∑ j : Fin 10, (1 - 5 * altSignVec j) ^ 2 = 260 := by
      have hexp (j : Fin 10) :
          (1 - 5 * altSignVec j) ^ 2 = 1 - 10 * altSignVec j + 25 * altSignVec j ^ 2 := by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_altSignVec,
        sum_altSignVec_sq]
      norm_num
    rw [hsum]
    ring
  rw [hlhs_sq]
  intro hle
  have hrhs_eq :
      (1 + 2 * (1 / 2 : ℝ) * 3) * (1 / (2 * Real.pi * Real.sqrt 10)) =
        2 / (Real.pi * Real.sqrt 10) := by
    ring
  rw [hrhs_eq] at hle
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hden : 0 < 20 * Real.pi ^ 2 := by positivity
  have h1 : 13 / (20 * Real.pi ^ 2) ≤ 8 / (20 * Real.pi ^ 2) := by
    refine hsq.trans_eq ?_
    ring
  have h2 := mul_le_mul_of_nonneg_right h1 hden.le
  rw [div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne'] at h2
  norm_num at h2

/-! ### 2. Counterexample to Non-Solenoidal Subcritical Convection Bounds (`\eqref{eq:mik38}`,
`\eqref{eq:mik41}`) -/

private noncomputable def twoModeFourierBox (n : ℕ) (s : ℝ) (η : Fin n → ℤ) (a : ℂ) :
    PeriodicBox.PeriodicBoxSobolev (unitBox n) s where
  coeff ξ := (if ξ = η then a else 0) + (if ξ = -η then star a else 0)
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    refine summable_of_ne_finset_zero (s := ({η, -η} : Finset (Fin n → ℤ))) fun ξ hξ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hξ
    simp [hξ.1, hξ.2]

private noncomputable def twoModeTorus (n : ℕ) (s : ℝ) (η : Fin n → ℤ) (a : ℂ) :
    TorusSobolev n s where
  toBox := twoModeFourierBox n s η a
  conj_coeff ξ := by
    change ((if -ξ = η then a else 0) + (if -ξ = -η then star a else 0)) =
      star ((if ξ = η then a else 0) + (if ξ = -η then star a else 0))
    have h1 : (-ξ = η) ↔ (ξ = -η) := ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
    have h2 : (-ξ = -η) ↔ (ξ = η) := neg_inj
    have itep : ∀ (p q : Prop) [Decidable p] [Decidable q] (x : ℂ),
        (p ↔ q) → (if p then x else 0) = if q then x else 0 := fun p q _ _ x hpq ↦ by
      by_cases h : p
      · have hq := hpq.1 h; simp only [h, hq, ↓reduceIte]
      · have hq := mt hpq.2 h; simp only [h, hq, ↓reduceIte]
    have hstar : ∀ (p : Prop) [Decidable p] (x : ℂ),
        star (if p then x else 0) = if p then star x else 0 := fun p _ x ↦ by
      by_cases h : p
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, star_zero]
    rw [itep (-ξ = η) (ξ = -η) a h1, itep (-ξ = -η) (ξ = η) (star a) h2,
      star_add, hstar (ξ = η) a, hstar (ξ = -η) (star a), star_star, add_comm]

@[simp] private lemma twoModeTorus_coeff (n : ℕ) (s : ℝ) (η : Fin n → ℤ) (a : ℂ)
    (ξ : Fin n → ℤ) :
    (twoModeTorus n s η a).coeff ξ = (if ξ = η then a else 0) + (if ξ = -η then star a else 0) :=
  rfl

private noncomputable def counterModeVec (N : ℕ) : Fin 2 → ℤ := ![0, (N : ℤ)]

private lemma counterModeVec_ne_neg (N : ℕ) (hN : 0 < N) :
    counterModeVec N ≠ -(counterModeVec N) := by
  intro h
  have h1 := congrFun h 1
  simp only [counterModeVec, Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  omega

private noncomputable def counterW (N : ℕ) (s : ℝ) : VecTorusSobolev 2 s :=
  ![twoModeTorus 2 s (counterModeVec N) (-Complex.I / 2),
    twoModeTorus 2 s (counterModeVec N) (1 / 2)]

/-- Zero-th Fourier mode of the convection vector `(v₁ · ∇) v₂` on `𝕋²`:
`∑_m ∑_j (v₁ j).coeff (-m) * (2π i m_j * (v₂ k).coeff m)`. -/
@[expose] noncomputable def convZeroModeCoeff {s : ℝ} (v₁ v₂ : VecTorusSobolev 2 s)
    (k : Fin 2) : ℂ :=
  ∑' m : Fin 2 → ℤ, ∑ j : Fin 2,
    (v₁ j).coeff (-m) * ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₂ k).coeff m)

private lemma convZeroModeCoeff_counterW (N : ℕ) (hN : 0 < N) (s : ℝ) :
    convZeroModeCoeff (counterW N s) (counterW N s) 0 = (Real.pi * (N : ℝ) : ℂ) := by
  let η := counterModeVec N
  have hne : η ≠ -η := counterModeVec_ne_neg N hN
  have hsupp : ∀ m : Fin 2 → ℤ, m ∉ ({η, -η} : Finset (Fin 2 → ℤ)) →
      (∑ j : Fin 2, (counterW N s j).coeff (-m) *
        ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (counterW N s 0).coeff m)) = 0 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [counterW, twoModeTorus_coeff, η, hm.1, hm.2]
  rw [convZeroModeCoeff, tsum_eq_sum (s := ({η, -η} : Finset (Fin 2 → ℤ))) hsupp]
  rw [Finset.sum_pair hne]
  have hneg_ne : -η ≠ η := hne.symm
  have hW0_eta : (counterW N s 0).coeff η = -Complex.I / 2 := by
    simp [counterW, twoModeTorus_coeff, η, hne]
  have hW0_neg : (counterW N s 0).coeff (-η) = Complex.I / 2 := by
    simp [counterW, twoModeTorus_coeff, η, hneg_ne]
  have hW1_eta : (counterW N s 1).coeff η = (1 / 2 : ℂ) := by
    simp [counterW, twoModeTorus_coeff, η, hne]
  have hW1_neg : (counterW N s 1).coeff (-η) = (1 / 2 : ℂ) := by
    simp [counterW, twoModeTorus_coeff, η, hneg_ne]
  have hη0 : (η 0 : ℂ) = 0 := by simp [η, counterModeVec]
  have hη1 : (η 1 : ℂ) = (N : ℂ) := by simp [η, counterModeVec]
  simp only [Fin.sum_univ_two, neg_neg]
  change (counterW N s 0).coeff (-η) * (2 * Real.pi * Complex.I * (η 0 : ℂ) *
        (counterW N s 0).coeff η) +
      (counterW N s 1).coeff (-η) * (2 * Real.pi * Complex.I * (η 1 : ℂ) *
        (counterW N s 0).coeff η) +
      ((counterW N s 0).coeff η * (2 * Real.pi * Complex.I * ((-η) 0 : ℂ) *
        (counterW N s 0).coeff (-η)) +
      (counterW N s 1).coeff η * (2 * Real.pi * Complex.I * ((-η) 1 : ℂ) *
        (counterW N s 0).coeff (-η))) = (Real.pi * (N : ℝ) : ℂ)
  rw [hW0_eta, hW0_neg, hW1_eta, hW1_neg, Pi.neg_apply, Pi.neg_apply,
    Int.cast_neg, Int.cast_neg, hη0, hη1]
  ring_nf
  rw [Complex.I_sq]
  push_cast
  ring

private lemma norm_counterW_sq_at_quarter (N : ℕ) (hN : 0 < N) :
    ‖counterW N (1 / 4)‖ ^ 2 ≤ (1 / 2 : ℝ) * (1 + (N : ℝ) ^ 2) ^ (1 / 4 : ℝ) := by
  let η := counterModeVec N
  have hne : η ≠ -η := counterModeVec_ne_neg N hN
  have hη0 : η 0 = 0 := rfl
  have hη1 : η 1 = (N : ℤ) := rfl
  have hint : intNormSq η = (N : ℝ) ^ 2 := by
    simp [intNormSq_def, Fin.sum_univ_two, hη0, hη1]
  have hcomp (k : Fin 2) :
      ‖counterW N (1 / 4) k‖ ^ 2 = (1 / 2 : ℝ) * (1 + (N : ℝ) ^ 2) ^ (1 / 4 : ℝ) := by
    rw [norm_sq_eq_tsum]
    have hsupp : ∀ ξ : Fin 2 → ℤ, ξ ∉ ({η, -η} : Finset (Fin 2 → ℤ)) →
        (1 + intNormSq ξ) ^ (1 / 4 : ℝ) * ‖(counterW N (1 / 4) k).coeff ξ‖ ^ 2 = 0 := by
      intro ξ hξ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hξ
      fin_cases k <;> simp [counterW, twoModeTorus_coeff, η, hξ.1, hξ.2]
    rw [tsum_eq_sum (s := ({η, -η} : Finset (Fin 2 → ℤ))) hsupp, Finset.sum_pair hne]
    have hneg_ne : -η ≠ η := hne.symm
    have hnorm_a : ∀ ξ, (ξ = η ∨ ξ = -η) → ‖(counterW N (1 / 4) k).coeff ξ‖ ^ 2 = (1 / 4 : ℝ) := by
      intro ξ hξ
      fin_cases k
      · rcases hξ with rfl | rfl
        · simp [counterW, twoModeTorus_coeff, η, hne]; norm_num
        · simp [counterW, twoModeTorus_coeff, η, hneg_ne]; norm_num
      · rcases hξ with rfl | rfl
        · simp [counterW, twoModeTorus_coeff, η, hne]; norm_num
        · simp [counterW, twoModeTorus_coeff, η, hneg_ne]; norm_num
    rw [intNormSq_neg, hint, hnorm_a η (Or.inl rfl), hnorm_a (-η) (Or.inr rfl)]
    ring
  have hR_nn : 0 ≤ (1 / 2 : ℝ) * (1 + (N : ℝ) ^ 2) ^ (1 / 4 : ℝ) := by positivity
  have hsup : ‖counterW N (1 / 4)‖ ≤
      Real.sqrt ((1 / 2 : ℝ) * (1 + (N : ℝ) ^ 2) ^ (1 / 4 : ℝ)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k ↦ ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact (hcomp k).le
  refine (pow_le_pow_left₀ (norm_nonneg _) hsup 2).trans_eq ?_
  exact Real.sq_sqrt hR_nn

/-- **Counterexample to `\eqref{eq:mik38}` and `\eqref{eq:mik41}` without `div = 0` when
`0 < s ≤ 1 / 2`**: taking `n = 2`, `s = 1 / 4 ∈ (0, n / 2)`, and the smooth periodic field
`w_N(x) = (sin(2π N x₂), cos(2π N x₂)) ∈ \mathbf{H}^{1/4}_#` (which is not divergence-free),
every putative quadratic bound `‖(w · ∇)w‖_{\mathbf{H}^{2s - 1 - n/2}_#} ≤ C ‖w‖_{\mathbf{H}^s_#}^2`
fails: the `0`-th Fourier mode of `((w_N · ∇) w_N)_1` has magnitude `π N`, while
`‖w_N‖_{\mathbf{H}^{1/4}_#}^2 ≤ (1 / 2) (1 + N²)^{1/4}`, whose ratio grows as `N^{1/2} → ∞`.
Because `\eqref{eq:mik38}` implies `‖·‖ ≥ |·̂(0)|`, no constant `C` can exist for all
`w ∈ \mathbf{H}^s_#` (even restricting to smooth `w ∈ (\mathcal{C}^∞_#)^2`). -/
theorem erratum_mik38_41_nonsolenoidal_counterexample :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ w : VecTorusSobolev 2 (1 / 4),
        (∀ j, IsSmoothPeriodic (w j)) →
        besselWeight (2 * (1 / 4 : ℝ) - 1 - (2 : ℝ) / 2) (0 : Fin 2 → ℤ) *
            ‖convZeroModeCoeff w w 0‖ ≤
          C * ‖w‖ ^ 2 := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((C + 1) ^ 2)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    simp only [Nat.cast_zero] at hN_gt
    nlinarith [sq_nonneg (C + 1)]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN_pos
  have hsm : ∀ j : Fin 2, IsSmoothPeriodic (counterW N (1 / 4) j) := by
    intro j
    rw [isSmoothPeriodic_def]
    intro r
    fin_cases j
    · refine ⟨twoModeTorus 2 r (counterModeVec N) (-Complex.I / 2), funext fun ξ ↦ rfl⟩
    · refine ⟨twoModeTorus 2 r (counterModeVec N) (1 / 2), funext fun ξ ↦ rfl⟩
  have hle := hbound (counterW N (1 / 4)) hsm
  rw [besselWeight_zero_right, one_mul, convZeroModeCoeff_counterW N hN_pos] at hle
  have hnorm_eq : ‖(Real.pi * (N : ℝ) : ℂ)‖ = Real.pi * (N : ℝ) := by
    rw [show (Real.pi * (N : ℝ) : ℂ) = ((Real.pi * (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm_eq] at hle
  have hW_sq := norm_counterW_sq_at_quarter N hN_pos
  have hbase : 1 + (N : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
  have hrpow : (1 + (N : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤ (2 * (N : ℝ) ^ 2) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hNpow : ((N : ℝ) ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hrhs_bound : (1 / 2 : ℝ) * (1 + (N : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hmul : (2 * (N : ℝ) ^ 2) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), hNpow]
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hpiN : Real.pi * (N : ℝ) ≤ C * Real.sqrt (N : ℝ) :=
    hle.trans (mul_le_mul_of_nonneg_left (hW_sq.trans hrhs_bound) hC_pos.le)
  have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsq_N : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
    (Real.mul_self_sqrt (by positivity)).symm
  have hdiv : Real.pi * Real.sqrt (N : ℝ) ≤ C := by
    have h1 : (Real.pi * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) ≤ C * Real.sqrt (N : ℝ) := by
      calc (Real.pi * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)
          = Real.pi * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = Real.pi * (N : ℝ) := by rw [← hsq_N]
        _ ≤ C * Real.sqrt (N : ℝ) := hpiN
    exact le_of_mul_le_mul_right h1 hsqrtN
  have hC_sqrt : C + 1 < Real.sqrt (N : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]; exact hN_gt
  nlinarith [Real.two_le_pi]

end Papers.arxiv_2111_04170
