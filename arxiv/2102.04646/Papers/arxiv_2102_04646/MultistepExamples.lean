module

public import Papers.arxiv_2102_04646.Multistep
public import Papers.arxiv_2102_04646.SchurCohn

/-!
# BDF4 and Modified Adams–Moulton Convergence on the 128-Point Advection–Diffusion System

Formalization of the four-step linear multistep examples (``) from Section 3 of
`arXiv:2102.04646` (`2021-02-08` source):

1. **Four-step BDF4** (`bdf4A`, `bdf4B`, `bdf4Method`): normalized, order-4 consistent, and
   zero-stable (factoring `ρ(ζ) = (ζ - 1) Q(ζ)` and certifying `Q` via `3 × 3` Schur–Cohn
   positivity).
2. **Four-step modified Adams–Moulton** (`modAMA`, `modAMB`, `modAMMethod`): normalized, order-3
   consistent, and zero-stable.
3. **Advection–diffusion PinT stability and convergence** (`N_x = 128`, `Δt = 1 / 128`,
   `ν = 10⁻³`): for every nonzero Fourier mode `1 ≤ k < 128`, the `4 × 4` Hermitian Schur–Cohn
   matrix of `multistepCharPoly` is positive definite, certified via `M₁, M₂, M₃ > 0` in `(x, y²)`
   and exact Bernstein positivity of `M₄ / u` (`deg = 10` for BDF4 and `deg = 7` for modified
   Adams–Moulton). Combining with `k = 0` yields `bdf4_advectionDiffusion_128_convergence` and
   `modAM_advectionDiffusion_128_convergence` with uniform `c ≥ 1` independent of `M`, `n`, `k`,
   and `α`.

## Main declarations

- `Papers.arxiv_2102_04646.bdf4A`, `Papers.arxiv_2102_04646.bdf4B`,
  `Papers.arxiv_2102_04646.bdf4Method`, `Papers.arxiv_2102_04646.bdf4Method_isNormalized`,
  `Papers.arxiv_2102_04646.bdf4Method_isConsistentOfOrder_four`,
  `Papers.arxiv_2102_04646.bdf4Method_isZeroStable`.
- `Papers.arxiv_2102_04646.modAMA`, `Papers.arxiv_2102_04646.modAMB`,
  `Papers.arxiv_2102_04646.modAMMethod`, `Papers.arxiv_2102_04646.modAMMethod_isNormalized`,
  `Papers.arxiv_2102_04646.modAMMethod_isConsistentOfOrder_three`,
  `Papers.arxiv_2102_04646.modAMMethod_isZeroStable`.
- `Papers.arxiv_2102_04646.bdf4_advectionDiffusion_128_rootCondition`,
  `Papers.arxiv_2102_04646.bdf4_advectionDiffusion_128_convergence`,
  `Papers.arxiv_2102_04646.modAM_advectionDiffusion_128_rootCondition`,
  `Papers.arxiv_2102_04646.modAM_advectionDiffusion_128_convergence`.

## Source correspondence

- `manuscript.tex`, Section 3 (``, lines 663–700):
  four-step BDF4 and modified Adams–Moulton methods applied to ``–`` at
  `Δt = Δx = 1 / 128` and `ν = 10⁻³`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_04646

open scoped Matrix Kronecker Matrix.Norms.Operator ComplexOrder
open Polynomial

section MultistepSchemes

/-- Step-state coefficients of the four-step BDF4 scheme in ``. -/
noncomputable def bdf4A : Fin 5 → ℝ := ![1, -(48 / 25), 36 / 25, -(16 / 25), 3 / 25]

/-- Step-derivative coefficients of the four-step BDF4 scheme in ``. -/
noncomputable def bdf4B : Fin 5 → ℝ := ![12 / 25, 0, 0, 0, 0]

/-- Definitional unfolding of `bdf4A`. -/
lemma bdf4A_def : bdf4A = ![1, -(48 / 25), 36 / 25, -(16 / 25), 3 / 25] := rfl

/-- Definitional unfolding of `bdf4B`. -/
lemma bdf4B_def : bdf4B = ![12 / 25, 0, 0, 0, 0] := rfl

/-- Canonical `LinearMultistep 4` realization of BDF4. -/
noncomputable def bdf4Method : LinearMultistep 4 := toLinearMultistep 4 bdf4A bdf4B

/-- Definitional unfolding of `bdf4Method`. -/
lemma bdf4Method_def : bdf4Method = toLinearMultistep 4 bdf4A bdf4B := rfl

/-- `bdf4Method` is normalized (`a 0 = 1`). -/
theorem bdf4Method_isNormalized : bdf4Method.IsNormalized := by
  rw [bdf4Method_def, isNormalized_toLinearMultistep]
  rfl

/-- `bdf4Method` is consistent of order `4` (`C₀ = C₁ = C₂ = C₃ = C₄ = 0`). -/
theorem bdf4Method_isConsistentOfOrder_four : bdf4Method.IsConsistentOfOrder 4 := by
  intro q hq
  interval_cases q <;>
    (simp [bdf4Method_def, LinearMultistep.errorConstant_def, Fin.sum_univ_five, Nat.factorial,
      bdf4A, bdf4B];
     norm_num)

private lemma bdf4_cubic_schurCohn_posDef :
    (schurCohnMatrix (![-(3 / 25), 13 / 25, -(23 / 25), 1] : Fin 4 → ℂ)).PosDef := by
  let c : Fin 4 → ℂ := ![-(3 / 25), 13 / 25, -(23 / 25), 1]
  let cRe : Fin 4 → ℝ := ![-(3 / 25), 13 / 25, -(23 / 25), 1]
  let E_re : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 616 / 625 | 0, 1 => -(536 / 625) | 0, 2 => 256 / 625
    | 1, 0 => -(536 / 625) | 1, 1 => 976 / 625 | 1, 2 => -(536 / 625)
    | 2, 0 => 256 / 625 | 2, 1 => -(536 / 625) | 2, 2 => 616 / 625
    | _, _ => 0
  let E : Matrix (Fin 3) (Fin 3) ℂ := E_re.map Complex.ofReal
  have hc_eq : ∀ k : Fin 4, c k = ((cRe k : ℝ) : ℂ) := fun k ↦ by
    fin_cases k <;> simp [c, cRe]
  have hE : schurCohnMatrix c = E := by
    ext i j
    rw [schurCohnMatrix_apply]
    simp only [hc_eq, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_sum, E, Matrix.map_apply]
    congr 1
    fin_cases i <;> fin_cases j <;>
      simp [E_re, Finset.sum_range_succ, cRe]
    all_goals norm_num
  have hE_herm : E.IsHermitian := hE ▸ isHermitian_schurCohnMatrix c
  change (schurCohnMatrix c).PosDef
  rw [hE, isHermitian_posDef_iff_leadingPrincipalMinor_re_pos hE_herm]
  intro p hp
  interval_cases p
  · simp
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one]
    simp [E, E_re]
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two]
    simp [E, E_re]; norm_num
  · rw [Matrix.leadingPrincipalMinor_self, Matrix.det_fin_three]
    simp [E, E_re]; norm_num

private lemma bdf4_rhoPoly_factor :
    bdf4Method.rhoPoly.map (algebraMap ℝ ℂ) =
      (X - 1) * schurCohnPoly (![-(3 / 25), 13 / 25, -(23 / 25), 1] : Fin 4 → ℂ) := by
  have hr0 : (Fin.rev 0 : Fin 5) = 4 := by decide
  have hr1 : (Fin.rev 1 : Fin 5) = 3 := by decide
  have hr2 : (Fin.rev 2 : Fin 5) = 2 := by decide
  have hr3 : (Fin.rev 3 : Fin 5) = 1 := by decide
  have hr4 : (Fin.rev 4 : Fin 5) = 0 := by decide
  rw [bdf4Method_def, toLinearMultistep_def, LinearMultistep.rhoPoly_def, Polynomial.map_sum,
    Fin.sum_univ_five, schurCohnPoly_def, Fin.sum_univ_four]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hr0, hr1,
    hr2, hr3, hr4, bdf4A, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  simp only [map_neg, map_one]
  rw [show (16 / 25 : ℂ) = 13 / 25 + 3 / 25 by norm_num,
    show (36 / 25 : ℂ) = 23 / 25 + 13 / 25 by norm_num,
    show (48 / 25 : ℂ) = 1 + 23 / 25 by norm_num, map_add, map_add, map_add, C_1]
  ring

private lemma bdf4_rhoPoly_satisfiesRoot :
    LinearMultistep.SatisfiesDahlquistRootCondition bdf4Method.rhoPoly := by
  intro ζ hζ
  have hev : ((X - 1) * schurCohnPoly (![-(3 / 25), 13 / 25, -(23 / 25), 1] : Fin 4 → ℂ)).eval ζ =
      0 := by
    rw [← bdf4_rhoPoly_factor, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hζ
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hev
  rcases mul_eq_zero.mp hev with h1 | hq
  · obtain rfl := sub_eq_zero.mp h1
    refine ⟨by simp, fun _ hd0 ↦ ?_⟩
    have hd : (bdf4Method.rhoPoly.map (algebraMap ℝ ℂ)).derivative.eval 1 =
        ((12 / 25 : ℝ) : ℂ) := by
      rw [bdf4_rhoPoly_factor, derivative_mul, derivative_sub, derivative_X, derivative_one,
        sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul,
        add_zero, eval_schurCohnPoly, Fin.sum_univ_four]
      norm_num
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map] at hd0
    rw [hd] at hd0
    norm_num at hd0
  · have hlt := posDef_schurCohnMatrix_root_norm_lt_one (by decide : 1 ≤ 3)
      bdf4_cubic_schurCohn_posDef hq
    exact ⟨hlt.le, fun h1 ↦ absurd h1 hlt.ne⟩

/-- `bdf4Method` is zero-stable (`SatisfiesDahlquistRootCondition bdf4Method.rhoPoly`). -/
theorem bdf4Method_isZeroStable : bdf4Method.IsZeroStable :=
  (LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition (by decide)
    bdf4Method_isNormalized).mpr bdf4_rhoPoly_satisfiesRoot

/-- Step-state coefficients of the modified Adams–Moulton scheme in ``. -/
def modAMA : Fin 5 → ℝ := ![1, -1, 0, 0, 0]

/-- Step-derivative coefficients of the modified Adams–Moulton scheme in ``. -/
noncomputable def modAMB : Fin 5 → ℝ := ![2 / 3, 0, 5 / 12, 0, -(1 / 12)]

/-- Definitional unfolding of `modAMA`. -/
lemma modAMA_def : modAMA = ![1, -1, 0, 0, 0] := rfl

/-- Definitional unfolding of `modAMB`. -/
lemma modAMB_def : modAMB = ![2 / 3, 0, 5 / 12, 0, -(1 / 12)] := rfl

/-- Canonical `LinearMultistep 4` realization of modified Adams–Moulton. -/
noncomputable def modAMMethod : LinearMultistep 4 := toLinearMultistep 4 modAMA modAMB

/-- Definitional unfolding of `modAMMethod`. -/
lemma modAMMethod_def : modAMMethod = toLinearMultistep 4 modAMA modAMB := rfl

/-- `modAMMethod` is normalized (`a 0 = 1`). -/
theorem modAMMethod_isNormalized : modAMMethod.IsNormalized := by
  rw [modAMMethod_def, isNormalized_toLinearMultistep]
  rfl

/-- `modAMMethod` is consistent of order `3` (`C₀ = C₁ = C₂ = C₃ = 0`). -/
theorem modAMMethod_isConsistentOfOrder_three : modAMMethod.IsConsistentOfOrder 3 := by
  intro q hq
  interval_cases q <;>
    simp [modAMMethod_def, LinearMultistep.errorConstant_def, Fin.sum_univ_five, Nat.factorial,
      modAMA, modAMB] <;>
    norm_num

private lemma modAM_rhoPoly_eq : modAMMethod.rhoPoly = X ^ 4 - X ^ 3 := by
  have hr0 : (Fin.rev 0 : Fin 5) = 4 := by decide
  have hr1 : (Fin.rev 1 : Fin 5) = 3 := by decide
  have hr2 : (Fin.rev 2 : Fin 5) = 2 := by decide
  have hr3 : (Fin.rev 3 : Fin 5) = 1 := by decide
  have hr4 : (Fin.rev 4 : Fin 5) = 0 := by decide
  rw [modAMMethod_def, toLinearMultistep_def, LinearMultistep.rhoPoly_def, Fin.sum_univ_five]
  simp only [hr0, hr1, hr2, hr3, hr4, modAMA, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp; ring

private lemma modAM_rhoPoly_satisfiesRoot :
    LinearMultistep.SatisfiesDahlquistRootCondition modAMMethod.rhoPoly := by
  intro ζ hζ
  rw [modAM_rhoPoly_eq] at hζ
  have h1 : ζ ^ 3 * (ζ - 1) = 0 := by
    have hev : ζ ^ 4 - ζ ^ 3 = 0 := by simpa [Polynomial.coe_aeval_eq_eval] using hζ
    linear_combination hev
  rcases mul_eq_zero.mp h1 with hpow | hsub
  · have hz : ζ = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hpow
    subst hz
    exact ⟨by simp, fun h ↦ by simp at h⟩
  · obtain rfl := sub_eq_zero.mp hsub
    refine ⟨by simp, fun _ hd0 ↦ ?_⟩
    simp [modAM_rhoPoly_eq] at hd0
    norm_num at hd0

/-- `modAMMethod` is zero-stable (`SatisfiesDahlquistRootCondition modAMMethod.rhoPoly`). -/
theorem modAMMethod_isZeroStable : modAMMethod.IsZeroStable :=
  (LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition (by decide)
    modAMMethod_isNormalized).mpr modAM_rhoPoly_satisfiesRoot

end MultistepSchemes

section AdvectionDiffusion128

private lemma advectionDiffusion_128_mode_params (k : Fin 128) (hk : (k : ℕ) ≠ 0) :
    let θ : ℝ := 2 * Real.pi * (k : ℝ) / 128
    let u : ℝ := (1 - Real.cos θ) / 2
    let v : ℝ := (1 + Real.cos θ) / 2
    let z : ℂ := ((1 / 128 : ℝ) : ℂ) * advectionDiffusionEigenvalue 128 (1 / 1000) k
    0 < u ∧ 0 ≤ v ∧ u + v = 1 ∧ z.re = (64 / 125 : ℝ) * u ∧ z.im ^ 2 = 4 * u * v := by
  intro θ u v z
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    positivity
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ (by norm_num)]
    have hk128 : (k : ℝ) < 128 := by exact_mod_cast k.isLt
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    by_cases hpi : θ ≤ Real.pi
    · exact (Real.strictAntiOn_cos (a := 0) (b := θ) ⟨le_refl 0, Real.pi_pos.le⟩
        ⟨hθ_pos.le, hpi⟩ hθ_pos).trans_eq Real.cos_zero
    · have hlt : Real.pi < θ := lt_of_not_ge hpi
      have hsub : Real.cos (2 * Real.pi - θ) = Real.cos θ := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      rw [← hsub]
      exact (Real.strictAntiOn_cos (a := 0) (b := 2 * Real.pi - θ)
        ⟨le_refl 0, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)).trans_eq
        Real.cos_zero
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hu : 0 < u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have huv : u + v = 1 := by dsimp only [u, v]; ring
  have hzre : z.re = (64 / 125 : ℝ) * u := by
    simp only [z, advectionDiffusionEigenvalue_def, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      sub_self, sub_zero]
    dsimp only [u, θ]
    norm_num; ring
  have hzim : z.im = -Real.sin θ := by
    simp only [z, advectionDiffusionEigenvalue_def, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, add_zero]
    dsimp only [θ]
    norm_num; ring
  have hy2 : z.im ^ 2 = 4 * u * v := by
    rw [hzim, neg_sq]
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hs]
    dsimp only [u, v]; ring
  exact ⟨hu, hv, huv, hzre, hy2⟩

private lemma complex_ofReal_re_add_I (x y : ℝ) (z : ℂ) (hx : z.re = x) (hy : z.im = y) :
    z = (x : ℂ) + Complex.I * (y : ℂ) := by
  apply Complex.ext <;> simp [hx, hy]

private lemma det_fin_four_eq (H : Matrix (Fin 4) (Fin 4) ℂ) :
    H.det = H 0 0 * (H.submatrix Fin.succ (0 : Fin 4).succAbove).det -
      H 0 1 * (H.submatrix Fin.succ (1 : Fin 4).succAbove).det +
      H 0 2 * (H.submatrix Fin.succ (2 : Fin 4).succAbove).det -
      H 0 3 * (H.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    show ((-1 : ℂ) ^ 2) = 1 by norm_num, show ((3 : Fin 4) : ℕ) = 3 by rfl,
    show ((-1 : ℂ) ^ 3) = -1 by norm_num]
  ring

private noncomputable def bdf4C0 (x y : ℝ) : ℂ :=
  ((3981312 / 9765625 + 57729024 / 244140625 * y ^ 2 + 165888 / 48828125 * y ^ 4 +
    2985984 / 244140625 * y ^ 6 + 12911616 / 9765625 * x +
    131825664 / 244140625 * x * y ^ 2 + 1492992 / 9765625 * x * y ^ 4 +
    449275392 / 244140625 * x ^ 2 + 31435776 / 48828125 * x ^ 2 * y ^ 2 +
    8957952 / 244140625 * x ^ 2 * y ^ 4 + 347825664 / 244140625 * x ^ 3 +
    2985984 / 9765625 * x ^ 3 * y ^ 2 + 31269888 / 48828125 * x ^ 4 +
    8957952 / 244140625 * x ^ 4 * y ^ 2 + 1492992 / 9765625 * x ^ 5 +
    2985984 / 244140625 * x ^ 6 : ℝ) : ℂ)

private noncomputable def bdf4C1 (x y : ℝ) : ℂ :=
  ((-(3981312 / 9765625) - 7962624 / 244140625 * y ^ 2 + 23887872 / 244140625 * y ^ 4 -
    55517184 / 48828125 * x - 5308416 / 244140625 * x * y ^ 2 -
    11943936 / 244140625 * x * y ^ 4 - 65470464 / 48828125 * x ^ 2 -
    51757056 / 244140625 * x ^ 2 * y ^ 2 - 212668416 / 244140625 * x ^ 3 -
    23887872 / 244140625 * x ^ 3 * y ^ 2 - 75644928 / 244140625 * x ^ 4 -
    11943936 / 244140625 * x ^ 5 : ℝ) : ℂ) +
  Complex.I * ((3981312 / 9765625 * y + 41140224 / 244140625 * y ^ 3 +
    11943936 / 244140625 * y ^ 5 + 245071872 / 244140625 * x * y +
    3981312 / 9765625 * x * y ^ 3 + 248500224 / 244140625 * x ^ 2 * y +
    23887872 / 244140625 * x ^ 2 * y ^ 3 + 3981312 / 9765625 * x ^ 3 * y +
    11943936 / 244140625 * x ^ 4 * y : ℝ) : ℂ)

private noncomputable def bdf4C2 (x y : ℝ) : ℂ :=
  ((3981312 / 9765625 - 141336576 / 244140625 * y ^ 2 - 48273408 / 244140625 * y ^ 4 +
    35361792 / 48828125 * x - 244353024 / 244140625 * x * y ^ 2 -
    8957952 / 244140625 * x * y ^ 4 + 94818816 / 244140625 * x ^ 2 -
    75644928 / 244140625 * x ^ 2 * y ^ 2 - 1741824 / 244140625 * x ^ 3 -
    17915904 / 244140625 * x ^ 3 * y ^ 2 - 5474304 / 48828125 * x ^ 4 -
    8957952 / 244140625 * x ^ 5 : ℝ) : ℂ) +
  Complex.I * ((-(7962624 / 9765625) * y + 17252352 / 244140625 * y ^ 3 +
    8957952 / 244140625 * y ^ 5 - 344328192 / 244140625 * x * y -
    20901888 / 244140625 * x * y ^ 3 - 225358848 / 244140625 * x ^ 2 * y +
    17915904 / 244140625 * x ^ 2 * y ^ 3 - 20901888 / 244140625 * x ^ 3 * y +
    8957952 / 244140625 * x ^ 4 * y : ℝ) : ℂ)

private noncomputable def bdf4C3 (x y : ℝ) : ℂ :=
  ((-(3981312 / 9765625) + 390168576 / 244140625 * y ^ 2 - 76972032 / 244140625 * y ^ 4 -
    13049856 / 48828125 * x + 62816256 / 48828125 * x * y ^ 2 -
    3981312 / 244140625 * x * y ^ 4 + 72400896 / 244140625 * x ^ 2 -
    43794432 / 244140625 * x ^ 2 * y ^ 2 + 77746176 / 244140625 * x ^ 3 -
    7962624 / 244140625 * x ^ 3 * y ^ 2 + 1327104 / 9765625 * x ^ 4 -
    3981312 / 244140625 * x ^ 5 : ℝ) : ℂ) +
  Complex.I * ((11943936 / 9765625 * y - 274710528 / 244140625 * y ^ 3 +
    3981312 / 244140625 * y ^ 5 + 45121536 / 48828125 * x * y -
    110149632 / 244140625 * x * y ^ 3 - 38375424 / 244140625 * x ^ 2 * y +
    7962624 / 244140625 * x ^ 2 * y ^ 3 - 110149632 / 244140625 * x ^ 3 * y +
    3981312 / 244140625 * x ^ 4 * y : ℝ) : ℂ)

private lemma complex_ofReal_add_I_eq {r1 i1 r2 i2 : ℝ} (hr : r1 = r2) (hi : i1 = i2) :
    (r1 : ℂ) + Complex.I * (i1 : ℂ) = (r2 : ℂ) + Complex.I * (i2 : ℂ) := by
  rw [hr, hi]

private lemma complex_ofReal_add_I_eq_real {r1 i1 r2 : ℝ} (hr : r1 = r2) (hi : i1 = 0) :
    (r1 : ℂ) + Complex.I * (i1 : ℂ) = (r2 : ℂ) := by
  rw [hr, hi, Complex.ofReal_zero, mul_zero, add_zero]

private lemma schurCohn4_re_im (c : Fin 5 → ℂ) (cRe cIm : Fin 5 → ℝ)
    (hc : ∀ k : Fin 5, c k = ((cRe k : ℝ) : ℂ) + Complex.I * ((cIm k : ℝ) : ℂ))
    (i j : Fin 4) :
    schurCohnMatrix c i j =
      ((∑ k ∈ Finset.range (min (i : ℕ) (j : ℕ) + 1),
          (cRe ⟨4 - ((i : ℕ) - k), by have := i.isLt; omega⟩ *
              cRe ⟨4 - ((j : ℕ) - k), by have := j.isLt; omega⟩ +
            cIm ⟨4 - ((i : ℕ) - k), by have := i.isLt; omega⟩ *
              cIm ⟨4 - ((j : ℕ) - k), by have := j.isLt; omega⟩ -
            cRe ⟨(i : ℕ) - k, by have := i.isLt; omega⟩ *
              cRe ⟨(j : ℕ) - k, by have := j.isLt; omega⟩ -
            cIm ⟨(i : ℕ) - k, by have := i.isLt; omega⟩ *
              cIm ⟨(j : ℕ) - k, by have := j.isLt; omega⟩) : ℝ) : ℂ) +
      Complex.I *
        ((∑ k ∈ Finset.range (min (i : ℕ) (j : ℕ) + 1),
          (cIm ⟨4 - ((i : ℕ) - k), by have := i.isLt; omega⟩ *
              cRe ⟨4 - ((j : ℕ) - k), by have := j.isLt; omega⟩ -
            cRe ⟨4 - ((i : ℕ) - k), by have := i.isLt; omega⟩ *
              cIm ⟨4 - ((j : ℕ) - k), by have := j.isLt; omega⟩ -
            cRe ⟨(i : ℕ) - k, by have := i.isLt; omega⟩ *
              cIm ⟨(j : ℕ) - k, by have := j.isLt; omega⟩ +
            cIm ⟨(i : ℕ) - k, by have := i.isLt; omega⟩ *
              cRe ⟨(j : ℕ) - k, by have := j.isLt; omega⟩) : ℝ) : ℂ) := by
  rw [schurCohnMatrix_apply]
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hc, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_add, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hc, Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

private lemma bdf4_schurCohn_posDef {z : ℂ} {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hx : z.re = (64 / 125 : ℝ) * u) (hy2 : z.im ^ 2 = 4 * u * v) :
    (schurCohnMatrix (multistepAscCoeffs 4 bdf4A bdf4B z)).PosDef := by
  set x : ℝ := z.re
  set y : ℝ := z.im
  have hx_nonneg : 0 ≤ x := by dsimp only [x]; linarith
  have hz_eq : z = (x : ℂ) + Complex.I * (y : ℂ) := complex_ofReal_re_add_I x y z rfl rfl
  let c := multistepAscCoeffs 4 bdf4A bdf4B z
  let H := schurCohnMatrix c
  let cRe : Fin 5 → ℝ := ![3 / 25, -(16 / 25), 36 / 25, -(48 / 25), 1 + 12 / 25 * x]
  let cIm : Fin 5 → ℝ := ![0, 0, 0, 0, 12 / 25 * y]
  have hc : ∀ k : Fin 5, c k = ((cRe k : ℝ) : ℂ) + Complex.I * ((cIm k : ℝ) : ℂ) := by
    intro k
    fin_cases k
    · simp [c, cRe, cIm, bdf4A, bdf4B, show (Fin.rev 0 : Fin 5) = 4 from rfl]
    · simp [c, cRe, cIm, bdf4A, bdf4B, show (Fin.rev 1 : Fin 5) = 3 from rfl]
    · simp [c, cRe, cIm, bdf4A, bdf4B, show (Fin.rev 2 : Fin 5) = 2 from rfl]
    · simp [c, cRe, cIm, bdf4A, bdf4B, show (Fin.rev 3 : Fin 5) = 1 from rfl]
    · simp only [c, multistepAscCoeffs_apply, bdf4A, bdf4B, hz_eq, cRe, cIm]
      push_cast; ring
  have hH_herm : H.IsHermitian := isHermitian_schurCohnMatrix c
  have h00 : H 0 0 = ((616 / 625 + 144 / 625 * y ^ 2 + 24 / 25 * x + 144 / 625 * x ^ 2 : ℝ) :
      ℂ) := by
    rw [show H 0 0 = schurCohnMatrix c 0 0 from rfl, schurCohn4_re_im c cRe cIm hc 0 0]
    exact complex_ofReal_add_I_eq_real (by simp [cRe, cIm]; ring) (by simp [cRe, cIm]; ring)
  have h01 : H 0 1 = (((-(1152 / 625) - 576 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((-(576 / 625) * y : ℝ) : ℂ)) := by
    rw [show H 0 1 = schurCohnMatrix c 0 1 from rfl, schurCohn4_re_im c cRe cIm hc 0 1]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm]; ring) (by simp [cRe, cIm]; ring)
  have h02 : H 0 2 = (((792 / 625 + 432 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((432 / 625 * y : ℝ) : ℂ)) := by
    rw [show H 0 2 = schurCohnMatrix c 0 2 from rfl, schurCohn4_re_im c cRe cIm hc 0 2]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm]; ring) (by simp [cRe, cIm]; ring)
  have h03 : H 0 3 = (((-(256 / 625) - 192 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((-(192 / 625) * y : ℝ) : ℂ)) := by
    rw [show H 0 3 = schurCohnMatrix c 0 3 from rfl, schurCohn4_re_im c cRe cIm hc 0 3]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm]; ring) (by simp [cRe, cIm]; ring)
  have h11 : H 1 1 = ((2664 / 625 + 144 / 625 * y ^ 2 + 24 / 25 * x + 144 / 625 * x ^ 2 : ℝ) :
      ℂ) := by
    rw [show H 1 1 = schurCohnMatrix c 1 1 from rfl, schurCohn4_re_im c cRe cIm hc 1 1]
    exact complex_ofReal_add_I_eq_real (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h12 : H 1 2 = (((-(2304 / 625) - 576 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((-(576 / 625) * y : ℝ) : ℂ)) := by
    rw [show H 1 2 = schurCohnMatrix c 1 2 from rfl, schurCohn4_re_im c cRe cIm hc 1 2]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h13 : H 1 3 = (((792 / 625 + 432 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((432 / 625 * y : ℝ) : ℂ)) := by
    rw [show H 1 3 = schurCohnMatrix c 1 3 from rfl, schurCohn4_re_im c cRe cIm hc 1 3]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h22 : H 2 2 = ((2664 / 625 + 144 / 625 * y ^ 2 + 24 / 25 * x + 144 / 625 * x ^ 2 : ℝ) :
      ℂ) := by
    rw [show H 2 2 = schurCohnMatrix c 2 2 from rfl, schurCohn4_re_im c cRe cIm hc 2 2]
    exact complex_ofReal_add_I_eq_real (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h23 : H 2 3 = (((-(1152 / 625) - 576 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((-(576 / 625) * y : ℝ) : ℂ)) := by
    rw [show H 2 3 = schurCohnMatrix c 2 3 from rfl, schurCohn4_re_im c cRe cIm hc 2 3]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h33 : H 3 3 = ((616 / 625 + 144 / 625 * y ^ 2 + 24 / 25 * x + 144 / 625 * x ^ 2 : ℝ) :
      ℂ) := by
    rw [show H 3 3 = schurCohnMatrix c 3 3 from rfl, schurCohn4_re_im c cRe cIm hc 3 3]
    exact complex_ofReal_add_I_eq_real (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h10 : H 1 0 = (((-(1152 / 625) - 576 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((576 / 625 * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 1 0).symm, h01]; apply Complex.ext <;> simp
  have h20 : H 2 0 = (((792 / 625 + 432 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((-(432 / 625) * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 2 0).symm, h02]; apply Complex.ext <;> simp
  have h30 : H 3 0 = (((-(256 / 625) - 192 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((192 / 625 * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 3 0).symm, h03]; apply Complex.ext <;> simp
  have h21 : H 2 1 = (((-(2304 / 625) - 576 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((576 / 625 * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 2 1).symm, h12]; apply Complex.ext <;> simp
  have h31 : H 3 1 = (((792 / 625 + 432 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((-(432 / 625) * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 3 1).symm, h13]; apply Complex.ext <;> simp
  have h32 : H 3 2 = (((-(1152 / 625) - 576 / 625 * x : ℝ) : ℂ) +
      Complex.I * ((576 / 625 * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 3 2).symm, h23]; apply Complex.ext <;> simp
  rw [isHermitian_posDef_iff_leadingPrincipalMinor_re_pos hH_herm]
  intro p hp
  interval_cases p
  · simp
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one,
      Matrix.leadingPrincipalSubmatrix_apply, show (Fin.castLE (by omega : 1 ≤ 4) 0) = 0 from rfl,
      h00, Complex.ofReal_re]
    positivity
  · have hM2 : (H.leadingPrincipalSubmatrix (by omega : 2 ≤ 4)).det.re =
        62784 / 78125 + 140544 / 390625 * y ^ 2 + 20736 / 390625 * (y ^ 2) ^ 2 +
          640896 / 390625 * x + 6912 / 15625 * x * y ^ 2 + 500544 / 390625 * x ^ 2 +
          41472 / 390625 * x ^ 2 * y ^ 2 + 6912 / 15625 * x ^ 3 + 20736 / 390625 * x ^ 4 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.leadingPrincipalSubmatrix_apply,
        show (Fin.castLE (by omega : 2 ≤ 4) 0) = 0 from rfl,
        show (Fin.castLE (by omega : 2 ≤ 4) 1) = 1 from rfl, h10, h00, h01, h11,
        Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Matrix.leadingPrincipalMinor_def, hM2]
    positivity
  · have hM3_eq : (H.leadingPrincipalSubmatrix (by omega : 3 ≤ 4)).det = bdf4C0 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.leadingPrincipalSubmatrix_apply,
        show (Fin.castLE (by omega : 3 ≤ 4) 0) = 0 from rfl,
        show (Fin.castLE (by omega : 3 ≤ 4) 1) = 1 from rfl,
        show (Fin.castLE (by omega : 3 ≤ 4) 2) = 2 from rfl,
        h10, h20, h21, h00, h01, h02, h11, h12, h22]
      apply Complex.ext <;>
        (simp only [bdf4C0, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    rw [Matrix.leadingPrincipalMinor_def, hM3_eq]
    dsimp only [bdf4C0]
    rw [Complex.ofReal_re]
    positivity
  · have hC0 : (H.submatrix Fin.succ (0 : Fin 4).succAbove).det = bdf4C0 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl,
        show ((0 : Fin 4).succAbove 0) = 1 by decide,
        show ((0 : Fin 4).succAbove 1) = 2 by decide,
        show ((0 : Fin 4).succAbove 2) = 3 by decide,
        h21, h31, h32, h11, h12, h13, h22, h23, h33]
      apply Complex.ext <;>
        (simp only [bdf4C0, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    have hC1 : (H.submatrix Fin.succ (1 : Fin 4).succAbove).det = bdf4C1 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl,
        show ((1 : Fin 4).succAbove 0) = 0 by decide,
        show ((1 : Fin 4).succAbove 1) = 2 by decide,
        show ((1 : Fin 4).succAbove 2) = 3 by decide,
        h10, h20, h30, h32, h12, h13, h22, h23, h33]
      apply Complex.ext <;>
        (simp only [bdf4C1, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    have hC2 : (H.submatrix Fin.succ (2 : Fin 4).succAbove).det = bdf4C2 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl,
        show ((2 : Fin 4).succAbove 0) = 0 by decide,
        show ((2 : Fin 4).succAbove 1) = 1 by decide,
        show ((2 : Fin 4).succAbove 2) = 3 by decide,
        h10, h20, h30, h21, h31, h11, h13, h23, h33]
      apply Complex.ext <;>
        (simp only [bdf4C2, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    have hC3 : (H.submatrix Fin.succ (3 : Fin 4).succAbove).det = bdf4C3 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl,
        show ((3 : Fin 4).succAbove 0) = 0 by decide,
        show ((3 : Fin 4).succAbove 1) = 1 by decide,
        show ((3 : Fin 4).succAbove 2) = 2 by decide,
        h10, h20, h30, h21, h31, h32, h11, h12, h22]
      apply Complex.ext <;>
        (simp only [bdf4C3, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    have hM4_xy : (H.det).re =
        (-(382205952 / 6103515625) * y ^ 6 + 429981696 / 152587890625 * y ^ 8 +
          1146617856 / 6103515625 * x + 16625958912 / 152587890625 * x * y ^ 2 -
          5685313536 / 30517578125 * x * y ^ 4 + 286654464 / 6103515625 * x * y ^ 6 +
          21049196544 / 30517578125 * x ^ 2 + 1258094592 / 6103515625 * x ^ 2 * y ^ 2 +
          644972544 / 6103515625 * x ^ 2 * y ^ 4 + 1719926784 / 152587890625 * x ^ 2 * y ^ 6 +
          170144907264 / 152587890625 * x ^ 3 + 13512572928 / 30517578125 * x ^ 3 * y ^ 2 +
          859963392 / 6103515625 * x ^ 3 * y ^ 4 + 6442094592 / 6103515625 * x ^ 4 +
          2436562944 / 6103515625 * x ^ 4 * y ^ 2 + 2579890176 / 152587890625 * x ^ 4 * y ^ 4 +
          19197886464 / 30517578125 * x ^ 5 + 859963392 / 6103515625 * x ^ 5 * y ^ 2 +
          1409384448 / 6103515625 * x ^ 6 + 1719926784 / 152587890625 * x ^ 6 * y ^ 2 +
          286654464 / 6103515625 * x ^ 7 + 429981696 / 152587890625 * x ^ 8) := by
      rw [det_fin_four_eq H, hC0, hC1, hC2, hC3, h00, h01, h02, h03]
      simp only [bdf4C0, bdf4C1, bdf4C2, bdf4C3, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    let bern10 : ℝ :=
      73383542784 / 762939453125 * v ^ 10 +
      651270788481024 / 476837158203125 * u * v ^ 9 +
      766747488357974016 / 298023223876953125 * u ^ 2 * v ^ 8 +
      1234232524733939712 / 1490116119384765625 * u ^ 3 * v ^ 7 +
      6274574542007577870336 / 931322574615478515625 * u ^ 4 * v ^ 6 +
      731274827222659658416128 / 23283064365386962890625 * u ^ 5 * v ^ 5 +
      154714700308851853923188736 / 2910383045673370361328125 * u ^ 6 * v ^ 4 +
      416123771524746345304163352576 / 9094947017729282379150390625 * u ^ 7 * v ^ 3 +
      195728577629286575940701257728 / 9094947017729282379150390625 * u ^ 8 * v ^ 2 +
      47811367904200060504771657728 / 9094947017729282379150390625 * u ^ 9 * v +
      4783296308041262787068952576 / 9094947017729282379150390625 * u ^ 10
    have hbern_pos : 0 < u * bern10 := by
      dsimp only [bern10]
      positivity
    have hv_eq : v = 1 - u := by linarith
    have hx' : x = 64 / 125 * u := hx
    have hy2' : y ^ 2 = 4 * u * (1 - u) := by rw [← hv_eq]; exact hy2
    have hM4_eq : (H.det).re = u * bern10 := by
      rw [hM4_xy, hx', show y ^ 8 = (y ^ 2) ^ 4 by ring, show y ^ 6 = (y ^ 2) ^ 3 by ring,
        show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2']
      dsimp only [bern10]
      rw [hv_eq]
      ring
    rw [Matrix.leadingPrincipalMinor_self, hM4_eq]
    exact hbern_pos

private noncomputable def modAMC0 (x y : ℝ) : ℂ :=
  ((1 + 19 / 16 * y ^ 2 + 829 / 2304 * y ^ 4 + 21 / 512 * y ^ 6 + 4 * x +
    667 / 216 * x * y ^ 2 + 267 / 512 * x * y ^ 4 + 313 / 48 * x ^ 2 +
    3197 / 1152 * x ^ 2 * y ^ 2 + 63 / 512 * x ^ 2 * y ^ 4 + 131 / 24 * x ^ 3 +
    267 / 256 * x ^ 3 * y ^ 2 + 1855 / 768 * x ^ 4 + 63 / 512 * x ^ 4 * y ^ 2 +
    267 / 512 * x ^ 5 + 21 / 512 * x ^ 6 : ℝ) : ℂ)

private noncomputable def modAMC1 (x y : ℝ) : ℂ :=
  ((-1 - 11 / 16 * y ^ 2 - 421 / 2304 * y ^ 4 - 3 * x - 491 / 432 * x * y ^ 2 -
    17 / 512 * x * y ^ 4 - 161 / 48 * x ^ 2 - 677 / 1152 * x ^ 2 * y ^ 2 -
    83 / 48 * x ^ 3 - 17 / 256 * x ^ 3 * y ^ 2 - 311 / 768 * x ^ 4 -
    17 / 512 * x ^ 5 : ℝ) : ℂ) +
  Complex.I * ((y + 49 / 48 * y ^ 3 + 61 / 256 * y ^ 5 + 8 / 3 * x * y +
    4 / 3 * x * y ^ 3 + 403 / 144 * x ^ 2 * y + 61 / 128 * x ^ 2 * y ^ 3 +
    4 / 3 * x ^ 3 * y + 61 / 256 * x ^ 4 * y : ℝ) : ℂ)

private noncomputable def modAMC2 (x y : ℝ) : ℂ :=
  ((1 - 13 / 16 * y ^ 2 - 1379 / 2304 * y ^ 4 - 15 / 512 * y ^ 6 + 2 * x -
    407 / 216 * x * y ^ 2 - 165 / 512 * x * y ^ 4 + 25 / 48 * x ^ 2 -
    1975 / 1152 * x ^ 2 * y ^ 2 - 45 / 512 * x ^ 2 * y ^ 4 - 31 / 24 * x ^ 3 -
    165 / 256 * x ^ 3 * y ^ 2 - 857 / 768 * x ^ 4 - 45 / 512 * x ^ 4 * y ^ 2 -
    165 / 512 * x ^ 5 - 15 / 512 * x ^ 6 : ℝ) : ℂ) +
  Complex.I * ((-2 * y - 25 / 24 * y ^ 3 - 5 / 128 * y ^ 5 - 4 * x * y -
    71 / 96 * x * y ^ 3 - 203 / 72 * x ^ 2 * y - 5 / 64 * x ^ 2 * y ^ 3 -
    71 / 96 * x ^ 3 * y - 5 / 128 * x ^ 4 * y : ℝ) : ℂ)

private noncomputable def modAMC3 (x y : ℝ) : ℂ :=
  ((-1 + 53 / 16 * y ^ 2 + 1115 / 2304 * y ^ 4 - x + 1447 / 432 * x * y ^ 2 +
    31 / 512 * x * y ^ 4 + 55 / 48 * x ^ 2 + 1243 / 1152 * x ^ 2 * y ^ 2 +
    79 / 48 * x ^ 3 + 31 / 256 * x ^ 3 * y ^ 2 + 457 / 768 * x ^ 4 +
    31 / 512 * x ^ 5 : ℝ) : ℂ) +
  Complex.I * ((3 * y - 15 / 16 * y ^ 3 - 57 / 256 * y ^ 5 + 19 / 6 * x * y -
    x * y ^ 3 - 13 / 48 * x ^ 2 * y - 57 / 128 * x ^ 2 * y ^ 3 - x ^ 3 * y -
    57 / 256 * x ^ 4 * y : ℝ) : ℂ)

private lemma modAM_schurCohn_posDef {z : ℂ} {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hx : z.re = (64 / 125 : ℝ) * u) (hy2 : z.im ^ 2 = 4 * u * v) :
    (schurCohnMatrix (multistepAscCoeffs 4 modAMA modAMB z)).PosDef := by
  set x : ℝ := z.re
  set y : ℝ := z.im
  have hx_nonneg : 0 ≤ x := by dsimp only [x]; linarith
  have hz_eq : z = (x : ℂ) + Complex.I * (y : ℂ) := complex_ofReal_re_add_I x y z rfl rfl
  let c := multistepAscCoeffs 4 modAMA modAMB z
  let H := schurCohnMatrix c
  let cRe : Fin 5 → ℝ := ![-(1 / 12) * x, 0, 5 / 12 * x, -1, 1 + 2 / 3 * x]
  let cIm : Fin 5 → ℝ := ![-(1 / 12) * y, 0, 5 / 12 * y, 0, 2 / 3 * y]
  have hc : ∀ k : Fin 5, c k = ((cRe k : ℝ) : ℂ) + Complex.I * ((cIm k : ℝ) : ℂ) := by
    intro k
    fin_cases k
    · simp only [c, multistepAscCoeffs_apply, modAMA, modAMB, hz_eq, cRe, cIm]
      push_cast; ring
    · simp [c, cRe, cIm, modAMA, modAMB, show (Fin.rev 1 : Fin 5) = 3 from rfl]
    · simp only [c, multistepAscCoeffs_apply, modAMA, modAMB, hz_eq, cRe, cIm]
      push_cast; ring
    · simp [c, cRe, cIm, modAMA, modAMB, show (Fin.rev 3 : Fin 5) = 1 from rfl]
    · simp only [c, multistepAscCoeffs_apply, modAMA, modAMB, hz_eq, cRe, cIm]
      push_cast; ring
  have hH_herm : H.IsHermitian := isHermitian_schurCohnMatrix c
  have h00 : H 0 0 = ((1 + 7 / 16 * y ^ 2 + 4 / 3 * x + 7 / 16 * x ^ 2 : ℝ) : ℂ) := by
    rw [show H 0 0 = schurCohnMatrix c 0 0 from rfl, schurCohn4_re_im c cRe cIm hc 0 0]
    exact complex_ofReal_add_I_eq_real (by simp [cRe, cIm]; ring) (by simp [cRe, cIm]; ring)
  have h01 : H 0 1 = (((-1 - 2 / 3 * x : ℝ) : ℂ) +
      Complex.I * ((-(2 / 3) * y : ℝ) : ℂ)) := by
    rw [show H 0 1 = schurCohnMatrix c 0 1 from rfl, schurCohn4_re_im c cRe cIm hc 0 1]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm]; ring) (by simp [cRe, cIm])
  have h02 : H 0 2 = (((5 / 16 * y ^ 2 + 5 / 12 * x + 5 / 16 * x ^ 2 : ℝ) : ℂ) +
      Complex.I * ((-(5 / 12) * y : ℝ) : ℂ)) := by
    rw [show H 0 2 = schurCohnMatrix c 0 2 from rfl, schurCohn4_re_im c cRe cIm hc 0 2]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm]; ring) (by simp [cRe, cIm]; ring)
  have h03 : H 0 3 = (((-(1 / 12) * x : ℝ) : ℂ) + Complex.I * ((1 / 12 * y : ℝ) : ℂ)) := by
    rw [show H 0 3 = schurCohnMatrix c 0 3 from rfl, schurCohn4_re_im c cRe cIm hc 0 3]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm]) (by simp [cRe, cIm])
  have h11 : H 1 1 = ((2 + 7 / 16 * y ^ 2 + 4 / 3 * x + 7 / 16 * x ^ 2 : ℝ) : ℂ) := by
    rw [show H 1 1 = schurCohnMatrix c 1 1 from rfl, schurCohn4_re_im c cRe cIm hc 1 1]
    exact complex_ofReal_add_I_eq_real (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h12 : H 1 2 = (((-1 - 13 / 12 * x : ℝ) : ℂ) +
      Complex.I * ((-(1 / 4) * y : ℝ) : ℂ)) := by
    rw [show H 1 2 = schurCohnMatrix c 1 2 from rfl, schurCohn4_re_im c cRe cIm hc 1 2]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h13 : H 1 3 = (((5 / 16 * y ^ 2 + 5 / 12 * x + 5 / 16 * x ^ 2 : ℝ) : ℂ) +
      Complex.I * ((-(5 / 12) * y : ℝ) : ℂ)) := by
    rw [show H 1 3 = schurCohnMatrix c 1 3 from rfl, schurCohn4_re_im c cRe cIm hc 1 3]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h22 : H 2 2 = ((2 + 7 / 16 * y ^ 2 + 4 / 3 * x + 7 / 16 * x ^ 2 : ℝ) : ℂ) := by
    rw [show H 2 2 = schurCohnMatrix c 2 2 from rfl, schurCohn4_re_im c cRe cIm hc 2 2]
    exact complex_ofReal_add_I_eq_real (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h23 : H 2 3 = (((-1 - 2 / 3 * x : ℝ) : ℂ) +
      Complex.I * ((-(2 / 3) * y : ℝ) : ℂ)) := by
    rw [show H 2 3 = schurCohnMatrix c 2 3 from rfl, schurCohn4_re_im c cRe cIm hc 2 3]
    exact complex_ofReal_add_I_eq (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ])
  have h33 : H 3 3 = ((1 + 7 / 16 * y ^ 2 + 4 / 3 * x + 7 / 16 * x ^ 2 : ℝ) : ℂ) := by
    rw [show H 3 3 = schurCohnMatrix c 3 3 from rfl, schurCohn4_re_im c cRe cIm hc 3 3]
    exact complex_ofReal_add_I_eq_real (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
      (by simp [cRe, cIm, Finset.sum_range_succ]; ring)
  have h10 : H 1 0 = (((-1 - 2 / 3 * x : ℝ) : ℂ) + Complex.I * ((2 / 3 * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 1 0).symm, h01]; apply Complex.ext <;> simp
  have h20 : H 2 0 = (((5 / 16 * y ^ 2 + 5 / 12 * x + 5 / 16 * x ^ 2 : ℝ) : ℂ) +
      Complex.I * ((5 / 12 * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 2 0).symm, h02]; apply Complex.ext <;> simp
  have h30 : H 3 0 = (((-(1 / 12) * x : ℝ) : ℂ) + Complex.I * ((-(1 / 12) * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 3 0).symm, h03]; apply Complex.ext <;> simp
  have h21 : H 2 1 = (((-1 - 13 / 12 * x : ℝ) : ℂ) + Complex.I * ((1 / 4 * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 2 1).symm, h12]; apply Complex.ext <;> simp
  have h31 : H 3 1 = (((5 / 16 * y ^ 2 + 5 / 12 * x + 5 / 16 * x ^ 2 : ℝ) : ℂ) +
      Complex.I * ((5 / 12 * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 3 1).symm, h13]; apply Complex.ext <;> simp
  have h32 : H 3 2 = (((-1 - 2 / 3 * x : ℝ) : ℂ) + Complex.I * ((2 / 3 * y : ℝ) : ℂ)) := by
    rw [(hH_herm.apply 3 2).symm, h23]; apply Complex.ext <;> simp
  rw [isHermitian_posDef_iff_leadingPrincipalMinor_re_pos hH_herm]
  intro p hp
  interval_cases p
  · simp
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one,
      Matrix.leadingPrincipalSubmatrix_apply, show (Fin.castLE (by omega : 1 ≤ 4) 0) = 0 from rfl,
      h00, Complex.ofReal_re]
    positivity
  · have hM2 : (H.leadingPrincipalSubmatrix (by omega : 2 ≤ 4)).det.re =
        1 + 125 / 144 * y ^ 2 + 49 / 256 * (y ^ 2) ^ 2 + 8 / 3 * x + 7 / 6 * x * y ^ 2 +
          127 / 48 * x ^ 2 + 49 / 128 * x ^ 2 * y ^ 2 + 7 / 6 * x ^ 3 + 49 / 256 * x ^ 4 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.leadingPrincipalSubmatrix_apply,
        show (Fin.castLE (by omega : 2 ≤ 4) 0) = 0 from rfl,
        show (Fin.castLE (by omega : 2 ≤ 4) 1) = 1 from rfl, h10, h00, h01, h11,
        Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Matrix.leadingPrincipalMinor_def, hM2]
    positivity
  · have hM3_eq : (H.leadingPrincipalSubmatrix (by omega : 3 ≤ 4)).det = modAMC0 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.leadingPrincipalSubmatrix_apply,
        show (Fin.castLE (by omega : 3 ≤ 4) 0) = 0 from rfl,
        show (Fin.castLE (by omega : 3 ≤ 4) 1) = 1 from rfl,
        show (Fin.castLE (by omega : 3 ≤ 4) 2) = 2 from rfl,
        h10, h20, h21, h00, h01, h02, h11, h12, h22]
      apply Complex.ext <;>
        (simp only [modAMC0, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    rw [Matrix.leadingPrincipalMinor_def, hM3_eq]
    dsimp only [modAMC0]
    rw [Complex.ofReal_re]
    positivity
  · have hC0 : (H.submatrix Fin.succ (0 : Fin 4).succAbove).det = modAMC0 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl,
        show ((0 : Fin 4).succAbove 0) = 1 by decide,
        show ((0 : Fin 4).succAbove 1) = 2 by decide,
        show ((0 : Fin 4).succAbove 2) = 3 by decide,
        h21, h31, h32, h11, h12, h13, h22, h23, h33]
      apply Complex.ext <;>
        (simp only [modAMC0, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    have hC1 : (H.submatrix Fin.succ (1 : Fin 4).succAbove).det = modAMC1 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl,
        show ((1 : Fin 4).succAbove 0) = 0 by decide,
        show ((1 : Fin 4).succAbove 1) = 2 by decide,
        show ((1 : Fin 4).succAbove 2) = 3 by decide,
        h10, h20, h30, h32, h12, h13, h22, h23, h33]
      apply Complex.ext <;>
        (simp only [modAMC1, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    have hC2 : (H.submatrix Fin.succ (2 : Fin 4).succAbove).det = modAMC2 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl,
        show ((2 : Fin 4).succAbove 0) = 0 by decide,
        show ((2 : Fin 4).succAbove 1) = 1 by decide,
        show ((2 : Fin 4).succAbove 2) = 3 by decide,
        h10, h20, h30, h21, h31, h11, h13, h23, h33]
      apply Complex.ext <;>
        (simp only [modAMC2, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    have hC3 : (H.submatrix Fin.succ (3 : Fin 4).succAbove).det = modAMC3 x y := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl,
        show ((3 : Fin 4).succAbove 0) = 0 by decide,
        show ((3 : Fin 4).succAbove 1) = 1 by decide,
        show ((3 : Fin 4).succAbove 2) = 2 by decide,
        h10, h20, h30, h21, h31, h32, h11, h12, h22]
      apply Complex.ext <;>
        (simp only [modAMC3, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring)
    have hM4_xy : (H.det).re =
        (-(3 / 4) * y ^ 4 - 35 / 192 * y ^ 6 + 9 / 1024 * y ^ 8 + 2 * x + 53 / 24 * x * y ^ 2 +
          137 / 1152 * x * y ^ 4 + 87 / 512 * x * y ^ 6 + 8 * x ^ 2 +
          142 / 27 * x ^ 2 * y ^ 2 + 713 / 768 * x ^ 2 * y ^ 4 + 9 / 256 * x ^ 2 * y ^ 6 +
          103 / 8 * x ^ 3 + 2953 / 576 * x ^ 3 * y ^ 2 + 261 / 512 * x ^ 3 * y ^ 4 +
          43 / 4 * x ^ 4 + 923 / 384 * x ^ 4 * y ^ 2 + 27 / 512 * x ^ 4 * y ^ 4 +
          641 / 128 * x ^ 5 + 261 / 512 * x ^ 5 * y ^ 2 + 331 / 256 * x ^ 6 +
          9 / 256 * x ^ 6 * y ^ 2 + 87 / 512 * x ^ 7 + 9 / 1024 * x ^ 8) := by
      rw [det_fin_four_eq H, hC0, hC1, hC2, hC3, h00, h01, h02, h03]
      simp only [modAMC0, modAMC1, modAMC2, modAMC3, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    let bern7 : ℝ :=
      128 / 125 * v ^ 7 +
      83804 / 46875 * u * v ^ 6 +
      276886433 / 52734375 * u ^ 2 * v ^ 5 +
      1740644092651 / 26367187500 * u ^ 3 * v ^ 4 +
      39474993684427 / 274658203125 * u ^ 4 * v ^ 3 +
      12727272764550772 / 102996826171875 * u ^ 5 * v ^ 2 +
      585120309590328608 / 12874603271484375 * u ^ 6 * v +
      345053504313850496 / 59604644775390625 * u ^ 7
    have hbern_pos : 0 < u * bern7 := by
      dsimp only [bern7]
      positivity
    have hv_eq : v = 1 - u := by linarith
    have hx' : x = 64 / 125 * u := hx
    have hy2' : y ^ 2 = 4 * u * (1 - u) := by rw [← hv_eq]; exact hy2
    have hM4_eq : (H.det).re = u * bern7 := by
      rw [hM4_xy, hx', show y ^ 8 = (y ^ 2) ^ 4 by ring, show y ^ 6 = (y ^ 2) ^ 3 by ring,
        show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2']
      dsimp only [bern7]
      rw [hv_eq]
      ring
    rw [Matrix.leadingPrincipalMinor_self, hM4_eq]
    exact hbern_pos

/-- At `N_x = 128`, `Δt = 1 / 128`, and `ν = 10⁻³`, every eigenvalue `λ ∈ σ(A)` of the discrete
advection–diffusion matrix satisfies `a₀ + Δt λ b₀ ≠ 0` and the Dahlquist root condition for
`bdf4Method`. -/
theorem bdf4_advectionDiffusion_128_rootCondition :
    let A := (advectionDiffusionMatrix 128 (1 / 1000)).map Complex.ofReal
    (∀ lam ∈ spectrum ℂ A, (bdf4A 0 : ℂ) + ((1 / 128 : ℝ) : ℂ) * lam * (bdf4B 0 : ℂ) ≠ 0) ∧
      ∀ lam ∈ spectrum ℂ A,
        LinearMultistep.SatisfiesDahlquistRootCondition
          (multistepCharPoly 4 bdf4A bdf4B (((1 / 128 : ℝ) : ℂ) * lam)) := by
  dsimp only
  obtain ⟨hP, hdiag⟩ := advectionDiffusionMatrix_diagonalization (N_x := 128) (1 / 1000)
  have hspec := isRightHalfPlaneSpectrum_advectionDiffusionMatrix (N_x := 128) (ν := 1 / 1000)
    (by norm_num)
  refine ⟨fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · intro h0
    have hre := congrArg Complex.re h0
    have hlre : 0 ≤ lam.re := hspec lam hlam
    simp only [bdf4A, bdf4B, Fin.isValue, Matrix.cons_val_zero, Complex.add_re, Complex.ofReal_one,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.zero_re] at hre
    nlinarith
  · obtain ⟨k, rfl⟩ := (mem_spectrum_iff_of_diagonalized hP hdiag).mp hlam
    by_cases hk : (k : ℕ) = 0
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      have hlam0 : advectionDiffusionEigenvalue 128 (1 / 1000) 0 = 0 := by
        simp [advectionDiffusionEigenvalue_def]
      rw [hlam0, mul_zero]
      have hpoly : multistepCharPoly 4 bdf4A bdf4B 0 = bdf4Method.rhoPoly.map (algebraMap ℝ ℂ) := by
        rw [multistepCharPoly_eq_stabilityPoly, bdf4Method_def, neg_zero,
          LinearMultistep.stabilityPoly_def, map_zero, zero_mul, sub_zero]
      rw [hpoly]
      intro ζ hζ
      have h1 : Polynomial.aeval ζ bdf4Method.rhoPoly = 0 := by
        simpa [Polynomial.coe_aeval_eq_eval, Polynomial.eval_map, Polynomial.aeval_def] using hζ
      obtain ⟨hle, hsimp⟩ := bdf4_rhoPoly_satisfiesRoot ζ h1
      refine ⟨hle, fun h1' hd0 ↦ hsimp h1' ?_⟩
      rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map] at hd0
      simpa [Polynomial.aeval_def] using hd0
    · obtain ⟨hu, hv, huv, hx, hy2⟩ := advectionDiffusion_128_mode_params k hk
      rw [← multistepAscCoeffs_poly_eq]
      exact satisfiesDahlquistRootCondition_of_posDef_schurCohnMatrix (by decide : 1 ≤ 4)
        (bdf4_schurCohn_posDef hu hv huv hx hy2)

/-- PinT preconditioned convergence for four-step BDF4 on the 128-point advection–diffusion
problem (`N_x = 128`, `Δt = Δx = 1 / 128`, `ν = 10⁻³`). -/
theorem bdf4_advectionDiffusion_128_convergence :
    let A := (advectionDiffusionMatrix 128 (1 / 1000)).map Complex.ofReal
    let Δt : ℝ := 1 / 128
    ∃ c ≥ (1 : ℝ), ∀ {M : ℕ}, 4 < M → ∀ {α : ℝ}, 0 ≤ α → α < 1 / c →
      ∀ {b_rhs uExact : Fin M × Fin 128 → ℂ} (u₀ : Fin M × Fin 128 → ℂ),
        multistepAllAtOnce M 4 bdf4A bdf4B Δt A *ᵥ uExact = b_rhs →
        IsUnit (multistepPrecond M 4 bdf4A bdf4B α Δt A) ∧
          (∀ k : ℕ, ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (Matrix.posDFTMatrix 128)⁻¹) *ᵥ
              (precondIter (multistepAllAtOnce M 4 bdf4A bdf4B Δt A)
                (multistepPrecond M 4 bdf4A bdf4B α Δt A) b_rhs u₀ (k + 1) - uExact)‖ ≤
            (c * α / (1 - c * α)) *
              ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (Matrix.posDFTMatrix 128)⁻¹) *ᵥ
                (precondIter (multistepAllAtOnce M 4 bdf4A bdf4B Δt A)
                  (multistepPrecond M 4 bdf4A bdf4B α Δt A) b_rhs u₀ k - uExact)‖) ∧
          (∀ k : ℕ, ‖precondIter (multistepAllAtOnce M 4 bdf4A bdf4B Δt A)
              (multistepPrecond M 4 bdf4A bdf4B α Δt A) b_rhs u₀ k - uExact‖ ≤
            ‖(1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Matrix.posDFTMatrix 128‖ *
              (c * α / (1 - c * α)) ^ k *
              ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (Matrix.posDFTMatrix 128)⁻¹) *ᵥ
                (u₀ - uExact)‖) ∧
          (α < 1 / (2 * c) → Filter.Tendsto (fun k : ℕ ↦ ‖precondIter
              (multistepAllAtOnce M 4 bdf4A bdf4B Δt A)
              (multistepPrecond M 4 bdf4A bdf4B α Δt A) b_rhs u₀ k - uExact‖)
            Filter.atTop (nhds 0)) := by
  dsimp only
  obtain ⟨hP, hdiag⟩ := advectionDiffusionMatrix_diagonalization (N_x := 128) (1 / 1000)
  obtain ⟨hlead, hcond⟩ := bdf4_advectionDiffusion_128_rootCondition
  exact multistep_precondIter_err_bound (by decide : 1 ≤ 4) bdf4A bdf4B (1 / 128) hP hdiag
    hlead hcond

/-- At `N_x = 128`, `Δt = 1 / 128`, and `ν = 10⁻³`, every eigenvalue `λ ∈ σ(A)` of the discrete
advection–diffusion matrix satisfies `a₀ + Δt λ b₀ ≠ 0` and the Dahlquist root condition for
`modAMMethod`. -/
theorem modAM_advectionDiffusion_128_rootCondition :
    let A := (advectionDiffusionMatrix 128 (1 / 1000)).map Complex.ofReal
    (∀ lam ∈ spectrum ℂ A, (modAMA 0 : ℂ) + ((1 / 128 : ℝ) : ℂ) * lam * (modAMB 0 : ℂ) ≠ 0) ∧
      ∀ lam ∈ spectrum ℂ A,
        LinearMultistep.SatisfiesDahlquistRootCondition
          (multistepCharPoly 4 modAMA modAMB (((1 / 128 : ℝ) : ℂ) * lam)) := by
  dsimp only
  obtain ⟨hP, hdiag⟩ := advectionDiffusionMatrix_diagonalization (N_x := 128) (1 / 1000)
  have hspec := isRightHalfPlaneSpectrum_advectionDiffusionMatrix (N_x := 128) (ν := 1 / 1000)
    (by norm_num)
  refine ⟨fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · intro h0
    have hre := congrArg Complex.re h0
    have hlre : 0 ≤ lam.re := hspec lam hlam
    simp only [modAMA, modAMB, Fin.isValue, Matrix.cons_val_zero, Complex.add_re,
      Complex.ofReal_one, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hre
    nlinarith
  · obtain ⟨k, rfl⟩ := (mem_spectrum_iff_of_diagonalized hP hdiag).mp hlam
    by_cases hk : (k : ℕ) = 0
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      have hlam0 : advectionDiffusionEigenvalue 128 (1 / 1000) 0 = 0 := by
        simp [advectionDiffusionEigenvalue_def]
      rw [hlam0, mul_zero]
      have hpoly : multistepCharPoly 4 modAMA modAMB 0 =
          modAMMethod.rhoPoly.map (algebraMap ℝ ℂ) := by
        rw [multistepCharPoly_eq_stabilityPoly, modAMMethod_def, neg_zero,
          LinearMultistep.stabilityPoly_def, map_zero, zero_mul, sub_zero]
      rw [hpoly]
      intro ζ hζ
      have h1 : Polynomial.aeval ζ modAMMethod.rhoPoly = 0 := by
        simpa [Polynomial.coe_aeval_eq_eval, Polynomial.eval_map, Polynomial.aeval_def] using hζ
      obtain ⟨hle, hsimp⟩ := modAM_rhoPoly_satisfiesRoot ζ h1
      refine ⟨hle, fun h1' hd0 ↦ hsimp h1' ?_⟩
      rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map] at hd0
      simpa [Polynomial.aeval_def] using hd0
    · obtain ⟨hu, hv, huv, hx, hy2⟩ := advectionDiffusion_128_mode_params k hk
      rw [← multistepAscCoeffs_poly_eq]
      exact satisfiesDahlquistRootCondition_of_posDef_schurCohnMatrix (by decide : 1 ≤ 4)
        (modAM_schurCohn_posDef hu hv huv hx hy2)

/-- PinT preconditioned convergence for four-step modified Adams–Moulton on the 128-point
advection–diffusion problem (`N_x = 128`, `Δt = Δx = 1 / 128`, `ν = 10⁻³`). -/
theorem modAM_advectionDiffusion_128_convergence :
    let A := (advectionDiffusionMatrix 128 (1 / 1000)).map Complex.ofReal
    let Δt : ℝ := 1 / 128
    ∃ c ≥ (1 : ℝ), ∀ {M : ℕ}, 4 < M → ∀ {α : ℝ}, 0 ≤ α → α < 1 / c →
      ∀ {b_rhs uExact : Fin M × Fin 128 → ℂ} (u₀ : Fin M × Fin 128 → ℂ),
        multistepAllAtOnce M 4 modAMA modAMB Δt A *ᵥ uExact = b_rhs →
        IsUnit (multistepPrecond M 4 modAMA modAMB α Δt A) ∧
          (∀ k : ℕ, ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (Matrix.posDFTMatrix 128)⁻¹) *ᵥ
              (precondIter (multistepAllAtOnce M 4 modAMA modAMB Δt A)
                (multistepPrecond M 4 modAMA modAMB α Δt A) b_rhs u₀ (k + 1) - uExact)‖ ≤
            (c * α / (1 - c * α)) *
              ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (Matrix.posDFTMatrix 128)⁻¹) *ᵥ
                (precondIter (multistepAllAtOnce M 4 modAMA modAMB Δt A)
                  (multistepPrecond M 4 modAMA modAMB α Δt A) b_rhs u₀ k - uExact)‖) ∧
          (∀ k : ℕ, ‖precondIter (multistepAllAtOnce M 4 modAMA modAMB Δt A)
              (multistepPrecond M 4 modAMA modAMB α Δt A) b_rhs u₀ k - uExact‖ ≤
            ‖(1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Matrix.posDFTMatrix 128‖ *
              (c * α / (1 - c * α)) ^ k *
              ‖((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (Matrix.posDFTMatrix 128)⁻¹) *ᵥ
                (u₀ - uExact)‖) ∧
          (α < 1 / (2 * c) → Filter.Tendsto (fun k : ℕ ↦ ‖precondIter
              (multistepAllAtOnce M 4 modAMA modAMB Δt A)
              (multistepPrecond M 4 modAMA modAMB α Δt A) b_rhs u₀ k - uExact‖)
            Filter.atTop (nhds 0)) := by
  dsimp only
  obtain ⟨hP, hdiag⟩ := advectionDiffusionMatrix_diagonalization (N_x := 128) (1 / 1000)
  obtain ⟨hlead, hcond⟩ := modAM_advectionDiffusion_128_rootCondition
  exact multistep_precondIter_err_bound (by decide : 1 ≤ 4) modAMA modAMB (1 / 128) hP hdiag
    hlead hcond

end AdvectionDiffusion128

end Papers.arxiv_2102_04646
