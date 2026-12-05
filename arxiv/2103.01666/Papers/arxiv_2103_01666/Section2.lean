module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Vsevolod G. Sorokin,
   "Exact Solutions and Reductions of Nonlinear Diffusion PDEs of Pantograph Type",
   arXiv:2103.01666 (v1), https://arxiv.org/abs/2103.01666. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01666.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 2: Pantograph-Type PDEs with `u = u(x, t)` and `w = u(px, qt)`

Formalizes all equations (Equations 1–11), Remarks, and non-vacuity examples from Section 2
(`s:2`, lines 336–551) of Polyanin & Sorokin (`arXiv:2103.01666v1`).

## Main declarations

- Equations 1–4 (`eq1_selfSimilar_reduction`–`eq4_log_selfSimilar_reduction`) and Remark 1
  (`eq1_remark_delay_regime`, `eq1_remark_scaling_witnesses`).
- Equation 5 and Remark (`eq5_remark_mul_sep_reduction`, `eq5_mul_sep_reduction`).
- Equations 6–9 (`eq6_selfSimilar_reduction`–`eq9_log_flux_reduction`) and Equation 9 stray
  `= 0` counterexample (`eq9_stray_zero_impossible_at_zero`).
- Equation 10 and Remark (`eq10_remark_implicit_reduction`, `eq10_remark_affine_reduction`,
  `eq10_implicit_reduction`).
- Equation 11 (`eq11_travelingWave_reduction`).
- Non-vacuity examples (`eq1_nonvacuity_example`, `eq5_nonvacuity_example`,
  `eq9_nonvacuity_and_erratum_example`, `eq10_nonvacuity_example`, `eq11_nonvacuity_example`).

## Source correspondence

- `arXiv:2103.01666v1`, Section 2 (`s:2`), Equations (1)–(11) and Remarks (lines 336–551).

## Formalization notes

- Equation 9 (`main.tex:504`) prints `LHS = RHS = 0`; the repaired theorem proves `LHS = RHS`,
  and `eq9_stray_zero_impossible_at_zero` shows the stray `= 0` fails at `z = 0` for `μ ≠ 0`.
-/

public section

namespace Papers.arxiv_2103_01666

open Filter Topology

private lemma scale_selfSimilar {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (p x r : ℝ) :
    p * x * (q * t) ^ r = (p * q ^ r) * (x * t ^ r) := by
  rw [Real.mul_rpow hq.le ht.le]; ring

private lemma rpow_scale_pow {t : ℝ} (ht : 0 < t) (α k y : ℝ) :
    (t ^ α * y) ^ k = t ^ (α * k) * y ^ k := by
  rw [mul_rpow_of_pos_left (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le]

private lemma rpow_prod_scale_pow {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (α k y : ℝ) :
    ((q * t) ^ α * y) ^ k = q ^ (α * k) * t ^ (α * k) * y ^ k := by
  rw [Real.mul_rpow hq.le ht.le, mul_rpow_of_pos_left
      (mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos ht _)),
    Real.mul_rpow (Real.rpow_pos_of_pos hq _).le (Real.rpow_pos_of_pos ht _).le,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul ht.le]

private lemma exp_log_shift {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : c ≠ 0) (lam y : ℝ) :
    Real.exp (lam * (y - (1 / c) * Real.log t)) = t ^ (-(lam / c)) * Real.exp (lam * y) := by
  rw [show lam * (y - 1 / c * Real.log t) = Real.log t * (-(lam / c)) + lam * y from by
      field_simp [hc]; ring,
    Real.exp_add, ← Real.rpow_def_of_pos ht]

private lemma eq2_selfSimilar_aux
    {U : ℝ → ℝ} {a b m k p q x t : ℝ} (hmk : k ≠ 1 - m) (ht : 0 < t) (hq : 0 < q)
    (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hode : let z := x * t ^ (-(1 / 2 : ℝ)); let s := p * q ^ (-(1 / 2 : ℝ))
      a * deriv (deriv U) z + (1 / 2 : ℝ) * z * deriv U z -
        (1 / (1 - m - k)) * U z + b * q ^ (k / (1 - m - k)) * U z ^ m * U (s * z) ^ k = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (1 / (1 - m - k)) * U (x' * t' ^ (-(1 / 2 : ℝ)))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + b * u x t ^ m * w x t ^ k := by
  intro u w
  have hmk0 : 1 - m - k ≠ 0 := sub_ne_zero.mpr fun h ↦ hmk (by linarith)
  set α := 1 / (1 - m - k); set z := x * t ^ (-(1 / 2 : ℝ)); set s := p * q ^ (-(1 / 2 : ℝ))
  have hdt := partialT_rpow_selfSimilar (α := α) (r := -(1 / 2 : ℝ)) (x := x) ht
    hU.differentiableAt
  have hdxx := partialXX_rpow_selfSimilar (α := α) (r := -(1 / 2 : ℝ)) (x := x) ht hU hU'
  have hum : u x t ^ m = t ^ (m / (1 - m - k)) * U z ^ m := by
    dsimp [u]; rw [rpow_scale_pow ht, show α * m = m / (1 - m - k) from by dsimp [α]; ring]
  have hwk : w x t ^ k = q ^ (k / (1 - m - k)) * t ^ (k / (1 - m - k)) * U (s * z) ^ k := by
    dsimp [w, u]; rw [scale_selfSimilar ht hq, rpow_prod_scale_pow ht hq,
      show α * k = k / (1 - m - k) from by dsimp [α]; ring]
  have hpow : t ^ (m / (1 - m - k)) * t ^ (k / (1 - m - k)) = t ^ ((m + k) / (1 - m - k)) := by
    rw [← Real.rpow_add ht, add_div]
  have he1 : α - 1 = (m + k) / (1 - m - k) := by dsimp [α]; field_simp [hmk0]; ring
  have he2 : α + 2 * (-(1 / 2 : ℝ)) = (m + k) / (1 - m - k) := by
    dsimp [α]; field_simp [hmk0]; ring
  change partialT u x t = a * partialXX u x t + b * u x t ^ m * w x t ^ k
  rw [hdt, hdxx, he1, he2, hum, hwk]
  have hlin : α * U z + -(1 / 2 : ℝ) * z * deriv U z =
      a * deriv (deriv U) z + b * q ^ (k / (1 - m - k)) * U z ^ m * U (s * z) ^ k := by
    dsimp [α]; linarith [hode]
  rw [show (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) =
    -(1 / 2 : ℝ) * z * deriv U z from rfl, hlin,
    show t ^ ((m + k) / (1 - m - k)) * (a * deriv (deriv U) z + b * q ^ (k / (1 - m - k)) *
      U z ^ m * U (s * z) ^ k) = a * (t ^ ((m + k) / (1 - m - k)) * deriv (deriv U) z) +
      b * t ^ ((m + k) / (1 - m - k)) * (q ^ (k / (1 - m - k)) * U z ^ m * U (s * z) ^ k)
      from by ring, ← hpow]; ring

private lemma eq4_log_aux
    {U : ℝ → ℝ} {a b mu lam p q x t : ℝ} (hml : mu ≠ -lam) (ht : 0 < t) (hq : 0 < q)
    (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hode : let z := x * t ^ (-(1 / 2 : ℝ)); let s := p * q ^ (-(1 / 2 : ℝ))
      a * deriv (deriv U) z + (1 / 2 : ℝ) * z * deriv U z + 1 / (mu + lam) +
        b * q ^ (-(lam / (mu + lam))) * Real.exp (mu * U z + lam * U (s * z)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) - (1 / (mu + lam)) * Real.log t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + b * Real.exp (mu * u x t + lam * w x t) := by
  intro u w
  have hml0 : mu + lam ≠ 0 := by intro h; apply hml; linarith
  set z := x * t ^ (-(1 / 2 : ℝ)); set s := p * q ^ (-(1 / 2 : ℝ))
  have hu_eq : u = fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) + (-(1 / (mu + lam))) * Real.log t' :=
    by ext x' t'; ring
  have hdt : partialT u x t = t⁻¹ * (-(1 / 2 : ℝ) * z * deriv U z + -(1 / (mu + lam))) := by
    rw [hu_eq]; exact partialT_log_selfSimilar (c := -(1 / (mu + lam))) (r := -(1 / 2 : ℝ))
      (x := x) ht hU.differentiableAt
  have hdxx : partialXX u x t = t⁻¹ * deriv (deriv U) z := by
    rw [hu_eq, partialXX_log_selfSimilar (c := -(1 / (mu + lam))) (r := -(1 / 2 : ℝ)) (x := x)
      ht hU hU', show (2 : ℝ) * -(1 / 2 : ℝ) = -1 from by norm_num, Real.rpow_neg_one]
  have hexp_uw : Real.exp (mu * u x t + lam * w x t) =
      q ^ (-(lam / (mu + lam))) * t⁻¹ * Real.exp (mu * U z + lam * U (s * z)) := by
    dsimp [w, u]
    rw [scale_selfSimilar ht hq, Real.exp_add, exp_log_shift ht hml0,
      exp_log_shift (mul_pos hq ht) hml0, Real.mul_rpow hq.le ht.le]
    have hpow : t ^ (-(mu / (mu + lam))) * t ^ (-(lam / (mu + lam))) = t⁻¹ := by
      rw [← Real.rpow_add ht, show -(mu / (mu + lam)) + -(lam / (mu + lam)) = -1 from by
        field_simp [hml0]; ring, Real.rpow_neg_one]
    rw [show t ^ (-(mu / (mu + lam))) * Real.exp (mu * U z) *
        (q ^ (-(lam / (mu + lam))) * t ^ (-(lam / (mu + lam))) * Real.exp (lam * U (s * z))) =
      q ^ (-(lam / (mu + lam))) * (t ^ (-(mu / (mu + lam))) * t ^ (-(lam / (mu + lam)))) *
        (Real.exp (mu * U z) * Real.exp (lam * U (s * z))) from by ring, hpow, ← Real.exp_add]
  change partialT u x t = a * partialXX u x t + b * Real.exp (mu * u x t + lam * w x t)
  rw [hdt, hdxx, hexp_uw, show -(1 / 2 : ℝ) * z * deriv U z + -(1 / (mu + lam)) =
    a * deriv (deriv U) z + b * q ^ (-(lam / (mu + lam))) * Real.exp (mu * U z + lam * U (s * z))
    from by linarith [hode]]; ring

/-! ### Subsection 2.1: Equations Containing Free Parameters (Equations 1–5) -/

/-- **Equation 1** (`eq:001`–`eq:003`): Self-similar reduction of `u_t = a u_{xx} + b w^k`
with `w = u(px, qt)`, `k ≠ 1`, `u(x, t) = t^{1/(1-k)} U(x t^{-1/2})`. -/
theorem eq1_selfSimilar_reduction
    {U : ℝ → ℝ} {a b k p q x t : ℝ} (hk : k ≠ 1) (ht : 0 < t) (hq : 0 < q)
    (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hode : let z := x * t ^ (-(1 / 2 : ℝ)); let s := p * q ^ (-(1 / 2 : ℝ))
      a * deriv (deriv U) z + (1 / 2 : ℝ) * z * deriv U z -
        (1 / (1 - k)) * U z + b * q ^ (k / (1 - k)) * U (s * z) ^ k = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (1 / (1 - k)) * U (x' * t' ^ (-(1 / 2 : ℝ)))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + b * w x t ^ k := by
  have h := eq2_selfSimilar_aux (m := 0) (k := k) (a := a) (b := b) (p := p) (q := q)
    (x := x) (t := t) (by simpa using hk) ht hq hU hU' (by simpa using hode)
  simpa using h

/-- **Remark after Equation 1**: Delay/non-delay/contracted regimes `s < 1`, `s = 1`, `s > 1`
for `s = p q^{-1/2}` with `0 < q`. -/
theorem eq1_remark_delay_regime {p q : ℝ} (hq : 0 < q) :
    let s := p * q ^ (-(1 / 2 : ℝ))
    (s = 1 ↔ p = q ^ (1 / 2 : ℝ)) ∧ (s < 1 ↔ p < q ^ (1 / 2 : ℝ)) ∧
    (1 < s ↔ q ^ (1 / 2 : ℝ) < p) := by
  intro s
  have hqpos : 0 < q ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq _
  have hs : s = p / q ^ (1 / 2 : ℝ) := by dsimp [s]; rw [Real.rpow_neg hq.le, ← div_eq_mul_inv]
  rw [hs, div_eq_one_iff_eq hqpos.ne', div_lt_one hqpos, one_lt_div hqpos]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **Remark after Equation 1**: Both `0 < p, q < 1` and `1 < p, q` realize all three regimes
`s < 1`, `s = 1`, and `1 < s` for `s = p q^{-1/2}`. -/
theorem eq1_remark_scaling_witnesses :
    (∃ p q : ℝ, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ p * q ^ (-(1 / 2 : ℝ)) < 1) ∧
    (∃ p q : ℝ, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ p * q ^ (-(1 / 2 : ℝ)) = 1) ∧
    (∃ p q : ℝ, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 1 < p * q ^ (-(1 / 2 : ℝ))) ∧
    (∃ p q : ℝ, 1 < p ∧ 1 < q ∧ p * q ^ (-(1 / 2 : ℝ)) < 1) ∧
    (∃ p q : ℝ, 1 < p ∧ 1 < q ∧ p * q ^ (-(1 / 2 : ℝ)) = 1) ∧
    (∃ p q : ℝ, 1 < p ∧ 1 < q ∧ 1 < p * q ^ (-(1 / 2 : ℝ))) := by
  have hq4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) from by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hq9 : (9 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℝ) from by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hqi4 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [one_div, Real.inv_rpow (by norm_num), hq4]; norm_num
  refine ⟨⟨1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨2, 9, by norm_num, by norm_num, ?_⟩, ⟨2, 4, by norm_num, by norm_num, ?_⟩,
    ⟨3, 4, by norm_num, by norm_num, ?_⟩⟩ <;>
    simp only [hq4, hq9, hqi4] <;> norm_num

/-- **Equation 2**: Self-similar reduction of `u_t = a u_{xx} + b u^m w^k` with `w = u(px, qt)`,
`k ≠ 1 - m`, `u(x, t) = t^{1/(1-m-k)} U(x t^{-1/2})`. -/
theorem eq2_selfSimilar_reduction
    {U : ℝ → ℝ} {a b m k p q x t : ℝ} (hmk : k ≠ 1 - m) (ht : 0 < t) (hq : 0 < q)
    (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hode : let z := x * t ^ (-(1 / 2 : ℝ)); let s := p * q ^ (-(1 / 2 : ℝ))
      a * deriv (deriv U) z + (1 / 2 : ℝ) * z * deriv U z -
        (1 / (1 - m - k)) * U z + b * q ^ (k / (1 - m - k)) * U z ^ m * U (s * z) ^ k = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (1 / (1 - m - k)) * U (x' * t' ^ (-(1 / 2 : ℝ)))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + b * u x t ^ m * w x t ^ k :=
  eq2_selfSimilar_aux hmk ht hq hU hU' hode

/-- **Equation 3**: Logarithmic self-similar reduction of `u_t = a u_{xx} + b exp(λ w)` with
`w = u(px, qt)`, `λ ≠ 0`, `u(x, t) = U(x t^{-1/2}) - (1/λ) ln t`. -/
theorem eq3_log_selfSimilar_reduction
    {U : ℝ → ℝ} {a b lam p q x t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) (hq : 0 < q)
    (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hode : let z := x * t ^ (-(1 / 2 : ℝ)); let s := p * q ^ (-(1 / 2 : ℝ))
      a * deriv (deriv U) z + (1 / 2 : ℝ) * z * deriv U z + 1 / lam +
        (b / q) * Real.exp (lam * U (s * z)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) - (1 / lam) * Real.log t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + b * Real.exp (lam * w x t) := by
  have h := eq4_log_aux (mu := 0) (lam := lam) (a := a) (b := b) (p := p) (q := q)
    (x := x) (t := t) (fun h ↦ hlam (by linarith)) ht hq hU hU'
    (by simpa [div_self hlam, Real.rpow_neg_one, div_eq_mul_inv] using hode)
  simpa using h

/-- **Equation 4**: Logarithmic self-similar reduction of `u_t = a u_{xx} + b exp(μ u + λ w)`
with `w = u(px, qt)`, `μ ≠ -λ`, `u(x, t) = U(x t^{-1/2}) - (1/(μ+λ)) ln t`. -/
theorem eq4_log_selfSimilar_reduction
    {U : ℝ → ℝ} {a b mu lam p q x t : ℝ} (hml : mu ≠ -lam) (ht : 0 < t) (hq : 0 < q)
    (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hode : let z := x * t ^ (-(1 / 2 : ℝ)); let s := p * q ^ (-(1 / 2 : ℝ))
      a * deriv (deriv U) z + (1 / 2 : ℝ) * z * deriv U z + 1 / (mu + lam) +
        b * q ^ (-(lam / (mu + lam))) * Real.exp (mu * U z + lam * U (s * z)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) - (1 / (mu + lam)) * Real.log t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + b * Real.exp (mu * u x t + lam * w x t) :=
  eq4_log_aux hml ht hq hU hU' hode

/-- **Remark after Equation 5**: Multiplicative separable reduction of
`u_t = a u_{xx} + u (b ln u + c ln w + d)` for arbitrary `w = u(ξ(x), η(t))`. -/
theorem eq5_remark_mul_sep_reduction
    {phi psi xi eta : ℝ → ℝ} {a b c d x t : ℝ}
    (hphi_pos : 0 < phi x) (hphibar_pos : 0 < phi (xi x))
    (hpsi_pos : 0 < psi t) (hpsibar_pos : 0 < psi (eta t))
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hpsi : DifferentiableAt ℝ psi t)
    (hode_phi : a * deriv (deriv phi) x +
      phi x * (b * Real.log (phi x) + c * Real.log (phi (xi x)) + d) = 0)
    (hode_psi : deriv psi t = psi t * (b * Real.log (psi t) + c * Real.log (psi (eta t)))) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * psi t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (xi x') (eta t')
    partialT u x t =
      a * partialXX u x t + u x t * (b * Real.log (u x t) + c * Real.log (w x t) + d) := by
  intro u w
  have hdt := partialT_mul_sep (phi := phi) (psi := psi) (x := x) (t := t) hpsi
  have hdxx := partialXX_mul_sep (phi := phi) (psi := psi) (x := x) (t := t) hphi hphi'
  have hlu : Real.log (u x t) = Real.log (phi x) + Real.log (psi t) :=
    Real.log_mul hphi_pos.ne' hpsi_pos.ne'
  have hlw : Real.log (w x t) = Real.log (phi (xi x)) + Real.log (psi (eta t)) :=
    Real.log_mul hphibar_pos.ne' hpsibar_pos.ne'
  change partialT u x t =
    a * partialXX u x t + u x t * (b * Real.log (u x t) + c * Real.log (w x t) + d)
  rw [hdt, hdxx, hlu, hlw, hode_psi]
  have hphi_eq : a * deriv (deriv phi) x =
      -(phi x * (b * Real.log (phi x) + c * Real.log (phi (xi x)) + d)) := by linarith [hode_phi]
  dsimp [u]
  calc
    phi x * (psi t * (b * Real.log (psi t) + c * Real.log (psi (eta t))))
      = psi t * -(phi x * (b * Real.log (phi x) + c * Real.log (phi (xi x)) + d)) +
          phi x * psi t * (b * (Real.log (phi x) + Real.log (psi t)) +
            c * (Real.log (phi (xi x)) + Real.log (psi (eta t))) + d) := by ring
    _ = a * (deriv (deriv phi) x * psi t) +
          phi x * psi t * (b * (Real.log (phi x) + Real.log (psi t)) +
            c * (Real.log (phi (xi x)) + Real.log (psi (eta t))) + d) := by rw [← hphi_eq]; ring

/-- **Equation 5** (`eq:2000`, `eq:2000**`): Multiplicative separable reduction of
`u_t = a u_{xx} + u (b ln u + c ln w + d)` with `w = u(px, qt)`, `u(x, t) = φ(x) ψ(t)`. -/
theorem eq5_mul_sep_reduction
    {phi psi : ℝ → ℝ} {a b c d p q x t : ℝ}
    (hphi_pos : 0 < phi x) (hphibar_pos : 0 < phi (p * x))
    (hpsi_pos : 0 < psi t) (hpsibar_pos : 0 < psi (q * t))
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hpsi : DifferentiableAt ℝ psi t)
    (hode_phi : a * deriv (deriv phi) x +
      phi x * (b * Real.log (phi x) + c * Real.log (phi (p * x)) + d) = 0)
    (hode_psi : deriv psi t = psi t * (b * Real.log (psi t) + c * Real.log (psi (q * t)))) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * psi t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t =
      a * partialXX u x t + u x t * (b * Real.log (u x t) + c * Real.log (w x t) + d) :=
  eq5_remark_mul_sep_reduction (xi := fun x' ↦ p * x') (eta := fun t' ↦ q * t')
    hphi_pos hphibar_pos hpsi_pos hpsibar_pos hphi hphi' hpsi hode_phi hode_psi

/-! ### Subsection 2.2: Equations Linear in Derivatives and Containing One Arbitrary Function -/

/-- **Equation 6**: Self-similar reduction of `u_t = a u_{xx} + u^n f(w/u)` with `w = u(px, qt)`,
`n ≠ 1`, `u(x, t) = t^{1/(1-n)} U(x t^{-1/2})`. -/
theorem eq6_selfSimilar_reduction
    {U f : ℝ → ℝ} {a n p q x t : ℝ} (hn : n ≠ 1) (ht : 0 < t) (hq : 0 < q)
    (hUz : U (x * t ^ (-(1 / 2 : ℝ))) ≠ 0) (hU : Differentiable ℝ U)
    (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hode : let z := x * t ^ (-(1 / 2 : ℝ)); let s := p * q ^ (-(1 / 2 : ℝ))
      (1 / (1 - n)) * U z - (1 / 2 : ℝ) * z * deriv U z =
        a * deriv (deriv U) z + U z ^ n * f (q ^ (1 / (1 - n)) * U (s * z) / U z)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (1 / (1 - n)) * U (x' * t' ^ (-(1 / 2 : ℝ)))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + u x t ^ n * f (w x t / u x t) := by
  intro u w
  have hn1 : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  set α := 1 / (1 - n); set z := x * t ^ (-(1 / 2 : ℝ)); set s := p * q ^ (-(1 / 2 : ℝ))
  have hdt := partialT_rpow_selfSimilar (α := α) (r := -(1 / 2 : ℝ)) (x := x) ht
    hU.differentiableAt
  have hdxx := partialXX_rpow_selfSimilar (α := α) (r := -(1 / 2 : ℝ)) (x := x) ht hU hU'
  have hwu : w x t / u x t = q ^ α * U (s * z) / U z := by
    dsimp [w, u]; rw [scale_selfSimilar ht hq, Real.mul_rpow hq.le ht.le]
    rw [div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hUz) hUz]; ring
  have hun : u x t ^ n = t ^ (n / (1 - n)) * U z ^ n := by
    dsimp [u]; rw [rpow_scale_pow ht, show α * n = n / (1 - n) from by dsimp [α]; ring]
  have he1 : α - 1 = n / (1 - n) := by dsimp [α]; field_simp [hn1]; ring
  have he2 : α + 2 * (-(1 / 2 : ℝ)) = n / (1 - n) := by dsimp [α]; field_simp [hn1]; ring
  change partialT u x t = a * partialXX u x t + u x t ^ n * f (w x t / u x t)
  rw [hdt, hdxx, he1, he2, hwu, hun]
  have hlin : α * U z + -(1 / 2 : ℝ) * z * deriv U z =
      a * deriv (deriv U) z + U z ^ n * f (q ^ α * U (s * z) / U z) := by
    dsimp [α] at *; linarith [hode]
  rw [show (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) =
    -(1 / 2 : ℝ) * z * deriv U z from rfl, hlin]; ring

/-- **Equation 7**: Exponential reduction of `u_t = a u_{xx} + exp(λ u) f(u - w)` with
`w = u(px, qt)`, `λ ≠ 0`, `u(x, t) = U(x t^{-1/2}) - (1/λ) ln t`. -/
theorem eq7_log_selfSimilar_reduction
    {U f : ℝ → ℝ} {a lam p q x t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) (hq : 0 < q)
    (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hode : let z := x * t ^ (-(1 / 2 : ℝ)); let s := p * q ^ (-(1 / 2 : ℝ))
      a * deriv (deriv U) z + (1 / 2 : ℝ) * z * deriv U z + 1 / lam +
        Real.exp (lam * U z) * f (U z - U (s * z) + (1 / lam) * Real.log q) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) - (1 / lam) * Real.log t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + Real.exp (lam * u x t) * f (u x t - w x t) := by
  intro u w
  set z := x * t ^ (-(1 / 2 : ℝ)); set s := p * q ^ (-(1 / 2 : ℝ))
  have hu_eq : u = fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) + (-(1 / lam)) * Real.log t' := by
    ext x' t'; ring
  have hdt : partialT u x t = t⁻¹ * (-(1 / 2 : ℝ) * z * deriv U z + -(1 / lam)) := by
    rw [hu_eq]; exact partialT_log_selfSimilar (c := -(1 / lam)) (r := -(1 / 2 : ℝ)) (x := x) ht
      hU.differentiableAt
  have hdxx : partialXX u x t = t⁻¹ * deriv (deriv U) z := by
    rw [hu_eq, partialXX_log_selfSimilar (c := -(1 / lam)) (r := -(1 / 2 : ℝ)) (x := x) ht hU hU',
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 from by norm_num, Real.rpow_neg_one]
  have hexp_u : Real.exp (lam * u x t) = t⁻¹ * Real.exp (lam * U z) := by
    dsimp [u]; rw [exp_log_shift ht hlam, div_self hlam, Real.rpow_neg_one]
  have huw : u x t - w x t = U z - U (s * z) + (1 / lam) * Real.log q := by
    dsimp [w, u]; rw [scale_selfSimilar ht hq, Real.log_mul hq.ne' ht.ne']; ring
  change partialT u x t = a * partialXX u x t + Real.exp (lam * u x t) * f (u x t - w x t)
  rw [hdt, hdxx, hexp_u, huw, show -(1 / 2 : ℝ) * z * deriv U z + -(1 / lam) =
    a * deriv (deriv U) z + Real.exp (lam * U z) * f (U z - U (s * z) + (1 / lam) * Real.log q)
    from by linarith [hode]]; ring

/-! ### Subsection 2.3: More Complex Nonlinear Equations Containing One Arbitrary Function -/

/-- **Equation 8** (`eq-z`): Self-similar reduction of `u_t = a (u^k u_x)_x + u^n f(w/u)` with
`w = u(px, qt)`, `n ≠ 1`, `u(x, t) = t^{1/(1-n)} U(x t^{(n-k-1)/(2(1-n))})`. -/
theorem eq8_selfSimilar_flux_reduction
    {U f : ℝ → ℝ} {a k n p q x t : ℝ} (hn : n ≠ 1) (ht : 0 < t) (hq : 0 < q)
    (hUz : U (x * t ^ ((n - k - 1) / (2 * (1 - n)))) ≠ 0) (hU : Differentiable ℝ U)
    (hflux : DifferentiableAt ℝ (fun z' ↦ U z' ^ k * deriv U z')
      (x * t ^ ((n - k - 1) / (2 * (1 - n)))))
    (hode : let r := (n - k - 1) / (2 * (1 - n)); let z := x * t ^ r; let s := p * q ^ r
      (1 / (1 - n)) * U z + r * z * deriv U z =
        a * deriv (fun z' ↦ U z' ^ k * deriv U z') z +
          U z ^ n * f (q ^ (1 / (1 - n)) * U (s * z) / U z)) :
    let r := (n - k - 1) / (2 * (1 - n))
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (1 / (1 - n)) * U (x' * t' ^ r)
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t +
        u x t ^ n * f (w x t / u x t) := by
  intro r u w
  have hn1 : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  set α := 1 / (1 - n); set z := x * t ^ r; set s := p * q ^ r
  have hdt := partialT_rpow_selfSimilar (α := α) (r := r) (x := x) ht hU.differentiableAt
  have hflux_eq : ∀ x', u x' t ^ k * partialX u x' t =
      t ^ (α * k + (α + r)) * (U (x' * t ^ r) ^ k * deriv U (x' * t ^ r)) := by
    intro x'
    rw [partialX_rpow_selfSimilar (α := α) (r := r) (x := x') ht hU.differentiableAt]
    have hx' : u x' t ^ k = t ^ (α * k) * U (x' * t ^ r) ^ k := rpow_scale_pow ht α k _
    have htp : t ^ (α * k) * t ^ (α + r) = t ^ (α * k + (α + r)) := (Real.rpow_add ht _ _).symm
    rw [hx', show t ^ (α * k) * U (x' * t ^ r) ^ k * (t ^ (α + r) * deriv U (x' * t ^ r)) =
      (t ^ (α * k) * t ^ (α + r)) * (U (x' * t ^ r) ^ k * deriv U (x' * t ^ r)) from by ring, htp]
  have hd_flux : HasDerivAt (fun x' ↦ u x' t ^ k * partialX u x' t)
      (t ^ (α * k + (α + r)) * (deriv (fun z' ↦ U z' ^ k * deriv U z') z * (1 * t ^ r))) x := by
    rw [funext hflux_eq]
    exact (hflux.hasDerivAt.comp x ((hasDerivAt_id x).mul_const (t ^ r))).const_mul _
  have hpx_flux : partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t =
      t ^ (n / (1 - n)) * deriv (fun z' ↦ U z' ^ k * deriv U z') z := by
    rw [partialX_of_hasDerivAt hd_flux]
    have hpow : t ^ (α * k + (α + r)) * t ^ r = t ^ (n / (1 - n)) := by
      rw [← Real.rpow_add ht]; congr 1; dsimp [α, r]; field_simp [hn1]; ring
    rw [show t ^ (α * k + (α + r)) * (deriv (fun z' ↦ U z' ^ k * deriv U z') z * (1 * t ^ r)) =
      (t ^ (α * k + (α + r)) * t ^ r) * deriv (fun z' ↦ U z' ^ k * deriv U z') z from by ring,
      hpow]
  have hwu : w x t / u x t = q ^ α * U (s * z) / U z := by
    dsimp [w, u]; rw [scale_selfSimilar ht hq, Real.mul_rpow hq.le ht.le]
    rw [div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hUz) hUz]; ring
  have hun : u x t ^ n = t ^ (n / (1 - n)) * U z ^ n := by
    dsimp [u]; rw [rpow_scale_pow ht, show α * n = n / (1 - n) from by dsimp [α]; ring]
  have he1 : α - 1 = n / (1 - n) := by dsimp [α]; field_simp [hn1]; ring
  change partialT u x t =
    a * partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t + u x t ^ n * f (w x t / u x t)
  rw [hdt, he1, hpx_flux, hwu, hun, hode]; ring

/-- **Equation 9** (`eq:abc`, repaired): Reduction of `u_t = a(e^{λu} u_x)_x + e^{μu} f(u - w)`
with `w = u(px, qt)`, `μ ≠ 0`, `u(x, t) = U(x t^{(λ-μ)/(2μ)}) - (1/μ) ln t`.
Note: the source TeX (`main.tex:504`) appends a stray `= 0` (`LHS = RHS = 0`); the true reduction
is `LHS = RHS`. -/
theorem eq9_log_flux_reduction
    {U f : ℝ → ℝ} {a lam mu p q x t : ℝ} (hmu : mu ≠ 0) (ht : 0 < t) (hq : 0 < q)
    (hU : Differentiable ℝ U)
    (hflux : DifferentiableAt ℝ (fun z' ↦ Real.exp (lam * U z') * deriv U z')
      (x * t ^ ((lam - mu) / (2 * mu))))
    (hode : let r := (lam - mu) / (2 * mu); let z := x * t ^ r; let s := p * q ^ r
      r * z * deriv U z - 1 / mu =
        a * deriv (fun z' ↦ Real.exp (lam * U z') * deriv U z') z +
          Real.exp (mu * U z) * f (U z - U (s * z) + (1 / mu) * Real.log q)) :
    let r := (lam - mu) / (2 * mu)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ r) - (1 / mu) * Real.log t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t =
      a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
        Real.exp (mu * u x t) * f (u x t - w x t) := by
  intro r u w
  set z := x * t ^ r; set s := p * q ^ r
  have hu_eq : u = fun x' t' ↦ U (x' * t' ^ r) + (-(1 / mu)) * Real.log t' := by ext x' t'; ring
  have hdt := partialT_log_selfSimilar (c := -(1 / mu)) (r := r) (x := x) ht hU.differentiableAt
  have hflux_eq : ∀ x', Real.exp (lam * u x' t) * partialX u x' t =
      t ^ (-(lam / mu) + r) * (Real.exp (lam * U (x' * t ^ r)) * deriv U (x' * t ^ r)) := by
    intro x'
    have hx' : partialX u x' t = t ^ r * deriv U (x' * t ^ r) := by
      rw [hu_eq]; exact partialX_log_selfSimilar (c := -(1 / mu)) (r := r) hU.differentiableAt
    rw [hx']; dsimp [u]; rw [exp_log_shift ht hmu, Real.rpow_add ht]; ring
  have hd_flux : HasDerivAt (fun x' ↦ Real.exp (lam * u x' t) * partialX u x' t)
      (t ^ (-(lam / mu) + r) *
        (deriv (fun z' ↦ Real.exp (lam * U z') * deriv U z') z * (1 * t ^ r))) x := by
    rw [funext hflux_eq]
    exact (hflux.hasDerivAt.comp x ((hasDerivAt_id x).mul_const (t ^ r))).const_mul _
  have hpx_flux : partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t =
      t⁻¹ * deriv (fun z' ↦ Real.exp (lam * U z') * deriv U z') z := by
    rw [partialX_of_hasDerivAt hd_flux]
    have hpow : t ^ (-(lam / mu) + r) * t ^ r = t⁻¹ := by
      rw [← Real.rpow_add ht, ← Real.rpow_neg_one]; congr 1; dsimp [r]; field_simp [hmu]; ring
    rw [show t ^ (-(lam / mu) + r) * (deriv (fun z' ↦ Real.exp (lam * U z') * deriv U z') z *
      (1 * t ^ r)) = (t ^ (-(lam / mu) + r) * t ^ r) *
      deriv (fun z' ↦ Real.exp (lam * U z') * deriv U z') z from by ring, hpow]
  have hexp_u : Real.exp (mu * u x t) = t⁻¹ * Real.exp (mu * U z) := by
    dsimp [u]; rw [exp_log_shift ht hmu, div_self hmu, Real.rpow_neg_one]
  have huw : u x t - w x t = U z - U (s * z) + (1 / mu) * Real.log q := by
    dsimp [w, u]; rw [scale_selfSimilar ht hq, Real.log_mul hq.ne' ht.ne']; ring
  change partialT u x t =
    a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      Real.exp (mu * u x t) * f (u x t - w x t)
  rw [hu_eq, hdt, ← hu_eq, hpx_flux, hexp_u, huw]
  rw [show r * z * deriv U z + -(1 / mu) = r * z * deriv U z - 1 / mu from by ring, hode]; ring

/-- **Erratum counterexample for Equation 9** (`main.tex:504`): Keeping the stray `= 0`
in `((λ-μ)/(2μ)) z U' - 1/μ = a (e^{λ U} U')' + e^{μ U} f(U - W + (1/μ) ln q) = 0` yields a
contradiction at `z = 0` for every `U : ℝ → ℝ` whenever `μ ≠ 0`. -/
theorem eq9_stray_zero_impossible_at_zero
    (U f : ℝ → ℝ) {a lam mu p q : ℝ} (hmu : mu ≠ 0)
    (hstray : let r := (lam - mu) / (2 * mu); let s := p * q ^ r
      r * 0 * deriv U 0 - 1 / mu =
        a * deriv (fun z' ↦ Real.exp (lam * U z') * deriv U z') 0 +
          Real.exp (mu * U 0) * f (U 0 - U (s * 0) + (1 / mu) * Real.log q) ∧
      a * deriv (fun z' ↦ Real.exp (lam * U z') * deriv U z') 0 +
          Real.exp (mu * U 0) * f (U 0 - U (s * 0) + (1 / mu) * Real.log q) = 0) :
    False := by
  have h0 : -(1 / mu) = 0 := by have := hstray.1.trans hstray.2; linarith
  exact (neg_ne_zero.mpr (one_div_ne_zero hmu)) h0

/-! ### Subsection 2.4: Nonlinear Equations Containing Two Arbitrary Functions -/

/-- **Remark after Equation 10**: Functional separable reduction of
`u_t = a [u f'(u) u_x]_x + (b f(u) + c f(w) + d) / f'(u)` with `w = u(p₁ x + p₀, η(t))`
and implicit solution `f(u(x, t)) = φ(t) x + ψ(t)`. -/
theorem eq10_remark_implicit_reduction
    {f phi psi eta : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {a b c d p₁ p₀ x t : ℝ}
    (heq_x : ∀ᶠ x' in 𝓝 x, f (u x' t) = phi t * x' + psi t)
    (heq_t : ∀ᶠ t' in 𝓝 t, f (u x t') = phi t' * x + psi t')
    (heq_w : f (u (p₁ * x + p₀) (eta t)) = phi (eta t) * (p₁ * x + p₀) + psi (eta t))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hf : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ f (u x' t))
    (hf' : deriv f (u x t) ≠ 0)
    (hphi : DifferentiableAt ℝ phi t) (hpsi : DifferentiableAt ℝ psi t)
    (hode_phi : deriv phi t = b * phi t + c * p₁ * phi (eta t))
    (hode_psi : deriv psi t =
      b * psi t + c * psi (eta t) + c * p₀ * phi (eta t) + d + a * (phi t) ^ 2) :
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p₁ * x' + p₀) (eta t')
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' * deriv f (u x' t') * partialX u x' t') x t +
        (b * f (u x t) + c * f (w x t) + d) / deriv f (u x t) := by
  intro w
  have himp_x : ∀ᶠ x' in 𝓝 x, deriv f (u x' t) * partialX u x' t = phi t := by
    filter_upwards [hu_x, hf, heq_x.eventually_nhds] with x' hx' hfx' heqx'
    exact implicit_partialX (R := fun x'' _ ↦ phi t * x'' + psi t) heqx' hx'.hasDerivAt
      hfx'.hasDerivAt (by simpa using (((hasDerivAt_id x').const_mul (phi t)).add_const (psi t)))
  have himp_t : deriv f (u x t) * partialT u x t = deriv phi t * x + deriv psi t :=
    implicit_partialT (R := fun _ t' ↦ phi t' * x + psi t') heq_t hu_t.hasDerivAt
      hf.self_of_nhds.hasDerivAt ((hphi.hasDerivAt.mul_const x).add hpsi.hasDerivAt)
  have hflux_ev : (fun x' ↦ u x' t * deriv f (u x' t) * partialX u x' t) =ᶠ[𝓝 x]
      (fun x' ↦ u x' t * phi t) := by filter_upwards [himp_x] with x' hx'; rw [mul_assoc, hx']
  have hflux_deriv :
      partialX (fun x' t' ↦ u x' t' * deriv f (u x' t') * partialX u x' t') x t =
        partialX u x t * phi t := by
    rw [partialX_apply, hflux_ev.deriv_eq, (hu_x.self_of_nhds.hasDerivAt.mul_const (phi t)).deriv]
    rfl
  apply (mul_left_cancel₀ hf')
  rw [himp_t, hode_phi, hode_psi, mul_add, mul_div_cancel₀ _ hf', hflux_deriv,
    show deriv f (u x t) * (a * (partialX u x t * phi t)) =
      a * phi t * (deriv f (u x t) * partialX u x t) from by ring,
    himp_x.self_of_nhds, heq_x.self_of_nhds]
  change (b * phi t + c * p₁ * phi (eta t)) * x +
      (b * psi t + c * psi (eta t) + c * p₀ * phi (eta t) + d + a * phi t ^ 2) =
    a * phi t * phi t + (b * (phi t * x + psi t) + c * f (u (p₁ * x + p₀) (eta t)) + d)
  rw [heq_w]; ring

/-- **Remark after Equation 10** (`w = u(p₁ x + p₀, q₁ t + q₀)`): Affine shift specialization
of `eq10_remark_implicit_reduction`. -/
theorem eq10_remark_affine_reduction
    {f phi psi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {a b c d p₁ p₀ q₁ q₀ x t : ℝ}
    (heq_x : ∀ᶠ x' in 𝓝 x, f (u x' t) = phi t * x' + psi t)
    (heq_t : ∀ᶠ t' in 𝓝 t, f (u x t') = phi t' * x + psi t')
    (heq_w : f (u (p₁ * x + p₀) (q₁ * t + q₀)) =
      phi (q₁ * t + q₀) * (p₁ * x + p₀) + psi (q₁ * t + q₀))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hf : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ f (u x' t))
    (hf' : deriv f (u x t) ≠ 0)
    (hphi : DifferentiableAt ℝ phi t) (hpsi : DifferentiableAt ℝ psi t)
    (hode_phi : deriv phi t = b * phi t + c * p₁ * phi (q₁ * t + q₀))
    (hode_psi : deriv psi t =
      b * psi t + c * psi (q₁ * t + q₀) + c * p₀ * phi (q₁ * t + q₀) + d + a * (phi t) ^ 2) :
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p₁ * x' + p₀) (q₁ * t' + q₀)
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' * deriv f (u x' t') * partialX u x' t') x t +
        (b * f (u x t) + c * f (w x t) + d) / deriv f (u x t) :=
  eq10_remark_implicit_reduction (eta := fun t' ↦ q₁ * t' + q₀)
    heq_x heq_t heq_w hu_x hu_t hf hf' hphi hpsi hode_phi hode_psi

/-- **Equation 10** (`eq:016**`, `eq:016***`): Implicit functional separable reduction of
`u_t = a [u f'(u) u_x]_x + (b f(u) + c f(w) + d) / f'(u)` with `w = u(px, qt)` and
`f(u(x, t)) = φ(t) x + ψ(t)`. -/
theorem eq10_implicit_reduction
    {f phi psi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {a b c d p q x t : ℝ}
    (heq_x : ∀ᶠ x' in 𝓝 x, f (u x' t) = phi t * x' + psi t)
    (heq_t : ∀ᶠ t' in 𝓝 t, f (u x t') = phi t' * x + psi t')
    (heq_w : f (u (p * x) (q * t)) = phi (q * t) * (p * x) + psi (q * t))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hf : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ f (u x' t))
    (hf' : deriv f (u x t) ≠ 0)
    (hphi : DifferentiableAt ℝ phi t) (hpsi : DifferentiableAt ℝ psi t)
    (hode_phi : deriv phi t = b * phi t + c * p * phi (q * t))
    (hode_psi : deriv psi t = b * psi t + c * psi (q * t) + d + a * (phi t) ^ 2) :
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' * deriv f (u x' t') * partialX u x' t') x t +
        (b * f (u x t) + c * f (w x t) + d) / deriv f (u x t) := by
  simpa only [add_zero] using
    eq10_remark_implicit_reduction (p₁ := p) (p₀ := 0) (eta := fun t' ↦ q * t')
      heq_x heq_t (by simpa only [add_zero] using heq_w) hu_x hu_t hf hf' hphi hpsi hode_phi
      (by linarith [hode_psi])

/-- **Equation 11**: Traveling-wave reduction of `u_t = [g(u) u_x]_x + F(u, w)` with `q = p`,
`w = u(px, pt)`, `u(x, t) = U(k x - λ t)`, `W = U(p z)`. -/
theorem eq11_travelingWave_reduction
    {U g : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {k lam p x t : ℝ} (hU : Differentiable ℝ U)
    (hflux : DifferentiableAt ℝ (fun z' ↦ g (U z') * deriv U z') (k * x - lam * t))
    (hode : let z := k * x - lam * t; let W := U (p * z)
      k ^ 2 * deriv (fun z' ↦ g (U z') * deriv U z') z + lam * deriv U z + F (U z) W = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (k * x' - lam * t')
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (p * t')
    partialT u x t =
      partialX (fun x' t' ↦ g (u x' t') * partialX u x' t') x t + F (u x t) (w x t) := by
  intro u w; set z := k * x - lam * t
  have hdt := partialT_travelingWave (U := U) (k := k) (lam := lam) (x := x) (t := t)
    hU.differentiableAt
  have hflux_eq : ∀ x', g (u x' t) * partialX u x' t =
      k * (g (U (k * x' - lam * t)) * deriv U (k * x' - lam * t)) := fun x' ↦ by
    rw [partialX_travelingWave (U := U) (k := k) (lam := lam) (x := x') (t := t)
      hU.differentiableAt]; dsimp [u]; ring
  have hd_flux : HasDerivAt (fun x' ↦ g (u x' t) * partialX u x' t)
      (k * (deriv (fun z' ↦ g (U z') * deriv U z') z * (k * 1))) x := by
    rw [funext hflux_eq]
    exact (hflux.hasDerivAt.comp x (((hasDerivAt_id x).const_mul k).sub_const _)).const_mul k
  have hpx : partialX (fun x' t' ↦ g (u x' t') * partialX u x' t') x t =
      k ^ 2 * deriv (fun z' ↦ g (U z') * deriv U z') z := by
    rw [partialX_of_hasDerivAt hd_flux]; ring
  change partialT u x t =
    partialX (fun x' t' ↦ g (u x' t') * partialX u x' t') x t + F (u x t) (w x t)
  rw [hdt, hpx, show w x t = U (p * z) from by dsimp [w, u, z]; ring_nf]
  dsimp [u]; linarith [hode]

/-! ### Non-Vacuity Examples on Genuine Non-Trivial Solutions -/

/-- Non-vacuity for **Equation 1** (`k = 2, a = 1, b = -1, p = 2, q = 4`): `u(x, t) = 16 t⁻¹`
solves `u_t = u_{xx} - w^2` for `t > 0`. -/
theorem eq1_nonvacuity_example {x t : ℝ} (ht : 0 < t) :
    let u : ℝ → ℝ → ℝ := fun _ t' ↦ t' ^ ((1 : ℝ) / (1 - 2)) * 16
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (2 * x') (4 * t')
    partialT u x t = 1 * partialXX u x t + (-1) * w x t ^ (2 : ℝ) := by
  have hU' : DifferentiableAt ℝ (deriv (fun _ : ℝ ↦ (16 : ℝ))) (x * t ^ (-(1 / 2 : ℝ))) := by
    rw [show deriv (fun _ : ℝ ↦ (16 : ℝ)) = fun _ ↦ 0 from by ext; simp]
    exact differentiableAt_const 0
  have hode : let z := x * t ^ (-(1 / 2 : ℝ)); let s := (2 : ℝ) * 4 ^ (-(1 / 2 : ℝ))
      1 * deriv (deriv (fun _ : ℝ ↦ (16 : ℝ))) z + (1 / 2 : ℝ) * z * deriv (fun _ ↦ 16) z -
        ((1 : ℝ) / (1 - 2)) * 16 + (-1) * (4 : ℝ) ^ ((2 : ℝ) / (1 - 2)) *
          (16 : ℝ) ^ (2 : ℝ) = 0 := by
    have h4 : (4 : ℝ) ^ ((2 : ℝ) / (1 - 2)) = 1 / 16 := by
      rw [show (2 : ℝ) / (1 - 2) = -2 from by norm_num, Real.rpow_neg (by norm_num),
        show (4 : ℝ) ^ (2 : ℝ) = 16 from by norm_num]; norm_num
    simp only [deriv_const', mul_zero, add_zero, h4]; norm_num
  exact eq1_selfSimilar_reduction (U := fun _ ↦ 16) (a := 1) (b := -1) (k := 2) (p := 2) (q := 4)
    (x := x) (t := t) (by norm_num) ht (by norm_num) (differentiable_const 16) hU' hode

/-- Non-vacuity for **Equation 5** (`p = 2, q = 1`): `u(x, t) = exp x * exp(exp t)` solves
`u_t = u_{xx} + u (2 ln u - ln w - 1)` for all `x, t : ℝ`. -/
theorem eq5_nonvacuity_example (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp x' * Real.exp (Real.exp t')
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (2 * x') (1 * t')
    partialT u x t = partialXX u x t + u x t * (2 * Real.log (u x t) - Real.log (w x t) - 1) := by
  have he : deriv Real.exp = Real.exp := by ext y; exact (Real.hasDerivAt_exp y).deriv
  have hpsi_d : ∀ t', HasDerivAt (fun s ↦ Real.exp (Real.exp s))
      (Real.exp (Real.exp t') * Real.exp t') t' := fun t' ↦ (Real.hasDerivAt_exp t').exp
  have hode_phi : 1 * deriv (deriv Real.exp) x + Real.exp x *
      (2 * Real.log (Real.exp x) + (-1) * Real.log (Real.exp (2 * x)) + (-1)) = 0 := by
    rw [he, (Real.hasDerivAt_exp x).deriv, Real.log_exp, Real.log_exp]; ring
  have hode_psi : deriv (fun s ↦ Real.exp (Real.exp s)) t = Real.exp (Real.exp t) *
      (2 * Real.log (Real.exp (Real.exp t)) + (-1) * Real.log (Real.exp (Real.exp (1 * t)))) := by
    rw [(hpsi_d t).deriv, Real.log_exp, Real.log_exp, one_mul]; ring
  simpa [sub_eq_add_neg, add_assoc] using eq5_mul_sep_reduction (phi := Real.exp)
    (psi := fun s ↦ Real.exp (Real.exp s)) (a := 1) (b := 2) (c := -1) (d := -1) (p := 2) (q := 1)
    (x := x) (t := t) (Real.exp_pos x) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    Real.differentiable_exp (by rw [he]; exact Real.differentiableAt_exp)
    (hpsi_d t).differentiableAt hode_phi hode_psi

/-- Non-vacuity and erratum witness for **Equation 9** (`a = λ = μ = 1, p = 2, q = 3`):
`u(x, t) = x - ln t` satisfies the repaired PDE `u_t = (e^u u_x)_x + e^u f(u - w)` for
`f(y) = -exp(y - ln 3) - 1`, while the stray `= 0` in `main.tex:504` fails at `z = 0`. -/
theorem eq9_nonvacuity_and_erratum_example (x t : ℝ) (ht : 0 < t) :
    let f : ℝ → ℝ := fun y ↦ -Real.exp (y - Real.log 3) - 1
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ x' * t' ^ ((1 - 1 : ℝ) / (2 * 1)) - (1 / 1) * Real.log t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (2 * x') (3 * t')
    partialT u x t =
      1 * partialX (fun x' t' ↦ Real.exp (1 * u x' t') * partialX u x' t') x t +
        Real.exp (1 * u x t) * f (u x t - w x t) ∧
    (∀ _ : ((1 - 1 : ℝ) / (2 * 1)) * 0 * deriv id 0 - 1 / 1 =
        1 * deriv (fun z' ↦ Real.exp (1 * id z') * deriv id z') 0 +
          Real.exp (1 * id 0) * f (id 0 - id (2 * 3 ^ ((1 - 1 : ℝ) / (2 * 1)) * 0) +
            (1 / 1) * Real.log 3) ∧
        1 * deriv (fun z' ↦ Real.exp (1 * id z') * deriv id z') 0 +
          Real.exp (1 * id 0) * f (id 0 - id (2 * 3 ^ ((1 - 1 : ℝ) / (2 * 1)) * 0) +
            (1 / 1) * Real.log 3) = 0, False) := by
  intro f u w
  have hid_d : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := by ext y; exact (hasDerivAt_id y).deriv
  have hflux_d : ∀ z', HasDerivAt (fun z ↦ Real.exp (1 * id z) * deriv id z) (Real.exp z') z' :=
    fun z' ↦ by rw [show (fun z : ℝ ↦ Real.exp (1 * id z) * deriv id z) = Real.exp from by
      ext z; simp [hid_d]]; exact Real.hasDerivAt_exp z'
  refine ⟨?_, fun h ↦ eq9_stray_zero_impossible_at_zero id f one_ne_zero h⟩
  have hode : let r := (1 - 1 : ℝ) / (2 * 1); let z := x * t ^ r; let s := 2 * 3 ^ r
      r * z * deriv id z - 1 / 1 = 1 * deriv (fun z' ↦ Real.exp (1 * id z') * deriv id z') z +
        Real.exp (1 * id z) * f (id z - id (s * z) + (1 / 1) * Real.log 3) := by
    dsimp only; simp only [sub_self, zero_div, Real.rpow_zero, mul_one, div_one]
    rw [(hflux_d x).deriv, hid_d]; dsimp [f]; simp only [one_mul]
    rw [show x - 2 * x + Real.log 3 - Real.log 3 = -x by ring, Real.exp_neg]
    have hexp0 : Real.exp x ≠ 0 := (Real.exp_pos _).ne'; field_simp [hexp0]; ring
  exact eq9_log_flux_reduction (U := id) (f := f) (a := 1) (lam := 1) (mu := 1)
    (p := 2) (q := 3) (x := x) (t := t) one_ne_zero ht (by norm_num) differentiable_id
    (hflux_d _).differentiableAt hode

/-- Non-vacuity for **Equation 10** (`a = 2, b = -1, c = 1, d = 0, p = 2, q = 1`, `f = exp`):
`u(x, t) = ln(e^t x + e^{2t})` solves `u_t = 2(u e^u u_x)_x + e^{-u}(-e^u + e^w)` for `x > 0`. -/
theorem eq10_nonvacuity_example {x t : ℝ} (hx : 0 < x) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.log (Real.exp t' * x' + Real.exp (2 * t'))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (2 * x') (1 * t')
    partialT u x t =
      2 * partialX (fun x' t' ↦ u x' t' * deriv Real.exp (u x' t') * partialX u x' t') x t +
        ((-1) * Real.exp (u x t) + 1 * Real.exp (w x t) + 0) / deriv Real.exp (u x t) := by
  let phi : ℝ → ℝ := Real.exp; let psi : ℝ → ℝ := fun t' ↦ Real.exp (2 * t')
  let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.log (phi t' * x' + psi t')
  have hpos_x : ∀ x' > 0, 0 < phi t * x' + psi t := fun x' hx' ↦
    add_pos (mul_pos (Real.exp_pos t) hx') (Real.exp_pos _)
  have hpos_t : ∀ t', 0 < phi t' * x + psi t' := fun t' ↦
    add_pos (mul_pos (Real.exp_pos t') hx) (Real.exp_pos _)
  have heq_x : ∀ᶠ x' in 𝓝 x, Real.exp (u x' t) = phi t * x' + psi t := by
    filter_upwards [eventually_gt_nhds hx] with x' hx'; exact Real.exp_log (hpos_x x' hx')
  have heq_t : ∀ᶠ t' in 𝓝 t, Real.exp (u x t') = phi t' * x + psi t' :=
    Eventually.of_forall fun t' ↦ Real.exp_log (hpos_t t')
  have heq_w : Real.exp (u (2 * x) (1 * t)) = phi (1 * t) * (2 * x) + psi (1 * t) :=
    Real.exp_log (add_pos (mul_pos (Real.exp_pos _) (by linarith)) (Real.exp_pos _))
  have hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x' := by
    filter_upwards [eventually_gt_nhds hx] with x' hx'
    exact (((((hasDerivAt_id x').const_mul (phi t)).add_const (psi t)).congr_deriv (by ring)).log
      (hpos_x x' hx').ne').differentiableAt
  have hpsi_d : HasDerivAt psi (2 * Real.exp (2 * t)) t := by
    change HasDerivAt (fun t' ↦ Real.exp (2 * t')) (2 * Real.exp (2 * t)) t
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul 2).exp
  have hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t :=
    ((((Real.hasDerivAt_exp t).mul_const x).add hpsi_d).log (hpos_t t).ne').differentiableAt
  have hf' : deriv Real.exp (u x t) ≠ 0 := by
    rw [(Real.hasDerivAt_exp _).deriv]; exact (Real.exp_pos _).ne'
  have hode_phi : deriv phi t = (-1) * phi t + 1 * 2 * phi (1 * t) := by
    dsimp [phi]; rw [(Real.hasDerivAt_exp t).deriv]; simp only [one_mul]; ring
  have hode_psi : deriv psi t = (-1) * psi t + 1 * psi (1 * t) + 0 + 2 * phi t ^ 2 := by
    rw [hpsi_d.deriv]; dsimp [phi, psi]; simp only [one_mul]
    rw [show Real.exp (2 * t) = Real.exp t ^ 2 from by rw [two_mul, Real.exp_add, sq]]; ring
  exact eq10_implicit_reduction heq_x heq_t heq_w hu_x hu_t
    (Eventually.of_forall fun _ ↦ Real.differentiableAt_exp) hf'
    Real.differentiableAt_exp hpsi_d.differentiableAt hode_phi hode_psi

/-- Non-vacuity for **Equation 11** (`k = λ = 1, p = 2, g = id, F(u, w) = -2w - u`):
`u(x, t) = exp(x - t)` solves `u_t = (u u_x)_x - 2 w - u` for all `x, t : ℝ`. -/
theorem eq11_nonvacuity_example (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (1 * x' - 1 * t')
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (2 * x') (2 * t')
    partialT u x t =
      partialX (fun x' t' ↦ u x' t' * partialX u x' t') x t + (-2 * w x t - u x t) := by
  have hU_d : deriv Real.exp = Real.exp := by ext y; exact (Real.hasDerivAt_exp y).deriv
  have hflux : ∀ z', HasDerivAt (fun z ↦ Real.exp z * deriv Real.exp z)
      (2 * Real.exp (2 * z')) z' := fun z' ↦ by
    rw [show (fun z ↦ Real.exp z * deriv Real.exp z) = fun z ↦ Real.exp (2 * z) from by
      ext z; rw [hU_d, ← Real.exp_add, two_mul]]
    simpa [mul_comm] using ((hasDerivAt_id z').const_mul 2).exp
  have hode : let z := 1 * x - 1 * t; let W := Real.exp (2 * z)
      1 ^ 2 * deriv (fun z' ↦ Real.exp z' * deriv Real.exp z') z +
        1 * deriv Real.exp z + (-2 * W - Real.exp z) = 0 := by
    dsimp only; rw [(hflux (1 * x - 1 * t)).deriv, hU_d]; ring
  exact eq11_travelingWave_reduction (U := Real.exp) (g := id)
    (F := fun u0 w0 ↦ -2 * w0 - u0) (k := 1) (lam := 1) (p := 2) (x := x) (t := t)
    Real.differentiable_exp (hflux _).differentiableAt hode

end Papers.arxiv_2103_01666
