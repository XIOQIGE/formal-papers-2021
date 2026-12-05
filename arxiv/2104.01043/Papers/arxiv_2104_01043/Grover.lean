module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Yohann D'Anello, Simon
   Perdrix, "Quantum Algorithms and Oracles with the Scalable ZX-calculus", arXiv:2104.01043,
   https://arxiv.org/abs/2104.01043, DOI: https://doi.org/10.4204/EPTCS.343.10. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2104_01043.Algorithms
public import Papers.arxiv_2104_01043.Iteration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalable ZX Verification of Grover's Algorithm and Lemma 5 (§3.4)

This module formalizes Section 3.4 and Appendix Lemma 5 of T. Carette, Y. D'Anello, and
S. Perdrix, *Quantum Algorithms and Oracles with the Scalable ZX-calculus* (`arXiv:2104.01043`,
`main.tex` lines 581–662 and 740–833):

- **Lemma 5** (`grover_isometry_lemma`, `main.tex:630–641, 740–833`): the isometry `V_n : 1 → n`
  mapping `|0⟩ ↦ |0^n⟩` and `|1⟩ ↦ ν ∑_{y ≠ 0^n} |y⟩` (`ν = 1 / √(2^n - 1)`) satisfies all four
  equations `keto`, `iso`, `keti`, and `stab` with rotation angle `μ = 2 arccos(-1 / √(2^n))`,
  along with the `4 × 2` inductive matrix identity of the appendix (`main.tex:785–801`).
- **Grover's algorithm** (`main.tex:614–662`): connects the diagrammatic iteration mechanism
  `iterHom cpmProp` (via Lemma 3, `iteration_lemma`) and Lemma 5 to show that after `k` queries on
  a uniquely marked Boolean function `f : BitString n → BitString 1` (`f⁻¹({1}) = {x₀}`), the
  probability of measuring `x₀` is `cos²((2k + 1) μ / 2) = sin²((2k + 1) θ)`
  (`θ = arcsin 2^{-n/2}`), matching `Cslib.Quantum.regProb_run_grover` and
  `Cslib.Quantum.grover_success`, together with the asymptotic
  `μ(n) = π + 2 / √(2^n) + o(1 / √(2^n))` (`main.tex:660`).
- **Non-vacuity witnesses**: unconditional non-degenerate ground witnesses for the main theorem
  hypotheses across `Oracles`, `Algorithms`, and `Grover`.

## Main definitions

- `Papers.arxiv_2104_01043.groverNu`, `groverMu`, `groverIsometry`, `groverInitState`,
  `groverRot`, `groverDiffusion`, `groverStepZero`, `groverStep`, `IsUniqueMarked`

## Main results

- `Papers.arxiv_2104_01043.grover_appendix_matrix_identity` (`main.tex:785–801`)
- `Papers.arxiv_2104_01043.grover_isometry_lemma` (Lemma 5, `main.tex:630–641, 740–833`)
- `Papers.arxiv_2104_01043.grover_prob_eq_cos_sq`,
  `Papers.arxiv_2104_01043.grover_iterHom_cpm_prob` (`main.tex:651–658`)
- `Papers.arxiv_2104_01043.grover_prob_eq_cslib_and_success`,
  `Papers.arxiv_2104_01043.groverMu_asymptotic` (`main.tex:660`)
- `Papers.arxiv_2104_01043.witness_balanced_dj`, `witness_injective_zMerge`,
  `witness_simon_periodic`, `witness_grover_unique_marked`
-/

public section

namespace Papers.arxiv_2104_01043

open Matrix Finset Cslib Cslib.Quantum

/-! ### Grover parameters, isometry, rotation, and diffusion operator -/

/-- Normalization factor `ν = 1 / √(2^n - 1)` for `n ≥ 1` (`main.tex:631`). -/
noncomputable def groverNu (n : ℕ) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ n - 1))⁻¹

/-- Grover rotation angle `μ = 2 arccos(-1 / √(2^n))` in radians (`main.tex:631, 654–660`). -/
noncomputable def groverMu (n : ℕ) : ℝ :=
  2 * Real.arccos (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹))

/-- Relation between `groverMu n` and `Cslib.Quantum.groverAngle (2 ^ n)`:
`μ = π + 2 θ` where `θ = arcsin(1 / √(2^n))` (`main.tex:631, 660`). -/
theorem groverMu_eq_pi_add_two_groverAngle {n : ℕ} (hn : 1 ≤ n) :
    groverMu n = Real.pi + 2 * groverAngle (2 ^ n) := by
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hsq : 1 ≤ Real.sqrt ((2 : ℝ) ^ n) := Real.one_le_sqrt.mpr (by linarith)
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ n) := by linarith
  have hle : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hsq
  have hge : -1 ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by linarith [inv_nonneg.mpr hpos.le]
  rw [groverMu, groverAngle, Nat.cast_pow, Nat.cast_ofNat, Real.arccos_neg,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

theorem cos_groverMu_div_two {n : ℕ} (hn : 1 ≤ n) :
    Real.cos (groverMu n / 2) = -((Real.sqrt ((2 : ℝ) ^ n))⁻¹) := by
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by linarith)
  have hle : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ ≤ 1 :=
    (inv_le_one₀ hpos).mpr (Real.one_le_sqrt.mpr (by linarith))
  rw [groverMu, mul_div_cancel_left₀ _ (by norm_num)]
  exact Real.cos_arccos (by linarith) (by linarith [inv_nonneg.mpr hpos.le])

theorem sin_groverMu_div_two {n : ℕ} (hn : 1 ≤ n) :
    Real.sin (groverMu n / 2) = Real.sqrt ((2 : ℝ) ^ n - 1) / Real.sqrt ((2 : ℝ) ^ n) := by
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by linarith
  rw [groverMu, mul_div_cancel_left₀ _ (by norm_num), Real.sin_arccos, neg_sq, inv_pow,
    Real.sq_sqrt hpos.le]
  have hsub : 1 - ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
    field_simp
  rw [hsub, Real.sqrt_div (by linarith)]

theorem cos_groverMu {n : ℕ} (hn : 1 ≤ n) :
    Real.cos (groverMu n) = 2 / (2 : ℝ) ^ n - 1 := by
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h := Real.cos_two_mul (groverMu n / 2)
  rw [show 2 * (groverMu n / 2) = groverMu n by ring, cos_groverMu_div_two hn, neg_sq, inv_pow,
    Real.sq_sqrt (by linarith)] at h
  rw [h]; ring

theorem sin_groverMu {n : ℕ} (hn : 1 ≤ n) :
    Real.sin (groverMu n) = -(2 * Real.sqrt ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n) := by
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h := Real.sin_two_mul (groverMu n / 2)
  rw [show 2 * (groverMu n / 2) = groverMu n by ring, sin_groverMu_div_two hn,
    cos_groverMu_div_two hn] at h
  rw [h]
  have hsq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
    Real.mul_self_sqrt (by linarith)
  rw [show 2 * (Real.sqrt ((2 : ℝ) ^ n - 1) / Real.sqrt ((2 : ℝ) ^ n)) *
        -(Real.sqrt ((2 : ℝ) ^ n))⁻¹ =
      -(2 * Real.sqrt ((2 : ℝ) ^ n - 1) /
        (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n))) by ring, hsq]

/-- The Lemma 5 isometry `V_n : 1 → n` mapping `|0⟩ ↦ |0^n⟩` and `|1⟩ ↦ ν ∑_{y ≠ 0^n} |y⟩`
(`main.tex:631`). -/
noncomputable def groverIsometry (n : ℕ) : Matrix (BitString n) (BitString 1) ℂ :=
  Matrix.of fun y b ↦
    if b 0 then (if y = (fun _ ↦ false) then 0 else (groverNu n : ℂ))
    else (if y = (fun _ ↦ false) then 1 else 0)

/-- The initial 1-qubit state `[-cos(μ/2), sin(μ/2)]ᵀ` in Lemma 5 (`main.tex:637, 657`). -/
noncomputable def groverInitState (n : ℕ) : Matrix (BitString 1) (BitString 0) ℂ :=
  Matrix.of fun b _ ↦
    if b 0 then (Real.sin (groverMu n / 2) : ℂ) else (-(Real.cos (groverMu n / 2)) : ℂ)

/-- The 1-qubit planar rotation `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]` (`main.tex:655–656`). -/
noncomputable def groverRot (θ : ℝ) : Matrix (BitString 1) (BitString 1) ℂ :=
  Matrix.of fun y x ↦
    match y 0, x 0 with
    | false, false => (Real.cos θ : ℂ)
    | false, true => (Real.sin θ : ℂ)
    | true, false => (-(Real.sin θ) : ℂ)
    | true, true => (Real.cos θ : ℂ)

theorem groverRot_zero : groverRot 0 = 1 := by
  ext y x
  simp only [groverRot, Matrix.of_apply, Matrix.one_apply, Real.cos_zero, Real.sin_zero]
  have hiff : y = x ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
  simp only [hiff]
  cases y 0 <;> cases x 0 <;> simp

theorem groverRot_mul (α β : ℝ) : groverRot α * groverRot β = groverRot (α + β) := by
  ext y x
  simp only [Matrix.mul_apply, groverRot, Matrix.of_apply]
  let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← e1.symm.sum_comp, Fintype.sum_bool]
  have he0 : e1.symm false 0 = false := rfl
  have he1 : e1.symm true 0 = true := rfl
  simp only [he0, he1]
  cases y 0 <;> cases x 0 <;>
    simp only [Real.cos_add, Real.sin_add, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul] <;> ring

theorem groverRot_pow (θ : ℝ) (k : ℕ) : (groverRot θ) ^ k = groverRot ((k : ℝ) * θ) := by
  induction k with
  | zero => simp [groverRot_zero]
  | succ k ih =>
    rw [pow_succ, ih, groverRot_mul]
    congr 1; push_cast; ring

/-- The phase oracle flipping only the all-zero state `|0^n⟩` (`O_0 = I - 2|0^n⟩⟨0^n|`). -/
noncomputable def zeroOracle (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  diagOracle fun y _ ↦ decide (y = fun _ ↦ false)

/-- The diagrammatic Grover diffusion operator `D_n = H^{⊗n} O_0 H^{⊗n} = I - 2|+^n⟩⟨+^n|`
(`main.tex:611–626`). -/
noncomputable def groverDiffusion (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  hadamardPow n * zeroOracle n * hadamardPow n

/-- One Grover iteration for the `0^n`-marked oracle: `G_0 = D_n * O_0` (`main.tex:623–626`). -/
noncomputable def groverStepZero (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  groverDiffusion n * zeroOracle n

/-- One Grover iteration for an arbitrary Boolean oracle `f : BitString n → BitString 1`:
`G_f = D_n * D_f` (`main.tex:611–618`). -/
noncomputable def groverStep {n : ℕ} (f : BitString n → BitString 1) :
    Matrix (BitString n) (BitString n) ℂ :=
  groverDiffusion n * diagOracle f

/-- Unique-preimage promise for Grover's search problem (`main.tex:593`): `f⁻¹({1}) = {x₀}`. -/
@[expose] def IsUniqueMarked {n : ℕ} (x₀ : BitString n) (f : BitString n → BitString 1) : Prop :=
  ∀ x : BitString n, f x 0 = true ↔ x = x₀

theorem groverDiffusion_apply (n : ℕ) (y x : BitString n) :
    groverDiffusion n y x =
      (if y = x then (1 : ℂ) else 0) - 2 * twoRpow (-(n : ℝ)) := by
  simp only [groverDiffusion, zeroOracle, Matrix.mul_apply, hadamardPow_apply, diagOracle_apply]
  have hinner : ∀ u : BitString n,
      (∑ z : BitString n,
        (twoRpow (-(n : ℝ) / 2) * bitInnerSign y z) *
          (if z = u then (if decide (u = fun _ ↦ false) then (-1 : ℂ) else 1) else 0)) *
        (twoRpow (-(n : ℝ) / 2) * bitInnerSign u x) =
      twoRpow (-(n : ℝ)) *
        (if u = fun _ ↦ false then (-1 : ℂ) else 1) * bitInnerSign y u * bitInnerSign u x := by
    intro u
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, decide_eq_true_eq]
      have hsc : twoRpow (-(n : ℝ) / 2) * twoRpow (-(n : ℝ) / 2) = twoRpow (-(n : ℝ)) := by
        rw [twoRpow_add]; congr 1; ring
      rw [← hsc]; ring
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  have hsplit : ∀ u : BitString n,
      twoRpow (-(n : ℝ)) *
        (if u = fun _ ↦ false then (-1 : ℂ) else 1) * bitInnerSign y u * bitInnerSign u x =
      twoRpow (-(n : ℝ)) * (bitInnerSign y u * bitInnerSign u x) -
        (if u = fun _ ↦ false then 2 * twoRpow (-(n : ℝ)) else 0) := by
    intro u
    by_cases hu : u = fun _ ↦ false
    · subst hu; simp [bitInnerSign_apply]; ring
    · simp [hu]; ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bitInnerSign_mul,
    Finset.sum_ite_eq' Finset.univ (fun _ : Fin n ↦ false)]
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  split_ifs
  · rw [← twoRpow_natCast n, twoRpow_add]; simp
  · simp

/-- **Appendix matrix identity for Lemma 5 (`main.tex:785–801`)**:
for every `n ≥ 2`, `(H ⊗ M_{n-1}) * C = C * M_n`, where `C = [[1,0],[0,1],[0,1],[0,1]]` and
`M_k = [[2^{-k/2}, (2^k - 1) 2^{-k/2}], [2^{-k/2}, -2^{-k/2}]]`. -/
theorem grover_appendix_matrix_identity {n : ℕ} (hn : 2 ≤ n) :
    let H1 : Matrix (Fin 2) (Fin 2) ℝ :=
      (Real.sqrt 2)⁻¹ • !![1, 1; 1, -1]
    let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      (Real.sqrt ((2 : ℝ) ^ k))⁻¹ • !![1, (2 : ℝ) ^ k - 1; 1, -1]
    let C : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
      Matrix.of fun p j ↦
        if j = 0 then (if p = (0, 0) then 1 else 0)
        else (if p = (0, 0) then 0 else 1)
    Matrix.kroneckerMap (· * ·) H1 (M (n - 1)) * C = C * M n := by
  intro H1 M C
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    ring
  have hsq : Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ (n - 1)) = Real.sqrt ((2 : ℝ) ^ n) := by
    rw [← Real.sqrt_mul (by norm_num), hpow]
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ =
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
    rw [← mul_inv, hsq]
  ext ⟨a, b⟩ j
  simp only [Matrix.mul_apply, kroneckerMap_apply, H1, M, C, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, and_self, and_false,
      false_and, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;>
    rw [← hinv] <;>
    (try rw [hpow]) <;>
    ring

/-- **Lemma 5 (`main.tex:630–641, 740–833`)**: for every `n ≥ 1`, the isometry
`V_n = groverIsometry n` satisfies all four diagrammatic equations:
1. `keto`: `V_n |0⟩ = |0^n⟩`
2. `iso`: `V_nᴴ V_n = I₂`
3. `keti`: `V_n |ψ_μ⟩ = |+^n⟩`
4. `stab`: `G_0 V_n = V_n R(μ)` -/
theorem grover_isometry_lemma {n : ℕ} (hn : 1 ≤ n) :
    (groverIsometry n * ketZeroMat = ketZeroPow n) ∧
    ((groverIsometry n)ᴴ * groverIsometry n = 1) ∧
    (groverIsometry n * groverInitState n = ketPlusPow n) ∧
    (groverStepZero n * groverIsometry n = groverIsometry n * groverRot (groverMu n)) := by
  have h2n_nat : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2n_nat
  have h2n_sub_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_sub_pos : 0 < Real.sqrt ((2 : ℝ) ^ n - 1) := Real.sqrt_pos.mpr h2n_sub_pos
  have htwo_neg : twoRpow (-(n : ℝ)) = (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ := by
    have hmul : twoRpow (-(n : ℝ)) * (2 : ℂ) ^ n = 1 := by
      rw [← twoRpow_natCast n, twoRpow_add, neg_add_cancel, twoRpow_zero]
    have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h : twoRpow (-(n : ℝ)) = ((2 : ℂ) ^ n)⁻¹ :=
      mul_right_cancel₀ hne (by rw [hmul, inv_mul_cancel₀ hne])
    rw [h]; push_cast; rfl
  have htwo_neg_half : twoRpow (-(n : ℝ) / 2) = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
    have hsq : twoRpow (-(n : ℝ) / 2) * twoRpow (-(n : ℝ) / 2) =
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
      rw [twoRpow_add, show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring, htwo_neg,
        ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by linarith)]
      push_cast; rfl
    have hnn := twoRpow_nonneg (-(n : ℝ) / 2)
    have hre_sq : (twoRpow (-(n : ℝ) / 2)).re ^ 2 = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹) ^ 2 := by
      have hre := congrArg Complex.re hsq
      simp only [Complex.mul_re, hnn.1, mul_zero, sub_zero, Complex.ofReal_re,
        Complex.ofReal_im] at hre
      linarith [sq (twoRpow (-(n : ℝ) / 2)).re, sq (Real.sqrt ((2 : ℝ) ^ n))⁻¹]
    have hre : (twoRpow (-(n : ℝ) / 2)).re = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
      nlinarith [hnn.2, inv_nonneg.mpr hsqrt_pos.le]
    exact Complex.ext hre hnn.1
  have hcard_ne : ((Finset.univ.filter fun y : BitString n ↦ y ≠ fun _ ↦ false).card : ℝ) =
      (2 : ℝ) ^ n - 1 := by
    have hfilt : (Finset.univ.filter fun y : BitString n ↦ y ≠ fun _ ↦ false) =
        Finset.univ.erase (fun _ : Fin n ↦ false) := by
      ext y; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have hle : 1 ≤ 2 ^ n := by omega
    rw [Nat.cast_sub hle]; push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. `keto`: `V_n |0⟩ = |0^n⟩`
  · ext y u
    simp only [Matrix.mul_apply, groverIsometry, Matrix.of_apply, ketZeroMat_apply,
      ketZeroPow_apply]
    let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← e1.symm.sum_comp, Fintype.sum_bool]
    have he0 : e1.symm false 0 = false := rfl
    have he1 : e1.symm true 0 = true := rfl
    simp [he0, he1]
  -- 2. `iso`: `V_nᴴ V_n = I₂`
  · ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, groverIsometry, Matrix.of_apply,
      Matrix.one_apply]
    have hiff : a = b ↔ a 0 = b 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
    simp only [hiff]
    cases ha : a 0 <;> cases hb : b 0 <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y = fun _ ↦ false <;> simp [hy]
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y = fun _ ↦ false <;> simp [hy]
    · have hterm : ∀ y : BitString n,
          star (if y = fun _ ↦ false then (0 : ℂ) else (groverNu n : ℂ)) *
            (if y = fun _ ↦ false then (0 : ℂ) else (groverNu n : ℂ)) =
          if y ≠ fun _ ↦ false then (((groverNu n) ^ 2 : ℝ) : ℂ) else 0 := by
        intro y
        by_cases hy : y = fun _ ↦ false
        · simp [hy]
        · simp [hy, sq]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard_c : ((Finset.univ.filter fun y : BitString n ↦ y ≠ fun _ ↦ false).card : ℂ) =
          (((2 : ℝ) ^ n - 1 : ℝ) : ℂ) := by exact_mod_cast hcard_ne
      rw [hcard_c, ← Complex.ofReal_mul, groverNu, inv_pow, Real.sq_sqrt h2n_sub_pos.le,
        mul_inv_cancel₀ h2n_sub_pos.ne', Complex.ofReal_one]
  -- 3. `keti`: `V_n |ψ_μ⟩ = |+^n⟩`
  · ext y u
    simp only [Matrix.mul_apply, groverIsometry, groverInitState, Matrix.of_apply, ketPlusPow_apply,
      htwo_neg_half]
    let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← e1.symm.sum_comp, Fintype.sum_bool]
    have he0 : e1.symm false 0 = false := rfl
    have he1 : e1.symm true 0 = true := rfl
    simp only [he0, he1, ↓reduceIte, Bool.false_eq_true]
    by_cases hy : y = fun _ ↦ false
    · simp only [hy, ↓reduceIte, zero_mul, zero_add, one_mul, cos_groverMu_div_two hn,
        Complex.ofReal_neg, neg_neg]
    · simp only [hy, ↓reduceIte, zero_mul, add_zero, sin_groverMu_div_two hn, groverNu,
        ← Complex.ofReal_mul]
      congr 1
      field_simp
  -- 4. `stab`: `G_0 V_n = V_n R(μ)`
  · ext y b
    simp only [groverStepZero, Matrix.mul_apply, groverDiffusion_apply, zeroOracle,
      diagOracle_apply, groverIsometry, groverRot, Matrix.of_apply, htwo_neg]
    have hO : ∀ u : BitString n,
        (∑ z : BitString n,
          ((if y = z then (1 : ℂ) else 0) - 2 * (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹) *
            (if z = u then (if decide (u = fun _ ↦ false) then (-1 : ℂ) else 1) else 0)) =
        ((if y = u then (1 : ℂ) else 0) - 2 * (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹) *
          (if u = fun _ ↦ false then (-1 : ℂ) else 1) := by
      intro u
      rw [Finset.sum_eq_single u]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hO]
    let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← e1.symm.sum_comp, Fintype.sum_bool]
    have he0 : e1.symm false 0 = false := rfl
    have he1 : e1.symm true 0 = true := rfl
    simp only [he0, he1]
    have hcard_c : ((Finset.univ.filter fun u : BitString n ↦ u ≠ fun _ ↦ false).card : ℂ) =
        (((2 : ℝ) ^ n - 1 : ℝ) : ℂ) := by exact_mod_cast hcard_ne
    have h2nc : (((2 : ℝ) ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 : ℝ) ^ n ≠ 0)
    have hnu_sq : (groverNu n : ℂ) * (Real.sqrt ((2 : ℝ) ^ n - 1) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, groverNu, inv_mul_cancel₀ hsqrt_sub_pos.ne', Complex.ofReal_one]
    cases hb : b 0
    · -- Column `|0⟩`
      rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
      · simp only [↓reduceIte, Bool.false_eq_true, mul_one, cos_groverMu hn, sin_groverMu hn]
        by_cases hy : y = fun _ ↦ false
        · simp only [hy, ↓reduceIte, zero_mul, zero_add, one_mul]
          push_cast; field_simp; ring
        · simp only [hy, ↓reduceIte, zero_mul, add_zero, zero_sub]
          have hreal : -(2 * ((2 : ℝ) ^ n)⁻¹) * (-1) =
              groverNu n * -(-(2 * Real.sqrt ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n)) := by
            rw [groverNu]; field_simp
          exact_mod_cast hreal
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Column `|1⟩`
      simp only [↓reduceIte]
      have hsum_ne : ∑ u : BitString n,
          ((if y = u then (1 : ℂ) else 0) - 2 * (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹) *
            (if u = fun _ ↦ false then (-1 : ℂ) else 1) *
            (if u = fun _ ↦ false then (0 : ℂ) else (groverNu n : ℂ)) =
          (if y = fun _ ↦ false then (0 : ℂ) else (groverNu n : ℂ)) -
            2 * (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ n - 1 : ℝ) : ℂ) * (groverNu n : ℂ) := by
        have hrew : ∀ u : BitString n,
            ((if y = u then (1 : ℂ) else 0) - 2 * (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹) *
              (if u = fun _ ↦ false then (-1 : ℂ) else 1) *
              (if u = fun _ ↦ false then (0 : ℂ) else (groverNu n : ℂ)) =
            (if u = y ∧ u ≠ fun _ ↦ false then (groverNu n : ℂ) else 0) -
              (if u ≠ fun _ ↦ false then 2 * (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ * (groverNu n : ℂ)
                else 0) := by
          intro u
          by_cases hu : u = fun _ ↦ false
          · simp [hu]
          · by_cases hyu : y = u
            · simp [hu, hyu]; ring
            · simp [hu, hyu, Ne.symm hyu]
        simp_rw [hrew]
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single y]
          · by_cases hy : y = fun _ ↦ false <;> simp [hy]
          · intro u _ hu; simp [hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            hcard_c]
          ring
      rw [hsum_ne]
      simp only [↓reduceIte, Bool.false_eq_true, cos_groverMu hn, sin_groverMu hn]
      by_cases hy : y = fun _ ↦ false
      · simp only [hy, ↓reduceIte, zero_sub, zero_mul, zero_add, one_mul]
        have hreal : -(2 * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n - 1) * groverNu n) =
            -(2 * Real.sqrt ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n) := by
          have hdiv : ((2 : ℝ) ^ n - 1) * (Real.sqrt ((2 : ℝ) ^ n - 1))⁻¹ =
              Real.sqrt ((2 : ℝ) ^ n - 1) := by
            calc ((2 : ℝ) ^ n - 1) * (Real.sqrt ((2 : ℝ) ^ n - 1))⁻¹
                = Real.sqrt ((2 : ℝ) ^ n - 1) *
                    (Real.sqrt ((2 : ℝ) ^ n - 1) * (Real.sqrt ((2 : ℝ) ^ n - 1))⁻¹) := by
                  rw [← mul_assoc, Real.mul_self_sqrt h2n_sub_pos.le]
              _ = Real.sqrt ((2 : ℝ) ^ n - 1) := by
                  rw [mul_inv_cancel₀ hsqrt_sub_pos.ne', mul_one]
          rw [groverNu, mul_assoc (2 * ((2 : ℝ) ^ n)⁻¹), hdiv]; ring
        exact_mod_cast hreal
      · simp only [hy, ↓reduceIte, zero_mul, add_zero]
        have hreal : groverNu n - 2 * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n - 1) * groverNu n =
            groverNu n * (2 / (2 : ℝ) ^ n - 1) := by
          field_simp; ring
        exact_mod_cast hreal

/-! ### Phase sliding (`x₀ → 0^n`), iteration (`Lemma 3`), probability & Cslib bridge -/

private theorem bitXor_involutive {n : ℕ} (a b : BitString n) :
    (fun j ↦ (a j ^^ b j) ^^ b j) = a :=
  funext fun j ↦ by cases a j <;> cases b j <;> rfl

private theorem bitXor_eq_iff {n : ℕ} (a b c : BitString n) :
    (fun j ↦ a j ^^ c j) = b ↔ a = (fun j ↦ b j ^^ c j) :=
  ⟨fun h ↦ by subst h; exact (bitXor_involutive a c).symm,
    fun h ↦ by subst h; exact bitXor_involutive b c⟩

private theorem bitXor_cancel_right {n : ℕ} (a b c : BitString n) :
    (fun j ↦ a j ^^ c j) = (fun j ↦ b j ^^ c j) ↔ a = b := by
  rw [bitXor_eq_iff, bitXor_involutive]

private theorem xPhase_pi_involution {n : ℕ} (x₀ : BitString n) :
    xPhase n (fun j ↦ if x₀ j then Real.pi else 0) *
      xPhase n (fun j ↦ if x₀ j then Real.pi else 0) = 1 := by
  let Z₀ := zPhase n (fun j ↦ if x₀ j then Real.pi else 0)
  have hz2 : Z₀ * Z₀ = 1 := by
    ext y x
    simp only [Z₀, Matrix.mul_apply, zPhase_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · by_cases h : y = x
      · subst h
        simp only [↓reduceIte, ← Complex.exp_add]
        have hexp : Complex.exp ((∑ j : Fin n, if y j then if x₀ j then Real.pi else 0 else 0) *
            Complex.I) = ∏ j : Fin n, if y j && x₀ j then (-1 : ℂ) else 1 := by
          rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
          exact Finset.prod_congr rfl fun j _ ↦ by
            cases y j <;> cases x₀ j <;> simp [Complex.exp_pi_mul_I]
        rw [Complex.exp_add, hexp, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ ↦ by cases y j <;> cases x₀ j <;> simp
      · simp [h]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc xPhase n (fun j ↦ if x₀ j then Real.pi else 0) *
        xPhase n (fun j ↦ if x₀ j then Real.pi else 0)
      = (hadamardPow n * Z₀ * hadamardPow n) * (hadamardPow n * Z₀ * hadamardPow n) := by
        simp only [Z₀, xPhase_eq_hadamardPow_mul]
    _ = hadamardPow n * Z₀ * (hadamardPow n * hadamardPow n) * Z₀ * hadamardPow n := by
        simp only [Matrix.mul_assoc]
    _ = hadamardPow n * (Z₀ * Z₀) * hadamardPow n := by
        rw [hadamardPow_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hz2, Matrix.mul_one, hadamardPow_mul_self]

private theorem xPhase_pi_entry {n : ℕ} (x₀ y x : BitString n) :
    xPhase n (fun j ↦ if x₀ j then Real.pi else 0) y x =
      if y = (fun j ↦ x j ^^ x₀ j) then 1 else 0 := by
  have h := congrFun (xPhase_apply_ket_basis n x₀ x) y
  simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h
  exact h

/-- Sliding the red `x₀` phase out of Grover's step (`main.tex:620–626`):
`G_f = X_n(π·x₀) · G_0 · X_n(π·x₀)` whenever `f⁻¹({1}) = {x₀}`. -/
theorem groverStep_eq_conj_groverStepZero {n : ℕ} {x₀ : BitString n}
    {f : BitString n → BitString 1} (hf : IsUniqueMarked x₀ f) :
    let X₀ := xPhase n (fun j ↦ if x₀ j then Real.pi else 0)
    groverStep f = X₀ * groverStepZero n * X₀ := by
  intro X₀
  have hD_comm : X₀ * groverDiffusion n * X₀ = groverDiffusion n := by
    ext y x
    simp only [Matrix.mul_apply, X₀, xPhase_pi_entry, groverDiffusion_apply]
    rw [Finset.sum_eq_single (fun j ↦ x j ^^ x₀ j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (fun j ↦ y j ^^ x₀ j)]
      · simp only [bitXor_involutive, bitXor_cancel_right, ↓reduceIte, one_mul]
      · intro w _ hw
        have hne : y ≠ fun j ↦ w j ^^ x₀ j :=
          fun h ↦ hw ((bitXor_eq_iff w y x₀).mp h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hO_conj : X₀ * zeroOracle n * X₀ = diagOracle f := by
    ext y x
    simp only [Matrix.mul_apply, X₀, xPhase_pi_entry, zeroOracle, diagOracle_apply]
    rw [Finset.sum_eq_single (fun j ↦ x j ^^ x₀ j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (fun j ↦ y j ^^ x₀ j)]
      · have hiff2 : ((fun j ↦ x j ^^ x₀ j) = fun _ ↦ false) ↔ f x 0 = true := by
          rw [hf x, bitXor_eq_iff]
          have hfx : (fun j : Fin n ↦ false ^^ x₀ j) = x₀ :=
            funext fun j ↦ by cases x₀ j <;> rfl
          rw [hfx]
        simp only [bitXor_involutive, bitXor_cancel_right, decide_eq_true_eq, hiff2,
          ↓reduceIte, one_mul]
      · intro w _ hw
        have hne : y ≠ fun j ↦ w j ^^ x₀ j :=
          fun h ↦ hw ((bitXor_eq_iff w y x₀).mp h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX2 : X₀ * X₀ = 1 := xPhase_pi_involution x₀
  calc groverStep f = groverDiffusion n * diagOracle f := rfl
    _ = (X₀ * groverDiffusion n * X₀) * (X₀ * zeroOracle n * X₀) := by rw [hD_comm, hO_conj]
    _ = X₀ * groverDiffusion n * (X₀ * X₀) * zeroOracle n * X₀ := by simp only [Matrix.mul_assoc]
    _ = X₀ * groverStepZero n * X₀ := by
        rw [hX2, Matrix.mul_one, groverStepZero]; simp only [Matrix.mul_assoc]

/-- **Grover's algorithm exact amplitude and probability (`main.tex:643–658`)**:
for every `n ≥ 1`, uniquely marked `f` (`f⁻¹({1}) = {x₀}`), and `k : ℕ` iterations,
the amplitude of `|x₀⟩` is `-cos((2k + 1) μ / 2)` and the success probability is
`cos²((2k + 1) μ / 2)`. -/
theorem grover_prob_eq_cos_sq {n : ℕ} (hn : 1 ≤ n) {x₀ : BitString n}
    {f : BitString n → BitString 1} (hf : IsUniqueMarked x₀ f) (k : ℕ) :
    ((ketBasisPow x₀)ᴴ * ((groverStep f) ^ k * ketPlusPow n)) Fin.elim0 Fin.elim0 =
      (-(Real.cos ((2 * (k : ℝ) + 1) * groverMu n / 2)) : ℂ) ∧
    ‖((ketBasisPow x₀)ᴴ * ((groverStep f) ^ k * ketPlusPow n)) Fin.elim0 Fin.elim0‖ ^ 2 =
      Real.cos ((2 * (k : ℝ) + 1) * groverMu n / 2) ^ 2 := by
  let X₀ := xPhase n (fun j ↦ if x₀ j then Real.pi else 0)
  have hX2 : X₀ * X₀ = 1 := xPhase_pi_involution x₀
  have hpow_conj : (groverStep f) ^ k = X₀ * (groverStepZero n) ^ k * X₀ := by
    induction k with
    | zero => simp [hX2]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, groverStep_eq_conj_groverStepZero hf]
      calc X₀ * groverStepZero n ^ k * X₀ * (X₀ * groverStepZero n * X₀)
          = X₀ * groverStepZero n ^ k * (X₀ * X₀) * groverStepZero n * X₀ := by
            simp [Matrix.mul_assoc]
        _ = X₀ * (groverStepZero n ^ k * groverStepZero n) * X₀ := by
            rw [hX2, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have hX_plus : X₀ * ketPlusPow n = ketPlusPow n := by
    ext y u
    simp only [Matrix.mul_apply, X₀, xPhase_pi_entry, ketPlusPow_apply]
    rw [Finset.sum_eq_single (fun j ↦ y j ^^ x₀ j)]
    · simp
    · intro w _ hw
      have hne : y ≠ fun j ↦ w j ^^ x₀ j := fun h ↦ hw ((bitXor_eq_iff w y x₀).mp h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX_ket : (ketBasisPow x₀)ᴴ * X₀ = (ketZeroPow n)ᴴ := by
    ext u x
    simp only [Matrix.mul_apply, conjTranspose_apply, ketBasisPow_apply, ketZeroPow_apply, X₀,
      xPhase_pi_entry]
    rw [Finset.sum_eq_single x₀]
    · have hiff : (x₀ = fun j ↦ x j ^^ x₀ j) ↔ x = fun _ ↦ false := by
        rw [eq_comm, bitXor_eq_iff]
        have hxx : (fun j : Fin n ↦ x₀ j ^^ x₀ j) = fun _ ↦ false :=
          funext fun j ↦ by cases x₀ j <;> rfl
        rw [hxx]
      simp [hiff]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨hketo, hiso, hketi, hstab⟩ := grover_isometry_lemma hn
  have hstab_pow : ∀ m : ℕ, (groverStepZero n) ^ m * groverIsometry n =
      groverIsometry n * groverRot ((m : ℝ) * groverMu n) := by
    intro m
    rw [← groverRot_pow]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hstab, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hmat : (ketBasisPow x₀)ᴴ * ((groverStep f) ^ k * ketPlusPow n) =
      ketZeroMatᴴ * (groverRot ((k : ℝ) * groverMu n) * groverInitState n) := by
    calc (ketBasisPow x₀)ᴴ * ((groverStep f) ^ k * ketPlusPow n)
        = ((ketBasisPow x₀)ᴴ * X₀) * ((groverStepZero n) ^ k * (X₀ * ketPlusPow n)) := by
          rw [hpow_conj]; simp only [Matrix.mul_assoc]
      _ = (ketZeroPow n)ᴴ * ((groverStepZero n) ^ k * (groverIsometry n * groverInitState n)) := by
          rw [hX_ket, hX_plus, ← hketi]
      _ = (groverIsometry n * ketZeroMat)ᴴ *
            (((groverStepZero n) ^ k * groverIsometry n) * groverInitState n) := by
          rw [hketo, Matrix.mul_assoc]
      _ = ketZeroMatᴴ * (((groverIsometry n)ᴴ * groverIsometry n) *
            (groverRot ((k : ℝ) * groverMu n) * groverInitState n)) := by
          rw [hstab_pow k, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ketZeroMatᴴ * (groverRot ((k : ℝ) * groverMu n) * groverInitState n) := by
          rw [hiso, Matrix.one_mul]
  have hamp : ((ketBasisPow x₀)ᴴ * ((groverStep f) ^ k * ketPlusPow n)) Fin.elim0 Fin.elim0 =
      (-(Real.cos ((2 * (k : ℝ) + 1) * groverMu n / 2)) : ℂ) := by
    rw [hmat]
    simp only [Matrix.mul_apply, conjTranspose_apply, ketZeroMat_apply, groverRot, groverInitState,
      Matrix.of_apply]
    let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← e1.symm.sum_comp, Fintype.sum_bool]
    have he0 : e1.symm false 0 = false := rfl
    have he1 : e1.symm true 0 = true := rfl
    simp only [he0, he1, Bool.true_eq_false, ↓reduceIte, star_one, star_zero, one_mul, zero_mul,
      zero_add]
    rw [← e1.symm.sum_comp, Fintype.sum_bool]
    simp only [he0, he1, ↓reduceIte, Bool.false_eq_true]
    have htrig : Real.sin ((k : ℝ) * groverMu n) * Real.sin (groverMu n / 2) +
        Real.cos ((k : ℝ) * groverMu n) * -(Real.cos (groverMu n / 2)) =
        -(Real.cos ((2 * (k : ℝ) + 1) * groverMu n / 2)) := by
      have harg : (2 * (k : ℝ) + 1) * groverMu n / 2 =
          (k : ℝ) * groverMu n + groverMu n / 2 := by ring
      rw [harg, Real.cos_add]; ring
    exact_mod_cast htrig
  refine ⟨hamp, ?_⟩
  rw [hamp, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Grover's algorithm via the scalable iteration mechanism (`Lemma 3` + `Lemma 5`,
`main.tex:614–618, 651–658`)**: in `S(CPM₂)`, applying the feedback iteration diagram
`iterHom cpmProp k (ScalableHom.scale cpmProp.toMonoProp 1 (CPMMap.ofMatrix (groverStep f)))`
(`k + 1` iterations via `iteration_lemma`), stripping back to `CPM₂`, applying to `|+^n⟩⟨+^n|`,
and measuring `|x₀⟩⟨x₀|` yields exact probability `cos²((2(k + 1) + 1) μ / 2)`. -/
theorem grover_iterHom_cpm_prob {n : ℕ} (hn : 1 ≤ n) {x₀ : BitString n}
    {f : BitString n → BitString 1} (hf : IsUniqueMarked x₀ f) (k : ℕ) :
    let hsz : (ScalableObj.wirePow 1 n).box.size = n := by simp
    let stepHom := ScalableHom.scale cpmProp.toMonoProp 1 (CPMMap.ofMatrix (groverStep f))
    let iterCPM : CPMMap n n :=
      cpmProp.toMonoProp.castHom hsz hsz (ScalableHom.strip (iterHom cpmProp k stepHom))
    ((CPMMap.ofMatrix (ketPlusPow n)).comp
        (iterCPM.comp (CPMMap.ofMatrix (ketBasisPow x₀)ᴴ))).apply 1 Fin.elim0 Fin.elim0 =
      ((Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * groverMu n / 2) ^ 2 : ℝ) : ℂ) := by
  intro hsz stepHom iterCPM
  have hstep_strip :
      cpmProp.toMonoProp.castHom hsz hsz (ScalableHom.strip (boxHom stepHom)) =
        CPMMap.ofMatrix (groverStep f) := by
    let g0 : cpmProp.Hom n n := CPMMap.ofMatrix (groverStep f)
    have hsc1 : ScalableHom.strip stepHom =
        cpmProp.toMonoProp.castHom (ScalableObj.size_wirePow_one n).symm
          (ScalableObj.size_wirePow_one n).symm g0 :=
      ScalableHom.strip_scale_one (D := cpmProp.toMonoProp) (f := g0)
    rw [strip_boxHom, hsc1]
    exact (cpmProp.toMonoProp.castHom_trans _ _ _ _ _).trans
      ((cpmProp.toMonoProp.castHom_trans _ _ _ _ g0).trans
        (cpmProp.toMonoProp.castHom_rfl g0))
  have hcomp_cast : ∀ {a b : ℕ} (hab : a = b) (g₁ g₂ : cpmProp.Hom a a),
      cpmProp.toMonoProp.castHom hab hab (cpmProp.comp g₁ g₂) =
        (cpmProp.toMonoProp.castHom hab hab g₁).comp (cpmProp.toMonoProp.castHom hab hab g₂) := by
    intro a b hab g₁ g₂; subst hab; rfl
  have hpow_cpm : ∀ m : ℕ,
      cpmProp.toMonoProp.castHom hsz hsz
        (ScalableHom.strip (ScalableHom.pow (boxHom stepHom) m)) =
        CPMMap.ofMatrix ((groverStep f) ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [ScalableHom.pow_zero, ScalableHom.strip_id, cpmProp.toMonoProp.castHom_id]
      rfl
    | succ m ih =>
      rw [ScalableHom.pow_succ, ScalableHom.strip_comp, hcomp_cast, hstep_strip, ih,
        CPMMap.ofMatrix_comp, ← pow_succ]
  have hiter_eq : iterCPM = CPMMap.ofMatrix ((groverStep f) ^ (k + 1)) := by
    dsimp only [iterCPM]
    rw [iteration_lemma cpmProp k stepHom]
    exact hpow_cpm (k + 1)
  rw [hiter_eq, CPMMap.ofMatrix_comp, CPMMap.ofMatrix_comp, CPMMap.ofMatrix_apply,
    Matrix.mul_one, Matrix.mul_apply, Finset.sum_eq_single (Fin.elim0 : BitString 0)]
  · simp only [conjTranspose_apply, Matrix.mul_assoc]
    rw [(grover_prob_eq_cos_sq hn hf (k + 1)).1]
    rw [star_neg, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  · intro u _ hu; exact absurd (eq_bitString_zero u Fin.elim0) hu
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Bridge to `Cslib.Quantum.regProb_run_grover` and `Cslib.Quantum.grover_success`**:
`cos²((2k + 1) μ / 2) = sin²((2k + 1) θ)` for all `k`, and at `T = ⌊π / (4θ)⌋ ≤ π √(2^n) / 4`,
the diagrammatic Grover success probability is at least `1 - 2^{-n}`. -/
theorem grover_prob_eq_cslib_and_success {n : ℕ} (hn : 1 ≤ n) (x₀ : BitString n)
    (e : Fin (2 ^ n) ≃ BitString n) :
    (∀ k : ℕ,
      Real.cos ((2 * (k : ℝ) + 1) * groverMu n / 2) ^ 2 =
        regProb (run (grover (2 ^ n)) (uniform (2 ^ n)) (marked (e.symm x₀)) k) (e.symm x₀)) ∧
    let T := ⌊Real.pi / (4 * groverAngle (2 ^ n))⌋₊
    1 - ((2 ^ n : ℕ) : ℝ)⁻¹ ≤ Real.cos ((2 * (T : ℝ) + 1) * groverMu n / 2) ^ 2 ∧
      (T : ℝ) ≤ Real.pi * Real.sqrt (2 ^ n) / 4 := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hcos_sin : ∀ k : ℕ,
      Real.cos ((2 * (k : ℝ) + 1) * groverMu n / 2) ^ 2 =
        Real.sin ((2 * (k : ℝ) + 1) * groverAngle (2 ^ n)) ^ 2 := by
    intro k
    rw [groverMu_eq_pi_add_two_groverAngle hn]
    have harg : (2 * (k : ℝ) + 1) * (Real.pi + 2 * groverAngle (2 ^ n)) / 2 =
        ((2 * (k : ℝ) + 1) * groverAngle (2 ^ n) + Real.pi / 2) + (k : ℝ) * Real.pi := by ring
    have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [harg, Real.cos_add_nat_mul_pi, mul_pow, hsq1, one_mul,
      Real.cos_add_pi_div_two, neg_sq]
  refine ⟨fun k ↦ by rw [hcos_sin k, regProb_run_grover h2n], ?_⟩
  have hs := grover_success h2n (e.symm x₀)
  exact ⟨by rw [hcos_sin, ← regProb_run_grover h2n]; exact hs.1,
    by simpa [Nat.cast_pow, Nat.cast_ofNat] using hs.2⟩

/-- **Asymptotic expansion of `μ` (`main.tex:660`)**:
`μ(n) = π + 2 / √(2^n) + o(1 / √(2^n))` as `n → ∞`, expressed as
`√(2^n) · (μ(n) - π - 2 / √(2^n)) → 0`. -/
theorem groverMu_asymptotic :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.sqrt ((2 : ℝ) ^ n) * (groverMu n - Real.pi - 2 / Real.sqrt ((2 : ℝ) ^ n)))
      Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt ((2 : ℝ) ^ n))⁻¹) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hsq : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((2 : ℝ) ^ n)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun b ↦
        (Filter.tendsto_atTop.mp h2 (max 0 b ^ 2)).mono fun n hn ↦ by
          calc b ≤ max 0 b := le_max_right 0 b
            _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
            _ ≤ Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_le_sqrt hn
    exact tendsto_inv_atTop_zero.comp hsq
  have hderiv : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)
  have hslope := hderiv.tendsto_slope_zero_right
  have hcomp : Filter.Tendsto
      (fun n : ℕ ↦ ((Real.sqrt ((2 : ℝ) ^ n))⁻¹)⁻¹ •
        (Real.arcsin ((Real.sqrt ((2 : ℝ) ^ n))⁻¹) - Real.arcsin 0))
      Filter.atTop (nhds 1) := by
    have hwin : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt ((2 : ℝ) ^ n))⁻¹)
        Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
        (Filter.Eventually.of_forall fun n ↦
          Set.mem_Ioi.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))))
    simpa [Function.comp_def, zero_add] using hslope.comp hwin
  have hsub : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (Real.sqrt ((2 : ℝ) ^ n) * Real.arcsin ((Real.sqrt ((2 : ℝ) ^ n))⁻¹) - 1))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt ((2 : ℝ) ^ n) * Real.arcsin ((Real.sqrt ((2 : ℝ) ^ n))⁻¹))
        Filter.atTop (nhds 1) := by
      simpa [smul_eq_mul, inv_inv, Real.arcsin_zero, sub_zero] using hcomp
    simpa using (h1.sub_const 1).const_mul 2
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [groverMu_eq_pi_add_two_groverAngle hn, groverAngle, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; ring

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate witness (`n = 2, m = 1`) for Lemma 4 (`isBalancedFn_iff_zState`) and
Deutsch–Jozsa (`deutschJozsa_prob_zero_of_balanced`): parity `x ↦ x 0 ^^ x 1`. -/
theorem witness_balanced_dj :
    let f : BitString 2 → BitString 1 := fun x _ ↦ x 0 ^^ x 1
    IsBalancedFn f ∧ djAmp f = 0 ∧ ‖djAmp f‖ ^ 2 = 0 := by
  intro f
  have hbal : IsBalancedFn f := by
    intro y₁ y₂
    have hcard : ∀ y : BitString 1,
        (Finset.univ.filter fun x : BitString 2 ↦ f x = y).card = 2 := by
      intro y
      have heq : (Finset.univ.filter fun x : BitString 2 ↦ f x = y) =
          {(fun i : Fin 2 ↦ if i = 0 then false else y 0),
           (fun i : Fin 2 ↦ if i = 0 then true else !y 0)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, funext_iff, Fin.forall_fin_one, Fin.forall_fin_two, f]
        cases x 0 <;> cases x 1 <;> cases y 0 <;> decide
      have hne : (fun i : Fin 2 ↦ if i = 0 then false else y 0) ≠
          (fun i : Fin 2 ↦ if i = 0 then true else !y 0) := by
        intro h; have := congrFun h 0; simp at this
      rw [heq, Finset.card_pair hne]
    rw [hcard y₁, hcard y₂]
  exact ⟨hbal, deutschJozsa_prob_zero_of_balanced (by omega) hbal⟩

/-- Non-degenerate witness (`n = 2, m = 3`) for Lemma 4 (`injective_iff_zMerge`): zero-padding
embedding `BitString 2 → BitString 3`. -/
theorem witness_injective_zMerge :
    let f : BitString 2 → BitString 3 := fun x i ↦ if h : i.val < 2 then x ⟨i.val, h⟩ else false
    Function.Injective f ∧
      zMerge 3 * fhilbTensor (funcArrow f) (funcArrow f) =
        twoRpow (((3 : ℝ) - 2) / 2) • (funcArrow f * zMerge 2) := by
  intro f
  have hinj : Function.Injective f := by
    intro x y hxy
    funext j
    have h := congrFun hxy ⟨j.val, by omega⟩
    have hlt : j.val < 2 := j.isLt
    simp only [f, hlt, ↓reduceDIte] at h
    exact h
  exact ⟨hinj, (injective_iff_zMerge f).mp hinj⟩

/-- Non-degenerate witness (`n = 2`, even-weight period `s = (true, true)`) for Simon's algorithm
(`IsStrictlyPeriodic` and `simon_output_eq_uniform_perp`). -/
theorem witness_simon_periodic :
    let s : BitString 2 := fun _ ↦ true
    let f : BitString 2 → BitString 2 := fun x i ↦ if i = 0 then x 0 ^^ x 1 else false
    IsStrictlyPeriodic s f ∧
      ∀ y y' : BitString 2,
        (simonCircuitCPM f).apply 1 (joinBits y Fin.elim0) (joinBits y' Fin.elim0) =
          simonUniformPerp s y y' := by
  intro s f
  have hf : IsStrictlyPeriodic s f := by
    refine ⟨by intro h; have := congrFun h 0; simp [s] at this, fun x y ↦ ?_⟩
    simp only [funext_iff, Fin.forall_fin_two, f, s]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
  exact ⟨hf, simon_output_eq_uniform_perp hf⟩

/-- Non-degenerate witness (`n = 2`, `N = 4`, `k = 1`, marked item `x₀ = (true, false)`) for
Lemma 5 and Grover's algorithm: one query finds `x₀` with exact probability `1`. -/
theorem witness_grover_unique_marked :
    let x₀ : BitString 2 := fun i ↦ decide (i = 0)
    let f : BitString 2 → BitString 1 := fun x _ ↦ decide (x = x₀)
    IsUniqueMarked x₀ f ∧
      ‖(((ketBasisPow x₀)ᴴ * ((groverStep f) ^ 1 * ketPlusPow 2)) :
          Matrix (BitString 0) (BitString 0) ℂ) Fin.elim0 Fin.elim0‖ ^ 2 = 1 := by
  intro x₀ f
  have hf : IsUniqueMarked x₀ f := fun x ↦ by simp [f]
  refine ⟨hf, ?_⟩
  rw [(grover_prob_eq_cos_sq (by omega) hf 1).2]
  have hmu : groverMu 2 = 4 * Real.pi / 3 := by
    rw [groverMu]
    have hsq : Real.sqrt ((2 : ℝ) ^ (2 : ℕ)) = 2 := by
      rw [show (2 : ℝ) ^ (2 : ℕ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have harc : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rw [hsq, Real.arccos_neg, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, harc]
    ring
  rw [hmu]
  have harg : (2 * ((1 : ℕ) : ℝ) + 1) * (4 * Real.pi / 3) / 2 = 2 * Real.pi := by norm_num; ring
  rw [harg, Real.cos_two_pi, one_pow]

end Papers.arxiv_2104_01043
