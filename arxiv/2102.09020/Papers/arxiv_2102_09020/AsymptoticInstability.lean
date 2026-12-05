module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lyons, J. J. P. Veerman, "Linear Nearest
   Neighbor Flocks with All Distinct Agents", arXiv:2102.09020,
   https://arxiv.org/abs/2102.09020, DOI: https://doi.org/10.1140/epjb/s10051-021-00163-2.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09020.ZeroAccelReduction

import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Necessary Condition for Stability and Asymptotic Rouché Instability

Formalization of Theorem 2.7 (`\label{nnsystem!thm_nec_for_stab}` / `\label{thm:general_neccond}`,
lines 546–566) of R. Lyons and J. J. P. Veerman,
*Linear Nearest Neighbor Flocks with All Distinct Agents* (`arXiv:2102.09020v1`,
`Symm-Lapl-distinct-Gs-Body.tex`), together with the standing-sign
counterexample at `g_x = 0` and small-`q` sharpness witness.

## Main declarations

- `Papers.arxiv_2102_09020.deriv_eval_charPolyPhi_zero_at_zero`
- `Papers.arxiv_2102_09020.deriv_eval_charPolyPhi_zero_at_zero_ne_without_gx`
- `Papers.arxiv_2102_09020.exists_pos_forall_lt_exists_isRoot_re_pos`
- `Papers.arxiv_2102_09020.exists_nat_forall_ge_exists_eigenvalue_re_pos`
- `Papers.arxiv_2102_09020.exists_asymp_unstable_but_flockSystemMatrix_stable_fin_three`
- `Papers.arxiv_2102_09020.no_isRoot_re_pos_of_gx_zero`

## Source correspondence

Corresponds to `Symm-Lapl-distinct-Gs-Body.tex`
(`arXiv:2102.09020v1`, lines 546–566):
- `\label{nnsystem!thm_nec_for_stab}` / `\label{thm:general_neccond}` (lines 546–566):
  `Papers.arxiv_2102_09020.deriv_eval_charPolyPhi_zero_at_zero`,
  `Papers.arxiv_2102_09020.deriv_eval_charPolyPhi_zero_at_zero_ne_without_gx`,
  `Papers.arxiv_2102_09020.exists_pos_forall_lt_exists_isRoot_re_pos`,
  `Papers.arxiv_2102_09020.exists_nat_forall_ge_exists_eigenvalue_re_pos`,
  `Papers.arxiv_2102_09020.exists_asymp_unstable_but_flockSystemMatrix_stable_fin_three`,
  `Papers.arxiv_2102_09020.no_isRoot_re_pos_of_gx_zero`.

## Formalization Notes

- `Symm-Lapl-distinct-Gs-Body.tex:546–566` (`arXiv:2102.09020v1`): the displayed derivative of
  the constant term at `φ = 0`
  omits `\prod_\alpha g_x^{(\alpha)}` (`deriv_eval_charPolyPhi_zero_at_zero_ne_without_gx`,
  with a stray `(ν)` printed on `\rho_{x,1}^{(1)}` at line 561). Under the Section 2 sign
  convention `g_x, g_v ≥ 0` (line 179), allowing `g_x = 0` permits stability even when
  `\prod \rho_{x,1}^{(i)} - \prod \rho_{x,-1}^{(i)} ≠ 0` (`no_isRoot_re_pos_of_gx_zero`).
  Adding `∏ α, g_x^{(α)} ≠ 0` yields asymptotic instability for sufficiently small `φ > 0` /
  large `q ≥ q₀`, whereas small `q` can remain stable
  (`exists_asymp_unstable_but_flockSystemMatrix_stable_fin_three`).
-/

@[expose] public section

open Matrix Polynomial
namespace Papers.arxiv_2102_09020

private lemma fin_val_add_one {n : ℕ} [NeZero n] (a : Fin n) :
    ((a + 1 : Fin n) : ℕ) = if (a : ℕ) + 1 < n then (a : ℕ) + 1 else 0 := by
  have hn := NeZero.pos n; have ha := a.isLt; rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rw [Fin.val_add, show ((1 : Fin n) : ℕ) = 1 from by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)]
    split_ifs with h <;> [exact Nat.mod_eq_of_lt h;
      rw [show (a : ℕ) + 1 = n by omega, Nat.mod_self]]

private lemma fin_add_one_val_of_lt {n : ℕ} [NeZero n] {a : Fin n} (h : (a : ℕ) + 1 < n) :
    ((a + 1 : Fin n) : ℕ) = (a : ℕ) + 1 := by rw [fin_val_add_one]; simp [h]

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : a ≠ a + 1 :=
  fun h ↦ by have := congrArg Fin.val h; rw [fin_val_add_one] at this; split_ifs at this <;> omega

private lemma fin_last_add_one {n : ℕ} [NeZero n] :
    (⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ + 1 : Fin n) = 0 := by
  have := NeZero.pos n; rw [Fin.ext_iff, fin_val_add_one]; simp [show ¬(n - 1 + 1 < n) by omega]

private lemma fin_add_one_ne_add_two {p : ℕ} [NeZero p] (hp : 3 ≤ p) (α : Fin p) :
    α ≠ α + 1 + 1 := fun h ↦ by
  have h1 := congrArg Fin.val h; rw [fin_val_add_one] at h1; by_cases ha : (α : ℕ) + 1 < p
  · rw [fin_add_one_val_of_lt ha] at h1; split_ifs at h1 <;> omega
  · have : (α : ℕ) + 1 = p := by have := α.isLt; omega
    have h0 : ((α + 1 : Fin p) : ℕ) = 0 := by rw [fin_val_add_one]; simp [ha]
    rw [h0] at h1; split_ifs at h1 <;> omega

private lemma fin_last_ne_one {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    (⟨p - 1, by omega⟩ : Fin p) ≠ 1 := by
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < p)]; omega

private lemma twistedShift_apply_eq {n : ℕ} [NeZero n] {R : Type*} [Zero R] [One R]
    (ε : R) (i j : Fin n) :
    Matrix.twistedShift n ε i j = if i = j + 1 then (if (i : ℕ) = 0 then ε else 1) else 0 := by
  have hn := NeZero.pos n; have hi := i.isLt; have hj := j.isLt
  have heq : i = j + 1 ↔ ((i : ℕ) = (j : ℕ) + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = n)) := by
    rw [Fin.ext_iff, fin_val_add_one]; split_ifs <;> constructor <;> intro <;> omega
  rw [Matrix.twistedShift_apply]; by_cases hij : i = j + 1
  · simp only [eq_true hij, ↓reduceIte]; rcases heq.mp hij with h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, h2, hn.ne'.symm]
  · have hnot := not_or.mp (mt heq.mpr hij); simp only [eq_false hij, ↓reduceIte, hnot.1]
    split_ifs with h <;> [exact absurd h.2 (fun h2 ↦ hnot.2 ⟨h.1, h2⟩); rfl]


/-! ### 6. Theorem 2.7: Necessary Condition for Stability and Rouché Instability -/

section Thm27

/-- First derivative of the constant term `φ ↦ (charPolyPhi ... φ).eval 0` at `φ = 0`,
including the `∏ α, g_x^{(α)}` weight factor. -/
theorem deriv_eval_charPolyPhi_zero_at_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) :
    deriv (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval 0) 0 =
      (-1 : ℂ) ^ (p + 1) * Complex.I * (∏ α : Fin p, (gx α : ℂ)) *
        ((∏ α : Fin p, (ρxPos α : ℂ)) - ∏ α : Fin p, (ρxNeg α : ℂ)) := by
  rw [← iteratedDeriv_one,
    iteratedDeriv_eval_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg le_rfl 0]
  simp only [pow_one, eval_psiPos, eval_psiNeg, mul_zero, zero_add, Complex.ofReal_mul,
    Finset.prod_mul_distrib]; ring

/-- Counterexample witness showing that omitting `∏ α, g_x^{(α)}` from the `φ = 0` derivative of
the constant term fails even for `p = 1` under row-sum zero couplings (`g_x = ![2]`,
`ρ_{x,1} = ![-1/4]`, `ρ_{x,-1} = ![-3/4]`): the true derivative is `i` while the unweighted
expression is `(1/2) * i`. -/
theorem deriv_eval_charPolyPhi_zero_at_zero_ne_without_gx :
    let gx : Fin 1 → ℝ := ![2]; let gv : Fin 1 → ℝ := ![1]
    let ρxPos : Fin 1 → ℝ := ![(-1 / 4)]; let ρxNeg : Fin 1 → ℝ := ![(-3 / 4)]
    let ρvPos : Fin 1 → ℝ := ![(-1 / 2)]; let ρvNeg : Fin 1 → ℝ := ![(-1 / 2)]
    (∀ α, ρxNeg α + 1 + ρxPos α = 0) ∧ (∀ α, ρvNeg α + 1 + ρvPos α = 0) ∧
      deriv (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval 0) 0 = Complex.I ∧
      (-1 : ℂ) ^ (1 + 1) * Complex.I *
          ((∏ α : Fin 1, (ρxPos α : ℂ)) - ∏ α : Fin 1, (ρxNeg α : ℂ)) =
        (1 / 2 : ℂ) * Complex.I ∧
      deriv (fun φ : ℝ ↦ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval 0) 0 ≠
        (-1 : ℂ) ^ (1 + 1) * Complex.I *
          ((∏ α : Fin 1, (ρxPos α : ℂ)) - ∏ α : Fin 1, (ρxNeg α : ℂ)) := by
  intro gx gv ρxPos ρxNeg ρvPos ρvNeg
  have hx : ∀ α : Fin 1, ρxNeg α + 1 + ρxPos α = 0 := fun α ↦ by
    fin_cases α; simp [ρxNeg, ρxPos]; norm_num
  have hv : ∀ α : Fin 1, ρvNeg α + 1 + ρvPos α = 0 := fun α ↦ by
    fin_cases α; simp [ρvNeg, ρvPos]; norm_num
  have hderiv : deriv (fun φ : ℝ ↦
      (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval 0) 0 = Complex.I := by
    rw [deriv_eval_charPolyPhi_zero_at_zero]; simp [gx, ρxPos, ρxNeg]; ring
  have hbad : (-1 : ℂ) ^ (1 + 1) * Complex.I *
      ((∏ α : Fin 1, (ρxPos α : ℂ)) - ∏ α : Fin 1, (ρxNeg α : ℂ)) = (1 / 2 : ℂ) * Complex.I := by
    simp [ρxPos, ρxNeg]; ring
  refine ⟨hx, hv, hderiv, hbad, ?_⟩
  rw [hderiv, hbad]; intro h; have him := congrArg Complex.im h; simp at him

private lemma charPolyPhi_zero_coeff_im_eq_zero {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (n : ℕ) :
    ((charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).coeff n).im = 0 := by
  let f : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom Complex.ofRealHom
  let Mreal : Matrix (Fin p) (Fin p) ℝ[X] :=
    diagonal (fun α ↦ Polynomial.X ^ 2 + C (gv α) * Polynomial.X + C (gx α)) +
      diagonal (fun α ↦ C (gv α * ρvPos α) * Polynomial.X + C (gx α * ρxPos α)) *
        (Matrix.twistedShift p (1 : ℝ[X]))ᵀ +
      diagonal (fun α ↦ C (gv α * ρvNeg α) * Polynomial.X + C (gx α * ρxNeg α)) *
        Matrix.twistedShift p (1 : ℝ[X])
  have hM : reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg 0 = Mreal.map f := by
    ext α β : 1; rw [reducedPencilPoly_apply_eq]
    simp only [Mreal, Matrix.map_apply, Matrix.add_apply, diagonal_apply, diagonal_mul,
      Matrix.transpose_apply, twistedShift_apply_eq, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, f, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, psiZero_def, psiPos_def,
      psiNeg_def]
    split_ifs <;> simp [Polynomial.map_one, add_assoc]
  have hdet : charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0 = (Mreal.det).map Complex.ofRealHom := by
    rw [charPolyPhi_def, hM]; simpa [f] using (f.map_det Mreal).symm
  rw [hdet, Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_im]

private lemma norm_one_sub_exp_mul_I_le (t : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ≤ |t| := by
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hhalf := Real.sin_sq_eq_half_sub (t / 2); rw [show 2 * (t / 2) = t by ring] at hhalf
    have hid : (1 - Real.cos t) * (1 - Real.cos t) + (-Real.sin t) * (-Real.sin t) =
        4 * Real.sin (t / 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    rw [hid, sq_abs]; linarith [Real.sin_sq_le_sq (x := t / 2)]
  exact le_of_sq_le_sq hsq (abs_nonneg t)

private lemma norm_eval_le_sum_norm_coeff (H : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖H.eval z‖ ≤ ∑ k ∈ Finset.range (H.natDegree + 1), ‖H.coeff k‖ := by
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private lemma exists_root_pow_re_ge {d : ℕ} (hd : 2 ≤ d) {w : ℂ} (hw : w ≠ 0)
    (hre : d = 2 → -(1 / 2 : ℝ) * ‖w‖ ≤ w.re) :
    ∃ ν : ℂ, ν ^ d = w ∧ ‖ν‖ = ‖w‖ ^ (d : ℝ)⁻¹ ∧ (1 / 2 : ℝ) * ‖ν‖ ≤ ν.re := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); let r : ℝ := ‖w‖ ^ (d : ℝ)⁻¹
  have hrpos : 0 < r := Real.rpow_pos_of_pos hwn _; let θ : ℝ := w.arg / d
  let ν : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hpow : ν ^ d = w := by
    dsimp only [ν]; rw [mul_pow, ← Complex.ofReal_pow, show r ^ d = ‖w‖ from
      Real.rpow_inv_natCast_pow hwn.le (by omega), ← Complex.exp_nat_mul]
    have harg : (d : ℂ) * (Complex.I * (θ : ℂ)) = (w.arg : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast
      rw [mul_comm Complex.I _, ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hd0)]
    rw [harg, Complex.norm_mul_exp_arg_mul_I]
  have hnorm : ‖ν‖ = r := by
    dsimp only [ν]; rw [norm_mul, Complex.norm_of_nonneg hrpos.le, mul_comm Complex.I _,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hθ_abs : |θ| ≤ Real.pi / 3 := by
    by_cases hd2 : d = 2
    · subst hd2
      have hcos_ge : Real.cos (2 * Real.pi / 3) ≤ Real.cos |w.arg| := by
        rw [Real.cos_abs, Complex.cos_arg hw, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three, le_div_iff₀ hwn]
        linarith [hre rfl]
      have harg_le : |w.arg| ≤ 2 * Real.pi / 3 := by
        by_contra hlt; push Not at hlt
        have hlt_cos := Real.strictAntiOn_cos
          (Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩ :
            2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi)
          (Set.mem_Icc.mpr ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩) hlt; linarith
      dsimp only [θ]; rw [abs_div, Nat.cast_ofNat, abs_two]; linarith
    · have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
      dsimp only [θ]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d)]
      exact (div_le_div_of_nonneg_right (Complex.abs_arg_le_pi w) (by positivity)).trans
        (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hd3)
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      (Set.mem_Icc.mpr ⟨abs_nonneg θ, hθ_abs.trans (by linarith [Real.pi_pos])⟩)
      (Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩) hθ_abs
  have hre_ge : (1 / 2 : ℝ) * ‖ν‖ ≤ ν.re := by
    rw [hnorm]; dsimp only [ν]
    rw [Complex.re_ofReal_mul, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]; nlinarith
  exact ⟨ν, hpow, hnorm, hre_ge⟩

private lemma norm_pow_sub_pow_ge {d : ℕ} (hd : 2 ≤ d) (ν z : ℂ)
    (hz : ‖z - ν‖ = (1 / (4 * 2 ^ d : ℝ)) * ‖ν‖) :
    (1 / (4 * 2 ^ d : ℝ)) * ‖ν‖ ^ d ≤ ‖z ^ d - ν ^ d‖ := by
  let h : ℂ := z - ν; let ε : ℝ := 1 / (4 * 2 ^ d : ℝ); have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d)]
  have hexp : z ^ d - ν ^ d = (d : ℂ) * ν ^ (d - 1) * h +
      ∑ j ∈ Finset.Ico 2 (d + 1), h ^ j * ν ^ (d - j) * (d.choose j) := by
    rw [show z = ν + h by simp [h], add_comm ν h, add_pow]
    have h01 : (Finset.range (d + 1)) = insert 0 (insert 1 (Finset.Ico 2 (d + 1))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
      pow_one, Nat.choose_one_right]; ring
  have hrem_le : ‖∑ j ∈ Finset.Ico 2 (d + 1), h ^ j * ν ^ (d - j) * (d.choose j)‖ ≤
      (1 / 4 : ℝ) * ε * ‖ν‖ ^ d := by
    have hterm : ∀ j ∈ Finset.Ico 2 (d + 1),
        ‖h ^ j * ν ^ (d - j) * (d.choose j : ℂ)‖ ≤ (d.choose j : ℝ) * ε ^ 2 * ‖ν‖ ^ d := by
      intro j hj; have hj2 := (Finset.mem_Ico.mp hj).1
      have hjd := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, hz, mul_pow, mul_assoc,
        mul_assoc]
      calc ε ^ j * (‖ν‖ ^ j * (‖ν‖ ^ (d - j) * (d.choose j : ℝ)))
        _ = (d.choose j : ℝ) * ε ^ j * ‖ν‖ ^ (j + (d - j)) := by rw [pow_add]; ring
        _ = (d.choose j : ℝ) * ε ^ j * ‖ν‖ ^ d := by rw [Nat.add_sub_cancel' hjd]
        _ ≤ (d.choose j : ℝ) * ε ^ 2 * ‖ν‖ ^ d := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hε1 hj2) (by positivity))
            (by positivity)
    have hsum_le : (∑ j ∈ Finset.Ico 2 (d + 1), (d.choose j : ℝ)) ≤ 2 ^ d := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        fun _ _ _ ↦ Nat.zero_le _).trans_eq (Nat.sum_range_choose d)
    calc ‖∑ j ∈ Finset.Ico 2 (d + 1), h ^ j * ν ^ (d - j) * (d.choose j : ℂ)‖
      _ ≤ ∑ j ∈ Finset.Ico 2 (d + 1), ‖h ^ j * ν ^ (d - j) * (d.choose j : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico 2 (d + 1), (d.choose j : ℝ) * ε ^ 2 * ‖ν‖ ^ d := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.Ico 2 (d + 1), (d.choose j : ℝ)) * ε ^ 2 * ‖ν‖ ^ d := by
        rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ (2 ^ d : ℝ) * ε ^ 2 * ‖ν‖ ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le (by positivity))
          (by positivity)
      _ = (1 / 4 : ℝ) * ε * ‖ν‖ ^ d := by
        dsimp only [ε]; have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
        field_simp [h2ne]
  have hmain : ‖(d : ℂ) * ν ^ (d - 1) * h‖ = (d : ℝ) * ε * ‖ν‖ ^ d := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hz]
    calc (d : ℝ) * ‖ν‖ ^ (d - 1) * (ε * ‖ν‖) = (d : ℝ) * ε * (‖ν‖ ^ (d - 1) * ‖ν‖) := by ring
      _ = (d : ℝ) * ε * ‖ν‖ ^ d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hrev := norm_sub_norm_le ((d : ℂ) * ν ^ (d - 1) * h)
    (-(∑ j ∈ Finset.Ico 2 (d + 1), h ^ j * ν ^ (d - j) * (d.choose j : ℂ)))
  rw [sub_neg_eq_add, norm_neg, ← hexp] at hrev
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hnn : 0 ≤ ε * ‖ν‖ ^ d := mul_nonneg hε0 (pow_nonneg (norm_nonneg _) _)
  linarith [show ((d : ℝ) - 1 / 4) * (ε * ‖ν‖ ^ d) ≥ 1 * (ε * ‖ν‖ ^ d) by nlinarith]

private lemma factor_eval_zero (F : ℂ[X]) : ∃ F₁ : ℂ[X], F = C (F.eval 0) + Polynomial.X * F₁ := by
  obtain ⟨F₁, hF₁⟩ : Polynomial.X ∣ F - C (F.eval 0) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  exact ⟨F₁, eq_add_of_sub_eq' hF₁⟩

private lemma norm_exp_term_le (F₁ : ℂ[X]) (MF Cw : ℝ) {d : ℕ} {φ : ℝ} {z : ℂ} (s : ℝ)
    (hs : |s| = 1) (hφ : 0 < φ) (hz_le1 : ‖z‖ ≤ 1)
    (hMF : MF = ∑ k ∈ Finset.range (F₁.natDegree + 1), ‖F₁.coeff k‖)
    (hz_ub : ‖z‖ ≤ 2 * Cw ^ (d : ℝ)⁻¹ * φ ^ (d : ℝ)⁻¹) (hCw : 0 ≤ Cw) :
    ‖(1 - Complex.exp (Complex.I * ((s * φ : ℝ) : ℂ))) * (z * F₁.eval z)‖ ≤
      MF * (2 * Cw ^ (d : ℝ)⁻¹) * φ * φ ^ (d : ℝ)⁻¹ := by
  have hce : ‖1 - Complex.exp (Complex.I * ((s * φ : ℝ) : ℂ))‖ ≤ φ :=
    (norm_one_sub_exp_mul_I_le (s * φ)).trans_eq (by rw [abs_mul, hs, one_mul, abs_of_pos hφ])
  have hfe : ‖F₁.eval z‖ ≤ MF := hMF ▸ norm_eval_le_sum_norm_coeff F₁ hz_le1
  rw [norm_mul, norm_mul]
  exact (mul_le_mul hce (mul_le_mul hz_ub hfe (norm_nonneg _) (by positivity))
    (by positivity) hφ.le).trans_eq (by ring)

private lemma exists_isRoot_re_pos_of_decomp (p : ℕ) (P₀ : ℂ[X]) (Pφ : ℝ → ℂ[X])
    (a : ℂ) (ha_ne : a ≠ 0) (ha_im : a.im = 0) (d : ℕ) (hd : 2 ≤ d)
    (Q₁ A₁ B₁ : ℂ[X]) (aR bR : ℝ) (hneq : aR - bR ≠ 0)
    (hP₀ : P₀ = C a * Polynomial.X ^ d + Polynomial.X ^ (d + 1) * Q₁)
    (hPφ : ∀ φ : ℝ, Pφ φ = P₀ + (-1 : ℂ[X]) ^ p *
      (C (1 - Complex.exp (Complex.I * φ)) * (C (aR : ℂ) + Polynomial.X * A₁) +
        C (1 - Complex.exp (-Complex.I * φ)) * (C (bR : ℂ) + Polynomial.X * B₁))) :
    ∃ φ₀ > 0, ∀ φ ∈ Set.Ioo 0 φ₀, ∃ ν : ℂ, 0 < ν.re ∧ (Pφ φ).IsRoot ν := by
  let cR := (-1 : ℝ) ^ (p + 1) * (aR - bR); let sR := (-1 : ℝ) ^ p * (aR + bR)
  have hcR_ne : cR ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hneq
  have hcR_pos : 0 < |cR| := abs_pos.mpr hcR_ne
  have hab_pos : 0 < |aR| + |bR| := by
    by_contra hle; push Not at hle
    have h0 := abs_nonpos_iff.mp (by linarith [abs_nonneg bR] : |aR| ≤ 0)
    have h1 := abs_nonpos_iff.mp (by linarith [abs_nonneg aR] : |bR| ≤ 0)
    rw [h0, h1, sub_self] at hneq; exact hneq rfl
  let ε : ℝ := 1 / (4 * 2 ^ d : ℝ); have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d)]
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  let Cw : ℝ := (|aR| + |bR|) / ‖a‖; have hCw_pos : 0 < Cw := div_pos hab_pos ha_norm_pos
  let MQ := ∑ k ∈ Finset.range (Q₁.natDegree + 1), ‖Q₁.coeff k‖
  let MA := ∑ k ∈ Finset.range (A₁.natDegree + 1), ‖A₁.coeff k‖
  let MB := ∑ k ∈ Finset.range (B₁.natDegree + 1), ‖B₁.coeff k‖
  let K : ℝ := MQ * 2 ^ d * Cw * (2 * Cw ^ (d : ℝ)⁻¹) + (MA + MB) * (2 * Cw ^ (d : ℝ)⁻¹)
  have hK_nn : 0 ≤ K := by
    have h1 : 0 ≤ MQ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ MA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h3 : 0 ≤ MB := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; positivity
  let φ₀ := min 1 (min (1 / (Cw * 2 ^ d + 1))
    (min (|cR| / (2 * (|sR| + 1))) ((ε * |cR| / (2 * (K + 1))) ^ d)))
  refine ⟨φ₀, lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (pow_pos (by positivity) d))), fun φ hφ ↦ ?_⟩
  have hφ_pos : 0 < φ := hφ.1; have hφ_lt1 : φ < 1 := lt_of_lt_of_le hφ.2 (min_le_left _ _)
  have hφ_lt_w : φ < 1 / (Cw * 2 ^ d + 1) :=
    lt_of_lt_of_le hφ.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hφ_lt_re : φ < |cR| / (2 * (|sR| + 1)) :=
    lt_of_lt_of_le hφ.2 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hφ_lt_K : φ < (ε * |cR| / (2 * (K + 1))) ^ d :=
    lt_of_lt_of_le hφ.2 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let r₀ : ℂ := (-1 : ℂ) ^ p *
    ((1 - Complex.exp (Complex.I * φ)) * (aR : ℂ) + (1 - Complex.exp (-Complex.I * φ)) * (bR : ℂ))
  have hr₀_eq : r₀ = (((1 - Real.cos φ) * sR : ℝ) : ℂ) +
      Complex.I * ((Real.sin φ * cR : ℝ) : ℂ) := by
    have h1 : Complex.exp (Complex.I * φ) = Real.cos φ + Complex.I * Real.sin φ := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have h2 : Complex.exp (-Complex.I * φ) = Real.cos φ - Complex.I * Real.sin φ := by
      rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    dsimp only [r₀, sR, cR]; rw [h1, h2]; push_cast [pow_succ]; ring
  have hr₀_re : r₀.re = (1 - Real.cos φ) * sR := by
    rw [hr₀_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
  have hr₀_im : r₀.im = Real.sin φ * cR := by
    rw [hr₀_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  have hsin_lb : φ / 2 ≤ Real.sin φ := by
    have h2pi := Real.mul_le_sin hφ_pos.le (hφ_lt1.le.trans (by linarith [Real.two_le_pi]))
    have hpi4 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    linarith [mul_le_mul_of_nonneg_right hpi4 hφ_pos.le]
  have hr₀_im_lb : (|cR| / 2) * φ ≤ |r₀.im| := by
    rw [hr₀_im, abs_mul (Real.sin φ) cR,
      abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hφ_pos.le, by linarith [Real.two_le_pi]⟩)]
    nlinarith
  have hr₀_re_ub : |r₀.re| ≤ (1 / 2 : ℝ) * |r₀.im| := by
    rw [hr₀_re, abs_mul]
    have hcos_ub : |1 - Real.cos φ| ≤ φ ^ 2 / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one φ))]
      linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]
    have hsR_le := mul_le_mul hcos_ub (by linarith : |sR| ≤ |sR| + 1) (abs_nonneg _) (by positivity)
    have hφ_re : φ * (|sR| + 1) ≤ |cR| / 2 := by
      have := (le_div_iff₀ (by positivity)).mp hφ_lt_re.le; linarith
    have hmul : (φ ^ 2 / 2) * (|sR| + 1) ≤ (1 / 2 : ℝ) * ((|cR| / 2) * φ) := by nlinarith [hφ_pos]
    linarith [hr₀_im_lb]
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_im, abs_zero] at hr₀_im_lb
    nlinarith [mul_pos (div_pos hcR_pos two_pos) hφ_pos]
  let w : ℂ := -(r₀ / a); have hw_ne : w ≠ 0 := neg_ne_zero.mpr (div_ne_zero hr₀_ne ha_ne)
  have hw_re_bound : -(1 / 2 : ℝ) * ‖w‖ ≤ w.re := by
    let ar : ℝ := a.re; have ha_coe : a = (ar : ℂ) := Complex.ext rfl ha_im
    have ha_abs : ‖a‖ = |ar| := by rw [ha_coe, Complex.norm_real, Real.norm_eq_abs]
    have hw_re : w.re = -(r₀.re / ar) := by
      dsimp only [w]; rw [Complex.neg_re, ha_coe, Complex.div_ofReal_re]
    have hw_norm : ‖w‖ = ‖r₀‖ / ‖a‖ := by dsimp only [w]; rw [norm_neg, norm_div]
    have hre_abs := hr₀_re_ub.trans
      (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm r₀) (by norm_num))
    have habs_w : |w.re| ≤ (1 / 2 : ℝ) * ‖w‖ := by
      rw [hw_re, hw_norm, abs_neg, abs_div, ← ha_abs]
      exact (div_le_div_of_nonneg_right hre_abs ha_norm_pos.le).trans_eq (by ring)
    linarith [(abs_le.mp habs_w).1]
  obtain ⟨νp, hν_pow, hν_norm, hν_re⟩ := exists_root_pow_re_ge hd hw_ne (fun _ ↦ hw_re_bound)
  let δ : ℝ := ε * ‖νp‖
  have hδ_pos : 0 < δ :=
    mul_pos hε_pos (hν_norm ▸ Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_ne) _)
  have hw_ub : ‖w‖ ≤ Cw * φ := by
    have h1 : ‖(1 - Complex.exp (Complex.I * φ)) * (aR : ℂ)‖ ≤ |aR| * φ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm _ |aR|]
      exact mul_le_mul_of_nonneg_left
        ((norm_one_sub_exp_mul_I_le φ).trans_eq (abs_of_pos hφ_pos)) (abs_nonneg _)
    have h2 : ‖(1 - Complex.exp (-Complex.I * φ)) * (bR : ℂ)‖ ≤ |bR| * φ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm _ |bR|,
        show -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left
        ((norm_one_sub_exp_mul_I_le (-φ)).trans_eq (by rw [abs_neg, abs_of_pos hφ_pos]))
        (abs_nonneg _)
    have hr₀_ub : ‖r₀‖ ≤ (|aR| + |bR|) * φ := by
      dsimp only [r₀]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      linarith [norm_add_le ((1 - Complex.exp (Complex.I * φ)) * (aR : ℂ))
        ((1 - Complex.exp (-Complex.I * φ)) * (bR : ℂ))]
    dsimp only [w, Cw]; rw [norm_neg, norm_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hr₀_ub ha_norm_pos.le
  have h2w_le1 : 2 * ‖w‖ ^ (d : ℝ)⁻¹ ≤ 1 := by
    have hCwφ : 2 ^ d * (Cw * φ) ≤ 1 := by
      have h1 : φ * (Cw * 2 ^ d + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hφ_lt_w; nlinarith
    have hpow1 : (2 * ‖w‖ ^ (d : ℝ)⁻¹) ^ d ≤ 1 := by
      rw [mul_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)]
      exact (mul_le_mul_of_nonneg_left hw_ub (by positivity)).trans hCwφ
    by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by omega : d ≠ 0)]
  let fp := C a * Polynomial.X ^ d + C r₀; let gp := Pφ φ - fp
  let f : ℂ → ℂ := fun z ↦ fp.eval z; let g : ℂ → ℂ := fun z ↦ gp.eval z
  have hsphere : ∀ z ∈ Metric.sphere νp δ, ‖g z‖ < ‖f z‖ := by
    intro z hz; have hzd : ‖z - νp‖ = ε * ‖νp‖ := by
      simpa [Metric.mem_sphere, dist_eq_norm, δ] using hz
    have hf_lb : ε * (|cR| / 2) * φ ≤ ‖f z‖ := by
      have hf_eq : f z = a * (z ^ d - νp ^ d) := by
        simp only [f, fp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, hν_pow]
        rw [show w = -(r₀ / a) from rfl, sub_neg_eq_add, mul_add, mul_div_cancel₀ _ ha_ne]
      have hw_norm_eq : ‖r₀‖ = ‖a‖ * ‖w‖ := by
        dsimp only [w]; rw [norm_neg, norm_div, mul_div_cancel₀ _ ha_norm_pos.ne']
      rw [hf_eq, norm_mul]
      calc ε * (|cR| / 2) * φ = ε * ((|cR| / 2) * φ) := by ring
        _ ≤ ε * ‖r₀‖ := mul_le_mul_of_nonneg_left
            (hr₀_im_lb.trans (Complex.abs_im_le_norm r₀)) hε_pos.le
        _ = ‖a‖ * (ε * ‖νp‖ ^ d) := by
            rw [hw_norm_eq, hν_norm, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)]; ring
        _ ≤ ‖a‖ * ‖z ^ d - νp ^ d‖ :=
            mul_le_mul_of_nonneg_left (norm_pow_sub_pow_ge hd νp z hzd) ha_norm_pos.le
    have hz_ub1 : ‖z‖ ≤ 2 * ‖w‖ ^ (d : ℝ)⁻¹ := by
      have htri : ‖z‖ ≤ ‖νp‖ + ‖z - νp‖ := by simpa [sub_add_cancel] using norm_add_le νp (z - νp)
      calc ‖z‖ ≤ ‖νp‖ + ε * ‖νp‖ := hzd ▸ htri
        _ ≤ 2 * ‖νp‖ := by nlinarith [norm_nonneg νp]
        _ = 2 * ‖w‖ ^ (d : ℝ)⁻¹ := by rw [hν_norm]
    have hz_le1 : ‖z‖ ≤ 1 := hz_ub1.trans h2w_le1
    have hz_ub2 : ‖z‖ ≤ 2 * Cw ^ (d : ℝ)⁻¹ * φ ^ (d : ℝ)⁻¹ := by
      have hpow_le := Real.rpow_le_rpow (norm_nonneg _) hw_ub (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
      rw [Real.mul_rpow hCw_pos.le hφ_pos.le] at hpow_le; linarith
    have hzd_ub : ‖z‖ ^ d ≤ 2 ^ d * Cw * φ := by
      calc ‖z‖ ^ d ≤ (2 * ‖w‖ ^ (d : ℝ)⁻¹) ^ d := pow_le_pow_left₀ (norm_nonneg _) hz_ub1 d
        _ = 2 ^ d * ‖w‖ := by rw [mul_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)]
        _ ≤ 2 ^ d * (Cw * φ) := mul_le_mul_of_nonneg_left hw_ub (pow_nonneg (by norm_num) d)
        _ = 2 ^ d * Cw * φ := by ring
    have hg_eq : g z = z ^ (d + 1) * Q₁.eval z + (-1 : ℂ) ^ p *
        ((1 - Complex.exp (Complex.I * φ)) * (z * A₁.eval z) +
          (1 - Complex.exp (-Complex.I * φ)) * (z * B₁.eval z)) := by
      simp only [g, gp, fp, Polynomial.eval_sub, hPφ, hP₀, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_neg, Polynomial.eval_one, r₀]; ring
    have hQ₁_ub : ‖z ^ (d + 1) * Q₁.eval z‖ ≤
        (MQ * 2 ^ d * Cw * (2 * Cw ^ (d : ℝ)⁻¹)) * φ * φ ^ (d : ℝ)⁻¹ := by
      rw [norm_mul, norm_pow, pow_succ]
      calc ‖z‖ ^ d * ‖z‖ * ‖Q₁.eval z‖
        _ ≤ (2 ^ d * Cw * φ) * (2 * Cw ^ (d : ℝ)⁻¹ * φ ^ (d : ℝ)⁻¹) * MQ :=
          mul_le_mul (mul_le_mul hzd_ub hz_ub2 (norm_nonneg _) (by positivity))
            (norm_eval_le_sum_norm_coeff Q₁ hz_le1) (norm_nonneg _) (by positivity)
        _ = (MQ * 2 ^ d * Cw * (2 * Cw ^ (d : ℝ)⁻¹)) * φ * φ ^ (d : ℝ)⁻¹ := by ring
    have hAB_ub : ‖(-1 : ℂ) ^ p * ((1 - Complex.exp (Complex.I * φ)) * (z * A₁.eval z) +
          (1 - Complex.exp (-Complex.I * φ)) * (z * B₁.eval z))‖ ≤
        ((MA + MB) * (2 * Cw ^ (d : ℝ)⁻¹)) * φ * φ ^ (d : ℝ)⁻¹ := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have ha1 := norm_exp_term_le A₁ MA Cw 1 (by norm_num) hφ_pos hz_le1 rfl hz_ub2 hCw_pos.le
      have hb1 := norm_exp_term_le B₁ MB Cw (-1) (by norm_num) hφ_pos hz_le1 rfl hz_ub2 hCw_pos.le
      rw [one_mul] at ha1; rw [neg_one_mul, Complex.ofReal_neg, mul_neg, ← neg_mul] at hb1
      exact (norm_add_le _ _).trans ((add_le_add ha1 hb1).trans_eq (by ring))
    have hg_ub : ‖g z‖ ≤ K * φ * φ ^ (d : ℝ)⁻¹ := hg_eq ▸ (norm_add_le _ _).trans
      ((add_le_add hQ₁_ub hAB_ub).trans_eq (by dsimp only [K]; ring))
    have hφ_rpow : φ ^ (d : ℝ)⁻¹ < ε * |cR| / (2 * (K + 1)) := by
      have h1 := Real.rpow_lt_rpow hφ_pos.le hφ_lt_K (by positivity : (0 : ℝ) < (d : ℝ)⁻¹)
      rwa [← Real.rpow_natCast (ε * |cR| / (2 * (K + 1))) d, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h1
    have hK_lt : K * φ ^ (d : ℝ)⁻¹ < ε * (|cR| / 2) := by
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1))).mp
        (by simpa [mul_comm] using hφ_rpow)
      have hK1 := mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hφ_pos (d : ℝ)⁻¹)
      linarith
    calc ‖g z‖ ≤ K * φ ^ (d : ℝ)⁻¹ * φ := hg_ub.trans_eq (mul_right_comm K φ _)
      _ < ε * (|cR| / 2) * φ := mul_lt_mul_of_pos_right hK_lt hφ_pos
      _ ≤ ‖f z‖ := hf_lb
  have hf_zero : ∃ z ∈ Metric.ball νp δ, f z = 0 := by
    refine ⟨νp, Metric.mem_ball_self hδ_pos, ?_⟩
    simp only [f, fp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hν_pow]
    rw [show w = -(r₀ / a) from rfl, mul_neg, mul_div_cancel₀ _ ha_ne, neg_add_cancel]
  obtain ⟨ν, hν_ball, hν_sum⟩ := (TauCeti.rouche_add_exists_eq_zero_iff
    ((AnalyticOnNhd.eval_polynomial fp).mono (Set.subset_univ _))
    ((AnalyticOnNhd.eval_polynomial gp).mono (Set.subset_univ _)) hsphere).mp hf_zero
  have hν_re_pos : 0 < ν.re := by
    have hdist : ‖νp - ν‖ < δ := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hν_ball
    have hre_diff : νp.re - ν.re < δ :=
      lt_of_le_of_lt ((Complex.sub_re νp ν) ▸ le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
        hdist
    linarith [mul_le_mul_of_nonneg_right hε_le (norm_nonneg νp)]
  exact ⟨ν, hν_re_pos, by rw [Polynomial.IsRoot.def]; simpa [f, g, gp] using hν_sum⟩

/-- Asymptotic Rouché instability: under row-sum zero couplings, nonzero position-weight product
`∏ α, g_x^{(α)} ≠ 0`, and `∏ ρ_{x,1}^{(α)} - ∏ ρ_{x,-1}^{(α)} ≠ 0`, for all sufficiently small
`φ > 0`, `charPolyPhi ... φ` has a complex root `ν` with `0 < ν.re`. -/
theorem exists_pos_forall_lt_exists_isRoot_re_pos {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0)
    (hgx : (∏ α : Fin p, gx α) ≠ 0)
    (hneq : (∏ α : Fin p, ρxPos α) - ∏ α : Fin p, ρxNeg α ≠ 0) :
    ∃ φ₀ > 0, ∀ φ ∈ Set.Ioo 0 φ₀,
      ∃ ν : ℂ, 0 < ν.re ∧ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).IsRoot ν := by
  let P₀ := charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0
  have hP₀_ne : P₀ ≠ 0 := (monic_charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0).ne_zero
  let d := P₀.rootMultiplicity 0
  have hd : 2 ≤ d := by
    rw [Polynomial.le_rootMultiplicity_iff hP₀_ne, map_zero, sub_zero]
    exact X_sq_dvd_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv
  obtain ⟨Q, hP₀_eq, hQ_ndvd⟩ := P₀.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP₀_ne 0
  have hP₀_eq' : P₀ = Polynomial.X ^ d * Q := by simpa [d] using hP₀_eq
  let a := Q.eval 0; have ha_ne : a ≠ 0 := fun h0 ↦ hQ_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have ha_im : a.im = 0 := by
    have hcoeff : P₀.coeff d = a := by
      rw [hP₀_eq', Polynomial.coeff_X_pow_mul', ite_eq_left_iff.2 fun h ↦ absurd le_rfl h,
        tsub_self, Polynomial.coeff_zero_eq_eval_zero]
    exact hcoeff ▸ charPolyPhi_zero_coeff_im_eq_zero gx gv ρxPos ρxNeg ρvPos ρvNeg d
  obtain ⟨Q₁, hQ_decomp⟩ := factor_eval_zero Q
  have hP₀_decomp : P₀ = C a * Polynomial.X ^ d + Polynomial.X ^ (d + 1) * Q₁ := by
    rw [hP₀_eq', hQ_decomp]; ring
  let A := ∏ α : Fin p, psiPos gx gv ρxPos ρvPos α
  let B := ∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α
  let aR := ∏ α : Fin p, gx α * ρxPos α; let bR := ∏ α : Fin p, gx α * ρxNeg α
  obtain ⟨A₁, hA_decomp⟩ := factor_eval_zero A; obtain ⟨B₁, hB_decomp⟩ := factor_eval_zero B
  rw [show A.eval 0 = (aR : ℂ) by simp [A, aR, Polynomial.eval_prod, eval_psiPos]] at hA_decomp
  rw [show B.eval 0 = (bR : ℂ) by simp [B, bR, Polynomial.eval_prod, eval_psiNeg]] at hB_decomp
  have hneqR : aR - bR ≠ 0 := by
    have hsub : aR - bR = (∏ α : Fin p, gx α) *
        ((∏ α : Fin p, ρxPos α) - ∏ α : Fin p, ρxNeg α) := by
      simp only [aR, bR, Finset.prod_mul_distrib]; ring
    exact hsub ▸ mul_ne_zero hgx hneq
  refine exists_isRoot_re_pos_of_decomp p P₀ (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg)
    a ha_ne ha_im d hd Q₁ A₁ B₁ aR bR hneqR hP₀_decomp fun φ ↦ ?_
  rw [charPolyPhi_eq_zero_add, charPolyDependence_def, ← hA_decomp, ← hB_decomp]

/-- Lattice system instability corollary: under row-sum zero couplings, `∏ α, g_x^{(α)} ≠ 0`, and
`∏ ρ_{x,1}^{(α)} - ∏ ρ_{x,-1}^{(α)} ≠ 0`, for every sufficiently large lattice repetition count
`q ≥ q₀`, `flockSystemMatrix q` has a complex eigenvalue with strictly positive real part. -/
theorem exists_nat_forall_ge_exists_eigenvalue_re_pos {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0)
    (hgx : (∏ α : Fin p, gx α) ≠ 0)
    (hneq : (∏ α : Fin p, ρxPos α) - ∏ α : Fin p, ρxNeg α ≠ 0) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
      ∃ ν : ℂ, 0 < ν.re ∧
        Polynomial.aeval ν (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).charpoly = 0 := by
  obtain ⟨φ₀, hφ₀, hroot⟩ :=
    exists_pos_forall_lt_exists_isRoot_re_pos gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv hgx hneq
  let q₀ := max 2 (Nat.floor (2 * Real.pi / φ₀) + 1)
  refine ⟨q₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun q _ hq ↦ ?_⟩
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hq_gt : 2 * Real.pi / φ₀ < (q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (2 * Real.pi / φ₀)
    have hle : (Nat.floor (2 * Real.pi / φ₀) + 1 : ℝ) ≤ q := by
      exact_mod_cast (le_max_right _ _).trans hq
    linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let m : Fin q := 1
  have hm_val : (m : ℕ) = 1 := by dsimp only [m]; rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hφ_mem : 2 * Real.pi * (m : ℕ) / q ∈ Set.Ioo 0 φ₀ := by
    rw [hm_val, Nat.cast_one, mul_one]; exact ⟨div_pos (by positivity) hq_pos,
      (div_lt_iff₀ hq_pos).mpr (by nlinarith [(div_lt_iff₀ hφ₀).mp hq_gt])⟩
  obtain ⟨ν, hre, hν_root⟩ := hroot (2 * Real.pi * (m : ℕ) / q) hφ_mem
  exact ⟨ν, hre, (isRoot_charpoly_flockSystemMatrix_iff gx gv ρxPos ρxNeg ρvPos ρvNeg q ν).mpr
    ⟨m, hν_root⟩⟩

private lemma exp_I_mul_two_pi_div_three (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Complex.exp (Complex.I * ((2 * Real.pi / 3 * s : ℝ) : ℂ)) =
      -(1 / 2 : ℂ) + Complex.I * (((s * Real.sqrt 3 / 2 : ℝ) : ℂ)) := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hs with rfl | rfl <;> [rw [mul_one, hcos, hsin];
    rw [mul_neg_one, Real.cos_neg, Real.sin_neg, hcos, hsin]] <;> push_cast <;> ring

/-- Small-`q` sharpness witness: for `p = 1`, `q = 3`, `g_x = ![1]`, `g_v = ![10]`,
`ρ_{x,1} = ![-1/4]`, `ρ_{x,-1} = ![-3/4]`, `ρ_{v,1} = ρ_{v,-1} = ![-1/2]`, all asymptotic
instability hypotheses hold (`∏ ρ_{x,1} - ∏ ρ_{x,-1} = 1/2 ≠ 0`), yet every eigenvalue `ν` of
`flockSystemMatrix 3` satisfies `ν.re ≤ 0` and `(ν ≠ 0 → ν.re < 0)`. -/
theorem exists_asymp_unstable_but_flockSystemMatrix_stable_fin_three :
    ∃ (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin 1 → ℝ),
      (∀ α, ρxNeg α + 1 + ρxPos α = 0) ∧ (∀ α, ρvNeg α + 1 + ρvPos α = 0) ∧
      (∀ α, 0 < gx α) ∧ ((∏ α : Fin 1, ρxPos α) - ∏ α : Fin 1, ρxNeg α ≠ 0) ∧
      ∀ ν : ℂ, Polynomial.aeval ν (flockSystemMatrix 3 gx gv ρxPos ρxNeg ρvPos ρvNeg).charpoly = 0 →
        ν.re ≤ 0 ∧ (ν ≠ 0 → ν.re < 0) := by
  let gx : Fin 1 → ℝ := ![1]; let gv : Fin 1 → ℝ := ![10]
  let ρxPos : Fin 1 → ℝ := ![(-1 / 4)]; let ρxNeg : Fin 1 → ℝ := ![(-3 / 4)]
  let ρvPos : Fin 1 → ℝ := ![(-1 / 2)]; let ρvNeg : Fin 1 → ℝ := ![(-1 / 2)]
  have hx : ∀ α : Fin 1, ρxNeg α + 1 + ρxPos α = 0 := fun α ↦ by
    fin_cases α; simp [ρxNeg, ρxPos]; norm_num
  have hv : ∀ α : Fin 1, ρvNeg α + 1 + ρvPos α = 0 := fun α ↦ by
    fin_cases α; simp [ρvNeg, ρvPos]; norm_num
  refine ⟨gx, gv, ρxPos, ρxNeg, ρvPos, ρvNeg, hx, hv, fun α ↦ by fin_cases α; simp [gx],
    by simp [ρxPos, ρxNeg]; norm_num, fun ν hν ↦ ?_⟩
  rw [isRoot_charpoly_flockSystemMatrix_iff] at hν; obtain ⟨m, hm⟩ := hν
  rw [isRoot_charPolyPhi_iff_det_eq_zero, Matrix.det_fin_one,
    reducedPencilMatrix_fin_one_apply] at hm
  have hquad_neg : ∀ {s : ℝ}, s ^ 2 = 3 →
      ν ^ 2 + 15 * ν + (3 / 2 : ℂ) + Complex.I * ((s / 4 : ℝ) : ℂ) = 0 → ν.re < 0 := by
    intro s hs heq
    have him := congrArg Complex.im heq; have hre := congrArg Complex.re heq
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, sq] at him
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, sq] at hre
    norm_num at him hre; by_contra hnonneg; push Not at hnonneg
    have hpos : 0 < 2 * ν.re + 15 := by linarith
    have hy : ν.im = -(s / 4) / (2 * ν.re + 15) := eq_div_of_mul_eq hpos.ne' (by linarith)
    have hysq : ν.im ^ 2 ≤ 1 / 1200 := by
      rw [hy, div_pow, neg_sq, div_pow, hs]
      have hden : (225 : ℝ) ≤ (2 * ν.re + 15) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith [sq_nonneg ν.re]
  fin_cases m
  · simp only [Fin.isValue, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, mul_one, eval_psiZero, eval_psiPos, eval_psiNeg, gx, gv, ρxPos, ρxNeg,
      ρvPos, ρvNeg, Matrix.cons_val_zero] at hm
    norm_num at hm; have hν0 : ν = 0 := sq_eq_zero_iff.mp (by linear_combination hm)
    subst hν0; simp
  · have hm' : ν ^ 2 + 15 * ν + (3 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 / 4 : ℝ) : ℂ) = 0 := by
      simp only [eval_psiZero, eval_psiPos, eval_psiNeg, gx, gv, ρxPos, ρxNeg, ρvPos, ρvNeg,
        Matrix.cons_val_zero, Fin.isValue, Nat.cast_one, mul_one, Nat.cast_ofNat] at hm
      rw [show (2 * Real.pi / 3 : ℝ) = 2 * Real.pi / 3 * 1 by ring] at hm
      rw [show -Complex.I * ((2 * Real.pi / 3 * 1 : ℝ) : ℂ) = Complex.I *
        ((2 * Real.pi / 3 * (-1) : ℝ) : ℂ) by push_cast; ring, exp_I_mul_two_pi_div_three 1
        (Or.inl rfl), exp_I_mul_two_pi_div_three (-1) (Or.inr rfl)] at hm
      norm_num at hm ⊢; linear_combination hm
    have hlt := hquad_neg (Real.sq_sqrt (by norm_num)) hm'; exact ⟨hlt.le, fun _ ↦ hlt⟩
  · have hm' : ν ^ 2 + 15 * ν + (3 / 2 : ℂ) + Complex.I * (((-Real.sqrt 3) / 4 : ℝ) : ℂ) = 0 := by
      simp only [eval_psiZero, eval_psiPos, eval_psiNeg, gx, gv, ρxPos, ρxNeg, ρvPos, ρvNeg,
        Matrix.cons_val_zero, Fin.isValue, Nat.cast_ofNat] at hm
      have he1 : Complex.exp (Complex.I * ((2 * Real.pi * 2 / 3 : ℝ) : ℂ)) =
          -(1 / 2 : ℂ) + Complex.I * ((((-1) * Real.sqrt 3 / 2 : ℝ) : ℂ)) := by
        rw [show Complex.I * ((2 * Real.pi * 2 / 3 : ℝ) : ℂ) = Complex.I *
            ((2 * Real.pi / 3 * (-1) : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        exact exp_I_mul_two_pi_div_three (-1) (Or.inr rfl)
      have he2 : Complex.exp (-Complex.I * ((2 * Real.pi * 2 / 3 : ℝ) : ℂ)) =
          -(1 / 2 : ℂ) + Complex.I * (((1 * Real.sqrt 3 / 2 : ℝ) : ℂ)) := by
        rw [show -Complex.I * ((2 * Real.pi * 2 / 3 : ℝ) : ℂ) = Complex.I *
            ((2 * Real.pi / 3 * 1 : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        exact exp_I_mul_two_pi_div_three 1 (Or.inl rfl)
      rw [he1, he2] at hm; norm_num at hm ⊢; linear_combination hm
    have hlt := hquad_neg (by rw [neg_sq, Real.sq_sqrt (by norm_num)]) hm'
    exact ⟨hlt.le, fun _ ↦ hlt⟩

/-- Standing-assumption counterexample for `∏ α, g_x^{(α)} ≠ 0`: for `p = 1`, `gx = ![0]`,
`gv = ![1]`, `ρxPos = ![-1/4]`, `ρxNeg = ![-3/4]`, `ρvPos = ρvNeg = ![-1/2]`, all standing sign
and row-sum assumptions hold (`0 ≤ gx α`, `0 ≤ gv α`, `ρxNeg α + 1 + ρxPos α = 0`,
`ρvNeg α + 1 + ρvPos α = 0`, `∏ ρxPos - ∏ ρxNeg ≠ 0`), yet every root `ν` of `charPolyPhi ... φ`
(and of `flockSystemMatrix q` for every `q ≥ 1`) satisfies `ν.re ≤ 0`. -/
theorem no_isRoot_re_pos_of_gx_zero :
    let gx : Fin 1 → ℝ := ![0]; let gv : Fin 1 → ℝ := ![1]
    let ρxPos : Fin 1 → ℝ := ![(-1 / 4)]; let ρxNeg : Fin 1 → ℝ := ![(-3 / 4)]
    let ρvPos : Fin 1 → ℝ := ![(-1 / 2)]; let ρvNeg : Fin 1 → ℝ := ![(-1 / 2)]
    (∀ α, 0 ≤ gx α) ∧ (∀ α, 0 ≤ gv α) ∧
      (∀ α, ρxNeg α + 1 + ρxPos α = 0) ∧ (∀ α, ρvNeg α + 1 + ρvPos α = 0) ∧
      ((∏ α : Fin 1, ρxPos α) - ∏ α : Fin 1, ρxNeg α ≠ 0) ∧
      (∀ (φ : ℝ) (ν : ℂ), (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).IsRoot ν → ν.re ≤ 0) ∧
      ∀ (q : ℕ) [NeZero q] (ν : ℂ),
        Polynomial.aeval ν (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).charpoly = 0 →
          ν.re ≤ 0 := by
  intro gx gv ρxPos ρxNeg ρvPos ρvNeg
  have hmode : ∀ (φ : ℝ) (ν : ℂ),
      (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).IsRoot ν → ν.re ≤ 0 := by
    intro φ ν hν
    rw [isRoot_charPolyPhi_iff_det_eq_zero, Matrix.det_fin_one,
      reducedPencilMatrix_fin_one_apply] at hν
    have hexp : Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ)) =
        2 * (Real.cos φ : ℂ) := by
      have h1 : Complex.exp (Complex.I * φ) = Real.cos φ + Complex.I * Real.sin φ := by
        rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      have h2 : Complex.exp (-(Complex.I * φ)) = Real.cos φ - Complex.I * Real.sin φ := by
        rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
          Real.sin_neg]; push_cast; ring
      rw [h1, h2]; ring
    have hfac : ν * (ν + ((1 - Real.cos φ : ℝ) : ℂ)) = 0 := by
      simp only [eval_psiZero, eval_psiPos, eval_psiNeg, gx, gv, ρxPos, ρxNeg, ρvPos, ρvNeg,
        Matrix.cons_val_zero, Complex.ofReal_sub, Complex.ofReal_one] at hν ⊢
      norm_num at hν; linear_combination hν + (2⁻¹ : ℂ) * ν * hexp
    rcases mul_eq_zero.mp hfac with rfl | hlin
    · simp
    · rw [eq_neg_of_add_eq_zero_left hlin, Complex.neg_re, Complex.ofReal_re]
      linarith [Real.cos_le_one φ]
  refine ⟨fun α ↦ by fin_cases α; simp [gx], fun α ↦ by fin_cases α; norm_num [gv],
    fun α ↦ by fin_cases α; norm_num [ρxNeg, ρxPos],
    fun α ↦ by fin_cases α; norm_num [ρvNeg, ρvPos], by norm_num [ρxPos, ρxNeg], hmode,
    fun q _ ν hν ↦ ?_⟩
  obtain ⟨m, hm⟩ :=
    (isRoot_charpoly_flockSystemMatrix_iff gx gv ρxPos ρxNeg ρvPos ρvNeg q ν).mp hν
  exact hmode _ ν hm
end Thm27
end Papers.arxiv_2102_09020
