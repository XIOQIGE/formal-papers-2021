module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Feng, Biqian Feng, Yongpeng Wu, Li
   Shen, Wenjun Zhang, "MIMO Transmission Under Discrete Input Signal Constraints",
   arXiv:2106.15836 (v1), https://arxiv.org/abs/2106.15836. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import Papers.arxiv_2106_15836.MutualInformation
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Power Allocation Projection (Proposition 1) and Precoder Singular-Value Gradient (Eq. (8))

This module formalizes Subsection III-A and Eq. (8) of `arXiv:2106.15836v1` (`ICCC210629.tex`):
1. **Proposition 1 (`\label{projection}`, Eqs. (9a)–(12))**: closed-form Frobenius-norm
   projection `psdTraceProj` of a Hermitian matrix $\hat{\mathbf{\Sigma}}_G$ onto the
   trace-constrained positive semidefinite cone
   $\{\mathbf{\Sigma}_G \succeq 0 : \mathrm{trace}(\mathbf{\Sigma}_G \mathbf{\Sigma}_G^H) = P\}$,
   together with positive semidefiniteness, trace normalization, diagonal-structure preservation
   (Algorithm 1), and global Frobenius-norm optimality proved via Higham's spectral positive-part
   decomposition `Matrix.IsHermitian.posSemidefPart`.
2. **Precoder singular-value gradient (`\label{GDG}`, Eqs. (8a)–(8c))**: the coefficients
   $b_{i,p}$, $c_{i,p}$, the diagonal gradient matrix $\frac{\partial \mathcal{I}}{\partial
   \mathbf{\Sigma}_G^*}$, and the exact directional derivative identity for $a_{i,p}$ and
   $b_{i,p}$.

## Main declarations

* `psdTraceProj`, `psdTraceProj_posSemidef`, `trace_psdTraceProj_mul_conjTranspose`,
  `frobenius_norm_sq_sub_psdTraceProj_le`, `psdTraceProj_diagonal`: closed-form PSD power-sphere
  projection (Proposition 1) and its global optimality.
* `gradSigmaCoeffB`, `gradSigmaCoeffC`, `gradSigmaCoeffCSquare`, `gradSigmaConj`,
  `hasDerivAt_gradSigmaCoeffB`: Euclidean conjugate-gradient of mutual information with respect
  to $\mathbf{\Sigma}_G^*$ (Eq. (8)) and first-variation identity.

## Source correspondence

* `\label{GDG}` (`ICCC210629.tex:148-155`): `gradSigmaCoeffB`, `gradSigmaCoeffC`,
  `gradSigmaCoeffCSquare`, `gradSigmaConj`, `hasDerivAt_gradSigmaCoeffB`.
* Proposition 1, `\label{projection}` (`ICCC210629.tex:181-215`): `psdTraceProj`,
  `psdTraceProj_posSemidef`, `trace_psdTraceProj_mul_conjTranspose`,
  `frobenius_norm_sq_sub_psdTraceProj_le`.
* Algorithm 1 (`ICCC210629.tex:218-227`): `psdTraceProj_diagonal`.

## Formalization Notes

* In Proposition 1 (`ICCC210629.tex:182`), the target set $\mathcal{Z}$ is written with strict
  inequality $\mathrm{trace}(\mathbf{\Sigma}_G \mathbf{\Sigma}_G^H) < P$ and without explicit
  $\mathbf{\Sigma}_G \succeq 0$, whereas the proof and formula (10) enforce equality
  $\mathrm{trace}(\mathbf{\Sigma}_G \mathbf{\Sigma}_G^H) = P$ on $\mathbf{\Sigma}_G \succeq 0$.
* In Eq. (8c) (`ICCC210629.tex:153`), $\mathbf{\Sigma}_H^2$ and $\mathbf{\Sigma}_H \mathbf{v}$
  assume square Hermitian $\mathbf{\Sigma}_H$; `gradSigmaCoeffC` uses the general rectangular
  adjoint $\mathbf{\Sigma}_H^H \mathbf{\Sigma}_H$ and $\mathbf{\Sigma}_H^H \mathbf{v}$, which
  reduces to `gradSigmaCoeffCSquare` when $N_r = N_t$ and $\mathbf{\Sigma}_H$ is Hermitian.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_15836

/-! ### 1. Proposition 1: Frobenius Projection onto the Trace-Constrained PSD Cone -/

section PowerProjection

/-- Trace of $A A^H$ is purely real and equals the squared Frobenius norm $\|A\|_F^2$. -/
theorem re_trace_mul_conjTranspose_eq_frobenius_norm_sq {N_t : ℕ}
    (A : Matrix (Fin N_t) (Fin N_t) ℂ) :
    (A * Aᴴ).trace.re = ‖A‖ ^ 2 := by
  have hcomm : (A * Aᴴ).trace = (Aᴴ * A).trace := Matrix.trace_mul_comm A Aᴴ
  rw [hcomm, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) A

/-- Imaginary part of $\mathrm{trace}(A A^H)$ vanishes for every complex matrix $A$. -/
theorem im_trace_mul_conjTranspose_eq_zero {N_t : ℕ}
    (A : Matrix (Fin N_t) (Fin N_t) ℂ) :
    (A * Aᴴ).trace.im = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.im_sum, RCLike.star_def, Complex.mul_conj']
  norm_cast
  simp

/-- Full complex trace identity: $\mathrm{trace}(A A^H) = (\|A\|_F^2 : \mathbb{C})$. -/
theorem trace_mul_conjTranspose_eq_frobenius_norm_sq {N_t : ℕ}
    (A : Matrix (Fin N_t) (Fin N_t) ℂ) :
    (A * Aᴴ).trace = (‖A‖ ^ 2 : ℂ) := by
  apply Complex.ext
  · norm_cast
    exact re_trace_mul_conjTranspose_eq_frobenius_norm_sq A
  · norm_cast
    exact im_trace_mul_conjTranspose_eq_zero A

/-- Closed-form Frobenius projection $\mathbf{\Pi}_{\mathcal{Z}}[\hat{\mathbf{\Sigma}}_G] =
\sqrt{\frac{P}{\mathrm{trace}([\hat{\mathbf{\Sigma}}_G]^+ ([\hat{\mathbf{\Sigma}}_G]^+)^H)}}\,
[\hat{\mathbf{\Sigma}}_G]^+$ onto the trace-constrained positive semidefinite cone (Eq. (10)). -/
noncomputable def psdTraceProj {N_t : ℕ} (P : ℝ)
    {Sigma_hat : Matrix (Fin N_t) (Fin N_t) ℂ}
    (hSigma : Sigma_hat.IsHermitian) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  let Xpos := hSigma.posSemidefPart
  (Real.sqrt (P / (Xpos * Xposᴴ).trace.re) : ℂ) • Xpos

/-- Definitional expansion of `psdTraceProj`. -/
theorem psdTraceProj_def {N_t : ℕ} (P : ℝ)
    {Sigma_hat : Matrix (Fin N_t) (Fin N_t) ℂ}
    (hSigma : Sigma_hat.IsHermitian) :
    psdTraceProj P hSigma =
      (Real.sqrt (P / (hSigma.posSemidefPart * hSigma.posSemidefPartᴴ).trace.re) : ℂ) •
        hSigma.posSemidefPart := rfl

/-- `psdTraceProj P hSigma` is positive semidefinite for any $P \in \mathbb{R}$. -/
theorem psdTraceProj_posSemidef {N_t : ℕ} (P : ℝ)
    {Sigma_hat : Matrix (Fin N_t) (Fin N_t) ℂ}
    (hSigma : Sigma_hat.IsHermitian) :
    (psdTraceProj P hSigma).PosSemidef := by
  rw [psdTraceProj_def, Complex.coe_smul]
  exact hSigma.posSemidef_posSemidefPart.smul (Real.sqrt_nonneg _)

/-- When $P \ge 0$ and $[\hat{\mathbf{\Sigma}}_G]^+ \ne 0$, `psdTraceProj P hSigma` satisfies the
exact power trace constraint $\mathrm{trace}(\mathbf{\Pi} \mathbf{\Pi}^H) = P$. -/
theorem trace_psdTraceProj_mul_conjTranspose {N_t : ℕ} {P : ℝ} (hP : 0 ≤ P)
    {Sigma_hat : Matrix (Fin N_t) (Fin N_t) ℂ}
    (hSigma : Sigma_hat.IsHermitian) (hne : hSigma.posSemidefPart ≠ 0) :
    (psdTraceProj P hSigma * (psdTraceProj P hSigma)ᴴ).trace = (P : ℂ) := by
  set Xpos := hSigma.posSemidefPart
  have hnorm_pos : 0 < ‖Xpos‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have htr_re : (Xpos * Xposᴴ).trace.re = ‖Xpos‖ ^ 2 :=
    re_trace_mul_conjTranspose_eq_frobenius_norm_sq Xpos
  have htr_full : (Xpos * Xposᴴ).trace = (‖Xpos‖ ^ 2 : ℂ) :=
    trace_mul_conjTranspose_eq_frobenius_norm_sq Xpos
  set c : ℝ := Real.sqrt (P / (Xpos * Xposᴴ).trace.re)
  have hdiv_nn : 0 ≤ P / (Xpos * Xposᴴ).trace.re :=
    div_nonneg hP (htr_re ▸ le_of_lt hnorm_pos)
  have hc_sq : c * c = P / ‖Xpos‖ ^ 2 := by
    rw [← htr_re]
    exact Real.mul_self_sqrt hdiv_nn
  simp only [psdTraceProj_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.trace_smul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, hc_sq, htr_full]
  norm_cast
  exact div_mul_cancel₀ P (ne_of_gt hnorm_pos)

/-- **Proposition 1 (Global Optimality of PSD Power-Sphere Projection, Eq. (10))**:
for any $P > 0$, any Hermitian matrix $\hat{\mathbf{\Sigma}}_G$ with
$[\hat{\mathbf{\Sigma}}_G]^+ \ne 0$, and any feasible positive semidefinite matrix
$\mathbf{\Sigma}_G \succeq 0$ satisfying $\mathrm{trace}(\mathbf{\Sigma}_G \mathbf{\Sigma}_G^H)
= P$, the closed-form projection $\mathbf{\Pi}^* = \text{psdTraceProj } P\, h\Sigma$ minimizes
the squared Frobenius distance:
$$\|\mathbf{\Pi}^* - \hat{\mathbf{\Sigma}}_G\|_F^2 \le
\|\mathbf{\Sigma}_G - \hat{\mathbf{\Sigma}}_G\|_F^2.$$ -/
theorem frobenius_norm_sq_sub_psdTraceProj_le {N_t : ℕ} {P : ℝ} (hP : 0 < P)
    {Sigma_hat Sigma_G : Matrix (Fin N_t) (Fin N_t) ℂ}
    (hSigma : Sigma_hat.IsHermitian) (hne : hSigma.posSemidefPart ≠ 0)
    (hG_psd : Sigma_G.PosSemidef) (hG_tr : (Sigma_G * Sigma_Gᴴ).trace = (P : ℂ)) :
    ‖psdTraceProj P hSigma - Sigma_hat‖ ^ 2 ≤ ‖Sigma_G - Sigma_hat‖ ^ 2 := by
  set Xpos := hSigma.posSemidefPart
  set Xneg := hSigma.neg.posSemidefPart
  have hXpos_norm_pos : 0 < ‖Xpos‖ := norm_pos_iff.mpr hne
  have hXpos_sq_pos : 0 < ‖Xpos‖ ^ 2 := sq_pos_of_pos hXpos_norm_pos
  have htr_re : (Xpos * Xposᴴ).trace.re = ‖Xpos‖ ^ 2 :=
    re_trace_mul_conjTranspose_eq_frobenius_norm_sq Xpos
  set c : ℝ := Real.sqrt (P / (Xpos * Xposᴴ).trace.re)
  have hc_val : c = Real.sqrt P / ‖Xpos‖ := by
    dsimp only [c]
    rw [htr_re, Real.sqrt_div (le_of_lt hP), Real.sqrt_sq (le_of_lt hXpos_norm_pos)]
  have horth : ⟪Xpos, Xneg⟫_ℂ = 0 := hSigma.frobenius_inner_posSemidefPart_neg
  have hdecomp : Sigma_hat = Xpos - Xneg := (hSigma.posSemidefPart_sub_neg).symm
  have hproj_split : psdTraceProj P hSigma - Sigma_hat = ((c - 1 : ℝ) : ℂ) • Xpos + Xneg := by
    rw [psdTraceProj_def]
    conv_lhs => rhs; rw [hdecomp]
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have hproj_inner : RCLike.re ⟪((c - 1 : ℝ) : ℂ) • Xpos, Xneg⟫_ℂ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.trace_smul, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      horth, smul_zero, map_zero]
  have hproj_norm :
      ‖psdTraceProj P hSigma - Sigma_hat‖ ^ 2 =
        (Real.sqrt P - ‖Xpos‖) ^ 2 + ‖Xneg‖ ^ 2 := by
    rw [hproj_split, norm_add_sq (𝕜 := ℂ), hproj_inner, mul_zero, add_zero, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hc_val]
    congr 1
    have hXne : ‖Xpos‖ ≠ 0 := ne_of_gt hXpos_norm_pos
    field_simp [hXne]
  have hG_split : Sigma_G - Sigma_hat = (Sigma_G - Xpos) + Xneg := by
    rw [hdecomp]
    abel
  have hG_inner_Xneg : 0 ≤ RCLike.re ⟪Sigma_G - Xpos, Xneg⟫_ℂ := by
    rw [inner_sub_left, horth, sub_zero]
    exact hG_psd.re_frobenius_inner_nonneg hSigma.neg.posSemidef_posSemidefPart
  have hG_norm_sq : ‖Sigma_G‖ ^ 2 = P := by
    rw [← re_trace_mul_conjTranspose_eq_frobenius_norm_sq Sigma_G, hG_tr, Complex.ofReal_re]
  have hG_norm : ‖Sigma_G‖ = Real.sqrt P := by
    rw [← Real.sqrt_sq (norm_nonneg Sigma_G), hG_norm_sq]
  have hcs : RCLike.re ⟪Sigma_G, Xpos⟫_ℂ ≤ Real.sqrt P * ‖Xpos‖ := by
    calc RCLike.re ⟪Sigma_G, Xpos⟫_ℂ
        ≤ ‖⟪Sigma_G, Xpos⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖Sigma_G‖ * ‖Xpos‖ := norm_inner_le_norm _ _
      _ = Real.sqrt P * ‖Xpos‖ := by rw [hG_norm]
  have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt (le_of_lt hP)
  have hG_sub_Xpos : (Real.sqrt P - ‖Xpos‖) ^ 2 ≤ ‖Sigma_G - Xpos‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hG_norm_sq]
    nlinarith
  have hG_total :
      (Real.sqrt P - ‖Xpos‖) ^ 2 + ‖Xneg‖ ^ 2 ≤ ‖Sigma_G - Sigma_hat‖ ^ 2 := by
    rw [hG_split, norm_add_sq (𝕜 := ℂ)]
    linarith
  linarith

/-- **Diagonal preservation (Algorithm 1, Step 4)**: for a real diagonal matrix
$\hat{\mathbf{\Sigma}}_G = \mathrm{diag}(d_1, \dots, d_{N_t})$, `psdTraceProj` is diagonal with
nonnegative entries $\sqrt{\frac{P}{\sum_i \max(d_i, 0)^2}} \max(d_i, 0)$. -/
theorem psdTraceProj_diagonal {N_t : ℕ} (P : ℝ) (d : Fin N_t → ℝ)
    (hd : (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian) :
    psdTraceProj P hd =
      Matrix.diagonal (fun i ↦
        ((Real.sqrt (P / (hd.posSemidefPart * hd.posSemidefPartᴴ).trace.re) *
          max (d i) 0 : ℝ) : ℂ)) := by
  rw [psdTraceProj_def, hd.posSemidefPart_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

end PowerProjection

/-! ### 2. Precoder Singular-Value Gradient $\partial \mathcal{I} / \partial \mathbf{\Sigma}_G^*$ -/

section PrecoderGradient

/-- Quadratic exponent $b_{i,p} = \sigma^{-2}
\|\mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}(\mathbf{x}_i - \mathbf{x}_p)
+ \mathbf{v}\|^2$ (Eq. (8b)). -/
noncomputable def gradSigmaCoeffB {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) : ℝ :=
  σ⁻¹ ^ 2 * vecNormSq (Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ (x_i - x_p)))) + v)

/-- Definitional expansion of `gradSigmaCoeffB`. -/
theorem gradSigmaCoeffB_def {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    gradSigmaCoeffB Sigma_H Sigma_G Φ Δ σ x_i x_p v =
      σ⁻¹ ^ 2 *
        vecNormSq (Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ (x_i - x_p)))) + v) := rfl

/-- Relation between $a_{i,p}$ (Eq. (5b)) and $b_{i,p}$ (Eq. (8b)):
$a_{i,p} = b_{i,p} - \sigma^{-2}\|\mathbf{v}\|^2$. -/
theorem pairwiseExponent_eq_gradSigmaCoeffB_sub {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    pairwiseExponent Sigma_H Sigma_G Φ Δ σ x_i x_p v =
      gradSigmaCoeffB Sigma_H Sigma_G Φ Δ σ x_i x_p v - σ⁻¹ ^ 2 * vecNormSq v := by
  simp only [pairwiseExponent_def, gradSigmaCoeffB_def]
  ring

/-- Matrix coefficient $c_{i,p}$ in the conjugate-gradient of mutual information with respect to
$\mathbf{\Sigma}_G^*$ for general rectangular $\mathbf{\Sigma}_H \in \mathbb{C}^{N_r \times N_t}$
(generalizing Eq. (8c)):
$c_{i,p} = \sigma^{-2}\left(\mathbf{\Sigma}_H^H \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}
\mathbf{\Delta}(\mathbf{x}_i - \mathbf{x}_p)(\mathbf{x}_i - \mathbf{x}_p)^H
\mathbf{\Delta}^H \mathbf{\Phi}^H + \mathbf{\Sigma}_H^H \mathbf{v}
(\mathbf{x}_i - \mathbf{x}_p)^H \mathbf{\Delta}^H \mathbf{\Phi}^H\right)$. -/
noncomputable def gradSigmaCoeffC {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    Matrix (Fin N_t) (Fin N_t) ℂ :=
  let dx := x_i - x_p
  let u := Φ *ᵥ (Δ *ᵥ dx)
  let w := Sigma_H *ᵥ (Sigma_G *ᵥ u) + v
  (σ⁻¹ ^ 2 : ℂ) • Matrix.vecMulVec (Sigma_Hᴴ *ᵥ w) (star u)

/-- Square Hermitian specialization of $c_{i,p}$ written verbatim as in Eq. (8c):
$\sigma^{-2}\left(\mathbf{\Sigma}_H^2 \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}
(\mathbf{x}_i - \mathbf{x}_p)(\mathbf{x}_i - \mathbf{x}_p)^H \mathbf{\Delta} \mathbf{\Phi}^H +
\mathbf{\Sigma}_H \mathbf{v}(\mathbf{x}_i - \mathbf{x}_p)^H \mathbf{\Delta}
\mathbf{\Phi}^H\right)$. -/
noncomputable def gradSigmaCoeffCSquare {N_t : ℕ}
    (Sigma_H Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_t → ℂ) :
    Matrix (Fin N_t) (Fin N_t) ℂ :=
  let dx := x_i - x_p
  (σ⁻¹ ^ 2 : ℂ) •
    (Matrix.vecMulVec (Sigma_H ^ 2 *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ dx))))
        (star (Φ *ᵥ (Δ *ᵥ dx))) +
      Matrix.vecMulVec (Sigma_H *ᵥ v) (star (Φ *ᵥ (Δ *ᵥ dx))))

/-- When $N_r = N_t$ and $\mathbf{\Sigma}_H$ is Hermitian, `gradSigmaCoeffC` agrees with
`gradSigmaCoeffCSquare` (Eq. (8c)). -/
theorem gradSigmaCoeffC_eq_square {N_t : ℕ}
    {Sigma_H : Matrix (Fin N_t) (Fin N_t) ℂ} (hH : Sigma_H.IsHermitian)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_t → ℂ) :
    gradSigmaCoeffC Sigma_H Sigma_G Φ Δ σ x_i x_p v =
      gradSigmaCoeffCSquare Sigma_H Sigma_G Φ Δ σ x_i x_p v := by
  simp only [gradSigmaCoeffC, gradSigmaCoeffCSquare, hH.eq, Matrix.mulVec_add, sq,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Matrix.add_vecMulVec, smul_add]

/-- Diagonal conjugate-gradient matrix $\frac{\partial \mathcal{I}(\mathbf{x}; \bar{\mathbf{y}})}
{\partial \mathbf{\Sigma}_G^*}$ in nats (Eq. (8a)):
$\mathrm{diag}\left(\sum_i p(\mathbf{x}_i)\,\mathbb{E}_{\mathbf{v}}\left[
\frac{\sum_q p(\mathbf{x}_q) e^{-b_{i,q}} c_{i,q}}{\sum_q p(\mathbf{x}_q) e^{-b_{i,q}}}
\right]\right)$. -/
noncomputable def gradSigmaConj {L N_r N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  Matrix.diagonal (Matrix.diag (
    ∑ idx : Fin N_t → Fin L × Fin L,
      ((p idx).toReal : ℂ) •
        Matrix.of fun r s ↦
          ∫ v : Fin N_r → ℂ,
            complexGaussianPDF N_r σ v *
              (((∑ q : Fin N_t → Fin L × Fin L,
                  ((p q).toReal *
                    Real.exp (-gradSigmaCoeffB Sigma_H Sigma_G Φ Δ σ
                      (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v) : ℂ) *
                    gradSigmaCoeffC Sigma_H Sigma_G Φ Δ σ
                      (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v r s) /
                (∑ q : Fin N_t → Fin L × Fin L,
                  ((p q).toReal *
                    Real.exp (-gradSigmaCoeffB Sigma_H Sigma_G Φ Δ σ
                      (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v) : ℂ))))))

private lemma trace_conjTranspose_vecMulVec_mul {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (δSigma : Matrix (Fin N_t) (Fin N_t) ℂ)
    (u : Fin N_t → ℂ) (w : Fin N_r → ℂ) :
    ((Matrix.vecMulVec (Sigma_Hᴴ *ᵥ w) (star u))ᴴ * δSigma).trace =
      ∑ j : Fin N_r, star (w j) * (Sigma_H *ᵥ (δSigma *ᵥ u)) j := by
  let H : Fin N_r → Fin N_t → ℂ := Sigma_H
  let D : Fin N_t → Fin N_t → ℂ := δSigma
  change ((Matrix.vecMulVec ((Matrix.of H)ᴴ *ᵥ w) (star u))ᴴ * Matrix.of D).trace =
    ∑ j : Fin N_r, star (w j) * (Matrix.of H *ᵥ (Matrix.of D *ᵥ u)) j
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i, ∑ x, ∑ i_1, H i_1 x * star (w i_1) * u i * D x i
      = ∑ i, ∑ i_1, ∑ x, H i_1 x * star (w i_1) * u i * D x i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ i_1, ∑ i, ∑ x, H i_1 x * star (w i_1) * u i * D x i :=
        Finset.sum_comm
    _ = ∑ i_1, ∑ x, ∑ i, H i_1 x * star (w i_1) * u i * D x i := by
        refine Finset.sum_congr rfl fun i_1 _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ x, ∑ x_1, ∑ i, star (w x) * (H x x_1 * (D x_1 i * u i)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ ?_
        ring

/-- **First-variation identity for $b_{i,p}$ (justifying Eq. (8c))**:
along any real perturbation $\mathbf{\Sigma}_G + t\,\delta\mathbf{\Sigma}$,
$\left.\frac{d}{dt}\right|_{t=0} b_{i,p}(\mathbf{\Sigma}_G + t\,\delta\mathbf{\Sigma}) =
2\,\mathrm{Re}\,\mathrm{trace}(c_{i,p}^H \, \delta\mathbf{\Sigma})$. -/
theorem hasDerivAt_gradSigmaCoeffB {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G δSigma Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ gradSigmaCoeffB Sigma_H (Sigma_G + (t : ℂ) • δSigma) Φ Δ σ x_i x_p v)
      (2 * ((gradSigmaCoeffC Sigma_H Sigma_G Φ Δ σ x_i x_p v)ᴴ * δSigma).trace.re) 0 := by
  set u := Φ *ᵥ (Δ *ᵥ (x_i - x_p))
  set w := Sigma_H *ᵥ (Sigma_G *ᵥ u) + v
  set dw := Sigma_H *ᵥ (δSigma *ᵥ u)
  have hexpand : ∀ t : ℝ,
      gradSigmaCoeffB Sigma_H (Sigma_G + (t : ℂ) • δSigma) Φ Δ σ x_i x_p v =
      σ⁻¹ ^ 2 * (vecNormSq w + 2 * t * (∑ j : Fin N_r, (star (w j) * dw j).re) +
        t ^ 2 * vecNormSq dw) := fun t ↦ by
    have hvec :
        Sigma_H *ᵥ ((Sigma_G + (t : ℂ) • δSigma) *ᵥ u) + v = w + (t : ℂ) • dw := by
      simp only [w, dw, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul]
      abel
    rw [gradSigmaCoeffB_def, hvec, vecNormSq_def]
    congr 1
    have hterm : ∀ j : Fin N_r,
        Complex.normSq (w j + (t : ℂ) * dw j) =
        Complex.normSq (w j) + 2 * t * (star (w j) * dw j).re + t ^ 2 * Complex.normSq (dw j) :=
      fun j ↦ by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re,
          Complex.conj_im]
        ring
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
      ← Finset.mul_sum, vecNormSq_def]
  have hpoly :
      HasDerivAt
        (fun t : ℝ ↦ σ⁻¹ ^ 2 * (vecNormSq w + 2 * t * (∑ j : Fin N_r, (star (w j) * dw j).re) +
          t ^ 2 * vecNormSq dw))
        (σ⁻¹ ^ 2 * (2 * (∑ j : Fin N_r, (star (w j) * dw j).re))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 0
    convert ((hasDerivAt_const (0 : ℝ) (vecNormSq w)).add
      ((h1.const_mul 2).mul_const (∑ j : Fin N_r, (star (w j) * dw j).re))).add
      (h2.mul_const (vecNormSq dw)) |>.const_mul (σ⁻¹ ^ 2) using 1
    ring
  have htrace :
      2 * ((gradSigmaCoeffC Sigma_H Sigma_G Φ Δ σ x_i x_p v)ᴴ * δSigma).trace.re =
      σ⁻¹ ^ 2 * (2 * (∑ j : Fin N_r, (star (w j) * dw j).re)) := by
    have hmat :
        ((gradSigmaCoeffC Sigma_H Sigma_G Φ Δ σ x_i x_p v)ᴴ * δSigma).trace =
        ((σ⁻¹ ^ 2 : ℝ) : ℂ) * ∑ j : Fin N_r, star (w j) * dw j := by
      have hc : gradSigmaCoeffC Sigma_H Sigma_G Φ Δ σ x_i x_p v =
          ((σ⁻¹ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (Sigma_Hᴴ *ᵥ w) (star u) := by
        simp [gradSigmaCoeffC, w, u]
      rw [hc, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, trace_conjTranspose_vecMulVec_mul]
      rfl
    rw [hmat, Complex.re_ofReal_mul, Complex.re_sum]
    ring
  rw [htrace]
  exact hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall hexpand)

end PrecoderGradient

end Papers.arxiv_2106_15836
