module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao,
"Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter",
arXiv:2104.04376 (v1), https://arxiv.org/abs/2104.04376.
Original paper copyright (c) 2021 Stefan Bilbao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_04376.LinearizedSpectrum
public import Papers.arxiv_2104_04376.LyapunovStability

/-!
# Linearised Moog VCF: Natural Quadratic Energy and `5/12` Threshold (`arXiv:2104.04376v1`)

This module formalizes Section 2 (lines 117–125: the natural quadratic capacitor energy
$V(\mathbf{x}) = \frac{1}{2}\mathbf{x}^T\mathbf{x}$, symmetric part
$\mathbf{A}_s = \frac{1}{2}(\mathbf{A} + \mathbf{A}^T)$, and the sharp thresholds
`(C3)' ↔ r < 5/12` and `(C3) ↔ r ≤ 5/12`) of Stefan Bilbao,
*Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter* (`arXiv:2104.04376v1`).

## Main declarations

- `Papers.arxiv_2104_04376.linearEnergy`: natural quadratic capacitor energy
  $V(\mathbf{x}) = \frac{1}{2}\|\mathbf{x}\|^2$ on `EuclideanSpace ℝ (Fin 4)`, together with
  Lyapunov properties `Papers.arxiv_2104_04376.linearEnergy_isLyapunovC1`,
  `Papers.arxiv_2104_04376.linearEnergy_isLyapunovC2`, and
  `Papers.arxiv_2104_04376.linearEnergy_isLyapunovC4`, smoothness
  `Papers.arxiv_2104_04376.contDiff_linearEnergy`, and Fréchet derivative
  `Papers.arxiv_2104_04376.hasFDerivAt_linearEnergy`.
- `Papers.arxiv_2104_04376.linearMoogSymmMatrix` and
  `Papers.arxiv_2104_04376.hasDerivAt_linearEnergy_comp`: the symmetric matrix
  $\mathbf{A}_s = \frac{1}{2}(\mathbf{A} + \mathbf{A}^T)$ and the energy dissipation identity
  $\frac{d}{dt} V(\mathbf{x}(t)) = \mathbf{x}(t)^T \mathbf{A}_s \mathbf{x}(t)$.
- `Papers.arxiv_2104_04376.neg_dotProduct_linearMoogSymmMatrix_eq`,
  `Papers.arxiv_2104_04376.posDef_neg_linearMoogSymmMatrix_iff`,
  `Papers.arxiv_2104_04376.posSemidef_neg_linearMoogSymmMatrix_iff`,
  `Papers.arxiv_2104_04376.linearEnergy_isLyapunovC3Prime_iff`, and
  `Papers.arxiv_2104_04376.linearEnergy_isLyapunovC3_iff`: exact sum-of-squares decomposition of
  $-\mathbf{v}^T \mathbf{A}_s \mathbf{v}$ and sharp equivalence of `(C3)'` with $r < 5/12$ and
  `(C3)` with $r \le 5/12$.

## Source correspondence

From `arxiv_techreport_vcf.tex` (Section 2, lines 117–125):
- Natural quadratic energy $V(\mathbf{x}) = \frac{1}{2}\mathbf{x}^T\mathbf{x}$, symmetric matrix
  $\mathbf{A}_s$, and sharp `5/12` threshold:
  `Papers.arxiv_2104_04376.linearEnergy`,
  `Papers.arxiv_2104_04376.linearMoogSymmMatrix`,
  `Papers.arxiv_2104_04376.hasDerivAt_linearEnergy_comp`,
  `Papers.arxiv_2104_04376.posDef_neg_linearMoogSymmMatrix_iff`,
  `Papers.arxiv_2104_04376.posSemidef_neg_linearMoogSymmMatrix_iff`,
  `Papers.arxiv_2104_04376.linearEnergy_isLyapunovC3Prime_iff`,
  `Papers.arxiv_2104_04376.linearEnergy_isLyapunovC3_iff`.

## Formalization notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2104_04376

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Natural Quadratic Energy `linearEnergy` and Symmetric Matrix `A_s` -/

section NaturalEnergy

/-- The natural quadratic capacitor energy $V(\mathbf{x}) = \frac{1}{2} \|\mathbf{x}\|^2$ on
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def linearEnergy (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional equation for `Papers.arxiv_2104_04376.linearEnergy`. -/
theorem linearEnergy_def (x : EuclideanSpace ℝ (Fin 4)) :
    linearEnergy x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem linearEnergy_zero : linearEnergy 0 = 0 := by
  simp [linearEnergy_def]

/-- Nonnegativity of `Papers.arxiv_2104_04376.linearEnergy`. -/
theorem linearEnergy_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ linearEnergy x := by
  rw [linearEnergy_def]
  positivity

/-- Dot-product expression `linearEnergy x = (1 / 2) * (x.ofLp ⬝ᵥ x.ofLp)`. -/
theorem linearEnergy_eq_half_dotProduct (x : EuclideanSpace ℝ (Fin 4)) :
    linearEnergy x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp) := by
  rw [linearEnergy_def, EuclideanSpace.norm_sq_eq]
  congr 1
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- The symmetric part $\mathbf{A}_s = \frac{1}{2}(\mathbf{A} + \mathbf{A}^T)$ of
`Papers.arxiv_2104_04376.linearMoogMatrix ω₀ α`. -/
noncomputable def linearMoogSymmMatrix (ω₀ α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (linearMoogMatrix ω₀ α + (linearMoogMatrix ω₀ α)ᵀ)

/-- Definitional equation for `Papers.arxiv_2104_04376.linearMoogSymmMatrix`. -/
theorem linearMoogSymmMatrix_def (ω₀ α : ℝ) :
    linearMoogSymmMatrix ω₀ α =
      (1 / 2 : ℝ) • (linearMoogMatrix ω₀ α + (linearMoogMatrix ω₀ α)ᵀ) := by rfl

/-- Entrywise formula for `Papers.arxiv_2104_04376.linearMoogSymmMatrix`. -/
theorem linearMoogSymmMatrix_apply (ω₀ α : ℝ) (i j : Fin 4) :
    linearMoogSymmMatrix ω₀ α i j =
      (1 / 2 : ℝ) * (linearMoogMatrix ω₀ α i j + linearMoogMatrix ω₀ α j i) := by
  simp [linearMoogSymmMatrix_def]

/-- `Papers.arxiv_2104_04376.linearMoogSymmMatrix ω₀ α` is symmetric (`ᵀ = self`). -/
theorem linearMoogSymmMatrix_transpose (ω₀ α : ℝ) :
    (linearMoogSymmMatrix ω₀ α)ᵀ = linearMoogSymmMatrix ω₀ α := by
  rw [linearMoogSymmMatrix_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- `Papers.arxiv_2104_04376.linearMoogSymmMatrix ω₀ α` is real Hermitian (symmetric). -/
theorem isHermitian_linearMoogSymmMatrix (ω₀ α : ℝ) :
    (linearMoogSymmMatrix ω₀ α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (linearMoogSymmMatrix_transpose ω₀ α)

/-- `Papers.arxiv_2104_04376.linearEnergy` satisfies Lyapunov condition `(C1)`. -/
theorem linearEnergy_isLyapunovC1 : IsLyapunovC1 linearEnergy := by
  rw [isLyapunovC1_iff]
  exact linearEnergy_zero

/-- `Papers.arxiv_2104_04376.linearEnergy` satisfies Lyapunov condition `(C2)`. -/
theorem linearEnergy_isLyapunovC2 : IsLyapunovC2 linearEnergy := by
  rw [isLyapunovC2_iff]
  intro x hx
  rw [linearEnergy_def]
  exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.2 hx))

/-- `Papers.arxiv_2104_04376.linearEnergy` satisfies radial unboundedness `(C4)`. -/
theorem linearEnergy_isLyapunovC4 : IsLyapunovC4 linearEnergy := by
  rw [isLyapunovC4_iff_forall_exists_norm_le]
  intro M
  refine ⟨Real.sqrt (2 * max M 0), fun x hx ↦ ?_⟩
  have hsq : 2 * max M 0 ≤ ‖x‖ ^ 2 := by
    calc
      2 * max M 0 = Real.sqrt (2 * max M 0) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  rw [linearEnergy_def]
  linarith [le_max_left M 0]

/-- Smoothness (`C^∞`) of `Papers.arxiv_2104_04376.linearEnergy`. -/
theorem contDiff_linearEnergy {n : WithTop ℕ∞} : ContDiff ℝ n linearEnergy := by
  change ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) • ‖x‖ ^ 2
  exact (contDiff_norm_sq ℝ).const_smul (1 / 2 : ℝ)

/-- Exact Fréchet derivative of `Papers.arxiv_2104_04376.linearEnergy` at `x`: `innerSL ℝ x`. -/
theorem hasFDerivAt_linearEnergy (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt linearEnergy (innerSL ℝ x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine h.congr_fderiv ?_
  ext v
  simp [two_smul]
  ring

/-- Quadratic-form invariance under taking the symmetric part:
`v ⬝ᵥ ((1 / 2 : ℝ) • (M + Mᵀ)) *ᵥ v = v ⬝ᵥ M *ᵥ v` for any real `4 × 4` matrix `M` and
vector `v`. -/
theorem dotProduct_symmPart_mulVec (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ ((1 / 2 : ℝ) • (M + Mᵀ)) *ᵥ v = v ⬝ᵥ M *ᵥ v := by
  have hT : v ⬝ᵥ Mᵀ *ᵥ v = v ⬝ᵥ M *ᵥ v := by
    calc
      v ⬝ᵥ Mᵀ *ᵥ v = (Mᵀ *ᵥ v) ⬝ᵥ v := dotProduct_comm _ _
      _ = (v ᵥ* M) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ M *ᵥ v := (Matrix.dotProduct_mulVec v M v).symm
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hT, smul_eq_mul]
  ring

/-- **Energy dissipation identity**: along any curve `x` with derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) (x t)` at `t`, the time derivative of
`linearEnergy (x s)` at `t` equals `(x t).ofLp ⬝ᵥ linearMoogSymmMatrix ω₀ α *ᵥ (x t).ofLp`. -/
theorem hasDerivAt_linearEnergy_comp {ω₀ α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hx : HasDerivAt x (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) (x t)) t) :
    HasDerivAt (fun s ↦ linearEnergy (x s))
      ((x t).ofLp ⬝ᵥ (linearMoogSymmMatrix ω₀ α) *ᵥ (x t).ofLp) t := by
  have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖x s‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * ⟪x t, Matrix.toEuclideanCLM (𝕜 := ℝ)
        (linearMoogMatrix ω₀ α) (x t)⟫_ℝ)) t :=
    hx.norm_sq.const_mul (1 / 2 : ℝ)
  refine hsq.congr_deriv ?_
  rw [show (1 / 2 : ℝ) * (2 * ⟪x t, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (linearMoogMatrix ω₀ α) (x t)⟫_ℝ) =
      ⟪x t, Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) (x t)⟫_ℝ by ring,
    Matrix.inner_toEuclideanCLM, linearMoogSymmMatrix_def, dotProduct_symmPart_mulVec]

/-- **Exact sum-of-squares decomposition** for `-vᵀ A_s v` when `α = moogAlpha r` (`0 ≤ r`),
exhibiting the sharp `r = 5 / 12` threshold. -/
theorem neg_dotProduct_linearMoogSymmMatrix_eq {ω₀ r : ℝ} (hr : 0 ≤ r) (v : Fin 4 → ℝ) :
    -(v ⬝ᵥ (linearMoogSymmMatrix ω₀ (moogAlpha r)) *ᵥ v) =
      ω₀ * ((v 0 - (1 / 2 : ℝ) * v 1 + 2 * r * v 3) ^ 2 +
        (3 / 4 : ℝ) * (v 1 - (2 / 3 : ℝ) * v 2 + (4 * r / 3) * v 3) ^ 2 +
        (2 / 3 : ℝ) * (v 2 + ((4 * r - 3) / 4) * v 3) ^ 2 +
        ((5 - 12 * r) * (1 + 4 * r) / 8) * v 3 ^ 2) := by
  rw [linearMoogSymmMatrix_def, dotProduct_symmPart_mulVec]
  simp only [dotProduct, Fin.sum_univ_four, linearMoogMatrix_mulVec_zero,
    linearMoogMatrix_mulVec_one, linearMoogMatrix_mulVec_two, linearMoogMatrix_mulVec_three,
    moogAlpha_pow_four hr]
  ring

private noncomputable def linearSymmTestVec (r : ℝ) : Fin 4 → ℝ :=
  ![1 / 4 - 3 * r, 1 / 2 - 2 * r, (3 - 4 * r) / 4, 1]

private lemma linearSymmTestVec_ne_zero (r : ℝ) : linearSymmTestVec r ≠ 0 := by
  intro h
  have h3 := congrFun h 3
  simp [linearSymmTestVec] at h3

private lemma neg_dotProduct_linearMoogSymmMatrix_testVec {ω₀ r : ℝ} (hr : 0 ≤ r) :
    -(linearSymmTestVec r ⬝ᵥ (linearMoogSymmMatrix ω₀ (moogAlpha r)) *ᵥ linearSymmTestVec r) =
      ω₀ * ((5 - 12 * r) * (1 + 4 * r) / 8) := by
  rw [neg_dotProduct_linearMoogSymmMatrix_eq hr]
  simp only [linearSymmTestVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Sharp negative-definiteness characterization for `A_s`: for `ω₀ > 0` and `0 ≤ r`,
`(-linearMoogSymmMatrix ω₀ (moogAlpha r)).PosDef ↔ r < 5 / 12`. -/
theorem posDef_neg_linearMoogSymmMatrix_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 ≤ r) :
    (-linearMoogSymmMatrix ω₀ (moogAlpha r)).PosDef ↔ r < 5 / 12 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩
    have htest := hpos (linearSymmTestVec_ne_zero r)
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at htest
    rw [neg_dotProduct_linearMoogSymmMatrix_testVec hr] at htest
    have hnum : 0 < (5 - 12 * r) * (1 + 4 * r) / 8 := by nlinarith
    have h14 : 0 < 1 + 4 * r := by linarith
    have h512 : 0 < 5 - 12 * r := by nlinarith
    linarith
  · intro hr5
    refine ⟨(isHermitian_linearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v hv ↦ ?_⟩
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    rw [neg_dotProduct_linearMoogSymmMatrix_eq hr]
    have hc4 : 0 < (5 - 12 * r) * (1 + 4 * r) / 8 := by
      have h5 : 0 < 5 - 12 * r := by linarith
      have h14 : 0 < 1 + 4 * r := by linarith
      positivity
    have hs1 : 0 ≤ (v 0 - (1 / 2 : ℝ) * v 1 + 2 * r * v 3) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (3 / 4 : ℝ) * (v 1 - (2 / 3 : ℝ) * v 2 + (4 * r / 3) * v 3) ^ 2 := by positivity
    have hs3 : 0 ≤ (2 / 3 : ℝ) * (v 2 + ((4 * r - 3) / 4) * v 3) ^ 2 := by positivity
    have hs4 : 0 ≤ ((5 - 12 * r) * (1 + 4 * r) / 8) * v 3 ^ 2 := by positivity
    have hnn : 0 ≤ (v 0 - (1 / 2 : ℝ) * v 1 + 2 * r * v 3) ^ 2 +
        (3 / 4 : ℝ) * (v 1 - (2 / 3 : ℝ) * v 2 + (4 * r / 3) * v 3) ^ 2 +
        (2 / 3 : ℝ) * (v 2 + ((4 * r - 3) / 4) * v 3) ^ 2 +
        ((5 - 12 * r) * (1 + 4 * r) / 8) * v 3 ^ 2 := by linarith
    refine mul_pos hω (lt_of_le_of_ne hnn fun heq ↦ hv ?_)
    have hv3 : v 3 = 0 := by
      have hsq : ((5 - 12 * r) * (1 + 4 * r) / 8) * v 3 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hsq).resolve_left hc4.ne')
    have hv2 : v 2 = 0 := by
      have hsq : (2 / 3 : ℝ) * (v 2 + ((4 * r - 3) / 4) * v 3) ^ 2 = 0 := by linarith
      have hlin := sq_eq_zero_iff.1 ((mul_eq_zero.1 hsq).resolve_left (by norm_num))
      simpa [hv3] using hlin
    have hv1 : v 1 = 0 := by
      have hsq : (3 / 4 : ℝ) * (v 1 - (2 / 3 : ℝ) * v 2 + (4 * r / 3) * v 3) ^ 2 = 0 := by linarith
      have hlin := sq_eq_zero_iff.1 ((mul_eq_zero.1 hsq).resolve_left (by norm_num))
      simpa [hv2, hv3] using hlin
    have hv0 : v 0 = 0 := by
      have hsq : (v 0 - (1 / 2 : ℝ) * v 1 + 2 * r * v 3) ^ 2 = 0 := by linarith
      have hlin := sq_eq_zero_iff.1 hsq
      simpa [hv1, hv3] using hlin
    ext i
    fin_cases i <;> assumption

/-- Sharp negative-semidefiniteness characterization for `A_s`: for `ω₀ > 0` and `0 ≤ r`,
`(-linearMoogSymmMatrix ω₀ (moogAlpha r)).PosSemidef ↔ r ≤ 5 / 12`. -/
theorem posSemidef_neg_linearMoogSymmMatrix_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 ≤ r) :
    (-linearMoogSymmMatrix ω₀ (moogAlpha r)).PosSemidef ↔ r ≤ 5 / 12 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hnn⟩
    have htest := hnn (linearSymmTestVec r)
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at htest
    rw [neg_dotProduct_linearMoogSymmMatrix_testVec hr] at htest
    have hnum : 0 ≤ (5 - 12 * r) * (1 + 4 * r) / 8 := by nlinarith
    have h14 : 0 < 1 + 4 * r := by linarith
    have h512 : 0 ≤ 5 - 12 * r := by nlinarith
    linarith
  · intro hr5
    refine ⟨(isHermitian_linearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v ↦ ?_⟩
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    rw [neg_dotProduct_linearMoogSymmMatrix_eq hr]
    have hc4 : 0 ≤ (5 - 12 * r) * (1 + 4 * r) / 8 := by
      have h5 : 0 ≤ 5 - 12 * r := by linarith
      have h14 : 0 ≤ 1 + 4 * r := by linarith
      positivity
    refine mul_nonneg hω.le ?_
    positivity

private lemma fderiv_linearEnergy_linearMoogMatrix (ω₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (fderiv ℝ linearEnergy x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) x) =
      x.ofLp ⬝ᵥ (linearMoogSymmMatrix ω₀ α) *ᵥ x.ofLp := by
  rw [(hasFDerivAt_linearEnergy x).fderiv, innerSL_apply_apply, Matrix.inner_toEuclideanCLM,
    linearMoogSymmMatrix_def, dotProduct_symmPart_mulVec]

/-- Sharp `(C3)'` characterization for `Papers.arxiv_2104_04376.linearEnergy`: for `ω₀ > 0` and
`0 ≤ r`,
`IsLyapunovC3Prime (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)))
  linearEnergy ↔ r < 5 / 12`. -/
theorem linearEnergy_isLyapunovC3Prime_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 ≤ r) :
    IsLyapunovC3Prime (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)))
      linearEnergy ↔ r < 5 / 12 := by
  rw [isLyapunovC3Prime_iff, ← posDef_neg_linearMoogSymmMatrix_iff hω hr,
    Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨(isHermitian_linearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v hv ↦ ?_⟩,
    fun ⟨_, hpos⟩ x hx ↦ ?_⟩
  · have hx0 : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 ↦
      hv (congrArg WithLp.ofLp h0)
    have hlt := h (WithLp.toLp 2 v) hx0
    rw [fderiv_linearEnergy_linearMoogMatrix] at hlt
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hlt
  · have hv0 : x.ofLp ≠ 0 := fun h0 ↦ hx ((WithLp.equiv 2 (Fin 4 → ℝ)).injective h0)
    have hlt := hpos hv0
    rw [fderiv_linearEnergy_linearMoogMatrix]
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hlt

/-- Sharp `(C3)` characterization for `Papers.arxiv_2104_04376.linearEnergy`: for `ω₀ > 0` and
`0 ≤ r`,
`IsLyapunovC3 (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r))) linearEnergy ↔
  r ≤ 5 / 12`. -/
theorem linearEnergy_isLyapunovC3_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 ≤ r) :
    IsLyapunovC3 (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r))) linearEnergy ↔
      r ≤ 5 / 12 := by
  rw [isLyapunovC3_iff, ← posSemidef_neg_linearMoogSymmMatrix_iff hω hr,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨(isHermitian_linearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v ↦ ?_⟩,
    fun ⟨_, hnn⟩ x _ ↦ ?_⟩
  · by_cases hv : v = 0
    · simp [hv]
    · have hx0 : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 ↦
        hv (congrArg WithLp.ofLp h0)
      have hle := h (WithLp.toLp 2 v) hx0
      rw [fderiv_linearEnergy_linearMoogMatrix] at hle
      simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hle
  · have hle := hnn x.ofLp
    rw [fderiv_linearEnergy_linearMoogMatrix]
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hle

end NaturalEnergy

end Papers.arxiv_2104_04376
