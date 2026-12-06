module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Songtao Lu,
   Naofal Al-Dhahir, Sha Zhang, Shiyin Li, "Robust Beamforming Design for Covert
   Communications", arXiv:2103.16786 (v1), https://arxiv.org/abs/2103.16786. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ComplexSLemma
public import Papers.arxiv_2103_16786.KLSublevel
public import Papers.arxiv_2103_16786.PerfectWCSI
public import Papers.arxiv_2103_16786.SystemModel

/-!
# Robust Covert Beamforming Design for Imperfect WCSI

Formalization of Sections IV-A and IV-B of Ma et al. (`arXiv:2103.16786v1`,
"Proposed Robust Covert Transmission for Imperfect WCSI"):

1. **Quadratic Expansion in $\Delta\mathbf{h}_w$** (`Robust_covert.tex:849-854`):
   definitions of $\widehat{\mathbf{W}}_1$ and $\widetilde{\mathbf{W}}_1$ and exact reduction
   of $(\hat{\mathbf{h}}_w + \Delta\mathbf{h}_w)^H \mathbf{M}
   (\hat{\mathbf{h}}_w + \Delta\mathbf{h}_w)$ to `Matrix.complexInhomogQuad`.
2. **Lemma 2 (Complex $\mathcal{S}$-Procedure)** (`Robust_covert.tex:883-899`):
   exact Slater equivalence `sProcedure_complex_iff` via `Matrix.complex_sLemma_inhomog_lmi_iff`,
   unconditional LMI sufficiency `sProcedure_lmi_implies`, and sharpness counterexample
   `sProcedure_missing_slater_counterexample` when Slater's condition is omitted.
3. **LMI Reformulations, Conservative SDR Soundness, and Algorithm 2** (`Robust_covert.tex:807-815`,
   `Robust_covert.tex:905-952`):
   exact equivalence of semi-infinite ellipsoidal constraints to $(N+1) \times (N+1)$ LMIs,
   lift from `IsRobustCovertFeasible` to `IsRobustSdrFeasible`, robust covertness soundness for
   rank-one solutions, reverse-KL LMI characterization (`Robust_covert.tex:960-968`), bisection
   convergence via `bisectionRun`, and a non-degenerate $N = 3$ feasibility witness.

## Main declarations

- `robustLowerMat`, `robustUpperMat`, `quadFormTrace_add_eq_complexInhomogQuad`: quadratic
  expansion of shifted Hermitian forms in $\Delta\mathbf{h}_w$.
- `sProcedure_complex_iff`, `sProcedure_lmi_implies`, `sProcedure_missing_slater_counterexample`:
  Lemma 2 (Complex $\mathcal{S}$-Procedure) and missing-Slater counterexample.
- `robustLowerLMI`, `robustUpperLMI`, `robustLowerLMI_iff`, `robustUpperLMI_iff`: LMI
  reformulations of `Robust_covert.tex:849-854`.
- `IsRobustCovertFeasible`, `IsRobustSdrFeasible`, `isRobustCovertFeasible_implies_sdr`,
  `robustSdrFeasible_klDiv_le`, `robustRankOne_covert_guarantee`: robust problem
  (`Robust_covert.tex:807-815`), conservative SDR (`Robust_covert.tex:919-922`), and robust
  covertness guarantees.
- `reverseKL_lmi_iff`: LMI characterization for reverse KL constraint
  (`Robust_covert.tex:960-968`).
- `bisectionRun_robustSdr_contains_feasible`, `exists_robustSdrFeasible_witness`: Algorithm 2
  bisection bracket invariant and non-degenerate $N = 3$ witness.

## Source correspondence

- `Robust_covert.tex`, Section IV-A (`Robust_covert.tex:801-952`).
- `Robust_covert.tex`, Section IV-B (`Robust_covert.tex:957-980`).

## Formalization Notes

Lemma 2 (`Robust_covert.tex:883-899`) omits Slater's strict feasibility assumption
$\exists x_0,\; f_1(x_0) < 0$ (witnessed by `sProcedure_missing_slater_counterexample`), which
holds automatically at $\Delta\mathbf{h}_w = \mathbf{0}$ since $v_w > 0$; the quadratic
inequalities (`Robust_covert.tex:850-853`) omit $\mathrm{Re}\{\cdot\}$ in the cross term.
See `README.md#formalization-notes`.
-/

public section

open scoped ComplexOrder ENNReal Matrix

namespace Papers.arxiv_2103_16786

open MeasureTheory ProbabilityTheory InformationTheory Real

/-! ### 1. Quadratic Expansion in $\Delta\mathbf{h}_w$ (`Robust_covert.tex:850-853`) -/

section QuadraticExpansion

variable {N : ℕ}

/-- Auxiliary matrix $\widehat{\mathbf{W}}_1 = \mathbf{W}_b + \mathbf{W}_{c,1} -
\bar{a}\mathbf{w}_{c,0}\mathbf{w}_{c,0}^H$ for the lower KL constraint
(`Robust_covert.tex:844-851`). -/
@[expose]
noncomputable def robustLowerMat (Wb Wc1 : Matrix (Fin N) (Fin N) ℂ) (wc0 : Fin N → ℂ)
    (aBar : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Wb + Wc1 - (aBar : ℂ) • Matrix.vecMulVec wc0 (star wc0)

/-- Definitional expansion of `robustLowerMat`. -/
lemma robustLowerMat_def (Wb Wc1 : Matrix (Fin N) (Fin N) ℂ) (wc0 : Fin N → ℂ) (aBar : ℝ) :
    robustLowerMat Wb Wc1 wc0 aBar = Wb + Wc1 - (aBar : ℂ) • Matrix.vecMulVec wc0 (star wc0) :=
  rfl

/-- Auxiliary matrix $\widetilde{\mathbf{W}}_1 = \mathbf{W}_{c,1} + \mathbf{W}_b -
\bar{b}\mathbf{w}_{c,0}\mathbf{w}_{c,0}^H$ for the upper KL constraint
(`Robust_covert.tex:844-852`). -/
@[expose]
noncomputable def robustUpperMat (Wb Wc1 : Matrix (Fin N) (Fin N) ℂ) (wc0 : Fin N → ℂ)
    (bBar : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Wc1 + Wb - (bBar : ℂ) • Matrix.vecMulVec wc0 (star wc0)

/-- Definitional expansion of `robustUpperMat`. -/
lemma robustUpperMat_def (Wb Wc1 : Matrix (Fin N) (Fin N) ℂ) (wc0 : Fin N → ℂ) (bBar : ℝ) :
    robustUpperMat Wb Wc1 wc0 bBar = Wc1 + Wb - (bBar : ℂ) • Matrix.vecMulVec wc0 (star wc0) :=
  rfl

private lemma isHermitian_real_smul_vecMulVec_self_star (w : Fin N → ℂ) (r : ℝ) :
    ((r : ℂ) • Matrix.vecMulVec w (star w)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm, mul_left_comm]
  ring

/-- `robustLowerMat` is Hermitian whenever `Wb` and `Wc1` are Hermitian. -/
lemma IsHermitian.robustLowerMat {Wb Wc1 : Matrix (Fin N) (Fin N) ℂ}
    (hWb : Wb.IsHermitian) (hWc1 : Wc1.IsHermitian) (wc0 : Fin N → ℂ) (aBar : ℝ) :
    (robustLowerMat Wb Wc1 wc0 aBar).IsHermitian :=
  (hWb.add hWc1).sub (isHermitian_real_smul_vecMulVec_self_star wc0 aBar)

/-- `robustUpperMat` is Hermitian whenever `Wb` and `Wc1` are Hermitian. -/
lemma IsHermitian.robustUpperMat {Wb Wc1 : Matrix (Fin N) (Fin N) ℂ}
    (hWb : Wb.IsHermitian) (hWc1 : Wc1.IsHermitian) (wc0 : Fin N → ℂ) (bBar : ℝ) :
    (robustUpperMat Wb Wc1 wc0 bBar).IsHermitian :=
  (hWc1.add hWb).sub (isHermitian_real_smul_vecMulVec_self_star wc0 bBar)

/-- Exact quadratic expansion of $(\hat{\mathbf{h}}_w + \Delta\mathbf{h}_w)^H \mathbf{M}
(\hat{\mathbf{h}}_w + \Delta\mathbf{h}_w)$ into `Matrix.complexInhomogQuad` for any Hermitian
matrix $\mathbf{M}$. -/
theorem quadFormTrace_add_eq_complexInhomogQuad {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (hwHat dhw : Fin N → ℂ) :
    quadFormTrace (hwHat + dhw) M =
      Matrix.complexInhomogQuad M (M *ᵥ hwHat) (quadFormTrace hwHat M) dhw := by
  rw [quadFormTrace_def, Matrix.complexInhomogQuad_apply, quadFormTrace_def]
  have hmul : M *ᵥ (hwHat + dhw) = M *ᵥ hwHat + M *ᵥ dhw := Matrix.mulVec_add M hwHat dhw
  have hstar : star (hwHat + dhw) = star hwHat + star dhw := star_add hwHat dhw
  rw [hmul, hstar, dotProduct_add, add_dotProduct, add_dotProduct]
  have hcross1 : star (star dhw ⬝ᵥ M *ᵥ hwHat) = star hwHat ⬝ᵥ M *ᵥ dhw := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congrFun (congrFun hM i) j
    simp only [Matrix.conjTranspose_apply] at hij
    rw [hij]
    ring
  have hcross2 : star (star dhw ⬝ᵥ M *ᵥ hwHat) = star (M *ᵥ hwHat) ⬝ᵥ dhw := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
  have hcross1_re : (star hwHat ⬝ᵥ M *ᵥ dhw).re = (star (M *ᵥ hwHat) ⬝ᵥ dhw).re := by
    rw [← hcross1, hcross2]
  have hcross2_re : (star dhw ⬝ᵥ M *ᵥ hwHat).re = (star (M *ᵥ hwHat) ⬝ᵥ dhw).re := by
    rw [← hcross2, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re]
  linarith

/-- Quadratic expansion for $\widehat{\mathbf{W}}_1$ (`Robust_covert.tex:851`). -/
theorem quadFormTrace_add_robustLowerMat {Wb Wc1 : Matrix (Fin N) (Fin N) ℂ}
    (hWb : Wb.IsHermitian) (hWc1 : Wc1.IsHermitian) (wc0 hwHat dhw : Fin N → ℂ) (aBar : ℝ) :
    quadFormTrace (hwHat + dhw) (robustLowerMat Wb Wc1 wc0 aBar) =
      Matrix.complexInhomogQuad (robustLowerMat Wb Wc1 wc0 aBar)
        (robustLowerMat Wb Wc1 wc0 aBar *ᵥ hwHat)
        (quadFormTrace hwHat (robustLowerMat Wb Wc1 wc0 aBar)) dhw :=
  quadFormTrace_add_eq_complexInhomogQuad
    (IsHermitian.robustLowerMat hWb hWc1 wc0 aBar) hwHat dhw

/-- Quadratic expansion for $\widetilde{\mathbf{W}}_1$ (`Robust_covert.tex:852`). -/
theorem quadFormTrace_add_robustUpperMat {Wb Wc1 : Matrix (Fin N) (Fin N) ℂ}
    (hWb : Wb.IsHermitian) (hWc1 : Wc1.IsHermitian) (wc0 hwHat dhw : Fin N → ℂ) (bBar : ℝ) :
    quadFormTrace (hwHat + dhw) (robustUpperMat Wb Wc1 wc0 bBar) =
      Matrix.complexInhomogQuad (robustUpperMat Wb Wc1 wc0 bBar)
        (robustUpperMat Wb Wc1 wc0 bBar *ᵥ hwHat)
        (quadFormTrace hwHat (robustUpperMat Wb Wc1 wc0 bBar)) dhw :=
  quadFormTrace_add_eq_complexInhomogQuad
    (IsHermitian.robustUpperMat hWb hWc1 wc0 bBar) hwHat dhw

private lemma quadFormTrace_real_smul_vecMulVec (h w : Fin N → ℂ) (r : ℝ) :
    quadFormTrace h ((r : ℂ) • Matrix.vecMulVec w (star w)) = r * channelGain h w := by
  rw [quadFormTrace_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ← quadFormTrace_def, quadFormTrace_vecMulVec]

/-- Equivalence between the lifted variance ratio interval $\bar{a} \le \lambda_1 / \lambda_0 \le
\bar{b}$ and the quadratic pair (`Robust_covert.tex:850-853`) when $\sigma_w^2 > 0$. -/
theorem ratio_mem_Icc_iff_robustQuad (Wb Wc1 : Matrix (Fin N) (Fin N) ℂ)
    (wc0 hw : Fin N → ℂ) {σwSq : ℝ} (hσ : 0 < σwSq) (aBar bBar : ℝ) :
    (aBar ≤ (quadFormTrace hw Wc1 + quadFormTrace hw Wb + σwSq) / willieVarH0 hw wc0 σwSq ∧
      (quadFormTrace hw Wc1 + quadFormTrace hw Wb + σwSq) / willieVarH0 hw wc0 σwSq ≤ bBar) ↔
      σwSq * (aBar - 1) ≤ quadFormTrace hw (robustLowerMat Wb Wc1 wc0 aBar) ∧
        quadFormTrace hw (robustUpperMat Wb Wc1 wc0 bBar) ≤ σwSq * (bBar - 1) := by
  have hden : 0 < willieVarH0 hw wc0 σwSq := willieVarH0_pos hw wc0 hσ
  have hlow_id :
      quadFormTrace hw (robustLowerMat Wb Wc1 wc0 aBar) =
        quadFormTrace hw Wb + quadFormTrace hw Wc1 - aBar * channelGain hw wc0 := by
    rw [robustLowerMat_def, quadFormTrace_def, Matrix.sub_mulVec, Matrix.add_mulVec,
      dotProduct_sub, dotProduct_add, Complex.sub_re, Complex.add_re]
    simp only [← quadFormTrace_def, quadFormTrace_real_smul_vecMulVec]
  have hup_id :
      quadFormTrace hw (robustUpperMat Wb Wc1 wc0 bBar) =
        quadFormTrace hw Wc1 + quadFormTrace hw Wb - bBar * channelGain hw wc0 := by
    rw [robustUpperMat_def, quadFormTrace_def, Matrix.sub_mulVec, Matrix.add_mulVec,
      dotProduct_sub, dotProduct_add, Complex.sub_re, Complex.add_re]
    simp only [← quadFormTrace_def, quadFormTrace_real_smul_vecMulVec]
  rw [le_div_iff₀ hden, div_le_iff₀ hden, willieVarH0_def, hlow_id, hup_id]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end QuadraticExpansion

/-! ### 2. Lemma 2 (Complex $\mathcal{S}$-Procedure, `Robust_covert.tex:883-899`) -/

section ComplexSProcedure

variable {N : ℕ}

/-- **Lemma 2 (Complex $\mathcal{S}$-Procedure, Slater equivalence)**
(`Robust_covert.tex:883-899`): for complex Hermitian matrices $\mathbf{A}_1, \mathbf{A}_2$,
vectors $\mathbf{b}_1, \mathbf{b}_2$, and real constants $c_1, c_2$ satisfying Slater strict
feasibility $\exists \mathbf{x}_0,\; f_1(\mathbf{x}_0) < 0$, the implication
$f_1(\mathbf{x}) \le 0 \implies f_2(\mathbf{x}) \le 0$ holds for all $\mathbf{x} \in \mathbb{C}^N$
if and only if there exists $\eta \ge 0$ such that
$\eta \begin{bmatrix} \mathbf{A}_1 & \mathbf{b}_1 \\ \mathbf{b}_1^H & c_1 \end{bmatrix} -
\begin{bmatrix} \mathbf{A}_2 & \mathbf{b}_2 \\ \mathbf{b}_2^H & c_2 \end{bmatrix}
\succeq \mathbf{0}$. -/
theorem sProcedure_complex_iff {A₁ A₂ : Matrix (Fin N) (Fin N) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {b₁ b₂ : Fin N → ℂ} {c₁ c₂ : ℝ}
    (hSlater : ∃ x₀ : Fin N → ℂ, Matrix.complexInhomogQuad A₁ b₁ c₁ x₀ < 0) :
    (∀ x : Fin N → ℂ,
      Matrix.complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → Matrix.complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ↔
      ∃ η : ℝ, 0 ≤ η ∧
        (η • Matrix.complexHomogQuadMatrix A₁ b₁ c₁ -
          Matrix.complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef :=
  Matrix.complex_sLemma_inhomog_lmi_iff hA₁ hA₂ hSlater

/-- **Unconditional LMI sufficiency** for Lemma 2 (`Robust_covert.tex:883-899`): any multiplier
$\eta \ge 0$ satisfying the LMI implies $f_1(\mathbf{x}) \le 0 \implies f_2(\mathbf{x}) \le 0$
without Slater or Hermitian assumptions. -/
theorem sProcedure_lmi_implies {A₁ A₂ : Matrix (Fin N) (Fin N) ℂ} {b₁ b₂ : Fin N → ℂ}
    {c₁ c₂ η : ℝ} (hη : 0 ≤ η)
    (hLMI : (η • Matrix.complexHomogQuadMatrix A₁ b₁ c₁ -
      Matrix.complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef)
    (x : Fin N → ℂ) (hx : Matrix.complexInhomogQuad A₁ b₁ c₁ x ≤ 0) :
    Matrix.complexInhomogQuad A₂ b₂ c₂ x ≤ 0 :=
  Matrix.complexInhomogQuad_nonpos_of_lmi hη hLMI x hx

/-- Compiling counterexample for `README.md#formalization-notes`: when Slater's strict
feasibility hypothesis $\exists x_0,\; f_1(x_0) < 0$ is omitted from Lemma 2
(`Robust_covert.tex:883-899`), the forward direction fails even for $N = 1$ with Hermitian
$\mathbf{A}_1, \mathbf{A}_2$. -/
theorem sProcedure_missing_slater_counterexample :
    ∃ (A₁ A₂ : Matrix (Fin 1) (Fin 1) ℂ) (b₁ b₂ : Fin 1 → ℂ) (c₁ c₂ : ℝ),
      A₁.IsHermitian ∧ A₂.IsHermitian ∧
      (∀ x : Fin 1 → ℂ,
        Matrix.complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → Matrix.complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ∧
      ¬ ∃ η : ℝ, 0 ≤ η ∧
        (η • Matrix.complexHomogQuadMatrix A₁ b₁ c₁ -
          Matrix.complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef := by
  obtain ⟨A₁, A₂, b₁, b₂, c₁, c₂, hA₁, hA₂, _, himp, hno⟩ :=
    Matrix.exists_complex_sLemma_inhomog_slater_sharpness_fin_one
  exact ⟨A₁, A₂, b₁, b₂, c₁, c₂, hA₁, hA₂, himp, hno.2⟩

end ComplexSProcedure

/-! ### 3. LMI Reformulations, Conservative SDR Soundness, and Algorithm 2 -/

section RobustLMIsAndSDR

variable {N : ℕ}

/-- Left-hand side $(N+1) \times (N+1)$ Hermitian LMI matrix (`Robust_covert.tex:907-910`) for
the lower covertness constraint (Section IV-A). -/
noncomputable def robustLowerLMI (Wb Wc1 Cw : Matrix (Fin N) (Fin N) ℂ)
    (wc0 hwHat : Fin N → ℂ) (σwSq aBar vw η1 : ℝ) :
    Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℂ :=
  let W1Hat := robustLowerMat Wb Wc1 wc0 aBar
  Matrix.complexHomogQuadMatrix (W1Hat + η1 • Cw) (W1Hat *ᵥ hwHat)
    (quadFormTrace hwHat W1Hat - σwSq * (aBar - 1) - η1 * vw)

/-- Left-hand side $(N+1) \times (N+1)$ Hermitian LMI matrix (`Robust_covert.tex:911-914`) for
the upper covertness constraint (Section IV-A). -/
noncomputable def robustUpperLMI (Wb Wc1 Cw : Matrix (Fin N) (Fin N) ℂ)
    (wc0 hwHat : Fin N → ℂ) (σwSq bBar vw η2 : ℝ) :
    Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℂ :=
  let W1Tilde := robustUpperMat Wb Wc1 wc0 bBar
  Matrix.complexHomogQuadMatrix (-W1Tilde + η2 • Cw) (-(W1Tilde *ᵥ hwHat))
    (-quadFormTrace hwHat W1Tilde + σwSq * (bBar - 1) - η2 * vw)

/-- Block-sum decomposition of `robustLowerLMI` (`Robust_covert.tex:907-910`). -/
lemma robustLowerLMI_eq_add (Wb Wc1 Cw : Matrix (Fin N) (Fin N) ℂ)
    (wc0 hwHat : Fin N → ℂ) (σwSq aBar vw η1 : ℝ) :
    robustLowerLMI Wb Wc1 Cw wc0 hwHat σwSq aBar vw η1 =
      Matrix.complexHomogQuadMatrix (robustLowerMat Wb Wc1 wc0 aBar)
        (robustLowerMat Wb Wc1 wc0 aBar *ᵥ hwHat)
        (quadFormTrace hwHat (robustLowerMat Wb Wc1 wc0 aBar) - σwSq * (aBar - 1)) +
      η1 • Matrix.complexHomogQuadMatrix Cw 0 (-vw) := by
  rw [robustLowerLMI, ← Matrix.complexHomogQuadMatrix_smul, ← Matrix.complexHomogQuadMatrix_add]
  congr 1 <;> simp [sub_eq_add_neg, add_comm]

/-- Block-difference decomposition of `robustUpperLMI` (`Robust_covert.tex:911-914`). -/
lemma robustUpperLMI_eq_sub (Wb Wc1 Cw : Matrix (Fin N) (Fin N) ℂ)
    (wc0 hwHat : Fin N → ℂ) (σwSq bBar vw η2 : ℝ) :
    robustUpperLMI Wb Wc1 Cw wc0 hwHat σwSq bBar vw η2 =
      η2 • Matrix.complexHomogQuadMatrix Cw 0 (-vw) -
      Matrix.complexHomogQuadMatrix (robustUpperMat Wb Wc1 wc0 bBar)
        (robustUpperMat Wb Wc1 wc0 bBar *ᵥ hwHat)
        (quadFormTrace hwHat (robustUpperMat Wb Wc1 wc0 bBar) - σwSq * (bBar - 1)) := by
  rw [robustUpperLMI, ← Matrix.complexHomogQuadMatrix_smul, ← Matrix.complexHomogQuadMatrix_sub]
  congr 1 <;> simp [sub_eq_add_neg, add_comm]

private lemma mem_ellipsoidalUncertaintySet_iff_complexInhomogQuad
    (Cw : Matrix (Fin N) (Fin N) ℂ) (vw : ℝ) (dhw : Fin N → ℂ) :
    dhw ∈ ellipsoidalUncertaintySet Cw vw ↔
      Matrix.complexInhomogQuad Cw 0 (-vw) dhw ≤ 0 := by
  rw [mem_ellipsoidalUncertaintySet_iff, Matrix.complexInhomogQuad_apply]
  simp

private lemma ellipsoid_slater_zero (Cw : Matrix (Fin N) (Fin N) ℂ) {vw : ℝ} (hvw : 0 < vw) :
    ∃ x₀ : Fin N → ℂ, Matrix.complexInhomogQuad Cw 0 (-vw) x₀ < 0 :=
  ⟨0, by simp [hvw]⟩

/-- Unconditional LMI sufficiency for the lower ellipsoidal inequality (`Robust_covert.tex:851`):
if $\eta_1 \ge 0$ and `robustLowerLMI` is positive semidefinite, then the lower quadratic
constraint holds for every $\Delta\mathbf{h}_w \in \mathcal{E}_w$. -/
theorem robustLowerLMI_implies {Wb Wc1 Cw : Matrix (Fin N) (Fin N) ℂ}
    (hWb : Wb.IsHermitian) (hWc1 : Wc1.IsHermitian) (wc0 hwHat : Fin N → ℂ)
    {σwSq aBar vw η1 : ℝ} (hη1 : 0 ≤ η1)
    (hLMI : (robustLowerLMI Wb Wc1 Cw wc0 hwHat σwSq aBar vw η1).PosSemidef)
    {dhw : Fin N → ℂ} (hdhw : dhw ∈ ellipsoidalUncertaintySet Cw vw) :
    σwSq * (aBar - 1) ≤ quadFormTrace (hwHat + dhw) (robustLowerMat Wb Wc1 wc0 aBar) := by
  rw [robustLowerLMI_eq_add] at hLMI
  rw [mem_ellipsoidalUncertaintySet_iff_complexInhomogQuad] at hdhw
  have hquad := Matrix.complexInhomogQuad_nonneg_of_lmi hη1 hLMI dhw hdhw
  have hexp := quadFormTrace_add_robustLowerMat hWb hWc1 wc0 hwHat dhw aBar
  rw [Matrix.complexInhomogQuad_apply] at hquad hexp
  linarith

/-- Exact $\mathcal{S}$-procedure equivalence between the lower quadratic inequality
(`Robust_covert.tex:851`) over $\mathcal{E}_w$ and its LMI (`Robust_covert.tex:907-910`) when
$\mathbf{C}_w$ is Hermitian and $v_w > 0$. -/
theorem robustLowerLMI_iff {Wb Wc1 Cw : Matrix (Fin N) (Fin N) ℂ}
    (hWb : Wb.IsHermitian) (hWc1 : Wc1.IsHermitian) (hCw : Cw.IsHermitian)
    (wc0 hwHat : Fin N → ℂ) (σwSq aBar : ℝ) {vw : ℝ} (hvw : 0 < vw) :
    (∀ dhw ∈ ellipsoidalUncertaintySet Cw vw,
      σwSq * (aBar - 1) ≤ quadFormTrace (hwHat + dhw) (robustLowerMat Wb Wc1 wc0 aBar)) ↔
      ∃ η1 : ℝ, 0 ≤ η1 ∧ (robustLowerLMI Wb Wc1 Cw wc0 hwHat σwSq aBar vw η1).PosSemidef := by
  have h1 :
      (∀ dhw ∈ ellipsoidalUncertaintySet Cw vw,
        σwSq * (aBar - 1) ≤ quadFormTrace (hwHat + dhw) (robustLowerMat Wb Wc1 wc0 aBar)) ↔
      ∀ dhw : Fin N → ℂ, Matrix.complexInhomogQuad Cw 0 (-vw) dhw ≤ 0 →
        0 ≤ Matrix.complexInhomogQuad (robustLowerMat Wb Wc1 wc0 aBar)
          (robustLowerMat Wb Wc1 wc0 aBar *ᵥ hwHat)
          (quadFormTrace hwHat (robustLowerMat Wb Wc1 wc0 aBar) - σwSq * (aBar - 1)) dhw := by
    refine forall_congr' fun dhw ↦ ?_
    rw [mem_ellipsoidalUncertaintySet_iff_complexInhomogQuad]
    refine imp_congr_right fun _ ↦ ?_
    have hexp := quadFormTrace_add_robustLowerMat hWb hWc1 wc0 hwHat dhw aBar
    rw [Matrix.complexInhomogQuad_apply] at hexp ⊢
    constructor <;> intro h <;> linarith
  rw [h1, Matrix.complex_sLemma_inhomog_ge_lmi_iff hCw
    (IsHermitian.robustLowerMat hWb hWc1 wc0 aBar) (ellipsoid_slater_zero Cw hvw)]
  refine exists_congr fun η1 ↦ and_congr_right fun _ ↦ ?_
  rw [robustLowerLMI_eq_add]

/-- Unconditional LMI sufficiency for the upper ellipsoidal inequality (`Robust_covert.tex:852`):
if $\eta_2 \ge 0$ and `robustUpperLMI` is positive semidefinite, then the upper quadratic
constraint holds for every $\Delta\mathbf{h}_w \in \mathcal{E}_w$. -/
theorem robustUpperLMI_implies {Wb Wc1 Cw : Matrix (Fin N) (Fin N) ℂ}
    (hWb : Wb.IsHermitian) (hWc1 : Wc1.IsHermitian) (wc0 hwHat : Fin N → ℂ)
    {σwSq bBar vw η2 : ℝ} (hη2 : 0 ≤ η2)
    (hLMI : (robustUpperLMI Wb Wc1 Cw wc0 hwHat σwSq bBar vw η2).PosSemidef)
    {dhw : Fin N → ℂ} (hdhw : dhw ∈ ellipsoidalUncertaintySet Cw vw) :
    quadFormTrace (hwHat + dhw) (robustUpperMat Wb Wc1 wc0 bBar) ≤ σwSq * (bBar - 1) := by
  rw [robustUpperLMI_eq_sub] at hLMI
  rw [mem_ellipsoidalUncertaintySet_iff_complexInhomogQuad] at hdhw
  have hquad := Matrix.complexInhomogQuad_nonpos_of_lmi hη2 hLMI dhw hdhw
  have hexp := quadFormTrace_add_robustUpperMat hWb hWc1 wc0 hwHat dhw bBar
  rw [Matrix.complexInhomogQuad_apply] at hquad hexp
  linarith

/-- Exact $\mathcal{S}$-procedure equivalence between the upper quadratic inequality
(`Robust_covert.tex:852`) over $\mathcal{E}_w$ and its LMI (`Robust_covert.tex:911-914`) when
$\mathbf{C}_w$ is Hermitian and $v_w > 0$. -/
theorem robustUpperLMI_iff {Wb Wc1 Cw : Matrix (Fin N) (Fin N) ℂ}
    (hWb : Wb.IsHermitian) (hWc1 : Wc1.IsHermitian) (hCw : Cw.IsHermitian)
    (wc0 hwHat : Fin N → ℂ) (σwSq bBar : ℝ) {vw : ℝ} (hvw : 0 < vw) :
    (∀ dhw ∈ ellipsoidalUncertaintySet Cw vw,
      quadFormTrace (hwHat + dhw) (robustUpperMat Wb Wc1 wc0 bBar) ≤ σwSq * (bBar - 1)) ↔
      ∃ η2 : ℝ, 0 ≤ η2 ∧ (robustUpperLMI Wb Wc1 Cw wc0 hwHat σwSq bBar vw η2).PosSemidef := by
  have h1 :
      (∀ dhw ∈ ellipsoidalUncertaintySet Cw vw,
        quadFormTrace (hwHat + dhw) (robustUpperMat Wb Wc1 wc0 bBar) ≤ σwSq * (bBar - 1)) ↔
      ∀ dhw : Fin N → ℂ, Matrix.complexInhomogQuad Cw 0 (-vw) dhw ≤ 0 →
        Matrix.complexInhomogQuad (robustUpperMat Wb Wc1 wc0 bBar)
          (robustUpperMat Wb Wc1 wc0 bBar *ᵥ hwHat)
          (quadFormTrace hwHat (robustUpperMat Wb Wc1 wc0 bBar) - σwSq * (bBar - 1)) dhw ≤ 0 := by
    refine forall_congr' fun dhw ↦ ?_
    rw [mem_ellipsoidalUncertaintySet_iff_complexInhomogQuad]
    refine imp_congr_right fun _ ↦ ?_
    have hexp := quadFormTrace_add_robustUpperMat hWb hWc1 wc0 hwHat dhw bBar
    rw [Matrix.complexInhomogQuad_apply] at hexp ⊢
    constructor <;> intro h <;> linarith
  rw [h1, Matrix.complex_sLemma_inhomog_lmi_iff hCw
    (IsHermitian.robustUpperMat hWb hWc1 wc0 bBar) (ellipsoid_slater_zero Cw hvw)]
  refine exists_congr fun η2 ↦ and_congr_right fun _ ↦ ?_
  rw [robustUpperLMI_eq_sub]

/-- Feasibility predicate for the original imperfect-WCSI robust covert rate maximization problem
(`Robust_covert.tex:807-815`). -/
def IsRobustCovertFeasible (hc hwHat : Fin N → ℂ) (Cw : Matrix (Fin N) (Fin N) ℂ)
    (wc0 wc1 wb : Fin N → ℂ) (σcSq σwSq pTotal vw ε : ℝ) : Prop :=
  rateCarolH1 hc wc1 wb σcSq = rateCarolH0 hc wc0 σcSq ∧
  (∀ dhw ∈ ellipsoidalUncertaintySet Cw vw,
    klDivReal (willieVarH0 (hwHat + dhw) wc0 σwSq)
      (willieVarH1 (hwHat + dhw) wc1 wb σwSq) ≤ 2 * ε ^ 2) ∧
  vecNormSq wb + vecNormSq wc1 ≤ pTotal

/-- Feasibility predicate for the conservative semidefinite relaxation
(`Robust_covert.tex:861-872, 918-922`) of the robust covert rate maximization problem
(`Robust_covert.tex:807-815`). -/
def IsRobustSdrFeasible (hb hc hwHat : Fin N → ℂ) (Cw : Matrix (Fin N) (Fin N) ℂ)
    (wc0 : Fin N → ℂ) (σbSq σcSq σwSq pTotal vw ε rbTilde : ℝ)
    (Wb Wc1 : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  0 ≤ rbTilde ∧
  rbTilde * (quadFormTrace hb Wc1 + σbSq) ≤ quadFormTrace hb Wb ∧
  σcSq * quadFormTrace hc Wc1 =
    channelGain hc wc0 * quadFormTrace hc Wb + channelGain hc wc0 * σcSq ∧
  Wc1.trace.re + Wb.trace.re ≤ pTotal ∧
  Wc1.PosSemidef ∧
  Wb.PosSemidef ∧
  (∃ η1 : ℝ, 0 ≤ η1 ∧
    (robustLowerLMI Wb Wc1 Cw wc0 hwHat σwSq (klLowerRoot ε) vw η1).PosSemidef) ∧
  (∃ η2 : ℝ, 0 ≤ η2 ∧
    (robustUpperLMI Wb Wc1 Cw wc0 hwHat σwSq (klUpperRoot ε) vw η2).PosSemidef)

/-- Lifting a feasible beamforming pair $(\mathbf{w}_{c,1}, \mathbf{w}_b)$
(`Robust_covert.tex:807-815`) with SINR target
$0 \le \tilde{r}_b \le \frac{|\mathbf{h}_b^H \mathbf{w}_b|^2}{
|\mathbf{h}_b^H \mathbf{w}_{c,1}|^2 + \sigma_b^2}$ to rank-one covariance matrices
$\mathbf{W}_b = \mathbf{w}_b \mathbf{w}_b^H$ and $\mathbf{W}_{c,1} = \mathbf{w}_{c,1}
\mathbf{w}_{c,1}^H$ satisfies `IsRobustSdrFeasible` (`Robust_covert.tex:918-922`)
whenever $\mathbf{C}_w$ is Hermitian and $\sigma_b^2, \sigma_c^2, \sigma_w^2, v_w > 0$. -/
theorem isRobustCovertFeasible_implies_sdr {hb hc hwHat : Fin N → ℂ}
    {Cw : Matrix (Fin N) (Fin N) ℂ} (hCw : Cw.IsHermitian) {wc0 wc1 wb : Fin N → ℂ}
    {σbSq σcSq σwSq pTotal vw ε rbTilde : ℝ} (hσb : 0 < σbSq) (hσc : 0 < σcSq)
    (hσw : 0 < σwSq) (hvw : 0 < vw) (hrb0 : 0 ≤ rbTilde)
    (hrb : rbTilde ≤ channelGain hb wb / (channelGain hb wc1 + σbSq))
    (hfeas : IsRobustCovertFeasible hc hwHat Cw wc0 wc1 wb σcSq σwSq pTotal vw ε) :
    IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε rbTilde
      (Matrix.vecMulVec wb (star wb)) (Matrix.vecMulVec wc1 (star wc1)) := by
  obtain ⟨hqos, hkl, hpow⟩ := hfeas
  let Wb := Matrix.vecMulVec wb (star wb)
  let Wc1 := Matrix.vecMulVec wc1 (star wc1)
  have hWb_psd : Wb.PosSemidef := Matrix.posSemidef_vecMulVec_self_star wb
  have hWc1_psd : Wc1.PosSemidef := Matrix.posSemidef_vecMulVec_self_star wc1
  have hden_b : 0 < channelGain hb wc1 + σbSq :=
    add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1) hσb
  have hden_c : 0 < channelGain hc wb + σcSq :=
    add_pos_of_nonneg_of_pos (channelGain_nonneg hc wb) hσc
  have hsinr_c := (rateCarolH1_eq_rateCarolH0_iff hc wc0 wc1 wb hσc).mp hqos
  have hmul_c := (div_eq_div_iff hden_c.ne' hσc.ne').mp hsinr_c
  have hquad_pair : ∀ dhw ∈ ellipsoidalUncertaintySet Cw vw,
      σwSq * (klLowerRoot ε - 1) ≤
        quadFormTrace (hwHat + dhw) (robustLowerMat Wb Wc1 wc0 (klLowerRoot ε)) ∧
      quadFormTrace (hwHat + dhw) (robustUpperMat Wb Wc1 wc0 (klUpperRoot ε)) ≤
        σwSq * (klUpperRoot ε - 1) := by
    intro dhw hdhw
    have hkl' := (klDivReal_willie_le_iff (hwHat + dhw) wc0 wc1 wb hσw ε).mp (hkl dhw hdhw)
    refine (ratio_mem_Icc_iff_robustQuad Wb Wc1 wc0 (hwHat + dhw) hσw
      (klLowerRoot ε) (klUpperRoot ε)).mp ?_
    simpa [Wb, Wc1, quadFormTrace_vecMulVec, willieVarH1_def] using hkl'
  refine ⟨hrb0, ?_, ?_, ?_, hWc1_psd, hWb_psd, ?_, ?_⟩
  · simp only [quadFormTrace_vecMulVec]
    exact (le_div_iff₀ hden_b).mp hrb
  · simp only [quadFormTrace_vecMulVec]
    linarith
  · rw [trace_vecMulVec_self_star, trace_vecMulVec_self_star]
    linarith
  · exact (robustLowerLMI_iff hWb_psd.isHermitian hWc1_psd.isHermitian hCw wc0 hwHat σwSq
      (klLowerRoot ε) hvw).mp fun dhw hdhw ↦ (hquad_pair dhw hdhw).1
  · exact (robustUpperLMI_iff hWb_psd.isHermitian hWc1_psd.isHermitian hCw wc0 hwHat σwSq
      (klUpperRoot ε) hvw).mp fun dhw hdhw ↦ (hquad_pair dhw hdhw).2

/-- Feasibility of the conservative SDR problem (`Robust_covert.tex:918-922`) is antitone in the
target SINR threshold $\tilde{r}_b \ge 0$: any solution feasible at $\tilde{r}_{b,2}$ remains
feasible at $0 \le \tilde{r}_{b,1} \le \tilde{r}_{b,2}$ whenever $\sigma_b^2 \ge 0$. -/
theorem IsRobustSdrFeasible.mono_rbTilde {hb hc hwHat : Fin N → ℂ}
    {Cw : Matrix (Fin N) (Fin N) ℂ} {wc0 : Fin N → ℂ}
    {σbSq σcSq σwSq pTotal vw ε rb1 rb2 : ℝ} {Wb Wc1 : Matrix (Fin N) (Fin N) ℂ}
    (hσb : 0 ≤ σbSq) (hrb1 : 0 ≤ rb1) (hrb : rb1 ≤ rb2)
    (hfeas : IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε rb2 Wb Wc1) :
    IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε rb1 Wb Wc1 := by
  obtain ⟨_, hsinr, hqos, hpow, hWc1, hWb, hlmi1, hlmi2⟩ := hfeas
  refine ⟨hrb1, ?_, hqos, hpow, hWc1, hWb, hlmi1, hlmi2⟩
  have hden : 0 ≤ quadFormTrace hb Wc1 + σbSq :=
    add_nonneg (quadFormTrace_nonneg hb hWc1) hσb
  exact le_trans (mul_le_mul_of_nonneg_right hrb hden) hsinr

/-- **Conservative SDR KL Soundness (`Robust_covert.tex:830-832, 918-922`)**: any matrix pair
$(\mathbf{W}_b, \mathbf{W}_{c,1})$ feasible for the conservative SDR guarantees that the lifted
Gaussian KL divergence satisfies $D(p_0 \| p_1) \le 2\varepsilon^2$ uniformly over all channel
errors $\Delta\mathbf{h}_w \in \mathcal{E}_w$. -/
theorem robustSdrFeasible_klDiv_le {hb hc hwHat : Fin N → ℂ}
    {Cw : Matrix (Fin N) (Fin N) ℂ} {wc0 : Fin N → ℂ}
    {σbSq σcSq σwSq pTotal vw ε rbTilde : ℝ} (hσw : 0 < σwSq)
    {Wb Wc1 : Matrix (Fin N) (Fin N) ℂ}
    (hfeas : IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε rbTilde Wb Wc1)
    {dhw : Fin N → ℂ} (hdhw : dhw ∈ ellipsoidalUncertaintySet Cw vw) :
    klDivReal (willieVarH0 (hwHat + dhw) wc0 σwSq)
      (quadFormTrace (hwHat + dhw) Wc1 + quadFormTrace (hwHat + dhw) Wb + σwSq) ≤
      2 * ε ^ 2 := by
  obtain ⟨_, _, _, _, hWc1, hWb, ⟨η1, hη1, hlmi1⟩, ⟨η2, hη2, hlmi2⟩⟩ := hfeas
  have hlow := robustLowerLMI_implies hWb.isHermitian hWc1.isHermitian wc0 hwHat hη1 hlmi1 hdhw
  have hup := robustUpperLMI_implies hWb.isHermitian hWc1.isHermitian wc0 hwHat hη2 hlmi2 hdhw
  have hratio := (ratio_mem_Icc_iff_robustQuad Wb Wc1 wc0 (hwHat + dhw) hσw
    (klLowerRoot ε) (klUpperRoot ε)).mpr ⟨hlow, hup⟩
  have hlam1_pos :
      0 < quadFormTrace (hwHat + dhw) Wc1 + quadFormTrace (hwHat + dhw) Wb + σwSq := by
    linarith [quadFormTrace_nonneg (hwHat + dhw) hWc1, quadFormTrace_nonneg (hwHat + dhw) hWb]
  exact (klDivReal_le_iff_ratio_mem_Icc ε
    (willieVarH0_pos (hwHat + dhw) wc0 hσw) hlam1_pos).mpr hratio

/-- **Main Robust Covertness Theorem (`Robust_covert.tex:807-815, 918-922`)**: if a feasible
solution $(\mathbf{W}_b, \mathbf{W}_{c,1})$ of the conservative SDR has rank-one factors
$\mathbf{W}_b = \mathbf{w}_b \mathbf{w}_b^H$ and
$\mathbf{W}_{c,1} = \mathbf{w}_{c,1} \mathbf{w}_{c,1}^H$
(as guaranteed when $\mathrm{rank}(\mathbf{W}_b) = \mathrm{rank}(\mathbf{W}_{c,1}) = 1$ via
`exists_vec_outerSelf_of_posSemidef_rank_one`), then $(\mathbf{w}_b, \mathbf{w}_{c,1})$ satisfies
`IsRobustCovertFeasible`, Bob's SINR bound $\tilde{r}_b$, and Willie's detection error bound
$\xi \ge 1 - \varepsilon$ uniformly over all $\Delta\mathbf{h}_w \in \mathcal{E}_w$. -/
theorem robustRankOne_covert_guarantee {hb hc hwHat : Fin N → ℂ}
    {Cw : Matrix (Fin N) (Fin N) ℂ} {wc0 wb wc1 : Fin N → ℂ}
    {σbSq σcSq σwSq pTotal vw ε rbTilde : ℝ}
    (hσb : 0 < σbSq) (hσc : 0 < σcSq) (hσw : 0 < σwSq) (hε : 0 ≤ ε)
    (hfeas : IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε rbTilde
      (Matrix.vecMulVec wb (star wb)) (Matrix.vecMulVec wc1 (star wc1))) :
    IsRobustCovertFeasible hc hwHat Cw wc0 wc1 wb σcSq σwSq pTotal vw ε ∧
    rbTilde ≤ channelGain hb wb / (channelGain hb wc1 + σbSq) ∧
    (∀ dhw ∈ ellipsoidalUncertaintySet Cw vw, ∀ {D₁ : Set (Fin 2 → ℝ)}, MeasurableSet D₁ →
      1 - ε ≤ detectionErrorProb
        (willieMeasure (willieVarH0 (hwHat + dhw) wc0 σwSq))
        (willieMeasure (willieVarH1 (hwHat + dhw) wc1 wb σwSq)) D₁) := by
  have ⟨_, hsinr, hqos, hpow, _, _, _, _⟩ := hfeas
  simp only [quadFormTrace_vecMulVec, trace_vecMulVec_self_star] at hsinr hqos hpow
  have hqos_eq : rateCarolH1 hc wc1 wb σcSq = rateCarolH0 hc wc0 σcSq := by
    rw [rateCarolH1_eq_rateCarolH0_iff hc wc0 wc1 wb hσc]
    have hden : 0 < channelGain hc wb + σcSq :=
      add_pos_of_nonneg_of_pos (channelGain_nonneg hc wb) hσc
    rw [div_eq_div_iff hden.ne' hσc.ne']
    linarith
  have hpow_le : vecNormSq wb + vecNormSq wc1 ≤ pTotal := by linarith
  have hsinr_le : rbTilde ≤ channelGain hb wb / (channelGain hb wc1 + σbSq) := by
    have hden : 0 < channelGain hb wc1 + σbSq :=
      add_pos_of_nonneg_of_pos (channelGain_nonneg hb wc1) hσb
    exact (le_div_iff₀ hden).mpr hsinr
  have hkl : ∀ dhw ∈ ellipsoidalUncertaintySet Cw vw,
      klDivReal (willieVarH0 (hwHat + dhw) wc0 σwSq)
        (willieVarH1 (hwHat + dhw) wc1 wb σwSq) ≤ 2 * ε ^ 2 := by
    intro dhw hdhw
    have h1 := robustSdrFeasible_klDiv_le hσw hfeas hdhw
    simpa [quadFormTrace_vecMulVec, willieVarH1_def] using h1
  refine ⟨⟨hqos_eq, hkl, hpow_le⟩, hsinr_le, fun dhw hdhw {D₁} hD₁ ↦ ?_⟩
  have h0 := willieVarH0_pos (hwHat + dhw) wc0 hσw
  have h1 := willieVarH1_pos (hwHat + dhw) wc1 wb hσw
  have htoReal :
      (klDiv (willieMeasure (willieVarH0 (hwHat + dhw) wc0 σwSq))
        (willieMeasure (willieVarH1 (hwHat + dhw) wc1 wb σwSq))).toReal ≤ 2 * ε ^ 2 := by
    rw [toReal_klDiv_willieMeasure_eq h0 h1]
    exact hkl dhw hdhw
  exact covertness_of_klDiv_le _ _ (klDiv_willieMeasure_ne_top h0 h1) hε htoReal hD₁

/-- Exact LMI characterization of the reverse KL constraint $D(p_1 \| p_0) \le 2\varepsilon^2$
over $\mathcal{E}_w$ (`Robust_covert.tex:964-977`), obtained by replacing
$(\bar{a}, \bar{b})$ with $((\bar{b}(\varepsilon))^{-1}, (\bar{a}(\varepsilon))^{-1})$. -/
theorem reverseKL_lmi_iff {Wb Wc1 Cw : Matrix (Fin N) (Fin N) ℂ}
    (hWb : Wb.PosSemidef) (hWc1 : Wc1.PosSemidef) (hCw : Cw.IsHermitian)
    (wc0 hwHat : Fin N → ℂ) {σwSq vw : ℝ} (hσw : 0 < σwSq) (hvw : 0 < vw) (ε : ℝ) :
    (∀ dhw ∈ ellipsoidalUncertaintySet Cw vw,
      klDivReal (quadFormTrace (hwHat + dhw) Wc1 + quadFormTrace (hwHat + dhw) Wb + σwSq)
        (willieVarH0 (hwHat + dhw) wc0 σwSq) ≤ 2 * ε ^ 2) ↔
      (∃ η1 : ℝ, 0 ≤ η1 ∧
        (robustLowerLMI Wb Wc1 Cw wc0 hwHat σwSq (klUpperRoot ε)⁻¹ vw η1).PosSemidef) ∧
      (∃ η2 : ℝ, 0 ≤ η2 ∧
        (robustUpperLMI Wb Wc1 Cw wc0 hwHat σwSq (klLowerRoot ε)⁻¹ vw η2).PosSemidef) := by
  rw [← robustLowerLMI_iff hWb.isHermitian hWc1.isHermitian hCw wc0 hwHat σwSq
      (klUpperRoot ε)⁻¹ hvw,
    ← robustUpperLMI_iff hWb.isHermitian hWc1.isHermitian hCw wc0 hwHat σwSq
      (klLowerRoot ε)⁻¹ hvw,
    ← forall_and]
  refine forall_congr' fun dhw ↦ ?_
  rw [← imp_and]
  refine imp_congr_right fun _ ↦ ?_
  rw [← ratio_mem_Icc_iff_robustQuad Wb Wc1 wc0 (hwHat + dhw) hσw
    (klUpperRoot ε)⁻¹ (klLowerRoot ε)⁻¹]
  have hlam0 := willieVarH0_pos (hwHat + dhw) wc0 hσw
  have hlam1 :
      0 < quadFormTrace (hwHat + dhw) Wc1 + quadFormTrace (hwHat + dhw) Wb + σwSq := by
    linarith [quadFormTrace_nonneg (hwHat + dhw) hWc1, quadFormTrace_nonneg (hwHat + dhw) hWb]
  exact klDivReal_rev_le_iff_inv_roots ε hlam0 hlam1

/-- **Algorithm 2 bisection invariant (`Robust_covert.tex:939-952`)**: any robust-SDR-feasible
SINR threshold $\tilde{r}_b^* \ge r_{b,l}^{(k)}$ lies inside the $k$-step `bisectionRun` bracket
$[r_{b,l}^{(k)}, r_{b,u}^{(k)}]$ with geometric width $\hat{r}_b / 2^k$. -/
theorem bisectionRun_robustSdr_contains_feasible {hb hc hwHat : Fin N → ℂ}
    {Cw : Matrix (Fin N) (Fin N) ℂ} {wc0 : Fin N → ℂ}
    {σbSq σcSq σwSq pTotal vw ε rbu rbStar : ℝ} (hσb : 0 ≤ σbSq) (hrbu : 0 ≤ rbu)
    (h0 : ∃ Wb Wc1, IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε 0 Wb Wc1)
    (hu : ¬∃ Wb Wc1,
      IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε rbu Wb Wc1)
    (hstar : ∃ Wb Wc1,
      IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε rbStar Wb Wc1)
    (k : ℕ) :
    let P := fun r ↦ ∃ Wb Wc1,
      IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε r Wb Wc1
    have : DecidablePred P := Classical.decPred P
    let br := bisectionRun P k (0, rbu)
    (br.fst ≤ rbStar → rbStar ≤ br.snd) ∧ br.snd - br.fst = rbu / (2 : ℝ) ^ k := by
  intro P _ br
  obtain ⟨hle, h0le, _, _, hnot_u⟩ :=
    bisectionRun_preserves_bracket P k (bracket := (0, rbu)) hrbu ⟨h0, hu⟩
  refine ⟨fun hlow ↦ ?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    obtain ⟨Wb, Wc1, hfeas_star⟩ := hstar
    have hupper_nonneg : 0 ≤ br.snd := le_trans h0le hle
    exact hnot_u ⟨Wb, Wc1, hfeas_star.mono_rbTilde hσb hupper_nonneg hgt.le⟩
  · simpa [br] using bisectionRun_width P k (0, rbu)

/-- Intended-domain joint non-vacuity witness for the original robust problem
(`Robust_covert.tex:807-815`) and conservative SDR (`Robust_covert.tex:918-922`) on $N = 3$
antennas: concrete channels, nonzero estimated Willie channel $\hat{\mathbf{h}}_w$,
positive-definite ellipsoid matrix $\mathbf{C}_w = \mathbf{I}$, error radius $v_w = 1/4 > 0$,
covertness tolerance $\varepsilon = 1$, and rank-one beamformers $(\mathbf{w}_{c,1}, \mathbf{w}_b)$
with $R_b = 1 > 0$ jointly satisfying `IsRobustCovertFeasible` and `IsRobustSdrFeasible`. -/
theorem exists_robustSdrFeasible_witness :
    ∃ (hb hc hwHat : Fin 3 → ℂ) (Cw : Matrix (Fin 3) (Fin 3) ℂ) (wc0 wc1 wb : Fin 3 → ℂ)
      (σbSq σcSq σwSq pTotal vw ε rbTilde : ℝ),
      0 < σbSq ∧ 0 < σcSq ∧ 0 < σwSq ∧ 0 < pTotal ∧ 0 < vw ∧ 0 < ε ∧ 0 < rbTilde ∧
      Cw.PosDef ∧ 0 < rateBob hb wc1 wb σbSq ∧
      IsRobustCovertFeasible hc hwHat Cw wc0 wc1 wb σcSq σwSq pTotal vw ε ∧
      IsRobustSdrFeasible hb hc hwHat Cw wc0 σbSq σcSq σwSq pTotal vw ε rbTilde
        (Matrix.vecMulVec wb (star wb)) (Matrix.vecMulVec wc1 (star wc1)) := by
  let hb : Fin 3 → ℂ := Pi.single 0 1
  let hc : Fin 3 → ℂ := Pi.single 1 1
  let hwHat : Fin 3 → ℂ := Pi.single 2 1
  let Cw : Matrix (Fin 3) (Fin 3) ℂ := 1
  let wc0 : Fin 3 → ℂ := Pi.single 1 1
  let wc1 : Fin 3 → ℂ := Pi.single 1 1
  let wb : Fin 3 → ℂ := Pi.single 0 1
  have ha_lt : klLowerRoot 1 < 1 / 2 := by
    by_contra! hle
    have hmon := strictAntiOn_klScalarFn.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨klLowerRoot_pos 1, klLowerRoot_le_one 1⟩ hle
    rw [klScalarFn_klLowerRoot, klScalarFn_def] at hmon
    have hlog : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at hmon
    linarith
  have hb_gt : 4 < klUpperRoot 1 := by
    by_contra! hle
    have hmon := strictMonoOn_klScalarFn.monotoneOn (one_le_klUpperRoot 1)
      (by norm_num) hle
    rw [klScalarFn_klUpperRoot, klScalarFn_def] at hmon
    have hlog : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    norm_num at hmon
    linarith
  have hcarol : rateCarolH1 hc wc1 wb 1 = rateCarolH0 hc wc0 1 := by
    norm_num [rateCarolH1_def, rateCarolH0_def, channelGain_def, channelInner_apply,
      Fin.sum_univ_three, hc, wc0, wc1, wb]
  have hkl : ∀ dhw ∈ ellipsoidalUncertaintySet Cw (1 / 4),
      klDivReal (willieVarH0 (hwHat + dhw) wc0 1) (willieVarH1 (hwHat + dhw) wc1 wb 1) ≤
        2 * (1 : ℝ) ^ 2 := by
    intro dhw hdhw
    have hnorm : Complex.normSq (dhw 0) + Complex.normSq (dhw 1) +
        Complex.normSq (dhw 2) ≤ 1 / 4 := by
      rw [mem_ellipsoidalUncertaintySet_iff] at hdhw
      simp only [Cw, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three, Pi.star_apply,
        Complex.star_def, Complex.conj_mul', Complex.add_re, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hdhw
      simpa only [Complex.normSq_eq_norm_sq] using hdhw
    have hd0 : 0 ≤ Complex.normSq (dhw 0) := Complex.normSq_nonneg _
    have hd1 : 0 ≤ Complex.normSq (dhw 1) := Complex.normSq_nonneg _
    have hd2 : 0 ≤ Complex.normSq (dhw 2) := Complex.normSq_nonneg _
    have hv0 : willieVarH0 (hwHat + dhw) wc0 1 = Complex.normSq (dhw 1) + 1 := by
      simp [willieVarH0_def, channelGain_def, channelInner_apply,
        hwHat, wc0, Pi.single_apply, Complex.normSq_conj]
    have hv1 : willieVarH1 (hwHat + dhw) wc1 wb 1 =
        Complex.normSq (dhw 1) + Complex.normSq (dhw 0) + 1 := by
      simp [willieVarH1_def, channelGain_def, channelInner_apply,
        hwHat, wc1, wb, Pi.single_apply, Complex.normSq_conj]
    have h0_pos : 0 < willieVarH0 (hwHat + dhw) wc0 1 := by linarith
    have h1_pos : 0 < willieVarH1 (hwHat + dhw) wc1 wb 1 := by linarith
    rw [klDivReal_le_iff_ratio_mem_Icc 1 h0_pos h1_pos, le_div_iff₀ h0_pos, div_le_iff₀ h0_pos]
    rw [hv0, hv1]
    constructor <;> nlinarith
  have hpow : vecNormSq wb + vecNormSq wc1 ≤ 4 := by
    norm_num [vecNormSq_def, Fin.sum_univ_three, wb, wc1]
  have hcov : IsRobustCovertFeasible hc hwHat Cw wc0 wc1 wb 1 1 4 (1 / 4) 1 :=
    ⟨hcarol, hkl, hpow⟩
  have hsinr : (1 : ℝ) ≤ channelGain hb wb / (channelGain hb wc1 + 1) := by
    norm_num [channelGain_def, channelInner_apply, Fin.sum_univ_three, hb, wc1, wb]
  have hsdr := isRobustCovertFeasible_implies_sdr Matrix.isHermitian_one zero_lt_one zero_lt_one
    zero_lt_one (by norm_num) zero_le_one hsinr hcov
  refine ⟨hb, hc, hwHat, Cw, wc0, wc1, wb, 1, 1, 1, 4, 1 / 4, 1, 1,
    zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    Matrix.PosDef.one, ?_, hcov, hsdr⟩
  rw [rateBob_def]
  apply Real.logb_pos (by norm_num)
  norm_num [channelGain_def, channelInner_apply, Fin.sum_univ_three, hb, wc1, wb]

end RobustLMIsAndSDR

end Papers.arxiv_2103_16786
