module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Jian Chen, Yuanwei Liu,
   Qingqing Wu, Bingtao He, Long Yang, "On the Secrecy Design of STAR-RIS assisted Uplink NOMA
   Networks", arXiv:2111.02642 (v1), https://arxiv.org/abs/2111.02642. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02642.RankRelaxation

/-!
# Appendix A KKT Rank Analysis and Rank-Two Counterexamples

Formalization of the Appendix A Karush-Kuhn-Tucker (KKT) Lagrangian and stationarity conditions
`(A-1)`–`(A-4)` for the rank-relaxed receive-beamforming subproblem `(24)`, the repaired
rank-one theorem under the corank-one condition $M - 1 \le \mathrm{rank}(\mathbf{Y}^*)$, and
explicit counterexamples showing that when the top eigenvalue of $\bm{\Lambda}$ has multiplicity
greater than $1$, KKT stationarity permits rank-$2$ solutions and a rank-$2$ feasible solution
can strictly outperform every rank-$\le 1$ feasible point.

## Main declarations

- `Papers.arxiv_2111_02642.kktLagrangian`, `Papers.arxiv_2111_02642.kktLagrangianMatrix`,
  `Papers.arxiv_2111_02642.kktLagrangianMatrix_isHermitian`,
  `Papers.arxiv_2111_02642.KktDualStationarity`: Lagrangian `(A-1)`, corrected $M \times M$
  dual matrix `(A-3)`, and KKT stationarity system `(A-2)`–`(A-3)`.
- `Papers.arxiv_2111_02642.kkt_not_posDef_of_trace_one`,
  `Papers.arxiv_2111_02642.kkt_rank_lt_dim`,
  `Papers.arxiv_2111_02642.kkt_max_eigenvalue_eq`,
  `Papers.arxiv_2111_02642.kkt_rank_one_of_corank_one`: Appendix A spectral equality
  $\rho_{\max}(\bm{\Lambda}) = \lambda$ and repaired Lemma 2 `(A-4)` under
  $M - 1 \le \mathrm{rank}(\mathbf{Y}^*)$.
- `Papers.arxiv_2111_02642.kkt_multiplicity_counterexample`,
  `Papers.arxiv_2111_02642.counterexampleChannel`,
  `Papers.arxiv_2111_02642.counterexampleFullProblem`,
  `Papers.arxiv_2111_02642.counterexamplePoint`,
  `Papers.arxiv_2111_02642.rankRelaxed_counterexample_rank_two`: $2 \times 2$ counterexamples
  exhibiting KKT multiplicity $2$ and strict rank-$2$ superiority over every rank-$\le 1$ feasible
  solution of `(24)`.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`), Section III-A
(`STAR_NOMA_PLS_arxiv.tex:364-366`, Lemma 2) and Appendix A
(`STAR_NOMA_PLS_arxiv.tex:884-923`, eqs. `(A-1)`–`(A-4)`).

## Formalization Notes

1. `STAR_NOMA_PLS_arxiv.tex:911-918` (eq. `(A-3)`): the printed formula for $\bm{\Lambda}$
   omits the outer $\mathbf{q}_\rho (\cdot) \mathbf{q}_\rho^H$ conjugation on the
   $2(\mathbf{q}_\rho^H \widetilde{\mathbf{W}} \mathbf{q}_\rho \pm
   \widetilde{\mathbf{U}}_{\mathrm{t}/\mathrm{r}})^H$ terms, producing an $N \times N$ vs.
   $M \times M$ dimension mismatch whenever $M \neq N$. `kktLagrangianMatrix` restores the
   well-typed $M \times M$ Hermitian form.
2. `STAR_NOMA_PLS_arxiv.tex:364-366, 918` (Lemma 2 and Appendix A): the claim that any optimal
   receive beamforming matrix $\mathbf{W}^*$ of `(24)` satisfies $\mathrm{rank}(\mathbf{W}^*) = 1$
   deduces $M - 1 \le \mathrm{rank}(\mathbf{Y}^*)$ solely from
   $\rho_{\max}(\bm{\Lambda}) = \lambda$. When the maximum eigenvalue of $\bm{\Lambda}$ has
   multiplicity $\ge 2$, $\mathrm{rank}(\mathbf{Y}^*) \le M - 2$ and rank-$2$ solutions can
   strictly outperform every rank-$\le 1$ feasible solution (`kkt_multiplicity_counterexample`,
   `rankRelaxed_counterexample_rank_two`).
-/

public section
noncomputable section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2111_02642

/-! ### Appendix A KKT stationarity and repaired Lemma 2 -/

section AppendixAKkt

/-- Lagrangian `(A-1)` with respect to the receive beamforming matrix $\mathbf{W}$ for the
rank-relaxed subproblem `(24)`. -/
def kktLagrangian {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin M) (Fin M) ℂ) (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) : ℝ :=
  let qI := cascadedLegMatrixI C
  let qO := cascadedLegMatrixO C
  let AI := qIᴴ * W * qI
  let AO := qOᴴ * W * qO
  let AtI := qIᴴ * pt.Wtilde * qI
  let AtO := qOᴴ * pt.Wtilde * qO
  lam * W.trace.re +
    μI₁ * (‖AI - Ut‖ ^ 2 - 2 * ((AI + Ut) * (AtI + pt.UtTilde)ᴴ).trace.re) +
    μO₁ * (‖AO - Ur‖ ^ 2 - 2 * ((AO + Ur) * (AtO + pt.UrTilde)ᴴ).trace.re) +
    μI₂ * (‖AI + Ut‖ ^ 2 - 2 * ((AI - Ut) * (AtI - pt.UtTilde)ᴴ).trace.re) +
    μO₂ * (‖AO + Ur‖ ^ 2 - 2 * ((AO - Ur) * (AtO - pt.UrTilde)ᴴ).trace.re) -
    (Y * W).trace.re + τConst

/-- Definitional unfolding of `kktLagrangian`. -/
theorem kktLagrangian_def {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin M) (Fin M) ℂ) (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) :
    kktLagrangian C pt W Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst =
      let qI := cascadedLegMatrixI C
      let qO := cascadedLegMatrixO C
      let AI := qIᴴ * W * qI
      let AO := qOᴴ * W * qO
      let AtI := qIᴴ * pt.Wtilde * qI
      let AtO := qOᴴ * pt.Wtilde * qO
      lam * W.trace.re +
        μI₁ * (‖AI - Ut‖ ^ 2 - 2 * ((AI + Ut) * (AtI + pt.UtTilde)ᴴ).trace.re) +
        μO₁ * (‖AO - Ur‖ ^ 2 - 2 * ((AO + Ur) * (AtO + pt.UrTilde)ᴴ).trace.re) +
        μI₂ * (‖AI + Ut‖ ^ 2 - 2 * ((AI - Ut) * (AtI - pt.UtTilde)ᴴ).trace.re) +
        μO₂ * (‖AO + Ur‖ ^ 2 - 2 * ((AO - Ur) * (AtO - pt.UrTilde)ᴴ).trace.re) -
        (Y * W).trace.re + τConst := by rfl

/-- Corrected $M \times M$ dual multiplier matrix $\bm{\Lambda}$ corresponding to `(A-3)`,
restoring the outer $\mathbf{q}_\rho (\cdot) \mathbf{q}_\rho^H$ conjugation on the first
$(\mathbf{q}_\rho^H \widetilde{\mathbf{W}} \mathbf{q}_\rho \pm \widetilde{\mathbf{U}})^H$
summands omitted in print. -/
def kktLagrangianMatrix {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (μI₁ μI₂ μO₁ μO₂ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  let qI := cascadedLegMatrixI C
  let qO := cascadedLegMatrixO C
  (μI₁ : ℂ) • (qI * ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ + Utᴴ -
      qIᴴ * W * qI) * qIᴴ) +
    (μO₁ : ℂ) • (qO * ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ + Urᴴ -
      qOᴴ * W * qO) * qOᴴ) +
    (μI₂ : ℂ) • (qI * ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ -
      qIᴴ * W * qI - Utᴴ) * qIᴴ) +
    (μO₂ : ℂ) • (qO * ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ -
      qOᴴ * W * qO - Urᴴ) * qOᴴ)

/-- Definitional unfolding of `kktLagrangianMatrix`. -/
theorem kktLagrangianMatrix_def {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (μI₁ μI₂ μO₁ μO₂ : ℝ) :
    kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂ =
      let qI := cascadedLegMatrixI C
      let qO := cascadedLegMatrixO C
      (μI₁ : ℂ) • (qI * ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ + Utᴴ -
          qIᴴ * W * qI) * qIᴴ) +
        (μO₁ : ℂ) • (qO * ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ + Urᴴ -
          qOᴴ * W * qO) * qOᴴ) +
        (μI₂ : ℂ) • (qI * ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ -
          qIᴴ * W * qI - Utᴴ) * qIᴴ) +
        (μO₂ : ℂ) • (qO * ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ -
          qOᴴ * W * qO - Urᴴ) * qOᴴ) := by rfl

private lemma isHermitian_conj_mul_self {M N : ℕ} (q : Matrix (Fin M) (Fin N) ℂ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    (q * H * qᴴ).IsHermitian := by
  change (q * H * qᴴ)ᴴ = q * H * qᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH.eq, Matrix.mul_assoc]

private lemma isHermitian_conjTranspose_mul_self {M N : ℕ} (q : Matrix (Fin M) (Fin N) ℂ)
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.IsHermitian) :
    (qᴴ * W * q).IsHermitian := by
  change (qᴴ * W * q)ᴴ = qᴴ * W * q
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hW.eq, Matrix.mul_assoc]

private lemma isHermitian_real_smul {M : ℕ} (r : ℝ) {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- Hermitian symmetry of the corrected dual multiplier matrix `kktLagrangianMatrix` when
$\mathbf{W}, \mathbf{U}_{\mathrm{t}}, \mathbf{U}_{\mathrm{r}}$ are Hermitian. -/
theorem kktLagrangianMatrix_isHermitian {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) {W : Matrix (Fin M) (Fin M) ℂ}
    {Ut Ur : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian) (hUt : Ut.IsHermitian)
    (hUr : Ur.IsHermitian) (μI₁ μI₂ μO₁ μO₂ : ℝ) :
    (kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂).IsHermitian := by
  rw [kktLagrangianMatrix_def]
  let qI := cascadedLegMatrixI C
  let qO := cascadedLegMatrixO C
  have hAtI : (qIᴴ * pt.Wtilde * qI).IsHermitian :=
    isHermitian_conjTranspose_mul_self qI pt.Wtilde_psd.1
  have hAtO : (qOᴴ * pt.Wtilde * qO).IsHermitian :=
    isHermitian_conjTranspose_mul_self qO pt.Wtilde_psd.1
  have hAI : (qIᴴ * W * qI).IsHermitian := isHermitian_conjTranspose_mul_self qI hW
  have hAO : (qOᴴ * W * qO).IsHermitian := isHermitian_conjTranspose_mul_self qO hW
  have hUtH : Utᴴ.IsHermitian := by simpa [hUt.eq] using hUt
  have hUrH : Urᴴ.IsHermitian := by simpa [hUr.eq] using hUr
  have h1 : ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ + Utᴴ -
      qIᴴ * W * qI).IsHermitian := by
    have hs := isHermitian_real_smul 2 (hAtI.add pt.UtTilde_psd.1)
    rw [(hAtI.add pt.UtTilde_psd.1).eq]
    exact (hs.add hUtH).sub hAI
  have h2 : ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ + Urᴴ -
      qOᴴ * W * qO).IsHermitian := by
    have hs := isHermitian_real_smul 2 (hAtO.add pt.UrTilde_psd.1)
    rw [(hAtO.add pt.UrTilde_psd.1).eq]
    exact (hs.add hUrH).sub hAO
  have h3 : ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ -
      qIᴴ * W * qI - Utᴴ).IsHermitian := by
    have hs := isHermitian_real_smul 2 (hAtI.sub pt.UtTilde_psd.1)
    rw [(hAtI.sub pt.UtTilde_psd.1).eq]
    exact (hs.sub hAI).sub hUtH
  have h4 : ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ -
      qOᴴ * W * qO - Urᴴ).IsHermitian := by
    have hs := isHermitian_real_smul 2 (hAtO.sub pt.UrTilde_psd.1)
    rw [(hAtO.sub pt.UrTilde_psd.1).eq]
    exact (hs.sub hAO).sub hUrH
  exact (((isHermitian_real_smul μI₁ (isHermitian_conj_mul_self qI h1)).add
    (isHermitian_real_smul μO₁ (isHermitian_conj_mul_self qO h2))).add
    (isHermitian_real_smul μI₂ (isHermitian_conj_mul_self qI h3))).add
    (isHermitian_real_smul μO₂ (isHermitian_conj_mul_self qO h4))

/-- Karush-Kuhn-Tucker (KKT) dual stationarity system `(A-2)`–`(A-3)` for the receive
beamforming matrix $\mathbf{W}$. -/
def KktDualStationarity {M : ℕ} (Λ Y W : Matrix (Fin M) (Fin M) ℂ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ Λ.IsHermitian ∧ Y.PosSemidef ∧ W.PosSemidef ∧ W.trace = 1 ∧
    Y * W = 0 ∧ Y = (lam : ℂ) • 1 - Λ

/-- Definitional unfolding of `KktDualStationarity`. -/
theorem kktDualStationarity_def {M : ℕ} (Λ Y W : Matrix (Fin M) (Fin M) ℂ) (lam : ℝ) :
    KktDualStationarity Λ Y W lam =
      (0 ≤ lam ∧ Λ.IsHermitian ∧ Y.PosSemidef ∧ W.PosSemidef ∧ W.trace = 1 ∧
        Y * W = 0 ∧ Y = (lam : ℂ) • 1 - Λ) := by rfl

/-- Extract Hermitian symmetry of $\bm{\Lambda}$ from `KktDualStationarity`. -/
theorem KktDualStationarity.isHermitian {M : ℕ} {Λ Y W : Matrix (Fin M) (Fin M) ℂ} {lam : ℝ}
    (hkkt : KktDualStationarity Λ Y W lam) : Λ.IsHermitian := by
  rw [kktDualStationarity_def] at hkkt
  exact hkkt.2.1

/-- Complementary slackness $\mathbf{Y}^* \mathbf{W}^* = \mathbf{0}$ together with
$\mathrm{Tr}(\mathbf{W}^*) = 1$ prevents $\mathbf{Y}^*$ from being positive definite. -/
theorem kkt_not_posDef_of_trace_one {M : ℕ} {Y W : Matrix (Fin M) (Fin M) ℂ}
    (hYW : Y * W = 0) (htr : W.trace = 1) : ¬ Y.PosDef := by
  intro hY
  rcases hY.isUnit with ⟨u, hu⟩
  have hW0 : W = 0 := by
    have hmul : ((u⁻¹ : (Matrix (Fin M) (Fin M) ℂ)ˣ) : Matrix (Fin M) (Fin M) ℂ) *
        (Y * W) = 0 := by rw [hYW, Matrix.mul_zero]
    rw [← hu, ← Matrix.mul_assoc] at hmul
    simpa [Units.inv_mul] using hmul
  rw [hW0, Matrix.trace_zero] at htr
  exact zero_ne_one htr

/-- Complementary slackness $\mathbf{Y}^* \mathbf{W}^* = \mathbf{0}$ together with
$\mathrm{Tr}(\mathbf{W}^*) = 1$ forces $\mathrm{rank}(\mathbf{Y}^*) < M$. -/
theorem kkt_rank_lt_dim {M : ℕ} {Y W : Matrix (Fin M) (Fin M) ℂ}
    (hYW : Y * W = 0) (htr : W.trace = 1) : Y.rank < M := by
  have hWne : W ≠ 0 := by
    intro h0
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hexcol : ∃ j : Fin M, W.col j ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hWne
    ext i j
    exact congrFun (h0 j) i
  rcases hexcol with ⟨j, hj⟩
  have hker_mem : W.col j ∈ LinearMap.ker Y.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext i
    have hij := congrFun (congrFun hYW i) j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col]
      using hij
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Y.mulVecLin) := by
    by_contra h0
    have hzero : Module.finrank ℂ (LinearMap.ker Y.mulVecLin) = 0 := by omega
    rw [Module.finrank_zero_iff] at hzero
    exact hj (congrArg Subtype.val (Subsingleton.elim ⟨W.col j, hker_mem⟩ 0))
  have hrn := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  rw [Module.finrank_pi] at hrn
  change Y.rank + Module.finrank ℂ (LinearMap.ker Y.mulVecLin) = Fintype.card (Fin M) at hrn
  rw [Fintype.card_fin] at hrn
  omega

/-- Appendix A spectral equality: under `KktDualStationarity Λ Y W lam`, the maximum eigenvalue
of $\bm{\Lambda}$ equals $\lambda$. -/
theorem kkt_max_eigenvalue_eq {M : ℕ} {Λ Y W : Matrix (Fin M) (Fin M) ℂ} {lam : ℝ}
    (hkkt : KktDualStationarity Λ Y W lam) :
    (∀ i : Fin M, hkkt.isHermitian.eigenvalues i ≤ lam) ∧
      (∃ i : Fin M, hkkt.isHermitian.eigenvalues i = lam) := by
  have hΛ : Λ.IsHermitian := hkkt.isHermitian
  rw [kktDualStationarity_def] at hkkt
  have hY : Y.PosSemidef := hkkt.2.2.1
  have htr : W.trace = 1 := hkkt.2.2.2.2.1
  have hYW : Y * W = 0 := hkkt.2.2.2.2.2.1
  have hYeq : Y = (lam : ℂ) • 1 - Λ := hkkt.2.2.2.2.2.2
  have hle : ∀ i : Fin M, hΛ.eigenvalues i ≤ lam := by
    intro i
    let v : Fin M → ℂ := (hΛ.eigenvectorBasis i).ofLp
    have heig : Λ *ᵥ v = hΛ.eigenvalues i • v := hΛ.mulVec_eigenvectorBasis i
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have hn := hΛ.eigenvectorBasis.orthonormal.1 i
      have hsum : (∑ m : Fin M, ‖v m‖ ^ 2) = 1 := by
        have hsq : (∑ m : Fin M, ‖v m‖ ^ 2) = ‖hΛ.eigenvectorBasis i‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
        rw [hsq, hn, one_pow]
      simp only [dotProduct, Pi.star_apply]
      have hterm : ∀ m : Fin M, star (v m) * v m = ((‖v m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      exact_mod_cast hsum
    have hYv : Y *ᵥ v = ((lam - hΛ.eigenvalues i : ℝ) : ℂ) • v := by
      rw [hYeq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig]
      ext m
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_sub]
      ring
    have hpsd : 0 ≤ star v ⬝ᵥ (Y *ᵥ v) := Matrix.posSemidef_iff_dotProduct_mulVec.mp hY |>.2 v
    have hre : 0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re := (Complex.nonneg_iff.mp hpsd).1
    rw [hYv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re] at hre
    linarith
  refine ⟨hle, ?_⟩
  by_contra hno
  push Not at hno
  have hpos : ∀ i : Fin M, 0 < lam - hΛ.eigenvalues i := fun i ↦
    sub_pos.mpr (lt_of_le_of_ne (hle i) (hno i))
  let U : Matrix (Fin M) (Fin M) ℂ := hΛ.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hΛ.eigenvectorUnitary
  have hspec : Λ = U * Matrix.diagonal (RCLike.ofReal ∘ hΛ.eigenvalues) * Uᴴ := by
    have hs := hΛ.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
  have hYdiag : Y =
      U * Matrix.diagonal (fun i ↦ ((lam - hΛ.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hYeq, hspec]
    have h1eq : (lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        U * Matrix.diagonal (fun _ ↦ (lam : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin M ↦ (lam : ℂ)) = (lam : ℂ) • 1 := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    rw [h1eq, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 2
    ext i
    simp [Complex.ofReal_sub]
  have hD_pos :
      (Matrix.diagonal (fun i : Fin M ↦ ((lam - hΛ.eigenvalues i : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have hp := hpos i
    exact lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨hp.le, rfl⟩)
      (fun h ↦ hp.ne.symm (Complex.ofReal_injective (h.symm.trans Complex.ofReal_zero.symm)))
  have hU_inj : Function.Injective (fun v : Fin M → ℂ ↦ Matrix.vecMul v U) := by
    intro v₁ v₂ hv
    have h1 := congrArg (fun x ↦ Matrix.vecMul x Uᴴ) hv
    dsimp only at h1
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one,
      Matrix.vecMul_one] at h1
  have hY_pos : Y.PosDef := by
    rw [hYdiag]
    exact hD_pos.mul_mul_conjTranspose_same hU_inj
  exact kkt_not_posDef_of_trace_one hYW htr hY_pos

/-- Repaired Lemma 2 (`(A-4)`): under KKT dual stationarity `(A-2)`–`(A-3)` together with the
corank-one condition $M - 1 \le \mathrm{rank}(\mathbf{Y}^*)$, we have
$\mathrm{rank}(\mathbf{Y}^*) = M - 1$, $\mathrm{rank}(\mathbf{W}^*) = 1$, and
$\mathbf{W}^* = \mathbf{w}\mathbf{w}^H$ for a unit-norm receive beamformer $\mathbf{w}$. -/
theorem kkt_rank_one_of_corank_one {M : ℕ} {Λ Y W : Matrix (Fin M) (Fin M) ℂ} {lam : ℝ}
    (hkkt : KktDualStationarity Λ Y W lam) (hcorank : M - 1 ≤ Y.rank) :
    Y.rank = M - 1 ∧ W.rank = 1 ∧ ∃ w : ReceiveBeamformer M, W = beamformerLift w := by
  rw [kktDualStationarity_def] at hkkt
  have hW : W.PosSemidef := hkkt.2.2.2.1
  have htr : W.trace = 1 := hkkt.2.2.2.2.1
  have hYW : Y * W = 0 := hkkt.2.2.2.2.2.1
  have hlt : Y.rank < M := kkt_rank_lt_dim hYW htr
  have hrankY : Y.rank = M - 1 := by omega
  have hrn := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  rw [Module.finrank_pi] at hrn
  change Y.rank + Module.finrank ℂ (LinearMap.ker Y.mulVecLin) = Fintype.card (Fin M) at hrn
  rw [Fintype.card_fin] at hrn
  have hker : Module.finrank ℂ (LinearMap.ker Y.mulVecLin) = 1 := by omega
  have hspan_le : Submodule.span ℂ (Set.range W.col) ≤ LinearMap.ker Y.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext i
    have hij := congrFun (congrFun hYW i) j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col]
      using hij
  have hW_le : W.rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono hspan_le).trans_eq hker
  rcases exists_receiveBeamformer_of_posSemidef_rank_le_one hW htr hW_le with ⟨w, rfl⟩
  exact ⟨hrankY, rank_beamformerLift w, w, rfl⟩

end AppendixAKkt

/-! ### Errata 3: KKT multiplicity and rank-two counterexamples -/

section Counterexamples

private lemma rank_half_one_two :
    ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).rank = 2 := by
  have htop : LinearMap.range ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine ⟨(2 : ℂ) • v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    norm_num
  change Module.finrank ℂ ↥(LinearMap.range
    ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVecLin) = 2
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Errata 3 KKT counterexample: on $M = 2$, $\bm{\Lambda} = \mathbf{I}_2$ has top eigenvalue $1$
with multiplicity $2$, so $\lambda = 1$, $\mathbf{Y} = \mathbf{0}$, and
$\mathbf{W} = \frac{1}{2}\mathbf{I}_2$ satisfy `KktDualStationarity` while
$\mathrm{rank}(\mathbf{W}) = 2 \neq 1$. -/
theorem kkt_multiplicity_counterexample :
    let Λ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := 0
    let W : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1
    KktDualStationarity Λ Y W 1 ∧ W.rank = 2 ∧ W.rank ≠ 1 := by
  intro Λ Y W
  have hWpsd : W.PosSemidef := by
    dsimp [W]
    rw [show ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 / 2 : ℝ) • 1 by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; norm_num]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hWtr : W.trace = 1 := by
    dsimp [W]
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hkkt : KktDualStationarity Λ Y W 1 := by
    rw [kktDualStationarity_def]
    refine ⟨by norm_num, Matrix.isHermitian_one, Matrix.PosSemidef.zero, hWpsd, hWtr,
      by simp [Y], by simp [Y, Λ]⟩
  have hr : W.rank = 2 := rank_half_one_two
  exact ⟨hkkt, hr, by omega⟩

/-- Concrete non-degenerate $2 \times 2$ channel for the rank-two subproblem `(24)`
counterexample. -/
def counterexampleChannel : StarRisChannel 2 2 where
  G := 1
  hI := ![1, 1]
  hO := ![1, 1]
  hE := ![1 / 4, 1 / 4]
  noiseVar := 1
  noiseVar_pos := one_pos

@[simp] theorem counterexampleChannel_G : counterexampleChannel.G = 1 := by rfl
@[simp] theorem counterexampleChannel_hI : counterexampleChannel.hI = ![1, 1] := by rfl
@[simp] theorem counterexampleChannel_hO : counterexampleChannel.hO = ![1, 1] := by rfl
@[simp] theorem counterexampleChannel_hE : counterexampleChannel.hE = ![1 / 4, 1 / 4] := by rfl
@[simp] theorem counterexampleChannel_noiseVar : counterexampleChannel.noiseVar = 1 := by rfl

/-- Concrete full-CSI problem instance with $P_{\mathrm{I},\max} = P_{\mathrm{O},\max} = 2$. -/
def counterexampleFullProblem : FullCsiProblem 2 2 where
  channel := counterexampleChannel
  pIMax := 2
  pOMax := 2
  pIMax_pos := by norm_num
  pOMax_pos := by norm_num

@[simp] theorem counterexampleFullProblem_channel :
    counterexampleFullProblem.channel = counterexampleChannel := by rfl

private lemma unit_e0_normSq : (∑ n : Fin 2, ‖(![1, 0] : Fin 2 → ℂ) n‖ ^ 2) = 1 := by
  rw [Fin.sum_univ_two]; norm_num

private lemma unit_e1_normSq : (∑ n : Fin 2, ‖(![0, 1] : Fin 2 → ℂ) n‖ ^ 2) = 1 := by
  rw [Fin.sum_univ_two]; norm_num

/-- Concrete SCA iteration point with $\widetilde{\mathbf{W}} = \frac{1}{2}\mathbf{I}_2$,
$\widetilde{\mathbf{U}}_{\mathrm{t}} = \mathrm{diag}(1,0)$,
$\widetilde{\mathbf{U}}_{\mathrm{r}} = \mathrm{diag}(0,1)$,
$\varpi_{\mathrm{O},\mathrm{r}} = \varpi_{\mathrm{I},\mathrm{t}} = 1/3$, $\mu = 0$, and
$\tau = 10$. -/
def counterexamplePoint : ScaIterationPoint 2 2 where
  Wtilde := (1 / 2 : ℂ) • 1
  UtTilde := Matrix.diagonal ![1, 0]
  UrTilde := Matrix.diagonal ![0, 1]
  uT1 := ![1, 0]
  uR1 := ![0, 1]
  varpiOr := 1 / 3
  varpiIt := 1 / 3
  μ := 0
  τ := 10
  Wtilde_psd := by
    rw [show ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 / 2 : ℝ) • 1 by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; norm_num]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  UtTilde_psd := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  UrTilde_psd := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  uT1_normSq := unit_e0_normSq
  uR1_normSq := unit_e1_normSq
  varpiOr_pos := by norm_num
  varpiIt_pos := by norm_num
  μ_nonneg := le_rfl
  τ_pos := by norm_num

private lemma counterexample_qI : cascadedLegMatrixI counterexampleChannel = 1 := by
  rw [cascadedLegMatrixI_def, counterexampleChannel_G, counterexampleChannel_hI,
    Matrix.conjTranspose_one, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma counterexample_qO : cascadedLegMatrixO counterexampleChannel = 1 := by
  rw [cascadedLegMatrixO_def, counterexampleChannel_G, counterexampleChannel_hO,
    Matrix.conjTranspose_one, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma polarizationUpper_sub_Lower_eq {N : ℕ} (A B At Bt : Matrix (Fin N) (Fin N) ℂ) :
    polarizationUpperRhs A B At Bt - polarizationLowerRhs A B At Bt =
      2 * ‖A - At‖ ^ 2 + 2 * ‖B - Bt‖ ^ 2 := by
  rw [polarizationUpperRhs_def, polarizationLowerRhs_def]
  have hf : ∀ X : Matrix (Fin N) (Fin N) ℂ,
      ‖X‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 := fun X ↦ by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum : (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ (2 : ℝ)) =
        ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖X i j‖
    rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsub : ∀ U V : Matrix (Fin N) (Fin N) ℂ,
      ‖U‖ ^ 2 + ‖V‖ ^ 2 - 2 * (U * Vᴴ).trace.re = ‖U - V‖ ^ 2 := fun U V ↦ by
    have hpt : ∀ x y : ℂ, ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * star y).re = ‖x - y‖ ^ 2 := fun x y ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hf, hf, hf]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Matrix.sub_apply]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hpt]
  have h1 := hsub (A + B) (At + Bt)
  have h2 := hsub (A - B) (At - Bt)
  have hpar : ‖(A + B) - (At + Bt)‖ ^ 2 + ‖(A - B) - (At - Bt)‖ ^ 2 =
      2 * ‖A - At‖ ^ 2 + 2 * ‖B - Bt‖ ^ 2 := by
    have hpt : ∀ x y : ℂ, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    have ha : (A + B) - (At + Bt) = (A - At) + (B - Bt) := by abel
    have hb : (A - B) - (At - Bt) = (A - At) - (B - Bt) := by abel
    rw [ha, hb, hf, hf, hf, hf]
    simp only [Matrix.add_apply, Matrix.sub_apply]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, hpt]
  linarith

private lemma frobenius_beamformerLift_sub_half_one (w : ReceiveBeamformer 2) :
    ‖beamformerLift w - (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 1 / 2 := by
  have hf : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      ‖X‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ ^ 2 := fun X ↦ by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ ^ (2 : ℝ)) =
        ∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖X i j‖
    rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hf]
  have hnw : (∑ i : Fin 2, ‖w.vec i‖ ^ 2) = 1 := w.sum_normSq_vec
  rw [Fin.sum_univ_two] at hnw
  simp only [Fin.sum_univ_two, Matrix.sub_apply, beamformerLift_def, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue]
  norm_num
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdiag0 : ‖w.vec 0 * (starRingEnd ℂ) (w.vec 0) - 1 / 2‖ ^ 2 =
      ((w.vec 0).re ^ 2 + (w.vec 0).im ^ 2 - 1 / 2) ^ 2 := by
    have hmul : w.vec 0 * (starRingEnd ℂ) (w.vec 0) =
        (((w.vec 0).re ^ 2 + (w.vec 0).im ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_apply, ← sq, ← sq]
    rw [hmul]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im]
    ring
  have hdiag1 : ‖w.vec 1 * (starRingEnd ℂ) (w.vec 1) - 1 / 2‖ ^ 2 =
      ((w.vec 1).re ^ 2 + (w.vec 1).im ^ 2 - 1 / 2) ^ 2 := by
    have hmul : w.vec 1 * (starRingEnd ℂ) (w.vec 1) =
        (((w.vec 1).re ^ 2 + (w.vec 1).im ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_apply, ← sq, ← sq]
    rw [hmul]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im]
    ring
  have hnw' : ((w.vec 0).re ^ 2 + (w.vec 0).im ^ 2) +
      ((w.vec 1).re ^ 2 + (w.vec 1).im ^ 2) = 1 := by
    rwa [← hsq (w.vec 0), ← hsq (w.vec 1)]
  rw [hdiag0, hdiag1, mul_pow, mul_pow, hsq, hsq]
  nlinarith only [hnw']

private lemma trace_beamformerLift_mul_posSemidef_re (w : ReceiveBeamformer 2)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U.PosSemidef) {ε : ℝ} (hε : ε ≠ 0) :
    (beamformerLift w * U).trace.re ≤
      (1 + ε ^ 2) * ‖w.vec 0‖ ^ 2 * (U 0 0).re +
        (1 + 1 / ε ^ 2) * ‖w.vec 1‖ ^ 2 * (U 1 1).re := by
  let v : Fin 2 → ℂ := ![((ε : ℝ) : ℂ) * w.vec 0, ((-(1 / ε) : ℝ) : ℂ) * w.vec 1]
  have hpsd_v : 0 ≤ (star v ⬝ᵥ (U *ᵥ v)).re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_iff_dotProduct_mulVec.mp hU |>.2 v)).1
  have htr : (beamformerLift w * U).trace.re = (star w.vec ⬝ᵥ (U *ᵥ w.vec)).re := by
    rw [Matrix.trace_mul_comm, beamformerLift_def]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have h : U i j * (w.vec j * star (w.vec i)) = star (w.vec i) * (U i j * w.vec j) := by
        ring
      rw [h]
  have hH : U 1 0 = star (U 0 1) := by
    have h01 := congrFun (congrFun hU.1.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h01.symm
  have him0 : (U 0 0).im = 0 := by
    have h00 := congrFun (congrFun hU.1.eq 0) 0
    have him := congrArg Complex.im h00
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have him1 : (U 1 1).im = 0 := by
    have h11 := congrFun (congrFun hU.1.eq 1) 1
    have him := congrArg Complex.im h11
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have hsum : (star w.vec ⬝ᵥ (U *ᵥ w.vec)).re + (star v ⬝ᵥ (U *ᵥ v)).re =
      (1 + ε ^ 2) * ‖w.vec 0‖ ^ 2 * (U 0 0).re +
        (1 + 1 / ε ^ 2) * ‖w.vec 1‖ ^ 2 * (U 1 1).re := by
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      v, hH, him0, him1, hsq]
    field_simp [hε]
    ring
  linarith only [htr, hpsd_v, hsum]

private lemma dc_e0_trace_re (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.PosSemidef) :
    (Uᴴ * (1 - Matrix.vecMulVec ![1, 0] (star ![1, 0]))).trace.re = (U 1 1).re := by
  rw [hU.1.eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num

private lemma dc_e1_trace_re (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.PosSemidef) :
    (Uᴴ * (1 - Matrix.vecMulVec ![0, 1] (star ![0, 1]))).trace.re = (U 0 0).re := by
  rw [hU.1.eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num

/-- Errata 3 subproblem `(24)` counterexample: on the concrete $M = 2, N = 2$ instance
`counterexampleFullProblem` with `pI = 3/2`, `pO = 1`, `order = .indoorFirst`, and
`counterexamplePoint`, there exists a rank-two feasible solution `sol₂` achieving objective value
`3 / 2`, whereas every feasible solution with `sol.W.rank ≤ 1` has strictly smaller objective
value `< 3 / 2`. -/
theorem rankRelaxed_counterexample_rank_two :
    (∃ sol₂ : RankRelaxedSolution 2 2,
      IsRankRelaxedFeasible counterexampleFullProblem .indoorFirst (3 / 2) 1
        counterexamplePoint sol₂ ∧
      sol₂.W.rank = 2 ∧ rankRelaxedObjective counterexamplePoint sol₂ = 3 / 2) ∧
    (∀ sol : RankRelaxedSolution 2 2,
      IsRankRelaxedFeasible counterexampleFullProblem .indoorFirst (3 / 2) 1
        counterexamplePoint sol →
      sol.W.rank ≤ 1 → rankRelaxedObjective counterexamplePoint sol < 3 / 2) := by
  let prob := counterexampleFullProblem
  let pt := counterexamplePoint
  constructor
  · let sol₂ : RankRelaxedSolution 2 2 :=
      ⟨pt.UtTilde, pt.UrTilde, pt.Wtilde, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 0, 3 / 2⟩
    refine ⟨sol₂, ?_, rank_half_one_two, ?_⟩
    · rw [isRankRelaxedFeasible_def]
      have hWtr : sol₂.W.trace = 1 := by
        change ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 1
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        norm_num
      have hdiag : ∀ n : Fin 2, (sol₂.Ut n n + sol₂.Ur n n).re ≤ 1 := fun n ↦ by
        fin_cases n <;> simp [sol₂, pt, counterexamplePoint]
      have htrI : (pt.Wtilde * pt.UtTilde).trace.re = 1 / 2 := by
        change (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          Matrix.diagonal ![1, 0]).trace.re = 1 / 2
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
        simp [Matrix.trace, Fin.sum_univ_two]
      have htrO : (pt.Wtilde * pt.UrTilde).trace.re = 1 / 2 := by
        change (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          Matrix.diagonal ![0, 1]).trace.re = 1 / 2
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
        simp [Matrix.trace, Fin.sum_univ_two]
      have hLowI : 4 * sol₂.tLowI ≤ polarizationLowerRhs
          ((cascadedLegMatrixI prob.channel)ᴴ * sol₂.W * cascadedLegMatrixI prob.channel)
          sol₂.Ut
          ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
          pt.UtTilde := by
        simp only [prob, counterexampleFullProblem_channel, counterexample_qI,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [polarizationLowerRhs_self pt.Wtilde_psd.1 pt.UtTilde_psd.1, htrI]
      have hLowO : 4 * sol₂.tLowO ≤ polarizationLowerRhs
          ((cascadedLegMatrixO prob.channel)ᴴ * sol₂.W * cascadedLegMatrixO prob.channel)
          sol₂.Ur
          ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
          pt.UrTilde := by
        simp only [prob, counterexampleFullProblem_channel, counterexample_qO,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [polarizationLowerRhs_self pt.Wtilde_psd.1 pt.UrTilde_psd.1, htrO]
      have hUpI : polarizationUpperRhs
          ((cascadedLegMatrixI prob.channel)ᴴ * sol₂.W * cascadedLegMatrixI prob.channel)
          sol₂.Ut
          ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
          pt.UtTilde ≤ 4 * sol₂.tUpI := by
        simp only [prob, counterexampleFullProblem_channel, counterexample_qI,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [polarizationUpperRhs_self pt.Wtilde_psd.1 pt.UtTilde_psd.1, htrI]
      have hUpO : polarizationUpperRhs
          ((cascadedLegMatrixO prob.channel)ᴴ * sol₂.W * cascadedLegMatrixO prob.channel)
          sol₂.Ur
          ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
          pt.UrTilde ≤ 4 * sol₂.tUpO := by
        simp only [prob, counterexampleFullProblem_channel, counterexample_qO,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [polarizationUpperRhs_self pt.Wtilde_psd.1 pt.UrTilde_psd.1, htrO]
      have hSic : IsConservativeSicFeasible .indoorFirst (3 / 2) 1
          sol₂.tLowI sol₂.tUpI sol₂.tLowO sol₂.tUpO := by
        rw [isConservativeSicFeasible_def]; norm_num [sol₂]
      have hBeck : IsBeckSlackFeasible .indoorFirst (3 / 2) 1 prob.channel.noiseVar
          sol₂.tLowI sol₂.tUpI sol₂.tLowO sol₂.tUpO sol₂.φ pt.varpiOr pt.varpiIt := by
        rw [isBeckSlackFeasible_def, beckUpperApprox_def]
        norm_num [sol₂, prob, pt, counterexamplePoint]
      have hDcT : (sol₂.Utᴴ * (1 - Matrix.vecMulVec pt.uT1 (star pt.uT1))).trace.re ≤
          sol₂.varrhoT := by
        change (pt.UtTildeᴴ * (1 - Matrix.vecMulVec ![1, 0] (star ![1, 0]))).trace.re ≤ 0
        rw [dc_e0_trace_re pt.UtTilde pt.UtTilde_psd]
        simp [pt, counterexamplePoint]
      have hDcR : (sol₂.Urᴴ * (1 - Matrix.vecMulVec pt.uR1 (star pt.uR1))).trace.re ≤
          sol₂.varrhoR := by
        change (pt.UrTildeᴴ * (1 - Matrix.vecMulVec ![0, 1] (star ![0, 1]))).trace.re ≤ 0
        rw [dc_e1_trace_re pt.UrTilde pt.UrTilde_psd]
        simp [pt, counterexamplePoint]
      have h24c : sol₂.ξ ≤ 1 + sol₂.φ - pt.μ * (1 + SicOrder.indoorFirst.uI *
          eveSnrLiftedI prob.channel sol₂.Ut (3 / 2) +
          SicOrder.indoorFirst.uO * eveSnrLiftedO prob.channel sol₂.Ur 1) := by
        norm_num [sol₂, pt, counterexamplePoint]
      have h24d : sol₂.ξ ≤ 1 +
          SicOrder.indoorFirst.uI * (1 * sol₂.tLowO / prob.channel.noiseVar) +
          SicOrder.indoorFirst.uO * ((3 / 2) * sol₂.tLowI / prob.channel.noiseVar) -
          pt.μ * (1 + SicOrder.indoorFirst.uI * eveSnrLiftedO prob.channel sol₂.Ur 1 +
            SicOrder.indoorFirst.uO * eveSnrLiftedI prob.channel sol₂.Ut (3 / 2)) := by
        norm_num [sol₂, pt, prob, counterexamplePoint]
      exact ⟨hWtr, hdiag, pt.Wtilde_psd, pt.UtTilde_psd, pt.UrTilde_psd, hLowI, hLowO, hUpI, hUpO,
        hSic, hBeck, hDcT, hDcR, h24c, h24d, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · rw [rankRelaxedObjective_def]; norm_num [sol₂]
  · intro sol hfeas hW_rank
    by_contra hge
    push Not at hge
    rw [rankRelaxedObjective_def] at hge
    rw [isRankRelaxedFeasible_def] at hfeas
    rcases hfeas with ⟨hWtr, hdiag, hWpsd, hUtpsd, hUrpsd, hLowI, hLowO, _, hUpO,
      _, hBeck, hDcT, hDcR, h24c, h24d, hφ0, hϱT0, hϱR0, hξ0⟩
    simp only [counterexampleFullProblem_channel, counterexample_qI, counterexample_qO,
      Matrix.conjTranspose_one, Matrix.mul_one,
      counterexampleChannel_noiseVar, div_one, SicOrder.uI_indoorFirst, SicOrder.uO_indoorFirst,
      one_mul, zero_mul, add_zero] at hLowI hLowO hUpO h24c h24d
    have hμ0 : pt.μ = 0 := rfl
    have hτ10 : pt.τ = 10 := rfl
    rw [hμ0, zero_mul, sub_zero] at h24c h24d
    rw [hτ10] at hge
    set δ : ℝ := sol.varrhoT + sol.varrhoR with hδ_def
    set s : ℝ := sol.ξ - 3 / 2 with hs_def
    have hδ0 : 0 ≤ δ := add_nonneg hϱT0 hϱR0
    have h10δ : 10 * δ ≤ s := by linarith only [hge, hδ_def, hs_def]
    have hs0 : 0 ≤ s := by linarith only [hδ0, h10δ]
    have hφ_lb : 1 / 2 + s ≤ sol.φ := by linarith only [h24c, hs_def]
    have htLowO_lb : 1 / 2 + s ≤ sol.tLowO := by linarith only [h24d, hs_def]
    rcases exists_receiveBeamformer_of_posSemidef_rank_le_one hWpsd hWtr hW_rank with ⟨w, hWeq⟩
    have hgap : 1 / 4 ≤ sol.tUpO - sol.tLowO := by
      have hdiff := polarizationUpper_sub_Lower_eq sol.W sol.Ur pt.Wtilde pt.UrTilde
      have hnormW : ‖sol.W - pt.Wtilde‖ ^ 2 = 1 / 2 := by
        rw [hWeq]
        exact frobenius_beamformerLift_sub_half_one w
      have hUr_nn : 0 ≤ ‖sol.Ur - pt.UrTilde‖ ^ 2 := sq_nonneg _
      linarith only [hLowO, hUpO, hdiff, hnormW, hUr_nn]
    have htUpO_lb : 3 / 4 + s ≤ sol.tUpO := by linarith only [htLowO_lb, hgap]
    have hbeck' : ((sol.tUpO + 1) ^ 2 / 3 + 3 * sol.φ ^ 2) / 2 ≤ (3 / 2) * sol.tLowI := by
      simp only [isBeckSlackFeasible_def, beckUpperApprox_def,
        counterexampleFullProblem_channel, counterexampleChannel_noiseVar,
        counterexamplePoint] at hBeck
      linarith only [hBeck]
    have hsq1 : (7 / 4 + s) ^ 2 ≤ (sol.tUpO + 1) ^ 2 := by
      have h74 : 0 ≤ 7 / 4 + s := by linarith only [hs0]
      nlinarith only [htUpO_lb, h74]
    have hsq2 : (1 / 2 + s) ^ 2 ≤ sol.φ ^ 2 := by
      have h12 : 0 ≤ 1 / 2 + s := by linarith only [hs0]
      nlinarith only [hφ_lb, h12]
    have htLowI_lb : 85 / 144 + 25 / 18 * s + 10 / 9 * s ^ 2 ≤ sol.tLowI := by
      linarith only [hbeck', hsq1, hsq2]
    have hsum_lb : 157 / 144 + 43 / 18 * s + 10 / 9 * s ^ 2 ≤ sol.tLowI + sol.tLowO := by
      linarith only [htLowI_lb, htLowO_lb]
    have htLowI_tr : sol.tLowI ≤ (sol.W * sol.Ut).trace.re :=
      le_trace_re_of_polarizationLowerRhs hWpsd.1 hUtpsd.1 hLowI
    have htLowO_tr : sol.tLowO ≤ (sol.W * sol.Ur).trace.re :=
      le_trace_re_of_polarizationLowerRhs hWpsd.1 hUrpsd.1 hLowO
    have hUt_diag11 : (sol.Ut 1 1).re ≤ sol.varrhoT := by
      have hDcT' : (sol.Utᴴ * (1 - Matrix.vecMulVec ![1, 0] (star ![1, 0]))).trace.re ≤
          sol.varrhoT := hDcT
      rwa [dc_e0_trace_re sol.Ut hUtpsd] at hDcT'
    have hUr_diag00 : (sol.Ur 0 0).re ≤ sol.varrhoR := by
      have hDcR' : (sol.Urᴴ * (1 - Matrix.vecMulVec ![0, 1] (star ![0, 1]))).trace.re ≤
          sol.varrhoR := hDcR
      rwa [dc_e1_trace_re sol.Ur hUrpsd] at hDcR'
    have hUt_nn0 : 0 ≤ (sol.Ut 0 0).re := (Complex.nonneg_iff.mp (hUtpsd.diag_nonneg (i := 0))).1
    have hUr_nn0 : 0 ≤ (sol.Ur 0 0).re := (Complex.nonneg_iff.mp (hUrpsd.diag_nonneg (i := 0))).1
    have hUt_nn1 : 0 ≤ (sol.Ut 1 1).re := (Complex.nonneg_iff.mp (hUtpsd.diag_nonneg (i := 1))).1
    have hUr_nn1 : 0 ≤ (sol.Ur 1 1).re := (Complex.nonneg_iff.mp (hUrpsd.diag_nonneg (i := 1))).1
    have hUt_diag00 : (sol.Ut 0 0).re ≤ 1 := by
      have hd0 := hdiag 0; rw [Complex.add_re] at hd0; linarith only [hd0, hUr_nn0]
    have hUr_diag11 : (sol.Ur 1 1).re ≤ 1 := by
      have hd1 := hdiag 1; rw [Complex.add_re] at hd1; linarith only [hd1, hUt_nn1]
    have hw_sum : ‖w.vec 0‖ ^ 2 + ‖w.vec 1‖ ^ 2 = 1 := by
      have h := w.sum_normSq_vec; rwa [Fin.sum_univ_two] at h
    have hw0_le : ‖w.vec 0‖ ^ 2 ≤ 1 := by linarith only [hw_sum, sq_nonneg ‖w.vec 1‖]
    have hw1_le : ‖w.vec 1‖ ^ 2 ≤ 1 := by linarith only [hw_sum, sq_nonneg ‖w.vec 0‖]
    have hboundI : sol.tLowI ≤ (17 / 16) * ‖w.vec 0‖ ^ 2 + 17 * sol.varrhoT := by
      have htr := trace_beamformerLift_mul_posSemidef_re w hUtpsd (by norm_num : (1 / 4 : ℝ) ≠ 0)
      rw [← hWeq] at htr
      have ht1 : (1 + (1 / 4 : ℝ) ^ 2) * ‖w.vec 0‖ ^ 2 * (sol.Ut 0 0).re ≤
          (17 / 16) * ‖w.vec 0‖ ^ 2 := by
        nlinarith only [hUt_diag00, sq_nonneg ‖w.vec 0‖]
      have ht2 : (1 + 1 / (1 / 4 : ℝ) ^ 2) * ‖w.vec 1‖ ^ 2 * (sol.Ut 1 1).re ≤
          17 * sol.varrhoT := by
        have h1 : ‖w.vec 1‖ ^ 2 * (sol.Ut 1 1).re ≤ 1 * sol.varrhoT := by
          nlinarith only [hw1_le, hUt_nn1, hUt_diag11, sq_nonneg ‖w.vec 1‖]
        linarith only [h1]
      linarith only [htLowI_tr, htr, ht1, ht2]
    have hboundO : sol.tLowO ≤ 17 * sol.varrhoR + (17 / 16) * ‖w.vec 1‖ ^ 2 := by
      have htr := trace_beamformerLift_mul_posSemidef_re w hUrpsd (by norm_num : (4 : ℝ) ≠ 0)
      rw [← hWeq] at htr
      have ht1 : (1 + (4 : ℝ) ^ 2) * ‖w.vec 0‖ ^ 2 * (sol.Ur 0 0).re ≤ 17 * sol.varrhoR := by
        have h1 : ‖w.vec 0‖ ^ 2 * (sol.Ur 0 0).re ≤ 1 * sol.varrhoR := by
          nlinarith only [hw0_le, hUr_nn0, hUr_diag00, sq_nonneg ‖w.vec 0‖]
        linarith only [h1]
      have ht2 : (1 + 1 / (4 : ℝ) ^ 2) * ‖w.vec 1‖ ^ 2 * (sol.Ur 1 1).re ≤
          (17 / 16) * ‖w.vec 1‖ ^ 2 := by
        nlinarith only [hUr_diag11, sq_nonneg ‖w.vec 1‖]
      linarith only [htLowO_tr, htr, ht1, ht2]
    have hsum_ub : sol.tLowI + sol.tLowO ≤ 153 / 144 + 17 / 10 * s := by
      have h1 : sol.tLowI + sol.tLowO ≤ 17 / 16 + 17 * δ := by
        linarith only [hboundI, hboundO, hw_sum]
      linarith only [h1, h10δ]
    nlinarith only [hsum_lb, hsum_ub, hs0]

end Counterexamples

end Papers.arxiv_2111_02642
end
