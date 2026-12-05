module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Xu, Bruno Clerckx, Shiwa Chen,
   Yijie Mao, Jianyun Zhang, "Rate-Splitting Multiple Access for Multi-Antenna Joint Radar and
   Communications", arXiv:2103.07914 (v1), https://arxiv.org/abs/2103.07914, DOI:
   https://doi.org/10.1109/JSTSP.2021.3110312. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07914.Majorization
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Radar Interference Power Ratio, Interference-to-Beampattern Ratio, and Appendix Spectral Analysis

This module formalizes Sections VI-B, VI-E, and the Appendix of *Rate-Splitting Multiple Access
for Multi-Antenna Joint Radar and Communications* (`arXiv:2103.07914v1`), covering:

* Radar-sequence Interference Power Ratio ($\mathrm{IPR} = \sum_{k \in \mathcal{K}} \lvert
  \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} \rvert$) and its zero-forcing characterization.
* Interference-to-Beampattern Ratio ($\mathrm{IBR}(\theta_m)$, Eq. (34)), its closed-form
  lower-bound quantity $\mathrm{LB\text{-}IBR}(\theta_m)$ (Eq. (35)), the Appendix block-matrix
  reformulation $\mathrm{IBR}(\theta_m) = \frac{\mathbf{p}'^H \mathbf{L} \mathbf{p}'}{\mathbf{p}'^H
  \mathbf{M} \mathbf{p}'}$ (Eq. (36)), the scaled idempotence $\frac{1}{N_{\mathrm{t}}}\mathbf{M}^2
  = \mathbf{M}$ and Moore-Penrose pseudoinverse $\mathbf{M}^\dagger =
  \frac{1}{N_{\mathrm{t}}^2}\mathbf{M}$ (connected directly to canonical `Matrix.pinv`), the
  characteristic polynomial equality $\chi(\mathbf{M}^\dagger \mathbf{L}) =
  \chi(\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M})$, the spectral decomposition of
  $\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M}$ (Eq. (37)) with steering-mode
  eigenvalues $\lambda_k = \frac{1}{N_{\mathrm{t}}^2}\sum_{j \ne k} \lvert \mathbf{a}(\theta_m)^H
  \mathbf{h}_j \rvert^2$ and zero eigenvalues on $\ker(\mathbf{M})$, the sharp steering-subspace
  lower and upper bounds, and a compiling zero-forcing counterexample to the unrestricted
  inequality $\mathrm{LB\text{-}IBR}(\theta_m) \le \mathrm{IBR}(\theta_m)$.

## Main declarations

* `Papers.arxiv_2103_07914.radarInterferencePower`,
  `Papers.arxiv_2103_07914.radarInterferencePower_eq_zero_iff`,
  `Papers.arxiv_2103_07914.sinr_one_eq_zero_of_radarInterferencePower_eq_zero`: radar-sequence
  IPR and zero-forcing equivalence.
* `Papers.arxiv_2103_07914.interferenceToBeampatternRatio`,
  `Papers.arxiv_2103_07914.lbIbr`, `Papers.arxiv_2103_07914.ubIbr`,
  `Papers.arxiv_2103_07914.ibrMatrixM`, `Papers.arxiv_2103_07914.ibrMatrixL`,
  `Papers.arxiv_2103_07914.ibrMatrixMPseudoInv`,
  `Papers.arxiv_2103_07914.ibrMatrixM_eq_sum`, `Papers.arxiv_2103_07914.ibrMatrixL_eq_sum`:
  IBR, LB-IBR, UB-IBR, and Appendix block matrices $\mathbf{M}, \mathbf{L}, \mathbf{M}^\dagger$.
* `Papers.arxiv_2103_07914.ibrMatrixM_mul_self`,
  `Papers.arxiv_2103_07914.ibrMatrixM_pseudoInv_identities`,
  `Papers.arxiv_2103_07914.isMoorePenroseInverse_ibrMatrixM`,
  `Papers.arxiv_2103_07914.pinv_ibrMatrixM`,
  `Papers.arxiv_2103_07914.ibrMatrixMPseudoInv_mul_ibrMatrixL_eq`,
  `Papers.arxiv_2103_07914.charpoly_pinv_ibrMatrixM_mul_ibrMatrixL`,
  `Papers.arxiv_2103_07914.ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM`,
  `Papers.arxiv_2103_07914.ibrMatrixMPseudoInv_mul_ibrMatrixL_mulVec_mode`,
  `Papers.arxiv_2103_07914.ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM_mulVec_eq_zero_of_ker`,
  `Papers.arxiv_2103_07914.lbIbr_le_projectedIbr`,
  `Papers.arxiv_2103_07914.lbIbr_le_ibr_of_inSteeringSubspace`,
  `Papers.arxiv_2103_07914.ibr_lt_lbIbr_counterexample`: Appendix spectral identities, sharp
  steering-subspace lower bound, and zero-forcing counterexample to unrestricted Eq. (35).

## Source correspondence

* Section VI-B, VI-E, and Appendix (`` Eq. (34), `` Eq. (35),
  Eqs. (36)–(37), `RS_Radcom.tex:1060-1076`, `1190-1191`, `1322-1359`): `radarInterferencePower`,
  `radarInterferencePower_eq_zero_iff`, `sinr_one_eq_zero_of_radarInterferencePower_eq_zero`,
  `interferenceToBeampatternRatio`, `lbIbr`, `ubIbr`, `privateSelectionMatrix`, `ibrMatrixM`,
  `ibrMatrixL`, `ibrMatrixMPseudoInv`, `ibrMatrixM_eq_sum`, `ibrMatrixL_eq_sum`,
  `ibr_eq_rayleighQuotient`, `ibrMatrixM_mul_self`, `ibrMatrixM_pseudoInv_identities`,
  `isMoorePenroseInverse_ibrMatrixM`, `pinv_ibrMatrixM`,
  `ibrMatrixMPseudoInv_mul_ibrMatrixL_eq`, `charpoly_pinv_ibrMatrixM_mul_ibrMatrixL`,
  `ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM`, `ibrMatrixMPseudoInv_mul_ibrMatrixL_mulVec_mode`,
  `ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM_mulVec_eq_zero_of_ker`, `lbIbr_le_projectedIbr`,
  `lbIbr_le_ibr_of_inSteeringSubspace`, `ibr_lt_lbIbr_counterexample`.

## Formalization Notes

* In Section VI-B (``, Eq. (35), `RS_Radcom.tex:1068`) and the Appendix
  (`RS_Radcom.tex:1340-1359`), the paper states that
  $\mathrm{LB\text{-}IBR}(\theta_m) \le \mathrm{IBR}(\theta_m)$ holds for general precoders
  satisfying the per-antenna power constraint by replacing $\mathbf{M}^{-1}\mathbf{L}$ in the
  Rayleigh quotient bound with $\mathbf{M}^\dagger \mathbf{L}$ and computing the nonzero
  eigenvalues of $\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M}$ on the column space
  $\mathrm{col}(\mathbf{M})$ (note also that the LHS of Eq. (37), `RS_Radcom.tex:1348-1355`,
  writes $\mathbf{M}\mathbf{L}\mathbf{M}$ while omitting the $1/N_{\mathrm{t}}^3$ scalar factor
  present on the RHS). Because $\mathbf{M}$ has rank $K < K N_{\mathrm{t}}$ for
  $N_{\mathrm{t}} \ge 2$, zero-forcing precoders satisfying the uniform per-antenna power
  constraint, full DFRC feasibility, and $\mathbf{p}'^H \mathbf{M} \mathbf{p}' > 0$ can have zero
  multiuser interference ($\mathrm{IBR}(\theta_m) = 0$) while $\mathrm{LB\text{-}IBR}(\theta_m) >
  0$ (`ibr_lt_lbIbr_counterexample`). All matrix and eigenvalue identities in the Appendix hold as
  stated (`ibrMatrixM_mul_self`, `pinv_ibrMatrixM`, `charpoly_pinv_ibrMatrixM_mul_ibrMatrixL`,
  `ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM`, `ibrMatrixMPseudoInv_mul_ibrMatrixL_mulVec_mode`),
  and the inequality $\mathrm{LB\text{-}IBR}(\theta_m) \le \mathrm{IBR}(\theta_m)$ holds sharply
  for all precoders in the steering subspace $\mathrm{col}(\mathbf{M})$
  (`lbIbr_le_ibr_of_inSteeringSubspace`) and for the steering-projected interference quotient
  (`lbIbr_le_projectedIbr`).
-/

@[expose] public section

namespace Papers.arxiv_2103_07914

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

/-! ### Section VI-B, VI-E, and Appendix: IPR, IBR, LB-IBR, and spectral decomposition -/

section IbrAnalysis

variable {N_t K : ℕ}

/-- Total interference power of the radar sequence imposed on communication users:
$\mathrm{IPR} = \sum_{k \in \mathcal{K}} \lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} \rvert$. -/
noncomputable def radarInterferencePower (h : Fin K → Fin N_t → ℂ) (p_r : Fin N_t → ℂ) : ℝ :=
  ∑ k : Fin K, ‖hermitianInner (h k) p_r‖

lemma radarInterferencePower_nonneg (h : Fin K → Fin N_t → ℂ) (p_r : Fin N_t → ℂ) :
    0 ≤ radarInterferencePower h p_r :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Zero-Forcing (ZF) characterization of the radar sequence precoder:
$\mathrm{IPR}(\mathbf{h}, \mathbf{p}_{\mathrm{r}}) = 0$ if and only if
$\mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} = 0$ for every user $k \in \mathcal{K}$. -/
@[simp]
theorem radarInterferencePower_eq_zero_iff (h : Fin K → Fin N_t → ℂ) (p_r : Fin N_t → ℂ) :
    radarInterferencePower h p_r = 0 ↔ ∀ k : Fin K, hermitianInner (h k) p_r = 0 := by
  rw [radarInterferencePower,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ norm_nonneg (hermitianInner (h k) p_r))]
  simp

/-- When the radar sequence precoder $\mathbf{p}_{\mathrm{r}}$ satisfies the Zero-Forcing condition
$\mathrm{IPR}(\mathbf{h}, \mathbf{p}_{\mathrm{r}}) = 0$, the non-SIC mode ($\delta_{\mathrm{c}} =
1$) achieves the exact same common and private SINRs as the SIC mode ($\delta_{\mathrm{c}} = 0$). -/
theorem sinr_one_eq_zero_of_radarInterferencePower_eq_zero (h : Fin K → Fin N_t → ℂ)
    {P : Matrix (Fin N_t) (Fin (K + 2)) ℂ}
    (hzf : radarInterferencePower h (radarPrecoder P) = 0) (k : Fin K) :
    commonSinr (h k) P 1 = commonSinr (h k) P 0 ∧
      privateSinr (h k) P 1 k = privateSinr (h k) P 0 k := by
  have hk0 : hermitianInner (h k) (radarPrecoder P) = 0 :=
    (radarInterferencePower_eq_zero_iff h (radarPrecoder P)).mp hzf k
  simp [commonSinr_def, privateSinr_def, commonSinrDenom_def, privateSinrDenom_def, hk0]

/-- Numerator of the Interference-to-Beampattern Ratio $\mathrm{IBR}(\theta_m)$ for SDMA-assisted
DFRC without radar sequence:
$\sum_{k \in \mathcal{K}} \sum_{j \ne k} \mathbf{h}_j^H \mathbf{p}_k \mathbf{p}_k^H
\mathbf{h}_j$. -/
def ibrNumerator (h : Fin K → Fin N_t → ℂ) (p : Fin K → Fin N_t → ℂ) : ℝ :=
  ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, Complex.normSq (hermitianInner (h j) (p k))

/-- Denominator of the Interference-to-Beampattern Ratio $\mathrm{IBR}(\theta_m)$ for SDMA-assisted
DFRC without radar sequence:
$\sum_{k \in \mathcal{K}} \mathbf{a}(\theta_m)^H \mathbf{p}_k \mathbf{p}_k^H
\mathbf{a}(\theta_m)$. -/
noncomputable def ibrDenominator (Δ θ_m : ℝ) (p : Fin K → Fin N_t → ℂ) : ℝ :=
  ∑ k : Fin K, Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (p k))

lemma ibrNumerator_nonneg (h : Fin K → Fin N_t → ℂ) (p : Fin K → Fin N_t → ℂ) :
    0 ≤ ibrNumerator h p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

lemma ibrDenominator_nonneg (Δ θ_m : ℝ) (p : Fin K → Fin N_t → ℂ) :
    0 ≤ ibrDenominator Δ θ_m p :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Interference-to-Beampattern Ratio (Eq. (34), ``):
$$\mathrm{IBR}(\theta_m) =
\frac{\sum_{k \in \mathcal{K}} \sum_{j \ne k} \mathbf{h}_j^H \mathbf{p}_k \mathbf{p}_k^H
\mathbf{h}_j}
{\sum_{k \in \mathcal{K}} \mathbf{a}(\theta_m)^H \mathbf{p}_k \mathbf{p}_k^H
\mathbf{a}(\theta_m)}.$$ -/
noncomputable def interferenceToBeampatternRatio (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ)
    (p : Fin K → Fin N_t → ℂ) : ℝ :=
  ibrNumerator h p / ibrDenominator Δ θ_m p

/-- Channel-steering alignment coefficient
$\lambda_k(\theta_m) = \frac{1}{N_{\mathrm{t}}^2}\sum_{j \ne k} \lvert \mathbf{a}(\theta_m)^H
\mathbf{h}_j \rvert^2$ representing the $k$-th nonzero eigenvalue of $\mathbf{M}^\dagger
\mathbf{L}$ in the Appendix. -/
noncomputable def ibrEigenvalue (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) (k : Fin K) : ℝ :=
  (1 / (N_t : ℝ) ^ 2) *
    ∑ j ∈ Finset.univ.erase k,
      Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (h j))

/-- Lower-Bound Interference-to-Beampattern Ratio (Eq. (35), ``):
$$\mathrm{LB\text{-}IBR}(\theta_m) =
\frac{1}{N_{\mathrm{t}}^2} \min_{k \in \mathcal{K}}
\left(\sum_{j \ne k} \lvert \mathbf{a}(\theta_m)^H \mathbf{h}_j \rvert^2\right).$$ -/
noncomputable def lbIbr [NeZero K] (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ ibrEigenvalue h Δ θ_m k

/-- Upper-Bound Interference-to-Beampattern Ratio on the steering subspace:
$$\mathrm{UB\text{-}IBR}(\theta_m) =
\frac{1}{N_{\mathrm{t}}^2} \max_{k \in \mathcal{K}}
\left(\sum_{j \ne k} \lvert \mathbf{a}(\theta_m)^H \mathbf{h}_j \rvert^2\right).$$ -/
noncomputable def ubIbr [NeZero K] (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ ibrEigenvalue h Δ θ_m k

lemma lbIbr_le_ibrEigenvalue [NeZero K] (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) (k : Fin K) :
    lbIbr h Δ θ_m ≤ ibrEigenvalue h Δ θ_m k :=
  Finset.inf'_le _ (Finset.mem_univ k)

lemma ibrEigenvalue_le_ubIbr [NeZero K] (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) (k : Fin K) :
    ibrEigenvalue h Δ θ_m k ≤ ubIbr h Δ θ_m :=
  Finset.le_sup' (fun k ↦ ibrEigenvalue h Δ θ_m k) (Finset.mem_univ k)

/-- Stacked private precoder vector $\mathbf{p}' = [\mathbf{p}_1^T, \dots, \mathbf{p}_K^T]^T \in
\mathbb{C}^{K N_{\mathrm{t}}}$ from the Appendix. -/
def stackPrivatePrecoders (p : Fin K → Fin N_t → ℂ) : Fin K × Fin N_t → ℂ :=
  fun kn ↦ p kn.1 kn.2

/-- Selection matrix $\mathbf{D}_{\mathrm{p},k}$ ($k = 1, \dots, K$) for the $K$ private precoders
in the Appendix. -/
def privateSelectionMatrix (N_t K : ℕ) (k : Fin K) :
    Matrix (Fin N_t) (Fin K × Fin N_t) ℂ :=
  Matrix.of fun n kn ↦ if kn = (k, n) then 1 else 0

@[simp]
lemma privateSelectionMatrix_mulVec (k : Fin K) (p' : Fin K × Fin N_t → ℂ) :
    privateSelectionMatrix N_t K k *ᵥ p' = fun n ↦ p' (k, n) := by
  ext n
  simp [privateSelectionMatrix, mulVec, dotProduct]

/-- Block-diagonal steering outer-product matrix
$\mathbf{M} = \sum_{k \in \mathcal{K}} \mathbf{D}_{\mathrm{p},k}^H \mathbf{a}(\theta_m)
\mathbf{a}(\theta_m)^H \mathbf{D}_{\mathrm{p},k}$ from the Appendix. -/
noncomputable def ibrMatrixM (Δ θ_m : ℝ) :
    Matrix (Fin K × Fin N_t) (Fin K × Fin N_t) ℂ :=
  Matrix.of fun kn₁ kn₂ ↦
    if kn₁.1 = kn₂.1 then
      steeringVector N_t Δ θ_m kn₁.2 * star (steeringVector N_t Δ θ_m kn₂.2)
    else 0

/-- Block-diagonal interference matrix
$\mathbf{L} = \sum_{k \in \mathcal{K}} \sum_{j \ne k} \mathbf{D}_{\mathrm{p},k}^H
\mathbf{h}_j \mathbf{h}_j^H \mathbf{D}_{\mathrm{p},k}$ from the Appendix. -/
def ibrMatrixL (h : Fin K → Fin N_t → ℂ) :
    Matrix (Fin K × Fin N_t) (Fin K × Fin N_t) ℂ :=
  Matrix.of fun kn₁ kn₂ ↦
    if kn₁.1 = kn₂.1 then
      ∑ j ∈ Finset.univ.erase kn₁.1, h j kn₁.2 * star (h j kn₂.2)
    else 0

/-- Moore-Penrose pseudoinverse $\mathbf{M}^\dagger = (1 / N_{\mathrm{t}}^2)\mathbf{M}$ of
$\mathbf{M}$ from the Appendix. -/
noncomputable def ibrMatrixMPseudoInv (Δ θ_m : ℝ) :
    Matrix (Fin K × Fin N_t) (Fin K × Fin N_t) ℂ :=
  ((1 / (N_t : ℝ) ^ 2 : ℝ) : ℂ) • ibrMatrixM Δ θ_m

theorem ibrMatrixM_isHermitian (Δ θ_m : ℝ) :
    (ibrMatrixM (N_t := N_t) (K := K) Δ θ_m).IsHermitian := by
  ext ⟨k₁, n₁⟩ ⟨k₂, n₂⟩
  simp only [ibrMatrixM, conjTranspose_apply, Matrix.of_apply]
  by_cases h : k₁ = k₂
  · subst h
    simp [mul_comm]
  · have h' : k₂ ≠ k₁ := Ne.symm h
    simp [h, h']

theorem ibrMatrixL_isHermitian (h : Fin K → Fin N_t → ℂ) :
    (ibrMatrixL h).IsHermitian := by
  ext ⟨k₁, n₁⟩ ⟨k₂, n₂⟩
  simp only [ibrMatrixL, conjTranspose_apply, Matrix.of_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [star_mul, star_star, mul_comm]
  · have hk' : k₂ ≠ k₁ := Ne.symm hk
    simp [hk, hk']

/-- Explicit block-sum representation matching `RS_Radcom.tex:1335`:
$\mathbf{M} = \sum_{k \in \mathcal{K}} \mathbf{D}_{\mathrm{p},k}^H \mathbf{a}(\theta_m)
\mathbf{a}(\theta_m)^H \mathbf{D}_{\mathrm{p},k}$. -/
theorem ibrMatrixM_eq_sum (Δ θ_m : ℝ) :
    ibrMatrixM (N_t := N_t) (K := K) Δ θ_m =
      ∑ k : Fin K,
        (privateSelectionMatrix N_t K k)ᴴ * outerProduct (steeringVector N_t Δ θ_m) *
          privateSelectionMatrix N_t K k := by
  ext ⟨k₁, n₁⟩ ⟨k₂, n₂⟩
  simp only [ibrMatrixM, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, privateSelectionMatrix, outerProduct_apply]
  have hterm (k : Fin K) :
      (∑ x : Fin N_t,
        (∑ y : Fin N_t,
          star (if (k₁, n₁) = (k, y) then (1 : ℂ) else 0) *
            (steeringVector N_t Δ θ_m y * star (steeringVector N_t Δ θ_m x))) *
        if (k₂, n₂) = (k, x) then (1 : ℂ) else 0) =
      if k₁ = k ∧ k₂ = k then
        steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)
      else 0 := by
    by_cases h1 : k₁ = k
    · by_cases h2 : k₂ = k
      · subst h1; subst h2
        simp only [true_and, ↓reduceIte, Prod.mk.injEq, and_true]
        simp only [eq_comm (a := n₁), eq_comm (a := n₂), apply_ite star, star_one, star_zero,
          ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      · simp [h1, h2]
    · simp [h1]
  simp_rw [hterm]
  by_cases h12 : k₁ = k₂
  · subst h12
    simp
  · simp only [h12, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k₁ = k
    · subst hk
      simp [Ne.symm h12]
    · simp [hk]

/-- Explicit block-sum representation matching `RS_Radcom.tex:1335`:
$\mathbf{L} = \sum_{k \in \mathcal{K}} \sum_{j \ne k} \mathbf{D}_{\mathrm{p},k}^H
\mathbf{h}_j \mathbf{h}_j^H \mathbf{D}_{\mathrm{p},k}$. -/
theorem ibrMatrixL_eq_sum (h : Fin K → Fin N_t → ℂ) :
    ibrMatrixL h =
      ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k,
        (privateSelectionMatrix N_t K k)ᴴ * outerProduct (h j) *
          privateSelectionMatrix N_t K k := by
  ext ⟨k₁, n₁⟩ ⟨k₂, n₂⟩
  simp only [ibrMatrixL, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, privateSelectionMatrix, outerProduct_apply]
  have hterm (k j : Fin K) :
      (∑ x : Fin N_t,
        (∑ y : Fin N_t,
          star (if (k₁, n₁) = (k, y) then (1 : ℂ) else 0) * (h j y * star (h j x))) *
        if (k₂, n₂) = (k, x) then (1 : ℂ) else 0) =
      if k₁ = k ∧ k₂ = k then h j n₁ * star (h j n₂) else 0 := by
    by_cases h1 : k₁ = k
    · by_cases h2 : k₂ = k
      · subst h1; subst h2
        simp only [true_and, ↓reduceIte, Prod.mk.injEq, and_true]
        simp only [eq_comm (a := n₁), eq_comm (a := n₂), apply_ite star, star_one, star_zero,
          ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      · simp [h1, h2]
    · simp [h1]
  simp_rw [hterm]
  by_cases h12 : k₁ = k₂
  · subst h12
    simp only [↓reduceIte, and_self, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ]
  · simp only [h12, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hk : k₁ = k
    · subst hk
      simp [Ne.symm h12]
    · simp [hk]

/-- Quadratic form identity $\mathbf{p}'^H \mathbf{M} \mathbf{p}' =
\sum_{k \in \mathcal{K}} \lvert \mathbf{a}(\theta_m)^H \mathbf{p}_k \rvert^2$. -/
theorem hermitianInner_ibrMatrixM_stackPrivatePrecoders (Δ θ_m : ℝ)
    (p : Fin K → Fin N_t → ℂ) :
    hermitianInner (stackPrivatePrecoders p)
        (ibrMatrixM Δ θ_m *ᵥ stackPrivatePrecoders p) =
      (ibrDenominator Δ θ_m p : ℂ) := by
  simp only [hermitianInner_apply, ibrMatrixM, mulVec, dotProduct, Matrix.of_apply,
    stackPrivatePrecoders, ibrDenominator, Complex.ofReal_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ∑ n₁ : Fin N_t, star (p k n₁) *
        ∑ k₂ : Fin K, ∑ n₂ : Fin N_t,
          (if k = k₂ then
            steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)
          else 0) * p k₂ n₂
      = ∑ n₁ : Fin N_t, star (p k n₁) *
          ∑ n₂ : Fin N_t,
            (steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)) * p k n₂ := by
        refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
        congr 1
        simp
    _ = (∑ n₁ : Fin N_t, star (p k n₁) * steeringVector N_t Δ θ_m n₁) *
        (∑ n₂ : Fin N_t, star (steeringVector N_t Δ θ_m n₂) * p k n₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ ↦ by ring
    _ = (Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (p k)) : ℂ) :=
        hermitianInner_comm_mul_self (steeringVector N_t Δ θ_m) (p k)

/-- Quadratic form identity $\mathbf{p}'^H \mathbf{L} \mathbf{p}' =
\sum_{k \in \mathcal{K}} \sum_{j \ne k} \lvert \mathbf{h}_j^H \mathbf{p}_k \rvert^2$. -/
theorem hermitianInner_ibrMatrixL_stackPrivatePrecoders (h : Fin K → Fin N_t → ℂ)
    (p : Fin K → Fin N_t → ℂ) :
    hermitianInner (stackPrivatePrecoders p)
        (ibrMatrixL h *ᵥ stackPrivatePrecoders p) =
      (ibrNumerator h p : ℂ) := by
  simp only [hermitianInner_apply, ibrMatrixL, mulVec, dotProduct, Matrix.of_apply,
    stackPrivatePrecoders, ibrNumerator, Complex.ofReal_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hstep1 :
      (∑ n₁ : Fin N_t, star (p k n₁) *
        ∑ k₂ : Fin K, ∑ n₂ : Fin N_t,
          (if k = k₂ then
            ∑ j ∈ Finset.univ.erase k, h j n₁ * star (h j n₂)
          else 0) * p k₂ n₂) =
      ∑ n₁ : Fin N_t, ∑ j ∈ Finset.univ.erase k,
        (star (p k n₁) * h j n₁) * (∑ n₂ : Fin N_t, star (h j n₂) * p k n₂) := by
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun n₂ _ ↦ by ring
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  exact hermitianInner_comm_mul_self (h j) (p k)

/-- Appendix Rayleigh-quotient representation of $\mathrm{IBR}(\theta_m)$:
$$\mathrm{IBR}(\theta_m) =
\frac{\mathbf{p}'^H \mathbf{L} \mathbf{p}'}{\mathbf{p}'^H \mathbf{M} \mathbf{p}'}.$$ -/
theorem ibr_eq_rayleighQuotient (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ)
    (p : Fin K → Fin N_t → ℂ) :
    interferenceToBeampatternRatio h Δ θ_m p =
      (hermitianInner (stackPrivatePrecoders p)
        (ibrMatrixL h *ᵥ stackPrivatePrecoders p)).re /
      (hermitianInner (stackPrivatePrecoders p)
        (ibrMatrixM Δ θ_m *ᵥ stackPrivatePrecoders p)).re := by
  rw [hermitianInner_ibrMatrixL_stackPrivatePrecoders,
    hermitianInner_ibrMatrixM_stackPrivatePrecoders,
    Complex.ofReal_re, Complex.ofReal_re]
  rfl

/-- Appendix scaled-idempotence identity $\mathbf{M}\mathbf{M} = N_{\mathrm{t}}\mathbf{M}$, i.e.,
$\frac{1}{N_{\mathrm{t}}}\mathbf{M}\mathbf{M} = \mathbf{M}$ for $N_{\mathrm{t}} > 0$. -/
theorem ibrMatrixM_mul_self (Δ θ_m : ℝ) :
    ibrMatrixM (N_t := N_t) (K := K) Δ θ_m * ibrMatrixM Δ θ_m =
      (N_t : ℂ) • ibrMatrixM Δ θ_m := by
  ext ⟨k₁, n₁⟩ ⟨k₂, n₂⟩
  simp only [ibrMatrixM, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ]
    calc
      ∑ n : Fin N_t,
          steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n) *
            (steeringVector N_t Δ θ_m n * star (steeringVector N_t Δ θ_m n₂))
        = ∑ n : Fin N_t,
            (star (steeringVector N_t Δ θ_m n) * steeringVector N_t Δ θ_m n) *
              (steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)) := by
          refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ = (N_t : ℂ) * (steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)) := by
          rw [← Finset.sum_mul]
          congr 1
          exact hermitianInner_steeringVector_self N_t Δ θ_m
  · simp only [hk, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases h1 : k₁ = k
    · subst h1
      simp [hk]
    · simp [h1]

/-- All four Moore-Penrose pseudoinverse equations for
$\mathbf{M}^\dagger = (1 / N_{\mathrm{t}}^2)\mathbf{M}$ when $N_{\mathrm{t}} > 0$:
$\mathbf{M}\mathbf{M}^\dagger\mathbf{M} = \mathbf{M}$,
$\mathbf{M}^\dagger\mathbf{M}\mathbf{M}^\dagger = \mathbf{M}^\dagger$,
$(\mathbf{M}\mathbf{M}^\dagger)^H = \mathbf{M}\mathbf{M}^\dagger$, and
$(\mathbf{M}^\dagger\mathbf{M})^H = \mathbf{M}^\dagger\mathbf{M}$. -/
theorem ibrMatrixM_pseudoInv_identities [NeZero N_t] (Δ θ_m : ℝ) :
    let M_mat := ibrMatrixM (N_t := N_t) (K := K) Δ θ_m
    let M_pinv := ibrMatrixMPseudoInv (N_t := N_t) (K := K) Δ θ_m
    ((1 / (N_t : ℝ) : ℝ) : ℂ) • (M_mat * M_mat) = M_mat ∧
      M_mat * M_pinv * M_mat = M_mat ∧
      M_pinv * M_mat * M_pinv = M_pinv ∧
      (M_mat * M_pinv).IsHermitian ∧
      (M_pinv * M_mat).IsHermitian := by
  intro M_mat M_pinv
  have hNt : (N_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_t)
  have hNtc : (N_t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_t)
  have hsq : M_mat * M_mat = (N_t : ℂ) • M_mat := ibrMatrixM_mul_self Δ θ_m
  have h1 : ((1 / (N_t : ℝ) : ℝ) : ℂ) • (M_mat * M_mat) = M_mat := by
    rw [hsq, smul_smul]
    have hc : ((1 / (N_t : ℝ) : ℝ) : ℂ) * (N_t : ℂ) = 1 := by
      push_cast
      exact one_div_mul_cancel hNtc
    rw [hc, one_smul]
  have hpinv_def : M_pinv = ((1 / (N_t : ℝ) ^ 2 : ℝ) : ℂ) • M_mat := rfl
  have hMMpinv : M_mat * M_pinv = ((1 / (N_t : ℝ) : ℝ) : ℂ) • M_mat := by
    rw [hpinv_def, Matrix.mul_smul, hsq, smul_smul]
    congr 1
    push_cast
    field_simp [hNtc]
  have hMpinvM : M_pinv * M_mat = ((1 / (N_t : ℝ) : ℝ) : ℂ) • M_mat := by
    rw [hpinv_def, Matrix.smul_mul, hsq, smul_smul]
    congr 1
    push_cast
    field_simp [hNtc]
  have hHerm_scaled : (((1 / (N_t : ℝ) : ℝ) : ℂ) • M_mat).IsHermitian := by
    have hHerm := ibrMatrixM_isHermitian (N_t := N_t) (K := K) Δ θ_m
    ext ij₁ ij₂
    simp only [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_mul,
      Complex.conj_ofReal]
    change ((1 / (N_t : ℝ) : ℝ) : ℂ) * M_matᴴ ij₁ ij₂ =
      ((1 / (N_t : ℝ) : ℝ) : ℂ) * M_mat ij₁ ij₂
    rw [hHerm.eq]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [hMMpinv, Matrix.smul_mul, h1]
  · rw [hMpinvM, hpinv_def, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp [hNtc]
  · rw [hMMpinv]
    exact hHerm_scaled
  · rw [hMpinvM]
    exact hHerm_scaled

/-- Connection to the canonical `PaperLib` Moore-Penrose pseudoinverse predicate:
$\mathbf{M}^\dagger = (1 / N_{\mathrm{t}}^2)\mathbf{M}$ is the unique Moore-Penrose
pseudoinverse of $\mathbf{M}$ for $N_{\mathrm{t}} > 0$ (`RS_Radcom.tex:1345`). -/
theorem isMoorePenroseInverse_ibrMatrixM [NeZero N_t] (Δ θ_m : ℝ) :
    (ibrMatrixM (N_t := N_t) (K := K) Δ θ_m).IsMoorePenroseInverse
      (ibrMatrixMPseudoInv Δ θ_m) := by
  have ⟨_, h2, h3, h4, h5⟩ := ibrMatrixM_pseudoInv_identities (N_t := N_t) (K := K) Δ θ_m
  exact Matrix.isMoorePenroseInverse_iff.mpr ⟨h2, h3, h4, h5⟩

/-- Canonical `Matrix.pinv` equality $\mathbf{M}^\dagger = (1 / N_{\mathrm{t}}^2)\mathbf{M}$
(`RS_Radcom.tex:1345`). -/
theorem pinv_ibrMatrixM [NeZero N_t] (Δ θ_m : ℝ) :
    (ibrMatrixM (N_t := N_t) (K := K) Δ θ_m).pinv = ibrMatrixMPseudoInv Δ θ_m :=
  (isMoorePenroseInverse_ibrMatrixM Δ θ_m).eq_pinv.symm

/-- Appendix identity $\mathbf{M}^\dagger \mathbf{L} = \frac{1}{N_{\mathrm{t}}^3}
\mathbf{M}\mathbf{M}\mathbf{L}$ (`RS_Radcom.tex:1345`). -/
theorem ibrMatrixMPseudoInv_mul_ibrMatrixL_eq [NeZero N_t] (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) :
    ibrMatrixMPseudoInv Δ θ_m * ibrMatrixL h =
      ((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ) •
        (ibrMatrixM Δ θ_m * ibrMatrixM Δ θ_m * ibrMatrixL h) := by
  have hNtc : (N_t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_t)
  rw [ibrMatrixMPseudoInv, ibrMatrixM_mul_self, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  congr 1
  push_cast
  field_simp [hNtc]

/-- Characteristic-polynomial identity confirming the Appendix eigenvalue-preservation step
(`RS_Radcom.tex:1345`): $\mathbf{M}^\dagger \mathbf{L}$ and
$\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M}$ have the exact same characteristic
polynomial (hence identical eigenvalues with multiplicities). -/
theorem charpoly_pinv_ibrMatrixM_mul_ibrMatrixL [NeZero N_t]
    (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) :
    ((ibrMatrixM (N_t := N_t) (K := K) Δ θ_m).pinv * ibrMatrixL h).charpoly =
      (((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ) •
        (ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m)).charpoly := by
  rw [pinv_ibrMatrixM, ibrMatrixMPseudoInv_mul_ibrMatrixL_eq]
  set c : ℂ := ((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ)
  have hlhs :
      c • (ibrMatrixM Δ θ_m * ibrMatrixM Δ θ_m * ibrMatrixL h) =
        (c • ibrMatrixM Δ θ_m) * (ibrMatrixM Δ θ_m * ibrMatrixL h) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc]
  have hrhs :
      c • (ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m) =
        (ibrMatrixM Δ θ_m * ibrMatrixL h) * (c • ibrMatrixM Δ θ_m) := by
    rw [Matrix.mul_smul]
  rw [hlhs, hrhs]
  exact Matrix.charpoly_mul_comm _ _

/-- Appendix block-diagonal spectral identity (Eq. (37), `RS_Radcom.tex:1348-1355`, where the
source LHS omits the $1/N_{\mathrm{t}}^3$ scalar factor present on the RHS):
$$\mathbf{M}\mathbf{L}\mathbf{M} =
\sum_{k \in \mathcal{K}}
\left[\sum_{j \ne k} \lvert \mathbf{a}(\theta_m)^H \mathbf{h}_j \rvert^2\right]
\mathbf{D}_{\mathrm{p},k}^H \mathbf{a}(\theta_m)\mathbf{a}(\theta_m)^H
\mathbf{D}_{\mathrm{p},k}.$$ -/
theorem ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) :
    ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m =
      Matrix.of fun kn₁ kn₂ : Fin K × Fin N_t ↦
        if kn₁.1 = kn₂.1 then
          ((∑ j ∈ Finset.univ.erase kn₁.1,
            Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (h j)) : ℝ) : ℂ) *
            (steeringVector N_t Δ θ_m kn₁.2 * star (steeringVector N_t Δ θ_m kn₂.2))
        else 0 := by
  ext ⟨k₁, n₁⟩ ⟨k₂, n₂⟩
  simp only [ibrMatrixM, ibrMatrixL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      Complex.ofReal_sum]
    have hstep :
        (∑ m₂ : Fin N_t,
          (∑ m₁ : Fin N_t,
            steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m m₁) *
              ∑ j ∈ Finset.univ.erase k₁, h j m₁ * star (h j m₂)) *
            (steeringVector N_t Δ θ_m m₂ * star (steeringVector N_t Δ θ_m n₂))) =
        (∑ j ∈ Finset.univ.erase k₁,
          (∑ m₁ : Fin N_t, star (steeringVector N_t Δ θ_m m₁) * h j m₁) *
          (∑ m₂ : Fin N_t, star (h j m₂) * steeringVector N_t Δ θ_m m₂)) *
        (steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)) := by
      have hinner (m₂ : Fin N_t) :
          (∑ m₁ : Fin N_t,
            steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m m₁) *
              ∑ j ∈ Finset.univ.erase k₁, h j m₁ * star (h j m₂)) *
            (steeringVector N_t Δ θ_m m₂ * star (steeringVector N_t Δ θ_m n₂)) =
          ∑ j ∈ Finset.univ.erase k₁,
            (∑ m₁ : Fin N_t, star (steeringVector N_t Δ θ_m m₁) * h j m₁) *
              (star (h j m₂) * steeringVector N_t Δ θ_m m₂) *
              (steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun m₁ _ ↦ by ring
      simp_rw [hinner]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hstep]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact hermitianInner_mul_conj_self (steeringVector N_t Δ θ_m) (h j)
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
    by_cases h2 : k' = k₂
    · subst h2
      have hsum0 :
          (∑ x : Fin K, ∑ y : Fin N_t,
            (if k₁ = x then
              steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m y)
            else 0) *
            if x = k' then ∑ j ∈ Finset.univ.erase x, h j y * star (h j m₂) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases h1 : k₁ = x
        · subst h1
          simp [hk]
        · simp [h1]
      rw [hsum0, zero_mul]
    · simp [h2]

/-- The $k$-th steering mode vector $\mathbf{v}_k = \mathbf{D}_{\mathrm{p},k}^H
\mathbf{a}(\theta_m) \in \mathbb{C}^{K N_{\mathrm{t}}}$. -/
noncomputable def steeringModeVector (Δ θ_m : ℝ) (k : Fin K) : Fin K × Fin N_t → ℂ :=
  fun kn ↦ if kn.1 = k then steeringVector N_t Δ θ_m kn.2 else 0

/-- Each steering mode vector $\mathbf{v}_k$ is nonzero whenever $N_{\mathrm{t}} > 0$. -/
theorem steeringModeVector_ne_zero [NeZero N_t] (Δ θ_m : ℝ) (k : Fin K) :
    steeringModeVector (N_t := N_t) Δ θ_m k ≠ 0 := by
  intro hzero
  have h0 := congrFun hzero (k, ⟨0, Nat.pos_of_ne_zero (NeZero.ne N_t)⟩)
  simp [steeringModeVector, steeringVector_def] at h0

/-- The matrix $\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M}$ is Hermitian. -/
theorem ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM_isHermitian
    (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) :
    (((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ) •
      (ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m)).IsHermitian := by
  have hM := ibrMatrixM_isHermitian (N_t := N_t) (K := K) Δ θ_m
  have hL := ibrMatrixL_isHermitian h
  let MLM := ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m
  have hMLM : MLM.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.eq, hL.eq,
      ← Matrix.mul_assoc]
  ext ij₁ ij₂
  simp only [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_mul,
    Complex.conj_ofReal]
  change ((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ) * MLMᴴ ij₁ ij₂ =
    ((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ) * MLM ij₁ ij₂
  rw [hMLM.eq]

/-- Every vector in $\ker(\mathbf{M})$ is annihilated by
$\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M}$ (giving the $(N_{\mathrm{t}} - 1)K$
zero eigenvalues outside $\mathrm{col}(\mathbf{M})$). -/
theorem ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM_mulVec_eq_zero_of_ker
    (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ) {v : Fin K × Fin N_t → ℂ}
    (hv : ibrMatrixM Δ θ_m *ᵥ v = 0) :
    (((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ) •
      (ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m)) *ᵥ v = 0 := by
  rw [smul_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
    mulVec_zero, smul_zero]

/-- Each steering mode vector $\mathbf{v}_k = \mathbf{D}_{\mathrm{p},k}^H \mathbf{a}(\theta_m)$ is
an eigenvector of $\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M}$ (and of
$\frac{1}{N_{\mathrm{t}}}\mathbf{M}^\dagger \mathbf{L}\mathbf{M}$) with eigenvalue
$\lambda_k = \frac{1}{N_{\mathrm{t}}^2}\sum_{j \ne k} \lvert \mathbf{a}(\theta_m)^H
\mathbf{h}_j \rvert^2$. -/
theorem ibrMatrixMPseudoInv_mul_ibrMatrixL_mulVec_mode (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ)
    (k : Fin K) :
    (((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ) •
        (ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m)) *ᵥ
      steeringModeVector Δ θ_m k =
      (ibrEigenvalue (N_t := N_t) h Δ θ_m k : ℂ) • steeringModeVector Δ θ_m k := by
  ext ⟨k₁, n₁⟩
  rw [smul_mulVec, ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM]
  simp only [mulVec, dotProduct, Matrix.of_apply, steeringModeVector, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  by_cases hk : k₁ = k
  · subst hk
    simp only [↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ]
    calc
      ((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ) *
          ∑ n₂ : Fin N_t,
            ((∑ j ∈ Finset.univ.erase k₁,
              Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (h j)) : ℝ) : ℂ) *
              (steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂)) *
              steeringVector N_t Δ θ_m n₂
        = ((1 / (N_t : ℝ) ^ 3 : ℝ) : ℂ) *
            ((∑ j ∈ Finset.univ.erase k₁,
              Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (h j)) : ℝ) : ℂ) *
            (∑ n₂ : Fin N_t,
              star (steeringVector N_t Δ θ_m n₂) * steeringVector N_t Δ θ_m n₂) *
            steeringVector N_t Δ θ_m n₁ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n₂ _ ↦ by ring
      _ = (ibrEigenvalue (N_t := N_t) h Δ θ_m k₁ : ℂ) * steeringVector N_t Δ θ_m n₁ := by
          rw [← hermitianInner_apply, hermitianInner_steeringVector_self]
          by_cases hNt : N_t = 0
          · subst hNt
            exact Fin.elim0 n₁
          · have hNtc : (N_t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNt
            unfold ibrEigenvalue
            push_cast
            field_simp [hNtc]
  · simp [hk]

/-- Quadratic form of $\frac{1}{N_{\mathrm{t}}^2}\mathbf{M}\mathbf{L}\mathbf{M}$ on
$\mathbf{p}' = [\mathbf{p}_1^T, \dots, \mathbf{p}_K^T]^T$:
$$\mathbf{p}'^H \left(\frac{1}{N_{\mathrm{t}}^2}\mathbf{M}\mathbf{L}\mathbf{M}\right)\mathbf{p}' =
\sum_{k \in \mathcal{K}} \lambda_k(\theta_m) \lvert \mathbf{a}(\theta_m)^H
\mathbf{p}_k \rvert^2.$$ -/
theorem hermitianInner_projectedIbr_eq_weighted_sum (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ)
    (p : Fin K → Fin N_t → ℂ) :
    (hermitianInner (stackPrivatePrecoders p)
      ((((1 / (N_t : ℝ) ^ 2 : ℝ) : ℂ) •
        (ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m)) *ᵥ
        stackPrivatePrecoders p)).re =
      ∑ k : Fin K,
        ibrEigenvalue (N_t := N_t) h Δ θ_m k *
          Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (p k)) := by
  have hcomplex :
      hermitianInner (stackPrivatePrecoders p)
        ((((1 / (N_t : ℝ) ^ 2 : ℝ) : ℂ) •
          (ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m)) *ᵥ
          stackPrivatePrecoders p) =
        ((∑ k : Fin K,
          ibrEigenvalue (N_t := N_t) h Δ θ_m k *
            Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (p k)) : ℝ) : ℂ) := by
    rw [smul_mulVec, hermitianInner_smul_right, ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM,
      Complex.ofReal_sum]
    simp only [hermitianInner_apply, mulVec, dotProduct, Matrix.of_apply, stackPrivatePrecoders,
      Fintype.sum_prod_type, Complex.ofReal_mul, ibrEigenvalue]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      ((1 / (N_t : ℝ) ^ 2 : ℝ) : ℂ) *
          ∑ n₁ : Fin N_t, star (p k n₁) *
            ∑ k₂ : Fin K, ∑ n₂ : Fin N_t,
              (if k = k₂ then
                ((∑ j ∈ Finset.univ.erase k,
                  Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (h j)) : ℝ) : ℂ) *
                  (steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂))
              else 0) * p k₂ n₂
        = ((1 / (N_t : ℝ) ^ 2 : ℝ) : ℂ) *
            ((∑ j ∈ Finset.univ.erase k,
              Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (h j)) : ℝ) : ℂ) *
            ((∑ n₁ : Fin N_t, star (p k n₁) * steeringVector N_t Δ θ_m n₁) *
              (∑ n₂ : Fin N_t, star (steeringVector N_t Δ θ_m n₂) * p k n₂)) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [mul_assoc]
          congr 1
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₂ _ ↦ by ring
      _ = ((1 / (N_t : ℝ) ^ 2 : ℝ) : ℂ) *
            ((∑ j ∈ Finset.univ.erase k,
              Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (h j)) : ℝ) : ℂ) *
            (Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (p k)) : ℂ) := by
          congr 1
          exact hermitianInner_comm_mul_self (steeringVector N_t Δ θ_m) (p k)
  rw [hcomplex, Complex.ofReal_re]

/-- Sharp Rayleigh-quotient bounds for the steering-projected interference matrix
$\frac{1}{N_{\mathrm{t}}^2}\mathbf{M}\mathbf{L}\mathbf{M}$: for any precoders $\mathbf{p}$ with
positive beampattern denominator $\mathbf{p}'^H \mathbf{M} \mathbf{p}' > 0$,
$$\mathrm{LB\text{-}IBR}(\theta_m) \le
\frac{\mathbf{p}'^H\left(\frac{1}{N_{\mathrm{t}}^2}\mathbf{M}\mathbf{L}\mathbf{M}\right)\mathbf{p}'}
{\mathbf{p}'^H \mathbf{M} \mathbf{p}'} \le \mathrm{UB\text{-}IBR}(\theta_m).$$ -/
theorem lbIbr_le_projectedIbr [NeZero K] (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ)
    {p : Fin K → Fin N_t → ℂ} (hden : 0 < ibrDenominator Δ θ_m p) :
    lbIbr (N_t := N_t) h Δ θ_m ≤
      (hermitianInner (stackPrivatePrecoders p)
        ((((1 / (N_t : ℝ) ^ 2 : ℝ) : ℂ) •
          (ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m)) *ᵥ
          stackPrivatePrecoders p)).re /
        ibrDenominator Δ θ_m p ∧
      (hermitianInner (stackPrivatePrecoders p)
        ((((1 / (N_t : ℝ) ^ 2 : ℝ) : ℂ) •
          (ibrMatrixM Δ θ_m * ibrMatrixL h * ibrMatrixM Δ θ_m)) *ᵥ
          stackPrivatePrecoders p)).re /
        ibrDenominator Δ θ_m p ≤
      ubIbr (N_t := N_t) h Δ θ_m := by
  rw [hermitianInner_projectedIbr_eq_weighted_sum]
  constructor
  · rw [le_div_iff₀ hden, ibrDenominator, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (lbIbr_le_ibrEigenvalue h Δ θ_m k)
      (Complex.normSq_nonneg _)
  · rw [div_le_iff₀ hden, ibrDenominator, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (ibrEigenvalue_le_ubIbr h Δ θ_m k)
      (Complex.normSq_nonneg _)

/-- Predicate stating that the private precoders $\mathbf{p}_k$ lie in the steering subspace
$\mathrm{col}(\mathbf{M})$ at angle $\theta_m$, i.e., each $\mathbf{p}_k = \alpha_k
\mathbf{a}(\theta_m)$ is matched to the steering vector at $\theta_m$. -/
def IsInSteeringSubspace (Δ θ_m : ℝ) (p : Fin K → Fin N_t → ℂ) : Prop :=
  ∃ α : Fin K → ℂ, ∀ k : Fin K, p k = α k • steeringVector N_t Δ θ_m

/-- On the steering subspace $\mathrm{col}(\mathbf{M})$ ($\mathbf{p}_k = \alpha_k
\mathbf{a}(\theta_m)$), the orthogonal projection $\frac{1}{N_{\mathrm{t}}}\mathbf{M}$ fixes
$\mathbf{p}'$: $\mathbf{M}\mathbf{p}' = N_{\mathrm{t}}\mathbf{p}'$. -/
theorem ibrMatrixM_mulVec_of_isInSteeringSubspace (Δ θ_m : ℝ)
    {p : Fin K → Fin N_t → ℂ} (hp : IsInSteeringSubspace Δ θ_m p) :
    ibrMatrixM Δ θ_m *ᵥ stackPrivatePrecoders p =
      (N_t : ℂ) • stackPrivatePrecoders p := by
  rcases hp with ⟨α, hα⟩
  ext ⟨k₁, n₁⟩
  simp only [ibrMatrixM, mulVec, dotProduct, Matrix.of_apply, stackPrivatePrecoders, hα,
    Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc
    ∑ n₂ : Fin N_t,
        steeringVector N_t Δ θ_m n₁ * star (steeringVector N_t Δ θ_m n₂) *
          (α k₁ * steeringVector N_t Δ θ_m n₂)
      = (∑ n₂ : Fin N_t, star (steeringVector N_t Δ θ_m n₂) * steeringVector N_t Δ θ_m n₂) *
          (α k₁ * steeringVector N_t Δ θ_m n₁) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n₂ _ ↦ by ring
    _ = (N_t : ℂ) * (α k₁ * steeringVector N_t Δ θ_m n₁) := by
        rw [← hermitianInner_apply, hermitianInner_steeringVector_self]

/-- On the steering subspace $\mathrm{col}(\mathbf{M})$, the actual interference numerator
$\mathbf{p}'^H \mathbf{L} \mathbf{p}'$ coincides with the projected quadratic form
$\mathbf{p}'^H (\frac{1}{N_{\mathrm{t}}^2}\mathbf{M}\mathbf{L}\mathbf{M})\mathbf{p}'$. -/
theorem ibrNumerator_eq_projected_of_isInSteeringSubspace [NeZero N_t]
    (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ)
    {p : Fin K → Fin N_t → ℂ} (hp : IsInSteeringSubspace Δ θ_m p) :
    ibrNumerator h p =
      ∑ k : Fin K,
        ibrEigenvalue (N_t := N_t) h Δ θ_m k *
          Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (p k)) := by
  rcases hp with ⟨α, hα⟩
  have hNt : (N_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_t)
  unfold ibrNumerator ibrEigenvalue
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner_a :
      Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (p k)) =
        Complex.normSq (α k) * (N_t : ℝ) ^ 2 := by
    rw [hα k, hermitianInner_smul_right, hermitianInner_steeringVector_self, map_mul,
      ← Complex.ofReal_natCast, Complex.normSq_ofReal]
    ring
  rw [hinner_a]
  have hcancel :
      1 / (N_t : ℝ) ^ 2 *
          (∑ j ∈ Finset.univ.erase k,
            Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (h j))) *
          (Complex.normSq (α k) * (N_t : ℝ) ^ 2) =
        Complex.normSq (α k) *
          ∑ j ∈ Finset.univ.erase k,
            Complex.normSq (hermitianInner (steeringVector N_t Δ θ_m) (h j)) := by
    field_simp [hNt]
  rw [hcancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hα k, hermitianInner_smul_right, map_mul, ← star_hermitianInner (steeringVector N_t Δ θ_m),
    Complex.star_def, Complex.normSq_conj]

/-- Sharp repaired theorem for Eq. (35) (``, `RS_Radcom.tex:1068, 1322-1359`): for any
precoders $\mathbf{p}$ in the steering subspace $\mathrm{col}(\mathbf{M})$ with positive
beampattern denominator $\sum_{k \in \mathcal{K}} \lvert \mathbf{a}(\theta_m)^H \mathbf{p}_k
\rvert^2 > 0$,
$$\mathrm{LB\text{-}IBR}(\theta_m) \le \mathrm{IBR}(\theta_m) \le
\mathrm{UB\text{-}IBR}(\theta_m).$$ -/
theorem lbIbr_le_ibr_of_inSteeringSubspace [NeZero N_t] [NeZero K]
    (h : Fin K → Fin N_t → ℂ) (Δ θ_m : ℝ)
    {p : Fin K → Fin N_t → ℂ} (hp : IsInSteeringSubspace Δ θ_m p)
    (hden : 0 < ibrDenominator Δ θ_m p) :
    lbIbr (N_t := N_t) h Δ θ_m ≤ interferenceToBeampatternRatio h Δ θ_m p ∧
      interferenceToBeampatternRatio h Δ θ_m p ≤ ubIbr (N_t := N_t) h Δ θ_m := by
  have hproj := lbIbr_le_projectedIbr h Δ θ_m hden
  rw [hermitianInner_projectedIbr_eq_weighted_sum,
    ← ibrNumerator_eq_projected_of_isInSteeringSubspace h Δ θ_m hp] at hproj
  exact hproj

/-- Non-degenerate joint-hypothesis witness for `lbIbr_le_ibr_of_inSteeringSubspace`: on an
$N_{\mathrm{t}} = 2$, $K = 2$, $P_{\mathrm{t}} = 2$ SDMA-without-radar-sequence system at
$\Delta = 1/2$, $\theta_m = 0$, the matched steering precoders
$\mathbf{p}_k = \frac{1}{\sqrt{2}}\mathbf{a}(0)$ jointly satisfy `IsSdmaNoRadarMode`,
`IsDfrcFeasible`, `IsPerAntennaPowerFeasible`, `IsInSteeringSubspace`, and
`0 < ibrDenominator`. -/
theorem exists_nondegenerate_inSteeringSubspace :
    ∃ (h : Fin 2 → Fin 2 → ℂ) (p : Fin 2 → Fin 2 → ℂ),
      let P : Matrix (Fin 2) (Fin (2 + 2)) ℂ := mkPrecoder 0 p 0
      IsSdmaNoRadarMode P 0 ∧
      IsDfrcFeasible h 2 0 0 P ∧
      IsPerAntennaPowerFeasible 2 P ∧
      IsInSteeringSubspace (1 / 2) 0 p ∧
      0 < ibrDenominator (1 / 2) 0 p := by
  let h : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  let p : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1 / s2
  let P : Matrix (Fin 2) (Fin (2 + 2)) ℂ := mkPrecoder 0 p 0
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsteer (n : Fin 2) : steeringVector 2 (1 / 2) 0 n = 1 := by
    simp [steeringVector_def]
  have hpow : IsPerAntennaPowerFeasible 2 P := by
    intro n
    dsimp [P]
    rw [antennaTransmitPower_eq_streams, Fin.sum_univ_two]
    simp only [commonPrecoder_mkPrecoder, privatePrecoder_mkPrecoder, radarPrecoder_mkPrecoder,
      p, s2, Pi.zero_apply, map_zero, zero_add, add_zero, map_div₀, Complex.normSq_one,
      Complex.normSq_ofReal, hs2]
    norm_num
  have hfeas : IsDfrcFeasible h 2 0 0 P := by
    refine ⟨?_, fun _ ↦ le_rfl, hpow⟩
    intro k
    simpa using commonRate_nonneg (h k) P (le_refl (0 : ℝ))
  have hsub : IsInSteeringSubspace (1 / 2) 0 p := by
    refine ⟨fun _ ↦ 1 / s2, fun k ↦ ?_⟩
    ext n
    rw [Pi.smul_apply, hsteer n]
    simp [p]
  have hden : 0 < ibrDenominator (1 / 2) 0 p := by
    rw [ibrDenominator, Fin.sum_univ_two]
    have hinner (k : Fin 2) :
        hermitianInner (steeringVector 2 (1 / 2) 0) (p k) = 2 / s2 := by
      rw [hermitianInner_apply, Fin.sum_univ_two, hsteer 0, hsteer 1]
      simp [p]
      ring
    rw [hinner 0]
    have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    simp only [s2, map_div₀, Complex.normSq_ofReal, hs2, h2]
    norm_num
  exact ⟨h, p, ⟨by simp, by simp, rfl⟩, hfeas, hpow, hsub, hden⟩

/-- Counterexample to the unrestricted inequality Eq. (35) (``, `RS_Radcom.tex:1068`):
on a non-degenerate $N_{\mathrm{t}} = 2$ antenna, $K = 2$ user SDMA-without-radar-sequence system
with half-wavelength ULA spacing $\Delta = 1/2$ at broadside $\theta_m = 0$, channels
$\mathbf{h}_1 = [1, -2]^T$ and $\mathbf{h}_2 = [2, 1]^T$, and zero-forcing precoders
$\mathbf{p}_1 = \frac{1}{\sqrt{5}}[1, -2]^T$ and $\mathbf{p}_2 = \frac{1}{\sqrt{5}}[2, 1]^T$
satisfying full DFRC feasibility (`IsDfrcFeasible h 2 0 0 P`, including the uniform per-antenna
power constraint $\mathrm{diag}(\mathbf{P}\mathbf{P}^H) = \frac{P_{\mathrm{t}}}{N_{\mathrm{t}}}
\mathbf{1}$ with $P_{\mathrm{t}} = 2$) and positive beampattern denominator
$\sum_{k \in \mathcal{K}} \lvert \mathbf{a}(0)^H \mathbf{p}_k \rvert^2 = 2 > 0$, the actual
Interference-to-Beampattern Ratio is $\mathrm{IBR}(0) = 0$ whereas
$\mathrm{LB\text{-}IBR}(0) = 1/4 > 0$. -/
theorem ibr_lt_lbIbr_counterexample :
    ∃ (h : Fin 2 → Fin 2 → ℂ) (p : Fin 2 → Fin 2 → ℂ),
      let P : Matrix (Fin 2) (Fin (2 + 2)) ℂ := mkPrecoder 0 p 0
      IsSdmaNoRadarMode P 0 ∧
      IsDfrcFeasible h 2 0 0 P ∧
      IsPerAntennaPowerFeasible 2 P ∧
      0 < ibrDenominator (1 / 2) 0 p ∧
      interferenceToBeampatternRatio h (1 / 2) 0 p = 0 ∧
      lbIbr (N_t := 2) h (1 / 2) 0 = 1 / 4 ∧
      interferenceToBeampatternRatio h (1 / 2) 0 p < lbIbr (N_t := 2) h (1 / 2) 0 := by
  let h : Fin 2 → Fin 2 → ℂ :=
    fun k n ↦
      if k.1 = 0 then (if n.1 = 0 then 1 else -2)
      else (if n.1 = 0 then 2 else 1)
  let s5 : ℂ := (Real.sqrt 5 : ℂ)
  let p : Fin 2 → Fin 2 → ℂ :=
    fun k n ↦
      if k.1 = 0 then (if n.1 = 0 then 1 / s5 else -2 / s5)
      else (if n.1 = 0 then 2 / s5 else 1 / s5)
  let P : Matrix (Fin 2) (Fin (2 + 2)) ℂ := mkPrecoder 0 p 0
  have hs5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hsteer (n : Fin 2) : steeringVector 2 (1 / 2) 0 n = 1 := by
    simp [steeringVector_def]
  have hnum : ibrNumerator h p = 0 := by
    simp only [ibrNumerator, Fin.sum_univ_two]
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [h0, h1, Finset.sum_singleton, Finset.sum_singleton]
    have hz1 : hermitianInner (h 1) (p 0) = 0 := by
      rw [hermitianInner_apply, Fin.sum_univ_two]
      simp [h, p]
      ring
    have hz2 : hermitianInner (h 0) (p 1) = 0 := by
      rw [hermitianInner_apply, Fin.sum_univ_two]
      simp [h, p]
      ring
    simp [hz1, hz2]
  have hden : ibrDenominator (1 / 2) 0 p = 2 := by
    rw [ibrDenominator, Fin.sum_univ_two]
    have hp0 : hermitianInner (steeringVector 2 (1 / 2) 0) (p 0) = -1 / s5 := by
      rw [hermitianInner_apply, Fin.sum_univ_two, hsteer 0, hsteer 1]
      simp [p]
      ring
    have hp1 : hermitianInner (steeringVector 2 (1 / 2) 0) (p 1) = 3 / s5 := by
      rw [hermitianInner_apply, Fin.sum_univ_two, hsteer 0, hsteer 1]
      simp [p]
      ring
    rw [hp0, hp1]
    have hneg1 : Complex.normSq (-1 : ℂ) = 1 := by norm_num [Complex.normSq_apply]
    have h3 : Complex.normSq (3 : ℂ) = 9 := by norm_num [Complex.normSq_apply]
    simp only [s5, map_div₀, Complex.normSq_ofReal, hs5, hneg1, h3]
    norm_num
  have hlb : lbIbr (N_t := 2) h (1 / 2) 0 = 1 / 4 := by
    have he0 : ibrEigenvalue (N_t := 2) h (1 / 2) 0 0 = 9 / 4 := by
      unfold ibrEigenvalue
      have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [h0, Finset.sum_singleton]
      have hh1 : hermitianInner (steeringVector 2 (1 / 2) 0) (h 1) = 3 := by
        rw [hermitianInner_apply, Fin.sum_univ_two, hsteer 0, hsteer 1]
        simp [h]
        norm_num
      rw [hh1]
      have h3 : Complex.normSq (3 : ℂ) = 9 := by norm_num [Complex.normSq_apply]
      rw [h3]
      norm_num
    have he1 : ibrEigenvalue (N_t := 2) h (1 / 2) 0 1 = 1 / 4 := by
      unfold ibrEigenvalue
      have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [h1, Finset.sum_singleton]
      have hh0 : hermitianInner (steeringVector 2 (1 / 2) 0) (h 0) = -1 := by
        rw [hermitianInner_apply, Fin.sum_univ_two, hsteer 0, hsteer 1]
        simp [h]
        norm_num
      rw [hh0]
      simp
      norm_num
    apply le_antisymm
    · exact (lbIbr_le_ibrEigenvalue (N_t := 2) h (1 / 2) 0 1).trans_eq he1
    · rw [lbIbr, Finset.le_inf'_iff]
      intro k _
      fin_cases k
      · change 1 / 4 ≤ ibrEigenvalue (N_t := 2) h (1 / 2) 0 0
        rw [he0]
        norm_num
      · change 1 / 4 ≤ ibrEigenvalue (N_t := 2) h (1 / 2) 0 1
        exact he1.ge
  have hibr : interferenceToBeampatternRatio h (1 / 2) 0 p = 0 := by
    rw [interferenceToBeampatternRatio, hnum, hden, zero_div]
  have hpow : IsPerAntennaPowerFeasible 2 P := by
    intro n
    dsimp [P]
    rw [antennaTransmitPower_eq_streams, Fin.sum_univ_two]
    have hneg2 : Complex.normSq (-2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    fin_cases n <;>
      · simp only [commonPrecoder_mkPrecoder, privatePrecoder_mkPrecoder,
          radarPrecoder_mkPrecoder, p, s5, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
          Pi.zero_apply, map_zero, zero_add, add_zero, map_div₀, Complex.normSq_one,
          Complex.normSq_ofNat, Complex.normSq_ofReal, hs5, hneg2]
        norm_num
  have hfeas : IsDfrcFeasible h 2 0 0 P := by
    refine ⟨?_, fun _ ↦ le_rfl, hpow⟩
    intro k
    simpa using commonRate_nonneg (h k) P (le_refl (0 : ℝ))
  exact ⟨h, p, ⟨by simp, by simp, rfl⟩, hfeas, hpow, by linarith, hibr, hlb, by linarith⟩

end IbrAnalysis

end Papers.arxiv_2103_07914
