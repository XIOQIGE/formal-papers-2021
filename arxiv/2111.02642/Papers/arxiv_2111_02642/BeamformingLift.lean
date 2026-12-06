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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2111_02642.SampleNetwork
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Beamforming Matrix Lifting, Polarization Identities, and Bilinear Convex Surrogates

Rank-one matrix-lifting reformulation of the fixed-power full-CSI beamforming problem,
Frobenius-norm polarization identity for Hermitian matrix products, first-order Taylor lower and
upper bounds, conservative SIC and SINR slack constraints, and convex bilinear surrogates.

## Main declarations

- `Papers.arxiv_2111_02642.cascadedLegMatrixI`, `Papers.arxiv_2111_02642.cascadedLegMatrixO`,
  `Papers.arxiv_2111_02642.cascadedEveVecI`, `Papers.arxiv_2111_02642.cascadedEveVecO`,
  `Papers.arxiv_2111_02642.beamformerLift`, `Papers.arxiv_2111_02642.surfaceLiftT`,
  `Papers.arxiv_2111_02642.surfaceLiftR`,
  `Papers.arxiv_2111_02642.exists_receiveBeamformer_of_posSemidef_rank_le_one`,
  `Papers.arxiv_2111_02642.exists_starRisSurface_of_posSemidef_rank_le_one`,
  `Papers.arxiv_2111_02642.unconjCascadedEveVecI_counterexample`.
- `Papers.arxiv_2111_02642.hermitian_trace_mul_eq_frobenius_polarization`,
  `Papers.arxiv_2111_02642.polarizationLowerRhs`,
  `Papers.arxiv_2111_02642.polarizationUpperRhs`,
  `Papers.arxiv_2111_02642.polarizationUpperPrintedRhs`,
  `Papers.arxiv_2111_02642.le_trace_re_of_polarizationLowerRhs`,
  `Papers.arxiv_2111_02642.trace_re_le_of_polarizationUpperRhs`,
  `Papers.arxiv_2111_02642.trace_re_le_of_polarizationUpperPrintedRhs`.
- `Papers.arxiv_2111_02642.IsConservativeSicFeasible`, `Papers.arxiv_2111_02642.lowerSinrI`,
  `Papers.arxiv_2111_02642.lowerSinrO`, `Papers.arxiv_2111_02642.IsStrongSinrSlackFeasible`,
  `Papers.arxiv_2111_02642.bilinearTerm`, `Papers.arxiv_2111_02642.beckUpperApprox`,
  `Papers.arxiv_2111_02642.beckWeight`, `Papers.arxiv_2111_02642.IsBeckSlackFeasible`,
  `Papers.arxiv_2111_02642.bilinearTerm_le_beckUpperApprox`,
  `Papers.arxiv_2111_02642.convexOn_beckUpperApprox`,
  `Papers.arxiv_2111_02642.exists_beck_tight_parameter`,
  `Papers.arxiv_2111_02642.beckUpperApprox_lt_bilinearTerm_counterexample`.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`), Section III-A
(`STAR_NOMA_PLS_arxiv.tex:220-334`, eqs. `(11a)`–`(20c)`, `(22)`, and Lemma 1).

## Formalization Notes

1. `STAR_NOMA_PLS_arxiv.tex:221, 235-236`: matching $|\mathbf{h}_{\mathrm{E},\mathrm{S}}^H
   \bm{\Theta}^{\mathrm{t}/\mathrm{r}} \mathbf{h}_{\rho,\mathrm{S}}|^2$ requires conjugated
   $\mathbf{q}_{\mathrm{E},\rho} = \mathbf{h}_{\mathrm{E},\mathrm{S}} \odot
   \mathbf{h}_{\rho,\mathrm{S}}^*$ (`unconjCascadedEveVecI_counterexample`).
2. `STAR_NOMA_PLS_arxiv.tex:254` (eq. `(14)`): `polarizationUpperRhs` gives the tight Taylor bound,
   while `polarizationUpperRhs_le_printed` shows the printed $+$ form remains valid for positive
   semidefinite expansion matrices.
3. `STAR_NOMA_PLS_arxiv.tex:304` (Lemma 1): majorization $\widehat{H} \ge H$ requires
   $0 < \varpi_{\rho,\mathrm{t}/\mathrm{r}}$ (`beckUpperApprox_lt_bilinearTerm_counterexample`).
-/

public section
noncomputable section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2111_02642

/-! ### Cascaded channels and rank-one matrix lifting -/

section Lifting
variable {M N : ℕ}

/-- Cascaded indoor legitimate channel matrix $\mathbf{q}_{\mathrm{I}} = \mathbf{G}^H
\mathrm{diag}(\mathbf{h}_{\mathrm{I},\mathrm{S}})$. -/
def cascadedLegMatrixI (C : StarRisChannel M N) : Matrix (Fin M) (Fin N) ℂ :=
  C.Gᴴ * Matrix.diagonal C.hI
theorem cascadedLegMatrixI_def (C : StarRisChannel M N) :
    cascadedLegMatrixI C = C.Gᴴ * Matrix.diagonal C.hI := by rfl
/-- Cascaded outdoor legitimate channel matrix $\mathbf{q}_{\mathrm{O}} = \mathbf{G}^H
\mathrm{diag}(\mathbf{h}_{\mathrm{O},\mathrm{S}})$. -/
def cascadedLegMatrixO (C : StarRisChannel M N) : Matrix (Fin M) (Fin N) ℂ :=
  C.Gᴴ * Matrix.diagonal C.hO
theorem cascadedLegMatrixO_def (C : StarRisChannel M N) :
    cascadedLegMatrixO C = C.Gᴴ * Matrix.diagonal C.hO := by rfl
/-- Cascaded indoor wiretap Hadamard vector $\mathbf{q}_{\mathrm{E},\mathrm{I}} =
\mathbf{h}_{\mathrm{E},\mathrm{S}} \odot \mathbf{h}_{\mathrm{I},\mathrm{S}}^*$. -/
def cascadedEveVecI (C : StarRisChannel M N) (n : Fin N) : ℂ := C.hE n * star (C.hI n)
theorem cascadedEveVecI_def (C : StarRisChannel M N) :
    cascadedEveVecI C = fun n ↦ C.hE n * star (C.hI n) := by rfl
@[simp] theorem cascadedEveVecI_apply (C : StarRisChannel M N) (n : Fin N) :
    cascadedEveVecI C n = C.hE n * star (C.hI n) := by rfl
/-- Cascaded outdoor wiretap Hadamard vector $\mathbf{q}_{\mathrm{E},\mathrm{O}} =
\mathbf{h}_{\mathrm{E},\mathrm{S}} \odot \mathbf{h}_{\mathrm{O},\mathrm{S}}^*$. -/
def cascadedEveVecO (C : StarRisChannel M N) (n : Fin N) : ℂ := C.hE n * star (C.hO n)
theorem cascadedEveVecO_def (C : StarRisChannel M N) :
    cascadedEveVecO C = fun n ↦ C.hE n * star (C.hO n) := by rfl
@[simp] theorem cascadedEveVecO_apply (C : StarRisChannel M N) (n : Fin N) :
    cascadedEveVecO C n = C.hE n * star (C.hO n) := by rfl
/-- Rank-one Hermitian outer-product lift $\mathbf{W} = \mathbf{w}\mathbf{w}^H$. -/
def beamformerLift (w : ReceiveBeamformer M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.vecMulVec w.vec (star w.vec)
theorem beamformerLift_def (w : ReceiveBeamformer M) :
    beamformerLift w = Matrix.vecMulVec w.vec (star w.vec) := by rfl
/-- Rank-one Hermitian outer-product lift $\mathbf{U}_{\mathrm{t}} =
\mathbf{u}_{\mathrm{t}}\mathbf{u}_{\mathrm{t}}^H$. -/
def surfaceLiftT (S : StarRisSurface N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec S.vecT (star S.vecT)
theorem surfaceLiftT_def (S : StarRisSurface N) :
    surfaceLiftT S = Matrix.vecMulVec S.vecT (star S.vecT) := by rfl
/-- Rank-one Hermitian outer-product lift $\mathbf{U}_{\mathrm{r}} =
\mathbf{u}_{\mathrm{r}}\mathbf{u}_{\mathrm{r}}^H$. -/
def surfaceLiftR (S : StarRisSurface N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec S.vecR (star S.vecR)
theorem surfaceLiftR_def (S : StarRisSurface N) :
    surfaceLiftR S = Matrix.vecMulVec S.vecR (star S.vecR) := by rfl

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma rclike_ofReal_eq (r : ℝ) : (RCLike.ofReal r : ℂ) = (r : ℂ) := by
  simp [RCLike.ofReal_alg]

private lemma trace_mul_vecMulVec {Q : ℕ} (A : Matrix (Fin Q) (Fin Q) ℂ) (u : Fin Q → ℂ) :
    (A * Matrix.vecMulVec u (star u)).trace = star u ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_vecMulVec_mulVec {P : ℕ} (w z : Fin P → ℂ) :
    star z ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ z) = ((‖star w ⬝ᵥ z‖ ^ 2 : ℝ) : ℂ) := by
  have hmv : Matrix.vecMulVec w (star w) *ᵥ z = (star w ⬝ᵥ z) • w := by
    ext m; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hst : star z ⬝ᵥ w = star (star w ⬝ᵥ z) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hmv, dotProduct_smul, smul_eq_mul, hst, mul_star_self_eq_norm_sq]

private lemma trace_vecMulVec_quad {P Q : ℕ} (L : Matrix (Fin P) (Fin Q) ℂ)
    (w : Fin P → ℂ) (u : Fin Q → ℂ) :
    (Lᴴ * Matrix.vecMulVec w (star w) * L * Matrix.vecMulVec u (star u)).trace =
      ((‖star w ⬝ᵥ (L *ᵥ u)‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_mul_vecMulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hadj : ∀ y : Fin P → ℂ, star u ⬝ᵥ (Lᴴ *ᵥ y) = star (L *ᵥ u) ⬝ᵥ y := fun y ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
      star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hadj, dotProduct_vecMulVec_mulVec]

private lemma trace_vecMulVec_mul_vecMulVec {Q : ℕ} (q u : Fin Q → ℂ) :
    (Matrix.vecMulVec q (star q) * Matrix.vecMulVec u (star u)).trace =
      ((‖star q ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_mul_vecMulVec, dotProduct_vecMulVec_mulVec]
private lemma diag_mulVec_comm (h u : Fin N → ℂ) :
    Matrix.diagonal h *ᵥ u = Matrix.diagonal u *ᵥ h := by
  ext n; rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, mul_comm]

/-- Lifted trace identity $\mathrm{Tr}(\mathbf{q}_{\mathrm{I}}^H \mathbf{W} \mathbf{q}_{\mathrm{I}}
\mathbf{U}_{\mathrm{t}}) = \mathrm{legGainI}$. -/
theorem trace_beamformerLift_surfaceLiftT (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) :
    ((cascadedLegMatrixI C)ᴴ * beamformerLift w * cascadedLegMatrixI C * surfaceLiftT S).trace =
      (legGainI C S w : ℂ) := by
  rw [beamformerLift_def, surfaceLiftT_def, trace_vecMulVec_quad, cascadedLegMatrixI_def,
    ← Matrix.mulVec_mulVec, diag_mulVec_comm, ← S.matT_def, ← effChannelI_def, legGainI_def]
@[simp] theorem trace_re_beamformerLift_surfaceLiftT (C : StarRisChannel M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) :
    ((cascadedLegMatrixI C)ᴴ * beamformerLift w * cascadedLegMatrixI C * surfaceLiftT S).trace.re =
      legGainI C S w := by
  rw [trace_beamformerLift_surfaceLiftT C S w, Complex.ofReal_re]
/-- Lifted trace identity $\mathrm{Tr}(\mathbf{q}_{\mathrm{O}}^H \mathbf{W} \mathbf{q}_{\mathrm{O}}
\mathbf{U}_{\mathrm{r}}) = \mathrm{legGainO}$. -/
theorem trace_beamformerLift_surfaceLiftR (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) :
    ((cascadedLegMatrixO C)ᴴ * beamformerLift w * cascadedLegMatrixO C * surfaceLiftR S).trace =
      (legGainO C S w : ℂ) := by
  rw [beamformerLift_def, surfaceLiftR_def, trace_vecMulVec_quad, cascadedLegMatrixO_def,
    ← Matrix.mulVec_mulVec, diag_mulVec_comm, ← S.matR_def, ← effChannelO_def, legGainO_def]
@[simp] theorem trace_re_beamformerLift_surfaceLiftR (C : StarRisChannel M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) :
    ((cascadedLegMatrixO C)ᴴ * beamformerLift w * cascadedLegMatrixO C * surfaceLiftR S).trace.re =
      legGainO C S w := by
  rw [trace_beamformerLift_surfaceLiftR C S w, Complex.ofReal_re]
/-- Lifted trace identity $\mathrm{Tr}(\mathbf{q}_{\mathrm{E},\mathrm{I}}
\mathbf{q}_{\mathrm{E},\mathrm{I}}^H \mathbf{U}_{\mathrm{t}}) = \mathrm{eveGainI}$. -/
theorem trace_cascadedEveVecI_surfaceLiftT (C : StarRisChannel M N) (S : StarRisSurface N) :
    (Matrix.vecMulVec (cascadedEveVecI C) (star (cascadedEveVecI C)) * surfaceLiftT S).trace =
      (eveGainI C S : ℂ) := by
  rw [surfaceLiftT_def S, trace_vecMulVec_mul_vecMulVec, eveGainI_def, eveChannelI_eq_sum]
  congr 3; simp only [dotProduct, Pi.star_apply, cascadedEveVecI_apply, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem trace_re_cascadedEveVecI_surfaceLiftT (C : StarRisChannel M N)
    (S : StarRisSurface N) :
    (Matrix.vecMulVec (cascadedEveVecI C) (star (cascadedEveVecI C)) * surfaceLiftT S).trace.re =
      eveGainI C S := by
  rw [trace_cascadedEveVecI_surfaceLiftT C S, Complex.ofReal_re]
/-- Lifted trace identity $\mathrm{Tr}(\mathbf{q}_{\mathrm{E},\mathrm{O}}
\mathbf{q}_{\mathrm{E},\mathrm{O}}^H \mathbf{U}_{\mathrm{r}}) = \mathrm{eveGainO}$. -/
theorem trace_cascadedEveVecO_surfaceLiftR (C : StarRisChannel M N) (S : StarRisSurface N) :
    (Matrix.vecMulVec (cascadedEveVecO C) (star (cascadedEveVecO C)) * surfaceLiftR S).trace =
      (eveGainO C S : ℂ) := by
  rw [surfaceLiftR_def S, trace_vecMulVec_mul_vecMulVec, eveGainO_def, eveChannelO_eq_sum]
  congr 3; simp only [dotProduct, Pi.star_apply, cascadedEveVecO_apply, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem trace_re_cascadedEveVecO_surfaceLiftR (C : StarRisChannel M N)
    (S : StarRisSurface N) :
    (Matrix.vecMulVec (cascadedEveVecO C) (star (cascadedEveVecO C)) * surfaceLiftR S).trace.re =
      eveGainO C S := by
  rw [trace_cascadedEveVecO_surfaceLiftR C S, Complex.ofReal_re]
/-- Unit-trace property $\mathrm{Tr}(\mathbf{W}) = 1$ of a lifted receive beamformer. -/
@[simp] theorem trace_beamformerLift (w : ReceiveBeamformer M) : (beamformerLift w).trace = 1 := by
  rw [beamformerLift_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_star_self_eq_norm_sq]
  exact_mod_cast w.sum_normSq_vec
/-- Positive semidefiniteness of `beamformerLift w`. -/
theorem posSemidef_beamformerLift (w : ReceiveBeamformer M) : (beamformerLift w).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star w.vec
/-- Positive semidefiniteness of `surfaceLiftT S`. -/
theorem posSemidef_surfaceLiftT (S : StarRisSurface N) : (surfaceLiftT S).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star S.vecT
/-- Positive semidefiniteness of `surfaceLiftR S`. -/
theorem posSemidef_surfaceLiftR (S : StarRisSurface N) : (surfaceLiftR S).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star S.vecR
/-- Exact rank-one property $\mathrm{rank}(\mathbf{w}\mathbf{w}^H) = 1$. -/
@[simp] theorem rank_beamformerLift (w : ReceiveBeamformer M) : (beamformerLift w).rank = 1 := by
  have hle : (beamformerLift w).rank ≤ 1 := by
    rw [beamformerLift_def]; exact Matrix.rank_vecMulVec_le w.vec (star w.vec)
  have hne : (beamformerLift w).rank ≠ 0 := by
    intro h0; rw [Matrix.rank_eq_finrank_span_cols, Module.finrank_zero_iff] at h0
    have hzero : beamformerLift w = 0 := by
      ext i j
      let c : Submodule.span ℂ (Set.range (beamformerLift w).col) :=
        ⟨(beamformerLift w).col j, Submodule.subset_span ⟨j, rfl⟩⟩
      exact congrFun (congrArg Subtype.val (Subsingleton.elim c 0)) i
    have htr := trace_beamformerLift w; rw [hzero, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  omega
/-- Rank bound $\mathrm{rank}(\mathbf{U}_{\mathrm{t}}) \le 1$ on a lifted transmission matrix. -/
theorem rank_surfaceLiftT_le_one (S : StarRisSurface N) : (surfaceLiftT S).rank ≤ 1 := by
  rw [surfaceLiftT_def]; exact Matrix.rank_vecMulVec_le S.vecT (star S.vecT)
/-- Rank bound $\mathrm{rank}(\mathbf{U}_{\mathrm{r}}) \le 1$ on a lifted reflection matrix. -/
theorem rank_surfaceLiftR_le_one (S : StarRisSurface N) : (surfaceLiftR S).rank ≤ 1 := by
  rw [surfaceLiftR_def]; exact Matrix.rank_vecMulVec_le S.vecR (star S.vecR)
@[simp] theorem surfaceLiftT_diag (S : StarRisSurface N) (n : Fin N) :
    surfaceLiftT S n n = (S.betaT n : ℂ) := by
  rw [surfaceLiftT_def, Matrix.vecMulVec_apply, Pi.star_apply, mul_star_self_eq_norm_sq,
    S.normSq_vecT]
@[simp] theorem surfaceLiftR_diag (S : StarRisSurface N) (n : Fin N) :
    surfaceLiftR S n n = (S.betaR n : ℂ) := by
  rw [surfaceLiftR_def, Matrix.vecMulVec_apply, Pi.star_apply, mul_star_self_eq_norm_sq,
    S.normSq_vecR]

/-- Diagonal energy-conservation inequality for lifted STAR-RIS matrices. -/
theorem surfaceLift_diag_add_re_le_one (S : StarRisSurface N) (n : Fin N) :
    (surfaceLiftT S n n + surfaceLiftR S n n).re ≤ 1 := by
  simp only [surfaceLiftT_diag, surfaceLiftR_diag, Complex.add_re, Complex.ofReal_re]
  exact S.energy_conservation n

private lemma exists_vecMulVec_of_posSemidef_rank_le_one {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.PosSemidef) (hrank : A.rank ≤ 1) :
    ∃ v : Fin K → ℂ, A = Matrix.vecMulVec v (star v) := by
  classical
  have hcard : Fintype.card {i : Fin K // hA.1.eigenvalues i ≠ 0} ≤ 1 := by
    rwa [← hA.1.rank_eq_card_non_zero_eigs]
  by_cases hex : ∃ i₀ : Fin K, hA.1.eigenvalues i₀ ≠ 0
  · rcases hex with ⟨i₀, hi₀⟩
    have hsub : Subsingleton {i : Fin K // hA.1.eigenvalues i ≠ 0} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard
    let U : Matrix (Fin K) (Fin K) ℂ := hA.1.eigenvectorUnitary
    let v : Fin K → ℂ := fun m ↦ (Real.sqrt (hA.1.eigenvalues i₀) : ℂ) * U m i₀
    refine ⟨v, ?_⟩
    rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    ext m₁ m₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, rclike_ofReal_eq,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_eq_single i₀]
    · simp only [v, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (hA.1.eigenvalues i₀) : ℂ) *
          (Real.sqrt (hA.1.eigenvalues i₀) : ℂ) = (hA.1.eigenvalues i₀ : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg i₀)
      rw [← hsq]; ring
    · intro i _ hne
      have heig0 : hA.1.eigenvalues i = 0 := by
        by_contra hnz; exact hne (congrArg Subtype.val (hsub.elim ⟨i, hnz⟩ ⟨i₀, hi₀⟩))
      simp [heig0]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  · push Not at hex
    have hzero : A = 0 := hA.1.eigenvalues_eq_zero_iff.mp (funext hex)
    exact ⟨0, by ext m₁ m₂; simp [hzero]⟩

private lemma exists_polar_in_Icc_two_pi (z : ℂ) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), (‖z‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = z := by
  by_cases harg : 0 ≤ Complex.arg z
  · refine ⟨Complex.arg z, ⟨harg, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩, ?_⟩
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  · push Not at harg
    refine ⟨Complex.arg z + 2 * Real.pi,
      ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    have hexp : Complex.exp (Complex.I * ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      push_cast; rw [mul_add, Complex.exp_add, mul_comm Complex.I (Complex.arg z : ℂ),
        show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, Complex.norm_mul_exp_arg_mul_I]

/-- Every positive semidefinite unit-trace matrix $\mathbf{W}$ of rank at most $1$ arises as
`beamformerLift w` for a normalized `ReceiveBeamformer M`. -/
theorem exists_receiveBeamformer_of_posSemidef_rank_le_one {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) (htr : W.trace = 1) (hrank : W.rank ≤ 1) :
    ∃ w : ReceiveBeamformer M, W = beamformerLift w := by
  rcases exists_vecMulVec_of_posSemidef_rank_le_one hW hrank with ⟨v, rfl⟩
  have hnorm : (∑ m : Fin M, ‖v m‖ ^ 2) = 1 := by
    have htr' := congrArg Complex.re htr
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      mul_star_self_eq_norm_sq, Complex.re_sum, Complex.ofReal_re, Complex.one_re] using htr'
  exact ⟨⟨v, hnorm⟩, rfl⟩

/-- Every pair of positive semidefinite matrices $\mathbf{U}_{\mathrm{t}}, \mathbf{U}_{\mathrm{r}}$
of rank at most $1$ with diagonal real sum at most $1$ arises from a `StarRisSurface N`. -/
theorem exists_starRisSurface_of_posSemidef_rank_le_one {Ut Ur : Matrix (Fin N) (Fin N) ℂ}
    (hUt : Ut.PosSemidef) (hUr : Ur.PosSemidef) (hrankT : Ut.rank ≤ 1) (hrankR : Ur.rank ≤ 1)
    (hdiag : ∀ n : Fin N, (Ut n n + Ur n n).re ≤ 1) :
    ∃ S : StarRisSurface N, Ut = surfaceLiftT S ∧ Ur = surfaceLiftR S := by
  rcases exists_vecMulVec_of_posSemidef_rank_le_one hUt hrankT with ⟨uT, rfl⟩
  rcases exists_vecMulVec_of_posSemidef_rank_le_one hUr hrankR with ⟨uR, rfl⟩
  choose θT hθT_mem hθT_eq using fun n : Fin N ↦ exists_polar_in_Icc_two_pi (uT n)
  choose θR hθR_mem hθR_eq using fun n : Fin N ↦ exists_polar_in_Icc_two_pi (uR n)
  have henergy : ∀ n : Fin N, ‖uT n‖ ^ 2 + ‖uR n‖ ^ 2 ≤ 1 := fun n ↦ by
    simpa only [Matrix.vecMulVec_apply, Pi.star_apply, mul_star_self_eq_norm_sq,
      Complex.add_re, Complex.ofReal_re] using hdiag n
  let S : StarRisSurface N := ⟨fun n ↦ ‖uT n‖ ^ 2, fun n ↦ ‖uR n‖ ^ 2, θT, θR,
    fun _ ↦ sq_nonneg _, fun _ ↦ sq_nonneg _, henergy, fun n ↦ (hθT_mem n).1,
    fun n ↦ (hθT_mem n).2, fun n ↦ (hθR_mem n).1, fun n ↦ (hθR_mem n).2⟩
  have hvecT : S.vecT = uT := by
    ext n; rw [StarRisSurface.vecT_apply]; simp [S, Real.sqrt_sq (norm_nonneg (uT n)), hθT_eq n]
  have hvecR : S.vecR = uR := by
    ext n; rw [StarRisSurface.vecR_apply]; simp [S, Real.sqrt_sq (norm_nonneg (uR n)), hθR_eq n]
  exact ⟨S, by rw [surfaceLiftT_def, hvecT], by rw [surfaceLiftR_def, hvecR]⟩

/-- On `sampleChannel` and `sampleSurface`, forming the Hadamard wiretap vector without complex
conjugation on `hI` yields trace $1/16 \neq 9/16 = \mathrm{eveGainI}$. -/
theorem unconjCascadedEveVecI_counterexample :
    let qUnconj : Fin 2 → ℂ := fun n ↦ sampleChannel.hE n * sampleChannel.hI n
    (Matrix.vecMulVec qUnconj (star qUnconj) * surfaceLiftT sampleSurface).trace.re = 1 / 16 ∧
      eveGainI sampleChannel sampleSurface = 9 / 16 ∧
      (Matrix.vecMulVec qUnconj (star qUnconj) * surfaceLiftT sampleSurface).trace.re ≠
        eveGainI sampleChannel sampleSurface := by
  intro qUnconj
  have htr :
      (Matrix.vecMulVec qUnconj (star qUnconj) * surfaceLiftT sampleSurface).trace.re = 1 / 16 := by
    rw [surfaceLiftT_def, trace_vecMulVec_mul_vecMulVec, Complex.ofReal_re]
    have hdot : star qUnconj ⬝ᵥ sampleSurface.vecT = (1 / 4 : ℂ) := by
      apply Complex.ext <;>
        norm_num [qUnconj, dotProduct, Fin.sum_univ_two, sampleSurface_vecT_zero,
          sampleSurface_vecT_one]
    rw [hdot]; norm_num
  exact ⟨htr, sample_eveGainI, by rw [htr, sample_eveGainI]; norm_num⟩

end Lifting

/-! ### Polarization identity and first-order Taylor bounds -/

section Polarization

private lemma frobenius_norm_sq {P Q : ℕ} (X : Matrix (Fin P) (Fin Q) ℂ) :
    ‖X‖ ^ 2 = ∑ i : Fin P, ∑ j : Fin Q, ‖X i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ i : Fin P, ∑ j : Fin Q, ‖X i j‖ ^ (2 : ℝ)) =
      ∑ i : Fin P, ∑ j : Fin Q, ‖X i j‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖X i j‖
  rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma frobenius_sub_sq {P Q : ℕ} (U V : Matrix (Fin P) (Fin Q) ℂ) :
    ‖U - V‖ ^ 2 = ‖U‖ ^ 2 + ‖V‖ ^ 2 - 2 * (U * Vᴴ).trace.re := by
  have hpt : ∀ x y : ℂ, ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * star y).re := fun x y ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [frobenius_norm_sq, frobenius_norm_sq, frobenius_norm_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Matrix.sub_apply]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma frobenius_polarization_conjTranspose {P Q : ℕ} (X Y : Matrix (Fin P) (Fin Q) ℂ) :
    ‖X + Y‖ ^ 2 - ‖X - Y‖ ^ 2 = 4 * (X * Yᴴ).trace.re := by
  have hpt : ∀ x y : ℂ, ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (x * star y).re := fun x y ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]; ring
  rw [frobenius_norm_sq, frobenius_norm_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Matrix.add_apply, Matrix.sub_apply]
  simp_rw [← Finset.sum_sub_distrib, hpt, ← Finset.mul_sum]

/-- Imaginary part of the trace of the product of two Hermitian matrices vanishes. -/
theorem hermitian_trace_mul_im_eq_zero {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Frobenius-norm polarization identity for Hermitian matrices. -/
theorem hermitian_trace_mul_eq_frobenius_polarization {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (_hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.re = (‖A + B‖ ^ 2 - ‖A - B‖ ^ 2) / 4 := by
  have hpol := frobenius_polarization_conjTranspose A B; rw [hB.eq] at hpol; linarith

/-- Complex-valued polarization identity for Hermitian matrices. -/
theorem hermitian_trace_mul_eq_ofReal_polarization {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = (((‖A + B‖ ^ 2 - ‖A - B‖ ^ 2) / 4 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [hermitian_trace_mul_eq_frobenius_polarization hA hB, Complex.ofReal_re]
  · rw [hermitian_trace_mul_im_eq_zero hA hB, Complex.ofReal_im]

/-- Concave first-order Taylor lower-bound surrogate for $4 \mathrm{Re}(\mathrm{Tr}(\mathbf{A}
\mathbf{B}))$. -/
def polarizationLowerRhs {N : ℕ} (A B At Bt : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  2 * ((A + B) * (At + Bt)ᴴ).trace.re - ‖At + Bt‖ ^ 2 - ‖A - B‖ ^ 2
theorem polarizationLowerRhs_def {N : ℕ} (A B At Bt : Matrix (Fin N) (Fin N) ℂ) :
    polarizationLowerRhs A B At Bt =
      2 * ((A + B) * (At + Bt)ᴴ).trace.re - ‖At + Bt‖ ^ 2 - ‖A - B‖ ^ 2 := by rfl

/-- Tightness of `polarizationLowerRhs` at the expansion point. -/
theorem polarizationLowerRhs_self {N : ℕ} {At Bt : Matrix (Fin N) (Fin N) ℂ}
    (hAt : At.IsHermitian) (hBt : Bt.IsHermitian) :
    polarizationLowerRhs At Bt At Bt = 4 * (At * Bt).trace.re := by
  rw [polarizationLowerRhs_def]
  have h0 := frobenius_sub_sq (At + Bt) (At + Bt); rw [sub_self, norm_zero, sq, zero_mul] at h0
  linarith [hermitian_trace_mul_eq_frobenius_polarization hAt hBt]

/-- Global lower-bound property `polarizationLowerRhs A B At Bt ≤ 4 * (A * B).trace.re`. -/
theorem polarizationLowerRhs_le_four_mul_trace_re {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (At Bt : Matrix (Fin N) (Fin N) ℂ) :
    polarizationLowerRhs A B At Bt ≤ 4 * (A * B).trace.re := by
  rw [polarizationLowerRhs_def, hermitian_trace_mul_eq_frobenius_polarization hA hB]
  have hnn : 0 ≤ ‖(A + B) - (At + Bt)‖ ^ 2 := sq_nonneg _; rw [frobenius_sub_sq] at hnn; linarith

/-- Any slack `tLow` with $4 t_{\mathrm{low}} \le \mathrm{polarizationLowerRhs}$ lower bounds
`(A * B).trace.re`. -/
theorem le_trace_re_of_polarizationLowerRhs {N : ℕ} {A B At Bt : Matrix (Fin N) (Fin N) ℂ}
    {tLow : ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : 4 * tLow ≤ polarizationLowerRhs A B At Bt) : tLow ≤ (A * B).trace.re := by
  linarith [polarizationLowerRhs_le_four_mul_trace_re hA hB At Bt]

/-- Tight convex first-order Taylor upper-bound surrogate for
$4 \mathrm{Re}(\mathrm{Tr}(\mathbf{A}\mathbf{B}))$. -/
def polarizationUpperRhs {N : ℕ} (A B At Bt : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  -2 * ((A - B) * (At - Bt)ᴴ).trace.re + ‖At - Bt‖ ^ 2 + ‖A + B‖ ^ 2
theorem polarizationUpperRhs_def {N : ℕ} (A B At Bt : Matrix (Fin N) (Fin N) ℂ) :
    polarizationUpperRhs A B At Bt =
      -2 * ((A - B) * (At - Bt)ᴴ).trace.re + ‖At - Bt‖ ^ 2 + ‖A + B‖ ^ 2 := by rfl
/-- Printed upper-bound expression with
$+\|\widetilde{\mathbf{A}} + \widetilde{\mathbf{B}}\|_F^2$. -/
def polarizationUpperPrintedRhs {N : ℕ} (A B At Bt : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  -2 * ((A - B) * (At - Bt)ᴴ).trace.re + ‖At + Bt‖ ^ 2 + ‖A + B‖ ^ 2
theorem polarizationUpperPrintedRhs_def {N : ℕ} (A B At Bt : Matrix (Fin N) (Fin N) ℂ) :
    polarizationUpperPrintedRhs A B At Bt =
      -2 * ((A - B) * (At - Bt)ᴴ).trace.re + ‖At + Bt‖ ^ 2 + ‖A + B‖ ^ 2 := by rfl
/-- Tightness of `polarizationUpperRhs` at the expansion point. -/
theorem polarizationUpperRhs_self {N : ℕ} {At Bt : Matrix (Fin N) (Fin N) ℂ}
    (hAt : At.IsHermitian) (hBt : Bt.IsHermitian) :
    polarizationUpperRhs At Bt At Bt = 4 * (At * Bt).trace.re := by
  rw [polarizationUpperRhs_def]
  have h0 := frobenius_sub_sq (At - Bt) (At - Bt); rw [sub_self, norm_zero, sq, zero_mul] at h0
  linarith [hermitian_trace_mul_eq_frobenius_polarization hAt hBt]
/-- Global upper-bound property `4 * (A * B).trace.re ≤ polarizationUpperRhs A B At Bt`. -/
theorem four_mul_trace_re_le_polarizationUpperRhs {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (At Bt : Matrix (Fin N) (Fin N) ℂ) :
    4 * (A * B).trace.re ≤ polarizationUpperRhs A B At Bt := by
  rw [polarizationUpperRhs_def, hermitian_trace_mul_eq_frobenius_polarization hA hB]
  have hnn : 0 ≤ ‖(A - B) - (At - Bt)‖ ^ 2 := sq_nonneg _; rw [frobenius_sub_sq] at hnn; linarith
/-- Any slack `tUp` with `polarizationUpperRhs ≤ 4 * tUp` upper bounds `(A * B).trace.re`. -/
theorem trace_re_le_of_polarizationUpperRhs {N : ℕ} {A B At Bt : Matrix (Fin N) (Fin N) ℂ}
    {tUp : ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : polarizationUpperRhs A B At Bt ≤ 4 * tUp) : (A * B).trace.re ≤ tUp := by
  linarith [four_mul_trace_re_le_polarizationUpperRhs hA hB At Bt]
/-- Real part of the trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem posSemidef_trace_mul_re_nonneg {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let U : Matrix (Fin N) (Fin N) ℂ := hA.1.eigenvectorUnitary
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues)
  have hspec : A = U * D * Uᴴ := by
    have hs := hA.1.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
  let C : Matrix (Fin N) (Fin N) ℂ := Uᴴ * B * U
  have htr : (A * B).trace = (D * C).trace := by
    dsimp only [C]
    rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc D]
  have hC : C.PosSemidef := hB.conjTranspose_mul_mul_same U
  rw [htr, Matrix.trace]
  simp only [D, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply, rclike_ofReal_eq,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hA.eigenvalues_nonneg i) (Complex.nonneg_iff.mp (hC.diag_nonneg (i := i))).1
/-- For positive semidefinite `At, Bt`, `polarizationUpperRhs ≤ polarizationUpperPrintedRhs`. -/
theorem polarizationUpperRhs_le_printed {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    {At Bt : Matrix (Fin N) (Fin N) ℂ} (hAt : At.PosSemidef) (hBt : Bt.PosSemidef) :
    polarizationUpperRhs A B At Bt ≤ polarizationUpperPrintedRhs A B At Bt := by
  rw [polarizationUpperRhs_def, polarizationUpperPrintedRhs_def]
  linarith [hermitian_trace_mul_eq_frobenius_polarization hAt.1 hBt.1,
    posSemidef_trace_mul_re_nonneg hAt hBt]
/-- When `At * Bt = 0` for Hermitian `At, Bt`, printed and tight upper expressions coincide. -/
theorem polarizationUpperPrintedRhs_eq_of_mul_eq_zero {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    {At Bt : Matrix (Fin N) (Fin N) ℂ} (hAt : At.IsHermitian) (hBt : Bt.IsHermitian)
    (hzero : At * Bt = 0) :
    polarizationUpperPrintedRhs A B At Bt = polarizationUpperRhs A B At Bt := by
  rw [polarizationUpperPrintedRhs_def, polarizationUpperRhs_def]
  have hpol := hermitian_trace_mul_eq_frobenius_polarization hAt hBt
  rw [hzero, Matrix.trace_zero, Complex.zero_re] at hpol; linarith
/-- Any slack `tUp` with `polarizationUpperPrintedRhs ≤ 4 * tUp` around positive semidefinite `At`
and `Bt` upper bounds `(A * B).trace.re`. -/
theorem trace_re_le_of_polarizationUpperPrintedRhs {N : ℕ} {A B At Bt : Matrix (Fin N) (Fin N) ℂ}
    {tUp : ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAt : At.PosSemidef)
    (hBt : Bt.PosSemidef) (hle : polarizationUpperPrintedRhs A B At Bt ≤ 4 * tUp) :
    (A * B).trace.re ≤ tUp :=
  trace_re_le_of_polarizationUpperRhs hA hB
    ((polarizationUpperRhs_le_printed A B hAt hBt).trans hle)
end Polarization

/-! ### Conservative SIC and SINR bounds and bilinear convex upper surrogate -/

section Surrogates
variable {M N : ℕ}

/-- Linear conservative SIC decoding-order constraint in channel-gain slack variables. -/
def IsConservativeSicFeasible (order : SicOrder) (pI pO tLowI tUpI tLowO tUpO : ℝ) : Prop :=
  match order with
  | .indoorFirst => pO * tUpO ≤ pI * tLowI
  | .outdoorFirst => pI * tUpI ≤ pO * tLowO
theorem isConservativeSicFeasible_def (order : SicOrder) (pI pO tLowI tUpI tLowO tUpO : ℝ) :
    IsConservativeSicFeasible order pI pO tLowI tUpI tLowO tUpO =
      match order with
      | .indoorFirst => pO * tUpO ≤ pI * tLowI
      | .outdoorFirst => pI * tUpI ≤ pO * tLowO := by rfl
/-- Conservative SIC slack feasibility implies exact `IsSicFeasible` when slacks bracket gains. -/
theorem isSicFeasible_of_conservative (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) {pI pO tLowI tUpI tLowO tUpO : ℝ}
    (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) (htLowI : tLowI ≤ legGainI C S w)
    (htUpI : legGainI C S w ≤ tUpI) (htLowO : tLowO ≤ legGainO C S w)
    (htUpO : legGainO C S w ≤ tUpO)
    (hcons : IsConservativeSicFeasible order pI pO tLowI tUpI tLowO tUpO) :
    IsSicFeasible C S w order pI pO := by
  cases order <;> rw [isConservativeSicFeasible_def] at hcons
  · exact (isSicFeasible_indoorFirst C S w pI pO).mpr
      ((mul_le_mul_of_nonneg_left htUpO hpO).trans
        (hcons.trans (mul_le_mul_of_nonneg_left htLowI hpI)))
  · exact (isSicFeasible_outdoorFirst C S w pI pO).mpr
      ((mul_le_mul_of_nonneg_left htUpI hpI).trans
        (hcons.trans (mul_le_mul_of_nonneg_left htLowO hpO)))
/-- Conservative lower-bound SINR $\gamma_{\mathrm{I}}^{\mathrm{lower}}$ for the indoor user. -/
def lowerSinrI (order : SicOrder) (pI pO σSq tLowI tUpO : ℝ) : ℝ :=
  (pI * tLowI) / (order.uI * pO * tUpO + σSq)
theorem lowerSinrI_def (order : SicOrder) (pI pO σSq tLowI tUpO : ℝ) :
    lowerSinrI order pI pO σSq tLowI tUpO = (pI * tLowI) / (order.uI * pO * tUpO + σSq) := by rfl
/-- Conservative lower-bound SINR $\gamma_{\mathrm{O}}^{\mathrm{lower}}$ for the outdoor user. -/
def lowerSinrO (order : SicOrder) (pI pO σSq tLowO tUpI : ℝ) : ℝ :=
  (pO * tLowO) / (order.uO * pI * tUpI + σSq)
theorem lowerSinrO_def (order : SicOrder) (pI pO σSq tLowO tUpI : ℝ) :
    lowerSinrO order pI pO σSq tLowO tUpI = (pO * tLowO) / (order.uO * pI * tUpI + σSq) := by rfl

private lemma lower_ratio_le {p c g₁ g₂ σSq tLow tUp : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hσ : 0 < σSq) (htLow : tLow ≤ g₁) (htUp : g₂ ≤ tUp) :
    (p * tLow) / (c * tUp + σSq) ≤ (p * g₁) / (c * g₂ + σSq) := by
  have hden_pos : 0 < c * g₂ + σSq := add_pos_of_nonneg_of_pos (mul_nonneg hc hg₂) hσ
  have hden_up_pos : 0 < c * tUp + σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hc (hg₂.trans htUp)) hσ
  by_cases ht_nn : 0 ≤ tLow
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htLow hp) hden_up_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hp hg₁) hden_pos
        (add_le_add_left (mul_le_mul_of_nonneg_left htUp hc) σSq))
  · push Not at ht_nn
    exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp ht_nn.le)
      hden_up_pos.le).trans (div_nonneg (mul_nonneg hp hg₁) hden_pos.le)

/-- When `tLowI ≤ legGainI` and `legGainO ≤ tUpO`, `lowerSinrI` lower bounds `sinrI`. -/
theorem lowerSinrI_le_sinrI (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) {pI pO tLowI tUpO : ℝ}
    (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) (htLowI : tLowI ≤ legGainI C S w)
    (htUpO : legGainO C S w ≤ tUpO) :
    lowerSinrI order pI pO C.noiseVar tLowI tUpO ≤ sinrI C S w order pI pO := by
  rw [lowerSinrI_def, sinrI_eq]
  exact lower_ratio_le hpI (mul_nonneg order.uI_nonneg hpO) (legGainI_nonneg C S w)
    (legGainO_nonneg C S w) C.noiseVar_pos htLowI htUpO
/-- When `tLowO ≤ legGainO` and `legGainI ≤ tUpI`, `lowerSinrO` lower bounds `sinrO`. -/
theorem lowerSinrO_le_sinrO (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) {pI pO tLowO tUpI : ℝ}
    (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) (htLowO : tLowO ≤ legGainO C S w)
    (htUpI : legGainI C S w ≤ tUpI) :
    lowerSinrO order pI pO C.noiseVar tLowO tUpI ≤ sinrO C S w order pI pO := by
  rw [lowerSinrO_def, sinrO_eq]
  exact lower_ratio_le hpO (mul_nonneg order.uO_nonneg hpI) (legGainO_nonneg C S w)
    (legGainI_nonneg C S w) C.noiseVar_pos htLowO htUpI
/-- Bilinear slack constraint bounding the lower SINR of the first-decoded signal by $\varphi$. -/
def IsStrongSinrSlackFeasible (order : SicOrder) (pI pO σSq tLowI tUpI tLowO tUpO φ : ℝ) : Prop :=
  match order with
  | .indoorFirst => (pO * tUpO + σSq) * φ ≤ pI * tLowI
  | .outdoorFirst => (pI * tUpI + σSq) * φ ≤ pO * tLowO
theorem isStrongSinrSlackFeasible_def (order : SicOrder)
    (pI pO σSq tLowI tUpI tLowO tUpO φ : ℝ) :
    IsStrongSinrSlackFeasible order pI pO σSq tLowI tUpI tLowO tUpO φ =
      match order with
      | .indoorFirst => (pO * tUpO + σSq) * φ ≤ pI * tLowI
      | .outdoorFirst => (pI * tUpI + σSq) * φ ≤ pO * tLowO := by rfl
/-- Under `.indoorFirst`, `IsStrongSinrSlackFeasible` implies `φ ≤ lowerSinrI` and `φ ≤ sinrI`. -/
theorem le_sinrI_of_strongSinrSlackFeasible (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) {pI pO tLowI tUpI tLowO tUpO φ : ℝ}
    (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) (htLowI : tLowI ≤ legGainI C S w)
    (htUpO : legGainO C S w ≤ tUpO)
    (hφ : IsStrongSinrSlackFeasible .indoorFirst pI pO C.noiseVar tLowI tUpI tLowO tUpO φ) :
    φ ≤ lowerSinrI .indoorFirst pI pO C.noiseVar tLowI tUpO ∧
      φ ≤ sinrI C S w .indoorFirst pI pO := by
  rw [isStrongSinrSlackFeasible_def] at hφ
  have hden : 0 < pO * tUpO + C.noiseVar :=
    add_pos_of_nonneg_of_pos (mul_nonneg hpO ((legGainO_nonneg C S w).trans htUpO)) C.noiseVar_pos
  have hle : φ ≤ lowerSinrI .indoorFirst pI pO C.noiseVar tLowI tUpO := by
    rw [lowerSinrI_def, SicOrder.uI_indoorFirst, one_mul, le_div_iff₀ hden]; linarith
  exact ⟨hle, hle.trans (lowerSinrI_le_sinrI C S w .indoorFirst hpI hpO htLowI htUpO)⟩
/-- Under `.outdoorFirst`, `IsStrongSinrSlackFeasible` implies `φ ≤ lowerSinrO` and `φ ≤ sinrO`. -/
theorem le_sinrO_of_strongSinrSlackFeasible (C : StarRisChannel M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) {pI pO tLowI tUpI tLowO tUpO φ : ℝ}
    (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) (htLowO : tLowO ≤ legGainO C S w)
    (htUpI : legGainI C S w ≤ tUpI)
    (hφ : IsStrongSinrSlackFeasible .outdoorFirst pI pO C.noiseVar tLowI tUpI tLowO tUpO φ) :
    φ ≤ lowerSinrO .outdoorFirst pI pO C.noiseVar tLowO tUpI ∧
      φ ≤ sinrO C S w .outdoorFirst pI pO := by
  rw [isStrongSinrSlackFeasible_def] at hφ
  have hden : 0 < pI * tUpI + C.noiseVar :=
    add_pos_of_nonneg_of_pos (mul_nonneg hpI ((legGainI_nonneg C S w).trans htUpI)) C.noiseVar_pos
  have hle : φ ≤ lowerSinrO .outdoorFirst pI pO C.noiseVar tLowO tUpI := by
    rw [lowerSinrO_def, SicOrder.uO_outdoorFirst, one_mul, le_div_iff₀ hden]; linarith
  exact ⟨hle, hle.trans (lowerSinrO_le_sinrO C S w .outdoorFirst hpI hpO htLowO htUpI)⟩
/-- Bilinear coupling function $H(\mathfrak{T}^{\mathrm{upper}}, \varphi) =
(P \mathfrak{T}^{\mathrm{upper}} + \sigma^2) \varphi$. -/
def bilinearTerm (p σSq tUp φ : ℝ) : ℝ := (p * tUp + σSq) * φ
theorem bilinearTerm_def (p σSq tUp φ : ℝ) :
    bilinearTerm p σSq tUp φ = (p * tUp + σSq) * φ := by rfl
/-- Parameterized convex upper surrogate $\widehat{H}(\mathfrak{T}^{\mathrm{upper}}, \varphi,
\varpi) = \frac{1}{2}(\varpi (P \mathfrak{T}^{\mathrm{upper}} + \sigma^2)^2 +
\varphi^2 / \varpi)$. -/
def beckUpperApprox (p σSq tUp φ ϖ : ℝ) : ℝ :=
  (ϖ * (p * tUp + σSq) ^ 2 + φ ^ 2 / ϖ) / 2
theorem beckUpperApprox_def (p σSq tUp φ ϖ : ℝ) :
    beckUpperApprox p σSq tUp φ ϖ = (ϖ * (p * tUp + σSq) ^ 2 + φ ^ 2 / ϖ) / 2 := by rfl
/-- Tight weight parameter $\varpi = \frac{\varphi}{P \mathfrak{T}^{\mathrm{upper}} + \sigma^2}$. -/
def beckWeight (p σSq tUp φ : ℝ) : ℝ := φ / (p * tUp + σSq)
theorem beckWeight_def (p σSq tUp φ : ℝ) : beckWeight p σSq tUp φ = φ / (p * tUp + σSq) := by rfl
/-- For strictly positive weight $0 < \varpi$, `beckUpperApprox` majorizes `bilinearTerm`. -/
theorem bilinearTerm_le_beckUpperApprox (p σSq tUp φ : ℝ) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    bilinearTerm p σSq tUp φ ≤ beckUpperApprox p σSq tUp φ ϖ := by
  rw [bilinearTerm_def, beckUpperApprox_def]
  have hdiff : (ϖ * (p * tUp + σSq) ^ 2 + φ ^ 2 / ϖ) / 2 - (p * tUp + σSq) * φ =
      (ϖ * (p * tUp + σSq) - φ) ^ 2 / (2 * ϖ) := by field_simp [hϖ.ne']; ring
  have hnn : 0 ≤ (ϖ * (p * tUp + σSq) - φ) ^ 2 / (2 * ϖ) := by positivity
  linarith
/-- Joint convexity of `(tUp, φ) ↦ beckUpperApprox p σSq tUp φ ϖ` on `ℝ × ℝ` for $0 < \varpi$. -/
theorem convexOn_beckUpperApprox (p σSq : ℝ) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    ConvexOn ℝ Set.univ (fun x : ℝ × ℝ ↦ beckUpperApprox p σSq x.1 x.2 ϖ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [beckUpperApprox_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hdiff : a * ((ϖ * (p * x.1 + σSq) ^ 2 + x.2 ^ 2 / ϖ) / 2) +
      b * ((ϖ * (p * y.1 + σSq) ^ 2 + y.2 ^ 2 / ϖ) / 2) -
      (ϖ * (p * (a * x.1 + b * y.1) + σSq) ^ 2 + (a * x.2 + b * y.2) ^ 2 / ϖ) / 2 =
      (a * b / 2) * (ϖ * (p * (x.1 - y.1)) ^ 2 + (x.2 - y.2) ^ 2 / ϖ) := by
    have h1 : σSq = (a + b) * σSq := by rw [hab, one_mul]
    conv_lhs => arg 2; arg 1; arg 1; arg 2; arg 1; rw [h1]
    field_simp [hϖ.ne']; have hb_eq : b = 1 - a := by linarith
    subst hb_eq; ring
  have hnn : 0 ≤ (a * b / 2) * (ϖ * (p * (x.1 - y.1)) ^ 2 + (x.2 - y.2) ^ 2 / ϖ) := by positivity
  linarith
/-- Convexified SINR slack constraint replacing `bilinearTerm` by `beckUpperApprox`. -/
def IsBeckSlackFeasible (order : SicOrder)
    (pI pO σSq tLowI tUpI tLowO tUpO φ ϖOr ϖIt : ℝ) : Prop :=
  match order with
  | .indoorFirst => beckUpperApprox pO σSq tUpO φ ϖOr ≤ pI * tLowI
  | .outdoorFirst => beckUpperApprox pI σSq tUpI φ ϖIt ≤ pO * tLowO
theorem isBeckSlackFeasible_def (order : SicOrder)
    (pI pO σSq tLowI tUpI tLowO tUpO φ ϖOr ϖIt : ℝ) :
    IsBeckSlackFeasible order pI pO σSq tLowI tUpI tLowO tUpO φ ϖOr ϖIt =
      match order with
      | .indoorFirst => beckUpperApprox pO σSq tUpO φ ϖOr ≤ pI * tLowI
      | .outdoorFirst => beckUpperApprox pI σSq tUpI φ ϖIt ≤ pO * tLowO := by rfl
/-- For positive weights $0 < \varpi_{\mathrm{O},\mathrm{r}}, \varpi_{\mathrm{I},\mathrm{t}}$,
`IsBeckSlackFeasible` implies `IsStrongSinrSlackFeasible`. -/
theorem isStrongSinrSlackFeasible_of_beckSlack {order : SicOrder}
    {pI pO σSq tLowI tUpI tLowO tUpO φ ϖOr ϖIt : ℝ} (hϖOr : 0 < ϖOr) (hϖIt : 0 < ϖIt)
    (hbeck : IsBeckSlackFeasible order pI pO σSq tLowI tUpI tLowO tUpO φ ϖOr ϖIt) :
    IsStrongSinrSlackFeasible order pI pO σSq tLowI tUpI tLowO tUpO φ := by
  cases order <;> rw [isBeckSlackFeasible_def] at hbeck <;>
    rw [isStrongSinrSlackFeasible_def, ← bilinearTerm_def]
  · exact (bilinearTerm_le_beckUpperApprox pO σSq tUpO φ hϖOr).trans hbeck
  · exact (bilinearTerm_le_beckUpperApprox pI σSq tUpI φ hϖIt).trans hbeck
/-- Counterexample showing $\varpi = -1 \neq 0$ yields `beckUpperApprox < bilinearTerm` for positive
physical arguments. -/
theorem beckUpperApprox_lt_bilinearTerm_counterexample :
    (-1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 ∧ beckUpperApprox 1 1 1 1 (-1) < bilinearTerm 1 1 1 1 := by
  rw [beckUpperApprox_def, bilinearTerm_def]; norm_num
/-- Strict positivity of `beckWeight p σSq tUp φ`. -/
theorem beckWeight_pos {p σSq tUp φ : ℝ} (hp : 0 ≤ p) (hσ : 0 < σSq) (ht : 0 ≤ tUp)
    (hφ : 0 < φ) : 0 < beckWeight p σSq tUp φ := by
  rw [beckWeight_def]; exact div_pos hφ (add_pos_of_nonneg_of_pos (mul_nonneg hp ht) hσ)
/-- Value tightness of `beckUpperApprox` at `ϖ = beckWeight p σSq tUp φ`. -/
theorem beckUpperApprox_eq_bilinearTerm_at_beckWeight {p σSq tUp φ : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σSq) (ht : 0 ≤ tUp) (hφ : 0 < φ) :
    beckUpperApprox p σSq tUp φ (beckWeight p σSq tUp φ) = bilinearTerm p σSq tUp φ := by
  rw [beckUpperApprox_def, beckWeight_def, bilinearTerm_def]
  have hden : p * tUp + σSq ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hp ht) hσ).ne'
  field_simp [hden, hφ.ne']; ring
/-- Partial derivatives with respect to `tUp` of `bilinearTerm` and `beckUpperApprox` at
`beckWeight`. -/
theorem hasDerivAt_beckUpperApprox_and_bilinearTerm_tUp {p σSq tUp φ : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σSq) (ht : 0 ≤ tUp) (_hφ : 0 < φ) :
    HasDerivAt (fun t ↦ beckUpperApprox p σSq t φ (beckWeight p σSq tUp φ)) (p * φ) tUp ∧
      HasDerivAt (fun t ↦ bilinearTerm p σSq t φ) (p * φ) tUp := by
  let ϖ := beckWeight p σSq tUp φ
  have hden : p * tUp + σSq ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hp ht) hσ).ne'
  have hlin : HasDerivAt (fun t ↦ p * t + σSq) p tUp := by
    simpa using ((hasDerivAt_id tUp).const_mul p).add_const σSq
  refine ⟨?_, by simpa [bilinearTerm_def] using hlin.mul_const φ⟩
  have hdiv : HasDerivAt (fun t ↦ beckUpperApprox p σSq t φ ϖ)
      ((ϖ * (((2 : ℕ) : ℝ) * (p * tUp + σSq) ^ (2 - 1) * p)) / 2) tUp := by
    simpa only [beckUpperApprox_def] using
      (((hlin.fun_pow 2).const_mul ϖ).add_const (φ ^ 2 / ϖ)).div_const 2
  convert hdiv using 1
  simp only [ϖ, beckWeight_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hden]
/-- Partial derivatives with respect to `φ` of `bilinearTerm` and `beckUpperApprox` at
`beckWeight`. -/
theorem hasDerivAt_beckUpperApprox_and_bilinearTerm_phi {p σSq tUp φ : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σSq) (ht : 0 ≤ tUp) (hφ : 0 < φ) :
    HasDerivAt (fun v ↦ beckUpperApprox p σSq tUp v (beckWeight p σSq tUp φ))
        (p * tUp + σSq) φ ∧
      HasDerivAt (fun v ↦ bilinearTerm p σSq tUp v) (p * tUp + σSq) φ := by
  let ϖ := beckWeight p σSq tUp φ
  have hϖ : ϖ ≠ 0 := (beckWeight_pos hp hσ ht hφ).ne'
  have hden : p * tUp + σSq ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hp ht) hσ).ne'
  refine ⟨?_, by simpa [bilinearTerm_def, mul_one] using (hasDerivAt_id φ).const_mul _⟩
  have hdiv : HasDerivAt (fun v ↦ beckUpperApprox p σSq tUp v ϖ)
      (((((2 : ℕ) : ℝ) * φ ^ (2 - 1) * 1) / ϖ) / 2) φ := by
    simpa only [beckUpperApprox_def, id_eq] using
      ((((hasDerivAt_id φ).fun_pow 2).div_const ϖ).const_add
        (ϖ * (p * tUp + σSq) ^ 2)).div_const 2
  convert hdiv using 1
  simp only [ϖ, beckWeight_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  field_simp [hden, hφ.ne', hϖ]
/-- First-order value and gradient tightness of `beckUpperApprox` at a strictly positive weight
$\varpi > 0$. -/
theorem exists_beck_tight_parameter {p σSq tUp φ : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σSq) (ht : 0 < tUp) (hφ : 0 < φ) :
    ∃ ϖ > 0, beckUpperApprox p σSq tUp φ ϖ = bilinearTerm p σSq tUp φ ∧
      deriv (fun t ↦ beckUpperApprox p σSq t φ ϖ) tUp =
        deriv (fun t ↦ bilinearTerm p σSq t φ) tUp ∧
      deriv (fun v ↦ beckUpperApprox p σSq tUp v ϖ) φ =
        deriv (fun v ↦ bilinearTerm p σSq tUp v) φ := by
  rcases hasDerivAt_beckUpperApprox_and_bilinearTerm_tUp (φ := φ) hp hσ ht.le hφ with ⟨ht₁, ht₂⟩
  rcases hasDerivAt_beckUpperApprox_and_bilinearTerm_phi hp hσ ht.le hφ with ⟨hφ₁, hφ₂⟩
  exact ⟨beckWeight p σSq tUp φ, beckWeight_pos hp hσ ht.le hφ,
    beckUpperApprox_eq_bilinearTerm_at_beckWeight hp hσ ht.le hφ,
    by rw [ht₁.deriv, ht₂.deriv], by rw [hφ₁.deriv, hφ₂.deriv]⟩

end Surrogates
end Papers.arxiv_2111_02642
end
