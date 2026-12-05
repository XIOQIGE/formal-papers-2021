module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyang Zhang, Chao Shen, Bo Ai, Zhangdui
   Zhong, "Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided Communications",
   arXiv:2108.13782 (v1), https://arxiv.org/abs/2108.13782. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13782.MultiUserPGD
public import Papers.arxiv_2108_13782.RobustReformulation
import Mathlib.Tactic.Positivity

/-!
# Direct-Link Beamforming, Homogeneous SNR Scaling, and Feasibility Witnesses

This module formalizes Section IV.B (Eqs. (53)–(61)) and the Section V homogeneous SNR scaling
property (line 870) of Guangyang Zhang, Chao Shen, Bo Ai, and Zhangdui Zhong, *Robust Symbol-Level
Precoding and Passive Beamforming for IRS-Aided Communications* (`arXiv:2108.13782v1`), together
with explicit non-degenerate multiuser QPSK feasibility witnesses for both the reflective-only and
direct-link robust beamforming models.

## Main declarations

* `receivedSignalDirect`, `directChannelRow`, `directChannelRealMat`,
  `realVec_receivedSignalDirect_eq`, `directChannelErrorNorm_iff`: direct-link signal model and
  realified channel error-radius equivalence (Eqs. (53)–(59)).
* `isLeast_jointDirectLink_bilinearForm`, `sInf_jointDirectLink_bilinearForm_eq`,
  `worstCase_directLink_cir_iff_socp`, `IsDirectLinkRobustFeasible`, `IsDirectLinkSOCPFeasible`,
  `isDirectLinkRobustFeasible_iff_socp`, `sInf_directLinkRobustObjective_eq_sInf_socpObjective`,
  `IsComplexDirectLinkRobustFeasible`, `isComplexDirectLinkRobustFeasible_of_socp`: worst-case
  robust reformulation with direct links (Eqs. (58)–(61)).
* `norm_sq_sqrt_smul`, `isSOCPReformulatedFeasible_smul_iff`, `isRobustFeasible_smul_iff`,
  `sInf_socpObjective_smul_eq`, `isDirectLinkSOCPFeasible_smul_iff`,
  `sInf_directLinkObjective_smul_eq`: exact homogeneous SNR scaling of transmit power
  (Section V, line 870).
* `nondegenerate_multiuser_qpsk_feasible`, `nondegenerate_multiuser_qpsk_complexRobust`,
  `nondegenerate_directLink_feasible`, `nondegenerate_directLink_complexRobust`: explicit
  non-degenerate multiuser QPSK feasibility witnesses ($K = N = M = 2$).
-/

public section

open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Frobenius Pointwise

namespace Papers.arxiv_2108_13782

/-! ### 1. Direct-Link Signal Model and Realified Error Bound (Section IV.B, Eqs. (53)–(59)) -/

/-- Complex baseband received signal at a user with both an IRS-reflected link and a direct
BS-to-user link:
$y_k = (\bm{\theta}^H \mathrm{diag}(\mathbf{h}_{\mathrm{r}k}^H) \mathbf{G} +
\mathbf{h}_{\mathrm{d}k}^H)\mathbf{x} + z_k$ (Section IV.B, Eq. (53), line 708). -/
def receivedSignalDirect {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (h_r θ : N → ℂ) (G : Matrix N M ℂ) (h_d x : M → ℂ) (z : ℂ) : ℂ :=
  (∑ n : N, star (θ n) * (concatChannel h_r G).mulVec x n) +
    (∑ m : M, star (h_d m) * x m) + z

theorem receivedSignalDirect_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (h_r θ : N → ℂ) (G : Matrix N M ℂ) (h_d x : M → ℂ) (z : ℂ) :
    receivedSignalDirect h_r θ G h_d x z =
      (∑ n : N, star (θ n) * (concatChannel h_r G).mulVec x n) +
        (∑ m : M, star (h_d m) * x m) + z := by
  rfl

/-- Decomposition of the direct-link received signal into the IRS-reflected signal plus the direct
BS-user link contribution. -/
theorem receivedSignalDirect_eq_receivedSignal_add {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] (h_r θ : N → ℂ) (G : Matrix N M ℂ) (h_d x : M → ℂ) (z : ℂ) :
    receivedSignalDirect h_r θ G h_d x z =
      receivedSignal h_r θ G x z + ∑ m : M, star (h_d m) * x m := by
  rw [receivedSignalDirect_def, receivedSignal_eq_concatChannel]
  ring

/-- The $1 \times M$ complex row matrix $\mathbf{h}_{\mathrm{d}k}^H$ indexed by `Unit × M`. -/
def directChannelRow {M : Type*} (h_d : M → ℂ) : Matrix Unit M ℂ :=
  fun _ m ↦ star (h_d m)

theorem directChannelRow_def {M : Type*} (h_d : M → ℂ) :
    directChannelRow h_d = fun _ m ↦ star (h_d m) := by
  rfl

@[simp, grind =]
theorem directChannelRow_apply {M : Type*} (h_d : M → ℂ) (u : Unit) (m : M) :
    directChannelRow h_d u m = star (h_d m) := by
  rfl

@[simp, grind =]
theorem directChannelRow_add {M : Type*} (h₁ h₂ : M → ℂ) :
    directChannelRow (h₁ + h₂) = directChannelRow h₁ + directChannelRow h₂ := by
  ext ⟨⟩ m
  simp [directChannelRow_apply, star_add]

/-- Realified direct-link channel matrix
$\tilde{\mathbf{H}}_{\mathrm{d}k} = \mathcal{T}(\mathbf{h}_{\mathrm{d}k}^H) \in
\mathbb{R}^{2 \times 2M}$ (Section IV.B, line 733). -/
def directChannelRealMat {M : Type*} (h_d : M → ℂ) : Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ :=
  realMat (directChannelRow h_d)

theorem directChannelRealMat_def {M : Type*} (h_d : M → ℂ) :
    directChannelRealMat h_d = realMat (directChannelRow h_d) := by
  rfl

@[simp, grind =]
theorem directChannelRealMat_add {M : Type*} (h₁ h₂ : M → ℂ) :
    directChannelRealMat (h₁ + h₂) = directChannelRealMat h₁ + directChannelRealMat h₂ := by
  rw [directChannelRealMat_def, directChannelRealMat_def, directChannelRealMat_def,
    directChannelRow_add, realMat_add]

/-- Realified signal model with a direct BS-to-user link (Section IV.B, Eq. (58b), line 728):
$\tilde{\mathbf{y}}_k = (\mathbf{\Theta}\tilde{\mathbf{H}}_{\mathrm{r}k} +
\tilde{\mathbf{H}}_{\mathrm{d}k})\tilde{\mathbf{x}} + \tilde{\mathbf{z}}_k$. -/
theorem realVec_receivedSignalDirect_eq {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (h_r θ : N → ℂ) (G : Matrix N M ℂ) (h_d x : M → ℂ) (z : ℂ) :
    realVec (fun _ : Unit ↦ receivedSignalDirect h_r θ G h_d x z) =
      (thetaRealMat θ * realMat (concatChannel h_r G) + directChannelRealMat h_d).mulVec
        (realVec x) + realVec (fun _ : Unit ↦ z) := by
  have hsig :
      (fun _ : Unit ↦ receivedSignalDirect h_r θ G h_d x z) =
        (thetaRow θ * concatChannel h_r G + directChannelRow h_d).mulVec x +
          fun _ : Unit ↦ z := by
    ext ⟨⟩
    simp only [Pi.add_apply, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, receivedSignalDirect_def,
      Matrix.mulVec, dotProduct, thetaRow_apply, directChannelRow_apply]
  rw [hsig, realVec_add, ← realMat_mulVec_realVec, realMat_add, realMat_mul,
    thetaRealMat_def, directChannelRealMat_def]

/-- The Frobenius norm of the $1 \times M$ row matrix $\mathbf{h}_{\mathrm{d}}^H$ equals the
Euclidean norm $\|\mathbf{h}_{\mathrm{d}}\|_2$. -/
@[simp, grind =]
theorem frobenius_norm_directChannelRow {M : Type*} [Fintype M] (h_d : M → ℂ) :
    ‖directChannelRow h_d‖ = ‖WithLp.toLp 2 h_d‖ := by
  have hsq : ‖directChannelRow h_d‖ ^ 2 = ‖WithLp.toLp 2 h_d‖ ^ 2 := by
    rw [frobenius_norm_sq_complex, norm_toLp_complex_sq_eq_sum]
    simp [directChannelRow_apply, Complex.normSq_conj]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- Error-radius equivalence connecting Eq. (57)
($\|\bm{\delta}_{\mathrm{d}k}\|_2 \le \frac{\sqrt{2}}{2}\delta_{\mathrm{d}k}$, line 718) and
Eq. (59) ($\|\mathcal{T}(\bm{\delta}_{\mathrm{d}k}^H)\|_F \le \delta_{\mathrm{d}k}$,
line 735). -/
theorem directChannelErrorNorm_iff {M : Type*} [Fintype M] (δ_d : M → ℂ) {r : ℝ} :
    ‖WithLp.toLp 2 δ_d‖ ≤ Real.sqrt 2 / 2 * r ↔ ‖directChannelRealMat δ_d‖ ≤ r := by
  rw [directChannelRealMat_def, ← frobenius_norm_le_sqrt_two_div_two_iff,
    frobenius_norm_directChannelRow]

/-! ### 2. Joint Reflective + Direct Link Worst-Case Reformulation (Eqs. (58)–(61)) -/

/-- Row-wise CIR bilinear decomposition with direct links (Eqs. (58b)–(59), lines 728–739):
$\mathbf{a}^T (\mathbf{\Theta} \tilde{\mathbf{H}}_{\mathrm{r}} +
\tilde{\mathbf{H}}_{\mathrm{d}}) \tilde{\mathbf{x}} =
\tilde{\bm{\theta}}^T \mathbf{D}_{\mathbf{a}} \tilde{\mathbf{H}}_{\mathrm{r}} \tilde{\mathbf{x}} +
\mathbf{a}^T \tilde{\mathbf{H}}_{\mathrm{d}} \tilde{\mathbf{x}}$. -/
theorem directLink_cirRow_eq {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (a : Unit ⊕ Unit → ℝ) (θ : N → ℂ)
    (H_r : Matrix (N ⊕ N) (M ⊕ M) ℝ) (H_d : Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (x_tilde : M ⊕ M → ℝ) :
    dotProduct a ((thetaRealMat θ * H_r + H_d).mulVec x_tilde) =
      bilinearForm (Matrix.vecMul (tildeTheta θ) (cirMat a)) H_r x_tilde +
        bilinearForm a H_d x_tilde := by
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    vecMul_thetaRealMat_eq_tildeTheta_cirMat, bilinearForm_def, bilinearForm_def]

/-- Exact attained minimum of the sum of two independent Frobenius-ball bilinear forms
$\mathbf{u}^T \bm{\Delta}_{\mathrm{r}} \mathbf{v} +
\mathbf{a}^T \bm{\Delta}_{\mathrm{d}} \mathbf{v}$ over $\|\bm{\Delta}_{\mathrm{r}}\|_F \le
\delta_{\mathrm{r}}$ and $\|\bm{\Delta}_{\mathrm{d}}\|_F \le \delta_{\mathrm{d}}$
(Section IV.B, Eq. (60), line 739). -/
theorem isLeast_jointDirectLink_bilinearForm {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n] {δ_r δ_d : ℝ} (hδ_r : 0 ≤ δ_r) (hδ_d : 0 ≤ δ_d)
    (u : m₁ → ℝ) (a : m₂ → ℝ) (v : n → ℝ) :
    IsLeast
      ((fun p : Matrix m₁ n ℝ × Matrix m₂ n ℝ ↦
        bilinearForm u p.1 v + bilinearForm a p.2 v) ''
        {p | ‖p.1‖ ≤ δ_r ∧ ‖p.2‖ ≤ δ_d})
      (-(δ_r * ‖WithLp.toLp 2 u‖ + δ_d * ‖WithLp.toLp 2 a‖) * ‖WithLp.toLp 2 v‖) := by
  refine ⟨⟨(worstCaseDelta δ_r u v, worstCaseDelta δ_d a v),
    ⟨frobNorm_worstCaseDelta_le hδ_r u v, frobNorm_worstCaseDelta_le hδ_d a v⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [bilinearForm_worstCaseDelta, bilinearForm_worstCaseDelta]
    ring
  · rintro _ ⟨⟨Δ_r, Δ_d⟩, ⟨hΔ_r, hΔ_d⟩, rfl⟩
    have h1 := neg_mul_norm_le_bilinearForm u hΔ_r v
    have h2 := neg_mul_norm_le_bilinearForm a hΔ_d v
    linarith

/-- Infimum form of `isLeast_jointDirectLink_bilinearForm` (Section IV.B, Eq. (60), line 739). -/
theorem sInf_jointDirectLink_bilinearForm_eq {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n] {δ_r δ_d : ℝ} (hδ_r : 0 ≤ δ_r) (hδ_d : 0 ≤ δ_d)
    (u : m₁ → ℝ) (a : m₂ → ℝ) (v : n → ℝ) :
    sInf ((fun p : Matrix m₁ n ℝ × Matrix m₂ n ℝ ↦
        bilinearForm u p.1 v + bilinearForm a p.2 v) ''
        {p | ‖p.1‖ ≤ δ_r ∧ ‖p.2‖ ≤ δ_d}) =
      -(δ_r * ‖WithLp.toLp 2 u‖ + δ_d * ‖WithLp.toLp 2 a‖) * ‖WithLp.toLp 2 v‖ :=
  (isLeast_jointDirectLink_bilinearForm hδ_r hδ_d u a v).csInf_eq

/-- Equivalence of the worst-case direct-link CIR constraint Eq. (59) (line 735) and its
second-order cone reformulation Eq. (60) (line 739). -/
theorem worstCase_directLink_cir_iff_socp {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ_r δ_d : ℝ} (hδ_r : 0 ≤ δ_r) (hδ_d : 0 ≤ δ_d)
    (a_ki : Unit ⊕ Unit → ℝ)
    (H_r_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (H_d_bar : Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) (ξ_ki : ℝ) :
    (∀ (Δ_r : Matrix (N ⊕ N) (M ⊕ M) ℝ) (Δ_d : Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ),
      ‖Δ_r‖ ≤ δ_r → ‖Δ_d‖ ≤ δ_d →
        ξ_ki ≤
          bilinearForm (Matrix.vecMul θ_tilde (cirMat a_ki)) (H_r_bar + Δ_r) x_tilde +
          bilinearForm a_ki (H_d_bar + Δ_d) x_tilde) ↔
    ‖WithLp.toLp 2 x_tilde‖ *
        (δ_r * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat a_ki))‖ +
          δ_d * ‖WithLp.toLp 2 a_ki‖) ≤
      bilinearForm (Matrix.vecMul θ_tilde (cirMat a_ki)) H_r_bar x_tilde +
        bilinearForm a_ki H_d_bar x_tilde - ξ_ki := by
  let u := Matrix.vecMul θ_tilde (cirMat a_ki)
  constructor
  · intro h
    have hwc := h (worstCaseDelta δ_r u x_tilde) (worstCaseDelta δ_d a_ki x_tilde)
      (frobNorm_worstCaseDelta_le hδ_r u x_tilde) (frobNorm_worstCaseDelta_le hδ_d a_ki x_tilde)
    rw [bilinearForm_add, bilinearForm_add, bilinearForm_worstCaseDelta,
      bilinearForm_worstCaseDelta] at hwc
    linarith
  · intro h Δ_r Δ_d hΔ_r hΔ_d
    have h1 := neg_mul_norm_le_bilinearForm u hΔ_r x_tilde
    have h2 := neg_mul_norm_le_bilinearForm a_ki hΔ_d x_tilde
    rw [bilinearForm_add, bilinearForm_add]
    linarith

/-- Feasibility predicate for the worst-case robust joint beamforming problem with direct links
Problem (58)/(59) (Section IV.B, Eqs. (58a)–(58d) and (59), lines 725–735). -/
def IsDirectLinkRobustFeasible {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (δ_r δ_d : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  (∀ (k : K) (i : S k)
    (Δ_r : Matrix (N ⊕ N) (M ⊕ M) ℝ) (Δ_d : Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ),
    ‖Δ_r‖ ≤ δ_r k → ‖Δ_d‖ ≤ δ_d k →
      ξ k i ≤
        bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_r_bar k + Δ_r) x_tilde +
        bilinearForm (a k i) (H_d_bar k + Δ_d) x_tilde) ∧
  (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1)

theorem isDirectLinkRobustFeasible_def {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (δ_r δ_d : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsDirectLinkRobustFeasible a H_r_bar H_d_bar δ_r δ_d ξ x_tilde θ_tilde ↔
      (∀ (k : K) (i : S k)
        (Δ_r : Matrix (N ⊕ N) (M ⊕ M) ℝ) (Δ_d : Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ),
        ‖Δ_r‖ ≤ δ_r k → ‖Δ_d‖ ≤ δ_d k →
          ξ k i ≤
            bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_r_bar k + Δ_r) x_tilde +
            bilinearForm (a k i) (H_d_bar k + Δ_d) x_tilde) ∧
      (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :=
  Iff.rfl

/-- Feasibility predicate for the SOCP-reformulated joint beamforming problem with direct links
Problem (61) (Section IV.B, Eqs. (61a)–(61c), lines 743–749). -/
def IsDirectLinkSOCPFeasible {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (δ_r δ_d : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  (∀ (k : K) (i : S k),
    ‖WithLp.toLp 2 x_tilde‖ *
      (δ_r k * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat (a k i)))‖ +
        δ_d k * ‖WithLp.toLp 2 (a k i)‖) ≤
      bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_r_bar k) x_tilde +
      bilinearForm (a k i) (H_d_bar k) x_tilde - ξ k i) ∧
  (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1)

theorem isDirectLinkSOCPFeasible_def {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (δ_r δ_d : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsDirectLinkSOCPFeasible a H_r_bar H_d_bar δ_r δ_d ξ x_tilde θ_tilde ↔
      (∀ (k : K) (i : S k),
        ‖WithLp.toLp 2 x_tilde‖ *
          (δ_r k * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat (a k i)))‖ +
            δ_d k * ‖WithLp.toLp 2 (a k i)‖) ≤
          bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_r_bar k) x_tilde +
          bilinearForm (a k i) (H_d_bar k) x_tilde - ξ k i) ∧
      (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :=
  Iff.rfl

/-- Exact equivalence of the feasible sets of Problem (58)/(59) and Problem (61) when
$\delta_{\mathrm{r}k} \ge 0$ and $\delta_{\mathrm{d}k} \ge 0$ for all $k$
(Section IV.B, lines 734–749). -/
theorem isDirectLinkRobustFeasible_iff_socp {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    {δ_r δ_d : K → ℝ} (hδ_r : ∀ k : K, 0 ≤ δ_r k) (hδ_d : ∀ k : K, 0 ≤ δ_d k)
    (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsDirectLinkRobustFeasible a H_r_bar H_d_bar δ_r δ_d ξ x_tilde θ_tilde ↔
      IsDirectLinkSOCPFeasible a H_r_bar H_d_bar δ_r δ_d ξ x_tilde θ_tilde := by
  refine and_congr ?_ Iff.rfl
  exact forall_congr' (fun k ↦ forall_congr' (fun i ↦
    worstCase_directLink_cir_iff_socp (hδ_r k) (hδ_d k) (a k i) (H_r_bar k) (H_d_bar k)
      x_tilde θ_tilde (ξ k i)))

/-- Equality of the optimal minimum transmit powers of Problem (58)/(59) and Problem (61)
(Section IV.B, Eqs. (58a) and (61a)). -/
theorem sInf_directLinkRobustObjective_eq_sInf_socpObjective {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    {δ_r δ_d : K → ℝ} (hδ_r : ∀ k : K, 0 ≤ δ_r k) (hδ_d : ∀ k : K, 0 ≤ δ_d k)
    (ξ : ∀ k : K, S k → ℝ) :
    sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsDirectLinkRobustFeasible a H_r_bar H_d_bar δ_r δ_d ξ p.1 p.2}) =
      sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsDirectLinkSOCPFeasible a H_r_bar H_d_bar δ_r δ_d ξ p.1 p.2}) := by
  congr 2
  ext ⟨x_tilde, θ_tilde⟩
  exact isDirectLinkRobustFeasible_iff_socp a H_r_bar H_d_bar hδ_r hδ_d ξ x_tilde θ_tilde

/-- Feasibility predicate under the structured complex reflective and direct channel error bounds
Eqs. (56)–(57) ($\|\bm{\Delta}_{\mathrm{r}k}\|_F \le \frac{\sqrt{2}}{2}\delta_{\mathrm{r}k}$ and
$\|\bm{\delta}_{\mathrm{d}k}\|_2 \le \frac{\sqrt{2}}{2}\delta_{\mathrm{d}k}$, lines 717–718). -/
def IsComplexDirectLinkRobustFeasible {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (δ_r δ_d : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  (∀ (k : K) (i : S k) (Δ_r : Matrix N M ℂ) (δ_d_vec : M → ℂ),
    ‖Δ_r‖ ≤ Real.sqrt 2 / 2 * δ_r k →
    ‖WithLp.toLp 2 δ_d_vec‖ ≤ Real.sqrt 2 / 2 * δ_d k →
      ξ k i ≤
        bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i)))
          (H_r_bar k + realMat Δ_r) x_tilde +
        bilinearForm (a k i) (H_d_bar k + directChannelRealMat δ_d_vec) x_tilde) ∧
  (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1)

theorem isComplexDirectLinkRobustFeasible_def {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (δ_r δ_d : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsComplexDirectLinkRobustFeasible a H_r_bar H_d_bar δ_r δ_d ξ x_tilde θ_tilde ↔
      (∀ (k : K) (i : S k) (Δ_r : Matrix N M ℂ) (δ_d_vec : M → ℂ),
        ‖Δ_r‖ ≤ Real.sqrt 2 / 2 * δ_r k →
        ‖WithLp.toLp 2 δ_d_vec‖ ≤ Real.sqrt 2 / 2 * δ_d k →
          ξ k i ≤
            bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i)))
              (H_r_bar k + realMat Δ_r) x_tilde +
            bilinearForm (a k i) (H_d_bar k + directChannelRealMat δ_d_vec) x_tilde) ∧
      (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :=
  Iff.rfl

/-- Any feasible solution of the direct-link SOCP Problem (61) satisfies the original complex
channel error bounds Eqs. (56)–(57). -/
theorem isComplexDirectLinkRobustFeasible_of_socp {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    {δ_r δ_d : K → ℝ} (hδ_r : ∀ k : K, 0 ≤ δ_r k) (hδ_d : ∀ k : K, 0 ≤ δ_d k)
    (ξ : ∀ k : K, S k → ℝ) {x_tilde : M ⊕ M → ℝ} {θ_tilde : N ⊕ N → ℝ}
    (h : IsDirectLinkSOCPFeasible a H_r_bar H_d_bar δ_r δ_d ξ x_tilde θ_tilde) :
    IsComplexDirectLinkRobustFeasible a H_r_bar H_d_bar δ_r δ_d ξ x_tilde θ_tilde := by
  have hrob := (isDirectLinkRobustFeasible_iff_socp a H_r_bar H_d_bar hδ_r hδ_d ξ
    x_tilde θ_tilde).mpr h
  refine ⟨fun k i Δ_r δ_d_vec hΔ_r hδ_d_vec ↦
    hrob.1 k i (realMat Δ_r) (directChannelRealMat δ_d_vec) ?_ ?_, hrob.2⟩
  · exact (frobenius_norm_le_sqrt_two_div_two_iff Δ_r).mp hΔ_r
  · exact (directChannelErrorNorm_iff δ_d_vec).mp hδ_d_vec

/-! ### 3. Homogeneous SNR Scaling Property (Section V, line 870) -/

private theorem norm_toLp_smul_of_nonneg {n : Type*} [Fintype n]
    {s : ℝ} (hs : 0 ≤ s) (v : n → ℝ) :
    ‖WithLp.toLp 2 (s • v)‖ = s * ‖WithLp.toLp 2 v‖ := by
  have h : WithLp.toLp 2 (s • v) = s • WithLp.toLp 2 v := rfl
  rw [h, norm_smul, Real.norm_of_nonneg hs]

private theorem bilinearForm_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (A : Matrix m n ℝ) (s : ℝ) (v : n → ℝ) :
    bilinearForm u A (s • v) = s * bilinearForm u A v := by
  rw [bilinearForm_def, bilinearForm_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Scaling the precoder vector by $\sqrt{c}$ ($c \ge 0$) scales the transmit power
$\|\tilde{\mathbf{x}}\|_2^2$ linearly by $c$. -/
theorem norm_sq_sqrt_smul {n : Type*} [Fintype n] {c : ℝ} (hc : 0 ≤ c) (x : n → ℝ) :
    ‖WithLp.toLp 2 (Real.sqrt c • x)‖ ^ 2 = c * ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [norm_toLp_smul_of_nonneg (Real.sqrt_nonneg c), mul_pow, Real.sq_sqrt hc]

/-- Homogeneous SNR scaling invariance of Problem (21) feasibility (Section V, line 870): scaling
all SNR requirements $\gamma_k \mapsto c \gamma_k$ ($c > 0$, hence $\xi_{k,i} \mapsto \sqrt{c}\,
\xi_{k,i}$) corresponds exactly to scaling $\tilde{\mathbf{x}} \mapsto \sqrt{c}\,\tilde{\mathbf{x}}$
with $\tilde{\bm{\theta}}$ unchanged. -/
theorem isSOCPReformulatedFeasible_smul_iff {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    {c : ℝ} (hc : 0 < c) (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsSOCPReformulatedFeasible a H_bar δ (fun k i ↦ Real.sqrt c * ξ k i)
        (Real.sqrt c • x_tilde) θ_tilde ↔
      IsSOCPReformulatedFeasible a H_bar δ ξ x_tilde θ_tilde := by
  have hs_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [isSOCPReformulatedFeasible_def, isSOCPReformulatedFeasible_def]
  refine and_congr (forall_congr' (fun k ↦ forall_congr' (fun i ↦ ?_))) Iff.rfl
  rw [norm_toLp_smul_of_nonneg hs_pos.le, bilinearForm_smul_right]
  have h1 :
      δ k * (Real.sqrt c * ‖WithLp.toLp 2 x_tilde‖) *
          ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat (a k i)))‖ =
        Real.sqrt c * (δ k * ‖WithLp.toLp 2 x_tilde‖ *
          ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat (a k i)))‖) := by ring
  have h2 :
      Real.sqrt c * bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_bar k) x_tilde -
          Real.sqrt c * ξ k i =
        Real.sqrt c * (bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_bar k) x_tilde -
          ξ k i) := by ring
  rw [h1, h2]
  exact mul_le_mul_iff_right₀ hs_pos

/-- Homogeneous SNR scaling invariance of Problem (16) robust feasibility. -/
theorem isRobustFeasible_smul_iff {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    {c : ℝ} (hc : 0 < c) (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsRobustFeasible a H_bar δ (fun k i ↦ Real.sqrt c * ξ k i)
        (Real.sqrt c • x_tilde) θ_tilde ↔
      IsRobustFeasible a H_bar δ ξ x_tilde θ_tilde := by
  have hs_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [isRobustFeasible_def, isRobustFeasible_def]
  refine and_congr (forall_congr' (fun k ↦ forall_congr' (fun i ↦
    forall_congr' (fun Δ_bar ↦ imp_congr_right (fun _ ↦ ?_))))) Iff.rfl
  rw [bilinearForm_smul_right]
  exact mul_le_mul_iff_right₀ hs_pos

private theorem sInf_power_smul_eq_of_feasible_iff {N M : Type*} [Fintype M]
    {P₁ P₂ : (M ⊕ M → ℝ) → (N ⊕ N → ℝ) → Prop} {c : ℝ} (hc : 0 < c)
    (hiff : ∀ x θ, P₂ (Real.sqrt c • x) θ ↔ P₁ x θ) :
    sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | P₂ p.1 p.2}) =
      c * sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | P₁ p.1 p.2}) := by
  have hs_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have himg :
      ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
          {p | P₂ p.1 p.2}) =
        c • ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
          {p | P₁ p.1 p.2}) := by
    ext y
    constructor
    · rintro ⟨⟨x, θ⟩, hx, rfl⟩
      refine ⟨‖WithLp.toLp 2 ((Real.sqrt c)⁻¹ • x)‖ ^ 2, ⟨((Real.sqrt c)⁻¹ • x, θ), ?_, rfl⟩, ?_⟩
      · refine (hiff ((Real.sqrt c)⁻¹ • x) θ).mp ?_
        rwa [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
      · change c * ‖WithLp.toLp 2 ((Real.sqrt c)⁻¹ • x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2
        rw [← norm_sq_sqrt_smul hc.le, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    · rintro ⟨z, ⟨⟨x, θ⟩, hx, rfl⟩, rfl⟩
      refine ⟨(Real.sqrt c • x, θ), (hiff x θ).mpr hx, ?_⟩
      exact norm_sq_sqrt_smul hc.le x
  rw [himg, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

/-- Exact linear scaling of the optimal transmit power of Problem (21) under homogeneous SNR
scaling (Section V, line 870): scaling all SNR targets by $c > 0$ multiplies the minimum transmit
power by $c$ (equivalently, increasing SNR targets by $10\log_{10} c$ dB increases the minimum
transmit power by $10\log_{10} c$ dBm). -/
theorem sInf_socpObjective_smul_eq {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) {c : ℝ} (hc : 0 < c) :
    sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsSOCPReformulatedFeasible a H_bar δ (fun k i ↦ Real.sqrt c * ξ k i) p.1 p.2}) =
      c * sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsSOCPReformulatedFeasible a H_bar δ ξ p.1 p.2}) :=
  sInf_power_smul_eq_of_feasible_iff hc
    (fun x θ ↦ isSOCPReformulatedFeasible_smul_iff a H_bar δ ξ hc x θ)

/-- Exact linear scaling of the optimal transmit power of Problem (16) under homogeneous SNR
scaling. -/
theorem sInf_robustObjective_smul_eq {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) {c : ℝ} (hc : 0 < c) :
    sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsRobustFeasible a H_bar δ (fun k i ↦ Real.sqrt c * ξ k i) p.1 p.2}) =
      c * sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsRobustFeasible a H_bar δ ξ p.1 p.2}) :=
  sInf_power_smul_eq_of_feasible_iff hc
    (fun x θ ↦ isRobustFeasible_smul_iff a H_bar δ ξ hc x θ)

/-- Homogeneous SNR scaling invariance of direct-link Problem (61) feasibility. -/
theorem isDirectLinkSOCPFeasible_smul_iff {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (δ_r δ_d : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    {c : ℝ} (hc : 0 < c) (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsDirectLinkSOCPFeasible a H_r_bar H_d_bar δ_r δ_d (fun k i ↦ Real.sqrt c * ξ k i)
        (Real.sqrt c • x_tilde) θ_tilde ↔
      IsDirectLinkSOCPFeasible a H_r_bar H_d_bar δ_r δ_d ξ x_tilde θ_tilde := by
  have hs_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [isDirectLinkSOCPFeasible_def, isDirectLinkSOCPFeasible_def]
  refine and_congr (forall_congr' (fun k ↦ forall_congr' (fun i ↦ ?_))) Iff.rfl
  rw [norm_toLp_smul_of_nonneg hs_pos.le, bilinearForm_smul_right, bilinearForm_smul_right]
  have h1 :
      Real.sqrt c * ‖WithLp.toLp 2 x_tilde‖ *
          (δ_r k * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat (a k i)))‖ +
            δ_d k * ‖WithLp.toLp 2 (a k i)‖) =
        Real.sqrt c * (‖WithLp.toLp 2 x_tilde‖ *
          (δ_r k * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat (a k i)))‖ +
            δ_d k * ‖WithLp.toLp 2 (a k i)‖)) := by ring
  have h2 :
      Real.sqrt c * bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_r_bar k) x_tilde +
          Real.sqrt c * bilinearForm (a k i) (H_d_bar k) x_tilde - Real.sqrt c * ξ k i =
        Real.sqrt c *
          (bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_r_bar k) x_tilde +
            bilinearForm (a k i) (H_d_bar k) x_tilde - ξ k i) := by ring
  rw [h1, h2]
  exact mul_le_mul_iff_right₀ hs_pos

/-- Exact linear scaling of the optimal transmit power of direct-link Problem (61) under
homogeneous SNR scaling. -/
theorem sInf_directLinkObjective_smul_eq {K N M : Type*} {S : K → Type*}
    [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_r_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (H_d_bar : K → Matrix (Unit ⊕ Unit) (M ⊕ M) ℝ)
    (δ_r δ_d : K → ℝ) (ξ : ∀ k : K, S k → ℝ) {c : ℝ} (hc : 0 < c) :
    sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsDirectLinkSOCPFeasible a H_r_bar H_d_bar δ_r δ_d
          (fun k i ↦ Real.sqrt c * ξ k i) p.1 p.2}) =
      c * sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsDirectLinkSOCPFeasible a H_r_bar H_d_bar δ_r δ_d ξ p.1 p.2}) :=
  sInf_power_smul_eq_of_feasible_iff hc
    (fun x θ ↦ isDirectLinkSOCPFeasible_smul_iff a H_r_bar H_d_bar δ_r δ_d ξ hc x θ)

/-! ### 4. Non-Degenerate Multiuser QPSK & Direct-Link Feasibility Witnesses -/

/-- Explicit unit-modulus IRS phase-shift vector $\bm{\theta} = [1, j]^T \in \mathbb{C}^2$ for the
non-degenerate $K = N = M = 2$ multiuser QPSK witness. -/
def qpskWitnessTheta : Fin 2 → ℂ :=
  ![1, Complex.I]

theorem qpskWitnessTheta_def :
    qpskWitnessTheta = ![1, Complex.I] := by
  rfl

/-- Explicit nonzero transmit precoder $\mathbf{x} = [-1+j, 1+j]^T \in \mathbb{C}^2$ for the
non-degenerate $K = N = M = 2$ multiuser QPSK witness. -/
def qpskWitnessX : Fin 2 → ℂ :=
  ![⟨-1, 1⟩, ⟨1, 1⟩]

theorem qpskWitnessX_def :
    qpskWitnessX = ![⟨-1, 1⟩, ⟨1, 1⟩] := by
  rfl

/-- Distinct nontrivial complex concatenated channel estimates $\hat{\mathbf{H}}_0,
\hat{\mathbf{H}}_1 \in \mathbb{C}^{2 \times 2}$ for the two-user QPSK witness. -/
def qpskWitnessH : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.of ![![1, Complex.I], ![Complex.I, -1]],
    Matrix.of ![![2, Complex.I], ![2 * Complex.I, -1]]]

theorem qpskWitnessH_def :
    qpskWitnessH =
      ![Matrix.of ![![1, Complex.I], ![Complex.I, -1]],
        Matrix.of ![![2, Complex.I], ![2 * Complex.I, -1]]] := by
  rfl

/-- Distinct nontrivial complex direct-link channel estimates $\hat{\mathbf{h}}_{\mathrm{d}0},
\hat{\mathbf{h}}_{\mathrm{d}1} \in \mathbb{C}^2$ for the two-user direct-link QPSK witness. -/
def qpskWitnessHd : Fin 2 → Fin 2 → ℂ :=
  ![![1, -Complex.I], ![2, -Complex.I]]

theorem qpskWitnessHd_def :
    qpskWitnessHd = ![![1, -Complex.I], ![2, -Complex.I]] := by
  rfl

private theorem qpskWitness_unitModulus (n : Fin 2) :
    ‖WithLp.toLp 2 ((modulusSelector n).mulVec (tildeTheta qpskWitnessTheta))‖ = 1 := by
  rw [norm_modulusSelector_tildeTheta]
  fin_cases n <;> simp [qpskWitnessTheta_def]

private theorem norm_qpskA (i : Fin 2) :
    ‖WithLp.toLp 2 (qpskA i)‖ = Real.sqrt 2 := by
  have hsq : ‖WithLp.toLp 2 (qpskA i)‖ ^ 2 = 2 := by
    rw [norm_toLp_sq_unit_sum]
    fin_cases i <;>
      simp [qpskA_def, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at h

private theorem norm_qpskWitnessX :
    ‖WithLp.toLp 2 (realVec qpskWitnessX)‖ = 2 := by
  have hsq : ‖WithLp.toLp 2 (realVec qpskWitnessX)‖ ^ 2 = 4 := by
    rw [norm_toLp_realVec_sq, norm_toLp_complex_sq_eq_sum]
    simp [Fin.sum_univ_two, qpskWitnessX_def, Complex.normSq_apply]
    norm_num
  have h := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _)] at h
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact h.trans h4

private theorem norm_vecMul_qpskWitnessTheta (i : Fin 2) :
    ‖WithLp.toLp 2 (Matrix.vecMul (tildeTheta qpskWitnessTheta) (cirMat (qpskA i)))‖ = 2 := by
  rw [norm_vecMul_cirMat, norm_qpskA,
    norm_eq_sqrt_card_of_modulusSelector _ qpskWitness_unitModulus]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  exact Real.mul_self_sqrt (by norm_num)

private theorem bilinearForm_realMat_theta_eq {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (a : Unit ⊕ Unit → ℝ) (θ : N → ℂ) (H : Matrix N M ℂ) (x : M → ℂ) :
    bilinearForm (Matrix.vecMul (tildeTheta θ) (cirMat a)) (realMat H) (realVec x) =
      a (Sum.inl ()) * ((thetaRow θ * H).mulVec x ()).re +
        a (Sum.inr ()) * ((thetaRow θ * H).mulVec x ()).im := by
  rw [← vecMul_thetaRealMat_eq_tildeTheta_cirMat, bilinearForm_def, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, thetaRealMat_def, ← realMat_mul, realMat_mulVec_realVec]
  simp [dotProduct, Fintype.sum_sum_type]

private theorem bilinearForm_directChannelRealMat_eq {M : Type*} [Fintype M]
    (a : Unit ⊕ Unit → ℝ) (h_d x : M → ℂ) :
    bilinearForm a (directChannelRealMat h_d) (realVec x) =
      a (Sum.inl ()) * ((directChannelRow h_d).mulVec x ()).re +
        a (Sum.inr ()) * ((directChannelRow h_d).mulVec x ()).im := by
  rw [bilinearForm_def, directChannelRealMat_def, realMat_mulVec_realVec]
  simp [dotProduct, Fintype.sum_sum_type]

private theorem qpskWitness_signal_re_im (k : Fin 2) :
    ((thetaRow qpskWitnessTheta * qpskWitnessH k).mulVec qpskWitnessX ()).re =
        (if k = 0 then -4 else -6) ∧
      ((thetaRow qpskWitnessTheta * qpskWitnessH k).mulVec qpskWitnessX ()).im =
        (if k = 0 then 4 else 6) := by
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, qpskWitnessTheta_def,
      qpskWitnessH_def, qpskWitnessX_def, thetaRow_apply, Complex.mul_re, Complex.mul_im] <;>
    norm_num

private theorem qpskWitness_direct_re_im (k : Fin 2) :
    ((directChannelRow (qpskWitnessHd k)).mulVec qpskWitnessX ()).re =
        (if k = 0 then -2 else -3) ∧
      ((directChannelRow (qpskWitnessHd k)).mulVec qpskWitnessX ()).im =
        (if k = 0 then 2 else 3) := by
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, qpskWitnessHd_def, qpskWitnessX_def,
      directChannelRow_apply, Complex.mul_re, Complex.mul_im] <;>
    norm_num

/-- Non-degenerate multiuser QPSK feasibility witness ($K = N = M = 2$, $\delta_k = 1/10$,
$\xi_{k,i} = 1$, distinct complex channels, unit-modulus $\bm{\theta} = [1, j]^T$, nonzero
$\mathbf{x} = [-1+j, 1+j]^T$) for the SOCP-reformulated Problem (21). -/
theorem nondegenerate_multiuser_qpsk_feasible :
    IsSOCPReformulatedFeasible (K := Fin 2) (N := Fin 2) (M := Fin 2) (S := fun _ ↦ Fin 2)
      (fun _ i ↦ qpskA i) (fun k ↦ realMat (qpskWitnessH k))
      (fun _ ↦ (1 : ℝ) / 10) (fun _ _ ↦ 1)
      (realVec qpskWitnessX) (tildeTheta qpskWitnessTheta) := by
  rw [isSOCPReformulatedFeasible_def]
  refine ⟨fun k i ↦ ?_, qpskWitness_unitModulus⟩
  rw [norm_qpskWitnessX, norm_vecMul_qpskWitnessTheta, bilinearForm_realMat_theta_eq]
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨hre, him⟩ := qpskWitness_signal_re_im k
  rw [hre, him]
  fin_cases k <;> fin_cases i <;> simp [qpskA_def] <;> nlinarith

/-- Non-degenerate multiuser QPSK feasibility witness for Problem (16) (`IsRobustFeasible`). -/
theorem nondegenerate_multiuser_qpsk_robust :
    IsRobustFeasible (K := Fin 2) (N := Fin 2) (M := Fin 2) (S := fun _ ↦ Fin 2)
      (fun _ i ↦ qpskA i) (fun k ↦ realMat (qpskWitnessH k))
      (fun _ ↦ (1 : ℝ) / 10) (fun _ _ ↦ 1)
      (realVec qpskWitnessX) (tildeTheta qpskWitnessTheta) :=
  (isRobustFeasible_iff_isSOCPReformulatedFeasible _ _ (fun _ ↦ by norm_num) _ _ _).mpr
    nondegenerate_multiuser_qpsk_feasible

/-- Non-degenerate multiuser QPSK feasibility witness for the complex channel uncertainty model
Eq. (8) (`IsComplexRobustFeasible`). -/
theorem nondegenerate_multiuser_qpsk_complexRobust :
    IsComplexRobustFeasible (K := Fin 2) (N := Fin 2) (M := Fin 2) (S := fun _ ↦ Fin 2)
      (fun _ i ↦ qpskA i) (fun k ↦ realMat (qpskWitnessH k))
      (fun _ ↦ (1 : ℝ) / 10) (fun _ _ ↦ 1)
      (realVec qpskWitnessX) (tildeTheta qpskWitnessTheta) :=
  isComplexRobustFeasible_of_isSOCPReformulatedFeasible _ _
    (fun _ ↦ by norm_num) _ nondegenerate_multiuser_qpsk_feasible

/-- Non-degenerate multiuser QPSK feasibility witness ($K = N = M = 2$,
$\delta_{\mathrm{r}k} = \delta_{\mathrm{d}k} = 1/10$, $\xi_{k,i} = 1$) for the direct-link SOCP
Problem (61). -/
theorem nondegenerate_directLink_feasible :
    IsDirectLinkSOCPFeasible (K := Fin 2) (N := Fin 2) (M := Fin 2) (S := fun _ ↦ Fin 2)
      (fun _ i ↦ qpskA i)
      (fun k ↦ realMat (qpskWitnessH k)) (fun k ↦ directChannelRealMat (qpskWitnessHd k))
      (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ (1 : ℝ) / 10) (fun _ _ ↦ 1)
      (realVec qpskWitnessX) (tildeTheta qpskWitnessTheta) := by
  rw [isDirectLinkSOCPFeasible_def]
  refine ⟨fun k i ↦ ?_, qpskWitness_unitModulus⟩
  rw [norm_qpskWitnessX, norm_vecMul_qpskWitnessTheta, norm_qpskA,
    bilinearForm_realMat_theta_eq, bilinearForm_directChannelRealMat_eq]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨hre, him⟩ := qpskWitness_signal_re_im k
  obtain ⟨hdre, hdim⟩ := qpskWitness_direct_re_im k
  rw [hre, him, hdre, hdim]
  fin_cases k <;> fin_cases i <;> simp [qpskA_def] <;> nlinarith

/-- Non-degenerate multiuser QPSK feasibility witness for direct-link Problem (58)/(59)
(`IsDirectLinkRobustFeasible`). -/
theorem nondegenerate_directLink_robust :
    IsDirectLinkRobustFeasible (K := Fin 2) (N := Fin 2) (M := Fin 2) (S := fun _ ↦ Fin 2)
      (fun _ i ↦ qpskA i)
      (fun k ↦ realMat (qpskWitnessH k)) (fun k ↦ directChannelRealMat (qpskWitnessHd k))
      (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ (1 : ℝ) / 10) (fun _ _ ↦ 1)
      (realVec qpskWitnessX) (tildeTheta qpskWitnessTheta) :=
  (isDirectLinkRobustFeasible_iff_socp _ _ _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) _ _ _).mpr
    nondegenerate_directLink_feasible

/-- Non-degenerate multiuser QPSK feasibility witness for the direct-link complex channel
uncertainty model Eqs. (56)–(57) (`IsComplexDirectLinkRobustFeasible`). -/
theorem nondegenerate_directLink_complexRobust :
    IsComplexDirectLinkRobustFeasible (K := Fin 2) (N := Fin 2) (M := Fin 2) (S := fun _ ↦ Fin 2)
      (fun _ i ↦ qpskA i)
      (fun k ↦ realMat (qpskWitnessH k)) (fun k ↦ directChannelRealMat (qpskWitnessHd k))
      (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ (1 : ℝ) / 10) (fun _ _ ↦ 1)
      (realVec qpskWitnessX) (tildeTheta qpskWitnessTheta) :=
  isComplexDirectLinkRobustFeasible_of_socp _ _ _
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) _ nondegenerate_directLink_feasible

/-- Concrete non-degenerate multiuser QPSK PGD trace witness ($K = N = M = 2$,
$\delta_k = 1/10$, $\xi_{k,i} = 1$, $\beta = 2$, $\lambda = 1$), proving non-vacuity of
`IsPGDTrace` on a genuine multi-antenna multiuser QPSK instance. -/
theorem nondegenerate_multiuser_qpsk_exists_pgdTrace :
    ∃ ϑ : ℕ → Fin 2 ⊕ Fin 2 → ℝ,
      ϑ 0 = tildeTheta qpskWitnessTheta ∧
      IsPGDTrace (K := Fin 2) (N := Fin 2) (M := Fin 2) (S := fun _ ↦ Fin 2)
        (fun _ i ↦ qpskA i) (fun k ↦ realMat (qpskWitnessH k))
        (fun _ ↦ (1 : ℝ) / 10) (fun _ _ ↦ 1) (realVec qpskWitnessX) 2 1 ϑ := by
  have hfeas := (isSOCPReformulatedFeasible_def ..).mp nondegenerate_multiuser_qpsk_feasible
  refine exists_isPGDTrace _ _ (fun _ ↦ by norm_num) _ _ (by norm_num) 1 ?_
  rw [mem_pgdFeasibleSet_iff, isRelaxedEnvelope_def]
  refine ⟨fun k i ↦ ?_, fun n ↦ ?_⟩
  · rw [robustMargin_def]
    linarith [hfeas.1 k i]
  · rw [hfeas.2 n]
    norm_num

/-- Concrete non-degenerate multiuser QPSK Algorithm 2 trace witness ($K = N = M = 2$,
$\delta_k = 1/10$, $\xi_{k,i} = 1$), proving non-vacuity of `IsAlg2Trace` and Proposition 1 on a
genuine multi-antenna multiuser QPSK instance. -/
theorem nondegenerate_multiuser_qpsk_exists_alg2Trace :
    ∃ (x : ℕ → Fin 2 ⊕ Fin 2 → ℝ) (θ : ℕ → Fin 2 ⊕ Fin 2 → ℝ) (P : ℕ → ℝ),
      θ 0 = tildeTheta qpskWitnessTheta ∧
      IsAlg2Trace (K := Fin 2) (N := Fin 2) (M := Fin 2) (S := fun _ ↦ Fin 2)
        (fun _ i ↦ qpskA i) (fun k ↦ realMat (qpskWitnessH k))
        (fun _ ↦ (1 : ℝ) / 10) (fun _ _ ↦ 1) x θ P := by
  have hfeas := (isSOCPReformulatedFeasible_def ..).mp nondegenerate_multiuser_qpsk_feasible
  obtain ⟨x, θ, P, h0, htrace, _⟩ :=
    exists_isAlg2Trace (K := Fin 2) (N := Fin 2) (M := Fin 2) (S := fun _ ↦ Fin 2)
      (fun _ i ↦ qpskA i) (fun k ↦ realMat (qpskWitnessH k))
      (δ := fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ by norm_num) (fun _ _ ↦ 1)
      (β := 2) (by norm_num) 1
      (θ₀ := tildeTheta qpskWitnessTheta)
      (by
        rw [isRelaxedEnvelope_def]
        intro n
        rw [hfeas.2 n]
        norm_num)
      ⟨realVec qpskWitnessX, by
        rw [mem_txSubproblemFeasibleSet_iff]
        intro k i
        rw [robustMargin_def]
        linarith [hfeas.1 k i]⟩
  exact ⟨x, θ, P, h0, htrace⟩

end Papers.arxiv_2108_13782
