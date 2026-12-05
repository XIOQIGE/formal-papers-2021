module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Qin, Wanchun Liu, Branka Vucetic,
   Yonghui Li, "Over-the-Air Computation via Broadband Channels", arXiv:2106.02243 (v1),
   https://arxiv.org/abs/2106.02243. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2106_02243.SystemModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AirComp Receive Optimization and Bi-Convexity Analysis

This module formalizes joint non-convexity (Section II), bi-convexity of the AirComp problem
(Section III opening), directional and Fréchet differentiability of the receive objective, and
the closed-form optimal receive (Rx) scaling design and noise-variance monotonicity
(Section III-A, Proposition 1) of arXiv:2106.02243v1 under standard Lean axioms.

## Source correspondence

* Section II (line 245): `not_convexOn_cmse_joint_feasible`, `not_convexOn_cmse_joint`.
* Section III opening (lines 247–252): `convexOn_matrixCmse_rx`, `convexOn_cmse_rx`,
  `convex_feasibleSensorTxSet`, `convex_feasibleTxSet`, `convexOn_sensorLoss_tx`,
  `convexOn_cmse_tx`.
* Section III-A, Eqs. `\eqref{eq:derivative}`–`\eqref{give g}`, Proposition 1 `\label{pro:g}`
  (lines 254–275): `rxGramMatrix`, `rxCmseGradient`, `dotProductCLM`, `hasDerivAt_matrixCmse_rx`,
  `hasFDerivAt_matrixCmse_rx`, `fderiv_matrixCmse_rx_eq_zero_iff`,
  `fderiv_matrixCmse_rx_eq_zero_iff_eq_optimalRxStacked`, `rxCmseGradient_eq_zero_iff`,
  `posDef_rxGramMatrix`, `isUnit_rxGramMatrix`, `optimalRxStacked`, `optimalRx`,
  `rxCmseGradient_eq_zero_iff_eq_optimalRxStacked`, `matrixCmse_sub_optimalRxStacked`,
  `matrixCmse_optimalRxStacked_le`, `matrixCmse_eq_optimalRxStacked_iff`, `cmse_optimalRx_le`,
  `cmse_eq_cmse_optimalRx_iff`, `dotProduct_signal_optimalRxStacked_le_of_le`,
  `dotProduct_optimalRxStacked_le_of_le`, `dotProduct_optimalRxStacked_lt_of_lt`.
-/

public section

namespace Papers.arxiv_2106_02243

open Matrix BigOperators

/-! ### Bi-Convexity of the AirComp Optimization Problem -/

private theorem sq_convex_comb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ℝ) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have h : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    rw [show a * u ^ 2 + b * v ^ 2 = (a + b) * (a * u ^ 2 + b * v ^ 2) by rw [hab, one_mul]]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

private theorem dotProduct_self_convex_comb {ι : Type*} [Fintype ι] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ι → ℝ) :
    dotProduct (a • u + b • v) (a • u + b • v) ≤
      a * dotProduct u u + b * dotProduct v v := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by simpa only [sq] using sq_convex_comb ha hb hab (u i) (v i)

private theorem stackVec_add {M : ℕ} (u v : Fin M → Fin 2 → ℝ) :
    stackVec (u + v) = stackVec u + stackVec v := rfl

private theorem stackVec_smul {M : ℕ} (c : ℝ) (u : Fin M → Fin 2 → ℝ) :
    stackVec (c • u) = c • stackVec u := rfl

/-- The matrix-form computation MSE `matrixCmse h σ g b` is convex in the stacked receive scaling
vector $\mathbf{g} \in \mathbb{R}^{2M}$ for any fixed transmit scaling factors $b$. -/
theorem convexOn_matrixCmse_rx {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    ConvexOn ℝ Set.univ (fun g : Fin M × Fin 2 → ℝ ↦ matrixCmse h σ g b) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ a c ha hc hac ↦ ?_⟩
  simp only [matrixCmse_def, smul_eq_mul]
  have hvec :
      vecMul (a • g₁ + c • g₂) (signalMatrix h b) - onesVec K =
        a • (vecMul g₁ (signalMatrix h b) - onesVec K) +
        c • (vecMul g₂ (signalMatrix h b) - onesVec K) := by
    rw [add_vecMul, smul_vecMul, smul_vecMul]
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [show onesVec K k = (a + c) * onesVec K k by rw [hac, one_mul]]
    ring
  rw [hvec]
  have h1 := dotProduct_self_convex_comb ha hc hac
    (vecMul g₁ (signalMatrix h b) - onesVec K) (vecMul g₂ (signalMatrix h b) - onesVec K)
  have h2 := mul_le_mul_of_nonneg_left (dotProduct_self_convex_comb ha hc hac g₁ g₂)
    (show 0 ≤ (1 / 2 : ℝ) * σ ^ 2 by positivity)
  linarith

/-- The computation MSE `cmse h σ g b` is convex in the receive scaling factor $g$ for any fixed
transmit scaling factors $b$. -/
theorem convexOn_cmse_rx {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    ConvexOn ℝ Set.univ (fun g : Fin M → Fin 2 → ℝ ↦ cmse h σ g b) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ a c ha hc hac ↦ ?_⟩
  simp only [cmse_eq_matrixCmse, stackVec_add, stackVec_smul]
  exact (convexOn_matrixCmse_rx h σ b).2 trivial trivial ha hc hac

/-- The per-sensor feasible transmit scaling set
$\{\mathbf{b}_k \mid \sum_{m=1}^M |\mathbf{b}_{km}|^2 \le P\}$ is convex. -/
theorem convex_feasibleSensorTxSet {M : ℕ} (P : ℝ) :
    Convex ℝ {bk : Fin M → Fin 2 → ℝ | IsFeasibleSensorTx P bk} := by
  intro bk₁ hbk₁ bk₂ hbk₂ a c ha hc hac
  simp only [Set.mem_ofPred_eq, isFeasibleSensorTx_iff, sensorPower_def, ← dotProduct_stackVec]
    at hbk₁ hbk₂ ⊢
  rw [stackVec_add, stackVec_smul, stackVec_smul]
  have h1 := dotProduct_self_convex_comb ha hc hac (stackVec bk₁) (stackVec bk₂)
  have h2 : a * dotProduct (stackVec bk₁) (stackVec bk₁) +
      c * dotProduct (stackVec bk₂) (stackVec bk₂) ≤ a * P + c * P :=
    add_le_add (mul_le_mul_of_nonneg_left hbk₁ ha) (mul_le_mul_of_nonneg_left hbk₂ hc)
  have h3 : a * P + c * P = P := by rw [← add_mul, hac, one_mul]
  linarith

/-- The joint feasible transmit scaling set across all $K$ sensors under per-sensor power budget
$P$ is convex. -/
theorem convex_feasibleTxSet {K M : ℕ} (P : ℝ) :
    Convex ℝ {b : Fin K → Fin M → Fin 2 → ℝ | IsFeasibleTx P b} :=
  fun _ hb₁ _ hb₂ _ _ ha hc hac k ↦ convex_feasibleSensorTxSet P (hb₁ k) (hb₂ k) ha hc hac

/-- The per-sensor squared signal-alignment loss `sensorLoss h g k bk` is convex in the sensor's
transmit scaling factor $\mathbf{b}_k$. -/
theorem convexOn_sensorLoss_tx {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) :
    ConvexOn ℝ Set.univ (fun bk : Fin M → Fin 2 → ℝ ↦ sensorLoss h g k bk) := by
  refine ⟨convex_univ, fun bk₁ _ bk₂ _ a c ha hc hac ↦ ?_⟩
  simp only [sensorLoss_eq_sq_dotProduct_effectiveChannelVec, smul_eq_mul,
    stackVec_add, stackVec_smul, dotProduct_add, dotProduct_smul]
  have hlin :
      a * dotProduct (effectiveChannelVec h g k) (stackVec bk₁) +
          c * dotProduct (effectiveChannelVec h g k) (stackVec bk₂) - 1 =
        a * (dotProduct (effectiveChannelVec h g k) (stackVec bk₁) - 1) +
          c * (dotProduct (effectiveChannelVec h g k) (stackVec bk₂) - 1) := by
    conv_lhs => rw [show (1 : ℝ) = (a + c) * 1 by rw [hac, one_mul]]
    ring
  rw [hlin]
  exact sq_convex_comb ha hc hac _ _

/-- The computation MSE `cmse h σ g b` is convex in the joint transmit scaling factors $b$ for any
fixed receive scaling factor $g$. -/
theorem convexOn_cmse_tx {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) :
    ConvexOn ℝ Set.univ (fun b : Fin K → Fin M → Fin 2 → ℝ ↦ cmse h σ g b) := by
  refine ⟨convex_univ, fun b₁ _ b₂ _ a c ha hc hac ↦ ?_⟩
  simp only [cmse_eq_sum_sensorLoss_add, smul_eq_mul]
  have hsum :
      ∑ k : Fin K, sensorLoss h g k ((a • b₁ + c • b₂) k) ≤
        a * ∑ k : Fin K, sensorLoss h g k (b₁ k) +
          c * ∑ k : Fin K, sensorLoss h g k (b₂ k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ (convexOn_sensorLoss_tx h g k).2 trivial trivial ha hc hac
  have hnoise :
      (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, dotProduct (g m) (g m) =
        (a + c) * ((1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, dotProduct (g m) (g m)) := by
    rw [hac, one_mul]
  linarith

/-! ### Joint Non-Convexity of the Coupled AirComp Problem -/

/-- Whenever $P > 0$ and at least one channel coefficient $h_{k_0, m_0}$ is nonzero, the joint
computation MSE $(g, b) \mapsto \mathrm{CMSE}(g, b)$ is not convex on the feasible set
$\mathbb{R}^{M \times 2} \times \{b \mid \mathrm{IsFeasibleTx}\; P\; b\}$. -/
theorem not_convexOn_cmse_joint_feasible {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    {P : ℝ} (hP : 0 < P) (h_ne : ∃ k₀ : Fin K, ∃ m₀ : Fin M, h k₀ m₀ ≠ 0) :
    ¬ ConvexOn ℝ (Set.univ ×ˢ {b : Fin K → Fin M → Fin 2 → ℝ | IsFeasibleTx P b})
      (fun gb : (Fin M → Fin 2 → ℝ) × (Fin K → Fin M → Fin 2 → ℝ) ↦ cmse h σ gb.1 gb.2) := by
  classical
  rintro hconv
  rcases h_ne with ⟨k₀, m₀, hh₀⟩
  let c : ℝ := Complex.normSq (h k₀ m₀)
  have hc : 0 < c := Complex.normSq_pos.mpr hh₀
  let s : ℝ := Real.sqrt (P / c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hP hc)
  let e₀ : Fin 2 → ℝ := ![1, 0]
  have he₀ : dotProduct e₀ e₀ = 1 := by simp [e₀, dotProduct, Fin.sum_univ_two]
  let b₀ : Fin 2 → ℝ := s • (channelRealMatrix (h k₀ m₀))ᵀ.mulVec e₀
  have hb₀_norm : dotProduct b₀ b₀ = P := by
    have htr : dotProduct ((channelRealMatrix (h k₀ m₀))ᵀ.mulVec e₀)
        ((channelRealMatrix (h k₀ m₀))ᵀ.mulVec e₀) = c := by
      rw [channelRealMatrix_transpose, dotProduct_channelRealMatrix_mulVec_self,
        Complex.normSq_conj, he₀, mul_one]
    rw [show b₀ = s • (channelRealMatrix (h k₀ m₀))ᵀ.mulVec e₀ from rfl,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, htr,
      show s * (s * c) = s ^ 2 * c by ring, Real.sq_sqrt (div_pos hP hc).le,
      div_mul_cancel₀ P hc.ne']
  let r : ℝ := s * c
  have hHb₀ : (channelRealMatrix (h k₀ m₀)).mulVec b₀ = r • e₀ := by
    rw [show b₀ = s • (channelRealMatrix (h k₀ m₀))ᵀ.mulVec e₀ from rfl,
      mulVec_smul, mulVec_mulVec, channelRealMatrix_mul_transpose_self,
      smul_mulVec, one_mulVec, smul_smul]
  let D : ℝ := r ^ 2 + (1 / 2 : ℝ) * σ ^ 2
  have hD_pos : 0 < D := by have : 0 < r := mul_pos hs_pos hc; positivity
  let t : ℝ := r / D
  let g : Fin M → Fin 2 → ℝ := fun m ↦ if m = m₀ then t • e₀ else 0
  let b : Fin K → Fin M → Fin 2 → ℝ := fun k m ↦ if k = k₀ ∧ m = m₀ then b₀ else 0
  have hb_feas : IsFeasibleTx P b := by
    intro k
    rw [isFeasibleSensorTx_iff, sensorPower_def]
    by_cases hk : k = k₀
    · subst hk
      have hterm : ∀ m : Fin M, dotProduct (b k m) (b k m) = if m = m₀ then P else 0 :=
        fun m ↦ by by_cases hm : m = m₀ <;> simp [b, hm, hb₀_norm]
      simp [hterm]
    · simp [b, hk, hP.le]
  have hnegb_feas : IsFeasibleTx P (-b) := fun k ↦ by
    simpa [isFeasibleSensorTx_iff, sensorPower_def] using hb_feas k
  have hsym : cmse h σ (-g) (-b) = cmse h σ g b := by
    simp only [cmse_def, Pi.neg_apply, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hcmse_gb :
      cmse h σ g b =
        (∑ k : Fin K, if k = k₀ then (t * r - 1) ^ 2 else (1 : ℝ)) +
          (1 / 2 : ℝ) * σ ^ 2 * t ^ 2 := by
    rw [cmse_def]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = k₀
      · subst hk
        have hm : ∀ m : Fin M,
            dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m)) =
              if m = m₀ then t * r else 0 := fun m ↦ by
          by_cases hm : m = m₀
          · subst hm; simp [g, b, hHb₀, dotProduct_smul, smul_dotProduct, he₀]; ring
          · simp [g, b, hm]
        simp [hm]
      · simp [b, hk]
    · have hgnorm : ∀ m : Fin M, dotProduct (g m) (g m) = if m = m₀ then t ^ 2 else 0 :=
        fun m ↦ by by_cases hm : m = m₀ <;> simp [g, hm, dotProduct_smul, smul_dotProduct, he₀, sq]
      simp [hgnorm]
  have hstrict : cmse h σ g b < cmse h σ 0 0 := by
    have hdiff_sum :
        (∑ _k : Fin K, (1 : ℝ)) -
            ∑ k : Fin K, (if k = k₀ then (t * r - 1) ^ 2 else (1 : ℝ)) =
          1 - (t * r - 1) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin K,
          (1 : ℝ) - (if k = k₀ then (t * r - 1) ^ 2 else (1 : ℝ)) =
            if k = k₀ then 1 - (t * r - 1) ^ 2 else 0 := fun k ↦ by split_ifs <;> ring
      simp [hterm]
    have hgap : cmse h σ 0 0 - cmse h σ g b = r ^ 2 / D := by
      have h0 : cmse h σ 0 0 = ∑ _k : Fin K, (1 : ℝ) := by simp [cmse_def]
      have hsub : cmse h σ 0 0 - cmse h σ g b =
          1 - (t * r - 1) ^ 2 - (1 / 2 : ℝ) * σ ^ 2 * t ^ 2 := by
        rw [h0, hcmse_gb]; linarith [hdiff_sum]
      rw [hsub]
      have hD_ne : D ≠ 0 := hD_pos.ne'
      simp only [t]
      field_simp [hD_ne]
      simp only [D]
      ring
    linarith [div_pos (sq_pos_of_pos (mul_pos hs_pos hc)) hD_pos]
  have hmid_ineq := hconv.2
    (show (g, b) ∈ Set.univ ×ˢ {b | IsFeasibleTx P b} from ⟨trivial, hb_feas⟩)
    (show (-g, -b) ∈ Set.univ ×ˢ {b | IsFeasibleTx P b} from ⟨trivial, hnegb_feas⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (g, b) + (1 / 2 : ℝ) • (-g, -b) = (0, 0) := by ext <;> simp
  rw [hmid] at hmid_ineq
  simp only [smul_eq_mul, hsym] at hmid_ineq
  linarith

/-- Whenever at least one channel coefficient $h_{k_0, m_0}$ is nonzero, the joint computation MSE
$(g, b) \mapsto \mathrm{CMSE}(g, b)$ is not convex on the full unconstrained domain. -/
theorem not_convexOn_cmse_joint {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (h_ne : ∃ k₀ : Fin K, ∃ m₀ : Fin M, h k₀ m₀ ≠ 0) :
    ¬ ConvexOn ℝ Set.univ
      (fun gb : (Fin M → Fin 2 → ℝ) × (Fin K → Fin M → Fin 2 → ℝ) ↦ cmse h σ gb.1 gb.2) :=
  fun hconv ↦ not_convexOn_cmse_joint_feasible h σ one_pos h_ne
    (hconv.subset (Set.subset_univ _) (convex_univ.prod (convex_feasibleTxSet 1)))

/-! ### Subsection III-A: Optimal Design of the Rx Scaling Factor -/

/-- Regularized $2M \times 2M$ receive Gram matrix
$\mathbf{S}\mathbf{S}^\top + \frac{1}{2}\sigma^2 \mathbf{I}$. -/
noncomputable def rxGramMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ :=
  signalMatrix h b * (signalMatrix h b)ᵀ +
    ((1 / 2 : ℝ) * σ ^ 2) • (1 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)

/-- Unfolding lemma for `rxGramMatrix`. -/
theorem rxGramMatrix_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    rxGramMatrix h σ b =
      signalMatrix h b * (signalMatrix h b)ᵀ +
        ((1 / 2 : ℝ) * σ ^ 2) • (1 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ) := by
  rfl

/-- Gradient $\frac{\partial \mathrm{CMSE}}{\partial \mathbf{g}^\top} =
2(\mathbf{g}^\top \mathbf{S} - \mathbf{1}^\top)\mathbf{S}^\top + \sigma^2 \mathbf{g}^\top$ of the
matrix-form computation MSE with respect to the stacked receive scaling vector $\mathbf{g}$. -/
noncomputable def rxCmseGradient {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) : Fin M × Fin 2 → ℝ :=
  (2 : ℝ) • vecMul (vecMul g (signalMatrix h b) - onesVec K) (signalMatrix h b)ᵀ + (σ ^ 2) • g

/-- Unfolding lemma for `rxCmseGradient`. -/
theorem rxCmseGradient_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    rxCmseGradient h σ b g =
      (2 : ℝ) • vecMul (vecMul g (signalMatrix h b) - onesVec K) (signalMatrix h b)ᵀ +
        (σ ^ 2) • g := by
  rfl

/-- Algebraic simplification of `rxCmseGradient` into
$2(\mathbf{g}^\top(\mathbf{S}\mathbf{S}^\top + \frac{1}{2}\sigma^2\mathbf{I}) -
\mathbf{1}^\top\mathbf{S}^\top)$. -/
theorem rxCmseGradient_eq_two_smul_sub {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    rxCmseGradient h σ b g =
      (2 : ℝ) • (vecMul g (rxGramMatrix h σ b) - vecMul (onesVec K) (signalMatrix h b)ᵀ) := by
  rw [rxCmseGradient_def, rxGramMatrix_def, sub_vecMul, vecMul_add, vecMul_vecMul,
    vecMul_smul, vecMul_one]
  ext mi
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The first-order stationarity condition `rxCmseGradient h σ b g = 0` is equivalent to the
normal equation
$\mathbf{g}^\top(\mathbf{S}\mathbf{S}^\top + \frac{1}{2}\sigma^2\mathbf{I}) =
\mathbf{1}^\top\mathbf{S}^\top$. -/
theorem rxCmseGradient_eq_zero_iff {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    rxCmseGradient h σ b g = 0 ↔
      vecMul g (rxGramMatrix h σ b) = vecMul (onesVec K) (signalMatrix h b)ᵀ := by
  rw [rxCmseGradient_eq_two_smul_sub, smul_eq_zero_iff_right (by norm_num), sub_eq_zero]

/-- The receive Gram matrix `rxGramMatrix h σ b` is symmetric. -/
theorem isSymm_rxGramMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    (rxGramMatrix h σ b).IsSymm := by
  rw [IsSymm, rxGramMatrix_def, transpose_add, transpose_mul, transpose_transpose,
    transpose_smul, transpose_one]

/-- The receive Gram matrix `rxGramMatrix h σ b` is Hermitian. -/
theorem isHermitian_rxGramMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    (rxGramMatrix h σ b).IsHermitian := by
  simpa only [isHermitian_iff_isSymm] using isSymm_rxGramMatrix h σ b

/-- When the receiver noise standard deviation $\sigma$ is nonzero, the regularized receive Gram
matrix $\mathbf{S}\mathbf{S}^\top + \frac{1}{2}\sigma^2\mathbf{I}$ is positive definite. -/
theorem posDef_rxGramMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    (rxGramMatrix h σ b).PosDef := by
  rw [rxGramMatrix_def]
  have hS : (signalMatrix h b * (signalMatrix h b)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (signalMatrix h b)
  exact (PosDef.one.smul (by positivity)).posSemidef_add hS

/-- When $\sigma \ne 0$, the regularized receive Gram matrix `rxGramMatrix h σ b` is invertible. -/
theorem isUnit_rxGramMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    IsUnit (rxGramMatrix h σ b) :=
  (posDef_rxGramMatrix h hσ b).isUnit

/-- Closed-form optimal stacked receive scaling vector
$(\mathbf{g}^\star)^\top = \mathbf{1}^\top \mathbf{S}^\top
(\mathbf{S}\mathbf{S}^\top + \frac{1}{2}\sigma^2\mathbf{I})^{-1}$. -/
noncomputable def optimalRxStacked {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) : Fin M × Fin 2 → ℝ :=
  vecMul (vecMul (onesVec K) (signalMatrix h b)ᵀ) (rxGramMatrix h σ b)⁻¹

/-- Unfolding lemma for `optimalRxStacked`. -/
theorem optimalRxStacked_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    optimalRxStacked h σ b =
      vecMul (vecMul (onesVec K) (signalMatrix h b)ᵀ) (rxGramMatrix h σ b)⁻¹ := by
  rfl

/-- Closed-form optimal per-frequency receive scaling factor $\mathbf{g}^\star$ obtained by
unstacking `optimalRxStacked`. -/
noncomputable def optimalRx {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) : Fin M → Fin 2 → ℝ :=
  unstackVec (optimalRxStacked h σ b)

/-- Unfolding lemma for `optimalRx`. -/
theorem optimalRx_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    optimalRx h σ b = unstackVec (optimalRxStacked h σ b) := by
  rfl

/-- Stacking `optimalRx` recovers `optimalRxStacked`. -/
@[simp]
theorem stackVec_optimalRx {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    stackVec (optimalRx h σ b) = optimalRxStacked h σ b := by
  rfl

/-- When $\sigma \ne 0$, `optimalRxStacked` satisfies the normal equation
$(\mathbf{g}^\star)^\top (\mathbf{S}\mathbf{S}^\top + \frac{1}{2}\sigma^2\mathbf{I}) =
\mathbf{1}^\top \mathbf{S}^\top$. -/
theorem vecMul_optimalRxStacked_rxGramMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ) :
    vecMul (optimalRxStacked h σ b) (rxGramMatrix h σ b) =
      vecMul (onesVec K) (signalMatrix h b)ᵀ := by
  have hdet : IsUnit (rxGramMatrix h σ b).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_rxGramMatrix h hσ b)
  rw [optimalRxStacked_def, vecMul_vecMul, (rxGramMatrix h σ b).nonsing_inv_mul hdet, vecMul_one]

/-- Column-vector form of the normal equation for `optimalRxStacked`:
$(\mathbf{S}\mathbf{S}^\top + \frac{1}{2}\sigma^2\mathbf{I})\mathbf{g}^\star =
(\mathbf{1}^\top\mathbf{S}^\top)^\top$. -/
theorem rxGramMatrix_mulVec_optimalRxStacked {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ) :
    (rxGramMatrix h σ b).mulVec (optimalRxStacked h σ b) =
      vecMul (onesVec K) (signalMatrix h b)ᵀ := by
  rw [← (isSymm_rxGramMatrix h σ b).eq, mulVec_transpose,
    vecMul_optimalRxStacked_rxGramMatrix h hσ b]

/-- When $\sigma \ne 0$, `optimalRxStacked h σ b` is the unique stationary point of
`rxCmseGradient`. -/
theorem rxCmseGradient_eq_zero_iff_eq_optimalRxStacked {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    rxCmseGradient h σ b g = 0 ↔ g = optimalRxStacked h σ b := by
  rw [rxCmseGradient_eq_zero_iff]
  have hdet : IsUnit (rxGramMatrix h σ b).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_rxGramMatrix h hσ b)
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ vecMul_optimalRxStacked_rxGramMatrix h hσ b⟩
  calc g = vecMul g 1 := (vecMul_one g).symm
    _ = vecMul g (rxGramMatrix h σ b * (rxGramMatrix h σ b)⁻¹) := by
        rw [(rxGramMatrix h σ b).mul_nonsing_inv hdet]
    _ = vecMul (vecMul g (rxGramMatrix h σ b)) (rxGramMatrix h σ b)⁻¹ :=
        (vecMul_vecMul g _ _).symm
    _ = optimalRxStacked h σ b := by rw [hg, optimalRxStacked_def]

/-- Quadratic expansion of `matrixCmse h σ g b` in terms of `rxGramMatrix h σ b`. -/
theorem matrixCmse_eq_dotProduct_rxGramMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    matrixCmse h σ g b =
      dotProduct g ((rxGramMatrix h σ b).mulVec g) -
        2 * dotProduct g (vecMul (onesVec K) (signalMatrix h b)ᵀ) +
        dotProduct (onesVec K) (onesVec K) := by
  rw [matrixCmse_def, rxGramMatrix_def]
  have hquad :
      dotProduct g ((signalMatrix h b * (signalMatrix h b)ᵀ +
          ((1 / 2 : ℝ) * σ ^ 2) • (1 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)).mulVec g) =
        dotProduct (vecMul g (signalMatrix h b)) (vecMul g (signalMatrix h b)) +
          (1 / 2 : ℝ) * σ ^ 2 * dotProduct g g := by
    rw [add_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_add, dotProduct_mulVec,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hcross :
      dotProduct (vecMul g (signalMatrix h b)) (onesVec K) =
        dotProduct g (vecMul (onesVec K) (signalMatrix h b)ᵀ) := by
    rw [vecMul_transpose, dotProduct_mulVec]
  have hcross' :
      dotProduct (onesVec K) (vecMul g (signalMatrix h b)) =
        dotProduct g (vecMul (onesVec K) (signalMatrix h b)ᵀ) := by
    rw [dotProduct_comm, hcross]
  rw [hquad]
  simp only [sub_dotProduct, dotProduct_sub, hcross, hcross']
  ring

/-! ### Directional and Fréchet Derivative of the Receive Objective -/

private theorem matrixCmse_add {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (g v : Fin M × Fin 2 → ℝ) :
    matrixCmse h σ (g + v) b =
      matrixCmse h σ g b + dotProduct (rxCmseGradient h σ b g) v +
        dotProduct v ((rxGramMatrix h σ b).mulVec v) := by
  have hsym_gv : dotProduct v ((rxGramMatrix h σ b).mulVec g) =
      dotProduct (vecMul g (rxGramMatrix h σ b)) v := by
    rw [dotProduct_comm, ← mulVec_transpose, (isSymm_rxGramMatrix h σ b).eq]
  have hsym_vg : dotProduct g ((rxGramMatrix h σ b).mulVec v) =
      dotProduct (vecMul g (rxGramMatrix h σ b)) v :=
    dotProduct_mulVec g (rxGramMatrix h σ b) v
  have hgrad : dotProduct (rxCmseGradient h σ b g) v =
      2 * (dotProduct (vecMul g (rxGramMatrix h σ b)) v -
        dotProduct (vecMul (onesVec K) (signalMatrix h b)ᵀ) v) := by
    rw [rxCmseGradient_eq_two_smul_sub, smul_dotProduct, smul_eq_mul, sub_dotProduct]
  rw [matrixCmse_eq_dotProduct_rxGramMatrix h σ b (g + v),
    matrixCmse_eq_dotProduct_rxGramMatrix h σ b g, hgrad]
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hsym_gv, hsym_vg, dotProduct_comm v]
  ring

private theorem isLittleO_quad_bound {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ v, ‖f v‖ ≤ C * ‖v‖ ^ 2) :
    f =o[nhds 0] fun v ↦ v := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hc (by linarith : 0 < C + 1))] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hCv : C * ‖v‖ ≤ c := by
    have h1 : C * ‖v‖ ≤ (C + 1) * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    have h2 : (C + 1) * ‖v‖ < (C + 1) * (c / (C + 1)) := mul_lt_mul_of_pos_left hv (by linarith)
    rw [mul_div_cancel₀ c (by linarith : C + 1 ≠ 0)] at h2
    linarith
  calc ‖f v‖ ≤ C * ‖v‖ ^ 2 := hf v
    _ = (C * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hCv (norm_nonneg v)

/-- Continuous linear functional $v \mapsto u^\top v$ on a finite-dimensional real vector space
`ι → ℝ`. -/
noncomputable def dotProductCLM {ι : Type*} [Fintype ι] (u : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ dotProduct u v
      map_add' := fun v w ↦ dotProduct_add u v w
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
    (∑ i : ι, ‖u i‖)
    (fun v ↦ by
      change ‖dotProduct u v‖ ≤ (∑ i : ι, ‖u i‖) * ‖v‖
      calc ‖∑ i : ι, u i * v i‖
          ≤ ∑ i : ι, ‖u i * v i‖ := norm_sum_le _ _
        _ = ∑ i : ι, ‖u i‖ * ‖v i‖ := Finset.sum_congr rfl fun i _ ↦ norm_mul (u i) (v i)
        _ ≤ ∑ i : ι, ‖u i‖ * ‖v‖ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
        _ = (∑ i : ι, ‖u i‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm)

/-- Evaluation lemma for `dotProductCLM`. -/
@[simp, grind =]
theorem dotProductCLM_apply {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotProductCLM u v = dotProduct u v := by
  rfl

/-- Fréchet derivative of `matrixCmse h σ · b` at `g`: the total derivative is the continuous
linear functional `dotProductCLM (rxCmseGradient h σ b g)`. -/
theorem hasFDerivAt_matrixCmse_rx {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    HasFDerivAt (fun g' : Fin M × Fin 2 → ℝ ↦ matrixCmse h σ g' b)
      (dotProductCLM (rxCmseGradient h σ b g)) g := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let G := rxGramMatrix h σ b
  have hrem : ∀ v : Fin M × Fin 2 → ℝ,
      matrixCmse h σ (g + v) b - matrixCmse h σ g b -
          dotProductCLM (rxCmseGradient h σ b g) v =
        dotProduct v (G.mulVec v) := fun v ↦ by
    rw [matrixCmse_add, dotProductCLM_apply]; ring
  simp_rw [hrem]
  refine isLittleO_quad_bound
    (C := ∑ i : Fin M × Fin 2, ∑ j : Fin M × Fin 2, ‖G i j‖)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hdot : dotProduct v (G.mulVec v) =
      ∑ i : Fin M × Fin 2, ∑ j : Fin M × Fin 2, v i * (G i j * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hdot]
  calc ‖∑ i : Fin M × Fin 2, ∑ j : Fin M × Fin 2, v i * (G i j * v j)‖
      ≤ ∑ i : Fin M × Fin 2, ‖∑ j : Fin M × Fin 2, v i * (G i j * v j)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin M × Fin 2, ∑ j : Fin M × Fin 2, ‖v i * (G i j * v j)‖ :=
        Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin M × Fin 2, ∑ j : Fin M × Fin 2, ‖G i j‖ * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_mul]
        have hmul : ‖v i‖ * ‖v j‖ ≤ ‖v‖ ^ 2 := by
          rw [sq]; exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm v j)
            (norm_nonneg _) (norm_nonneg _)
        calc ‖v i‖ * (‖G i j‖ * ‖v j‖) = ‖G i j‖ * (‖v i‖ * ‖v j‖) := by ring
          _ ≤ ‖G i j‖ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
    _ = (∑ i : Fin M × Fin 2, ∑ j : Fin M × Fin 2, ‖G i j‖) * ‖v‖ ^ 2 := by
        simp only [Finset.sum_mul]

/-- Directional derivative of `matrixCmse h σ · b` at `g` along `v`: the derivative at $t = 0$ of
$t \mapsto \mathrm{CMSE}(\mathbf{g} + t \mathbf{v}, b)$ equals
`dotProduct (rxCmseGradient h σ b g) v`. -/
theorem hasDerivAt_matrixCmse_rx {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (g v : Fin M × Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ matrixCmse h σ (g + t • v) b)
      (dotProduct (rxCmseGradient h σ b g) v) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ t : ℝ,
      matrixCmse h σ (g + (0 + t) • v) b - matrixCmse h σ (g + (0 : ℝ) • v) b -
          t • dotProduct (rxCmseGradient h σ b g) v =
        dotProduct v ((rxGramMatrix h σ b).mulVec v) * t ^ 2 := fun t ↦ by
    rw [zero_add, zero_smul, add_zero, matrixCmse_add, dotProduct_smul, mulVec_smul,
      dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  simp_rw [hrem]
  refine isLittleO_quad_bound (norm_nonneg (dotProduct v ((rxGramMatrix h σ b).mulVec v)))
    fun t ↦ ?_
  rw [norm_mul, norm_pow]

/-- Vanishing of the Fréchet derivative of `matrixCmse h σ · b` at `g` is equivalent to vanishing
of the closed-form gradient `rxCmseGradient h σ b g`. -/
theorem fderiv_matrixCmse_rx_eq_zero_iff {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    fderiv ℝ (fun g' : Fin M × Fin 2 → ℝ ↦ matrixCmse h σ g' b) g = 0 ↔
      rxCmseGradient h σ b g = 0 := by
  rw [(hasFDerivAt_matrixCmse_rx h σ b g).fderiv]
  refine ⟨fun hzero ↦ ?_, fun hg ↦ by ext v; simp [dotProductCLM_apply, hg]⟩
  have hdot : dotProduct (rxCmseGradient h σ b g) (rxCmseGradient h σ b g) = 0 := by
    have happ := DFunLike.congr_fun hzero (rxCmseGradient h σ b g)
    simpa [dotProductCLM_apply] using happ
  have hsum : ∑ i : Fin M × Fin 2, (rxCmseGradient h σ b g i) ^ 2 = 0 := by
    simpa only [dotProduct, sq] using hdot
  ext i
  exact sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)

/-- When $\sigma \ne 0$, vanishing of the Fréchet derivative of `matrixCmse h σ · b` at `g` is
equivalent to $g = \mathbf{g}^\star = \mathrm{optimalRxStacked}\; h\; \sigma\; b$. -/
theorem fderiv_matrixCmse_rx_eq_zero_iff_eq_optimalRxStacked {K M : ℕ}
    (h : Fin K → Fin M → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ)
    (g : Fin M × Fin 2 → ℝ) :
    fderiv ℝ (fun g' : Fin M × Fin 2 → ℝ ↦ matrixCmse h σ g' b) g = 0 ↔
      g = optimalRxStacked h σ b := by
  rw [fderiv_matrixCmse_rx_eq_zero_iff, rxCmseGradient_eq_zero_iff_eq_optimalRxStacked h hσ b g]

/-! ### Global Optimality and Noise-Variance Monotonicity of the Rx Scaling Factor -/

/-- Value of `matrixCmse` at `optimalRxStacked h σ b` when $\sigma \ne 0$. -/
theorem matrixCmse_optimalRxStacked_eq {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ) :
    matrixCmse h σ (optimalRxStacked h σ b) b =
      dotProduct (onesVec K) (onesVec K) -
        dotProduct (vecMul (onesVec K) (signalMatrix h b)ᵀ) (optimalRxStacked h σ b) := by
  rw [matrixCmse_eq_dotProduct_rxGramMatrix, rxGramMatrix_mulVec_optimalRxStacked h hσ b,
    dotProduct_comm (optimalRxStacked h σ b)]
  ring

/-- Exact completion-of-squares identity expressing the excess computation MSE
`matrixCmse h σ g b - matrixCmse h σ (optimalRxStacked h σ b) b` as the positive-definite quadratic
form in $\mathbf{g} - \mathbf{g}^\star$. -/
theorem matrixCmse_sub_optimalRxStacked {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    matrixCmse h σ g b - matrixCmse h σ (optimalRxStacked h σ b) b =
      dotProduct (g - optimalRxStacked h σ b)
        ((rxGramMatrix h σ b).mulVec (g - optimalRxStacked h σ b)) := by
  let gStar := optimalRxStacked h σ b
  let G := rxGramMatrix h σ b
  let c := vecMul (onesVec K) (signalMatrix h b)ᵀ
  have hG_mul : G.mulVec gStar = c := rxGramMatrix_mulVec_optimalRxStacked h hσ b
  have hG_symm : dotProduct gStar (G.mulVec g) = dotProduct g c := by
    rw [dotProduct_mulVec, vecMul_optimalRxStacked_rxGramMatrix h hσ b, dotProduct_comm]
  rw [matrixCmse_eq_dotProduct_rxGramMatrix h σ b g,
    matrixCmse_eq_dotProduct_rxGramMatrix h σ b gStar]
  change (dotProduct g (G.mulVec g) - 2 * dotProduct g c + dotProduct (onesVec K) (onesVec K)) -
      (dotProduct gStar (G.mulVec gStar) - 2 * dotProduct gStar c +
        dotProduct (onesVec K) (onesVec K)) =
    dotProduct (g - gStar) (G.mulVec (g - gStar))
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hG_mul, hG_symm]
  ring

/-- `optimalRxStacked h σ b` globally minimizes `matrixCmse h σ g b` over all
$\mathbf{g} \in \mathbb{R}^{2M}$ when $\sigma \ne 0$. -/
theorem matrixCmse_optimalRxStacked_le {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    matrixCmse h σ (optimalRxStacked h σ b) b ≤ matrixCmse h σ g b := by
  have hpos := (posDef_rxGramMatrix h hσ b).posSemidef.dotProduct_mulVec_nonneg
    (g - optimalRxStacked h σ b)
  simp only [star_trivial] at hpos
  linarith [matrixCmse_sub_optimalRxStacked h hσ b g]

/-- `optimalRxStacked h σ b` is the unique global minimizer of `matrixCmse h σ g b` when
$\sigma \ne 0$. -/
theorem matrixCmse_eq_optimalRxStacked_iff {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M × Fin 2 → ℝ) :
    matrixCmse h σ g b = matrixCmse h σ (optimalRxStacked h σ b) b ↔
      g = optimalRxStacked h σ b := by
  refine ⟨fun heq ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩
  have hzero :
      dotProduct (g - optimalRxStacked h σ b)
        ((rxGramMatrix h σ b).mulVec (g - optimalRxStacked h σ b)) = 0 := by
    linarith [matrixCmse_sub_optimalRxStacked h hσ b g]
  by_contra hne
  have hpos := (posDef_rxGramMatrix h hσ b).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  simp only [star_trivial] at hpos
  linarith

/-- `optimalRx h σ b` globally minimizes the computation MSE `cmse h σ g b` over all receive
scaling factors $g$ when $\sigma \ne 0$. -/
theorem cmse_optimalRx_le {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M → Fin 2 → ℝ) :
    cmse h σ (optimalRx h σ b) b ≤ cmse h σ g b := by
  rw [cmse_eq_matrixCmse, cmse_eq_matrixCmse, stackVec_optimalRx]
  exact matrixCmse_optimalRxStacked_le h hσ b (stackVec g)

/-- `optimalRx h σ b` is the unique global minimizer of `cmse h σ g b` when $\sigma \ne 0$. -/
theorem cmse_eq_cmse_optimalRx_iff {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : Fin K → Fin M → Fin 2 → ℝ) (g : Fin M → Fin 2 → ℝ) :
    cmse h σ g b = cmse h σ (optimalRx h σ b) b ↔ g = optimalRx h σ b := by
  rw [cmse_eq_matrixCmse, cmse_eq_matrixCmse, stackVec_optimalRx,
    matrixCmse_eq_optimalRxStacked_iff h hσ b (stackVec g)]
  refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, stackVec_optimalRx]⟩
  calc g = unstackVec (stackVec g) := rfl
    _ = optimalRx h σ b := by rw [hg, optimalRx_def]

/-- Increasing the receiver noise level from $\sigma_1 > 0$ to $\sigma_2 \ge \sigma_1$ decreases the
signal alignment inner product $(\mathbf{1}^\top \mathbf{S}^\top) \mathbf{g}^\star$. -/
theorem dotProduct_signal_optimalRxStacked_le_of_le {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) (b : Fin K → Fin M → Fin 2 → ℝ) :
    dotProduct (vecMul (onesVec K) (signalMatrix h b)ᵀ) (optimalRxStacked h σ₂ b) ≤
      dotProduct (vecMul (onesVec K) (signalMatrix h b)ᵀ) (optimalRxStacked h σ₁ b) := by
  have hσ₁_ne : σ₁ ≠ 0 := hσ₁.ne'
  have hσ₂_ne : σ₂ ≠ 0 := (lt_of_lt_of_le hσ₁ hσ).ne'
  have hle := matrixCmse_optimalRxStacked_le h hσ₁_ne b (optimalRxStacked h σ₂ b)
  have hdiff :
      matrixCmse h σ₂ (optimalRxStacked h σ₂ b) b -
          matrixCmse h σ₁ (optimalRxStacked h σ₂ b) b =
        (1 / 2 : ℝ) * (σ₂ ^ 2 - σ₁ ^ 2) *
          dotProduct (optimalRxStacked h σ₂ b) (optimalRxStacked h σ₂ b) := by
    simp only [matrixCmse_def]; ring
  have hsq : σ₁ ^ 2 ≤ σ₂ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_pos hσ₁, abs_of_pos (hσ₁.trans_le hσ)])
  have hnorm : 0 ≤ dotProduct (optimalRxStacked h σ₂ b) (optimalRxStacked h σ₂ b) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (σ₂ ^ 2 - σ₁ ^ 2) *
      dotProduct (optimalRxStacked h σ₂ b) (optimalRxStacked h σ₂ b) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hsq)) hnorm
  have hcmse_le :
      matrixCmse h σ₁ (optimalRxStacked h σ₁ b) b ≤
        matrixCmse h σ₂ (optimalRxStacked h σ₂ b) b := by linarith
  rw [matrixCmse_optimalRxStacked_eq h hσ₁_ne b,
    matrixCmse_optimalRxStacked_eq h hσ₂_ne b] at hcmse_le
  linarith

private theorem matrixCmse_optimalRxStacked_cross_sum {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₁ σ₂ : ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    (matrixCmse h σ₁ (optimalRxStacked h σ₂ b) b -
        matrixCmse h σ₁ (optimalRxStacked h σ₁ b) b) +
      (matrixCmse h σ₂ (optimalRxStacked h σ₁ b) b -
        matrixCmse h σ₂ (optimalRxStacked h σ₂ b) b) =
      (1 / 2 : ℝ) * (σ₂ ^ 2 - σ₁ ^ 2) *
        (dotProduct (optimalRxStacked h σ₁ b) (optimalRxStacked h σ₁ b) -
          dotProduct (optimalRxStacked h σ₂ b) (optimalRxStacked h σ₂ b)) := by
  simp only [matrixCmse_def]
  ring

/-- Increasing the receiver noise level from $\sigma_1 > 0$ to $\sigma_2 > \sigma_1$ decreases the
squared Euclidean norm $|\mathbf{g}^\star|^2$ of the optimal receive scaling factor. -/
theorem dotProduct_optimalRxStacked_le_of_le {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (b : Fin K → Fin M → Fin 2 → ℝ) :
    dotProduct (optimalRxStacked h σ₂ b) (optimalRxStacked h σ₂ b) ≤
      dotProduct (optimalRxStacked h σ₁ b) (optimalRxStacked h σ₁ b) := by
  have h1 := matrixCmse_optimalRxStacked_le h hσ₁.ne' b (optimalRxStacked h σ₂ b)
  have h2 := matrixCmse_optimalRxStacked_le h (hσ₁.trans hσ).ne' b (optimalRxStacked h σ₁ b)
  have hsum := matrixCmse_optimalRxStacked_cross_sum h σ₁ σ₂ b
  have hsq : σ₁ ^ 2 < σ₂ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos hσ₁, abs_of_pos (hσ₁.trans hσ)])
  have hfac : 0 < (1 / 2 : ℝ) * (σ₂ ^ 2 - σ₁ ^ 2) := mul_pos (by positivity) (sub_pos.mpr hsq)
  have hprod :
      0 ≤ (1 / 2 : ℝ) * (σ₂ ^ 2 - σ₁ ^ 2) *
        (dotProduct (optimalRxStacked h σ₁ b) (optimalRxStacked h σ₁ b) -
          dotProduct (optimalRxStacked h σ₂ b) (optimalRxStacked h σ₂ b)) := by linarith
  have hsub := nonneg_of_mul_nonneg_right hprod hfac
  linarith

/-- Whenever the aggregate signal vector $\mathbf{1}^\top \mathbf{S}^\top$ is nonzero, increasing
the receiver noise level from $\sigma_1 > 0$ to $\sigma_2 > \sigma_1$ strictly decreases the
squared Euclidean norm $|\mathbf{g}^\star|^2$ of the optimal receive scaling factor. -/
theorem dotProduct_optimalRxStacked_lt_of_lt {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (b : Fin K → Fin M → Fin 2 → ℝ)
    (hc : vecMul (onesVec K) (signalMatrix h b)ᵀ ≠ 0) :
    dotProduct (optimalRxStacked h σ₂ b) (optimalRxStacked h σ₂ b) <
      dotProduct (optimalRxStacked h σ₁ b) (optimalRxStacked h σ₁ b) := by
  refine lt_of_le_of_ne (dotProduct_optimalRxStacked_le_of_le h hσ₁ hσ b) fun heq ↦ ?_
  have h1 := matrixCmse_optimalRxStacked_le h hσ₁.ne' b (optimalRxStacked h σ₂ b)
  have h2 := matrixCmse_optimalRxStacked_le h (hσ₁.trans hσ).ne' b (optimalRxStacked h σ₁ b)
  have hsum := matrixCmse_optimalRxStacked_cross_sum h σ₁ σ₂ b
  rw [heq, sub_self, mul_zero] at hsum
  have hg_eq : optimalRxStacked h σ₂ b = optimalRxStacked h σ₁ b :=
    (matrixCmse_eq_optimalRxStacked_iff h hσ₁.ne' b (optimalRxStacked h σ₂ b)).mp (by linarith)
  have hnorm1 := vecMul_optimalRxStacked_rxGramMatrix h hσ₁.ne' b
  have hnorm2 := vecMul_optimalRxStacked_rxGramMatrix h (hσ₁.trans hσ).ne' b
  rw [hg_eq] at hnorm2
  have hsmul_zero : ((1 / 2 : ℝ) * (σ₂ ^ 2 - σ₁ ^ 2)) • optimalRxStacked h σ₁ b = 0 := by
    have hsub :
        vecMul (optimalRxStacked h σ₁ b) (rxGramMatrix h σ₂ b) -
          vecMul (optimalRxStacked h σ₁ b) (rxGramMatrix h σ₁ b) =
        ((1 / 2 : ℝ) * (σ₂ ^ 2 - σ₁ ^ 2)) • optimalRxStacked h σ₁ b := by
      simp only [rxGramMatrix_def, vecMul_add, vecMul_smul, vecMul_one]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [← hsub, hnorm1, hnorm2, sub_self]
  have hsq : σ₁ ^ 2 < σ₂ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos hσ₁, abs_of_pos (hσ₁.trans hσ)])
  have hg1_zero : optimalRxStacked h σ₁ b = 0 :=
    (smul_eq_zero_iff_right (mul_pos (by positivity) (sub_pos.mpr hsq)).ne').mp hsmul_zero
  rw [hg1_zero, zero_vecMul] at hnorm1
  exact hc hnorm1.symm

end Papers.arxiv_2106_02243
