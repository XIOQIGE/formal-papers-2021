module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2102_01828.HardwareEfficientCircuit

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Hardware-Efficient Ansatz Barren Plateau Theorem (Theorem 5)

Constructs the concrete `n`-qubit, `L`-layer Assumption-1 hardware-efficient ansatz
`hardwareEfficientPQC n hn L` (`eq:hardware-efficient-circuit`, `main.tex:433-437`), bridges its
exact `uniformVariance` via `PauliRotations` and `HardwareEfficientTransfer` to iterates of the
layer transfer operator `pauliLayerLT` (intertwined with `layerTransferLT` of Appendix F.1), and
proves:

* **Theorem 5 (Exponential convergence to the Haar 2-design limit & uniform barren plateau,
  `main.tex:506-515`)**: for every `n ≥ 2`, there exists `0 ≤ r < 1` (the exact Appendix F.1
  spectral contraction factor of `LT|_{E₁⊥}`) such that for every Hermitian Hamiltonian `H`,
  every density matrix `ρ`, every depth `L ≥ 1`, and every layer parameter `j` at layer `l`:
  1. `|Var(∂_j ⟨H⟩) - heaHaarLimit n ρ H| ≤ Tr(H²) · (r ^ (l - 1) + r ^ (L - 1 - l))`, where
     `0 ≤ heaHaarLimit n ρ H ≤ Tr(H²) / (2 (4^n - 1))`;
  2. `0 ≤ Var(∂_j ⟨H⟩) ≤ Tr(H²) / (2^n (2^n + 1)) + Tr(H²) · r ^ (max (l - 1) (L - 1 - l))`.
* **Eq. (16) Discrepancy Witness (`hea_eq16_literal_counterexample`, `main.tex:508`)**:
  at `H = 1`, `Var(∂_j ⟨1⟩) = 0` identically, whereas the literal expression `4 · 4^{-n} Tr(H²)`
  evaluates to `4 / 2^n > 0`.

## Main definitions

* `heaParamCount`, `heaLayerParam`, `heaFinalParam`, `hardwareEfficientPQC`: concrete `n`-qubit,
  `L`-layer Assumption-1 hardware-efficient ansatz.
* `heaHaarLimit`: exact Haar 2-design variance limit
  `(2^n Tr(ρ²) - 1) (2^n Tr(H²) - (Tr H)²) / (2 (4^n - 1)²)`.

## Main results

* `sum_pauliCoord_re_sq_eq`, `sum_pauliExpect_sq_eq`, `densityMatrix_trace_sq_bounds`:
  Pauli Plancherel identities and elementary purity bounds `2^{-n} ≤ Tr(ρ²) ≤ 1`.
* `hardwareEfficientPQC_isAssumptionOne`, `hardwareEfficientPQC_distinctParams`.
* `heaHaarLimit_bounds`, `hea_variance_exponential_convergence`,
  `hea_variance_uniform_barren_plateau`: **Theorem 5** (`main.tex:513-515`).
* `hea_eq16_literal_counterexample`: compiling counterexample at `H = 1` to literal Eq. (16).
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum


/-! ### Part 4: Exact Haar 2-Design Limit and Theorem 5 (`main.tex:506-515`) -/

/-- Exact Haar 2-design gradient variance limit of the hardware-efficient ansatz as `L₁, L₂ → ∞`:
`(2ⁿ Re Tr(ρ²) - 1) · (2ⁿ Re Tr(H²) - (Re Tr H)²) / (2 (4ⁿ - 1)²)`. -/
noncomputable def heaHaarLimit (n : ℕ)
    (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  (((2 : ℝ) ^ n * (ρ * ρ).trace.re - 1) *
    ((2 : ℝ) ^ n * (H * H).trace.re - H.trace.re ^ 2)) /
  (2 * ((4 : ℝ) ^ n - 1) ^ 2)

private theorem hea_dim_facts (n : ℕ) (hn : 2 ≤ n) :
    (0 : ℝ) < (2 : ℝ) ^ n ∧ (4 : ℝ) ≤ (4 : ℝ) ^ n ∧ (0 : ℝ) < (4 : ℝ) ^ n - 1 ∧
    ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n ∧
    ((Finset.univ.erase (0 : Fin n → Fin 4)).card : ℝ) = (4 : ℝ) ^ n - 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
      _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4sub : (0 : ℝ) < (4 : ℝ) ^ n - 1 := by linarith
  have h2sq : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcard : ((Finset.univ.erase (0 : Fin n → Fin 4)).card : ℝ) = (4 : ℝ) ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow n 4 (by norm_num))]
    simp
  exact ⟨h2pos, h4ge, h4sub, h2sq, hcard⟩

/-- `0 ≤ heaHaarLimit n ρ H ≤ Re Tr(H²) / (2 (4ⁿ - 1))` for every `n ≥ 2`, density matrix `ρ`,
and Hermitian `H`. -/
theorem heaHaarLimit_bounds (n : ℕ) (hn : 2 ≤ n)
    {ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (hH : H.IsHermitian) :
    0 ≤ heaHaarLimit n ρ H ∧
    heaHaarLimit n ρ H ≤ (H * H).trace.re / (2 * ((4 : ℝ) ^ n - 1)) := by
  rcases densityMatrix_trace_sq_bounds hρ with ⟨_, hρ1, hρ2⟩
  rcases sum_pauliCoord_re_sq_eq hH with ⟨hHsq, hH0⟩
  rcases hea_dim_facts n hn with ⟨h2pos, _, h4sub, _, _⟩
  have hH_ge : H.trace.re ^ 2 ≤ (2 : ℝ) ^ n * (H * H).trace.re := by
    have h0le : (pauliCoord H 0).re ^ 2 ≤ ∑ p : Fin n → Fin 4, (pauliCoord H p).re ^ 2 :=
      Finset.single_le_sum (f := fun p : Fin n → Fin 4 => (pauliCoord H p).re ^ 2)
        (fun p _ => sq_nonneg _) (Finset.mem_univ (0 : Fin n → Fin 4))
    rw [hH0, hHsq, mul_pow, inv_pow] at h0le
    have hmul := mul_le_mul_of_nonneg_left h0le (pow_nonneg h2pos.le 2)
    have h2ne : (2 : ℝ) ^ n ≠ 0 := h2pos.ne'
    have hlhs : ((2 : ℝ) ^ n) ^ 2 * (((2 : ℝ) ^ n) ^ 2)⁻¹ * H.trace.re ^ 2 = H.trace.re ^ 2 := by
      field_simp [h2ne]
    have hrhs : ((2 : ℝ) ^ n) ^ 2 * (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) =
        (2 : ℝ) ^ n * (H * H).trace.re := by field_simp [h2ne]
    linarith [mul_assoc (((2 : ℝ) ^ n) ^ 2) (((2 : ℝ) ^ n) ^ 2)⁻¹ (H.trace.re ^ 2)]
  have hH_nn : 0 ≤ (H * H).trace.re := by
    have : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := by
      rw [← hHsq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [inv_pos.mpr h2pos]
  unfold heaHaarLimit
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2sq : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hfac : ((2 : ℝ) ^ n * (ρ * ρ).trace.re - 1) ≤ (2 : ℝ) ^ n - 1 := by nlinarith
    have hprod1 : ((2 : ℝ) ^ n * (ρ * ρ).trace.re - 1) *
        ((2 : ℝ) ^ n * (H * H).trace.re - H.trace.re ^ 2) ≤
        ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n * (H * H).trace.re) :=
      mul_le_mul hfac (by linarith [sq_nonneg H.trace.re]) (by linarith)
        (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ n by exact one_le_pow₀ (by norm_num)])
    have h2le : ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n - 1 := by
      nlinarith [h2sq, show (1 : ℝ) ≤ (2 : ℝ) ^ n by exact one_le_pow₀ (by norm_num)]
    have hnum : ((2 : ℝ) ^ n * (ρ * ρ).trace.re - 1) *
        ((2 : ℝ) ^ n * (H * H).trace.re - H.trace.re ^ 2) ≤
        (H * H).trace.re * ((4 : ℝ) ^ n - 1) := by
      calc _ ≤ ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n * (H * H).trace.re) := hprod1
        _ = (((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ n) * (H * H).trace.re := by ring
        _ ≤ ((4 : ℝ) ^ n - 1) * (H * H).trace.re := mul_le_mul_of_nonneg_right h2le hH_nn
        _ = (H * H).trace.re * ((4 : ℝ) ^ n - 1) := by ring
    nlinarith [h4sub, hnum]

private theorem heaDiffLayerOp_props (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (s : Fin 3) :
    (∀ u v, pauliDot (heaDiffLayerOp n hn k s u) v = pauliDot u (heaDiffLayerAdj n hn k s v)) ∧
    (∀ u v, heaDiffLayerOp n hn k s (u + v) =
      heaDiffLayerOp n hn k s u + heaDiffLayerOp n hn k s v) ∧
    (∀ u, (∑ p, (heaDiffLayerOp n hn k s u p) ^ 2) ≤ ∑ p, (u p) ^ 2) ∧
    (∀ u, (∀ p, 0 ≤ u p) → ∀ p, 0 ≤ heaDiffLayerOp n hn k s u p) ∧
    (∀ c₀ c₁ : ℝ, 0 ≤ c₁ →
      let w := heaDiffLayerOp n hn k s (fun p => if p = 0 then c₀ else c₁)
      w 0 = 0 ∧ (∀ p, 0 ≤ w p ∧ w p ≤ c₁) ∧ (∑ p, w p) = ((4 : ℝ) ^ n / 2) * c₁) ∧
    (∀ c₀ c₁ : ℝ, 0 ≤ c₁ →
      let u := heaDiffLayerAdj n hn k s (fun p => if p = 0 then c₀ else c₁)
      u 0 = 0 ∧ (∀ p, 0 ≤ u p ∧ u p ≤ c₁)) := by
  have havg_add : ∀ (ax : RotAxis) (q : Fin n) (u v : (Fin n → Fin 4) → ℝ),
      diagAvgRot ax q (u + v) = diagAvgRot ax q u + diagAvgRot ax q v := by
    intro ax q u v; funext p; simp only [diagAvgRot_apply, Pi.add_apply]; split_ifs <;> ring
  have hder_add : ∀ (ax : RotAxis) (q : Fin n) (u v : (Fin n → Fin 4) → ℝ),
      diagDerivRot ax q (u + v) = diagDerivRot ax q u + diagDerivRot ax q v := by
    intro ax q u v; funext p; simp only [diagDerivRot_apply, Pi.add_apply]; split_ifs <;> ring
  have hcn_add : ∀ (a b : Fin n) (u v : (Fin n → Fin 4) → ℝ),
      diagCnotPullback a b (u + v) = diagCnotPullback a b u + diagCnotPullback a b v := by
    intro a b u v; funext p; simp only [diagCnotPullback_apply, Pi.add_apply]
  have hblk_add : ∀ (a b : Fin n) (u v : (Fin n → Fin 4) → ℝ),
      pauliBlock a b (u + v) = pauliBlock a b u + pauliBlock a b v := fun a b u v => by
    rw [pauliBlock_eq, pauliBlock_eq, pauliBlock_eq, hcn_add, havg_add, havg_add, havg_add]
  have hdblk_add : ∀ (a b : Fin n) (u v : (Fin n → Fin 4) → ℝ),
      pauliDiffBlock a b s (u + v) = pauliDiffBlock a b s u + pauliDiffBlock a b s v := by
    intro a b u v
    rw [pauliDiffBlock_eq, pauliDiffBlock_eq, pauliDiffBlock_eq]
    fin_cases s <;> simp only [hcn_add, havg_add, hder_add]
  have hblk_l2 : ∀ (a b : Fin n) (hne : a ≠ b) (u : (Fin n → Fin 4) → ℝ),
      (∑ p, (pauliBlock a b u p) ^ 2) ≤ ∑ p, (u p) ^ 2 := fun a b hne u => by
    rw [pauliBlock_eq]
    exact (diagAvgRot_normSq_le _ _ _).trans ((diagAvgRot_normSq_le _ _ _).trans
      ((diagAvgRot_normSq_le _ _ _).trans (diagCnotPullback_normSq a b hne u).le))
  have hdblk_l2 : ∀ (a b : Fin n) (hne : a ≠ b) (u : (Fin n → Fin 4) → ℝ),
      (∑ p, (pauliDiffBlock a b s u p) ^ 2) ≤ ∑ p, (u p) ^ 2 := by
    intro a b hne u; rw [pauliDiffBlock_eq]; fin_cases s
    · exact (diagDerivRot_basic _ _ _).2.1.trans ((diagAvgRot_normSq_le _ _ _).trans
        ((diagAvgRot_normSq_le _ _ _).trans (diagCnotPullback_normSq a b hne u).le))
    · exact (diagAvgRot_normSq_le _ _ _).trans ((diagDerivRot_basic _ _ _).2.1.trans
        ((diagAvgRot_normSq_le _ _ _).trans (diagCnotPullback_normSq a b hne u).le))
    · exact (diagAvgRot_normSq_le _ _ _).trans ((diagAvgRot_normSq_le _ _ _).trans
        ((diagDerivRot_basic _ _ _).2.1.trans (diagCnotPullback_normSq a b hne u).le))
  have hblk_nn : ∀ (a b : Fin n) (hne : a ≠ b) (u : (Fin n → Fin 4) → ℝ),
      (∀ p, 0 ≤ u p) → ∀ p, 0 ≤ pauliBlock a b u p := fun a b hne u hu => by
    rw [pauliBlock_eq]
    exact (diagAvgRot_basic _ _ _).2.2.1 ((diagAvgRot_basic _ _ _).2.2.1
      ((diagAvgRot_basic _ _ _).2.2.1 ((diagCnotPullback_basic a b hne u).2.2.1 hu)))
  have hdblk_nn : ∀ (a b : Fin n) (hne : a ≠ b) (u : (Fin n → Fin 4) → ℝ),
      (∀ p, 0 ≤ u p) → ∀ p, 0 ≤ pauliDiffBlock a b s u p := by
    intro a b hne u hu; rw [pauliDiffBlock_eq]; fin_cases s
    · exact (diagDerivRot_basic _ _ _).2.2.1 ((diagAvgRot_basic _ _ _).2.2.1
        ((diagAvgRot_basic _ _ _).2.2.1 ((diagCnotPullback_basic a b hne u).2.2.1 hu)))
    · exact (diagAvgRot_basic _ _ _).2.2.1 ((diagDerivRot_basic _ _ _).2.2.1
        ((diagAvgRot_basic _ _ _).2.2.1 ((diagCnotPullback_basic a b hne u).2.2.1 hu)))
    · exact (diagAvgRot_basic _ _ _).2.2.1 ((diagAvgRot_basic _ _ _).2.2.1
        ((diagDerivRot_basic _ _ _).2.2.1 ((diagCnotPullback_basic a b hne u).2.2.1 hu)))
  have hblk_pres : ∀ (a b : Fin n) (hne : a ≠ b) (c₁ : ℝ) (u : (Fin n → Fin 4) → ℝ),
      u 0 = 0 → (∀ p, 0 ≤ u p ∧ u p ≤ c₁) →
      pauliBlock a b u 0 = 0 ∧ (∀ p, 0 ≤ pauliBlock a b u p ∧ pauliBlock a b u p ≤ c₁) ∧
      (∑ p, pauliBlock a b u p) = ∑ p, u p := by
    intro a b hne c₁ u hu0 hub
    have hc1 : 0 ≤ c₁ := by linarith [(hub 0).1, (hub 0).2]
    have h0 : pauliBlock a b u 0 = 0 := by
      rw [pauliBlock_eq, (diagAvgRot_basic _ _ _).1, (diagAvgRot_basic _ _ _).1,
        (diagAvgRot_basic _ _ _).1, (diagCnotPullback_basic a b hne u).1, hu0]
    have hle : ∀ p, pauliBlock a b u p ≤ c₁ := fun p => by
      by_cases hp0 : p = 0
      · subst hp0; rw [h0]; exact hc1
      · rw [pauliBlock_eq]
        exact (diagAvgRot_basic _ _ _).2.2.2.1 c₁
          ((diagAvgRot_basic _ _ _).2.2.2.1 c₁
            ((diagAvgRot_basic _ _ _).2.2.2.1 c₁
              ((diagCnotPullback_basic a b hne u).2.2.2.1 c₁ (fun q _ => (hub q).2)))) p hp0
    have hsum : (∑ p, pauliBlock a b u p) = ∑ p, u p := by
      rw [pauliBlock_eq, (diagAvgRot_basic _ _ _).2.1, (diagAvgRot_basic _ _ _).2.1,
        (diagAvgRot_basic _ _ _).2.1, (diagCnotPullback_basic a b hne u).2.1]
    exact ⟨h0, fun p => ⟨hblk_nn a b hne u (fun q => (hub q).1) p, hle p⟩, hsum⟩
  have hblk_const : ∀ (a b : Fin n) (hne : a ≠ b) (c₀ c₁ : ℝ),
      pauliBlock a b (fun p => if p = 0 then c₀ else c₁) = fun p => if p = 0 then c₀ else c₁ := by
    intro a b hne c₀ c₁; funext p; rw [pauliBlock_eq]
    exact (diagAvgRot_basic _ _ _).2.2.2.2 c₀ c₁
      ((diagAvgRot_basic _ _ _).2.2.2.2 c₀ c₁
        ((diagAvgRot_basic _ _ _).2.2.2.2 c₀ c₁
          ((diagCnotPullback_basic a b hne _).2.2.2.2 c₀ c₁ fun _ => rfl))) p
  have hdblk_const : ∀ (a b : Fin n) (hne : a ≠ b) (c₀ c₁ : ℝ), 0 ≤ c₁ →
      let w := pauliDiffBlock a b s (fun p => if p = 0 then c₀ else c₁)
      w 0 = 0 ∧ (∀ p, 0 ≤ w p ∧ w p ≤ c₁) ∧ (∑ p, w p) = ((4 : ℝ) ^ n / 2) * c₁ := by
    intro a b hne c₀ c₁ hc₁
    have hcn : diagCnotPullback a b (fun p => if p = 0 then c₀ else c₁) =
        fun p => if p = 0 then c₀ else c₁ := funext fun p =>
      (diagCnotPullback_basic a b hne _).2.2.2.2 c₀ c₁ (fun _ => rfl) p
    have havg : ∀ ax : RotAxis, diagAvgRot ax b (fun p => if p = 0 then c₀ else c₁) =
        fun p => if p = 0 then c₀ else c₁ := fun ax => funext fun p =>
      (diagAvgRot_basic ax b _).2.2.2.2 c₀ c₁ (fun _ => rfl) p
    have hder_c : ∀ ax : RotAxis,
        let f := diagDerivRot ax b (fun p => if p = 0 then c₀ else c₁)
        f 0 = 0 ∧ (∀ p, 0 ≤ f p ∧ f p ≤ c₁) ∧ (∑ p, f p) = ((4 : ℝ) ^ n / 2) * c₁ := by
      intro ax
      refine ⟨(diagDerivRot_basic ax b _).1, fun p => ⟨?_, ?_⟩, diagDerivRot_sum_const ax b c₀ c₁⟩
      · rw [diagDerivRot_apply]
        by_cases hfix : p b = 0 ∨ p b = ax.idx
        · simp only [iff_true_intro hfix, ↓reduceIte]; exact le_rfl
        · have hp0 : p ≠ 0 := fun h => hfix (Or.inl (by simp [h]))
          have hp'0 : Function.update p b (ax.partner (p b)) ≠ 0 := by
            intro h0; have hb :=
              congrFun h0 b; simp only [Function.update_self, Pi.zero_apply] at hb
            generalize p b = x at hfix hb
            cases ax <;> fin_cases x <;> simp at hfix hb
          simp only [iff_false_intro hfix, iff_false_intro hp0, iff_false_intro hp'0, ↓reduceIte]
          linarith
      · exact (diagDerivRot_basic ax b _).2.2.2 c₁ hc₁ (fun q hq => by simp [hq]) p
    have havg_pres : ∀ (ax : RotAxis) (f : (Fin n → Fin 4) → ℝ),
        f 0 = 0 → (∀ p, 0 ≤ f p ∧ f p ≤ c₁) → (∑ p, f p) = ((4 : ℝ) ^ n / 2) * c₁ →
        diagAvgRot ax b f 0 = 0 ∧ (∀ p, 0 ≤ diagAvgRot ax b f p ∧ diagAvgRot ax b f p ≤ c₁) ∧
        (∑ p, diagAvgRot ax b f p) = ((4 : ℝ) ^ n / 2) * c₁ := by
      intro ax f hf0 hfb hfs
      refine ⟨(diagAvgRot_basic ax b f).1.trans hf0, fun p => ⟨(diagAvgRot_basic ax b f).2.2.1
        (fun q => (hfb q).1) p, ?_⟩, (diagAvgRot_basic ax b f).2.1.trans hfs⟩
      by_cases hp0 : p = 0
      · subst hp0; rw [(diagAvgRot_basic ax b f).1, hf0]; exact hc₁
      · exact (diagAvgRot_basic ax b f).2.2.2.1 c₁ (fun q _ => (hfb q).2) p hp0
    rw [pauliDiffBlock_eq]
    fin_cases s
    · simp only [hcn, havg]; exact hder_c .Z
    · simp only [hcn, havg]
      rcases hder_c .X with ⟨h0, hb, hs⟩
      exact havg_pres .Z _ h0 hb hs
    · simp only [hcn]
      rcases hder_c .Z with ⟨h0, hb, hs⟩
      rcases havg_pres .X _ h0 hb hs with ⟨h0', hb', hs'⟩
      exact havg_pres .Z _ h0' hb' hs'
  have hadj_step : ∀ (r : ℕ) (hr : r ≤ n) (u v : (Fin n → Fin 4) → ℝ),
      pauliDot (heaDiffLayerAux n hn k s r hr u) v =
        pauliDot u (heaDiffLayerAdjAux n hn k s r hr v) := by
    intro r
    induction r with
    | zero => intro _ _ _; rw [heaDiffLayerAux_zero, heaDiffLayerAdjAux_zero]
    | succ r ih =>
      intro hr u v
      let kr : Fin n := ⟨r, by omega⟩
      rw [heaDiffLayerAux_succ, heaDiffLayerAdjAux_succ]
      dsimp only
      split_ifs with hkr
      · have hdb : ∀ w₁ w₂, pauliDot (pauliDiffBlock kr (nextIdx n hn kr) s w₁) w₂ =
            pauliDot w₁ (pauliDiffBlockAdj kr (nextIdx n hn kr) s w₂) := by
          intro w₁ w₂; rw [pauliDiffBlock_eq, pauliDiffBlockAdj_eq]
          fin_cases s <;>
            simp only [diagAvgRot_selfAdjoint, diagDerivRot_selfAdjoint,
              diagCnotPullback_selfAdjoint kr (nextIdx n hn kr) (nextIdx_ne hn kr)]
        rw [hdb, ih (by omega)]
      · rw [pauliBlock_eq, diagAvgRot_selfAdjoint, diagAvgRot_selfAdjoint, diagAvgRot_selfAdjoint,
          diagCnotPullback_selfAdjoint kr (nextIdx n hn kr) (nextIdx_ne hn kr), ← pauliBlockAdj_eq,
          ih (by omega)]
  have hadd_step : ∀ (r : ℕ) (hr : r ≤ n) (u v : (Fin n → Fin 4) → ℝ),
      heaDiffLayerAux n hn k s r hr (u + v) =
        heaDiffLayerAux n hn k s r hr u + heaDiffLayerAux n hn k s r hr v := by
    intro r; induction r with
    | zero => intro _ _ _; rw [heaDiffLayerAux_zero, heaDiffLayerAux_zero, heaDiffLayerAux_zero]
    | succ r ih =>
      intro hr u v
      rw [heaDiffLayerAux_succ, heaDiffLayerAux_succ, heaDiffLayerAux_succ, ih (by omega)]
      dsimp only; split_ifs
      · exact hdblk_add _ _ _ _
      · exact hblk_add _ _ _ _
  have hl2_step : ∀ (r : ℕ) (hr : r ≤ n) (u : (Fin n → Fin 4) → ℝ),
      (∑ p, (heaDiffLayerAux n hn k s r hr u p) ^ 2) ≤ ∑ p, (u p) ^ 2 := by
    intro r; induction r with
    | zero => intro _ _; rw [heaDiffLayerAux_zero]
    | succ r ih =>
      intro hr u; rw [heaDiffLayerAux_succ]; dsimp only; split_ifs
      · exact (hdblk_l2 _ _ (nextIdx_ne hn _) _).trans (ih (by omega) u)
      · exact (hblk_l2 _ _ (nextIdx_ne hn _) _).trans (ih (by omega) u)
  have hnn_step : ∀ (r : ℕ) (hr : r ≤ n) (u : (Fin n → Fin 4) → ℝ),
      (∀ p, 0 ≤ u p) → ∀ p, 0 ≤ heaDiffLayerAux n hn k s r hr u p := by
    intro r; induction r with
    | zero => intro _ u hu; rw [heaDiffLayerAux_zero]; exact hu
    | succ r ih =>
      intro hr u hu; rw [heaDiffLayerAux_succ]; dsimp only; split_ifs
      · exact hdblk_nn _ _ (nextIdx_ne hn _) _ (ih (by omega) u hu)
      · exact hblk_nn _ _ (nextIdx_ne hn _) _ (ih (by omega) u hu)
  have hconst_step : ∀ (r : ℕ) (hr : r ≤ n) (c₀ c₁ : ℝ), 0 ≤ c₁ →
      let w := heaDiffLayerAux n hn k s r hr (fun p => if p = 0 then c₀ else c₁)
      if k.1 < r then w 0 = 0 ∧ (∀ p, 0 ≤ w p ∧ w p ≤ c₁) ∧ (∑ p, w p) = ((4 : ℝ) ^ n / 2) * c₁
      else w = fun p => if p = 0 then c₀ else c₁ := by
    intro r; induction r with
    | zero => intro _ _ _ _; dsimp only; rw [heaDiffLayerAux_zero]; simp
    | succ r ih =>
      intro hr c₀ c₁ hc₁
      have hih := ih (by omega) c₀ c₁ hc₁
      dsimp only
      rw [heaDiffLayerAux_succ]
      dsimp only
      by_cases hkr : (⟨r, by omega⟩ : Fin n) = k
      · have hrv : r = k.1 := by have := congrArg Fin.val hkr; dsimp at this; exact this
        have hlt : k.1 < r + 1 := by omega
        have hlt' : ¬k.1 < r := by omega
        simp only [hlt, hkr, ↓reduceIte]
        simp only [hlt', ↓reduceIte] at hih
        rw [hih]; exact hdblk_const _ _ (nextIdx_ne hn _) c₀ c₁ hc₁
      · have hrne : r ≠ k.1 := fun h => hkr (Fin.ext h)
        by_cases hlt : k.1 < r + 1
        · have hlt' : k.1 < r := by omega
          simp only [hlt, hkr, ↓reduceIte]
          simp only [hlt', ↓reduceIte] at hih
          rcases hih with ⟨h0, hb, hs⟩
          rcases hblk_pres _ _ (nextIdx_ne hn _) c₁ _ h0 hb with ⟨h0', hb', hs'⟩
          exact ⟨h0', hb', hs'.trans hs⟩
        · have hlt' : ¬k.1 < r := by omega
          simp only [hlt, hkr, ↓reduceIte]
          simp only [hlt', ↓reduceIte] at hih
          rw [hih]; exact hblk_const _ _ (nextIdx_ne hn _) c₀ c₁
  -- Adjoint action on `fun p => if p = 0 then c₀ else c₁`!
  have hadj_const : ∀ (c₀ c₁ : ℝ), 0 ≤ c₁ →
      let u := heaDiffLayerAdj n hn k s (fun p => if p = 0 then c₀ else c₁)
      u 0 = 0 ∧ (∀ p, 0 ≤ u p ∧ u p ≤ c₁) := by
    intro c₀ c₁ hc₁
    have hblkA_const : ∀ (a b : Fin n) (hne : a ≠ b),
        pauliBlockAdj a b (fun p => if p = 0 then c₀ else c₁) = fun p => if p =
          0 then c₀ else c₁ := by
      intro a b hne; funext p; rw [pauliBlockAdj_eq]
      exact (diagCnotPullback_basic a b hne _).2.2.2.2 c₀ c₁
        ((diagAvgRot_basic _ _ _).2.2.2.2 c₀ c₁
          ((diagAvgRot_basic _ _ _).2.2.2.2 c₀ c₁
            ((diagAvgRot_basic _ _ _).2.2.2.2 c₀ c₁ fun _ => rfl))) p
    have hblkA_pres : ∀ (a b : Fin n) (hne : a ≠ b) (f : (Fin n → Fin 4) → ℝ),
        f 0 = 0 → (∀ p, 0 ≤ f p ∧ f p ≤ c₁) →
        pauliBlockAdj a b f 0 = 0 ∧ (∀ p, 0 ≤ pauliBlockAdj a b f p ∧
          pauliBlockAdj a b f p ≤ c₁) := by
      intro a b hne f hf0 hfb
      have h0 : pauliBlockAdj a b f 0 = 0 := by
        rw [pauliBlockAdj_eq, (diagCnotPullback_basic a b hne _).1,
          (diagAvgRot_basic _ _ _).1, (diagAvgRot_basic _ _ _).1, (diagAvgRot_basic _ _ _).1, hf0]
      refine ⟨h0, fun p => ⟨?_, ?_⟩⟩
      · rw [pauliBlockAdj_eq]
        exact (diagCnotPullback_basic a b hne _).2.2.1 ((diagAvgRot_basic _ _ _).2.2.1
          ((diagAvgRot_basic _ _ _).2.2.1 ((diagAvgRot_basic _ _ _).2.2.1 fun q => (hfb q).1))) p
      · by_cases hp0 : p = 0
        · subst hp0; rw [h0]; exact hc₁
        · rw [pauliBlockAdj_eq]
          exact (diagCnotPullback_basic a b hne _).2.2.2.1 c₁ ((diagAvgRot_basic _ _ _).2.2.2.1 c₁
            ((diagAvgRot_basic _ _ _).2.2.2.1 c₁ ((diagAvgRot_basic _ _ _).2.2.2.1 c₁
              fun q _ => (hfb q).2))) p hp0
    have hdblkA_const : ∀ (a b : Fin n) (hne : a ≠ b),
        let f := pauliDiffBlockAdj a b s (fun p => if p = 0 then c₀ else c₁)
        f 0 = 0 ∧ (∀ p, 0 ≤ f p ∧ f p ≤ c₁) := by
      intro a b hne
      have havg : ∀ ax : RotAxis, diagAvgRot ax b (fun p => if p = 0 then c₀ else c₁) =
          fun p => if p = 0 then c₀ else c₁ := fun ax => funext fun p =>
        (diagAvgRot_basic ax b _).2.2.2.2 c₀ c₁ (fun _ => rfl) p
      have hder_c : ∀ ax : RotAxis,
          let f := diagDerivRot ax b (fun p => if p = 0 then c₀ else c₁)
          f 0 = 0 ∧ (∀ p, 0 ≤ f p ∧ f p ≤ c₁) := fun ax => by
        refine ⟨(diagDerivRot_basic ax b _).1, fun p => ⟨?_,
          (diagDerivRot_basic ax b _).2.2.2 c₁ hc₁ (fun q hq => by simp [hq]) p⟩⟩
        rw [diagDerivRot_apply]
        by_cases hfix : p b = 0 ∨ p b = ax.idx
        · simp only [iff_true_intro hfix, ↓reduceIte]; exact le_rfl
        · have hp0 : p ≠ 0 := fun h => hfix (Or.inl (by simp [h]))
          have hp'0 : Function.update p b (ax.partner (p b)) ≠ 0 := by
            intro h0; have hb :=
              congrFun h0 b; simp only [Function.update_self, Pi.zero_apply] at hb
            generalize p b = x at hfix hb
            cases ax <;> fin_cases x <;> simp at hfix hb
          simp only [iff_false_intro hfix, iff_false_intro hp0, iff_false_intro hp'0, ↓reduceIte]
          linarith
      have havg_p : ∀ (ax : RotAxis) (f : (Fin n → Fin 4) → ℝ),
          f 0 = 0 → (∀ p, 0 ≤ f p ∧ f p ≤ c₁) →
          diagAvgRot ax b f 0 = 0 ∧ (∀ p, 0 ≤ diagAvgRot ax b f p ∧ diagAvgRot ax b f p ≤ c₁) := by
        intro ax f hf0 hfb
        refine ⟨(diagAvgRot_basic ax b f).1.trans hf0, fun p =>
          ⟨(diagAvgRot_basic ax b f).2.2.1 (fun q => (hfb q).1) p, ?_⟩⟩
        by_cases hp0 : p = 0
        · subst hp0; rw [(diagAvgRot_basic ax b f).1, hf0]; exact hc₁
        · exact (diagAvgRot_basic ax b f).2.2.2.1 c₁ (fun q _ => (hfb q).2) p hp0
      have hcn_p : ∀ (f : (Fin n → Fin 4) → ℝ),
          f 0 = 0 → (∀ p, 0 ≤ f p ∧ f p ≤ c₁) →
          diagCnotPullback a b f 0 = 0 ∧
          (∀ p, 0 ≤ diagCnotPullback a b f p ∧ diagCnotPullback a b f p ≤ c₁) := by
        intro f hf0 hfb
        refine ⟨(diagCnotPullback_basic a b hne f).1.trans hf0, fun p =>
          ⟨(diagCnotPullback_basic a b hne f).2.2.1 (fun q => (hfb q).1) p, ?_⟩⟩
        by_cases hp0 : p = 0
        · subst hp0; rw [(diagCnotPullback_basic a b hne f).1, hf0]; exact hc₁
        · exact (diagCnotPullback_basic a b hne f).2.2.2.1 c₁ (fun q _ => (hfb q).2) p hp0
      rw [pauliDiffBlockAdj_eq]; fin_cases s
      · rcases hder_c .Z with ⟨h0, hb⟩
        rcases havg_p .X _ h0 hb with ⟨h0', hb'⟩
        rcases havg_p .Z _ h0' hb' with ⟨h0'', hb''⟩
        exact hcn_p _ h0'' hb''
      · simp only [havg]
        rcases hder_c .X with ⟨h0, hb⟩
        rcases havg_p .Z _ h0 hb with ⟨h0', hb'⟩
        exact hcn_p _ h0' hb'
      · simp only [havg]
        rcases hder_c .Z with ⟨h0, hb⟩
        exact hcn_p _ h0 hb
    have hstepA : ∀ (r : ℕ) (hr : r ≤ n) (f : (Fin n → Fin 4) → ℝ),
        (if k.1 < r then f = fun p => if p = 0 then c₀ else c₁
         else f 0 = 0 ∧ ∀ p, 0 ≤ f p ∧ f p ≤ c₁) →
        let u := heaDiffLayerAdjAux n hn k s r hr f
        u 0 = 0 ∧ (∀ p, 0 ≤ u p ∧ u p ≤ c₁) := by
      intro r; induction r with
      | zero => intro _ f hf; simpa [heaDiffLayerAdjAux_zero] using hf
      | succ r ih =>
        intro hr f hf
        rw [heaDiffLayerAdjAux_succ]
        by_cases hkr : (⟨r, by omega⟩ : Fin n) = k
        · have hrv : r = k.1 := by have := congrArg Fin.val hkr; dsimp at this; exact this
          have hlt : k.1 < r + 1 := by omega
          have hlt' : ¬k.1 < r := by omega
          simp only [hlt, ↓reduceIte] at hf
          rw [hf]
          refine ih (by omega) _ ?_
          simp only [hlt', hkr, ↓reduceIte]
          exact hdblkA_const _ _ (nextIdx_ne hn _)
        · by_cases hlt : k.1 < r
          · have hlt1 : k.1 < r + 1 := by omega
            simp only [hlt1, ↓reduceIte] at hf
            rw [hf]
            refine ih (by omega) _ ?_
            simp only [hlt, hkr, ↓reduceIte]
            exact hblkA_const _ _ (nextIdx_ne hn _)
          · have hlt1 : ¬k.1 < r + 1 := by
              have : r ≠ k.1 := fun h => hkr (Fin.ext h); omega
            simp only [hlt1, ↓reduceIte] at hf
            refine ih (by omega) _ ?_
            simp only [hlt, hkr, ↓reduceIte]
            exact hblkA_pres _ _ (nextIdx_ne hn _) f hf.1 hf.2
    dsimp only
    rw [heaDiffLayerAdj_eq]
    exact hstepA n le_rfl (fun p => if p = 0 then c₀ else c₁) (by simp [k.2])
  refine ⟨fun u v => by rw [heaDiffLayerOp_eq, heaDiffLayerAdj_eq]; exact hadj_step n le_rfl u v,
    fun u v => by rw [heaDiffLayerOp_eq, heaDiffLayerOp_eq, heaDiffLayerOp_eq]
                  exact hadd_step n le_rfl u v,
    fun u => by rw [heaDiffLayerOp_eq]; exact hl2_step n le_rfl u,
    fun u hu => by rw [heaDiffLayerOp_eq]; exact hnn_step n le_rfl u hu, ?_, hadj_const⟩
  intro c₀ c₁ hc₁
  have h := hconst_step n le_rfl c₀ c₁ hc₁
  simpa [heaDiffLayerOp_eq, k.2] using h

private theorem pauliLayerLT_add (n : ℕ) (hn : 2 ≤ n) (u v : (Fin n → Fin 4) → ℝ) :
    pauliLayerLT n hn (u + v) = pauliLayerLT n hn u + pauliLayerLT n hn v := by
  have havg : ∀ (ax : RotAxis) (q : Fin n) (a b : (Fin n → Fin 4) → ℝ),
      diagAvgRot ax q (a + b) = diagAvgRot ax q a + diagAvgRot ax q b := by
    intro ax q a b; funext p; simp only [diagAvgRot_apply, Pi.add_apply]; split_ifs <;> ring
  have hcn : ∀ (a b : Fin n) (x y : (Fin n → Fin 4) → ℝ),
      diagCnotPullback a b (x + y) = diagCnotPullback a b x + diagCnotPullback a b y := by
    intro a b x y; funext p; simp only [diagCnotPullback_apply, Pi.add_apply]
  have hstep : ∀ (r : ℕ) (hr : r ≤ n),
      pauliLayerAux n hn r hr (u + v) = pauliLayerAux n hn r hr u + pauliLayerAux n hn r hr v := by
    intro r; induction r with
    | zero => intro _; rw [pauliLayerAux_zero, pauliLayerAux_zero, pauliLayerAux_zero]
    | succ r ih =>
      intro hr; rw [pauliLayerAux_succ, pauliLayerAux_succ, pauliLayerAux_succ, ih (by omega),
        pauliBlock_eq, pauliBlock_eq, pauliBlock_eq, hcn, havg, havg, havg]
  rw [pauliLayerLT_eq, pauliLayerLT_eq, pauliLayerLT_eq]
  exact hstep n le_rfl

private theorem pauliLayerLT_iter_add (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (u v : (Fin n → Fin 4) → ℝ) :
    (pauliLayerLT n hn)^[d] (u + v) = (pauliLayerLT n hn)^[d] u + (pauliLayerLT n hn)^[d] v := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, pauliLayerLT_add]

private theorem pauliLayerLT_const (n : ℕ) (hn : 2 ≤ n) (c₀ c₁ : ℝ) (d : ℕ) :
    (pauliLayerLT n hn)^[d] (fun p => if p = 0 then c₀ else c₁) =
      fun p => if p = 0 then c₀ else c₁ := by
  have h1 : pauliLayerLT n hn (fun p => if p = 0 then c₀ else c₁) =
      fun p => if p = 0 then c₀ else c₁ := by
    have hstep : ∀ (r : ℕ) (hr : r ≤ n),
        pauliLayerAux n hn r hr (fun p => if p = 0 then c₀ else c₁) =
          fun p => if p = 0 then c₀ else c₁ := by
      intro r; induction r with
      | zero => intro _; rw [pauliLayerAux_zero]
      | succ r ih =>
        intro hr; rw [pauliLayerAux_succ, ih (by omega), pauliBlock_eq]
        funext p
        exact (diagAvgRot_basic _ _ _).2.2.2.2 c₀ c₁
          ((diagAvgRot_basic _ _ _).2.2.2.2 c₀ c₁
            ((diagAvgRot_basic _ _ _).2.2.2.2 c₀ c₁
              ((diagCnotPullback_basic _ _ (nextIdx_ne hn _) _).2.2.2.2 c₀ c₁ fun _ => rfl))) p
    rw [pauliLayerLT_eq]; exact hstep n le_rfl
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, h1]

private theorem pauliLayerLT_iter_basic (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (w : (Fin n → Fin 4) → ℝ) :
    (∑ p : Fin n → Fin 4, ((pauliLayerLT n hn)^[d] w p) ^ 2) ≤ ∑ p : Fin n → Fin 4, (w p) ^ 2 ∧
    ((pauliLayerLT n hn)^[d] w) 0 = w 0 ∧
    (∑ p : Fin n → Fin 4, (pauliLayerLT n hn)^[d] w p) = ∑ p : Fin n → Fin 4, w p ∧
    ((∀ p, 0 ≤ w p) → ∀ p, 0 ≤ (pauliLayerLT n hn)^[d] w p) ∧
    (∀ c : ℝ, (∀ p, p ≠ 0 → w p ≤ c) → ∀ p, p ≠ 0 → (pauliLayerLT n hn)^[d] w p ≤ c) := by
  have h1_nn : ∀ u, (∀ p, 0 ≤ u p) → ∀ p, 0 ≤ pauliLayerLT n hn u p := by
    intro u hu
    have hs : ∀ (r : ℕ) (hr : r ≤ n), ∀ p, 0 ≤ pauliLayerAux n hn r hr u p := by
      intro r; induction r with
      | zero => intro _; rw [pauliLayerAux_zero]; exact hu
      | succ r ih =>
        intro hr; rw [pauliLayerAux_succ, pauliBlock_eq]
        exact (diagAvgRot_basic _ _ _).2.2.1 ((diagAvgRot_basic _ _ _).2.2.1
          ((diagAvgRot_basic _ _ _).2.2.1
            ((diagCnotPullback_basic _ _ (nextIdx_ne hn _) _).2.2.1 (ih (by omega)))))
    rw [pauliLayerLT_eq]; exact hs n le_rfl
  have h1_le : ∀ c u, (∀ p, p ≠ 0 → u p ≤ c) → ∀ p, p ≠ 0 → pauliLayerLT n hn u p ≤ c := by
    intro c u hle
    have hs : ∀ (r : ℕ) (hr : r ≤ n), ∀ p, p ≠ 0 → pauliLayerAux n hn r hr u p ≤ c := by
      intro r; induction r with
      | zero => intro _; rw [pauliLayerAux_zero]; exact hle
      | succ r ih =>
        intro hr; rw [pauliLayerAux_succ, pauliBlock_eq]
        exact (diagAvgRot_basic _ _ _).2.2.2.1 c ((diagAvgRot_basic _ _ _).2.2.2.1 c
          ((diagAvgRot_basic _ _ _).2.2.2.1 c
            ((diagCnotPullback_basic _ _ (nextIdx_ne hn _) _).2.2.2.1 c (ih (by omega)))))
    rw [pauliLayerLT_eq]; exact hs n le_rfl
  induction d with
  | zero => exact ⟨le_rfl, rfl, rfl, fun h => h, fun _ h => h⟩
  | succ d ih =>
    rcases ih with ⟨hl2, h0, hs, hnn, hle⟩
    rw [Function.iterate_succ_apply']
    rcases pauliLayerLT_basic n hn ((pauliLayerLT n hn)^[d] w) with ⟨hl2', h0', hs'⟩
    exact ⟨hl2'.trans hl2, h0'.trans h0, hs'.trans hs, fun hw => h1_nn _ (hnn hw),
      fun c hc => h1_le c _ (hle c hc)⟩


private theorem pauliDot_abs_le_sqrt_mul {n : ℕ} (a b : (Fin n → Fin 4) → ℝ) :
    |pauliDot a b| ≤ Real.sqrt (∑ p, (a p) ^ 2) * Real.sqrt (∑ p, (b p) ^ 2) := by
  have hcs : (pauliDot a b) ^ 2 ≤ (∑ p, (a p) ^ 2) * (∑ p, (b p) ^ 2) := by
    rw [pauliDot_eq]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have ha : 0 ≤ ∑ p, (a p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ p, (b p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul ha]
  exact Real.sqrt_le_sqrt hcs

private theorem sum_sq_le_sq_sum_nonneg {n : ℕ} (f : (Fin n → Fin 4) → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    (∑ p : Fin n → Fin 4, (f p) ^ 2) ≤ (∑ p : Fin n → Fin 4, f p) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun q _ => hf q) (Finset.mem_univ p)) (hf p)

/-- **Theorem 5 (Part A — Exponential convergence to the exact Haar 2-design limit,
`main.tex:506-515`)**:
for every `n ≥ 2`, there exists `0 ≤ r < 1` (the exact Appendix F.1 spectral contraction factor)
such that for every Hermitian `H`, every density matrix `ρ`, every `L ≥ 1`, and every layer
parameter `j = heaLayerParam n L l k s`, the gradient variance satisfies
`|Var(∂_j ⟨H⟩) - heaHaarLimit n ρ H| ≤ Re Tr(H²) · (r ^ (l - 1) + r ^ (L - 1 - l))`. -/
theorem hea_variance_exponential_convergence (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ (L : ℕ) (l : Fin L) (k : Fin n) (s : Fin 3)
        {ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ},
        IsDensityMatrix ρ → H.IsHermitian →
        |uniformVariance (heaParamCount n L)
            (fun θ => partialDeriv
              (fun φ => realCostExpectation ρ H
                ((hardwareEfficientPQC n hn L).unitary φ : Matrix _ _ ℂ))
              (heaLayerParam n L l k s) θ) - heaHaarLimit n ρ H| ≤
          (H * H).trace.re * (r ^ (l.1 - 1) + r ^ (L - 1 - l.1)) := by
  rcases pauliLayer_iter_orth_contraction n hn with ⟨r, hr0, hr1, hiter_z, _, hadj_iter⟩
  refine ⟨r, hr0, hr1, fun L l k s ρ H hρ hH => ?_⟩
  rw [hea_variance_peeled n hn L l k s ρ hH]
  set w₀ := heaFinalDiagAux n n le_rfl fun p => (pauliCoord H p).re ^ 2
  set μ := fun p : Fin n → Fin 4 => (pauliExpect ρ p) ^ 2
  set L₁ := l.1
  set L₂ := L - 1 - l.1
  rcases heaFinalDiag_props n (fun p => (pauliCoord H p).re ^ 2) with ⟨hw0_z, hw0_0, hw0_sum,
    hw0_nn⟩
  have hw0_pos : ∀ p, 0 ≤ w₀ p := hw0_nn fun p => sq_nonneg _
  rcases sum_pauliCoord_re_sq_eq hH with ⟨hHsq, hH0⟩
  rcases densityMatrix_trace_sq_bounds hρ with ⟨hpe0, hρ1, hρ2⟩
  rcases hea_dim_facts n hn with ⟨h2pos, _, h4sub, _, hcard_ne0⟩
  have hH_nn : 0 ≤ (H * H).trace.re := by
    have : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := by
      rw [← hHsq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [inv_pos.mpr h2pos]
  -- Decompose `w₀ = w_E1 + w_orth` and `μ = μ_E1 + μ_orth`!
  let cH : ℝ := ((∑ p, w₀ p) - w₀ 0) / ((4 : ℝ) ^ n - 1)
  let cρ : ℝ := ((∑ p, μ p) - μ 0) / ((4 : ℝ) ^ n - 1)
  let w_E1 : (Fin n → Fin 4) → ℝ := fun p => if p = 0 then w₀ 0 else cH
  let w_orth : (Fin n → Fin 4) → ℝ := fun p => w₀ p - w_E1 p
  let μ_E1 : (Fin n → Fin 4) → ℝ := fun p => if p = 0 then μ 0 else cρ
  let μ_orth : (Fin n → Fin 4) → ℝ := fun p => μ p - μ_E1 p
  have hw0_eq : w₀ = w_E1 + w_orth := by funext p; simp [w_orth]
  have hμ_eq : μ = μ_E1 + μ_orth := by funext p; simp [μ_orth]
  have hsum_cH : (∑ p : Fin n → Fin 4, w_E1 p) = ∑ p, w₀ p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have hrest : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), w_E1 p) =
        ((4 : ℝ) ^ n - 1) * cH := by
      have : ∀ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), w_E1 p = cH := fun p hp => by
        simp [w_E1, (Finset.mem_erase.mp hp).1]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard_ne0]
    rw [hrest]; simp only [w_E1, ↓reduceIte, cH]; field_simp [h4sub.ne']; ring
  have hsum_cρ : (∑ p : Fin n → Fin 4, μ_E1 p) = ∑ p, μ p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have hrest : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ_E1 p) =
        ((4 : ℝ) ^ n - 1) * cρ := by
      have : ∀ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ_E1 p = cρ := fun p hp => by
        simp [μ_E1, (Finset.mem_erase.mp hp).1]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard_ne0]
    rw [hrest]; simp only [μ_E1, ↓reduceIte, cρ]; field_simp [h4sub.ne']; ring
  have hw_orth_0 : w_orth 0 = 0 := by simp [w_orth, w_E1]
  have hw_orth_sum : (∑ p, w_orth p) = 0 := by
    simp only [w_orth, Finset.sum_sub_distrib, hsum_cH, sub_self]
  have hw_orth_z : IsZInvariant w_orth := by
    rw [isZInvariant_iff]; intro p q hpq
    have h0iff : p = 0 ↔ q = 0 := by
      constructor <;> intro h <;> funext i
      · have hi := hpq i; rw [h] at hi
        generalize q i = a at hi ⊢; fin_cases a <;> simp at hi ⊢
      · have hi := hpq i; rw [h] at hi
        generalize p i = a at hi ⊢; fin_cases a <;> simp at hi ⊢
    have h0eq : w₀ p = w₀ q := (isZInvariant_iff w₀).mp hw0_z p q hpq
    simp only [w_orth, w_E1, h0eq, h0iff]
  have hμ_orth_0 : μ_orth 0 = 0 := by simp [μ_orth, μ_E1]
  have hμ_orth_sum : (∑ p, μ_orth p) = 0 := by
    simp only [μ_orth, Finset.sum_sub_distrib, hsum_cρ, sub_self]
  -- Orthogonality gives `‖w_orth‖₂² ≤ ‖w₀‖₂²` and `‖μ_orth‖₂² ≤ ‖μ‖₂²`!
  have hw_orth_norm : (∑ p, (w_orth p) ^ 2) ≤ (∑ p, (w₀ p) ^ 2) := by
    have hdot0 : (∑ p, w_E1 p * w_orth p) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hw_orth_0, mul_zero, zero_add]
      have h1 : ∀ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), w_E1 p * w_orth p = cH * w_orth p :=
        fun p hp => by simp [w_E1, (Finset.mem_erase.mp hp).1]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have h2 : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), w_orth p) = 0 := by
        have := Finset.add_sum_erase Finset.univ w_orth (Finset.mem_univ 0)
        linarith [hw_orth_0, hw_orth_sum]
      rw [h2, mul_zero]
    have hpyth : (∑ p, (w₀ p) ^ 2) = (∑ p, (w_E1 p) ^ 2) + (∑ p, (w_orth p) ^ 2) := by
      have : (∑ p, (w₀ p) ^ 2) - ((∑ p, (w_E1 p) ^ 2) + (∑ p, (w_orth p) ^ 2)) =
          2 * ∑ p, w_E1 p * w_orth p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by
          have : w₀ p = w_E1 p + w_orth p := by simp [w_orth]
          rw [this]; ring
      rw [hdot0, mul_zero] at this; linarith
    linarith [Finset.sum_nonneg (s := Finset.univ) fun p _ => sq_nonneg (w_E1 p)]
  have hμ_orth_norm : (∑ p, (μ_orth p) ^ 2) ≤ (∑ p, (μ p) ^ 2) := by
    have hdot0 : (∑ p, μ_E1 p * μ_orth p) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hμ_orth_0, mul_zero, zero_add]
      have h1 : ∀ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ_E1 p * μ_orth p = cρ * μ_orth p :=
        fun p hp => by simp [μ_E1, (Finset.mem_erase.mp hp).1]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have h2 : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ_orth p) = 0 := by
        have := Finset.add_sum_erase Finset.univ μ_orth (Finset.mem_univ 0)
        linarith [hμ_orth_0, hμ_orth_sum]
      rw [h2, mul_zero]
    have hpyth : (∑ p, (μ p) ^ 2) = (∑ p, (μ_E1 p) ^ 2) + (∑ p, (μ_orth p) ^ 2) := by
      have : (∑ p, (μ p) ^ 2) - ((∑ p, (μ_E1 p) ^ 2) + (∑ p, (μ_orth p) ^ 2)) =
          2 * ∑ p, μ_E1 p * μ_orth p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by
          have : μ p = μ_E1 p + μ_orth p := by simp [μ_orth]
          rw [this]; ring
      rw [hdot0, mul_zero] at this; linarith
    linarith [Finset.sum_nonneg (s := Finset.univ) fun p _ => sq_nonneg (μ_E1 p)]
  have hcH_nn : 0 ≤ cH := by
    refine div_nonneg ?_ h4sub.le
    linarith [Finset.single_le_sum (fun p _ => hw0_pos p) (Finset.mem_univ 0)]
  rcases heaDiffLayerOp_props n hn k s with ⟨hdiff_adj, hdiff_add, hdiff_l2, _, hdiff_const, _⟩
  rcases hdiff_const (w₀ 0) cH hcH_nn with ⟨hd0, hdb, hdsum⟩
  -- Split the inner product into main term + L₁-error + L₂-error!
  let T_main := (pauliLayerLT n hn)^[L₁] (heaDiffLayerOp n hn k s w_E1)
  let T_err2 := (pauliLayerLT n hn)^[L₁] (heaDiffLayerOp n hn k s ((pauliLayerLT n hn)^[L₂] w_orth))
  have hsplit1 : (pauliLayerLT n hn)^[L₁] (heaDiffLayerOp n hn k s ((pauliLayerLT n hn)^[L₂] w₀)) =
      T_main + T_err2 := by
    conv_lhs => rw [hw0_eq]
    rw [pauliLayerLT_iter_add, pauliLayerLT_const, hdiff_add, pauliLayerLT_iter_add]
  have hdot_add_left : ∀ a b c : (Fin n → Fin 4) → ℝ,
      pauliDot (a + b) c = pauliDot a c + pauliDot b c := fun a b c => by
    simp only [pauliDot_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hdot_add_right : ∀ a b c : (Fin n → Fin 4) → ℝ,
      pauliDot a (b + c) = pauliDot a b + pauliDot a c := fun a b c => by
    simp only [pauliDot_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hadj_iter_dot : ∀ (d : ℕ) (a b : (Fin n → Fin 4) → ℝ),
      pauliDot ((pauliLayerLT n hn)^[d] a) b = pauliDot a ((pauliLayerAdj n hn)^[d] b) := by
    intro d; induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro a b
      rw [Function.iterate_succ_apply', pauliLayerLT_adjoint, ih, Function.iterate_succ_apply]
  have hmain_eq : pauliDot T_main μ_E1 = heaHaarLimit n ρ H := by
    rcases pauliLayerLT_iter_basic n hn L₁ (heaDiffLayerOp n hn k s w_E1) with
      ⟨_, hTm0, hTmsum, _, _⟩
    have h0 : T_main 0 = 0 := hTm0.trans hd0
    have hsum : (∑ p, T_main p) = ((4 : ℝ) ^ n / 2) * cH := hTmsum.trans hdsum
    have hdot_val : pauliDot T_main μ_E1 = cρ * ∑ p, T_main p := by
      rw [pauliDot_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0, zero_mul, zero_add]
      have h1 : ∀ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), T_main p * μ_E1 p = cρ * T_main p :=
        fun p hp => by simp [μ_E1, (Finset.mem_erase.mp hp).1]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have h2 : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), T_main p) = ∑ p, T_main p := by
        have := Finset.add_sum_erase Finset.univ T_main (Finset.mem_univ 0); linarith [h0]
      rw [h2]
    rw [hdot_val, hsum]
    have hsum_μ : (∑ p, μ p) = (2 : ℝ) ^ n * (ρ * ρ).trace.re := sum_pauliExpect_sq_eq hρ.1.1
    have hμ0 : μ 0 = 1 := by simp [μ, hpe0]
    have hsum_w0 : (∑ p, w₀ p) = ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := hw0_sum.trans hHsq
    have hw0_val : w₀ 0 = (((2 : ℝ) ^ n)⁻¹ * H.trace.re) ^ 2 := by
      dsimp only [w₀]; rw [hw0_0, hH0]
    have h2sq : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [cρ, cH, hsum_μ, hμ0, hsum_w0, hw0_val, heaHaarLimit]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := h2pos.ne'
    have h4ne : (4 : ℝ) ^ n - 1 ≠ 0 := h4sub.ne'
    rw [← h2sq]
    field_simp [h2ne, h4ne]
  have hnorm_w0 : Real.sqrt (∑ p, (w₀ p) ^ 2) ≤ ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := by
    have h1 := sum_sq_le_sq_sum_nonneg w₀ hw0_pos
    rw [hw0_sum, hHsq] at h1
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr h2pos.le) hH_nn))
  have hnorm_μ : Real.sqrt (∑ p, (μ p) ^ 2) ≤ (2 : ℝ) ^ n := by
    have h1 := sum_sq_le_sq_sum_nonneg μ (fun p => sq_nonneg _)
    rw [sum_pauliExpect_sq_eq hρ.1.1] at h1
    have h2 : ((2 : ℝ) ^ n * (ρ * ρ).trace.re) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
      have hnn : 0 ≤ (2 : ℝ) ^ n * (ρ * ρ).trace.re := by linarith
      have hle : (2 : ℝ) ^ n * (ρ * ρ).trace.re ≤ (2 : ℝ) ^ n := by nlinarith [hρ2, h2pos]
      nlinarith
    exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq h2pos.le)
  -- Error 2 bound: `|pauliDot T_err2 μ| ≤ Tr(H²) * r ^ L₂`!
  have herr2 : |pauliDot T_err2 μ| ≤ (H * H).trace.re * r ^ L₂ := by
    have hl2_err2 : (∑ p, (T_err2 p) ^ 2) ≤ (r ^ L₂) ^ 2 * ∑ p, (w₀ p) ^ 2 := by
      calc (∑ p, (T_err2 p) ^ 2)
          ≤ ∑ p, (heaDiffLayerOp n hn k s ((pauliLayerLT n hn)^[L₂] w_orth) p) ^ 2 :=
            (pauliLayerLT_iter_basic n hn L₁ _).1
        _ ≤ ∑ p, ((pauliLayerLT n hn)^[L₂] w_orth p) ^ 2 := hdiff_l2 _
        _ ≤ (r ^ L₂) ^ 2 * ∑ p, (w_orth p) ^ 2 := hiter_z L₂ w_orth hw_orth_z hw_orth_0 hw_orth_sum
        _ ≤ (r ^ L₂) ^ 2 * ∑ p, (w₀ p) ^ 2 :=
            mul_le_mul_of_nonneg_left hw_orth_norm (sq_nonneg _)
    have hsq_err2 : Real.sqrt (∑ p, (T_err2 p) ^ 2) ≤
      r ^ L₂ * (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) := by
      calc Real.sqrt (∑ p, (T_err2 p) ^ 2)
          ≤ Real.sqrt ((r ^ L₂) ^ 2 * ∑ p, (w₀ p) ^ 2) := Real.sqrt_le_sqrt hl2_err2
        _ = r ^ L₂ * Real.sqrt (∑ p, (w₀ p) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hr0 _)]
        _ ≤ r ^ L₂ * (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) :=
            mul_le_mul_of_nonneg_left hnorm_w0 (pow_nonneg hr0 _)
    calc |pauliDot T_err2 μ|
        ≤ Real.sqrt (∑ p, (T_err2 p) ^ 2) * Real.sqrt (∑ p, (μ p) ^ 2) :=
          pauliDot_abs_le_sqrt_mul _ _
      _ ≤ (r ^ L₂ * (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re)) * (2 : ℝ) ^ n :=
          mul_le_mul hsq_err2 hnorm_μ (Real.sqrt_nonneg _) (by positivity)
      _ = (H * H).trace.re * r ^ L₂ := by
          have h2ne : (2 : ℝ) ^ n ≠ 0 := h2pos.ne'; field_simp [h2ne]
  -- Error 1 bound: `|pauliDot T_main μ_orth| ≤ Tr(H²) * r ^ (L₁ - 1)`!
  have herr1 : |pauliDot T_main μ_orth| ≤ (H * H).trace.re * r ^ (L₁ - 1) := by
    rw [hadj_iter_dot]
    have hnorm_dw : Real.sqrt (∑ p, (heaDiffLayerOp n hn k s w_E1 p) ^ 2) ≤
        ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := by
      have h1 : (∑ p, (heaDiffLayerOp n hn k s w_E1 p) ^ 2) ≤
          (∑ p, heaDiffLayerOp n hn k s w_E1 p) ^ 2 :=
        sum_sq_le_sq_sum_nonneg _ (fun p => (hdb p).1)
      rw [hdsum] at h1
      have h2 : ((4 : ℝ) ^ n / 2) * cH ≤ ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := by
        have h4 : (4 : ℝ) ^ n / (2 * ((4 : ℝ) ^ n - 1)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have hnum : (∑ p, w₀ p) - w₀ 0 ≤ ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := by
          rw [hw0_sum, hHsq]; linarith [hw0_pos 0]
        calc ((4 : ℝ) ^ n / 2) * cH
            = ((4 : ℝ) ^ n / (2 * ((4 : ℝ) ^ n - 1))) * ((∑ p, w₀ p) - w₀ 0) := by
              simp only [cH]; field_simp [h4sub.ne']
          _ ≤ 1 * (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) :=
              mul_le_mul h4 hnum
                (by linarith [Finset.single_le_sum (fun p _ => hw0_pos p) (Finset.mem_univ 0)])
                (by norm_num)
          _ = ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := one_mul _
      have h3 : (((4 : ℝ) ^ n / 2) * cH) ^ 2 ≤ (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) ^ 2 := by
        have hnn : 0 ≤ ((4 : ℝ) ^ n / 2) * cH := by positivity
        exact pow_le_pow_left₀ hnn h2 2
      exact (Real.sqrt_le_sqrt (h1.trans h3)).trans_eq
        (Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr h2pos.le) hH_nn))
    have hnorm_adj : Real.sqrt (∑ p, ((pauliLayerAdj n hn)^[L₁] μ_orth p) ^ 2) ≤
        r ^ (L₁ - 1) * (2 : ℝ) ^ n := by
      have hl2 : (∑ p, ((pauliLayerAdj n hn)^[L₁] μ_orth p) ^ 2) ≤
          (r ^ (L₁ - 1)) ^ 2 * ∑ p, (μ p) ^ 2 :=
        (hadj_iter L₁ μ_orth hμ_orth_0 hμ_orth_sum).trans
          (mul_le_mul_of_nonneg_left hμ_orth_norm (sq_nonneg _))
      calc Real.sqrt (∑ p, ((pauliLayerAdj n hn)^[L₁] μ_orth p) ^ 2)
          ≤ Real.sqrt ((r ^ (L₁ - 1)) ^ 2 * ∑ p, (μ p) ^ 2) := Real.sqrt_le_sqrt hl2
        _ = r ^ (L₁ - 1) * Real.sqrt (∑ p, (μ p) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hr0 _)]
        _ ≤ r ^ (L₁ - 1) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hnorm_μ (pow_nonneg hr0 _)
    calc |pauliDot (heaDiffLayerOp n hn k s w_E1) ((pauliLayerAdj n hn)^[L₁] μ_orth)|
        ≤ Real.sqrt (∑ p, (heaDiffLayerOp n hn k s w_E1 p) ^ 2) *
            Real.sqrt (∑ p, ((pauliLayerAdj n hn)^[L₁] μ_orth p) ^ 2) :=
          pauliDot_abs_le_sqrt_mul _ _
      _ ≤ (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) * (r ^ (L₁ - 1) * (2 : ℝ) ^ n) :=
          mul_le_mul hnorm_dw hnorm_adj (Real.sqrt_nonneg _) (by positivity)
      _ = (H * H).trace.re * r ^ (L₁ - 1) := by
          have h2ne : (2 : ℝ) ^ n ≠ 0 := h2pos.ne'; field_simp [h2ne]
  rw [hsplit1, hdot_add_left]
  conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [hμ_eq]
  rw [hdot_add_right, hmain_eq]
  have hsub : heaHaarLimit n ρ H + pauliDot T_main μ_orth + pauliDot T_err2 μ -
      heaHaarLimit n ρ H = pauliDot T_main μ_orth + pauliDot T_err2 μ := by ring
  rw [hsub]
  calc |pauliDot T_main μ_orth + pauliDot T_err2 μ|
      ≤ |pauliDot T_main μ_orth| + |pauliDot T_err2 μ| := abs_add_le _ _
    _ ≤ (H * H).trace.re * r ^ (L₁ - 1) + (H * H).trace.re * r ^ L₂ := add_le_add herr1 herr2
    _ = (H * H).trace.re * (r ^ (L₁ - 1) + r ^ L₂) := by ring

/-- **Theorem 5 (Part B — Uniform exponential barren plateau bound for every layer parameter,
`main.tex:513-515`)**:
even when a parameter lies near the start or end of the circuit (`L₁` or `L₂` small),
`max (l - 1) (L - 1 - l)` grows linearly with `L`, so every layer parameter's gradient variance
satisfies
`0 ≤ Var(∂_j ⟨H⟩) ≤ Re Tr(H²) / (2ⁿ (2ⁿ + 1)) + Re Tr(H²) · r ^ (max (l - 1) (L - 1 - l))`. -/
theorem hea_variance_uniform_barren_plateau (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ (L : ℕ) (l : Fin L) (k : Fin n) (s : Fin 3)
        {ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ},
        IsDensityMatrix ρ → H.IsHermitian →
        0 ≤ uniformVariance (heaParamCount n L)
            (fun θ => partialDeriv
              (fun φ => realCostExpectation ρ H
                ((hardwareEfficientPQC n hn L).unitary φ : Matrix _ _ ℂ))
              (heaLayerParam n L l k s) θ) ∧
        uniformVariance (heaParamCount n L)
            (fun θ => partialDeriv
              (fun φ => realCostExpectation ρ H
                ((hardwareEfficientPQC n hn L).unitary φ : Matrix _ _ ℂ))
              (heaLayerParam n L l k s) θ) ≤
          (H * H).trace.re / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) +
            (H * H).trace.re * r ^ (max (l.1 - 1) (L - 1 - l.1)) := by
  rcases pauliLayer_iter_orth_contraction n hn with ⟨r, hr0, hr1, hiter_z, _, hadj_iter⟩
  refine ⟨r, hr0, hr1, fun L l k s ρ H hρ hH => ?_⟩
  rw [hea_variance_peeled n hn L l k s ρ hH]
  set w₀ := heaFinalDiagAux n n le_rfl fun p => (pauliCoord H p).re ^ 2
  set μ := fun p : Fin n → Fin 4 => (pauliExpect ρ p) ^ 2
  set L₁ := l.1
  set L₂ := L - 1 - l.1
  rcases heaFinalDiag_props n (fun p => (pauliCoord H p).re ^ 2) with ⟨hw0_z, hw0_0, hw0_sum,
    hw0_nn⟩
  have hw0_pos : ∀ p, 0 ≤ w₀ p := hw0_nn fun p => sq_nonneg _
  rcases sum_pauliCoord_re_sq_eq hH with ⟨hHsq, _⟩
  rcases densityMatrix_trace_sq_bounds hρ with ⟨hpe0, hρ1, hρ2⟩
  rcases heaDiffLayerOp_props n hn k s with ⟨hdiff_adj, hdiff_add, hdiff_l2, hdiff_nn, hdiff_const,
    hadj_const⟩
  rcases hea_dim_facts n hn with ⟨h2pos, _, h4sub, h2sq, hcard_ne0⟩
  have hH_nn : 0 ≤ (H * H).trace.re := by
    have : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := by
      rw [← hHsq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [inv_pos.mpr h2pos]
  -- Nonnegativity follows directly from positivity preservation!
  have hvar_nn : 0 ≤ pauliDot
      ((pauliLayerLT n hn)^[L₁] (heaDiffLayerOp n hn k s ((pauliLayerLT n hn)^[L₂] w₀))) μ := by
    rw [pauliDot_eq]
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (sq_nonneg _)
    exact (pauliLayerLT_iter_basic n hn L₁ _).2.2.2.1
      (hdiff_nn _ ((pauliLayerLT_iter_basic n hn L₂ w₀).2.2.2.1 hw0_pos)) p
  refine ⟨hvar_nn, ?_⟩
  have hnorm_w0 : Real.sqrt (∑ p, (w₀ p) ^ 2) ≤ ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := by
    have h1 := sum_sq_le_sq_sum_nonneg w₀ hw0_pos
    rw [hw0_sum, hHsq] at h1
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr h2pos.le) hH_nn))
  have hnorm_μ : Real.sqrt (∑ p, (μ p) ^ 2) ≤ (2 : ℝ) ^ n := by
    have h1 := sum_sq_le_sq_sum_nonneg μ (fun p => sq_nonneg _)
    rw [sum_pauliExpect_sq_eq hρ.1.1] at h1
    have h2 : ((2 : ℝ) ^ n * (ρ * ρ).trace.re) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
      have hnn : 0 ≤ (2 : ℝ) ^ n * (ρ * ρ).trace.re := by linarith
      have hle : (2 : ℝ) ^ n * (ρ * ρ).trace.re ≤ (2 : ℝ) ^ n := by nlinarith [hρ2, h2pos]
      nlinarith
    exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq h2pos.le)
  have hsum_μ_ne0 : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ p) ≤ (2 : ℝ) ^ n - 1 := by
    have h1 := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ 0)
    have hsum := sum_pauliExpect_sq_eq hρ.1.1
    have hμ0 : μ 0 = 1 := by simp [μ, hpe0]
    nlinarith [hρ2, h2pos]
  by_cases hcase : L₁ - 1 ≤ L₂
  · rw [max_eq_right hcase]
    let cH : ℝ := ((∑ p, w₀ p) - w₀ 0) / ((4 : ℝ) ^ n - 1)
    let w_E1 : (Fin n → Fin 4) → ℝ := fun p => if p = 0 then w₀ 0 else cH
    let w_orth : (Fin n → Fin 4) → ℝ := fun p => w₀ p - w_E1 p
    have hw0_eq : w₀ = w_E1 + w_orth := by funext p; simp [w_orth]
    have hsum_cH : (∑ p : Fin n → Fin 4, w_E1 p) = ∑ p, w₀ p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      have hrest : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), w_E1 p) =
          ((4 : ℝ) ^ n - 1) * cH := by
        have : ∀ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), w_E1 p = cH := fun p hp => by
          simp [w_E1, (Finset.mem_erase.mp hp).1]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard_ne0]
      rw [hrest]; simp only [w_E1, ↓reduceIte, cH]; field_simp [h4sub.ne']; ring
    have hw_orth_0 : w_orth 0 = 0 := by simp [w_orth, w_E1]
    have hw_orth_sum : (∑ p, w_orth p) = 0 := by
      simp only [w_orth, Finset.sum_sub_distrib, hsum_cH, sub_self]
    have hw_orth_z : IsZInvariant w_orth := by
      rw [isZInvariant_iff]; intro p q hpq
      have h0iff : p = 0 ↔ q = 0 := by
        constructor <;> intro h <;> funext i
        · have hi := hpq i; rw [h] at hi
          generalize q i = a at hi ⊢; fin_cases a <;> simp at hi ⊢
        · have hi := hpq i; rw [h] at hi
          generalize p i = a at hi ⊢; fin_cases a <;> simp at hi ⊢
      have h0eq : w₀ p = w₀ q := (isZInvariant_iff w₀).mp hw0_z p q hpq
      simp only [w_orth, w_E1, h0eq, h0iff]
    have hw_orth_norm : (∑ p, (w_orth p) ^ 2) ≤ ∑ p, (w₀ p) ^ 2 := by
      have hdot0 : (∑ p, w_E1 p * w_orth p) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hw_orth_0, mul_zero, zero_add]
        have h1 : ∀ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), w_E1 p * w_orth p = cH * w_orth p :=
          fun p hp => by simp [w_E1, (Finset.mem_erase.mp hp).1]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        have h2 : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), w_orth p) = 0 := by
          have := Finset.add_sum_erase Finset.univ w_orth (Finset.mem_univ 0)
          linarith [hw_orth_0, hw_orth_sum]
        rw [h2, mul_zero]
      have hpyth : (∑ p, (w₀ p) ^ 2) = (∑ p, (w_E1 p) ^ 2) + (∑ p, (w_orth p) ^ 2) := by
        have : (∑ p, (w₀ p) ^ 2) - ((∑ p, (w_E1 p) ^ 2) + (∑ p, (w_orth p) ^ 2)) =
            2 * ∑ p, w_E1 p * w_orth p := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => by
            have : w₀ p = w_E1 p + w_orth p := by simp [w_orth]
            rw [this]; ring
        rw [hdot0, mul_zero] at this; linarith
      linarith [Finset.sum_nonneg (s := Finset.univ) fun p _ => sq_nonneg (w_E1 p)]
    have hcH_nn : 0 ≤ cH := div_nonneg
      (by linarith [Finset.single_le_sum (fun p _ => hw0_pos p) (Finset.mem_univ 0)]) h4sub.le
    rcases hdiff_const (w₀ 0) cH hcH_nn with ⟨hd0, hdb, _⟩
    let T_main := (pauliLayerLT n hn)^[L₁] (heaDiffLayerOp n hn k s w_E1)
    let T_err2 := (pauliLayerLT n hn)^[L₁]
      (heaDiffLayerOp n hn k s ((pauliLayerLT n hn)^[L₂] w_orth))
    have hsplit : (pauliLayerLT n hn)^[L₁] (heaDiffLayerOp n hn k s ((pauliLayerLT n hn)^[L₂] w₀)) =
        T_main + T_err2 := by
      conv_lhs => rw [hw0_eq]
      rw [pauliLayerLT_iter_add, pauliLayerLT_const, hdiff_add, pauliLayerLT_iter_add]
    have hdot_split : pauliDot (T_main + T_err2) μ = pauliDot T_main μ + pauliDot T_err2 μ := by
      simp only [pauliDot_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hsplit, hdot_split]
    have hmain_le : pauliDot T_main μ ≤ (H * H).trace.re / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
      rcases pauliLayerLT_iter_basic n hn L₁ (heaDiffLayerOp n hn k s w_E1) with
        ⟨_, h0, _, _, hle⟩
      have hTm0 : T_main 0 = 0 := h0.trans hd0
      have hTm_le : ∀ p, p ≠ 0 → T_main p ≤ cH := hle cH fun p _ => (hdb p).2
      rw [pauliDot_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hTm0, zero_mul, zero_add]
      calc (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), T_main p * μ p)
          ≤ ∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), cH * μ p :=
            Finset.sum_le_sum fun p hp =>
              mul_le_mul_of_nonneg_right (hTm_le p (Finset.mem_erase.mp hp).1) (sq_nonneg _)
        _ = cH * ∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ p := (Finset.mul_sum _ _ _).symm
        _ ≤ cH * ((2 : ℝ) ^ n - 1) := mul_le_mul_of_nonneg_left hsum_μ_ne0 hcH_nn
        _ ≤ (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re / ((4 : ℝ) ^ n - 1)) * ((2 : ℝ) ^ n - 1) := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ h4sub.le)
              (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ n by exact one_le_pow₀ (by norm_num)])
            rw [hw0_sum, hHsq]; linarith [hw0_pos 0]
        _ = (H * H).trace.re / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
            have h2ne : (2 : ℝ) ^ n ≠ 0 := h2pos.ne'
            have h2p1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
            have h2m1 : (2 : ℝ) ^ n - 1 ≠ 0 := by
              have : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
                calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                  _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
              linarith
            have hfac : (4 : ℝ) ^ n - 1 = ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1) := by
              rw [← h2sq]; ring
            rw [hfac]; field_simp [h2ne, h2p1, h2m1]
    have herr2_le : pauliDot T_err2 μ ≤ (H * H).trace.re * r ^ L₂ := by
      have hl2_err2 : (∑ p, (T_err2 p) ^ 2) ≤ (r ^ L₂) ^ 2 * ∑ p, (w₀ p) ^ 2 := by
        calc (∑ p, (T_err2 p) ^ 2)
            ≤ ∑ p, (heaDiffLayerOp n hn k s ((pauliLayerLT n hn)^[L₂] w_orth) p) ^ 2 :=
              (pauliLayerLT_iter_basic n hn L₁ _).1
          _ ≤ ∑ p, ((pauliLayerLT n hn)^[L₂] w_orth p) ^ 2 := hdiff_l2 _
          _ ≤ (r ^ L₂) ^ 2 * ∑ p, (w_orth p) ^ 2 :=
            hiter_z L₂ w_orth hw_orth_z hw_orth_0 hw_orth_sum
          _ ≤ (r ^ L₂) ^ 2 * ∑ p, (w₀ p) ^ 2 :=
              mul_le_mul_of_nonneg_left hw_orth_norm (sq_nonneg _)
      have hsq_err2 : Real.sqrt (∑ p, (T_err2 p) ^ 2) ≤
        r ^ L₂ * (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) := by
        calc Real.sqrt (∑ p, (T_err2 p) ^ 2)
            ≤ Real.sqrt ((r ^ L₂) ^ 2 * ∑ p, (w₀ p) ^ 2) := Real.sqrt_le_sqrt hl2_err2
          _ = r ^ L₂ * Real.sqrt (∑ p, (w₀ p) ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hr0 _)]
          _ ≤ r ^ L₂ * (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) :=
              mul_le_mul_of_nonneg_left hnorm_w0 (pow_nonneg hr0 _)
      calc pauliDot T_err2 μ
          ≤ |pauliDot T_err2 μ| := le_abs_self _
        _ ≤ Real.sqrt (∑ p, (T_err2 p) ^ 2) * Real.sqrt (∑ p, (μ p) ^ 2) :=
            pauliDot_abs_le_sqrt_mul _ _
        _ ≤ (r ^ L₂ * (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re)) * (2 : ℝ) ^ n :=
            mul_le_mul hsq_err2 hnorm_μ (Real.sqrt_nonneg _) (by positivity)
        _ = (H * H).trace.re * r ^ L₂ := by
            have h2ne : (2 : ℝ) ^ n ≠ 0 := h2pos.ne'; field_simp [h2ne]
    linarith
  · have hlt : L₂ ≤ L₁ - 1 := by omega
    rw [max_eq_left hlt]
    -- Use the dual bound via `pauliLayerAdj^[L₁]` on `μ = μ_E1 + μ_orth`!
    let cρ : ℝ := ((∑ p, μ p) - μ 0) / ((4 : ℝ) ^ n - 1)
    let μ_E1 : (Fin n → Fin 4) → ℝ := fun p => if p = 0 then μ 0 else cρ
    let μ_orth : (Fin n → Fin 4) → ℝ := fun p => μ p - μ_E1 p
    have hμ_eq : μ = μ_E1 + μ_orth := by funext p; simp [μ_orth]
    have hsum_cρ : (∑ p : Fin n → Fin 4, μ_E1 p) = ∑ p, μ p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      have hrest : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ_E1 p) =
          ((4 : ℝ) ^ n - 1) * cρ := by
        have : ∀ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ_E1 p = cρ := fun p hp => by
          simp [μ_E1, (Finset.mem_erase.mp hp).1]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard_ne0]
      rw [hrest]; simp only [μ_E1, ↓reduceIte, cρ]; field_simp [h4sub.ne']; ring
    have hμ_orth_0 : μ_orth 0 = 0 := by simp [μ_orth, μ_E1]
    have hμ_orth_sum : (∑ p, μ_orth p) = 0 := by
      simp only [μ_orth, Finset.sum_sub_distrib, hsum_cρ, sub_self]
    have hμ_orth_norm : (∑ p, (μ_orth p) ^ 2) ≤ ∑ p, (μ p) ^ 2 := by
      have hdot0 : (∑ p, μ_E1 p * μ_orth p) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hμ_orth_0, mul_zero, zero_add]
        have h1 : ∀ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ_E1 p * μ_orth p = cρ * μ_orth p :=
          fun p hp => by simp [μ_E1, (Finset.mem_erase.mp hp).1]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        have h2 : (∑ p ∈ Finset.univ.erase (0 : Fin n → Fin 4), μ_orth p) = 0 := by
          have := Finset.add_sum_erase Finset.univ μ_orth (Finset.mem_univ 0)
          linarith [hμ_orth_0, hμ_orth_sum]
        rw [h2, mul_zero]
      have hpyth : (∑ p, (μ p) ^ 2) = (∑ p, (μ_E1 p) ^ 2) + (∑ p, (μ_orth p) ^ 2) := by
        have : (∑ p, (μ p) ^ 2) - ((∑ p, (μ_E1 p) ^ 2) + (∑ p, (μ_orth p) ^ 2)) =
            2 * ∑ p, μ_E1 p * μ_orth p := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => by
            have : μ p = μ_E1 p + μ_orth p := by simp [μ_orth]
            rw [this]; ring
        rw [hdot0, mul_zero] at this; linarith
      linarith [Finset.sum_nonneg (s := Finset.univ) fun p _ => sq_nonneg (μ_E1 p)]
    have hcρ_nn : 0 ≤ cρ := div_nonneg (by
      have := sum_pauliExpect_sq_eq hρ.1.1
      have : μ 0 = 1 := by simp [μ, hpe0]
      linarith) h4sub.le
    have hcρ_le : cρ ≤ ((2 : ℝ) ^ n + 1)⁻¹ := by
      have hsum : (∑ p, μ p) - μ 0 ≤ (2 : ℝ) ^ n - 1 := by
        have := sum_pauliExpect_sq_eq hρ.1.1
        have : μ 0 = 1 := by simp [μ, hpe0]
        nlinarith [hρ2, h2pos]
      have hfac : (4 : ℝ) ^ n - 1 = ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1) := by rw [← h2sq]; ring
      have h2m1 : 0 < (2 : ℝ) ^ n - 1 := by
        have : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
        linarith
      calc cρ ≤ ((2 : ℝ) ^ n - 1) / ((4 : ℝ) ^ n - 1) := div_le_div_of_nonneg_right hsum h4sub.le
        _ = ((2 : ℝ) ^ n + 1)⁻¹ := by
          rw [hfac]; field_simp [h2m1.ne', (by positivity : (2 : ℝ) ^ n + 1 ≠ 0)]
    have hadj_iter_dot : ∀ (d : ℕ) (a b : (Fin n → Fin 4) → ℝ),
        pauliDot ((pauliLayerLT n hn)^[d] a) b = pauliDot a ((pauliLayerAdj n hn)^[d] b) := by
      intro d; induction d with
      | zero => intro _ _; rfl
      | succ d ih =>
        intro a b
        rw [Function.iterate_succ_apply', pauliLayerLT_adjoint, ih, Function.iterate_succ_apply]
    have hdot_add_right : ∀ a b c : (Fin n → Fin 4) → ℝ,
        pauliDot a (b + c) = pauliDot a b + pauliDot a c := fun a b c => by
      simp only [pauliDot_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    set W₂ := (pauliLayerLT n hn)^[L₂] w₀
    rw [hμ_eq, hdot_add_right]
    have hmain_le : pauliDot ((pauliLayerLT n hn)^[L₁] (heaDiffLayerOp n hn k s W₂)) μ_E1 ≤
        (H * H).trace.re / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
      rcases pauliLayerLT_iter_basic n hn L₁ (heaDiffLayerOp n hn k s W₂) with ⟨_, _, hsum1, hnn1,
        _⟩
      rcases pauliLayerLT_iter_basic n hn L₂ w₀ with ⟨_, _, hsum2, hnn2, _⟩
      -- Push `pauliLayerLT^[L₁]` and `heaDiffLayerOp` to `μ_E1` via adjoints!
      have hadj_const_fix : (pauliLayerAdj n hn)^[L₁] μ_E1 = μ_E1 := by
        have h1 : pauliLayerAdj n hn μ_E1 = μ_E1 := by
          funext p
          let e : (Fin n → Fin 4) → ℝ := fun q => if q = p then 1 else 0
          have hdot_l : pauliDot e (pauliLayerAdj n hn μ_E1) = pauliLayerAdj n hn μ_E1 p := by
            rw [pauliDot_eq, Finset.sum_eq_single p]
            · simp [e]
            · intro q _ hqp; simp [e, hqp]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← hdot_l, ← pauliLayerLT_adjoint]
          rcases pauliLayerLT_iter_basic n hn 1 e with ⟨_, he0, hesum, henn, _⟩
          have he_nn : ∀ q, 0 ≤ e q := fun q => by dsimp [e]; split_ifs <;> norm_num
          have hsum_e : (∑ q, e q) = 1 := by
            rw [Finset.sum_eq_single p]
            · simp [e]
            · intro q _ hqp; simp [e, hqp]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Function.iterate_one] at he0 hesum henn
          by_cases hp0 : p = 0
          · subst hp0
            have h0val : pauliLayerLT n hn e 0 = 1 := by rw [he0]; simp [e]
            have hrest0 : ∀ q, q ≠ 0 → pauliLayerLT n hn e q = 0 := by
              have hsum_rest : (∑ q ∈ Finset.univ.erase (0 : Fin n → Fin 4),
                  pauliLayerLT n hn e q) = 0 := by
                have := Finset.add_sum_erase Finset.univ (pauliLayerLT n hn e) (Finset.mem_univ 0)
                linarith [h0val, hesum, hsum_e]
              intro q hq
              exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ => henn he_nn r).mp hsum_rest q
                (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)
            rw [pauliDot_eq, Finset.sum_eq_single 0]
            · rw [h0val, one_mul]
            · intro q _ hq0; rw [hrest0 q hq0, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have h0val : pauliLayerLT n hn e 0 = 0 := by rw [he0]; simp [e, Ne.symm hp0]
            rw [pauliDot_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0val, zero_mul,
              zero_add]
            have hcongr : ∀ q ∈ Finset.univ.erase (0 : Fin n → Fin 4),
                pauliLayerLT n hn e q * μ_E1 q = pauliLayerLT n hn e q * cρ := fun q hq => by
              simp [μ_E1, (Finset.mem_erase.mp hq).1]
            rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
            have hsum_rest : (∑ q ∈ Finset.univ.erase (0 : Fin n → Fin 4),
                pauliLayerLT n hn e q) = 1 := by
              have := Finset.add_sum_erase Finset.univ (pauliLayerLT n hn e) (Finset.mem_univ 0)
              linarith [h0val, hesum, hsum_e]
            rw [hsum_rest, one_mul]; simp [μ_E1, hp0]
        induction L₁ with
        | zero => rfl
        | succ d ih => rw [Function.iterate_succ_apply', ih, h1]
      rw [hadj_iter_dot, hadj_const_fix, hdiff_adj]
      rcases hadj_const (μ 0) cρ hcρ_nn with ⟨_, hdb⟩
      rw [pauliDot_eq]
      calc (∑ p, W₂ p * heaDiffLayerAdj n hn k s μ_E1 p)
          ≤ ∑ p, W₂ p * cρ :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hdb p).2 (hnn2 hw0_pos p)
        _ = (∑ p, W₂ p) * cρ := (Finset.sum_mul _ _ _).symm
        _ = (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) * cρ := by rw [hsum2, hw0_sum, hHsq]
        _ ≤ (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) * ((2 : ℝ) ^ n + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hcρ_le (mul_nonneg (inv_nonneg.mpr h2pos.le) hH_nn)
        _ = (H * H).trace.re / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
            rw [div_eq_mul_inv, mul_inv]; ring
    have herr1_le : pauliDot ((pauliLayerLT n hn)^[L₁] (heaDiffLayerOp n hn k s W₂)) μ_orth ≤
        (H * H).trace.re * r ^ (L₁ - 1) := by
      rw [hadj_iter_dot]
      have hnorm_dW : Real.sqrt (∑ p, (heaDiffLayerOp n hn k s W₂ p) ^ 2) ≤
          ((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re := by
        have hl2 : (∑ p, (heaDiffLayerOp n hn k s W₂ p) ^ 2) ≤ ∑ p, (w₀ p) ^ 2 :=
          (hdiff_l2 W₂).trans (pauliLayerLT_iter_basic n hn L₂ w₀).1
        exact (Real.sqrt_le_sqrt hl2).trans hnorm_w0
      have hnorm_adj : Real.sqrt (∑ p, ((pauliLayerAdj n hn)^[L₁] μ_orth p) ^ 2) ≤
          r ^ (L₁ - 1) * (2 : ℝ) ^ n := by
        have hl2 : (∑ p, ((pauliLayerAdj n hn)^[L₁] μ_orth p) ^ 2) ≤
            (r ^ (L₁ - 1)) ^ 2 * ∑ p, (μ p) ^ 2 :=
          (hadj_iter L₁ μ_orth hμ_orth_0 hμ_orth_sum).trans
            (mul_le_mul_of_nonneg_left hμ_orth_norm (sq_nonneg _))
        calc Real.sqrt (∑ p, ((pauliLayerAdj n hn)^[L₁] μ_orth p) ^ 2)
            ≤ Real.sqrt ((r ^ (L₁ - 1)) ^ 2 * ∑ p, (μ p) ^ 2) := Real.sqrt_le_sqrt hl2
          _ = r ^ (L₁ - 1) * Real.sqrt (∑ p, (μ p) ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hr0 _)]
          _ ≤ r ^ (L₁ - 1) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hnorm_μ (pow_nonneg hr0 _)
      calc pauliDot (heaDiffLayerOp n hn k s W₂) ((pauliLayerAdj n hn)^[L₁] μ_orth)
          ≤ |pauliDot (heaDiffLayerOp n hn k s W₂) ((pauliLayerAdj n hn)^[L₁] μ_orth)| :=
            le_abs_self _
        _ ≤ Real.sqrt (∑ p, (heaDiffLayerOp n hn k s W₂ p) ^ 2) *
              Real.sqrt (∑ p, ((pauliLayerAdj n hn)^[L₁] μ_orth p) ^ 2) :=
            pauliDot_abs_le_sqrt_mul _ _
        _ ≤ (((2 : ℝ) ^ n)⁻¹ * (H * H).trace.re) * (r ^ (L₁ - 1) * (2 : ℝ) ^ n) :=
            mul_le_mul hnorm_dW hnorm_adj (Real.sqrt_nonneg _) (by positivity)
        _ = (H * H).trace.re * r ^ (L₁ - 1) := by
            have h2ne : (2 : ℝ) ^ n ≠ 0 := h2pos.ne'; field_simp [h2ne]
    linarith

/-! ### Part 5: Compiling Counterexample to Literal Eq. (16) (`main.tex:508`) -/

/-- **Counterexample to literal Eq. (16) (`eq:he-variance`, `main.tex:508`)**:
for `H = 1` (the `n`-qubit identity observable, `n ≥ 2`), the exact gradient variance of every
parameter `j` of `hardwareEfficientPQC n hn L` is identically `0`
(matching `heaHaarLimit n ρ 1 = 0`),
whereas the literal expression `4 · 4^{-n} · Tr(H²)` evaluates to `4 / 2^n > 0`. -/
theorem hea_eq16_literal_counterexample (n : ℕ) (hn : 2 ≤ n) (L : ℕ)
    (j : Fin (heaParamCount n L)) {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    uniformVariance (heaParamCount n L)
        (fun θ => partialDeriv
          (fun φ => realCostExpectation ρ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
            ((hardwareEfficientPQC n hn L).unitary φ : Matrix _ _ ℂ)) j θ) = 0 ∧
    heaHaarLimit n ρ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 ∧
    0 < (4 : ℝ) * ((4 : ℝ) ^ n)⁻¹ *
      (((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * 1).trace.re) := by
  have hconst : ∀ φ : Fin (heaParamCount n L) → ℝ,
      realCostExpectation ρ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        ((hardwareEfficientPQC n hn L).unitary φ : Matrix _ _ ℂ) = 1 := by
    intro φ
    rw [realCostExpectation_eq, costExpectation_eq, Matrix.mul_one]
    have hu := ((hardwareEfficientPQC n hn L).unitary φ).2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
    rw [Matrix.mul_assoc, hu, Matrix.mul_one, hρ.2, Complex.one_re]
  have hpd0 : ∀ θ, partialDeriv
      (fun φ => realCostExpectation ρ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        ((hardwareEfficientPQC n hn L).unitary φ : Matrix _ _ ℂ)) j θ = 0 := by
    intro θ; rw [partialDeriv_eq]
    have hfn : (fun t => realCostExpectation ρ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        ((hardwareEfficientPQC n hn L).unitary (Function.update θ j t) : Matrix _ _ ℂ)) =
        fun _ => (1 : ℝ) := funext fun t => hconst _
    rw [hfn]; exact deriv_const _ _
  have htr1 : ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace = (2 : ℂ) ^ n := by
    simp [Matrix.trace, Matrix.diag]
  refine ⟨?_, ?_, ?_⟩
  · have hfn0 : (fun θ => partialDeriv
        (fun φ => realCostExpectation ρ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
          ((hardwareEfficientPQC n hn L).unitary φ : Matrix _ _ ℂ)) j θ) = fun _ => 0 :=
      funext hpd0
    rw [hfn0, uniformVariance_of_expect_zero (uniformExpect_zero _)]
    simp [uniformExpect_zero]
  · unfold heaHaarLimit
    rw [Matrix.mul_one, htr1]
    have hc : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
      have : ((2 : ℂ) ^ n : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hc]; ring
  · rw [Matrix.mul_one, htr1]
    have hc : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
      have : ((2 : ℂ) ^ n : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hc]; positivity

end Papers.arxiv_2102_01828
