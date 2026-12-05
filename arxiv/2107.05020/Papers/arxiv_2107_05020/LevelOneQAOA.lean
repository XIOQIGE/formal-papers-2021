module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Cui, Yifeng Xiong, Soon Xin Ng,
   Lajos Hanzo, "Quantum Approximate Optimization Algorithm Based Maximum Likelihood Detection",
   arXiv:2107.05020 (v1), https://arxiv.org/abs/2107.05020. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05020.QAOADetection

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analytical Level-1 ($p = 1$) QAOA Expectations (Proposition 3 and Appendix D)

This module formalizes Proposition 3 and Appendix D of `arXiv:2107.05020v1` under standard Lean
axioms:
1. Level-1 ($p = 1$) trial state $|\psi_1(\gamma, \beta)\rangle$ (`mlLevelOneState`), expected
   energy $F_1(\gamma, \beta)$ (`mlLevelOneExpectation`), two-qubit correlation expectation
   $f_{k,l}(\gamma, \beta)$ (`mlCorrExpectation`), and single-qubit magnetization expectation
   $g_k(\gamma, \beta)$ (`mlMagExpectation`), together with linear decompositions for general $N$
   (`mlLevelOneExpectation_eq_sum`) and $N = 2$ (`mlLevelOneExpectation_two`).
2. Exact closed-form trigonometric formulas for all qubit counts $N$ and symmetric Gram matrices
   $\mathbf{A}$:
   - Single-qubit magnetization $g_k(\gamma, \beta) =
     -\sin(2\beta)\sin(2 b_k \gamma) \prod_{j \ne k} \cos(2 A_{k,j}\gamma)$
     (`mlMagExpectation_eq_closed_form`).
   - Two-qubit correlation $f_{k,l}(\gamma, \beta)$ for $k \ne l$
     (`mlCorrExpectation_eq_closed_form`) and specialized closed forms at $N = 1$
     (`mlLevelOneExpectation_one`) and $N = 2$ (`mlCorrExpectation_two_eq_closed_form`,
     `mlLevelOneExpectation_two_closed_form`).
3. Compiling counterexamples on genuine MIMO channels `(gramMatrix H, matchedFilterVec H y)` to
   the four source discrepancies in Proposition 3 and Appendix D:
   - Sign error in Eq. (D.2) (`mlLevelOneExpectation_one_counterexample_appendixD`).
   - Omitted $-b_k$ weights in Proposition 3 item 2
     (`mlLevelOneExpectation_two_counterexample_unweighted`).
   - Duplicated $\sigma_z^{(k)}$ and intervening $\sigma_x^{(k)}$ / mismatched phase factors in
     Proposition 3 item 3 (line 597, giving $+1$) and Eq. (D.8) (line 1005, giving $-1$)
     (`mlMagExpectation_three_zero_counterexample`).
   - Reversed $U_1 \cdots U_N$ factor ordering in Proposition 3 item 3 and Eq. (D.7)
     (`mlCorrExpectation_eq_D7_counterexample`).

## Main declarations

- `Papers.arxiv_2107_05020.mlLevelOneState`,
  `Papers.arxiv_2107_05020.mlLevelOneExpectation`,
  `Papers.arxiv_2107_05020.mlCorrExpectation`,
  `Papers.arxiv_2107_05020.mlMagExpectation`:
  level-1 ($p = 1$) QAOA trial state, energy objective, correlation, and magnetization expectations.
- `Papers.arxiv_2107_05020.mlLevelOneExpectation_eq_sum`,
  `Papers.arxiv_2107_05020.mlLevelOneExpectation_two`:
  weighted decompositions of $F_1(\gamma, \beta)$ into correlations and magnetizations.
- `Papers.arxiv_2107_05020.mlMagExpectation_eq_closed_form`,
  `Papers.arxiv_2107_05020.mlCorrExpectation_eq_closed_form`,
  `Papers.arxiv_2107_05020.mlCorrExpectation_two_eq_closed_form`,
  `Papers.arxiv_2107_05020.mlLevelOneExpectation_one`,
  `Papers.arxiv_2107_05020.mlLevelOneExpectation_two_closed_form`:
  exact closed-form trigonometric evaluations of $g_k$, $f_{k,l}$, and $F_1$.
- `Papers.arxiv_2107_05020.mlLevelOneExpectation_one_counterexample_appendixD`,
  `Papers.arxiv_2107_05020.mlLevelOneExpectation_two_counterexample_unweighted`,
  `Papers.arxiv_2107_05020.mlMagExpectation_three_zero_counterexample`,
  `Papers.arxiv_2107_05020.mlCorrExpectation_eq_D7_counterexample`:
  disproofs of the four Proposition 3 / Appendix D source discrepancies on MIMO inputs.

## Source correspondence

- `qaoa_ml.tex`:
  - Section V-B (Proposition 3 `\label{pro:qaoa_part}`, Eqs. (39)–(41), lines 564–605).
  - Appendix D (`\label{Appdx:D}`, Eqs. (D.1)–(D.8), lines 944–1008).

## Formalization Notes

- **Appendix D Eq. (D.2) (line 964)**: `-b \sin(2\beta_1) \sin(2 b \gamma_1)` carries a spurious
  minus sign relative to line 963 and Eq. (39)
  (`mlLevelOneExpectation_one_counterexample_appendixD`).
- **Section V-B Eq. (40) (line 576)**: $F_1 = A_{1,2} f_{1,2} + \sum_{k=1}^2 g_k$ omits the
  $-b_k$ weights appearing in Eqs. (D.3)–(D.5) and (41)
  (`mlLevelOneExpectation_two_counterexample_unweighted`).
- **Section V-B Prop. 3 item 3 & Appendix D Eq. (D.8) (lines 597, 1005)**: line 597 prints a
  duplicated $\sigma_z^{(k)}$ (giving $+1 \ne 0$ at $\gamma = \beta = 0$) and Eq. (D.8) line 1005
  places an intervening $\sigma_x^{(k)}$ between two $\sigma_z^{(k)}$ factors (giving $-1 \ne 0$
  at $\gamma = \beta = \beta_1 = 0$) (`mlMagExpectation_three_zero_counterexample`).
- **Section V-B Prop. 3 item 3 & Appendix D Eq. (D.7) (lines 596, 600, 997, 1000)**: orders
  $U_1 \cdots U_N$ with $U_k(\gamma, \beta) = (\prod_{l>k} U(A_{k,l}, \gamma)) U(b_k, \gamma)
  U(k, \beta)$, inverting the circuit order relative to $U(H_B, \beta) U(H_f, \gamma)$
  (`mlCorrExpectation_eq_D7_counterexample`).
-/

@[expose] public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2107_05020

/-! ### Level-1 State, Observables, and Linear Decompositions -/

/-- The level-1 ($p = 1$) QAOA trial state
$|\psi_1(\gamma, \beta)\rangle = U(H_B, \beta) U(H_f, \gamma)|\psi(0)\rangle$. -/
noncomputable def mlLevelOneState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : ℝ) : QuantumInformation.QubitSpace N :=
  QuantumInformation.qaoaLayer (mlSimplifiedBitObjective A b) γ β (initialUniformState N)

/-- Definitional expansion of `mlLevelOneState`. -/
lemma mlLevelOneState_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : ℝ) :
    mlLevelOneState A b γ β =
      QuantumInformation.qaoaLayer (mlSimplifiedBitObjective A b) γ β (initialUniformState N) :=
  rfl

/-- The level-1 QAOA state coincides with the depth-$p = 1$ `mlQaoaState` on constant length-1
schedules. -/
lemma mlLevelOneState_eq_mlQaoaState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : ℝ) :
    mlLevelOneState A b γ β =
      mlQaoaState A b (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β) := rfl

/-- The level-1 ($p = 1$) QAOA energy expectation value
$F_1(\gamma, \beta) =
\langle \psi_1(\gamma, \beta) | H_{f,\mathrm{simp}} | \psi_1(\gamma, \beta) \rangle$. -/
noncomputable def mlLevelOneExpectation {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : ℝ) : ℝ :=
  QuantumInformation.expectationValue (mlSimplifiedHamiltonian A b) (mlLevelOneState A b γ β)

/-- Definitional expansion of `mlLevelOneExpectation`. -/
lemma mlLevelOneExpectation_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : ℝ) :
    mlLevelOneExpectation A b γ β =
      QuantumInformation.expectationValue (mlSimplifiedHamiltonian A b)
        (mlLevelOneState A b γ β) := rfl

/-- The level-1 QAOA expectation value `mlLevelOneExpectation A b γ β` coincides with the depth-1
`mlQaoaExpectation`. -/
theorem mlLevelOneExpectation_eq_mlQaoaExpectation {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (γ β : ℝ) :
    mlLevelOneExpectation A b γ β =
      mlQaoaExpectation A b (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β) := by
  rw [mlQaoaExpectation_eq_expectationValue, mlLevelOneExpectation_def,
    mlLevelOneState_eq_mlQaoaState]

/-- The level-1 two-qubit $ZZ$ correlation expectation
$f_{k,l}(\gamma, \beta) =
\langle \psi_1(\gamma, \beta) | \sigma_z^{(k)} \sigma_z^{(l)} | \psi_1(\gamma, \beta) \rangle$. -/
noncomputable def mlCorrExpectation {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : ℝ) (k l : Fin N) : ℝ :=
  QuantumInformation.expectationValue
    ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))
    (mlLevelOneState A b γ β)

/-- Definitional expansion of `mlCorrExpectation`. -/
lemma mlCorrExpectation_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : ℝ) (k l : Fin N) :
    mlCorrExpectation A b γ β k l =
      QuantumInformation.expectationValue
        ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))
        (mlLevelOneState A b γ β) := rfl

/-- The level-1 single-qubit $Z$ magnetization expectation
$g_k(\gamma, \beta) =
\langle \psi_1(\gamma, \beta) | \sigma_z^{(k)} | \psi_1(\gamma, \beta) \rangle$. -/
noncomputable def mlMagExpectation {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : ℝ) (k : Fin N) : ℝ :=
  QuantumInformation.expectationValue (QuantumInformation.pauliZOp k) (mlLevelOneState A b γ β)

/-- Definitional expansion of `mlMagExpectation`. -/
lemma mlMagExpectation_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : ℝ) (k : Fin N) :
    mlMagExpectation A b γ β k =
      QuantumInformation.expectationValue (QuantumInformation.pauliZOp k)
        (mlLevelOneState A b γ β) := rfl

private lemma expectationValue_sum {H ι : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (T : ι → H →ₗ[ℂ] H) (ψ : H) :
    QuantumInformation.expectationValue (∑ i ∈ s, T i) ψ =
      ∑ i ∈ s, QuantumInformation.expectationValue (T i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, QuantumInformation.expectationValue_add, ih, Finset.sum_insert ha]

/-- **General Linear Decomposition of the Level-1 QAOA Expectation Value**: for every qubit count
$N \ge 0$,
$F_1(\gamma, \beta) = \sum_{k < l} A_{k,l} f_{k,l}(\gamma, \beta) -
\sum_{k=1}^N b_k g_k(\gamma, \beta)$. -/
theorem mlLevelOneExpectation_eq_sum {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (γ β : ℝ) :
    mlLevelOneExpectation A b γ β =
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
        A k l * mlCorrExpectation A b γ β k l) -
      ∑ k : Fin N, b k * mlMagExpectation A b γ β k := by
  rw [mlLevelOneExpectation_def, mlSimplifiedHamiltonian_def,
    QuantumInformation.expectationValue_sub, expectationValue_sum, expectationValue_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [expectationValue_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [QuantumInformation.expectationValue_real_smul, mlCorrExpectation_def]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QuantumInformation.expectationValue_real_smul, mlMagExpectation_def]

/-- **Two-Qubit ($N = 2$) Level-1 QAOA Expectation Formula**: for $N = 2$,
$F_1(\gamma, \beta) = A_{0,1} f_{0,1}(\gamma, \beta) - b_0 g_0(\gamma, \beta) -
b_1 g_1(\gamma, \beta)$. -/
theorem mlLevelOneExpectation_two
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (γ β : ℝ) :
    mlLevelOneExpectation A b γ β =
      A 0 1 * mlCorrExpectation A b γ β 0 1 -
        b 0 * mlMagExpectation A b γ β 0 -
        b 1 * mlMagExpectation A b γ β 1 := by
  rw [mlLevelOneExpectation_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : Finset.univ.filter (fun l : Fin 2 ↦ (0 : Fin 2) < l) = {1} := by decide
  have h1 : Finset.univ.filter (fun l : Fin 2 ↦ (1 : Fin 2) < l) = ∅ := by decide
  rw [h0, h1, Finset.sum_singleton, Finset.sum_empty]; ring

/-! ### Heisenberg Mixer Conjugation and Spin-Sum Identities -/

private lemma inner_qaoaMixerUnitary_left {N : ℕ} (β : ℝ) (ψ φ : QuantumInformation.QubitSpace N) :
    ⟪QuantumInformation.qaoaMixerUnitary β ψ, φ⟫_ℂ =
      ⟪ψ, QuantumInformation.qaoaMixerUnitary (-β) φ⟫_ℂ := by
  have h : QuantumInformation.qaoaMixerUnitary β
      (QuantumInformation.qaoaMixerUnitary (-β) φ) = φ := by
    rw [← LinearMap.comp_apply, ← QuantumInformation.qaoaMixerUnitary_add, add_neg_cancel,
      QuantumInformation.qaoaMixerUnitary_zero, LinearMap.id_apply]
  conv_lhs => rw [← h]
  exact QuantumInformation.inner_qaoaMixerUnitary β ψ (QuantumInformation.qaoaMixerUnitary (-β) φ)

private lemma expectationValue_qaoaMixerUnitary {N : ℕ} (β : ℝ)
    (T : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (φ : QuantumInformation.QubitSpace N) :
    QuantumInformation.expectationValue T (QuantumInformation.qaoaMixerUnitary β φ) =
      QuantumInformation.expectationValue
        ((QuantumInformation.qaoaMixerUnitary (-β)).comp
          (T.comp (QuantumInformation.qaoaMixerUnitary β))) φ := by
  rw [QuantumInformation.expectationValue_apply, QuantumInformation.expectationValue_apply,
    inner_qaoaMixerUnitary_left]
  rfl

private lemma pauliZOp_comp_pauliXRotOp_of_ne {N : ℕ} (β : ℝ) {k j : Fin N} (hjk : j ≠ k) :
    (QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliXRotOp β j) =
      (QuantumInformation.pauliXRotOp β j).comp (QuantumInformation.pauliZOp k) := by
  ext ψ x
  simp only [LinearMap.comp_apply, QuantumInformation.pauliZOp_apply,
    QuantumInformation.pauliXRotOp_apply, QuantumInformation.bitFlip_ne x hjk.symm]
  ring

private noncomputable def mixerListOp {N : ℕ} (β : ℝ) (l : List (Fin N)) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  (l.map (fun i ↦ QuantumInformation.pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id

private lemma mixerListOp_cons {N : ℕ} (β : ℝ) (j : Fin N) (l : List (Fin N)) :
    mixerListOp β (j :: l) = (QuantumInformation.pauliXRotOp β j).comp (mixerListOp β l) := rfl

private lemma mixerListOp_comm_pauliXRotOp {N : ℕ} (β₁ β₂ : ℝ) (l : List (Fin N)) (k : Fin N) :
    (QuantumInformation.pauliXRotOp β₁ k).comp (mixerListOp β₂ l) =
      (mixerListOp β₂ l).comp (QuantumInformation.pauliXRotOp β₁ k) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [mixerListOp_cons, ← LinearMap.comp_assoc, QuantumInformation.pauliXRotOp_comm,
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

private lemma mixerListOp_neg_comp_self {N : ℕ} (β : ℝ) (l : List (Fin N)) :
    (mixerListOp (-β) l).comp (mixerListOp β l) = LinearMap.id := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [mixerListOp_cons, mixerListOp_cons]
    calc ((QuantumInformation.pauliXRotOp (-β) j).comp (mixerListOp (-β) l)).comp
          ((QuantumInformation.pauliXRotOp β j).comp (mixerListOp β l))
        = (QuantumInformation.pauliXRotOp (-β) j).comp
            (((mixerListOp (-β) l).comp (QuantumInformation.pauliXRotOp β j)).comp
              (mixerListOp β l)) := by simp only [LinearMap.comp_assoc]
      _ = (QuantumInformation.pauliXRotOp (-β) j).comp
            (((QuantumInformation.pauliXRotOp β j).comp (mixerListOp (-β) l)).comp
              (mixerListOp β l)) := by rw [← mixerListOp_comm_pauliXRotOp]
      _ = ((QuantumInformation.pauliXRotOp (-β) j).comp (QuantumInformation.pauliXRotOp β j)).comp
            ((mixerListOp (-β) l).comp (mixerListOp β l)) := by
          simp only [LinearMap.comp_assoc]
      _ = LinearMap.id := by
          rw [QuantumInformation.pauliXRotOp_neg_comp_self, ih, LinearMap.id_comp]

private lemma pauliZOp_comp_mixerListOp_of_not_mem {N : ℕ} (β : ℝ) {k : Fin N}
    {l : List (Fin N)} (hk : k ∉ l) :
    (QuantumInformation.pauliZOp k).comp (mixerListOp β l) =
      (mixerListOp β l).comp (QuantumInformation.pauliZOp k) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons, not_or] at hk
    rw [mixerListOp_cons, ← LinearMap.comp_assoc, pauliZOp_comp_pauliXRotOp_of_ne β (Ne.symm hk.1),
      LinearMap.comp_assoc, ih hk.2, ← LinearMap.comp_assoc]

private lemma pauliXRotOp_neg_comp_pauliZOp_comp_pauliXRotOp {N : ℕ} (β : ℝ) (k : Fin N) :
    (QuantumInformation.pauliXRotOp (-β) k).comp
      ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliXRotOp β k)) =
      (Real.cos (2 * β) : ℂ) • QuantumInformation.pauliZOp k +
        (Real.sin (2 * β) : ℂ) • QuantumInformation.pauliYOp k := by
  ext φ z
  have hcos2 : (Real.cos (2 * β) : ℂ) = Complex.cos β ^ 2 - Complex.sin β ^ 2 := by
    rw [Real.cos_two_mul', Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hsin2 : (Real.sin (2 * β) : ℂ) = 2 * Complex.sin β * Complex.cos β := by
    rw [Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sin, Complex.ofReal_cos]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    QuantumInformation.pauliXRotOp_apply, QuantumInformation.pauliZOp_apply,
    QuantumInformation.pauliYOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, QuantumInformation.bitFlip_same,
    QuantumInformation.bitFlip_bitFlip, QuantumInformation.bitSpin_not, hcos2, hsin2]
  linear_combination
    (Complex.sin ↑β ^ 2 * ↑(QuantumInformation.bitSpin (z k)) * φ.ofLp z) * Complex.I_sq

private lemma mixerListOp_neg_comp_pauliZOp_comp_of_mem {N : ℕ} (β : ℝ) {k : Fin N}
    {l : List (Fin N)} (hl : l.Nodup) (hk : k ∈ l) :
    (mixerListOp (-β) l).comp ((QuantumInformation.pauliZOp k).comp (mixerListOp β l)) =
      (Real.cos (2 * β) : ℂ) • QuantumInformation.pauliZOp k +
        (Real.sin (2 * β) : ℂ) • QuantumInformation.pauliYOp k := by
  induction l with
  | nil => cases hk
  | cons j l ih =>
    obtain ⟨hj_not_mem, hl_nodup⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hk with rfl | hk_mem
    · rw [mixerListOp_cons, mixerListOp_cons]
      calc ((QuantumInformation.pauliXRotOp (-β) k).comp (mixerListOp (-β) l)).comp
            ((QuantumInformation.pauliZOp k).comp
              ((QuantumInformation.pauliXRotOp β k).comp (mixerListOp β l)))
          = (QuantumInformation.pauliXRotOp (-β) k).comp
              (((mixerListOp (-β) l).comp (QuantumInformation.pauliZOp k)).comp
                ((QuantumInformation.pauliXRotOp β k).comp (mixerListOp β l))) := by
            simp only [LinearMap.comp_assoc]
        _ = (QuantumInformation.pauliXRotOp (-β) k).comp
              (((QuantumInformation.pauliZOp k).comp (mixerListOp (-β) l)).comp
                ((QuantumInformation.pauliXRotOp β k).comp (mixerListOp β l))) := by
            rw [← pauliZOp_comp_mixerListOp_of_not_mem (-β) hj_not_mem]
        _ = (QuantumInformation.pauliXRotOp (-β) k).comp
              ((QuantumInformation.pauliZOp k).comp
                (((mixerListOp (-β) l).comp (QuantumInformation.pauliXRotOp β k)).comp
                  (mixerListOp β l))) := by
            simp only [LinearMap.comp_assoc]
        _ = (QuantumInformation.pauliXRotOp (-β) k).comp
              ((QuantumInformation.pauliZOp k).comp
                ((QuantumInformation.pauliXRotOp β k).comp
                  ((mixerListOp (-β) l).comp (mixerListOp β l)))) := by
            rw [← mixerListOp_comm_pauliXRotOp]; simp only [LinearMap.comp_assoc]
        _ = (QuantumInformation.pauliXRotOp (-β) k).comp
              ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliXRotOp β k)) := by
            rw [mixerListOp_neg_comp_self, LinearMap.comp_id]
        _ = (Real.cos (2 * β) : ℂ) • QuantumInformation.pauliZOp k +
              (Real.sin (2 * β) : ℂ) • QuantumInformation.pauliYOp k :=
            pauliXRotOp_neg_comp_pauliZOp_comp_pauliXRotOp β k
    · have hjk : j ≠ k := fun h ↦ hj_not_mem (h ▸ hk_mem)
      rw [mixerListOp_cons, mixerListOp_cons]
      calc ((QuantumInformation.pauliXRotOp (-β) j).comp (mixerListOp (-β) l)).comp
            ((QuantumInformation.pauliZOp k).comp
              ((QuantumInformation.pauliXRotOp β j).comp (mixerListOp β l)))
          = ((mixerListOp (-β) l).comp (QuantumInformation.pauliXRotOp (-β) j)).comp
              ((QuantumInformation.pauliZOp k).comp
                ((QuantumInformation.pauliXRotOp β j).comp (mixerListOp β l))) := by
            rw [← mixerListOp_comm_pauliXRotOp]
        _ = (mixerListOp (-β) l).comp
              (((QuantumInformation.pauliXRotOp (-β) j).comp
                ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliXRotOp β j))).comp
                  (mixerListOp β l)) := by
            simp only [LinearMap.comp_assoc]
        _ = (mixerListOp (-β) l).comp
              (((QuantumInformation.pauliXRotOp (-β) j).comp
                ((QuantumInformation.pauliXRotOp β j).comp (QuantumInformation.pauliZOp k))).comp
                  (mixerListOp β l)) := by
            rw [← pauliZOp_comp_pauliXRotOp_of_ne β hjk]
        _ = (mixerListOp (-β) l).comp
              ((((QuantumInformation.pauliXRotOp (-β) j).comp
                (QuantumInformation.pauliXRotOp β j)).comp (QuantumInformation.pauliZOp k)).comp
                  (mixerListOp β l)) := by
            simp only [LinearMap.comp_assoc]
        _ = (mixerListOp (-β) l).comp ((QuantumInformation.pauliZOp k).comp (mixerListOp β l)) := by
            rw [QuantumInformation.pauliXRotOp_neg_comp_self, LinearMap.id_comp]
        _ = (Real.cos (2 * β) : ℂ) • QuantumInformation.pauliZOp k +
              (Real.sin (2 * β) : ℂ) • QuantumInformation.pauliYOp k :=
            ih hl_nodup hk_mem

private lemma qaoaMixerUnitary_neg_comp_pauliZOp_comp_qaoaMixerUnitary {N : ℕ} (β : ℝ)
    (k : Fin N) :
    (QuantumInformation.qaoaMixerUnitary (-β)).comp
      ((QuantumInformation.pauliZOp k).comp (QuantumInformation.qaoaMixerUnitary β)) =
      (Real.cos (2 * β) : ℂ) • QuantumInformation.pauliZOp k +
        (Real.sin (2 * β) : ℂ) • QuantumInformation.pauliYOp k := by
  change (mixerListOp (-β) (List.finRange N)).comp
      ((QuantumInformation.pauliZOp k).comp (mixerListOp β (List.finRange N))) = _
  exact mixerListOp_neg_comp_pauliZOp_comp_of_mem β (List.nodup_finRange N) (List.mem_finRange k)

private lemma sum_bitSpin_eq_zero {N : ℕ} (k : Fin N) :
    (∑ z : Fin N → Bool, QuantumInformation.bitSpin (z k)) = 0 := by
  have h :=
    Equiv.sum_comp (QuantumInformation.bitFlipEquiv k)
      (fun z : Fin N → Bool ↦ QuantumInformation.bitSpin (z k))
  simp only [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_same,
    QuantumInformation.bitSpin_not, Finset.sum_neg_distrib] at h
  linarith

private lemma sum_bitSpin_mul_bitSpin_eq_zero {N : ℕ} {k l : Fin N} (hkl : k ≠ l) :
    (∑ z : Fin N → Bool,
      QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l)) = 0 := by
  have h := Equiv.sum_comp (QuantumInformation.bitFlipEquiv k)
    (fun z : Fin N → Bool ↦ QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l))
  have hneg :
      (∑ z : Fin N → Bool,
        QuantumInformation.bitSpin ((QuantumInformation.bitFlipEquiv k z) k) *
          QuantumInformation.bitSpin ((QuantumInformation.bitFlipEquiv k z) l)) =
        -(∑ z : Fin N → Bool,
          QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_same,
      QuantumInformation.bitFlip_ne z hkl.symm, QuantumInformation.bitSpin_not, neg_mul]
  linarith

private lemma expectationValue_pauliZOp_diagPhaseUnitary_initialUniformState {N : ℕ} (γ : ℝ)
    (f : (Fin N → Bool) → ℝ) (k : Fin N) :
    QuantumInformation.expectationValue (QuantumInformation.pauliZOp k)
      (QuantumInformation.diagPhaseUnitary γ f (initialUniformState N)) = 0 := by
  rw [QuantumInformation.pauliZOp_eq_diagBasisOp,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  simp_rw [QuantumInformation.bornProb_diagPhaseUnitary, bornProb_initialUniformState,
    ← Finset.sum_mul, sum_bitSpin_eq_zero, zero_mul]

private lemma expectationValue_pauliZOp_comp_pauliZOp_diagPhaseUnitary_initialUniformState {N : ℕ}
    (γ : ℝ) (f : (Fin N → Bool) → ℝ) {k l : Fin N} (hkl : k ≠ l) :
    QuantumInformation.expectationValue
      ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))
      (QuantumInformation.diagPhaseUnitary γ f (initialUniformState N)) = 0 := by
  have hdiag : (QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l) =
      QuantumInformation.diagBasisOp
        (fun z ↦ QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l)) := by
    rw [QuantumInformation.pauliZOp_eq_diagBasisOp, QuantumInformation.pauliZOp_eq_diagBasisOp,
      QuantumInformation.diagBasisOp_comp]
    rfl
  rw [hdiag, QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  simp_rw [QuantumInformation.bornProb_diagPhaseUnitary, bornProb_initialUniformState,
    ← Finset.sum_mul, sum_bitSpin_mul_bitSpin_eq_zero hkl, zero_mul]

private lemma re_conj_exp_mul_neg_I_mul_exp (γ a b s : ℝ) :
    (starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ) * (a : ℂ))) *
      (-Complex.I * (s : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (b : ℂ)))).re =
      s * Real.sin (γ * (a - b)) := by
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-Complex.I * (γ : ℂ) * (a : ℂ)) =
      Complex.I * (γ : ℂ) * (a : ℂ) := by simp
  rw [hconj]
  have hexp :
      Complex.exp (Complex.I * (γ : ℂ) * (a : ℂ)) *
        (-Complex.I * (s : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (b : ℂ))) =
        (-Complex.I * (s : ℂ)) *
          (Complex.exp (Complex.I * (γ : ℂ) * (a : ℂ)) *
            Complex.exp (-Complex.I * (γ : ℂ) * (b : ℂ))) := by ring
  rw [hexp, ← Complex.exp_add]
  have harg :
      Complex.I * (γ : ℂ) * (a : ℂ) + -Complex.I * (γ : ℂ) * (b : ℂ) =
        ((γ * (a - b) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma re_conj_exp_mul_neg_exp (γ a b s : ℝ) :
    (starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ) * (a : ℂ))) *
      (-(s : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (b : ℂ)))).re =
      -s * Real.cos (γ * (a - b)) := by
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-Complex.I * (γ : ℂ) * (a : ℂ)) =
      Complex.I * (γ : ℂ) * (a : ℂ) := by simp
  rw [hconj]
  have hexp :
      Complex.exp (Complex.I * (γ : ℂ) * (a : ℂ)) *
        (-(s : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (b : ℂ))) =
        (-(s : ℂ)) *
          (Complex.exp (Complex.I * (γ : ℂ) * (a : ℂ)) *
            Complex.exp (-Complex.I * (γ : ℂ) * (b : ℂ))) := by ring
  rw [hexp, ← Complex.exp_add]
  have harg :
      Complex.I * (γ : ℂ) * (a : ℂ) + -Complex.I * (γ : ℂ) * (b : ℂ) =
        ((γ * (a - b) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma expectationValue_pauliYOp_diagPhaseUnitary_initialUniformState {N : ℕ} (γ : ℝ)
    (f : (Fin N → Bool) → ℝ) (k : Fin N) :
    QuantumInformation.expectationValue (QuantumInformation.pauliYOp k)
      (QuantumInformation.diagPhaseUnitary γ f (initialUniformState N)) =
      (1 / (2 ^ N : ℝ)) *
        ∑ z : Fin N → Bool,
          QuantumInformation.bitSpin (z k) *
            Real.sin (γ * (f z - f (QuantumInformation.bitFlip k z))) := by
  rw [QuantumInformation.expectationValue_apply, PiLp.inner_apply, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [QuantumInformation.diagPhaseUnitary_apply, QuantumInformation.pauliYOp_apply,
    QuantumInformation.diagPhaseUnitary_apply, initialUniformState_apply,
    initialUniformState_apply, RCLike.inner_apply]
  set r : ℝ := 1 / Real.sqrt (2 ^ N : ℝ)
  have hr2 : r * r = 1 / (2 ^ N : ℝ) := by
    dsimp [r]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have hrearrange :
      -Complex.I * ↑(QuantumInformation.bitSpin (z k)) *
        (Complex.exp (-Complex.I * ↑γ * ↑(f (QuantumInformation.bitFlip k z))) * ↑r) *
        (starRingEnd ℂ) (Complex.exp (-Complex.I * ↑γ * ↑(f z)) * ↑r) =
        ((r * r : ℝ) : ℂ) *
          (starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f z))) *
            (-Complex.I * (QuantumInformation.bitSpin (z k) : ℂ) *
              Complex.exp (-Complex.I * ↑γ * ↑(f (QuantumInformation.bitFlip k z))))) := by
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  rw [hrearrange, Complex.re_ofReal_mul, hr2, re_conj_exp_mul_neg_I_mul_exp]

private lemma expectationValue_pauliZOp_comp_pauliYOp_diagPhaseUnitary_initialUniformState {N : ℕ}
    (γ : ℝ) (f : (Fin N → Bool) → ℝ) (k l : Fin N) :
    QuantumInformation.expectationValue
      ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliYOp l))
      (QuantumInformation.diagPhaseUnitary γ f (initialUniformState N)) =
      (1 / (2 ^ N : ℝ)) *
        ∑ z : Fin N → Bool,
          QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l) *
            Real.sin (γ * (f z - f (QuantumInformation.bitFlip l z))) := by
  rw [QuantumInformation.expectationValue_apply, PiLp.inner_apply, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [LinearMap.comp_apply, QuantumInformation.pauliZOp_apply, QuantumInformation.pauliYOp_apply,
    QuantumInformation.diagPhaseUnitary_apply, QuantumInformation.diagPhaseUnitary_apply,
    initialUniformState_apply, initialUniformState_apply, RCLike.inner_apply]
  set r : ℝ := 1 / Real.sqrt (2 ^ N : ℝ)
  have hr2 : r * r = 1 / (2 ^ N : ℝ) := by
    dsimp [r]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have hrearrange :
      ↑(QuantumInformation.bitSpin (z k)) * (-Complex.I * ↑(QuantumInformation.bitSpin (z l)) *
        (Complex.exp (-Complex.I * ↑γ * ↑(f (QuantumInformation.bitFlip l z))) * ↑r)) *
        (starRingEnd ℂ) (Complex.exp (-Complex.I * ↑γ * ↑(f z)) * ↑r) =
        ((r * r : ℝ) : ℂ) *
          (starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f z))) *
            (-Complex.I * ((QuantumInformation.bitSpin (z k) *
              QuantumInformation.bitSpin (z l) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ↑γ * ↑(f (QuantumInformation.bitFlip l z))))) := by
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [hrearrange, Complex.re_ofReal_mul, hr2, re_conj_exp_mul_neg_I_mul_exp]

private lemma expectationValue_pauliYOp_comp_pauliYOp_diagPhaseUnitary_initialUniformState {N : ℕ}
    (γ : ℝ) (f : (Fin N → Bool) → ℝ) {k l : Fin N} (hkl : k ≠ l) :
    QuantumInformation.expectationValue
      ((QuantumInformation.pauliYOp k).comp (QuantumInformation.pauliYOp l))
      (QuantumInformation.diagPhaseUnitary γ f (initialUniformState N)) =
      (1 / (2 ^ N : ℝ)) *
        ∑ z : Fin N → Bool,
          -(QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l)) *
            Real.cos
              (γ * (f z - f (QuantumInformation.bitFlip l (QuantumInformation.bitFlip k z)))) := by
  rw [QuantumInformation.expectationValue_apply, PiLp.inner_apply, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [LinearMap.comp_apply, QuantumInformation.pauliYOp_apply, QuantumInformation.pauliYOp_apply,
    QuantumInformation.diagPhaseUnitary_apply, QuantumInformation.diagPhaseUnitary_apply,
    initialUniformState_apply, initialUniformState_apply, RCLike.inner_apply,
    QuantumInformation.bitFlip_ne z hkl.symm]
  set r : ℝ := 1 / Real.sqrt (2 ^ N : ℝ)
  have hr2 : r * r = 1 / (2 ^ N : ℝ) := by
    dsimp [r]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have hrearrange :
      -Complex.I * ↑(QuantumInformation.bitSpin (z k)) *
        (-Complex.I * ↑(QuantumInformation.bitSpin (z l)) *
          (Complex.exp (-Complex.I * ↑γ *
            ↑(f (QuantumInformation.bitFlip l (QuantumInformation.bitFlip k z)))) * ↑r)) *
        (starRingEnd ℂ) (Complex.exp (-Complex.I * ↑γ * ↑(f z)) * ↑r) =
        ((r * r : ℝ) : ℂ) *
          (starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f z))) *
            (-((QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ↑γ *
                ↑(f (QuantumInformation.bitFlip l (QuantumInformation.bitFlip k z)))))) := by
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul]
    calc -Complex.I * ↑(QuantumInformation.bitSpin (z k)) *
          (-Complex.I * ↑(QuantumInformation.bitSpin (z l)) *
            (Complex.exp (-Complex.I * ↑γ *
              ↑(f (QuantumInformation.bitFlip l (QuantumInformation.bitFlip k z)))) * ↑r)) *
          (starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f z))) * ↑r)
        = (Complex.I * Complex.I) * (↑(QuantumInformation.bitSpin (z k)) *
            ↑(QuantumInformation.bitSpin (z l)) *
            Complex.exp (-Complex.I * ↑γ *
              ↑(f (QuantumInformation.bitFlip l (QuantumInformation.bitFlip k z)))) *
            starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f z))) * (↑r * ↑r)) := by ring
      _ = (-1) * (↑(QuantumInformation.bitSpin (z k)) *
            ↑(QuantumInformation.bitSpin (z l)) *
            Complex.exp (-Complex.I * ↑γ *
              ↑(f (QuantumInformation.bitFlip l (QuantumInformation.bitFlip k z)))) *
            starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f z))) * (↑r * ↑r)) := by
          rw [Complex.I_mul_I]
      _ = (↑r * ↑r) *
            (starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f z))) *
              (-(↑(QuantumInformation.bitSpin (z k)) * ↑(QuantumInformation.bitSpin (z l))) *
                Complex.exp (-Complex.I * ↑γ *
                  ↑(f (QuantumInformation.bitFlip l (QuantumInformation.bitFlip k z)))))) := by
          ring
  rw [hrearrange, Complex.re_ofReal_mul, hr2, re_conj_exp_mul_neg_exp]

private lemma bitSpin_mul_sin_bitSpin_mul (b : Bool) (θ : ℝ) :
    QuantumInformation.bitSpin b * Real.sin (QuantumInformation.bitSpin b * θ) = Real.sin θ := by
  cases b <;> simp

private lemma cos_mul_bitSpin (w : ℝ) (b : Bool) :
    Real.cos (w * QuantumInformation.bitSpin b) = Real.cos w := by
  cases b <;> simp

private lemma sum_sin_add_sum_bitSpin {N : ℕ} (s : Finset (Fin N)) (α : ℝ) (w : Fin N → ℝ) :
    (∑ z : Fin N → Bool, Real.sin (α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j))) =
      (2 ^ N : ℝ) * Real.sin α * ∏ j ∈ s, Real.cos (w j) := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty => simp [mul_comm]
  | @insert a s ha ih =>
    set L :=
      ∑ z : Fin N → Bool,
        Real.sin (α + ∑ j ∈ insert a s, w j * QuantumInformation.bitSpin (z j))
    have hflip :
        L =
          ∑ z : Fin N → Bool,
            Real.sin ((α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) -
              w a * QuantumInformation.bitSpin (z a)) := by
      rw [← Equiv.sum_comp (QuantumInformation.bitFlipEquiv a)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_insert ha, QuantumInformation.bitFlipEquiv_apply,
        QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not]
      have hrest :
          (∑ j ∈ s, w j * QuantumInformation.bitSpin (QuantumInformation.bitFlip a z j)) =
            ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hja : j ≠ a := by rintro rfl; exact ha hj
          rw [QuantumInformation.bitFlip_ne z hja]
      rw [hrest]
      exact congrArg Real.sin (by ring)
    have h2L :
        2 * L =
          2 * Real.cos (w a) *
            ∑ z : Fin N → Bool,
              Real.sin (α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) := by
      calc
        2 * L = L + L := two_mul L
        _ = (∑ z : Fin N → Bool,
              Real.sin ((α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) +
                w a * QuantumInformation.bitSpin (z a))) +
            (∑ z : Fin N → Bool,
              Real.sin ((α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) -
                w a * QuantumInformation.bitSpin (z a))) := by
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_insert ha]
          exact congrArg Real.sin (by ring)
        _ = ∑ z : Fin N → Bool,
              2 * Real.cos (w a) *
                Real.sin (α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Real.sin_add, Real.sin_sub, cos_mul_bitSpin]; ring
        _ = 2 * Real.cos (w a) *
              ∑ z : Fin N → Bool,
                Real.sin (α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) := by
          rw [← Finset.mul_sum]
    rw [ih α] at h2L
    rw [Finset.prod_insert ha]
    linarith

private lemma sum_cos_add_sum_bitSpin {N : ℕ} (s : Finset (Fin N)) (α : ℝ) (w : Fin N → ℝ) :
    (∑ z : Fin N → Bool, Real.cos (α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j))) =
      (2 ^ N : ℝ) * Real.cos α * ∏ j ∈ s, Real.cos (w j) := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty => simp [mul_comm]
  | @insert a s ha ih =>
    set L :=
      ∑ z : Fin N → Bool,
        Real.cos (α + ∑ j ∈ insert a s, w j * QuantumInformation.bitSpin (z j))
    have hflip :
        L =
          ∑ z : Fin N → Bool,
            Real.cos ((α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) -
              w a * QuantumInformation.bitSpin (z a)) := by
      rw [← Equiv.sum_comp (QuantumInformation.bitFlipEquiv a)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_insert ha, QuantumInformation.bitFlipEquiv_apply,
        QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not]
      have hrest :
          (∑ j ∈ s, w j * QuantumInformation.bitSpin (QuantumInformation.bitFlip a z j)) =
            ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hja : j ≠ a := by rintro rfl; exact ha hj
          rw [QuantumInformation.bitFlip_ne z hja]
      rw [hrest]
      exact congrArg Real.cos (by ring)
    have h2L :
        2 * L =
          2 * Real.cos (w a) *
            ∑ z : Fin N → Bool,
              Real.cos (α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) := by
      calc
        2 * L = L + L := two_mul L
        _ = (∑ z : Fin N → Bool,
              Real.cos ((α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) +
                w a * QuantumInformation.bitSpin (z a))) +
            (∑ z : Fin N → Bool,
              Real.cos ((α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) -
                w a * QuantumInformation.bitSpin (z a))) := by
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_insert ha]
          exact congrArg Real.cos (by ring)
        _ = ∑ z : Fin N → Bool,
              2 * Real.cos (w a) *
                Real.cos (α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Real.cos_add, Real.cos_sub, cos_mul_bitSpin]; ring
        _ = 2 * Real.cos (w a) *
              ∑ z : Fin N → Bool,
                Real.cos (α + ∑ j ∈ s, w j * QuantumInformation.bitSpin (z j)) := by
          rw [← Finset.mul_sum]
    rw [ih α] at h2L
    rw [Finset.prod_insert ha]
    linarith

/-! ### Closed-Form Level-1 Formulas for $g_k$, $f_{k,l}$, and $F_1$ -/

/-- **Closed-Form Trigonometric Formula for the Level-1 QAOA Single-Qubit Magnetization**: for any
symmetric matrix $\mathbf{A} \in \mathbb{R}^{N \times N}$, vector $\mathbf{b} \in \mathbb{R}^N$,
angles $\gamma, \beta \in \mathbb{R}$, and qubit index $k$,
$g_k(\gamma, \beta) =
-\sin(2\beta)\sin(2b_k\gamma)\prod_{j \ne k} \cos(2A_{k,j}\gamma)$. -/
theorem mlMagExpectation_eq_closed_form {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (b : Fin N → ℝ)
    (γ β : ℝ) (k : Fin N) :
    mlMagExpectation A b γ β k =
      -Real.sin (2 * β) * Real.sin (2 * b k * γ) *
        ∏ j ∈ Finset.univ.erase k, Real.cos (2 * A k j * γ) := by
  rw [mlMagExpectation_def, mlLevelOneState_def, QuantumInformation.qaoaLayer_apply,
    expectationValue_qaoaMixerUnitary, qaoaMixerUnitary_neg_comp_pauliZOp_comp_qaoaMixerUnitary,
    QuantumInformation.expectationValue_add, QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_real_smul,
    expectationValue_pauliZOp_diagPhaseUnitary_initialUniformState, mul_zero, zero_add,
    expectationValue_pauliYOp_diagPhaseUnitary_initialUniformState]
  have hsum :
      (∑ z : Fin N → Bool,
        QuantumInformation.bitSpin (z k) *
          Real.sin (γ * (mlSimplifiedBitObjective A b z -
            mlSimplifiedBitObjective A b (QuantumInformation.bitFlip k z)))) =
        ∑ z : Fin N → Bool,
          Real.sin (-2 * b k * γ +
            ∑ j ∈ Finset.univ.erase k,
              (2 * A k j * γ) * QuantumInformation.bitSpin (z j)) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mlSimplifiedBitObjective_sub_bitFlip hA b k z, bitToBpsk_apply]
    have harg :
        γ * (2 * QuantumInformation.bitSpin (z k) *
          ((∑ j ∈ Finset.univ.erase k, A k j * bitToBpsk z j) - b k)) =
          QuantumInformation.bitSpin (z k) *
            (-2 * b k * γ +
              ∑ j ∈ Finset.univ.erase k,
                (2 * A k j * γ) * QuantumInformation.bitSpin (z j)) := by
      have hmul :
          (∑ j ∈ Finset.univ.erase k, (2 * A k j * γ) * QuantumInformation.bitSpin (z j)) =
            2 * γ * ∑ j ∈ Finset.univ.erase k, A k j * bitToBpsk z j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp [bitToBpsk_apply]; ring
      rw [hmul]; ring
    rw [harg, bitSpin_mul_sin_bitSpin_mul]
  rw [hsum, sum_sin_add_sum_bitSpin]
  have hpow : (2 ^ N : ℝ) ≠ 0 := by positivity
  have hsin_neg : Real.sin (-2 * b k * γ) = -Real.sin (2 * b k * γ) := by
    rw [show -2 * b k * γ = -(2 * b k * γ) by ring, Real.sin_neg]
  rw [hsin_neg]
  field_simp [hpow]

private lemma pauliYOp_comp_pauliZOp_of_ne {N : ℕ} {k l : Fin N} (hkl : k ≠ l) :
    (QuantumInformation.pauliYOp k).comp (QuantumInformation.pauliZOp l) =
      (QuantumInformation.pauliZOp l).comp (QuantumInformation.pauliYOp k) := by
  ext ψ z
  simp only [LinearMap.comp_apply, QuantumInformation.pauliYOp_apply,
    QuantumInformation.pauliZOp_apply, QuantumInformation.bitFlip_ne z hkl.symm]
  ring

private lemma bitSpin_mul_sin_bitSpin_mul_add (b : Bool) (u v : ℝ) :
    QuantumInformation.bitSpin b * Real.sin (QuantumInformation.bitSpin b * u + v) =
      Real.sin u * Real.cos v + QuantumInformation.bitSpin b * (Real.cos u * Real.sin v) := by
  cases b <;> simp [Real.sin_add]; ring

private lemma neg_bitSpin_mul_cos_add (b₁ b₂ : Bool) (u v : ℝ) :
    -(QuantumInformation.bitSpin b₁ * QuantumInformation.bitSpin b₂) *
        Real.cos (QuantumInformation.bitSpin b₁ * u + QuantumInformation.bitSpin b₂ * v) =
      (1 / 2 : ℝ) * (Real.cos (u - v) - Real.cos (u + v)) -
        QuantumInformation.bitSpin b₁ *
          (QuantumInformation.bitSpin b₂ * Real.cos u * Real.cos v) := by
  cases b₁ <;> cases b₂ <;> simp [Real.cos_add, Real.cos_sub] <;> ring

private lemma expectationValue_pauliZOp_comp_pauliYOp_closed {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (b : Fin N → ℝ) (γ : ℝ)
    {k l : Fin N} (hkl : k ≠ l) :
    QuantumInformation.expectationValue
      ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliYOp l))
      (QuantumInformation.diagPhaseUnitary γ (mlSimplifiedBitObjective A b)
        (initialUniformState N)) =
      Real.sin (2 * A k l * γ) * Real.cos (2 * b l * γ) *
        ∏ j ∈ (Finset.univ.erase l).erase k, Real.cos (2 * A l j * γ) := by
  rw [expectationValue_pauliZOp_comp_pauliYOp_diagPhaseUnitary_initialUniformState]
  set S : Finset (Fin N) := (Finset.univ.erase l).erase k
  have hkS : k ∉ S := Finset.notMem_erase k _
  have hkl_erase : k ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩
  let v : (Fin N → Bool) → ℝ := fun z ↦
    -2 * b l * γ + ∑ j ∈ S, (2 * A l j * γ) * QuantumInformation.bitSpin (z j)
  have hv_flip : ∀ z, v (QuantumInformation.bitFlip k z) = v z := fun z ↦ by
    dsimp only [v]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hkS (h ▸ hj)
    rw [QuantumInformation.bitFlip_ne z hjk]
  have hsplit : ∀ z : Fin N → Bool,
      QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l) *
          Real.sin (γ * (mlSimplifiedBitObjective A b z -
            mlSimplifiedBitObjective A b (QuantumInformation.bitFlip l z))) =
        Real.sin (2 * A k l * γ) * Real.cos (v z) +
          QuantumInformation.bitSpin (z k) * (Real.cos (2 * A k l * γ) * Real.sin (v z)) := by
    intro z
    rw [mlSimplifiedBitObjective_sub_bitFlip hA b l z, bitToBpsk_apply]
    have hsum_er :
        (∑ j ∈ Finset.univ.erase l, A l j * bitToBpsk z j) =
          A l k * QuantumInformation.bitSpin (z k) +
            ∑ j ∈ S, A l j * QuantumInformation.bitSpin (z j) := by
      rw [← Finset.add_sum_erase _ _ hkl_erase]
      simp [bitToBpsk_apply, S]
    have hAlk : A l k = A k l := hA.apply k l
    have harg :
        γ * (2 * QuantumInformation.bitSpin (z l) *
          ((∑ j ∈ Finset.univ.erase l, A l j * bitToBpsk z j) - b l)) =
          QuantumInformation.bitSpin (z l) *
            (QuantumInformation.bitSpin (z k) * (2 * A k l * γ) + v z) := by
      rw [hsum_er, hAlk]
      have hsum_s :
          (∑ j ∈ S, (2 * A l j * γ) * QuantumInformation.bitSpin (z j)) =
            2 * γ * ∑ j ∈ S, A l j * QuantumInformation.bitSpin (z j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [v]; rw [hsum_s]; ring
    rw [harg, mul_assoc, bitSpin_mul_sin_bitSpin_mul, bitSpin_mul_sin_bitSpin_mul_add]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hvanish :
      (∑ z : Fin N → Bool,
        QuantumInformation.bitSpin (z k) * (Real.cos (2 * A k l * γ) * Real.sin (v z))) = 0 := by
    have hcomp := Equiv.sum_comp (QuantumInformation.bitFlipEquiv k) (fun z : Fin N → Bool ↦
      QuantumInformation.bitSpin (z k) * (Real.cos (2 * A k l * γ) * Real.sin (v z)))
    have hneg :
        (∑ z : Fin N → Bool,
          QuantumInformation.bitSpin (QuantumInformation.bitFlipEquiv k z k) *
            (Real.cos (2 * A k l * γ) * Real.sin (v (QuantumInformation.bitFlipEquiv k z)))) =
          -(∑ z : Fin N → Bool,
            QuantumInformation.bitSpin (z k) * (Real.cos (2 * A k l * γ) * Real.sin (v z))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_same,
        QuantumInformation.bitSpin_not, hv_flip z, neg_mul]
    linarith
  rw [hvanish, add_zero, ← Finset.mul_sum]
  have hcos_sum : (∑ z : Fin N → Bool, Real.cos (v z)) =
      (2 ^ N : ℝ) * Real.cos (2 * b l * γ) * ∏ j ∈ S, Real.cos (2 * A l j * γ) := by
    simpa [v, show Real.cos (-2 * b l * γ) = Real.cos (2 * b l * γ) by
      rw [show -2 * b l * γ = -(2 * b l * γ) by ring, Real.cos_neg]] using
      sum_cos_add_sum_bitSpin S (-2 * b l * γ) (fun j ↦ 2 * A l j * γ)
  rw [hcos_sum]
  have hpow : (2 ^ N : ℝ) ≠ 0 := by positivity
  field_simp [hpow]

private lemma expectationValue_pauliYOp_comp_pauliYOp_closed {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (b : Fin N → ℝ) (γ : ℝ)
    {k l : Fin N} (hkl : k ≠ l) :
    QuantumInformation.expectationValue
      ((QuantumInformation.pauliYOp k).comp (QuantumInformation.pauliYOp l))
      (QuantumInformation.diagPhaseUnitary γ (mlSimplifiedBitObjective A b)
        (initialUniformState N)) =
      (1 / 2 : ℝ) *
        (Real.cos (2 * (b k - b l) * γ) *
            ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (2 * (A k j - A l j) * γ) -
          Real.cos (2 * (b k + b l) * γ) *
            ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (2 * (A k j + A l j) * γ)) := by
  rw [expectationValue_pauliYOp_comp_pauliYOp_diagPhaseUnitary_initialUniformState _ _ hkl]
  set S : Finset (Fin N) := (Finset.univ.erase k).erase l
  have hkS : k ∉ S := fun hk ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 rfl
  have hlS : l ∉ S := Finset.notMem_erase l _
  have hlk_erase : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩
  have hkl_erase : k ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩
  have hS_comm : (Finset.univ.erase l).erase k = S := by
    ext x; simp [S, Finset.mem_erase, and_comm]
  let u : (Fin N → Bool) → ℝ := fun z ↦
    -2 * b k * γ + ∑ j ∈ S, (2 * A k j * γ) * QuantumInformation.bitSpin (z j)
  let v : (Fin N → Bool) → ℝ := fun z ↦
    -2 * b l * γ + ∑ j ∈ S, (2 * A l j * γ) * QuantumInformation.bitSpin (z j)
  have hu_flip : ∀ z, u (QuantumInformation.bitFlip k z) = u z := fun z ↦ by
    dsimp only [u]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hkS (by subst h; exact hj)
    rw [QuantumInformation.bitFlip_ne z hjk]
  have hv_flip : ∀ z, v (QuantumInformation.bitFlip k z) = v z := fun z ↦ by
    dsimp only [v]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hkS (by subst h; exact hj)
    rw [QuantumInformation.bitFlip_ne z hjk]
  have hdiff : ∀ z : Fin N → Bool,
      γ * (mlSimplifiedBitObjective A b z -
        mlSimplifiedBitObjective A b
          (QuantumInformation.bitFlip l (QuantumInformation.bitFlip k z))) =
        QuantumInformation.bitSpin (z k) * u z + QuantumInformation.bitSpin (z l) * v z := by
    intro z
    set z' := QuantumInformation.bitFlip k z
    have h1 := mlSimplifiedBitObjective_sub_bitFlip hA b k z
    have h2 := mlSimplifiedBitObjective_sub_bitFlip hA b l z'
    have hsum1 :
        (∑ j ∈ Finset.univ.erase k, A k j * bitToBpsk z j) =
          A k l * QuantumInformation.bitSpin (z l) +
            ∑ j ∈ S, A k j * QuantumInformation.bitSpin (z j) := by
      rw [← Finset.add_sum_erase _ _ hlk_erase]
      simp [bitToBpsk_apply, S]
    have hsum2 :
        (∑ j ∈ Finset.univ.erase l, A l j * bitToBpsk z' j) =
          -(A l k * QuantumInformation.bitSpin (z k)) +
            ∑ j ∈ S, A l j * QuantumInformation.bitSpin (z j) := by
      rw [← Finset.add_sum_erase _ _ hkl_erase, hS_comm]
      have hz'k : bitToBpsk z' k = -QuantumInformation.bitSpin (z k) := by
        simp [z', bitToBpsk_apply]
      have hz'S :
          (∑ j ∈ S, A l j * bitToBpsk z' j) = ∑ j ∈ S, A l j * QuantumInformation.bitSpin (z j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjk : j ≠ k := fun h ↦ hkS (h ▸ hj)
          simp [z', bitToBpsk_apply, QuantumInformation.bitFlip_ne z hjk]
      rw [hz'k, hz'S]; ring
    have hz'l : bitToBpsk z' l = QuantumInformation.bitSpin (z l) := by
      simp [z', bitToBpsk_apply, QuantumInformation.bitFlip_ne z hkl.symm]
    have hAlk : A l k = A k l := hA.apply k l
    have hu_mul :
        (∑ j ∈ S, (2 * A k j * γ) * QuantumInformation.bitSpin (z j)) =
          2 * γ * ∑ j ∈ S, A k j * QuantumInformation.bitSpin (z j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hv_mul :
        (∑ j ∈ S, (2 * A l j * γ) * QuantumInformation.bitSpin (z j)) =
          2 * γ * ∑ j ∈ S, A l j * QuantumInformation.bitSpin (z j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsub_eq :
        mlSimplifiedBitObjective A b z -
            mlSimplifiedBitObjective A b (QuantumInformation.bitFlip l z') =
          (mlSimplifiedBitObjective A b z - mlSimplifiedBitObjective A b z') +
            (mlSimplifiedBitObjective A b z' -
              mlSimplifiedBitObjective A b (QuantumInformation.bitFlip l z')) := by
      ring
    rw [hsub_eq, h1, h2, hsum1, hsum2, hz'l, hAlk, bitToBpsk_apply]
    dsimp only [u, v]
    rw [hu_mul, hv_mul]
    ring
  have hrewrite :
      (∑ z : Fin N → Bool,
        -(QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l)) *
          Real.cos (γ * (mlSimplifiedBitObjective A b z -
            mlSimplifiedBitObjective A b
              (QuantumInformation.bitFlip l (QuantumInformation.bitFlip k z))))) =
        ∑ z : Fin N → Bool,
          ((1 / 2 : ℝ) * (Real.cos (u z - v z) - Real.cos (u z + v z)) -
            QuantumInformation.bitSpin (z k) *
              (QuantumInformation.bitSpin (z l) * Real.cos (u z) * Real.cos (v z))) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hdiff z, neg_bitSpin_mul_cos_add]
  rw [hrewrite, Finset.sum_sub_distrib]
  have hvanish :
      (∑ z : Fin N → Bool,
        QuantumInformation.bitSpin (z k) *
          (QuantumInformation.bitSpin (z l) * Real.cos (u z) * Real.cos (v z))) = 0 := by
    have hcomp := Equiv.sum_comp (QuantumInformation.bitFlipEquiv k) (fun z : Fin N → Bool ↦
      QuantumInformation.bitSpin (z k) *
        (QuantumInformation.bitSpin (z l) * Real.cos (u z) * Real.cos (v z)))
    have hneg :
        (∑ z : Fin N → Bool,
          QuantumInformation.bitSpin (QuantumInformation.bitFlipEquiv k z k) *
            (QuantumInformation.bitSpin (QuantumInformation.bitFlipEquiv k z l) *
              Real.cos (u (QuantumInformation.bitFlipEquiv k z)) *
              Real.cos (v (QuantumInformation.bitFlipEquiv k z)))) =
          -(∑ z : Fin N → Bool,
            QuantumInformation.bitSpin (z k) *
              (QuantumInformation.bitSpin (z l) * Real.cos (u z) * Real.cos (v z))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_same,
        QuantumInformation.bitFlip_ne z hkl.symm, QuantumInformation.bitSpin_not, hu_flip z,
        hv_flip z, neg_mul]
    linarith
  rw [hvanish, sub_zero, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsub_sum :
      (∑ z : Fin N → Bool, Real.cos (u z - v z)) =
        (2 ^ N : ℝ) * Real.cos (2 * (b k - b l) * γ) *
          ∏ j ∈ S, Real.cos (2 * (A k j - A l j) * γ) := by
    have hcos_sub :
        (∑ z : Fin N → Bool, Real.cos (u z - v z)) =
          ∑ z : Fin N → Bool,
            Real.cos (-2 * (b k - b l) * γ +
              ∑ j ∈ S, (2 * (A k j - A l j) * γ) * QuantumInformation.bitSpin (z j)) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [u, v]
      have hd :
          (∑ j ∈ S, (2 * (A k j - A l j) * γ) * QuantumInformation.bitSpin (z j)) =
            (∑ j ∈ S, (2 * A k j * γ) * QuantumInformation.bitSpin (z j)) -
              ∑ j ∈ S, (2 * A l j * γ) * QuantumInformation.bitSpin (z j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hd]; exact congrArg Real.cos (by ring)
    rw [hcos_sub]
    simpa [show Real.cos (-2 * (b k - b l) * γ) = Real.cos (2 * (b k - b l) * γ) by
      rw [show -2 * (b k - b l) * γ = -(2 * (b k - b l) * γ) by ring, Real.cos_neg]] using
      sum_cos_add_sum_bitSpin S (-2 * (b k - b l) * γ) (fun j ↦ 2 * (A k j - A l j) * γ)
  have hadd_sum :
      (∑ z : Fin N → Bool, Real.cos (u z + v z)) =
        (2 ^ N : ℝ) * Real.cos (2 * (b k + b l) * γ) *
          ∏ j ∈ S, Real.cos (2 * (A k j + A l j) * γ) := by
    have hcos_add :
        (∑ z : Fin N → Bool, Real.cos (u z + v z)) =
          ∑ z : Fin N → Bool,
            Real.cos (-2 * (b k + b l) * γ +
              ∑ j ∈ S, (2 * (A k j + A l j) * γ) * QuantumInformation.bitSpin (z j)) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [u, v]
      have ha :
          (∑ j ∈ S, (2 * (A k j + A l j) * γ) * QuantumInformation.bitSpin (z j)) =
            (∑ j ∈ S, (2 * A k j * γ) * QuantumInformation.bitSpin (z j)) +
              ∑ j ∈ S, (2 * A l j * γ) * QuantumInformation.bitSpin (z j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [ha]; exact congrArg Real.cos (by ring)
    rw [hcos_add]
    simpa [show Real.cos (-2 * (b k + b l) * γ) = Real.cos (2 * (b k + b l) * γ) by
      rw [show -2 * (b k + b l) * γ = -(2 * (b k + b l) * γ) by ring, Real.cos_neg]] using
      sum_cos_add_sum_bitSpin S (-2 * (b k + b l) * γ) (fun j ↦ 2 * (A k j + A l j) * γ)
  rw [hsub_sum, hadd_sum]
  have hpow : (2 ^ N : ℝ) ≠ 0 := by positivity
  field_simp [hpow]

/-- **Closed-Form Trigonometric Formula for the Level-1 QAOA Two-Qubit Correlation**: for any
symmetric matrix $\mathbf{A} \in \mathbb{R}^{N \times N}$, vector $\mathbf{b} \in \mathbb{R}^N$,
angles $\gamma, \beta \in \mathbb{R}$, and distinct qubit indices $k \ne l$,
$f_{k,l}(\gamma, \beta) =
\cos(2\beta)\sin(2\beta)\sin(2A_{k,l}\gamma)
\left(\cos(2b_l\gamma)\prod_{j \ne k,l}\cos(2A_{l,j}\gamma) +
\cos(2b_k\gamma)\prod_{j \ne k,l}\cos(2A_{k,j}\gamma)\right) +
\frac{1}{2}\sin^2(2\beta)
\left(\cos(2(b_k-b_l)\gamma)\prod_{j \ne k,l}\cos(2(A_{k,j}-A_{l,j})\gamma) -
\cos(2(b_k+b_l)\gamma)\prod_{j \ne k,l}\cos(2(A_{k,j}+A_{l,j})\gamma)\right)$. -/
theorem mlCorrExpectation_eq_closed_form {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (b : Fin N → ℝ)
    (γ β : ℝ) {k l : Fin N} (hkl : k ≠ l) :
    mlCorrExpectation A b γ β k l =
      Real.cos (2 * β) * Real.sin (2 * β) * Real.sin (2 * A k l * γ) *
        (Real.cos (2 * b l * γ) *
            ∏ j ∈ (Finset.univ.erase l).erase k, Real.cos (2 * A l j * γ) +
          Real.cos (2 * b k * γ) *
            ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (2 * A k j * γ)) +
      (1 / 2 : ℝ) * Real.sin (2 * β) ^ 2 *
        (Real.cos (2 * (b k - b l) * γ) *
            ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (2 * (A k j - A l j) * γ) -
          Real.cos (2 * (b k + b l) * γ) *
            ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (2 * (A k j + A l j) * γ)) := by
  set φ := QuantumInformation.diagPhaseUnitary γ (mlSimplifiedBitObjective A b)
    (initialUniformState N)
  have hUinv : (QuantumInformation.qaoaMixerUnitary (n := N) β).comp
      (QuantumInformation.qaoaMixerUnitary (n := N) (-β)) = LinearMap.id := by
    rw [← QuantumInformation.qaoaMixerUnitary_add, add_neg_cancel,
      QuantumInformation.qaoaMixerUnitary_zero]
  have hconj :
      (QuantumInformation.qaoaMixerUnitary (-β)).comp
        (((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l)).comp
          (QuantumInformation.qaoaMixerUnitary β)) =
        ((QuantumInformation.qaoaMixerUnitary (-β)).comp
          ((QuantumInformation.pauliZOp k).comp (QuantumInformation.qaoaMixerUnitary β))).comp
        ((QuantumInformation.qaoaMixerUnitary (-β)).comp
          ((QuantumInformation.pauliZOp l).comp (QuantumInformation.qaoaMixerUnitary β))) := by
    calc (QuantumInformation.qaoaMixerUnitary (-β)).comp
          (((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l)).comp
            (QuantumInformation.qaoaMixerUnitary β))
        = (QuantumInformation.qaoaMixerUnitary (-β)).comp
            ((QuantumInformation.pauliZOp k).comp (LinearMap.id.comp
              ((QuantumInformation.pauliZOp l).comp
                (QuantumInformation.qaoaMixerUnitary β)))) := by
          rw [LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
      _ = (QuantumInformation.qaoaMixerUnitary (-β)).comp
            ((QuantumInformation.pauliZOp k).comp
              (((QuantumInformation.qaoaMixerUnitary β).comp
                (QuantumInformation.qaoaMixerUnitary (-β))).comp
                ((QuantumInformation.pauliZOp l).comp
                  (QuantumInformation.qaoaMixerUnitary β)))) := by rw [hUinv]
      _ = ((QuantumInformation.qaoaMixerUnitary (-β)).comp
            ((QuantumInformation.pauliZOp k).comp (QuantumInformation.qaoaMixerUnitary β))).comp
          ((QuantumInformation.qaoaMixerUnitary (-β)).comp
            ((QuantumInformation.pauliZOp l).comp (QuantumInformation.qaoaMixerUnitary β))) := by
          simp only [LinearMap.comp_assoc]
  rw [mlCorrExpectation_def, mlLevelOneState_def, QuantumInformation.qaoaLayer_apply,
    expectationValue_qaoaMixerUnitary, hconj,
    qaoaMixerUnitary_neg_comp_pauliZOp_comp_qaoaMixerUnitary,
    qaoaMixerUnitary_neg_comp_pauliZOp_comp_qaoaMixerUnitary,
    LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, LinearMap.comp_smul,
    QuantumInformation.expectationValue_add,
    QuantumInformation.expectationValue_add,
    QuantumInformation.expectationValue_add,
    QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_real_smul,
    expectationValue_pauliZOp_comp_pauliZOp_diagPhaseUnitary_initialUniformState γ _ hkl,
    expectationValue_pauliZOp_comp_pauliYOp_closed hA b γ hkl,
    pauliYOp_comp_pauliZOp_of_ne hkl,
    expectationValue_pauliZOp_comp_pauliYOp_closed hA b γ hkl.symm,
    expectationValue_pauliYOp_comp_pauliYOp_closed hA b γ hkl,
    hA.apply l k]
  ring

/-- **Single-Qubit ($N = 1$) Analytical Level-1 QAOA Expectation Formula**: for $N = 1$,
$F_1(\gamma, \beta) = b_0 \sin(2\beta) \sin(2 b_0 \gamma)$. -/
theorem mlLevelOneExpectation_one
    (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ) (γ β : ℝ) :
    mlLevelOneExpectation A b γ β =
      b 0 * Real.sin (2 * β) * Real.sin (2 * b 0 * γ) := by
  have hA : A.IsSymm := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.transpose_apply]
  rw [mlLevelOneExpectation_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
  have h0 : Finset.univ.filter (fun l : Fin 1 ↦ (0 : Fin 1) < l) = ∅ := by decide
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [h0, Finset.sum_empty, mlMagExpectation_eq_closed_form hA b γ β 0, herase,
    Finset.prod_empty]
  ring

/-- **Two-Qubit ($N = 2$) Closed-Form Correlation Formula**: for $N = 2$,
$f_{0,1}(\gamma, \beta) =
\cos(2\beta)\sin(2\beta)\sin(2A_{0,1}\gamma)(\cos(2b_1\gamma) + \cos(2b_0\gamma)) +
\frac{1}{2}\sin^2(2\beta)(\cos(2(b_0-b_1)\gamma) - \cos(2(b_0+b_1)\gamma))$. -/
theorem mlCorrExpectation_two_eq_closed_form
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (γ β : ℝ) :
    mlCorrExpectation A b γ β 0 1 =
      Real.cos (2 * β) * Real.sin (2 * β) * Real.sin (2 * A 0 1 * γ) *
        (Real.cos (2 * b 1 * γ) + Real.cos (2 * b 0 * γ)) +
      (1 / 2 : ℝ) * Real.sin (2 * β) ^ 2 *
        (Real.cos (2 * (b 0 - b 1) * γ) - Real.cos (2 * (b 0 + b 1) * γ)) := by
  let Asym : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, A 0 1], ![A 0 1, 0]]
  have hSymm : Asym.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Asym]
  have hobj : mlSimplifiedBitObjective A b = mlSimplifiedBitObjective Asym b := by
    funext z
    simp only [mlSimplifiedBitObjective_apply, mlSimplifiedBpskObjective_def, Fin.sum_univ_two]
    have h0 : Finset.univ.filter (fun l : Fin 2 ↦ (0 : Fin 2) < l) = {1} := by decide
    have h1 : Finset.univ.filter (fun l : Fin 2 ↦ (1 : Fin 2) < l) = ∅ := by decide
    simp [h0, h1, Asym]
  have hstate : mlLevelOneState A b γ β = mlLevelOneState Asym b γ β := by
    simp only [mlLevelOneState_def, hobj]
  rw [mlCorrExpectation_def, hstate, ← mlCorrExpectation_def,
    mlCorrExpectation_eq_closed_form hSymm b γ β (by decide : (0 : Fin 2) ≠ 1)]
  have he01 : (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ := by decide
  have he10 : (Finset.univ.erase (1 : Fin 2)).erase 0 = ∅ := by decide
  have hA01 : Asym 0 1 = A 0 1 := by simp [Asym]
  simp only [he01, he10, Finset.prod_empty, mul_one, hA01]

/-- **Two-Qubit ($N = 2$) Closed-Form Level-1 QAOA Expectation Formula**: complete trigonometric
evaluation of $F_1(\gamma, \beta)$ for $N = 2$ qubits. -/
theorem mlLevelOneExpectation_two_closed_form
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (γ β : ℝ) :
    mlLevelOneExpectation A b γ β =
      A 0 1 *
        (Real.cos (2 * β) * Real.sin (2 * β) * Real.sin (2 * A 0 1 * γ) *
          (Real.cos (2 * b 1 * γ) + Real.cos (2 * b 0 * γ)) +
        (1 / 2 : ℝ) * Real.sin (2 * β) ^ 2 *
          (Real.cos (2 * (b 0 - b 1) * γ) - Real.cos (2 * (b 0 + b 1) * γ))) +
      Real.sin (2 * β) *
        (b 0 * Real.sin (2 * b 0 * γ) * Real.cos (2 * A 0 1 * γ) +
          b 1 * Real.sin (2 * b 1 * γ) * Real.cos (2 * A 0 1 * γ)) := by
  let Asym : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, A 0 1], ![A 0 1, 0]]
  have hSymm : Asym.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Asym]
  have hobj : mlSimplifiedBitObjective A b = mlSimplifiedBitObjective Asym b := by
    funext z
    simp only [mlSimplifiedBitObjective_apply, mlSimplifiedBpskObjective_def, Fin.sum_univ_two]
    have h0 : Finset.univ.filter (fun l : Fin 2 ↦ (0 : Fin 2) < l) = {1} := by decide
    have h1 : Finset.univ.filter (fun l : Fin 2 ↦ (1 : Fin 2) < l) = ∅ := by decide
    simp [h0, h1, Asym]
  have hstate : mlLevelOneState A b γ β = mlLevelOneState Asym b γ β := by
    simp only [mlLevelOneState_def, hobj]
  have hmag0 : mlMagExpectation A b γ β 0 =
      -Real.sin (2 * β) * Real.sin (2 * b 0 * γ) * Real.cos (2 * A 0 1 * γ) := by
    rw [mlMagExpectation_def, hstate, ← mlMagExpectation_def,
      mlMagExpectation_eq_closed_form hSymm b γ β 0]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hA01 : Asym 0 1 = A 0 1 := by simp [Asym]
    rw [he0, Finset.prod_singleton, hA01]
  have hmag1 : mlMagExpectation A b γ β 1 =
      -Real.sin (2 * β) * Real.sin (2 * b 1 * γ) * Real.cos (2 * A 0 1 * γ) := by
    rw [mlMagExpectation_def, hstate, ← mlMagExpectation_def,
      mlMagExpectation_eq_closed_form hSymm b γ β 1]
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hA10 : Asym 1 0 = A 0 1 := by simp [Asym]
    rw [he1, Finset.prod_singleton, hA10]
  rw [mlLevelOneExpectation_two, mlCorrExpectation_two_eq_closed_form, hmag0, hmag1]
  ring

/-! ### Source Discrepancy Counterexamples for Proposition 3 and Appendix D -/

/-- **Counterexample to the Sign in the Final Line of Appendix D Eq. (D.2)**: on the genuine
1-qubit MIMO system $\mathbf{H} = [[1]], \mathbf{y} = [1]$ ($\mathbf{A} = [[1]], \mathbf{b} = [1]$)
at $\gamma = \beta = \pi/4$, the true expectation value is $F_1(\pi/4, \pi/4) = +1$, refuting the
negated display $-b_0 \sin(2\beta)\sin(2b_0\gamma) = -1$. -/
theorem mlLevelOneExpectation_one_counterexample_appendixD :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of !![(1 : ℝ)]
    let y : Fin 1 → ℝ := ![1]
    let A : Matrix (Fin 1) (Fin 1) ℝ := gramMatrix H
    let b : Fin 1 → ℝ := matchedFilterVec H y
    let γ : ℝ := Real.pi / 4
    let β : ℝ := Real.pi / 4
    mlLevelOneExpectation A b γ β = 1 ∧
      mlLevelOneExpectation A b γ β ≠ -b 0 * Real.sin (2 * β) * Real.sin (2 * b 0 * γ) := by
  dsimp only
  set H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of !![(1 : ℝ)]
  set y : Fin 1 → ℝ := ![1]
  set A : Matrix (Fin 1) (Fin 1) ℝ := gramMatrix H
  set b : Fin 1 → ℝ := matchedFilterVec H y
  have hH00 : H 0 0 = 1 := rfl
  have hb0 : b 0 = 1 := by
    dsimp [b]; rw [matchedFilterVec_apply]; simp [y, hH00]
  have h2 : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have h2' : (2 : ℝ) * 1 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hval : mlLevelOneExpectation A b (Real.pi / 4) (Real.pi / 4) = 1 := by
    rw [mlLevelOneExpectation_one, hb0, h2, h2', Real.sin_pi_div_two]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, hb0, h2, h2', Real.sin_pi_div_two]
  norm_num

/-- **Counterexample to the Unweighted $N = 2$ Display in Proposition 3 item 2**: on the genuine
2-qubit MIMO system $\mathbf{H} = \mathbf{I}_2, \mathbf{y} = (1, 1)$
($\mathbf{A} = \mathbf{I}_2, \mathbf{b} = (1, 1)$) at $\gamma = \beta = \pi/4$, the true expectation
value is $F_1(\pi/4, \pi/4) = +2$, whereas the unweighted display
$A_{1,2} f_{1,2} + \sum_{k=1}^2 g_k$ evaluates to $-2 \ne +2$. -/
theorem mlLevelOneExpectation_two_counterexample_unweighted :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![1, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := gramMatrix H
    let b : Fin 2 → ℝ := matchedFilterVec H y
    let γ : ℝ := Real.pi / 4
    let β : ℝ := Real.pi / 4
    mlLevelOneExpectation A b γ β = 2 ∧
      mlLevelOneExpectation A b γ β ≠
        A 0 1 * mlCorrExpectation A b γ β 0 1 + ∑ k : Fin 2, mlMagExpectation A b γ β k := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := 1
  set y : Fin 2 → ℝ := ![1, 1]
  set A : Matrix (Fin 2) (Fin 2) ℝ := gramMatrix H
  set b : Fin 2 → ℝ := matchedFilterVec H y
  have hSymm : A.IsSymm := isSymm_gramMatrix H
  have hA : A = 1 := by simp [A, gramMatrix_def, H]
  have hb : b = ![1, 1] := by simp [b, matchedFilterVec_def, H, y]
  have hA01 : A 0 1 = 0 := by simp [hA]
  have hA10 : A 1 0 = 0 := by simp [hA]
  have hb0 : b 0 = 1 := by simp [hb]
  have hb1 : b 1 = 1 := by simp [hb]
  have h2 : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have h2' : (2 : ℝ) * 1 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hmag0 : mlMagExpectation A b (Real.pi / 4) (Real.pi / 4) 0 = -1 := by
    rw [mlMagExpectation_eq_closed_form hSymm]
    have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase0, Finset.prod_singleton, hA01, hb0, h2, h2', Real.sin_pi_div_two]
    simp
  have hmag1 : mlMagExpectation A b (Real.pi / 4) (Real.pi / 4) 1 = -1 := by
    rw [mlMagExpectation_eq_closed_form hSymm]
    have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase1, Finset.prod_singleton, hA10, hb1, h2, h2', Real.sin_pi_div_two]
    simp
  have hval : mlLevelOneExpectation A b (Real.pi / 4) (Real.pi / 4) = 2 := by
    rw [mlLevelOneExpectation_two, hmag0, hmag1, hA01, hb0, hb1]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, Fin.sum_univ_two, hmag0, hmag1, hA01]
  norm_num

/-- **Counterexamples to Proposition 3 item 3 (line 597) and Appendix D Eq. (D.8) (line 1005)**:
on the genuine full-rank 3-qubit MIMO system
$\mathbf{H} = [[1, 1, 0], [1, 0, 0], [0, 0, 1]], \mathbf{y} = (0, 1, 0)$ at
$\gamma = \beta = \beta_1 = 0$ with $k' = 0, k = 1, k'' = 2$, the true magnetization is
$g_1(0, 0) = 0$, whereas the line 597 operator product evaluates to
$\langle +^3 | (\sigma_z^{(1)})^2 | +^3 \rangle = +1 \ne 0$ and the Eq. (D.8) operator product
evaluates to $\langle +^3 | \sigma_z^{(1)} \sigma_x^{(1)} \sigma_z^{(1)} | +^3 \rangle = -1
\ne 0$. -/
theorem mlMagExpectation_three_zero_counterexample :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of !![(1 : ℝ), 1, 0; 1, 0, 0; 0, 0, 1]
    let y : Fin 3 → ℝ := ![0, 1, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := gramMatrix H
    let b : Fin 3 → ℝ := matchedFilterVec H y
    let γ : ℝ := 0
    let β : ℝ := 0
    let β₁ : ℝ := 0
    let k' : Fin 3 := 0
    let k : Fin 3 := 1
    let k'' : Fin 3 := 2
    let line597Op : QuantumInformation.QubitSpace 3 →ₗ[ℂ] QuantumInformation.QubitSpace 3 :=
      (zzPhaseGate A k' k γ).adjoint.comp <| (zzPhaseGate A k k'' γ).adjoint.comp <|
      (zPhaseGate b k γ).adjoint.comp <| (QuantumInformation.pauliXRotOp β 0).adjoint.comp <|
      (QuantumInformation.pauliZOp k).comp <| (QuantumInformation.pauliXRotOp β 0).comp <|
      (zPhaseGate b k γ).comp <| (zzPhaseGate A k k'' γ).comp <|
      (zzPhaseGate A k' k γ).adjoint.comp (QuantumInformation.pauliZOp k)
    let eqD8Op : QuantumInformation.QubitSpace 3 →ₗ[ℂ] QuantumInformation.QubitSpace 3 :=
      (zzPhaseGate A k' k γ).adjoint.comp <| (zzPhaseGate A k k'' γ).adjoint.comp <|
      (QuantumInformation.pauliZOp k).comp <| (zPhaseGate b k β).adjoint.comp <|
      (QuantumInformation.pauliXOp k).comp <| (zPhaseGate b k β₁).comp <|
      (zzPhaseGate A k k'' γ).comp <|
      (zzPhaseGate A k' k γ).adjoint.comp (QuantumInformation.pauliZOp k)
    let line597Expr : ℂ := inner ℂ (initialUniformState 3) (line597Op (initialUniformState 3))
    let eqD8Expr : ℂ := inner ℂ (initialUniformState 3) (eqD8Op (initialUniformState 3))
    mlMagExpectation A b γ β k = 0 ∧ line597Expr = 1 ∧ eqD8Expr = -1 ∧
      line597Expr ≠ (mlMagExpectation A b γ β k : ℂ) ∧
      eqD8Expr ≠ (mlMagExpectation A b γ β k : ℂ) := by
  intro H y A b γ β β₁ k' k k'' line597Op eqD8Op line597Expr eqD8Expr
  have hSymm : A.IsSymm := isSymm_gramMatrix H
  have h0 : mlMagExpectation A b γ β k = 0 := by
    rw [mlMagExpectation_eq_closed_form hSymm]; simp [γ, β]
  have hzz0 : ∀ i j : Fin 3, zzPhaseGate A i j 0 = LinearMap.id :=
    fun i j ↦ by ext ψ z; simp [zzPhaseGate_apply]
  have hz0 : ∀ i : Fin 3, zPhaseGate b i 0 = LinearMap.id :=
    fun i ↦ by ext ψ z; simp [zPhaseGate_apply]
  have hx0 : ∀ i : Fin 3, QuantumInformation.pauliXRotOp 0 i = LinearMap.id :=
    fun i ↦ by ext ψ z; simp [QuantumInformation.pauliXRotOp_def]
  have hnorm : inner ℂ (initialUniformState 3) (initialUniformState 3) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, (isNormalizedState_initialUniformState 3).norm_eq_one]; simp
  have h597 : line597Expr = 1 := by
    have hzz_sq : (QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp k)
        (initialUniformState 3) = initialUniformState 3 := by
      ext z; simp
    dsimp only [line597Expr, line597Op, γ, β]
    simp only [hzz0, hz0, hx0, LinearMap.adjoint_id, LinearMap.id_comp, hzz_sq, hnorm]
  have hD8 : eqD8Expr = -1 := by
    have hzxz : ((QuantumInformation.pauliZOp k).comp ((QuantumInformation.pauliXOp k).comp
        (QuantumInformation.pauliZOp k))) (initialUniformState 3) = -initialUniformState 3 := by
      ext z
      simp only [LinearMap.comp_apply, QuantumInformation.pauliZOp_apply,
        QuantumInformation.pauliXOp_apply, PiLp.neg_apply, initialUniformState_apply]
      rw [QuantumInformation.bitFlip_same]
      cases z k <;> simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
    dsimp only [eqD8Expr, eqD8Op, γ, β, β₁]
    simp only [hzz0, hz0, LinearMap.adjoint_id, LinearMap.id_comp, hzxz, inner_neg_right, hnorm]
  exact ⟨h0, h597, hD8, by rw [h597, h0]; norm_num, by rw [hD8, h0]; norm_num⟩

private lemma pauliXRotOp_initialUniformState {N : ℕ} (β : ℝ) (k : Fin N) :
    QuantumInformation.pauliXRotOp β k (initialUniformState N) =
      Complex.exp (-Complex.I * (β : ℂ)) • initialUniformState N := by
  rw [QuantumInformation.pauliXRotOp_def, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, pauliXOp_initialUniformState, ← sub_smul]
  congr 1
  have harg : -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp [sub_eq_add_neg, mul_comm]

private lemma expectationValue_zz_diagPhaseUnitary_const_smul_initialUniformState {N : ℕ}
    (γ : ℝ) (f : (Fin N → Bool) → ℝ) (k l : Fin N) (hkl : k ≠ l)
    (c : ℂ) (ψ : QuantumInformation.QubitSpace N)
    (hψ : ψ = QuantumInformation.diagPhaseUnitary γ f (c • initialUniformState N)) :
    QuantumInformation.expectationValue
      ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l)) ψ = 0 := by
  subst hψ
  have hdiag : (QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l) =
      QuantumInformation.diagBasisOp
        (fun z ↦ QuantumInformation.bitSpin (z k) * QuantumInformation.bitSpin (z l)) := by
    rw [QuantumInformation.pauliZOp_eq_diagBasisOp, QuantumInformation.pauliZOp_eq_diagBasisOp,
      QuantumInformation.diagBasisOp_comp]
    rfl
  rw [hdiag, QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  have hbp : ∀ z, QuantumInformation.bornProb
      (QuantumInformation.diagPhaseUnitary γ f (c • initialUniformState N)) z =
      ‖c‖ ^ 2 * (1 / (2 ^ N : ℝ)) := fun z ↦ by
    rw [QuantumInformation.bornProb_diagPhaseUnitary, QuantumInformation.bornProb_apply,
      PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← QuantumInformation.bornProb_apply,
      bornProb_initialUniformState]
  simp_rw [hbp, ← Finset.sum_mul, sum_bitSpin_mul_bitSpin_eq_zero hkl, zero_mul]

/-- **Counterexample to the Eq. (D.7) Gate Ordering in Proposition 3 item 3**: on the genuine
full-rank 3-qubit MIMO system $\mathbf{H} = [[1, 1, 0], [1, 0, 0], [0, 0, 1]]$,
$\mathbf{y} = (0, 1, 0)$ ($\mathbf{A} = [[2, 1, 0], [1, 1, 0], [0, 0, 1]]$,
$\mathbf{b} = (1, 0, 0)$) at $\gamma = \pi / 4, \beta = \pi / 8$, forming $\langle +^3 |
U_2^\dagger U_1^\dagger U_0^\dagger \sigma_z^{(0)}\sigma_z^{(1)} U_0 U_1 U_2 | +^3 \rangle$ with
$U_k(\gamma, \beta) = (\prod_{l > k} U(A_{k,l}, \gamma)) U(b_k, \gamma) U(k, \beta)$ gives $0$,
whereas the true level-1 correlation is $f_{0,1}(\pi/4, \pi/8) = 1 / 2 \ne 0$. -/
theorem mlCorrExpectation_eq_D7_counterexample :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of !![(1 : ℝ), 1, 0; 1, 0, 0; 0, 0, 1]
    let y : Fin 3 → ℝ := ![0, 1, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := gramMatrix H
    let b : Fin 3 → ℝ := matchedFilterVec H y
    let γ : ℝ := Real.pi / 4
    let β : ℝ := Real.pi / 8
    let Uk : Fin 3 → QuantumInformation.QubitSpace 3 →ₗ[ℂ] QuantumInformation.QubitSpace 3 :=
      fun k ↦
        ((((List.finRange 3).filter (fun l ↦ decide (k < l))).map
            (fun l ↦ zzPhaseGate A k l γ)).foldr LinearMap.comp LinearMap.id).comp
          ((zPhaseGate b k γ).comp (QuantumInformation.pauliXRotOp β k))
    let d7CorrExpr : ℝ := QuantumInformation.expectationValue
      ((QuantumInformation.pauliZOp 0).comp (QuantumInformation.pauliZOp 1))
      (Uk 0 (Uk 1 (Uk 2 (initialUniformState 3))))
    mlCorrExpectation A b γ β 0 1 = 1 / 2 ∧ d7CorrExpr = 0 ∧
      mlCorrExpectation A b γ β 0 1 ≠ d7CorrExpr := by
  intro H y A b γ β Uk d7CorrExpr
  have hSymm : A.IsSymm := isSymm_gramMatrix H
  have hH : H 0 0 = 1 ∧ H 0 1 = 1 ∧ H 0 2 = 0 ∧ H 1 0 = 1 ∧ H 1 1 = 0 ∧ H 1 2 = 0 ∧
      H 2 0 = 0 ∧ H 2 1 = 0 ∧ H 2 2 = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hy : y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hA01 : A 0 1 = 1 := by dsimp [A]; rw [gramMatrix_apply]; simp [Fin.sum_univ_three, hH]
  have hA12 : A 1 2 = 0 := by dsimp [A]; rw [gramMatrix_apply]; simp [Fin.sum_univ_three, hH]
  have hA02 : A 0 2 = 0 := by dsimp [A]; rw [gramMatrix_apply]; simp [Fin.sum_univ_three, hH]
  have hb0 : b 0 = 1 := by dsimp [b]; rw [matchedFilterVec_apply]; simp [Fin.sum_univ_three, hH, hy]
  have hb1 : b 1 = 0 := by dsimp [b]; rw [matchedFilterVec_apply]; simp [Fin.sum_univ_three, hH, hy]
  have hb2 : b 2 = 0 := by dsimp [b]; rw [matchedFilterVec_apply]; simp [Fin.sum_univ_three, hH, hy]
  have htrue : mlCorrExpectation A b γ β 0 1 = 1 / 2 := by
    rw [mlCorrExpectation_eq_closed_form hSymm b γ β (by decide : (0 : Fin 3) ≠ 1)]
    have he10 : (Finset.univ.erase (1 : Fin 3)).erase 0 = {2} := by decide
    have he01 : (Finset.univ.erase (0 : Fin 3)).erase 1 = {2} := by decide
    have h2b : 2 * β = Real.pi / 4 := by dsimp [β]; ring
    have h2g : 2 * γ = Real.pi / 2 := by dsimp [γ]; ring
    rw [he10, he01, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_singleton, hA01, hA12, hA02, hb0, hb1]
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, add_zero, sub_zero]
    rw [h2b, h2g, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hU2 : Uk 2 (initialUniformState 3) =
      Complex.exp (-Complex.I * (β : ℂ)) • initialUniformState 3 := by
    have hfilt2 : (List.finRange 3).filter (fun l : Fin 3 ↦ decide ((2 : Fin 3) < l)) = [] := by
      decide
    have hz2 : zPhaseGate b 2 γ = LinearMap.id := by
      ext ψ z; simp [zPhaseGate_apply, zPhasePot_apply, hb2]
    dsimp only [Uk]
    rw [hfilt2, List.map_nil, List.foldr_nil, hz2, LinearMap.id_comp, LinearMap.id_comp,
      pauliXRotOp_initialUniformState]
  have hU1 : Uk 1 (Uk 2 (initialUniformState 3)) =
      (Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * (β : ℂ))) •
        initialUniformState 3 := by
    have hfilt1 : (List.finRange 3).filter (fun l : Fin 3 ↦ decide ((1 : Fin 3) < l)) = [2] := by
      decide
    have hz1 : zPhaseGate b 1 γ = LinearMap.id := by
      ext ψ z; simp [zPhaseGate_apply, zPhasePot_apply, hb1]
    have hzz12 : zzPhaseGate A 1 2 γ = LinearMap.id := by
      ext ψ z; simp [zzPhaseGate_apply, zzPhasePot_apply, hA12]
    dsimp only [Uk]
    rw [hU2, hfilt1, List.map_singleton, List.foldr_cons, List.foldr_nil, hzz12, hz1]
    simp only [LinearMap.comp_id, LinearMap.id_comp, map_smul,
      pauliXRotOp_initialUniformState, smul_smul]
  have hU0 : Uk 0 (Uk 1 (Uk 2 (initialUniformState 3))) =
      QuantumInformation.diagPhaseUnitary γ (fun z ↦
        zzPhasePot A 0 1 z + zzPhasePot A 0 2 z + zPhasePot b 0 z)
        ((Complex.exp (-Complex.I * (β : ℂ)) *
          (Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * (β : ℂ)))) •
            initialUniformState 3) := by
    have hfilt0 :
        (List.finRange 3).filter (fun l : Fin 3 ↦ decide ((0 : Fin 3) < l)) = [1, 2] := by
      decide
    dsimp only [Uk]
    rw [hU1, hfilt0, List.map_cons, List.map_singleton, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, LinearMap.comp_id]
    simp only [LinearMap.comp_apply, map_smul, smul_smul, pauliXRotOp_initialUniformState,
      zPhaseGate_def, zzPhaseGate_def]
    rw [← LinearMap.comp_apply (f := QuantumInformation.diagPhaseUnitary γ (zzPhasePot A 0 2)),
      ← QuantumInformation.diagPhaseUnitary_add_right,
      ← LinearMap.comp_apply (f := QuantumInformation.diagPhaseUnitary γ (zzPhasePot A 0 1)),
      ← QuantumInformation.diagPhaseUnitary_add_right, mul_assoc]
    congr 3
    funext z; simp [add_assoc]
  have hd7 : d7CorrExpr = 0 :=
    expectationValue_zz_diagPhaseUnitary_const_smul_initialUniformState γ _ 0 1 (by decide) _ _ hU0
  refine ⟨htrue, hd7, ?_⟩
  rw [htrue, hd7]
  norm_num

end Papers.arxiv_2107_05020
