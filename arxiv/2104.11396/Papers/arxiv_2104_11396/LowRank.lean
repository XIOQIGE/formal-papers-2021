module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2104_11396.Defs

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Rank CP Compression: Scalar-Multiple Elimination, CP-ALS, and Fidelity Estimation

This module formalizes Section 4 of `arXiv:2104.11396v1` in `namespace Papers.arxiv_2104_11396`
under standard Lean axioms: (1) direct scalar-multiple elimination (`cpTerm`, `cpCosAngle`,
`norm_cpCosAngle_eq_one_iff`, `directElimination`); (2) alternating least squares (`CP-ALS`:
`modeMatricize`, `alsKhatriRao`, `alsObjective`, `alsGamma`, `alsMTTKRP_cpEval`, normal-equation
optimality, `cpAlsStep`, `cpAlsSweep`, `alsObjective_cpAlsSweep_strict_witness`); and (3) CP
inner-product, Frobenius-norm, and fidelity identities (`fidelityEstimator`, `cpInnerMatrix`,
`stateFidelity_cpEval`, `norm_cpEval`, `cpInner_sq_ne_stateFidelity_counterexample`).

## Main declarations

- `Papers.arxiv_2104_11396.cpTerm`, `Papers.arxiv_2104_11396.cpCosAngle`,
  `Papers.arxiv_2104_11396.norm_cpCosAngle_eq_one_iff`,
  `Papers.arxiv_2104_11396.directElimination`
- `Papers.arxiv_2104_11396.modeMatricize`, `Papers.arxiv_2104_11396.alsKhatriRao`,
  `Papers.arxiv_2104_11396.alsObjective`, `Papers.arxiv_2104_11396.alsGamma`,
  `Papers.arxiv_2104_11396.alsMTTKRP_cpEval`, `Papers.arxiv_2104_11396.cpAlsModeUpdate`,
  `Papers.arxiv_2104_11396.cpAlsStep`, `Papers.arxiv_2104_11396.cpAlsSweep`,
  `Papers.arxiv_2104_11396.alsObjective_cpAlsSweep_strict_witness`
- `Papers.arxiv_2104_11396.fidelityEstimator`, `Papers.arxiv_2104_11396.cpInnerMatrix`,
  `Papers.arxiv_2104_11396.sum_cpInnerMatrix_eq_inner`,
  `Papers.arxiv_2104_11396.stateFidelity_cpEval`, `Papers.arxiv_2104_11396.norm_cpEval`,
  `Papers.arxiv_2104_11396.cpInner_sq_ne_stateFidelity_counterexample`

## Source correspondence

- `low-rank.tex`: `cpTerm`, `cpCosAngle`, `cpCosAngle_cpTerm`,
  `norm_cpCosAngle_eq_one_iff`, `add_eq_smul_of_norm_cpCosAngle_eq_one`, `directElimination`,
  `cpEval_directElimination`, `norm_cpCosAngle_directElimination_ne_one`,
  `directEliminationRank_lt_of_collinear`.
- `low-rank.tex`:
  `modeMatricize`, `alsKhatriRao`, `modeMatricize_cpEval`, `alsObjective`, `alsGamma`,
  `conjTranspose_alsKhatriRao_mul_self`, `alsMTTKRP_cpEval`, `alsObjective_update_le_iff_normalEq`,
  `cpAlsModeUpdate`, `cpAlsStep`, `cpAlsSweep`, `alsObjective_cpAlsSweep_le`,
  `alsObjective_cpAlsSweep_strict_witness`.
- `low-rank.tex`: `fidelityEstimator`, `cpInnerMatrix`, `sum_cpInnerMatrix_eq_inner`,
  `stateFidelity_cpEval`, `localFidelity_eq_cpInnerMatrix`, `norm_cpEval`,
  `cpInner_sq_ne_stateFidelity_counterexample`.

## Formalization Notes

- In `low-rank.tex` (`low-rank.tex:165,169`,
  eqs. `\label{eq:normal}`–`\label{eq:hadamard}`), the prose contains matrix-dimension typos:
  for compression rank $s$ ($B^{(j)} \in \mathbb{C}^{2 \times s}$), it writes
  $P^{(i)} \in \mathbb{C}^{2^{n-1} \times r}$ (`low-rank.tex:165`, with an undefined symbol $r$)
  and $\Gamma^{(i)} \in \mathbb{C}^{R \times R}$ (`low-rank.tex:169`, using the input rank $R$),
  whereas the actual dimensions are $P^{(i)} \in \mathbb{C}^{2^{n-1} \times s}$ (`alsKhatriRao`)
  and $\Gamma^{(i)} \in \mathbb{C}^{s \times s}$ (`alsGamma`).
- In `low-rank.tex` (`low-rank.tex:231-235`),
  the displayed formula omits complex modulus bars around
  $e^T (\bigast_j B^{(j)T} A^{(j)\dagger}) e$. Here `stateFidelity_cpEval` proves the
  modulus-squared identity and `cpInner_sq_ne_stateFidelity_counterexample` shows that on
  normalized 1-qubit rank-1 states the un-modulused square can equal $-1 \ne 1$.
-/

public section
namespace Papers.arxiv_2104_11396
open QuantumInformation
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Direct elimination of scalar multiples -/

/-- The $p$-th rank-$1$ product state term $\bigotimes_{i=1}^n a_p^{(i)}$ of $A$. -/
noncomputable def cpTerm {n R : ℕ} (A : CPFactorData n R) (p : Fin R) : QubitSpace n :=
  pureQubitState (fun i b ↦ A i b p)
theorem cpTerm_def {n R : ℕ} (A : CPFactorData n R) (p : Fin R) :
    cpTerm A p = pureQubitState (fun i b ↦ A i b p) := by rw [cpTerm]
@[simp, grind =] theorem cpTerm_apply {n R : ℕ} (A : CPFactorData n R) (p : Fin R)
    (x : Fin n → Bool) : (cpTerm A p).ofLp x = ∏ i : Fin n, A i (x i) p := by
  rw [cpTerm_def, pureQubitState_apply]
/-- Evaluating a CP representation sums its $R$ rank-$1$ column terms `cpTerm A p`. -/
theorem cpEval_eq_sum_cpTerm {n R : ℕ} (A : CPFactorData n R) :
    cpEval A = ∑ p : Fin R, cpTerm A p := by
  rw [cpEval_def]; exact Finset.sum_congr rfl fun p _ ↦ (cpTerm_def A p).symm

/-- Complex cosine angle $\frac{\langle \psi_p | \psi_q \rangle}{\|\psi_p\| \cdot \|\psi_q\|}$. -/
noncomputable def cpCosAngle {n : ℕ} (ψp ψq : QubitSpace n) : ℂ :=
  ⟪ψp, ψq⟫_ℂ / ((‖ψp‖ : ℂ) * (‖ψq‖ : ℂ))
theorem cpCosAngle_def {n : ℕ} (ψp ψq : QubitSpace n) :
    cpCosAngle ψp ψq = ⟪ψp, ψq⟫_ℂ / ((‖ψp‖ : ℂ) * (‖ψq‖ : ℂ)) := by rw [cpCosAngle]
/-- Factored $\mathcal{O}(n)$ evaluation of `cpCosAngle` between two column terms of $A$. -/
theorem cpCosAngle_cpTerm {n R : ℕ} (A : CPFactorData n R) (p q : Fin R) :
    cpCosAngle (cpTerm A p) (cpTerm A q) =
      (∏ i : Fin n, ∑ x : Bool, starRingEnd ℂ (A i x p) * A i x q) /
        (((∏ i : Fin n, Real.sqrt (∑ x : Bool, ‖A i x p‖ ^ 2) : ℝ) : ℂ) *
          ((∏ i : Fin n, Real.sqrt (∑ x : Bool, ‖A i x q‖ ^ 2) : ℝ) : ℂ)) := by
  rw [cpCosAngle_def, cpTerm_def, cpTerm_def, inner_pureQubitState, norm_pureQubitState,
    norm_pureQubitState]

private lemma norm_cpCosAngle_comm {n : ℕ} (ψp ψq : QubitSpace n) :
    ‖cpCosAngle ψp ψq‖ = ‖cpCosAngle ψq ψp‖ := by
  rw [show cpCosAngle ψq ψp = star (cpCosAngle ψp ψq) by
    rw [cpCosAngle_def, cpCosAngle_def, star_div₀]
    exact congrArg₂ _ (inner_conj_symm ψq ψp).symm (by simp [mul_comm]), norm_star]
private lemma ne_zero_of_norm_cpCosAngle_eq_one {n : ℕ} {ψp ψq : QubitSpace n}
    (h : ‖cpCosAngle ψp ψq‖ = 1) : ψp ≠ 0 ∧ ψq ≠ 0 := by
  constructor <;> intro h0 <;> subst h0 <;> simp [cpCosAngle_def] at h

/-- Explicit scalar-multiple formula when `‖cpCosAngle ψp ψq‖ = 1`. -/
theorem eq_smul_of_norm_cpCosAngle_eq_one {n : ℕ} {ψp ψq : QubitSpace n}
    (h : ‖cpCosAngle ψp ψq‖ = 1) :
    ψq = ((cpCosAngle ψp ψq * (‖ψq‖ : ℂ)) / (‖ψp‖ : ℂ)) • ψp := by
  obtain ⟨hp, hq⟩ := ne_zero_of_norm_cpCosAngle_eq_one h
  have hp_c : (‖ψp‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  have hq_c : (‖ψq‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)
  set c : ℂ := (cpCosAngle ψp ψq * (‖ψq‖ : ℂ)) / (‖ψp‖ : ℂ)
  have hc_mul : c * (‖ψp‖ : ℂ) ^ 2 = ⟪ψp, ψq⟫_ℂ := by dsimp [c]; rw [cpCosAngle_def]; field_simp
  have horth : ⟪ψp, ψq - c • ψp⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ⟪ψp, ψq⟫_ℂ - c * (‖ψp‖ : ℂ) ^ 2 = 0; rw [hc_mul, sub_self]
  have hnorm_c : ‖c‖ * ‖ψp‖ = ‖ψq‖ := by
    dsimp [c]; rw [norm_div, norm_mul, h, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    exact div_mul_cancel₀ ‖ψq‖ (norm_ne_zero_iff.mpr hp)
  have hzero : ⟪ψq - c • ψp, ψq - c • ψp⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, horth, mul_zero, sub_zero, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hqp : ⟪ψq, ψp⟫_ℂ = star c * (‖ψp‖ : ℂ) ^ 2 := by
      rw [← inner_conj_symm ψq ψp, ← hc_mul]; simp [mul_comm]
    have hconj : c * star c = (‖c‖ : ℂ) ^ 2 := by
      simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj c
    change (‖ψq‖ : ℂ) ^ 2 - c * ⟪ψq, ψp⟫_ℂ = 0
    rw [hqp, ← mul_assoc, hconj, show (‖c‖ : ℂ) ^ 2 * (‖ψp‖ : ℂ) ^ 2 =
      ((‖c‖ * ‖ψp‖ : ℝ) : ℂ) ^ 2 by push_cast; ring, hnorm_c, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Exact collinearity characterization: for nonzero states $\psi_p, \psi_q$,
`‖cpCosAngle ψp ψq‖ = 1` holds if and only if $\psi_q$ is a scalar multiple of $\psi_p$. -/
theorem norm_cpCosAngle_eq_one_iff {n : ℕ} {ψp ψq : QubitSpace n}
    (hψp : ψp ≠ 0) (hψq : ψq ≠ 0) :
    ‖cpCosAngle ψp ψq‖ = 1 ↔ ∃ c : ℂ, ψq = c • ψp := by
  refine ⟨fun h ↦ ⟨_, eq_smul_of_norm_cpCosAngle_eq_one h⟩, fun ⟨c, hc_eq⟩ ↦ ?_⟩
  subst hc_eq; have hc : c ≠ 0 := fun hc0 ↦ hψq (by simp [hc0])
  rw [cpCosAngle_def, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_smul, norm_div, norm_mul,
    norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  change (‖c‖ * ‖((‖ψp‖ : ℂ) ^ 2)‖) / (‖ψp‖ * (‖c‖ * ‖ψp‖)) = 1
  rw [show ‖((‖ψp‖ : ℂ) ^ 2)‖ = ‖ψp‖ ^ 2 by simp]
  field_simp [(norm_pos_iff.mpr hψp).ne', (norm_pos_iff.mpr hc).ne']

/-- Exact scalar-multiple combination law for `ψp + ψq` when `‖cpCosAngle ψp ψq‖ = 1`. -/
theorem add_eq_smul_of_norm_cpCosAngle_eq_one {n : ℕ} {ψp ψq : QubitSpace n}
    (h : ‖cpCosAngle ψp ψq‖ = 1) :
    ψp + ψq = (1 + (cpCosAngle ψp ψq * (‖ψq‖ : ℂ)) / (‖ψp‖ : ℂ)) • ψp := by
  conv_lhs => rw [eq_smul_of_norm_cpCosAngle_eq_one h]
  rw [add_smul, one_smul]

private lemma collinear_of_smul_right {n : ℕ} {u v : QubitSpace n} {d : ℂ}
    (h : ‖cpCosAngle u (d • v)‖ = 1) : ‖cpCosAngle u v‖ = 1 := by
  obtain ⟨hu, hdv⟩ := ne_zero_of_norm_cpCosAngle_eq_one h
  have hd : d ≠ 0 := fun h0 ↦ hdv (by simp [h0])
  obtain ⟨k, hk⟩ := (norm_cpCosAngle_eq_one_iff hu hdv).mp h
  exact (norm_cpCosAngle_eq_one_iff hu fun h0 ↦ hdv (by simp [h0])).mpr
    ⟨d⁻¹ * k, by rw [← smul_smul, ← hk, inv_smul_smul₀ hd]⟩
private lemma collinear_of_smul_left {n : ℕ} {u v : QubitSpace n} {d : ℂ}
    (h : ‖cpCosAngle (d • u) v‖ = 1) : ‖cpCosAngle u v‖ = 1 := by
  rw [norm_cpCosAngle_comm] at h ⊢; exact collinear_of_smul_right h
private def scaleFactorVec {n : ℕ} [NeZero n] (c : ℂ) (a : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  fun i b ↦ if i = ⟨0, NeZero.pos n⟩ then c * a i b else a i b
@[simp] private lemma pureQubitState_scaleFactorVec {n : ℕ} [NeZero n] (c : ℂ)
    (a : Fin n → Bool → ℂ) : pureQubitState (scaleFactorVec c a) = c • pureQubitState a := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  ext x; rw [pureQubitState_apply, PiLp.smul_apply, smul_eq_mul, pureQubitState_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [scaleFactorVec, i₀, ↓reduceIte, mul_assoc]; congr 2
  exact Finset.prod_congr rfl fun i hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)

/-- Converts a rank-$R$ CP factor-matrix tuple into its list of $R$ column factor tuples. -/
def cpToFactorList {n R : ℕ} (A : CPFactorData n R) : List (Fin n → Bool → ℂ) :=
  List.ofFn fun r : Fin R ↦ fun i b ↦ A i b r
theorem cpToFactorList_def {n R : ℕ} (A : CPFactorData n R) :
    cpToFactorList A = List.ofFn fun r : Fin R ↦ fun i b ↦ A i b r := by rw [cpToFactorList]
private def cpOfFactorList {n : ℕ} (L : List (Fin n → Bool → ℂ)) : CPFactorData n L.length :=
  fun i ↦ Matrix.of fun b (r : Fin L.length) ↦ L[r] i b
@[simp] private lemma length_cpToFactorList {n R : ℕ} (A : CPFactorData n R) :
    (cpToFactorList A).length = R := by simp [cpToFactorList_def]
private lemma cpEval_cpOfFactorList {n : ℕ} (L : List (Fin n → Bool → ℂ)) :
    cpEval (cpOfFactorList L) = (L.map pureQubitState).sum := by
  rw [cpEval_def, ← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [cpOfFactorList]
private lemma sum_map_pureQubitState_cpToFactorList {n R : ℕ} (A : CPFactorData n R) :
    ((cpToFactorList A).map pureQubitState).sum = cpEval A := by
  rw [cpEval_def, cpToFactorList_def, List.map_ofFn]; exact List.sum_ofFn
private noncomputable def collinearCoeff {n : ℕ} (a b : Fin n → Bool → ℂ) : ℂ :=
  (cpCosAngle (pureQubitState a) (pureQubitState b) * (‖pureQubitState b‖ : ℂ)) /
    (‖pureQubitState a‖ : ℂ)
private noncomputable def directElimPred {n : ℕ} (a b : Fin n → Bool → ℂ) : Bool :=
  @decide (‖cpCosAngle (pureQubitState a) (pureQubitState b)‖ = 1) (Classical.propDecidable _)
@[simp] private lemma directElimPred_eq_true_iff {n : ℕ} (a b : Fin n → Bool → ℂ) :
    directElimPred a b = true ↔ ‖cpCosAngle (pureQubitState a) (pureQubitState b)‖ = 1 := by
  simp [directElimPred]
private noncomputable def insertCollinear {n : ℕ} [NeZero n] (a : Fin n → Bool → ℂ) :
    List (Fin n → Bool → ℂ) → List (Fin n → Bool → ℂ)
  | [] => [a]
  | b :: rest =>
      if directElimPred b a then scaleFactorVec (1 + collinearCoeff b a) b :: rest
      else b :: insertCollinear a rest
/-- List-level direct elimination of collinear rank-$1$ CP terms. -/
noncomputable def directEliminationList {n : ℕ} [NeZero n] :
    List (Fin n → Bool → ℂ) → List (Fin n → Bool → ℂ)
  | [] => []
  | a :: tl => insertCollinear a (directEliminationList tl)
private lemma sum_pureQubitState_insertCollinear {n : ℕ} [NeZero n] (a : Fin n → Bool → ℂ) :
    ∀ M : List (Fin n → Bool → ℂ), ((insertCollinear a M).map pureQubitState).sum =
      pureQubitState a + (M.map pureQubitState).sum
  | [] => by simp [insertCollinear]
  | b :: rest => by
      simp only [insertCollinear]; split_ifs with h
      · simp only [List.map_cons, List.sum_cons, pureQubitState_scaleFactorVec, collinearCoeff]
        rw [← add_eq_smul_of_norm_cpCosAngle_eq_one ((directElimPred_eq_true_iff b a).mp h)]; abel
      · simp only [List.map_cons, List.sum_cons, sum_pureQubitState_insertCollinear a rest]; abel
private lemma sum_pureQubitState_directEliminationList {n : ℕ} [NeZero n] :
    ∀ L : List (Fin n → Bool → ℂ),
      ((directEliminationList L).map pureQubitState).sum = (L.map pureQubitState).sum
  | [] => by simp [directEliminationList]
  | a :: tl => by simp [directEliminationList, sum_pureQubitState_insertCollinear,
      sum_pureQubitState_directEliminationList tl]
private lemma insertCollinear_eq_append_or_length_le {n : ℕ} [NeZero n] (a : Fin n → Bool → ℂ) :
    ∀ M : List (Fin n → Bool → ℂ),
      insertCollinear a M = M ++ [a] ∨ (insertCollinear a M).length ≤ M.length
  | [] => Or.inl rfl
  | b :: rest => by
      simp only [insertCollinear]; split_ifs with h
      · exact Or.inr (by simp)
      · exact (insertCollinear_eq_append_or_length_le a rest).imp (by intro e; simp [e])
          Nat.succ_le_succ
private lemma length_insertCollinear_le {n : ℕ} [NeZero n] (a : Fin n → Bool → ℂ)
    (M : List (Fin n → Bool → ℂ)) : (insertCollinear a M).length ≤ M.length + 1 := by
  rcases insertCollinear_eq_append_or_length_le a M with heq | hle <;> [simp [heq]; omega]
private lemma length_directEliminationList_le {n : ℕ} [NeZero n] :
    ∀ L : List (Fin n → Bool → ℂ), (directEliminationList L).length ≤ L.length
  | [] => by simp [directEliminationList]
  | a :: tl => (length_insertCollinear_le a _).trans
      (Nat.succ_le_succ (length_directEliminationList_le tl))
private lemma directEliminationList_eq_reverse_or_length_lt {n : ℕ} [NeZero n] :
    ∀ L : List (Fin n → Bool → ℂ),
      directEliminationList L = L.reverse ∨ (directEliminationList L).length < L.length
  | [] => Or.inl (by simp [directEliminationList])
  | a :: tl => by
      rw [directEliminationList, List.length_cons]
      rcases directEliminationList_eq_reverse_or_length_lt tl with heq | hlt
      · rw [heq]; exact (insertCollinear_eq_append_or_length_le a tl.reverse).imp
          (fun happ ↦ by simp [happ]) (fun hle ↦ by simp only [List.length_reverse] at hle; omega)
      · exact Or.inr (Nat.lt_of_le_of_lt (length_insertCollinear_le a _) (Nat.succ_lt_succ hlt))
private lemma length_insertCollinear_le_of_mem {n : ℕ} [NeZero n] (a : Fin n → Bool → ℂ) :
    ∀ M : List (Fin n → Bool → ℂ),
      (∃ x ∈ M, ‖cpCosAngle (pureQubitState x) (pureQubitState a)‖ = 1) →
      (insertCollinear a M).length ≤ M.length
  | [], ⟨_, hx, _⟩ => by simp at hx
  | b :: rest, ⟨x, hx, hcol⟩ => by
      simp only [insertCollinear]; split_ifs with h
      · simp
      · rcases List.mem_cons.mp hx with rfl | hx_rest
        · exact absurd ((directElimPred_eq_true_iff x a).mpr hcol) h
        · exact Nat.succ_le_succ (length_insertCollinear_le_of_mem a rest ⟨x, hx_rest, hcol⟩)
private lemma mem_insertCollinear_origin {n : ℕ} [NeZero n] (a : Fin n → Bool → ℂ) :
    ∀ (M : List (Fin n → Bool → ℂ)) {w}, w ∈ insertCollinear a M →
      w = a ∨ ∃ x ∈ M, ∃ d : ℂ, pureQubitState w = d • pureQubitState x
  | [], _, hw => Or.inl (by simpa [insertCollinear] using hw)
  | b :: rest, w, hw => by
      simp only [insertCollinear] at hw; split_ifs at hw with h
      · rcases List.mem_cons.mp hw with rfl | hw_rest
        · exact Or.inr ⟨b, List.mem_cons_self, _, pureQubitState_scaleFactorVec _ b⟩
        · exact Or.inr ⟨w, List.mem_cons_of_mem b hw_rest, 1, (one_smul _ _).symm⟩
      · rcases List.mem_cons.mp hw with rfl | hw_rest
        · exact Or.inr ⟨w, List.mem_cons_self, 1, (one_smul _ _).symm⟩
        · exact (mem_insertCollinear_origin a rest hw_rest).imp id
            fun ⟨x, hx, d, hd⟩ ↦ ⟨x, List.mem_cons_of_mem b hx, d, hd⟩
private lemma pairwise_insertCollinear {n : ℕ} [NeZero n] (a : Fin n → Bool → ℂ) :
    ∀ M : List (Fin n → Bool → ℂ),
      M.Pairwise (fun u v ↦ ‖cpCosAngle (pureQubitState u) (pureQubitState v)‖ ≠ 1) →
      (insertCollinear a M).Pairwise
        (fun u v ↦ ‖cpCosAngle (pureQubitState u) (pureQubitState v)‖ ≠ 1)
  | [], _ => by simp [insertCollinear]
  | b :: rest, hpair => by
      simp only [insertCollinear]; split_ifs with h
      · refine List.Pairwise.cons (fun z hz hcol ↦ List.rel_of_pairwise_cons hpair hz ?_)
          hpair.of_cons
        rw [pureQubitState_scaleFactorVec] at hcol; exact collinear_of_smul_left hcol
      · refine List.Pairwise.cons (fun w hw hcol ↦ ?_)
          (pairwise_insertCollinear a rest hpair.of_cons)
        rcases mem_insertCollinear_origin a rest hw with rfl | ⟨x, hx, d, hd⟩
        · exact h ((directElimPred_eq_true_iff b w).mpr hcol)
        · rw [hd] at hcol; exact List.rel_of_pairwise_cons hpair hx (collinear_of_smul_right hcol)
private lemma pairwise_directEliminationList {n : ℕ} [NeZero n] :
    ∀ L : List (Fin n → Bool → ℂ), (directEliminationList L).Pairwise
      (fun u v ↦ ‖cpCosAngle (pureQubitState u) (pureQubitState v)‖ ≠ 1)
  | [] => by simp [directEliminationList]
  | a :: tl => pairwise_insertCollinear a _ (pairwise_directEliminationList tl)
private lemma length_directEliminationList_lt {n : ℕ} [NeZero n] :
    ∀ (L : List (Fin n → Bool → ℂ)) {p q : ℕ} (hpq : p < q) (hq : q < L.length),
      ‖cpCosAngle (pureQubitState (L[p]'(hpq.trans hq))) (pureQubitState (L[q]'hq))‖ = 1 →
      (directEliminationList L).length < L.length
  | [], _, _, _, hq, _ => by simp at hq
  | a :: tl, 0, q + 1, _, hq, hc => by
      rw [directEliminationList, List.length_cons]
      rcases directEliminationList_eq_reverse_or_length_lt tl with heq | hlt
      · rw [heq]; let x := tl[q]'(Nat.lt_of_succ_lt_succ hq)
        have hcol' : ‖cpCosAngle (pureQubitState x) (pureQubitState a)‖ = 1 := by
          rw [norm_cpCosAngle_comm]; simpa [x] using hc
        exact Nat.lt_succ_of_le ((length_insertCollinear_le_of_mem a tl.reverse
          ⟨x, List.mem_reverse.mpr (List.getElem_mem _), hcol'⟩).trans (by simp))
      · exact Nat.lt_of_le_of_lt (length_insertCollinear_le a _) (Nat.succ_lt_succ hlt)
  | a :: tl, p + 1, q + 1, hpq, hq, hc =>
      Nat.lt_of_le_of_lt (length_insertCollinear_le a _)
        (Nat.succ_lt_succ (length_directEliminationList_lt tl (Nat.lt_of_succ_lt_succ hpq)
          (Nat.lt_of_succ_lt_succ hq) (by simpa using hc)))

/-- Compressed column count $s \le R$ produced by direct scalar-multiple elimination on $A$. -/
@[expose] noncomputable def directEliminationRank {n R : ℕ} [NeZero n] (A : CPFactorData n R) :
    ℕ := (directEliminationList (cpToFactorList A)).length
theorem directEliminationRank_def {n R : ℕ} [NeZero n] (A : CPFactorData n R) :
    directEliminationRank A = (directEliminationList (cpToFactorList A)).length := rfl
/-- Compressed CP factor-matrix representation of column count `directEliminationRank A`. -/
noncomputable def directElimination {n R : ℕ} [NeZero n] (A : CPFactorData n R) :
    CPFactorData n (directEliminationRank A) :=
  cpOfFactorList (directEliminationList (cpToFactorList A))
/-- Exact state preservation: evaluating `directElimination A` recovers `cpEval A` identically. -/
@[simp] theorem cpEval_directElimination {n R : ℕ} [NeZero n] (A : CPFactorData n R) :
    cpEval (directElimination A) = cpEval A := by
  rw [directElimination]
  change cpEval (cpOfFactorList (directEliminationList (cpToFactorList A))) = cpEval A
  rw [cpEval_cpOfFactorList, sum_pureQubitState_directEliminationList,
    sum_map_pureQubitState_cpToFactorList]
/-- Direct elimination never increases the column count: `directEliminationRank A ≤ R`. -/
theorem directEliminationRank_le {n R : ℕ} [NeZero n] (A : CPFactorData n R) :
    directEliminationRank A ≤ R :=
  (length_directEliminationList_le (cpToFactorList A)).trans (length_cpToFactorList A).le
/-- Upper bound `cpRank (cpEval A) ≤ directEliminationRank A` induced by `directElimination`. -/
theorem cpRank_cpEval_le_directEliminationRank {n R : ℕ} [NeZero n] (A : CPFactorData n R) :
    cpRank (cpEval A) ≤ directEliminationRank A := by
  rw [← cpEval_directElimination A]; exact cpRank_cpEval_le (directElimination A)
/-- Pairwise non-collinearity: no two distinct columns of `directElimination A` are collinear. -/
theorem norm_cpCosAngle_directElimination_ne_one {n R : ℕ} [NeZero n] (A : CPFactorData n R)
    {p q : Fin (directEliminationRank A)} (hpq : p ≠ q) :
    ‖cpCosAngle (cpTerm (directElimination A) p) (cpTerm (directElimination A) q)‖ ≠ 1 := by
  have hpair := pairwise_directEliminationList (cpToFactorList A)
  have hterm : ∀ r : Fin (directEliminationRank A), cpTerm (directElimination A) r =
      pureQubitState ((directEliminationList (cpToFactorList A))[r.1]) := fun r ↦ by
    rw [cpTerm_def, directElimination]; rfl
  rw [hterm p, hterm q]; rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact List.pairwise_iff_getElem.mp hpair p.1 q.1 p.2 q.2 hlt
  · exact absurd (Fin.ext heq) hpq
  · rw [norm_cpCosAngle_comm]; exact List.pairwise_iff_getElem.mp hpair q.1 p.1 q.2 p.2 hgt
/-- Strict rank reduction whenever $A$ contains two distinct collinear columns $p \ne q$. -/
theorem directEliminationRank_lt_of_collinear {n R : ℕ} [NeZero n] {A : CPFactorData n R}
    {p q : Fin R} (hpq : p ≠ q) (hcol : ‖cpCosAngle (cpTerm A p) (cpTerm A q)‖ = 1) :
    directEliminationRank A < R := by
  have hget : ∀ r : Fin R, pureQubitState ((cpToFactorList A)[r.1]'(by simp [r.2])) = cpTerm A r :=
    fun r ↦ by simp [cpToFactorList_def, cpTerm_def]
  rw [directEliminationRank_def]; rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · refine (length_directEliminationList_lt (cpToFactorList A) hlt (by simp [q.2]) ?_).trans_eq
      (length_cpToFactorList A); rwa [hget p, hget q]
  · exact absurd (Fin.ext heq) hpq
  · refine (length_directEliminationList_lt (cpToFactorList A) hgt (by simp [p.2]) ?_).trans_eq
      (length_cpToFactorList A); rw [hget q, hget p, norm_cpCosAngle_comm]; exact hcol

/-! ### 2. CP-ALS least-squares formulation, normal equations, and implicit MTTKRP -/

/-- Mode-$i$ matricization $\mathcal{T}^{(\psi)}_{(i)}$ of an $n$-qubit state $\psi$. -/
def modeMatricize {n : ℕ} (i : Fin n) (ψ : QubitSpace n) :
    Matrix Bool ({j : Fin n // j ≠ i} → Bool) ℂ :=
  Matrix.of fun b idx ↦ ψ.ofLp (fun j ↦ if h : j = i then b else idx ⟨j, h⟩)
theorem modeMatricize_def {n : ℕ} (i : Fin n) (ψ : QubitSpace n) :
    modeMatricize i ψ = Matrix.of fun b idx ↦
      ψ.ofLp (fun j ↦ if h : j = i then b else idx ⟨j, h⟩) := by rw [modeMatricize]
@[simp, grind =] theorem modeMatricize_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (b : Bool)
    (idx : {j : Fin n // j ≠ i} → Bool) :
    modeMatricize i ψ b idx = ψ.ofLp (fun j ↦ if h : j = i then b else idx ⟨j, h⟩) := by
  rw [modeMatricize_def, Matrix.of_apply]
private lemma modeMatricize_sub {n : ℕ} (i : Fin n) (ψ φ : QubitSpace n) :
    modeMatricize i (ψ - φ) = modeMatricize i ψ - modeMatricize i φ := by ext b idx; simp

/-- Conjugated Khatri–Rao product matrix
$P^{(i)} = \bigodot_{j \ne i} B^{(j)\dagger} \in \mathbb{C}^{2^{n-1} \times s}$. -/
def alsKhatriRao {n s : ℕ} (i : Fin n) (B : CPFactorData n s) :
    Matrix ({j : Fin n // j ≠ i} → Bool) (Fin s) ℂ :=
  Matrix.piKhatriRao fun j : {j : Fin n // j ≠ i} ↦ (B j.1).map star
theorem alsKhatriRao_def {n s : ℕ} (i : Fin n) (B : CPFactorData n s) :
    alsKhatriRao i B = Matrix.piKhatriRao fun j : {j : Fin n // j ≠ i} ↦ (B j.1).map star := by
  rw [alsKhatriRao]
@[simp, grind =] theorem alsKhatriRao_apply {n s : ℕ} (i : Fin n) (B : CPFactorData n s)
    (idx : {j : Fin n // j ≠ i} → Bool) (r : Fin s) :
    alsKhatriRao i B idx r = ∏ j : {j : Fin n // j ≠ i}, star (B j.1 (idx j) r) := by
  simp [alsKhatriRao_def]
@[simp] private lemma alsKhatriRao_update_self {n s : ℕ} (i : Fin n) (B : CPFactorData n s)
    (X : Matrix Bool (Fin s) ℂ) : alsKhatriRao i (Function.update B i X) = alsKhatriRao i B := by
  ext idx r; simp only [alsKhatriRao_apply]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.2]
/-- Mode-$i$ matricization factorization $\mathcal{T}_{(i)} = B^{(i)} (P^{(i)})^{\mathrm{H}}$. -/
theorem modeMatricize_cpEval {n s : ℕ} (i : Fin n) (B : CPFactorData n s) :
    modeMatricize i (cpEval B) = B i * (alsKhatriRao i B)ᴴ := by
  ext b idx; rw [modeMatricize_apply, cpEval_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.conjTranspose_apply, alsKhatriRao_apply, star_prod]; simp only [star_star]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp only [↓reduceDIte]; congr 1
  exact Finset.prod_bij (fun x hx ↦ (⟨x, Finset.ne_of_mem_erase hx⟩ : {j : Fin n // j ≠ i}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
    (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]

/-- Nonlinear least-squares CP-ALS objective $\frac{1}{2} \|\mathrm{cpEval}(B) - \psi\|_2^2$. -/
noncomputable def alsObjective {n s : ℕ} (ψ : QubitSpace n) (B : CPFactorData n s) : ℝ :=
  (1 / 2 : ℝ) * ‖cpEval B - ψ‖ ^ 2
theorem alsObjective_def {n s : ℕ} (ψ : QubitSpace n) (B : CPFactorData n s) :
    alsObjective ψ B = (1 / 2 : ℝ) * ‖cpEval B - ψ‖ ^ 2 := by rw [alsObjective]
private lemma norm_sq_eq_sum_modeMatricize {n : ℕ} (i : Fin n) (φ : QubitSpace n) :
    ‖φ‖ ^ 2 = ∑ b : Bool, ∑ idx : ({j : Fin n // j ≠ i} → Bool), ‖modeMatricize i φ b idx‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; let e := (Equiv.piSplitAt i (fun _ : Fin n ↦ Bool)).symm
  rw [← Equiv.sum_comp e (fun x ↦ ‖φ.ofLp x‖ ^ 2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [modeMatricize_apply]; refine congrArg (fun x ↦ ‖φ.ofLp x‖ ^ 2) ?_
  ext j; by_cases hj : j = i <;> simp [e, Equiv.piSplitAt, hj]
/-- Mode-$i$ Frobenius least-squares reformulation of the CP approximation residual. -/
theorem norm_cpEval_sub_sq_eq_modeMatricize {n s : ℕ} (i : Fin n) (ψ : QubitSpace n)
    (B : CPFactorData n s) : ‖cpEval B - ψ‖ ^ 2 = ∑ b : Bool,
      ∑ idx : ({j : Fin n // j ≠ i} → Bool),
        ‖(B i * (alsKhatriRao i B)ᴴ - modeMatricize i ψ) b idx‖ ^ 2 := by
  rw [norm_sq_eq_sum_modeMatricize i (cpEval B - ψ)]
  simp_rw [modeMatricize_sub, modeMatricize_cpEval]

private lemma foldl_hadamard_apply {ι α β : Type*} (L : List ι) (f : ι → Matrix α β ℂ)
    (init : Matrix α β ℂ) (r : α) (c : β) :
    (L.foldl (fun acc j ↦ acc ⊙ f j) init) r c = init r c * (L.map fun j ↦ f j r c).prod := by
  induction L generalizing init with
  | nil => simp
  | cons j tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, Matrix.hadamard_apply, mul_assoc]
private lemma foldl_hadamard_finRange_apply {n : ℕ} {α β : Type*} (f : Fin n → Matrix α β ℂ)
    (r : α) (c : β) :
    ((List.finRange n).foldl (fun acc j ↦ acc ⊙ f j) (Matrix.of 1)) r c =
      ∏ j : Fin n, f j r c := by
  rw [foldl_hadamard_apply, Matrix.of_apply]
  change 1 * ((List.finRange n).map fun j ↦ f j r c).prod = _
  rw [one_mul, ← List.prod_toFinset _ (List.nodup_finRange n)]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j; simp
private lemma foldl_hadamard_filter_ne_apply {n : ℕ} {α β : Type*} (i : Fin n)
    (f : Fin n → Matrix α β ℂ) (r : α) (c : β) :
    (((List.finRange n).filter (· != i)).foldl (fun acc j ↦ acc ⊙ f j) (Matrix.of 1)) r c =
      ∏ j : {j : Fin n // j ≠ i}, f j.1 r c := by
  rw [foldl_hadamard_apply, Matrix.of_apply]
  change 1 * (((List.finRange n).filter (· != i)).map fun j ↦ f j r c).prod = _
  rw [one_mul, ← List.prod_toFinset _ ((List.nodup_finRange n).filter _)]
  refine (Finset.prod_bij (fun (j : {j : Fin n // j ≠ i}) _ ↦ j.1)
    (fun j _ ↦ by simp [j.2]) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, by simpa using hx⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl).symm

/-- Mode-wise cross-Gram factor matrix $M^T N^\dagger$ ($S^{(j)} = B^{(j)T} B^{(j)\dagger}$). -/
def alsFactorGram {s R : ℕ} (M : Matrix Bool (Fin s) ℂ) (N : Matrix Bool (Fin R) ℂ) :
    Matrix (Fin s) (Fin R) ℂ := Mᵀ * N.map star
theorem alsFactorGram_def {s R : ℕ} (M : Matrix Bool (Fin s) ℂ) (N : Matrix Bool (Fin R) ℂ) :
    alsFactorGram M N = Mᵀ * N.map star := by rw [alsFactorGram]
@[simp, grind =] theorem alsFactorGram_apply {s R : ℕ} (M : Matrix Bool (Fin s) ℂ)
    (N : Matrix Bool (Fin R) ℂ) (r₁ : Fin s) (r₂ : Fin R) :
    alsFactorGram M N r₁ r₂ = ∑ b : Bool, M b r₁ * star (N b r₂) := by
  simp [alsFactorGram_def, Matrix.mul_apply]
/-- Mode-$i$ normal-equation coefficient matrix
$\Gamma^{(i)} = \bigast_{j \ne i} S^{(j)} \in \mathbb{C}^{s \times s}$. -/
def alsGamma {n s : ℕ} (i : Fin n) (B : CPFactorData n s) : Matrix (Fin s) (Fin s) ℂ :=
  ((List.finRange n).filter (· != i)).foldl
    (fun acc j ↦ acc ⊙ alsFactorGram (B j) (B j)) (Matrix.of 1)
theorem alsGamma_def {n s : ℕ} (i : Fin n) (B : CPFactorData n s) : alsGamma i B =
    ((List.finRange n).filter (· != i)).foldl
      (fun acc j ↦ acc ⊙ alsFactorGram (B j) (B j)) (Matrix.of 1) := by
  rw [alsGamma]
@[simp, grind =] theorem alsGamma_apply {n s : ℕ} (i : Fin n) (B : CPFactorData n s)
    (r₁ r₂ : Fin s) :
    alsGamma i B r₁ r₂ = ∏ j : {j : Fin n // j ≠ i}, alsFactorGram (B j.1) (B j.1) r₁ r₂ := by
  rw [alsGamma_def]
  exact foldl_hadamard_filter_ne_apply i (fun j ↦ alsFactorGram (B j) (B j)) r₁ r₂
/-- Exact Hermitian Gram–Hadamard identity $(P^{(i)})^{\mathrm{H}} P^{(i)} = \Gamma^{(i)}$. -/
theorem conjTranspose_alsKhatriRao_mul_self {n s : ℕ} (i : Fin n) (B : CPFactorData n s) :
    (alsKhatriRao i B)ᴴ * alsKhatriRao i B = alsGamma i B := by
  rw [alsKhatriRao_def, Matrix.conjTranspose_piKhatriRao_mul_piKhatriRao]
  ext r₁ r₂; simp only [Matrix.of_apply, alsGamma_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show ((B j.1).map star)ᴴ = (B j.1)ᵀ by ext r b; simp, alsFactorGram_def]
/-- Companion transpose–conjugate Gram identity
$(P^{(i)})^T (P^{(i)})^\dagger = (\Gamma^{(i)})^T$. -/
theorem transpose_alsKhatriRao_mul_conj {n s : ℕ} (i : Fin n) (B : CPFactorData n s) :
    (alsKhatriRao i B)ᵀ * (alsKhatriRao i B).map star = (alsGamma i B)ᵀ := by
  have hmap : (alsKhatriRao i B).map star =
      Matrix.piKhatriRao fun j : {j : Fin n // j ≠ i} ↦ B j.1 := by
    ext idx r; simp [alsKhatriRao_apply]
  rw [hmap, alsKhatriRao_def, Matrix.transpose_piKhatriRao_mul_piKhatriRao_of]; ext r₁ r₂
  simp only [Matrix.of_apply, Matrix.transpose_apply, alsGamma_apply, alsFactorGram_apply,
    Matrix.mul_apply, Matrix.map_apply]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Matricized tensor times Khatri–Rao product $M^{(i)} = T^{(\psi)}_{(i)} P^{(i)}$. -/
def alsMTTKRP {n s : ℕ} (i : Fin n) (ψ : QubitSpace n) (B : CPFactorData n s) :
    Matrix Bool (Fin s) ℂ := modeMatricize i ψ * alsKhatriRao i B
theorem alsMTTKRP_def {n s : ℕ} (i : Fin n) (ψ : QubitSpace n) (B : CPFactorData n s) :
    alsMTTKRP i ψ B = modeMatricize i ψ * alsKhatriRao i B := by rw [alsMTTKRP]
/-- Implicit $\mathcal{O}(n s R)$ MTTKRP identity for $\psi = \mathrm{cpEval}(A)$. -/
theorem alsMTTKRP_cpEval {n R s : ℕ} (i : Fin n) (A : CPFactorData n R) (B : CPFactorData n s) :
    alsMTTKRP i (cpEval A) B =
      A i * ((List.finRange n).filter (· != i)).foldl
        (fun acc j ↦ acc ⊙ ((A j)ᵀ * (B j).map star)) (Matrix.of 1) := by
  rw [alsMTTKRP_def, modeMatricize_cpEval, Matrix.mul_assoc]; congr 1
  rw [show (alsKhatriRao i A)ᴴ =
      (Matrix.piKhatriRao fun j : {j : Fin n // j ≠ i} ↦ A j.1)ᵀ by
      ext r idx; simp [alsKhatriRao_apply],
    alsKhatriRao_def, Matrix.transpose_piKhatriRao_mul_piKhatriRao_of]
  ext r c; rw [Matrix.of_apply, foldl_hadamard_filter_ne_apply]

private noncomputable def matFrobSq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) : ℝ :=
  ∑ a : α, ∑ b : β, ‖M a b‖ ^ 2
private lemma matFrobSq_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) :
    0 ≤ matFrobSq M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
private lemma matFrobSq_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) :
    matFrobSq M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, matFrobSq]⟩; ext a b
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h a (Finset.mem_univ a)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha b (Finset.mem_univ b)))
private lemma complex_norm_add_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (v * star u).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
private lemma matFrobSq_als_decomp {n s : ℕ} (i : Fin n) (ψ : QubitSpace n)
    (B : CPFactorData n s) (X X' : Matrix Bool (Fin s) ℂ) :
    matFrobSq (X' * (alsKhatriRao i B)ᴴ - modeMatricize i ψ) =
      matFrobSq (X * (alsKhatriRao i B)ᴴ - modeMatricize i ψ) +
        matFrobSq ((X' - X) * (alsKhatriRao i B)ᴴ) +
        2 * ∑ b : Bool, ∑ r : Fin s,
          ((X' - X) b r * star ((X * alsGamma i B - alsMTTKRP i ψ B) b r)).re := by
  set P := alsKhatriRao i B; set T := modeMatricize i ψ; set R := X * alsGamma i B - alsMTTKRP i ψ B
  have hRP : (X * Pᴴ - T) * P = R := by
    dsimp [R, P, T]
    rw [Matrix.sub_mul, Matrix.mul_assoc, conjTranspose_alsKhatriRao_mul_self, alsMTTKRP_def]
  have hcross : ∀ b : Bool, (∑ idx, (((X' - X) * Pᴴ) b idx * star ((X * Pᴴ - T) b idx)).re) =
      ∑ r : Fin s, ((X' - X) b r * star (R b r)).re := fun b ↦ by
    rw [← Complex.re_sum, ← Complex.re_sum]; congr 1
    calc ∑ idx, ((X' - X) * Pᴴ) b idx * star ((X * Pᴴ - T) b idx)
        = ∑ idx, ∑ r : Fin s, (X' - X) b r * (star (P idx r) * star ((X * Pᴴ - T) b idx)) :=
          Finset.sum_congr rfl fun idx _ ↦ by
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.conjTranspose_apply, mul_assoc]
      _ = ∑ r : Fin s, (X' - X) b r * ∑ idx, star ((X * Pᴴ - T) b idx * P idx r) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun idx _ ↦ by rw [star_mul, mul_comm])
      _ = ∑ r : Fin s, (X' - X) b r * star (R b r) := by
          rw [← hRP]; exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.mul_apply, star_sum]
  rw [show X' * Pᴴ - T = (X * Pᴴ - T) + (X' - X) * Pᴴ by rw [Matrix.sub_mul]; abel]
  simp only [matFrobSq, Matrix.add_apply, complex_norm_add_sq, Finset.sum_add_distrib,
    ← Finset.mul_sum]; simp_rw [hcross]

/-- Normal-equation optimality characterization for the mode-$i$ CP-ALS subproblem. -/
theorem norm_cpEval_update_sub_sq_le_iff_normalEq {n s : ℕ} (i : Fin n) (ψ : QubitSpace n)
    (B : CPFactorData n s) (X : Matrix Bool (Fin s) ℂ) :
    (∀ X' : Matrix Bool (Fin s) ℂ,
      ‖cpEval (Function.update B i X) - ψ‖ ^ 2 ≤ ‖cpEval (Function.update B i X') - ψ‖ ^ 2) ↔
      X * alsGamma i B = alsMTTKRP i ψ B := by
  have hnorm : ∀ Y : Matrix Bool (Fin s) ℂ, ‖cpEval (Function.update B i Y) - ψ‖ ^ 2 =
      matFrobSq (Y * (alsKhatriRao i B)ᴴ - modeMatricize i ψ) := fun Y ↦ by
    rw [norm_cpEval_sub_sq_eq_modeMatricize i ψ (Function.update B i Y), Function.update_self,
      alsKhatriRao_update_self]; rfl
  simp_rw [hnorm]; constructor
  · intro hmin
    set P := alsKhatriRao i B; set R := X * alsGamma i B - alsMTTKRP i ψ B
    suffices R = 0 from sub_eq_zero.mp this
    set α := matFrobSq R; set β := matFrobSq (R * Pᴴ); set t : ℝ := α / (β + 1)
    set Δ : Matrix Bool (Fin s) ℂ := -((t : ℂ) • R)
    have hα_nn : 0 ≤ α := matFrobSq_nonneg R
    have hβ_nn : 0 ≤ β := matFrobSq_nonneg (R * Pᴴ)
    have hineq := hmin (X + Δ)
    rw [matFrobSq_als_decomp i ψ B X (X + Δ), add_sub_cancel_left] at hineq
    have hquad : matFrobSq (Δ * Pᴴ) = t ^ 2 * β := by
      simp only [Δ, Matrix.neg_mul, Matrix.smul_mul, matFrobSq, Matrix.neg_apply, Matrix.smul_apply,
        norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Finset.mul_sum]; rfl
    have hlin : (∑ b : Bool, ∑ r : Fin s,
        (Δ b r * star ((X * alsGamma i B - alsMTTKRP i ψ B) b r)).re) = -t * α := by
      have hpt : ∀ b r, (Δ b r * star (R b r)).re = -t * ‖R b r‖ ^ 2 := fun b r ↦ by
        simp only [Δ, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
        rw [mul_assoc, show R b r * star (R b r) = (‖R b r‖ ^ 2 : ℂ) by
          simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (R b r)]
        simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      change (∑ b : Bool, ∑ r : Fin s, (Δ b r * star (R b r)).re) = -t * α
      simp_rw [hpt, ← Finset.mul_sum]; rfl
    rw [hquad, hlin] at hineq
    have hscaled : 0 ≤ (t ^ 2 * β - 2 * t * α) * (β + 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    rw [show (t ^ 2 * β - 2 * t * α) * (β + 1) ^ 2 = α ^ 2 * β - 2 * α ^ 2 * (β + 1) by
      dsimp [t]; field_simp [show β + 1 ≠ 0 by linarith]] at hscaled
    exact (matFrobSq_eq_zero_iff R).mp (by nlinarith)
  · intro hnormEq X'
    rw [matFrobSq_als_decomp i ψ B X X', sub_eq_zero.mpr hnormEq]
    simp only [Matrix.zero_apply, star_zero, mul_zero, Complex.zero_re, Finset.sum_const_zero,
      add_zero]
    linarith [matFrobSq_nonneg ((X' - X) * (alsKhatriRao i B)ᴴ)]

/-- Normal-equation optimality characterization directly in terms of `alsObjective`. -/
theorem alsObjective_update_le_iff_normalEq {n s : ℕ} (i : Fin n) (ψ : QubitSpace n)
    (B : CPFactorData n s) (X : Matrix Bool (Fin s) ℂ) :
    (∀ X' : Matrix Bool (Fin s) ℂ,
      alsObjective ψ (Function.update B i X) ≤ alsObjective ψ (Function.update B i X')) ↔
      X * alsGamma i B = alsMTTKRP i ψ B := by
  rw [← norm_cpEval_update_sub_sq_le_iff_normalEq]; simp only [alsObjective_def]
  constructor <;> intro h X' <;> linarith [h X']

private lemma mul_pinv_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) : M * (Mᴴ * M).pinv * (Mᴴ * M) = M := by
  classical
  set G := Mᴴ * M
  have hG : Gᴴ = G := (Matrix.isHermitian_conjTranspose_mul_self M).eq
  have hpinv_ct : G.pinvᴴ = G.pinv := by rw [← Matrix.pinv_conjTranspose, hG]
  have h3 := congr_arg Matrix.conjTranspose (show G * G.pinv * Mᴴ = Mᴴ by
    rw [← Matrix.conjTranspose_mul_self_mul_pinv M, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self])
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hpinv_ct, hG] at h3
  simpa [Matrix.mul_assoc] using h3

/-- Mode-$i$ CP-ALS factor update $M^{(i)} (\Gamma^{(i)})^+$ for compressing $A$ into $B$. -/
noncomputable def cpAlsModeUpdate {n R s : ℕ} (i : Fin n) (A : CPFactorData n R)
    (B : CPFactorData n s) : Matrix Bool (Fin s) ℂ :=
  alsMTTKRP i (cpEval A) B * (alsGamma i B).pinv
theorem cpAlsModeUpdate_def {n R s : ℕ} (i : Fin n) (A : CPFactorData n R)
    (B : CPFactorData n s) :
    cpAlsModeUpdate i A B = alsMTTKRP i (cpEval A) B * (alsGamma i B).pinv := by
  rw [cpAlsModeUpdate]
/-- Explicit implicit-tensor formula for `cpAlsModeUpdate` avoiding $2^n$ tensor formation. -/
theorem cpAlsModeUpdate_eq_implicit {n R s : ℕ} (i : Fin n) (A : CPFactorData n R)
    (B : CPFactorData n s) : cpAlsModeUpdate i A B =
      (A i * ((List.finRange n).filter (· != i)).foldl
        (fun acc j ↦ acc ⊙ ((A j)ᵀ * (B j).map star)) (Matrix.of 1)) *
        (alsGamma i B).pinv := by rw [cpAlsModeUpdate_def, alsMTTKRP_cpEval]
/-- `cpAlsModeUpdate i A B` satisfies the mode-$i$ normal equation. -/
theorem cpAlsModeUpdate_mul_alsGamma {n R s : ℕ} (i : Fin n) (A : CPFactorData n R)
    (B : CPFactorData n s) : cpAlsModeUpdate i A B * alsGamma i B = alsMTTKRP i (cpEval A) B := by
  rw [cpAlsModeUpdate_def, alsMTTKRP_def, ← conjTranspose_alsKhatriRao_mul_self]
  simpa only [Matrix.mul_assoc] using
    congrArg (modeMatricize i (cpEval A) * ·) (mul_pinv_conjTranspose_mul_self (alsKhatriRao i B))

/-- Single-mode CP-ALS update replacing mode $i$ of $B$ by `cpAlsModeUpdate i A B`. -/
noncomputable def cpAlsStep {n R s : ℕ} (i : Fin n) (A : CPFactorData n R)
    (B : CPFactorData n s) : CPFactorData n s := Function.update B i (cpAlsModeUpdate i A B)
theorem cpAlsStep_def {n R s : ℕ} (i : Fin n) (A : CPFactorData n R) (B : CPFactorData n s) :
    cpAlsStep i A B = Function.update B i (cpAlsModeUpdate i A B) := by rw [cpAlsStep]
/-- Global optimality of `cpAlsStep` along mode $i$ over all mode-$i$ matrices $X'$. -/
theorem alsObjective_cpAlsStep_le_update {n R s : ℕ} (i : Fin n) (A : CPFactorData n R)
    (B : CPFactorData n s) (X' : Matrix Bool (Fin s) ℂ) :
    alsObjective (cpEval A) (cpAlsStep i A B) ≤
      alsObjective (cpEval A) (Function.update B i X') := by
  rw [cpAlsStep_def]
  exact (alsObjective_update_le_iff_normalEq i (cpEval A) B (cpAlsModeUpdate i A B)).mpr
    (cpAlsModeUpdate_mul_alsGamma i A B) X'
/-- Monotonicity of a single CP-ALS mode update under `cpAlsStep`. -/
theorem alsObjective_cpAlsStep_le {n R s : ℕ} (i : Fin n) (A : CPFactorData n R)
    (B : CPFactorData n s) : alsObjective (cpEval A) (cpAlsStep i A B) ≤
      alsObjective (cpEval A) B := by simpa using alsObjective_cpAlsStep_le_update i A B (B i)

/-- One full CP-ALS sweep sequentially updating modes $0, 1, \dots, n - 1$. -/
noncomputable def cpAlsSweep {n R s : ℕ} (A : CPFactorData n R) (B : CPFactorData n s) :
    CPFactorData n s := (List.finRange n).foldl (fun curr i ↦ cpAlsStep i A curr) B
theorem cpAlsSweep_def {n R s : ℕ} (A : CPFactorData n R) (B : CPFactorData n s) :
    cpAlsSweep A B = (List.finRange n).foldl (fun curr i ↦ cpAlsStep i A curr) B := by
  rw [cpAlsSweep]
private lemma alsObjective_foldl_cpAlsStep_le {n R s : ℕ} (A : CPFactorData n R)
    (modes : List (Fin n)) (B : CPFactorData n s) :
    alsObjective (cpEval A) (modes.foldl (fun curr i ↦ cpAlsStep i A curr) B) ≤
      alsObjective (cpEval A) B := by
  induction modes generalizing B with
  | nil => exact le_refl (alsObjective (cpEval A) B)
  | cons i tl ih => exact (ih (cpAlsStep i A B)).trans (alsObjective_cpAlsStep_le i A B)
/-- Monotonicity of a full CP-ALS sweep: `alsObjective` never increases under `cpAlsSweep`. -/
theorem alsObjective_cpAlsSweep_le {n R s : ℕ} (A : CPFactorData n R) (B : CPFactorData n s) :
    alsObjective (cpEval A) (cpAlsSweep A B) ≤ alsObjective (cpEval A) B := by
  rw [cpAlsSweep_def]; exact alsObjective_foldl_cpAlsStep_le A (List.finRange n) B

/-- Concrete strict-decrease witness for `cpAlsSweep`: compressing $|00\rangle + |11\rangle$
(`A : CPFactorData 2 2`) from the rank-$1$ initial guess $|01\rangle$ (`B : CPFactorData 2 1`)
strictly reduces `alsObjective` from $3/2$ to $1/2$. -/
theorem alsObjective_cpAlsSweep_strict_witness :
    ∃ (A : CPFactorData 2 2) (B : CPFactorData 2 1),
      alsObjective (cpEval A) (cpAlsSweep A B) < alsObjective (cpEval A) B := by
  let K0 : Matrix Bool (Fin 1) ℂ := Matrix.of fun b _ ↦ if b = false then 1 else 0
  let K1 : Matrix Bool (Fin 1) ℂ := Matrix.of fun b _ ↦ if b = true then 1 else 0
  let A : CPFactorData 2 2 := fun _ ↦ Matrix.of fun b r ↦ if b = decide (r.1 = 1) then 1 else 0
  let B : CPFactorData 2 1 := fun i ↦ if i = 0 then K0 else K1
  have hG0 : alsGamma 0 B = 1 := by
    rw [alsGamma_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
    ext r₁ r₂; fin_cases r₁; fin_cases r₂; simp [B, K1]
  have hM0 : alsMTTKRP 0 (cpEval A) B = K1 := by
    rw [alsMTTKRP_cpEval]
    ext b r; fin_cases r; cases b <;>
      simp [List.finRange_succ, Matrix.mul_apply, Fin.sum_univ_two, A, B, K1]
  have hstep0 : cpAlsStep 0 A B = fun _ ↦ K1 := by
    rw [cpAlsStep_def, cpAlsModeUpdate_def, hG0, Matrix.pinv_one, Matrix.mul_one, hM0]
    ext i b r; fin_cases i <;> simp [B, K1]
  have hG1 : alsGamma (1 : Fin 2) (fun _ ↦ K1) = 1 := by
    rw [alsGamma_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
    ext r₁ r₂; fin_cases r₁; fin_cases r₂; simp [K1]
  have hM1 : alsMTTKRP (1 : Fin 2) (cpEval A) (fun _ ↦ K1) = K1 := by
    rw [alsMTTKRP_cpEval]
    ext b r; fin_cases r; cases b <;>
      simp [List.finRange_succ, Matrix.mul_apply, Fin.sum_univ_two, A, K1]
  have hsweep : cpAlsSweep A B = fun _ ↦ K1 := by
    rw [cpAlsSweep_def, show List.finRange 2 = [0, 1] by decide]
    simp only [List.foldl_cons, List.foldl_nil, hstep0]
    rw [cpAlsStep_def, cpAlsModeUpdate_def, hG1, Matrix.pinv_one, Matrix.mul_one, hM1]
    ext i b r; fin_cases i <;> simp
  have hnorm_sq : ∀ φ : QubitSpace 2,
      ‖φ‖ ^ 2 = ∑ b₀ : Bool, ∑ b₁ : Bool, ‖φ.ofLp (fun i ↦ if i = 0 then b₀ else b₁)‖ ^ 2 := by
    intro φ; rw [PiLp.norm_sq_eq_of_L2]
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun x ↦ (x 0, x 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e (fun x ↦ ‖φ.ofLp x‖ ^ 2), Fintype.sum_prod_type]; rfl
  have hobj_init : alsObjective (cpEval A) B = 3 / 2 := by
    rw [alsObjective_def, hnorm_sq]
    simp only [Fintype.sum_bool, PiLp.sub_apply, cpEval_apply, Fin.sum_univ_two]
    simp [A, B, K0, K1]; norm_num
  have hobj_sweep : alsObjective (cpEval A) (cpAlsSweep A B) = 1 / 2 := by
    rw [alsObjective_def, hsweep, hnorm_sq]
    simp only [Fintype.sum_bool, PiLp.sub_apply, cpEval_apply, Fin.sum_univ_two]
    simp [A, K1]
  exact ⟨A, B, by linarith⟩

/-! ### 3. CP inner product, Frobenius norm, and fidelity estimation -/

/-- Product-of-local-fidelities estimator $\prod_{i=1}^D f_i$ across a depth-$D$ circuit. -/
noncomputable def fidelityEstimator {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (D : ℕ) (U : Fin D → H → H) (ψT : ∀ k : ℕ, k ≤ D → H) : ℝ :=
  ∏ i : Fin D, localFidelity D U ψT i
theorem fidelityEstimator_def {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (D : ℕ) (U : Fin D → H → H) (ψT : ∀ k : ℕ, k ≤ D → H) :
    fidelityEstimator D U ψT = ∏ i : Fin D, localFidelity D U ψT i := by rw [fidelityEstimator]
/-- Exactness of `fidelityEstimator` in the zero-truncation unitary circuit regime. -/
theorem fidelityEstimator_circuitEvolution_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (D : ℕ) (U : Fin D → H ≃ₗᵢ[ℂ] H) {ψ₀ : H}
    (hψ₀ : IsNormalizedState ψ₀) :
    fidelityEstimator D (fun i ↦ U i) (circuitEvolution D (fun i ↦ U i) ψ₀) =
      stateFidelity (circuitEvolution D (fun i ↦ U i) ψ₀ D le_rfl)
        (circuitEvolution D (fun i ↦ U i) ψ₀ D le_rfl) := by
  have hnorm : ∀ (k : ℕ) (hk : k ≤ D),
      ‖circuitEvolution D (fun i ↦ U i) ψ₀ k hk‖ = 1 := fun k hk ↦ by
    induction k with
    | zero => exact hψ₀.norm_eq_one
    | succ k ih => rw [circuitEvolution_succ, (U ⟨k, hk⟩).norm_map]; exact ih (Nat.le_of_succ_le hk)
  rw [fidelityEstimator_def, stateFidelity_self_of_norm_eq_one (hnorm D le_rfl)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change stateFidelity (circuitEvolution D (fun j ↦ U j) ψ₀ (i.1 + 1) i.2)
    (U i (circuitEvolution D (fun j ↦ U j) ψ₀ i.1 i.2.le)) = 1
  rw [circuitEvolution_succ]
  exact stateFidelity_self_of_norm_eq_one (((U i).norm_map _).trans (hnorm i.1 i.2.le))

/-- Pairwise factor-contraction matrix $\bigast_{j=1}^n (B^{(j)T} A^{(j)\dagger})$ for evaluating
the inner product of two CP representations in $\mathcal{O}(R s n)$ operations. -/
def cpInnerMatrix {n R s : ℕ} (A : CPFactorData n R) (B : CPFactorData n s) :
    Matrix (Fin s) (Fin R) ℂ :=
  (List.finRange n).foldl (fun acc j ↦ acc ⊙ ((B j)ᵀ * (A j).map star)) (Matrix.of 1)
theorem cpInnerMatrix_def {n R s : ℕ} (A : CPFactorData n R) (B : CPFactorData n s) :
    cpInnerMatrix A B =
      (List.finRange n).foldl (fun acc j ↦ acc ⊙ ((B j)ᵀ * (A j).map star)) (Matrix.of 1) := by
  rw [cpInnerMatrix]
@[simp, grind =] theorem cpInnerMatrix_apply {n R s : ℕ} (A : CPFactorData n R)
    (B : CPFactorData n s) (r₁ : Fin s) (r₂ : Fin R) :
    cpInnerMatrix A B r₁ r₂ = ∏ j : Fin n, ((B j)ᵀ * (A j).map star) r₁ r₂ := by
  rw [cpInnerMatrix_def]
  exact foldl_hadamard_finRange_apply (fun j ↦ (B j)ᵀ * (A j).map star) r₁ r₂
/-- Exact $\mathcal{O}(R s n)$ inner-product identity: summing all entries of `cpInnerMatrix A B`
equals $\langle \mathrm{cpEval}(A) | \mathrm{cpEval}(B) \rangle$. -/
theorem sum_cpInnerMatrix_eq_inner {n R s : ℕ} (A : CPFactorData n R) (B : CPFactorData n s) :
    ∑ r₁ : Fin s, ∑ r₂ : Fin R, cpInnerMatrix A B r₁ r₂ = ⟪cpEval A, cpEval B⟫_ℂ := by
  rw [cpEval_def, cpEval_def, sum_inner]; simp_rw [inner_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [cpInnerMatrix_apply, inner_pureQubitState]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Complex.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Exact CP state-fidelity identity (with complex modulus squared). -/
theorem stateFidelity_cpEval {n R s : ℕ} (A : CPFactorData n R) (B : CPFactorData n s) :
    stateFidelity (cpEval A) (cpEval B) =
      ‖∑ r₁ : Fin s, ∑ r₂ : Fin R, cpInnerMatrix A B r₁ r₂‖ ^ 2 := by
  rw [stateFidelity_def, sum_cpInnerMatrix_eq_inner]
/-- Per-layer local fidelity expressed via `cpInnerMatrix` when
$U^{(i)} \psi_T(i-1) = \mathrm{cpEval}(A)$ and $\psi_T(i) = \mathrm{cpEval}(B)$. -/
theorem localFidelity_eq_cpInnerMatrix {n D R s : ℕ} (U : Fin D → QubitSpace n → QubitSpace n)
    (ψT : ∀ k : ℕ, k ≤ D → QubitSpace n) (k : Fin D) (A : CPFactorData n R)
    (B : CPFactorData n s) (hA : U k (ψT k.1 k.2.le) = cpEval A)
    (hB : ψT (k.1 + 1) k.2 = cpEval B) :
    localFidelity D U ψT k = ‖∑ r₁ : Fin s, ∑ r₂ : Fin R, cpInnerMatrix A B r₁ r₂‖ ^ 2 := by
  rw [localFidelity_apply, hA, hB, ← stateFidelity_def, stateFidelity_comm, stateFidelity_cpEval]
/-- Exact CP Frobenius/$L^2$-norm formula $\|\mathrm{cpEval}(A)\|_2 =
\sqrt{\left|\sum_{r_1, r_2} (\mathrm{cpInnerMatrix}\,A\,A)_{r_1, r_2}\right|}$. -/
theorem norm_cpEval {n R : ℕ} (A : CPFactorData n R) :
    ‖cpEval A‖ = Real.sqrt ‖∑ r₁ : Fin R, ∑ r₂ : Fin R, cpInnerMatrix A A r₁ r₂‖ := by
  rw [sum_cpInnerMatrix_eq_inner, inner_self_eq_norm_sq_to_K]
  change ‖cpEval A‖ = Real.sqrt ‖((‖cpEval A‖ : ℂ) ^ 2)‖
  rw [show ‖((‖cpEval A‖ : ℂ) ^ 2)‖ = ‖cpEval A‖ ^ 2 by simp, Real.sqrt_sq (norm_nonneg _)]

/-- Normalized $1$-qubit rank-$1$ counterexample ($|0\rangle$ and $i|0\rangle$) showing that
squaring $\sum_{r_1, r_2} (\mathrm{cpInnerMatrix}\,A\,B)_{r_1, r_2}$ without complex modulus
yields $-1 \ne 1 = \mathcal{F}(\mathrm{cpEval}(A), \mathrm{cpEval}(B))$. -/
theorem cpInner_sq_ne_stateFidelity_counterexample :
    ∃ A B : CPFactorData 1 1,
      IsNormalizedState (cpEval A) ∧ IsNormalizedState (cpEval B) ∧
      (∑ r₁ : Fin 1, ∑ r₂ : Fin 1, cpInnerMatrix A B r₁ r₂) ^ 2 = -1 ∧
      stateFidelity (cpEval A) (cpEval B) = 1 ∧
      (∑ r₁ : Fin 1, ∑ r₂ : Fin 1, cpInnerMatrix A B r₁ r₂) ^ 2 ≠
        (stateFidelity (cpEval A) (cpEval B) : ℂ) := by
  let A : CPFactorData 1 1 := fun _ ↦ Matrix.of fun b _ ↦ if b = false then 1 else 0
  let B : CPFactorData 1 1 := fun _ ↦ Matrix.of fun b _ ↦ if b = false then Complex.I else 0
  have hsum : (∑ r₁ : Fin 1, ∑ r₂ : Fin 1, cpInnerMatrix A B r₁ r₂) = Complex.I := by
    simp [A, B, cpInnerMatrix_apply, Matrix.mul_apply]
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isNormalizedState_iff, cpEval_def, Fin.sum_univ_one, norm_pureQubitState]; simp [A]
  · rw [isNormalizedState_iff, cpEval_def, Fin.sum_univ_one, norm_pureQubitState]; simp [B]
  · rw [hsum, Complex.I_sq]
  · rw [stateFidelity_cpEval, hsum]; simp
  · rw [stateFidelity_cpEval, hsum, Complex.I_sq]; norm_num

end Papers.arxiv_2104_11396
