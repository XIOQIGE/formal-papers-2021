module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Tanaka, Mohamed Sabri, Renato
   Portugal, "Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk",
   arXiv:2108.01992, https://arxiv.org/abs/2108.01992, DOI:
   https://doi.org/10.1007/s11128-022-03417-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01992.InvariantSubspace
public import Papers.arxiv_2108_01992.PerturbationAsymptotics
public import Papers.arxiv_2108_01992.WilcoxFormula
public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Spatial Search Branches, Continuum Reduced Hamiltonian, and Propagator Perturbation

Formalizes Section 3 (lines 285–329) and Section 3.1 (lines 330–372) of Hajime Tanaka, Mohamed
Sabri, and Renato Portugal, *Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk*
(`arXiv:2108.01992v1`), under standard Lean axioms:
1. **Discrete-to-analytic bridge at $\epsilon = 1 / \sqrt{n}$**: `paramRedHamiltonian` /
   `paramRedHamiltonianReal`, bridges to `negEtaRedHamiltonian` and `redSearchHamiltonian`, and
   strict positivity of `etaCircReal` and `gammaCircReal`.
2. **Section 3 branches ($a = \pm 1$) and state decompositions**: quadratic roots of
   $1 / a - a = \rho$, $\pm$ branches (`etaPlus`, `etaMinus`, `lambdaPlus`, `lambdaMinus`,
   `xiPlus`, `xiMinus`, `xiPlusC`, `xiMinusC`, `hamPlus`, `hamMinus`, `hamCirc`),
   $\eta^\pm = \eta^\circ + O(\epsilon^{k+1})$, eigenvector/propagator phase identities,
   almost-orthonormality of $\xi^\pm$, and $o(1)$ decompositions of $|s\rangle$ and $|w\rangle$.
3. **Section 3.1 propagator closeness at $t_{\mathrm{run}}$**: `paramRedHamiltonianDeriv`,
   Wilcox perturbation bounds, `runTimeEps` / `runTimeNat` and Grover-bound limit
   $t_{\mathrm{run}} / (\pi \sqrt{\binom{n}{k}} / 2) \to 1$, and propagator closeness
   $\mathrm{e}^{-\mathrm{i} \tilde{H} t_{\mathrm{run}}} -
   \mathrm{e}^{-\mathrm{i} H^\circ t_{\mathrm{run}}} = o(1)$ for any
   $\tilde{\eta}(\epsilon) = \eta^\circ(\epsilon) + O(\epsilon^{k+1})$ (including $\eta^\pm$).

## Main declarations

- **Discrete-to-analytic bridge**:
  `Papers.arxiv_2108_01992.projWeightReal_one_div_sqrt_eq_projNormSeq`,
  `Papers.arxiv_2108_01992.rescaledEigReal_one_div_sqrt_eq_johnsonEigenvalue_div`,
  `Papers.arxiv_2108_01992.paramRedHamiltonianReal`,
  `Papers.arxiv_2108_01992.paramRedHamiltonian`,
  `Papers.arxiv_2108_01992.paramRedHamiltonian_one_div_sqrt_eq_redSearchHamiltonian`,
  `Papers.arxiv_2108_01992.etaCircReal_pos`, `Papers.arxiv_2108_01992.gammaCircReal_pos`,
  `Papers.arxiv_2108_01992.etaCircReal_and_gammaCircReal_one_div_sqrt`.
- **Section 3 branches & state decompositions**:
  `Papers.arxiv_2108_01992.quadBranchPlus`, `Papers.arxiv_2108_01992.quadBranchMinus`,
  `Papers.arxiv_2108_01992.etaPlus`, `Papers.arxiv_2108_01992.etaMinus`,
  `Papers.arxiv_2108_01992.lambdaPlus`, `Papers.arxiv_2108_01992.lambdaMinus`,
  `Papers.arxiv_2108_01992.xiPlus`, `Papers.arxiv_2108_01992.xiMinus`,
  `Papers.arxiv_2108_01992.xiPlusC`, `Papers.arxiv_2108_01992.xiMinusC`,
  `Papers.arxiv_2108_01992.hamPlus`, `Papers.arxiv_2108_01992.hamMinus`,
  `Papers.arxiv_2108_01992.hamCirc`, `Papers.arxiv_2108_01992.isBigO_etaPlus_sub_etaCircReal`,
  `Papers.arxiv_2108_01992.isBigO_etaMinus_sub_etaCircReal`,
  `Papers.arxiv_2108_01992.eventually_exp_hamPlus_mulVec_xiPlusC`,
  `Papers.arxiv_2108_01992.eventually_exp_hamMinus_mulVec_xiMinusC`,
  `Papers.arxiv_2108_01992.isLittleO_norm_sq_xiPlusC_sub_two`,
  `Papers.arxiv_2108_01992.isLittleO_norm_sq_xiMinusC_sub_two`,
  `Papers.arxiv_2108_01992.isLittleO_inner_xiPlusC_xiMinusC`,
  `Papers.arxiv_2108_01992.isLittleO_toLp_single_zero_sub_xiPlusC_xiMinusC`,
  `Papers.arxiv_2108_01992.redMarkedState`,
  `Papers.arxiv_2108_01992.isLittleO_toLp_redMarkedState_sub_xiPlusC_xiMinusC`.
- **Section 3.1 running time & propagator closeness**:
  `Papers.arxiv_2108_01992.paramRedHamiltonianDeriv`,
  `Papers.arxiv_2108_01992.hasDerivAt_paramRedHamiltonian`,
  `Papers.arxiv_2108_01992.propagatorLipConst`,
  `Papers.arxiv_2108_01992.norm_exp_paramRedHamiltonian_sub_apply_le`,
  `Papers.arxiv_2108_01992.runTimeEps`, `Papers.arxiv_2108_01992.runTimeNat`,
  `Papers.arxiv_2108_01992.tendsto_runTimeNat_div_grover`,
  `Papers.arxiv_2108_01992.isBigO_exp_paramRedHamiltonian`,
  `Papers.arxiv_2108_01992.isLittleO_exp_paramRedHamiltonian_runTimeEps_sub_hamCirc`,
  `Papers.arxiv_2108_01992.isLittleO_exp_hamPlus_runTimeEps_sub_hamCirc`,
  `Papers.arxiv_2108_01992.isLittleO_exp_hamMinus_runTimeEps_sub_hamCirc`.

## Source correspondence

- `main.tex`, Section 2.2 (lines 186–210):
  `Papers.arxiv_2108_01992.projWeightReal_one_div_sqrt_eq_projNormSeq`,
  `Papers.arxiv_2108_01992.rescaledEigReal_one_div_sqrt_eq_johnsonEigenvalue_div`,
  `Papers.arxiv_2108_01992.paramRedHamiltonian_one_div_sqrt_eq_redSearchHamiltonian`.
- `main.tex`, Section 3 (``,
  ``, ``, ``,
  ``, ``, ``, lines 285–329):
  `Papers.arxiv_2108_01992.inv_sub_quadBranchPlus`,
  `Papers.arxiv_2108_01992.inv_sub_quadBranchMinus`,
  `Papers.arxiv_2108_01992.isBigO_etaPlus_sub_etaCircReal`,
  `Papers.arxiv_2108_01992.isBigO_etaMinus_sub_etaCircReal`,
  `Papers.arxiv_2108_01992.eventually_neg_etaPlus_smul_hamPlus_mulVec_xiPlusC`,
  `Papers.arxiv_2108_01992.eventually_neg_etaMinus_smul_hamMinus_mulVec_xiMinusC`,
  `Papers.arxiv_2108_01992.isLittleO_norm_sq_xiPlusC_sub_two`,
  `Papers.arxiv_2108_01992.isLittleO_norm_sq_xiMinusC_sub_two`,
  `Papers.arxiv_2108_01992.isLittleO_inner_xiPlusC_xiMinusC`,
  `Papers.arxiv_2108_01992.isLittleO_toLp_single_zero_sub_xiPlusC_xiMinusC`,
  `Papers.arxiv_2108_01992.isLittleO_toLp_redMarkedState_sub_xiPlusC_xiMinusC`.
- `main.tex`, Section 3.1 (lines 344–372):
  `Papers.arxiv_2108_01992.hasDerivAt_paramRedHamiltonian`,
  `Papers.arxiv_2108_01992.exp_neg_I_smul_paramRedHamiltonian_eq_orthogonal_conj`,
  `Papers.arxiv_2108_01992.norm_exp_paramRedHamiltonian_sub_apply_le`,
  `Papers.arxiv_2108_01992.tendsto_runTimeNat_div_grover`,
  `Papers.arxiv_2108_01992.isBigO_exp_paramRedHamiltonian`,
  `Papers.arxiv_2108_01992.isLittleO_exp_hamPlus_runTimeEps_sub_hamCirc`,
  `Papers.arxiv_2108_01992.isLittleO_exp_hamMinus_runTimeEps_sub_hamCirc`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Asymptotics InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2108_01992

private lemma tendsto_sum_aux {α ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_zero_aux {α ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_sum_aux s (g := fun _ ↦ 0) hf

/-! ### 1. Exact Discrete-to-Analytic Bridge and Continuum Reduced Hamiltonian -/

/-- At $\epsilon = 1 / \sqrt{n}$ ($1 \le k$, $2k \le n$, $\ell \le k$), `projWeightReal` equals
`projNormSeq n k ℓ`. -/
theorem projWeightReal_one_div_sqrt_eq_projNormSeq {n k ℓ : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hℓ : ℓ ≤ k) : projWeightReal k ℓ (1 / Real.sqrt n) = projNormSeq n k ℓ :=
  (sq_eq_sq₀ (projWeightReal_nonneg k ℓ (by positivity)) (projNormSeq_nonneg n k ℓ)).mp
    ((projWeightReal_sq_one_div_sqrt hk h2k hℓ).trans (projNormSeq_sq_eq_factorial h2k hℓ).symm)

/-- At $\epsilon = 1 / \sqrt{n}$ ($2k \le n$, $\ell \le k$), $r_\ell(1 / \sqrt{n}) =
\lambda_\ell / n$. -/
theorem rescaledEigReal_one_div_sqrt_eq_johnsonEigenvalue_div {n k ℓ : ℕ} (h2k : 2 * k ≤ n)
    (hℓ : ℓ ≤ k) :
    rescaledEigReal k ℓ (1 / Real.sqrt n) = SimpleGraph.johnsonEigenvalue n k ℓ / (n : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ ℓ = 0 := ⟨by omega, by omega⟩; simp [rescaledEigReal_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsq : (1 / Real.sqrt n) ^ 2 = (n : ℝ)⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
    rw [rescaledEigReal_def, hsq, SimpleGraph.johnsonEigenvalue_eq_of_le hℓ h2k,
      Nat.cast_sub hℓ, Nat.cast_add]; field_simp [hn_ne]; ring

/-- Real continuum reduced Hamiltonian $H_{\mathbb{R}}(\epsilon, \eta)$. -/
def paramRedHamiltonianReal (k : ℕ) (ε η : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  -(η⁻¹) • Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ rescaledEigReal k ℓ.1 ε) -
    Matrix.of (fun ℓ ℓ' : Fin (k + 1) ↦ projWeightReal k ℓ.1 ε * projWeightReal k ℓ'.1 ε)
theorem paramRedHamiltonianReal_def (k : ℕ) (ε η : ℝ) : paramRedHamiltonianReal k ε η =
    -(η⁻¹) • Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ rescaledEigReal k ℓ.1 ε) -
      Matrix.of (fun ℓ ℓ' : Fin (k + 1) ↦ projWeightReal k ℓ.1 ε * projWeightReal k ℓ'.1 ε) := by
  rfl
@[simp, grind =] theorem paramRedHamiltonianReal_apply (k : ℕ) (ε η : ℝ) (ℓ ℓ' : Fin (k + 1)) :
    paramRedHamiltonianReal k ε η ℓ ℓ' =
      -(η⁻¹ * if ℓ = ℓ' then rescaledEigReal k ℓ.1 ε else 0) -
        projWeightReal k ℓ.1 ε * projWeightReal k ℓ'.1 ε := by
  simp [paramRedHamiltonianReal_def, Matrix.diagonal]

/-- Complex continuum reduced Hamiltonian $H(\epsilon, \eta) =
-\eta^{-1}\mathrm{diag}(r_0(\epsilon), \dots, r_k(\epsilon)) -
(p_\ell(\epsilon) p_{\ell'}(\epsilon))_{\ell,\ell'=0}^k$. -/
def paramRedHamiltonian (k : ℕ) (ε η : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  -((η : ℂ)⁻¹) • Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ (rescaledEigReal k ℓ.1 ε : ℂ)) -
    Matrix.of (fun ℓ ℓ' : Fin (k + 1) ↦
      (projWeightReal k ℓ.1 ε : ℂ) * (projWeightReal k ℓ'.1 ε : ℂ))
theorem paramRedHamiltonian_def (k : ℕ) (ε η : ℝ) : paramRedHamiltonian k ε η =
    -((η : ℂ)⁻¹) • Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ (rescaledEigReal k ℓ.1 ε : ℂ)) -
      Matrix.of (fun ℓ ℓ' : Fin (k + 1) ↦
        (projWeightReal k ℓ.1 ε : ℂ) * (projWeightReal k ℓ'.1 ε : ℂ)) := by rfl
@[simp, grind =] theorem paramRedHamiltonian_apply (k : ℕ) (ε η : ℝ) (ℓ ℓ' : Fin (k + 1)) :
    paramRedHamiltonian k ε η ℓ ℓ' =
      -((η : ℂ)⁻¹ * if ℓ = ℓ' then (rescaledEigReal k ℓ.1 ε : ℂ) else 0) -
        (projWeightReal k ℓ.1 ε : ℂ) * (projWeightReal k ℓ'.1 ε : ℂ) := by
  simp [paramRedHamiltonian_def, Matrix.diagonal]

/-- `paramRedHamiltonian` is the entrywise complexification of `paramRedHamiltonianReal`. -/
theorem paramRedHamiltonian_eq_map_ofReal (k : ℕ) (ε η : ℝ) :
    paramRedHamiltonian k ε η = (paramRedHamiltonianReal k ε η).map Complex.ofReal := by
  ext ℓ ℓ'
  simp only [paramRedHamiltonian_apply, Matrix.map_apply, paramRedHamiltonianReal_apply,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
  split_ifs <;> simp

/-- `paramRedHamiltonianReal` is symmetric for all $\epsilon, \eta \in \mathbb{R}$. -/
theorem isSymm_paramRedHamiltonianReal (k : ℕ) (ε η : ℝ) :
    (paramRedHamiltonianReal k ε η).IsSymm := by
  ext ℓ ℓ'; simp only [Matrix.transpose_apply, paramRedHamiltonianReal_apply]
  by_cases h : ℓ' = ℓ
  · subst h; ring
  · simp only [h, Ne.symm h, ↓reduceIte, mul_zero, neg_zero, zero_sub]; ring

/-- `paramRedHamiltonian` is Hermitian for all $\epsilon, \eta \in \mathbb{R}$. -/
theorem isHermitian_paramRedHamiltonian (k : ℕ) (ε η : ℝ) :
    (paramRedHamiltonian k ε η).IsHermitian :=
  paramRedHamiltonian_eq_map_ofReal k ε η ▸
    isHermitian_map_ofReal (isSymm_paramRedHamiltonianReal k ε η)

/-- For $\eta \ne 0$, $-\eta H_{\mathbb{R}}(\epsilon, \eta)$ equals `negEtaRedHamiltonianReal`. -/
theorem neg_smul_paramRedHamiltonianReal (k : ℕ) (ε : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (-η) • paramRedHamiltonianReal k ε η = negEtaRedHamiltonianReal k ε η := by
  ext ℓ ℓ'
  simp only [Matrix.smul_apply, smul_eq_mul, paramRedHamiltonianReal_apply,
    negEtaRedHamiltonianReal_apply]
  split_ifs <;> field_simp [hη] <;> ring

/-- For $1 \le k$, $\epsilon^2 < (2k - 1)^{-1}$, and $\eta \ne 0$, $-\eta H(\epsilon, \eta)$ equals
`negEtaRedHamiltonian`. -/
theorem neg_smul_paramRedHamiltonian {k : ℕ} (hk : 1 ≤ k) {ε η : ℝ}
    (hε : ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) (hη : η ≠ 0) :
    (-(η : ℂ)) • paramRedHamiltonian k ε η = negEtaRedHamiltonian k (ε : ℂ) (η : ℂ) := by
  rw [← map_ofReal_negEtaRedHamiltonianReal hk hε η,
    ← neg_smul_paramRedHamiltonianReal k ε hη, paramRedHamiltonian_eq_map_ofReal]
  ext ℓ ℓ'; simp

/-- At $\epsilon = 1 / \sqrt{n}$ and $\eta = 1 / (\gamma n)$ ($1 \le k$, $2k \le n$,
$\gamma \ne 0$), `paramRedHamiltonian` coincides with `redSearchHamiltonian n k γ`. -/
theorem paramRedHamiltonian_one_div_sqrt_eq_redSearchHamiltonian {n k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ n) {γ : ℝ} (hγ : γ ≠ 0) :
    paramRedHamiltonian k (1 / Real.sqrt n) (1 / (γ * (n : ℝ))) = redSearchHamiltonian n k γ := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  ext ℓ ℓ'
  simp only [paramRedHamiltonian_apply, redSearchHamiltonian_apply, redAdjMatrix_apply,
    redMarkedMatrix_apply,
    projWeightReal_one_div_sqrt_eq_projNormSeq hk h2k (Nat.le_of_lt_succ ℓ.2),
    projWeightReal_one_div_sqrt_eq_projNormSeq hk h2k (Nat.le_of_lt_succ ℓ'.2),
    rescaledEigReal_one_div_sqrt_eq_johnsonEigenvalue_div h2k (Nat.le_of_lt_succ ℓ.2)]
  push_cast; by_cases h : ℓ = ℓ'
  · subst h; simp only [↓reduceIte]; field_simp [hn_ne, hγ_ne]
  · simp [h]

/-- For $1 \le k$, $2k \le n$, and $\eta \ne 0$, `redSearchHamiltonian` at
$\gamma = (1 / \sqrt{n})^2 / \eta$ equals `paramRedHamiltonian k (1 / Real.sqrt n) η`. -/
theorem redSearchHamiltonian_div_eq_paramRedHamiltonian {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    {η : ℝ} (hη : η ≠ 0) :
    redSearchHamiltonian n k ((1 / Real.sqrt n) ^ 2 / η) =
      paramRedHamiltonian k (1 / Real.sqrt n) η := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : (1 / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  have hγ : (1 / Real.sqrt n) ^ 2 / η ≠ 0 := by
    rw [hsq]; exact div_ne_zero (one_div_ne_zero hn_pos.ne') hη
  rw [← paramRedHamiltonian_one_div_sqrt_eq_redSearchHamiltonian hk h2k hγ]
  congr 1; rw [hsq]; field_simp [hn_pos.ne', hη]

private lemma one_sub_int_mul_sq_pos {k : ℕ} {c : ℤ} (hk : 1 ≤ k) (hc : c ≤ (2 * k - 1 : ℕ))
    {ε : ℝ} (hε : ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) : 0 < 1 - (c : ℝ) * ε ^ 2 := by
  have hpos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * k - 1 by omega)
  have hlt : ((2 * k - 1 : ℕ) : ℝ) * ε ^ 2 < 1 := by
    simpa [mul_inv_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_left hε hpos
  have hle : (c : ℝ) * ε ^ 2 ≤ ((2 * k - 1 : ℕ) : ℝ) * ε ^ 2 := by
    rw [← Int.cast_natCast (2 * k - 1)]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr hc) (sq_nonneg ε)
  linarith

/-- Strict spectral gap $0 < r_0(\epsilon) - r_\ell(\epsilon)$ for $1 \le \ell \le k$ when
$\epsilon^2 < (2k - 1)^{-1}$. -/
theorem rescaledEigReal_zero_sub_pos {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) {ε : ℝ}
    (hε : ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    0 < rescaledEigReal k 0 ε - rescaledEigReal k ℓ ε := by
  rw [rescaledEigReal_zero_sub hℓk]
  exact mul_pos (Nat.cast_pos.mpr (by omega)) (one_sub_int_mul_sq_pos hk (by omega) hε)

/-- Each summand $p_\ell(\epsilon)^2 / (r_0(\epsilon) - r_\ell(\epsilon))$ is strictly positive for
$1 \le \ell \le k$ and $0 < \epsilon^2 < (2k - 1)^{-1}$. -/
theorem etaCircReal_summand_pos {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) {ε : ℝ}
    (hε0 : ε ≠ 0) (hε : ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    0 < projWeightReal k ℓ ε ^ 2 / (rescaledEigReal k 0 ε - rescaledEigReal k ℓ ε) := by
  refine div_pos ?_ (rescaledEigReal_zero_sub_pos hk hℓ1 hℓk hε)
  rw [projWeightReal_sq hk hℓk hε]
  have hpow : 0 < ε ^ (2 * (k - ℓ)) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hε0) _
  have hnum := one_sub_int_mul_sq_pos hk (c := 2 * (ℓ : ℤ) - 1) (by omega) hε
  have hprod : 0 < ∏ j ∈ Finset.Icc ℓ k, (1 - (((j : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2) :=
    Finset.prod_pos fun j hj ↦ one_sub_int_mul_sq_pos hk
      (by have := (Finset.mem_Icc.mp hj).2; omega) hε
  have hk_fac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hℓ_fac : (0 : ℝ) < ℓ.factorial := Nat.cast_pos.mpr ℓ.factorial_pos
  positivity

/-- Strict positivity $0 < \eta^\circ(\epsilon)$ for $1 \le k$ and $\epsilon^2 < (2k - 1)^{-1}$. -/
theorem etaCircReal_pos {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) : 0 < etaCircReal k ε := by
  rcases eq_or_ne ε 0 with rfl | hε0
  · rw [etaCircReal_zero hk]; exact Nat.cast_pos.mpr (by omega)
  · rw [etaCircReal_def, inv_pos]
    exact Finset.sum_pos (fun ℓ hℓ ↦ etaCircReal_summand_pos hk (Finset.mem_Icc.mp hℓ).1
      (Finset.mem_Icc.mp hℓ).2 hε0 hε) ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩

/-- Strict positivity $0 < \gamma^\circ(\epsilon)$ for $1 \le k$ and
$0 < \epsilon^2 < (2k - 1)^{-1}$. -/
theorem gammaCircReal_pos {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : ε ≠ 0)
    (hε : ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) : 0 < gammaCircReal k ε := by
  rw [gammaCircReal_def]
  exact mul_pos (sq_pos_of_ne_zero hε0) (Finset.sum_pos (fun ℓ hℓ ↦
    etaCircReal_summand_pos hk (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2 hε0 hε)
      ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩)

/-- Algebraic relation $\gamma^\circ(\epsilon) = \epsilon^2 / \eta^\circ(\epsilon)$. -/
theorem gammaCircReal_eq_sq_div_etaCircReal (k : ℕ) (ε : ℝ) :
    gammaCircReal k ε = ε ^ 2 / etaCircReal k ε := by
  rw [gammaCircReal_def, etaCircReal_def, div_inv_eq_mul]

/-- At $\epsilon = 1 / \sqrt{n}$ ($1 \le k$, $2k \le n$), both $\eta^\circ$ and $\gamma^\circ$ are
strictly positive and satisfy $\gamma^\circ = \epsilon^2 / \eta^\circ$. -/
theorem etaCircReal_and_gammaCircReal_one_div_sqrt {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    0 < etaCircReal k (1 / Real.sqrt n) ∧ 0 < gammaCircReal k (1 / Real.sqrt n) ∧
      gammaCircReal k (1 / Real.sqrt n) =
        (1 / Real.sqrt n) ^ 2 / etaCircReal k (1 / Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdisk : (1 / Real.sqrt n) ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, one_div]
    exact inv_strictAnti₀ (by exact_mod_cast (show 0 < 2 * k - 1 by omega))
      (by exact_mod_cast (show 2 * k - 1 < n by omega))
  exact ⟨etaCircReal_pos hk hdisk, gammaCircReal_pos hk (by positivity) hdisk,
    gammaCircReal_eq_sq_div_etaCircReal k _⟩

/-! ### 2. Section 3 Branches (`a = ±1`), Quadratic Roots, and State Decompositions -/

/-- Positive root $a_+(\rho) = (-\rho + \sqrt{\rho^2 + 4}) / 2$ of $1 / a - a = \rho$. -/
def quadBranchPlus (ρ : ℝ) : ℝ := (-ρ + Real.sqrt (ρ ^ 2 + 4)) / 2
theorem quadBranchPlus_def (ρ : ℝ) : quadBranchPlus ρ = (-ρ + Real.sqrt (ρ ^ 2 + 4)) / 2 := by rfl
/-- Negative root $a_-(\rho) = (-\rho - \sqrt{\rho^2 + 4}) / 2$ of $1 / a - a = \rho$. -/
def quadBranchMinus (ρ : ℝ) : ℝ := (-ρ - Real.sqrt (ρ ^ 2 + 4)) / 2
theorem quadBranchMinus_def (ρ : ℝ) : quadBranchMinus ρ = (-ρ - Real.sqrt (ρ ^ 2 + 4)) / 2 := by rfl

@[simp, grind =] theorem quadBranchPlus_zero : quadBranchPlus 0 = 1 := by
  rw [quadBranchPlus_def, zero_pow two_ne_zero, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num
@[simp, grind =] theorem quadBranchMinus_zero : quadBranchMinus 0 = -1 := by
  rw [quadBranchMinus_def, zero_pow two_ne_zero, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

/-- The positive quadratic branch $a_+(\rho)$ is strictly positive for all $\rho \in \mathbb{R}$. -/
theorem quadBranchPlus_pos (ρ : ℝ) : 0 < quadBranchPlus ρ := by
  rw [quadBranchPlus_def]
  have hlt : ρ < Real.sqrt (ρ ^ 2 + 4) := (le_abs_self ρ).trans_lt
    ((Real.sqrt_sq_eq_abs ρ).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg ρ) (by linarith))
  linarith
/-- The negative quadratic branch $a_-(\rho)$ is strictly negative for all $\rho \in \mathbb{R}$. -/
theorem quadBranchMinus_neg (ρ : ℝ) : quadBranchMinus ρ < 0 := by
  rw [quadBranchMinus_def]
  have hlt : -ρ < Real.sqrt (ρ ^ 2 + 4) := (neg_le_abs ρ).trans_lt
    ((Real.sqrt_sq_eq_abs ρ).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg ρ) (by linarith))
  linarith

/-- Nonvanishing $a_+(\rho) \ne 0$ for all $\rho \in \mathbb{R}$. -/
theorem quadBranchPlus_ne_zero (ρ : ℝ) : quadBranchPlus ρ ≠ 0 := (quadBranchPlus_pos ρ).ne'
/-- Nonvanishing $a_-(\rho) \ne 0$ for all $\rho \in \mathbb{R}$. -/
theorem quadBranchMinus_ne_zero (ρ : ℝ) : quadBranchMinus ρ ≠ 0 := (quadBranchMinus_neg ρ).ne
/-- Distinctness $a_+(\rho) \ne a_-(\rho)$ for all $\rho \in \mathbb{R}$. -/
theorem quadBranchPlus_ne_quadBranchMinus (ρ : ℝ) : quadBranchPlus ρ ≠ quadBranchMinus ρ :=
  ((quadBranchMinus_neg ρ).trans (quadBranchPlus_pos ρ)).ne'

/-- Vieta product $a_+(\rho) a_-(\rho) = -1$ for all $\rho \in \mathbb{R}$. -/
theorem quadBranchPlus_mul_quadBranchMinus (ρ : ℝ) :
    quadBranchPlus ρ * quadBranchMinus ρ = -1 := by
  rw [quadBranchPlus_def, quadBranchMinus_def]
  have hsq : Real.sqrt (ρ ^ 2 + 4) ^ 2 = ρ ^ 2 + 4 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Root identity $1 / a_+(\rho) - a_+(\rho) = \rho$ for all $\rho \in \mathbb{R}$. -/
theorem inv_sub_quadBranchPlus (ρ : ℝ) : 1 / quadBranchPlus ρ - quadBranchPlus ρ = ρ := by
  have hne := quadBranchPlus_ne_zero ρ
  calc 1 / quadBranchPlus ρ - quadBranchPlus ρ
      = (-quadBranchPlus ρ * quadBranchMinus ρ) / quadBranchPlus ρ - quadBranchPlus ρ := by
        rw [neg_mul, quadBranchPlus_mul_quadBranchMinus ρ, neg_neg]
    _ = -quadBranchMinus ρ - quadBranchPlus ρ := by field_simp [hne]
    _ = ρ := by rw [quadBranchPlus_def, quadBranchMinus_def]; ring

/-- Root identity $1 / a_-(\rho) - a_-(\rho) = \rho$ for all $\rho \in \mathbb{R}$. -/
theorem inv_sub_quadBranchMinus (ρ : ℝ) : 1 / quadBranchMinus ρ - quadBranchMinus ρ = ρ := by
  have hne := quadBranchMinus_ne_zero ρ
  calc 1 / quadBranchMinus ρ - quadBranchMinus ρ
      = (-quadBranchPlus ρ * quadBranchMinus ρ) / quadBranchMinus ρ - quadBranchMinus ρ := by
        rw [neg_mul, quadBranchPlus_mul_quadBranchMinus ρ, neg_neg]
    _ = -quadBranchPlus ρ - quadBranchMinus ρ := by field_simp [hne]
    _ = ρ := by rw [quadBranchPlus_def, quadBranchMinus_def]; ring

/-- Real coupling branch $\eta^+(\epsilon)$ ($a = +1$). -/
def etaPlus (k : ℕ) (ε : ℝ) : ℝ := etaRealBranch k 1 ε
theorem etaPlus_def (k : ℕ) (ε : ℝ) : etaPlus k ε = etaRealBranch k 1 ε := by rfl
/-- Real coupling branch $\eta^-(\epsilon)$ ($a = -1$). -/
def etaMinus (k : ℕ) (ε : ℝ) : ℝ := etaRealBranch k (-1) ε
theorem etaMinus_def (k : ℕ) (ε : ℝ) : etaMinus k ε = etaRealBranch k (-1) ε := by rfl
/-- Real eigenvalue branch $\lambda^+(\epsilon)$ ($a = +1$). -/
def lambdaPlus (k : ℕ) (ε : ℝ) : ℝ := lambdaRealBranch k 1 ε
theorem lambdaPlus_def (k : ℕ) (ε : ℝ) : lambdaPlus k ε = lambdaRealBranch k 1 ε := by rfl
/-- Real eigenvalue branch $\lambda^-(\epsilon)$ ($a = -1$). -/
def lambdaMinus (k : ℕ) (ε : ℝ) : ℝ := lambdaRealBranch k (-1) ε
theorem lambdaMinus_def (k : ℕ) (ε : ℝ) : lambdaMinus k ε = lambdaRealBranch k (-1) ε := by rfl
/-- Real eigenvector branch $\xi^+(\epsilon)$ ($a = +1$). -/
def xiPlus (k : ℕ) (ε : ℝ) : Fin (k + 1) → ℝ := xiRealBranch k 1 ε
theorem xiPlus_def (k : ℕ) (ε : ℝ) : xiPlus k ε = xiRealBranch k 1 ε := by rfl
/-- Real eigenvector branch $\xi^-(\epsilon)$ ($a = -1$). -/
def xiMinus (k : ℕ) (ε : ℝ) : Fin (k + 1) → ℝ := xiRealBranch k (-1) ε
theorem xiMinus_def (k : ℕ) (ε : ℝ) : xiMinus k ε = xiRealBranch k (-1) ε := by rfl
/-- Complexified eigenvector branch $\xi^+(\epsilon) \in \mathbb{C}^{k+1}$. -/
def xiPlusC (k : ℕ) (ε : ℝ) : Fin (k + 1) → ℂ := fun ℓ ↦ (xiPlus k ε ℓ : ℂ)
theorem xiPlusC_def (k : ℕ) (ε : ℝ) : xiPlusC k ε = fun ℓ ↦ (xiPlus k ε ℓ : ℂ) := by rfl
@[simp, grind =] theorem xiPlusC_apply (k : ℕ) (ε : ℝ) (ℓ : Fin (k + 1)) :
    xiPlusC k ε ℓ = (xiPlus k ε ℓ : ℂ) := by rfl
/-- Complexified eigenvector branch $\xi^-(\epsilon) \in \mathbb{C}^{k+1}$. -/
def xiMinusC (k : ℕ) (ε : ℝ) : Fin (k + 1) → ℂ := fun ℓ ↦ (xiMinus k ε ℓ : ℂ)
theorem xiMinusC_def (k : ℕ) (ε : ℝ) : xiMinusC k ε = fun ℓ ↦ (xiMinus k ε ℓ : ℂ) := by rfl
@[simp, grind =] theorem xiMinusC_apply (k : ℕ) (ε : ℝ) (ℓ : Fin (k + 1)) :
    xiMinusC k ε ℓ = (xiMinus k ε ℓ : ℂ) := by rfl
/-- Reduced Hamiltonian $H^+(\epsilon) = H(\epsilon, \eta^+(\epsilon))$. -/
def hamPlus (k : ℕ) (ε : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  paramRedHamiltonian k ε (etaPlus k ε)
theorem hamPlus_def (k : ℕ) (ε : ℝ) : hamPlus k ε = paramRedHamiltonian k ε (etaPlus k ε) := by rfl
/-- Reduced Hamiltonian $H^-(\epsilon) = H(\epsilon, \eta^-(\epsilon))$. -/
def hamMinus (k : ℕ) (ε : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  paramRedHamiltonian k ε (etaMinus k ε)
theorem hamMinus_def (k : ℕ) (ε : ℝ) :
    hamMinus k ε = paramRedHamiltonian k ε (etaMinus k ε) := by rfl
/-- Optimal search reduced Hamiltonian $H^\circ(\epsilon) = H(\epsilon, \eta^\circ(\epsilon))$. -/
def hamCirc (k : ℕ) (ε : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  paramRedHamiltonian k ε (etaCircReal k ε)
theorem hamCirc_def (k : ℕ) (ε : ℝ) :
    hamCirc k ε = paramRedHamiltonian k ε (etaCircReal k ε) := by rfl

@[simp, grind =] theorem etaPlus_zero (k : ℕ) : etaPlus k 0 = (k : ℝ) := by simp [etaPlus_def]
@[simp, grind =] theorem etaMinus_zero (k : ℕ) : etaMinus k 0 = (k : ℝ) := by simp [etaMinus_def]
@[simp, grind =] theorem lambdaPlus_zero (k : ℕ) : lambdaPlus k 0 = (k : ℝ) := by
  simp [lambdaPlus_def]
@[simp, grind =] theorem lambdaMinus_zero (k : ℕ) : lambdaMinus k 0 = (k : ℝ) := by
  simp [lambdaMinus_def]
@[simp, grind =] theorem xiPlus_zero (k : ℕ) : xiPlus k 0 = perturbBaseVecReal k 1 := by
  simp [xiPlus_def]
@[simp, grind =] theorem xiMinus_zero (k : ℕ) : xiMinus k 0 = perturbBaseVecReal k (-1) := by
  simp [xiMinus_def]
@[simp, grind =] theorem xiPlusC_zero (k : ℕ) : xiPlusC k 0 = perturbBaseVec k 1 := by ext ℓ; simp
@[simp, grind =] theorem xiMinusC_zero (k : ℕ) : xiMinusC k 0 = perturbBaseVec k (-1) := by
  ext ℓ; simp

/-- `hamPlus` is Hermitian for all $k$ and $\epsilon \in \mathbb{R}$. -/
theorem isHermitian_hamPlus (k : ℕ) (ε : ℝ) : (hamPlus k ε).IsHermitian :=
  isHermitian_paramRedHamiltonian k ε (etaPlus k ε)
/-- `hamMinus` is Hermitian for all $k$ and $\epsilon \in \mathbb{R}$. -/
theorem isHermitian_hamMinus (k : ℕ) (ε : ℝ) : (hamMinus k ε).IsHermitian :=
  isHermitian_paramRedHamiltonian k ε (etaMinus k ε)
/-- `hamCirc` is Hermitian for all $k$ and $\epsilon \in \mathbb{R}$. -/
theorem isHermitian_hamCirc (k : ℕ) (ε : ℝ) : (hamCirc k ε).IsHermitian :=
  isHermitian_paramRedHamiltonian k ε (etaCircReal k ε)

/-- At $\epsilon = 1 / \sqrt{n}$ ($1 \le k$, $2k \le n$), `redSearchHamiltonian` at
$\gamma^\circ(1 / \sqrt{n})$ coincides with `hamCirc k (1 / Real.sqrt n)`. -/
theorem redSearchHamiltonian_gammaCircReal_eq_hamCirc {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    redSearchHamiltonian n k (gammaCircReal k (1 / Real.sqrt n)) =
      hamCirc k (1 / Real.sqrt n) := by
  obtain ⟨hη_pos, _, hγ_eq⟩ := etaCircReal_and_gammaCircReal_one_div_sqrt hk h2k
  rw [hγ_eq, hamCirc_def, redSearchHamiltonian_div_eq_paramRedHamiltonian hk h2k hη_pos.ne']

/-- Closeness $\eta^+(\epsilon) - \eta^\circ(\epsilon) = O(\epsilon^{k+1})$ as $\epsilon \to 0$. -/
theorem isBigO_etaPlus_sub_etaCircReal {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ etaPlus k ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
  simpa only [etaPlus_def] using
    isBigO_etaRealBranch_of_sq_eq_one hk (by norm_num : (1 : ℝ) ^ 2 = 1)

/-- Closeness $\eta^-(\epsilon) - \eta^\circ(\epsilon) = O(\epsilon^{k+1})$ as $\epsilon \to 0$. -/
theorem isBigO_etaMinus_sub_etaCircReal {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ etaMinus k ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
  simpa only [etaMinus_def] using
    isBigO_etaRealBranch_of_sq_eq_one hk (by norm_num : (-1 : ℝ) ^ 2 = 1)

private lemma exp_mulVec_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {v : ι → ℂ} {μ : ℂ} (hAv : A *ᵥ v = μ • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp μ • v := by
  have hpow (m : ℕ) : (A ^ m) *ᵥ v = (μ ^ m) • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, ← pow_succ]
  let L₁ : Matrix ι ι ℂ →L[ℂ] (ι → ℂ) :=
    ({ toFun := fun M ↦ M *ᵥ v
       map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ v
       map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ v } :
      Matrix ι ι ℂ →ₗ[ℂ] (ι → ℂ)).toContinuousLinearMap
  let L₂ : ℂ →L[ℂ] (ι → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL L₁
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).mapL L₂
  have hterm : (fun m : ℕ ↦ L₁ ((m.factorial : ℂ)⁻¹ • A ^ m)) =
      (fun m : ℕ ↦ L₂ ((m.factorial : ℂ)⁻¹ • μ ^ m)) := funext fun m ↦ by
    simp [L₁, L₂, hpow m, smul_smul]
  rw [hterm] at h1; rw [Complex.exp_eq_exp_ℂ]; exact h1.unique h2

private lemma eventually_branch_eigenvector_and_exp {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      (-(etaRealBranch k a ε : ℂ)) •
          (paramRedHamiltonian k ε (etaRealBranch k a ε) *ᵥ
            (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ))) =
        (lambdaRealBranch k a ε : ℂ) • (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) ∧
      paramRedHamiltonian k ε (etaRealBranch k a ε) *ᵥ (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) =
        (-(lambdaRealBranch k a ε / etaRealBranch k a ε) : ℂ) •
          (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) ∧
      ∀ t : ℝ,
        NormedSpace.exp
            ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε (etaRealBranch k a ε)) *ᵥ
          (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) =
        Complex.exp
            (Complex.I * (lambdaRealBranch k a ε : ℂ) * (t : ℂ) / (etaRealBranch k a ε : ℂ)) •
          (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heta_ne : ∀ᶠ ε : ℝ in 𝓝 0, etaRealBranch k a ε ≠ 0 :=
    (analyticAt_etaRealBranch hk ha).continuousAt.eventually_ne (by simpa using hk_ne)
  filter_upwards [eventually_negEtaRedHamiltonianReal_mulVec_xiRealBranch hk ha, heta_ne] with
    ε heig hη
  have hreal : (-etaRealBranch k a ε) •
      (paramRedHamiltonianReal k ε (etaRealBranch k a ε) *ᵥ xiRealBranch k a ε) =
      lambdaRealBranch k a ε • xiRealBranch k a ε := by
    rw [← Matrix.smul_mulVec, neg_smul_paramRedHamiltonianReal k ε hη, heig]
  have h1 : (-(etaRealBranch k a ε : ℂ)) •
      (paramRedHamiltonian k ε (etaRealBranch k a ε) *ᵥ (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ))) =
      (lambdaRealBranch k a ε : ℂ) • (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) := by
    ext ℓ; have hℓ := congrFun hreal ℓ; rw [paramRedHamiltonian_eq_map_ofReal]
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, smul_eq_mul] at hℓ ⊢
    exact_mod_cast hℓ
  have hηc : (etaRealBranch k a ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have h2 : paramRedHamiltonian k ε (etaRealBranch k a ε) *ᵥ
      (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) =
      (-(lambdaRealBranch k a ε / etaRealBranch k a ε) : ℂ) •
        (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) := by
    have hinv := congrArg (fun v : Fin (k + 1) → ℂ ↦ (-(etaRealBranch k a ε : ℂ))⁻¹ • v) h1
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hηc), one_smul, smul_smul] at hinv
    rw [hinv]; congr 1; field_simp [hηc]
  refine ⟨h1, h2, fun t ↦ exp_mulVec_of_mulVec_eq_smul ?_⟩
  rw [Matrix.smul_mulVec, h2, smul_smul]; congr 1; field_simp [hηc]

/-- Eigenvector identity $-\eta^+(\epsilon) H^+(\epsilon) \xi^+(\epsilon) =
\lambda^+(\epsilon) \xi^+(\epsilon)$ near $\epsilon = 0$. -/
theorem eventually_neg_etaPlus_smul_hamPlus_mulVec_xiPlusC {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝 0, (-(etaPlus k ε : ℂ)) • (hamPlus k ε *ᵥ xiPlusC k ε) =
      (lambdaPlus k ε : ℂ) • xiPlusC k ε := by
  filter_upwards [eventually_branch_eigenvector_and_exp hk one_ne_zero] with ε h
  simpa only [etaPlus_def, hamPlus_def, xiPlusC_def, xiPlus_def, lambdaPlus_def] using h.1

/-- Rescaled eigenvector identity $H^+(\epsilon) \xi^+(\epsilon) =
-(\lambda^+(\epsilon) / \eta^+(\epsilon)) \xi^+(\epsilon)$ near $\epsilon = 0$. -/
theorem eventually_hamPlus_mulVec_xiPlusC {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      hamPlus k ε *ᵥ xiPlusC k ε = (-(lambdaPlus k ε / etaPlus k ε) : ℂ) • xiPlusC k ε := by
  filter_upwards [eventually_branch_eigenvector_and_exp hk one_ne_zero] with ε h
  simpa only [etaPlus_def, hamPlus_def, xiPlusC_def, xiPlus_def, lambdaPlus_def] using h.2.1

/-- Unitary evolution $\mathrm{e}^{-\mathrm{i} H^+(\epsilon) t} \xi^+(\epsilon) =
\mathrm{e}^{\mathrm{i} \lambda^+(\epsilon) t / \eta^+(\epsilon)} \xi^+(\epsilon)$ near
$\epsilon = 0$. -/
theorem eventually_exp_hamPlus_mulVec_xiPlusC {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ t : ℝ,
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • hamPlus k ε) *ᵥ xiPlusC k ε =
        Complex.exp (Complex.I * (lambdaPlus k ε : ℂ) * (t : ℂ) / (etaPlus k ε : ℂ)) •
          xiPlusC k ε := by
  filter_upwards [eventually_branch_eigenvector_and_exp hk one_ne_zero] with ε h
  simpa only [etaPlus_def, hamPlus_def, xiPlusC_def, xiPlus_def, lambdaPlus_def] using h.2.2

/-- Eigenvector identity $-\eta^-(\epsilon) H^-(\epsilon) \xi^-(\epsilon) =
\lambda^-(\epsilon) \xi^-(\epsilon)$ near $\epsilon = 0$. -/
theorem eventually_neg_etaMinus_smul_hamMinus_mulVec_xiMinusC {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝 0, (-(etaMinus k ε : ℂ)) • (hamMinus k ε *ᵥ xiMinusC k ε) =
      (lambdaMinus k ε : ℂ) • xiMinusC k ε := by
  filter_upwards [eventually_branch_eigenvector_and_exp hk (by norm_num : (-1 : ℝ) ≠ 0)] with ε h
  simpa only [etaMinus_def, hamMinus_def, xiMinusC_def, xiMinus_def, lambdaMinus_def] using h.1

/-- Rescaled eigenvector identity $H^-(\epsilon) \xi^-(\epsilon) =
-(\lambda^-(\epsilon) / \eta^-(\epsilon)) \xi^-(\epsilon)$ near $\epsilon = 0$. -/
theorem eventually_hamMinus_mulVec_xiMinusC {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      hamMinus k ε *ᵥ xiMinusC k ε = (-(lambdaMinus k ε / etaMinus k ε) : ℂ) • xiMinusC k ε := by
  filter_upwards [eventually_branch_eigenvector_and_exp hk (by norm_num : (-1 : ℝ) ≠ 0)] with ε h
  simpa only [etaMinus_def, hamMinus_def, xiMinusC_def, xiMinus_def, lambdaMinus_def] using h.2.1

/-- Unitary evolution $\mathrm{e}^{-\mathrm{i} H^-(\epsilon) t} \xi^-(\epsilon) =
\mathrm{e}^{\mathrm{i} \lambda^-(\epsilon) t / \eta^-(\epsilon)} \xi^-(\epsilon)$ near
$\epsilon = 0$. -/
theorem eventually_exp_hamMinus_mulVec_xiMinusC {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ t : ℝ,
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • hamMinus k ε) *ᵥ xiMinusC k ε =
        Complex.exp (Complex.I * (lambdaMinus k ε : ℂ) * (t : ℂ) / (etaMinus k ε : ℂ)) •
          xiMinusC k ε := by
  filter_upwards [eventually_branch_eigenvector_and_exp hk (by norm_num : (-1 : ℝ) ≠ 0)] with ε h
  simpa only [etaMinus_def, hamMinus_def, xiMinusC_def, xiMinus_def, lambdaMinus_def] using h.2.2

private lemma isLittleO_toLp_of_tendsto_zero {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    {F : ℝ → ι → 𝕜} {l : Filter ℝ} (hF : ∀ i : ι, Tendsto (fun ε ↦ F ε i) l (𝓝 0)) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (F ε)) =o[l] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff ℝ, tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_sum_zero_aux Finset.univ fun (i : ι) _ ↦ by simpa using (hF i).norm.pow 2)
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun ε ↦ by
    rw [Function.comp_apply, ← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (F ε)),
      Real.sqrt_sq (norm_nonneg _)]

private lemma continuousAt_xiPlusC {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (k + 1)) :
    ContinuousAt (fun ε : ℝ ↦ xiPlusC k ε ℓ) 0 :=
  (Complex.continuous_ofReal.continuousAt.comp
    (analyticAt_xiRealBranch hk one_ne_zero ℓ).continuousAt).congr
    (Eventually.of_forall fun _ ↦ by simp [xiPlus_def])

private lemma continuousAt_xiMinusC {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (k + 1)) :
    ContinuousAt (fun ε : ℝ ↦ xiMinusC k ε ℓ) 0 :=
  (Complex.continuous_ofReal.continuousAt.comp
    (analyticAt_xiRealBranch hk (by norm_num : (-1 : ℝ) ≠ 0) ℓ).continuousAt).congr
    (Eventually.of_forall fun _ ↦ by simp [xiMinus_def])

private lemma isLittleO_xiRealBranch_sub {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    (fun ε : ℝ ↦ xiRealBranch k a ε - perturbBaseVecReal k a) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff ℝ, tendsto_pi_nhds]; intro ℓ
  have h0 : xiRealBranch k a 0 ℓ = perturbBaseVecReal k a ℓ := congrFun (xiRealBranch_zero k a) ℓ
  simpa [h0] using (analyticAt_xiRealBranch hk ha ℓ).continuousAt.tendsto.sub_const
    (perturbBaseVecReal k a ℓ)

/-- Entrywise asymptotic $\xi^+(\epsilon) = (1, 0, \dots, 0, 1)^{\mathsf{T}} + o(1)$ as
$\epsilon \to 0$. -/
theorem isLittleO_xiPlus_sub_perturbBaseVecReal {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ xiPlus k ε - perturbBaseVecReal k 1) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [xiPlus_def] using isLittleO_xiRealBranch_sub hk one_ne_zero

/-- Euclidean asymptotic $\xi^+(\epsilon) = (1, 0, \dots, 0, 1)^{\mathsf{T}} + o(1)$ in $\ell^2$. -/
theorem isLittleO_toLp_xiPlus_sub_perturbBaseVecReal {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (xiPlus k ε - perturbBaseVecReal k 1)) =o[𝓝 0]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
  isLittleO_toLp_of_tendsto_zero (tendsto_pi_nhds.mp
    ((Asymptotics.isLittleO_one_iff ℝ).mp (isLittleO_xiPlus_sub_perturbBaseVecReal hk)))

/-- Entrywise asymptotic $\xi^-(\epsilon) = (-1, 0, \dots, 0, 1)^{\mathsf{T}} + o(1)$ as
$\epsilon \to 0$. -/
theorem isLittleO_xiMinus_sub_perturbBaseVecReal {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ xiMinus k ε - perturbBaseVecReal k (-1)) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [xiMinus_def] using isLittleO_xiRealBranch_sub hk (by norm_num : (-1 : ℝ) ≠ 0)

/-- Euclidean asymptotic $\xi^-(\epsilon) = (-1, 0, \dots, 0, 1)^{\mathsf{T}} + o(1)$ in
$\ell^2$. -/
theorem isLittleO_toLp_xiMinus_sub_perturbBaseVecReal {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (xiMinus k ε - perturbBaseVecReal k (-1))) =o[𝓝 0]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
  isLittleO_toLp_of_tendsto_zero (tendsto_pi_nhds.mp
    ((Asymptotics.isLittleO_one_iff ℝ).mp (isLittleO_xiMinus_sub_perturbBaseVecReal hk)))

/-- Complex $\ell^2$ asymptotic $\xi^+(\epsilon) = (1, 0, \dots, 0, 1)^{\mathsf{T}} + o(1)$. -/
theorem isLittleO_toLp_xiPlusC_sub_perturbBaseVec {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (xiPlusC k ε - perturbBaseVec k 1)) =o[𝓝 0]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
  isLittleO_toLp_of_tendsto_zero fun ℓ ↦ by
    have hc := (continuousAt_xiPlusC hk ℓ).tendsto.sub_const (perturbBaseVec k 1 ℓ)
    rwa [congrFun (xiPlusC_zero k) ℓ, sub_self] at hc

/-- Complex $\ell^2$ asymptotic $\xi^-(\epsilon) = (-1, 0, \dots, 0, 1)^{\mathsf{T}} + o(1)$. -/
theorem isLittleO_toLp_xiMinusC_sub_perturbBaseVec {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (xiMinusC k ε - perturbBaseVec k (-1))) =o[𝓝 0]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
  isLittleO_toLp_of_tendsto_zero fun ℓ ↦ by
    have hc := (continuousAt_xiMinusC hk ℓ).tendsto.sub_const (perturbBaseVec k (-1) ℓ)
    rwa [congrFun (xiMinusC_zero k) ℓ, sub_self] at hc

private lemma sum_perturbBaseVec_pair {k : ℕ} (hk : 1 ≤ k) {β : Type*} [AddCommMonoid β]
    {f : ℂ → ℂ → β} (hf0 : f 0 0 = 0) (a b : ℂ) :
    (∑ ℓ : Fin (k + 1), f (perturbBaseVec k a ℓ) (perturbBaseVec k b ℓ)) = f a b + f 1 1 := by
  have hk0 : k ≠ 0 := by omega
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := fun h ↦ hk0 (congrArg Fin.val h).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1))),
    Finset.sum_eq_single (Fin.last k)]
  · simp [hk0]
  · intro ℓ hℓ hlast
    simp [show (ℓ : ℕ) ≠ 0 from fun h ↦ (Finset.mem_erase.mp hℓ).1 (Fin.ext h),
      show (ℓ : ℕ) ≠ k from fun h ↦ hlast (Fin.ext h), hf0]
  · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hnot

/-- Squared $\ell^2$ norm limit $\|\xi^+(\epsilon)\|^2 \to 2$ as $\epsilon \to 0$. -/
theorem tendsto_norm_sq_xiPlusC {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (xiPlusC k ε)‖ ^ 2) (𝓝 0) (𝓝 2) := by
  have hsum := tendsto_sum_aux Finset.univ fun (ℓ : Fin (k + 1)) _ ↦
    ((continuousAt_xiPlusC hk ℓ).norm.pow 2).tendsto
  have hval : (∑ ℓ : Fin (k + 1), ‖xiPlusC k 0 ℓ‖ ^ 2) = 2 := by
    simp only [xiPlusC_zero]
    rw [sum_perturbBaseVec_pair hk (f := fun z _ : ℂ ↦ ‖z‖ ^ 2) (by simp) 1 1]; norm_num
  exact (hval ▸ hsum).congr fun _ ↦ (EuclideanSpace.norm_sq_eq _).symm

/-- Asymptotic $\|\xi^+(\epsilon)\|^2 = 2 + o(1)$ as $\epsilon \to 0$. -/
theorem isLittleO_norm_sq_xiPlusC_sub_two {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ ‖WithLp.toLp 2 (xiPlusC k ε)‖ ^ 2 - 2) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (Asymptotics.isLittleO_one_iff ℝ).mpr (by simpa using (tendsto_norm_sq_xiPlusC hk).sub_const 2)

/-- Squared $\ell^2$ norm limit $\|\xi^-(\epsilon)\|^2 \to 2$ as $\epsilon \to 0$. -/
theorem tendsto_norm_sq_xiMinusC {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (xiMinusC k ε)‖ ^ 2) (𝓝 0) (𝓝 2) := by
  have hsum := tendsto_sum_aux Finset.univ fun (ℓ : Fin (k + 1)) _ ↦
    ((continuousAt_xiMinusC hk ℓ).norm.pow 2).tendsto
  have hval : (∑ ℓ : Fin (k + 1), ‖xiMinusC k 0 ℓ‖ ^ 2) = 2 := by
    simp only [xiMinusC_zero]
    rw [sum_perturbBaseVec_pair hk (f := fun z _ : ℂ ↦ ‖z‖ ^ 2) (by simp) (-1) (-1)]; norm_num
  exact (hval ▸ hsum).congr fun _ ↦ (EuclideanSpace.norm_sq_eq _).symm

/-- Asymptotic $\|\xi^-(\epsilon)\|^2 = 2 + o(1)$ as $\epsilon \to 0$. -/
theorem isLittleO_norm_sq_xiMinusC_sub_two {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ ‖WithLp.toLp 2 (xiMinusC k ε)‖ ^ 2 - 2) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (Asymptotics.isLittleO_one_iff ℝ).mpr (by simpa using (tendsto_norm_sq_xiMinusC hk).sub_const 2)

/-- Asymptotic orthogonality $\langle \xi^+(\epsilon) \mid \xi^-(\epsilon) \rangle = o(1)$ as
$\epsilon \to 0$. -/
theorem isLittleO_inner_xiPlusC_xiMinusC {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ ⟪WithLp.toLp 2 (xiPlusC k ε), WithLp.toLp 2 (xiMinusC k ε)⟫_ℂ) =o[𝓝 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff ℝ]
  have hsum := tendsto_sum_aux Finset.univ fun (ℓ : Fin (k + 1)) _ ↦
    ((Complex.continuous_conj.continuousAt.comp (continuousAt_xiPlusC hk ℓ)).mul
      (continuousAt_xiMinusC hk ℓ)).tendsto
  have hval : (∑ ℓ : Fin (k + 1), starRingEnd ℂ (xiPlusC k 0 ℓ) * xiMinusC k 0 ℓ) = 0 := by
    simp only [xiPlusC_zero, xiMinusC_zero]
    rw [sum_perturbBaseVec_pair hk (f := fun z w : ℂ ↦ starRingEnd ℂ z * w) (by simp) 1 (-1)]; simp
  exact (hval ▸ hsum).congr fun _ ↦ by simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Entrywise decomposition $(1, 0, \dots, 0)^{\mathsf{T}} =
\frac{1}{2}\xi^+(\epsilon) - \frac{1}{2}\xi^-(\epsilon) + o(1)$ as $\epsilon \to 0$. -/
theorem isLittleO_single_zero_sub_xiPlusC_xiMinusC {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ Pi.single (0 : Fin (k + 1)) (1 : ℂ) -
      ((2 : ℂ)⁻¹ • xiPlusC k ε - (2 : ℂ)⁻¹ • xiMinusC k ε)) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff ℝ, tendsto_pi_nhds]; intro ℓ
  let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
  change Tendsto (fun ε : ℝ ↦ e₀ ℓ -
    ((2 : ℂ)⁻¹ * xiPlusC k ε ℓ - (2 : ℂ)⁻¹ * xiMinusC k ε ℓ)) (𝓝 0) (𝓝 0)
  have hlim := (tendsto_const_nhds (x := e₀ ℓ)).sub
    (((continuousAt_xiPlusC hk ℓ).tendsto.const_mul (2 : ℂ)⁻¹).sub
      ((continuousAt_xiMinusC hk ℓ).tendsto.const_mul (2 : ℂ)⁻¹))
  have hval : e₀ ℓ - ((2 : ℂ)⁻¹ * xiPlusC k 0 ℓ - (2 : ℂ)⁻¹ * xiMinusC k 0 ℓ) = 0 := by
    dsimp only [e₀]; simp only [xiPlusC_zero, xiMinusC_zero, perturbBaseVec_apply]
    by_cases h0 : ℓ = 0
    · subst h0; simp; norm_num
    · simp only [Pi.single_eq_of_ne h0, show (ℓ : ℕ) ≠ 0 from fun h ↦ h0 (Fin.ext h), ↓reduceIte]
      split_ifs <;> ring
  rwa [hval] at hlim

/-- Euclidean $\ell^2$ decomposition $(1, 0, \dots, 0)^{\mathsf{T}} =
\frac{1}{2}\xi^+(\epsilon) - \frac{1}{2}\xi^-(\epsilon) + o(1)$ as $\epsilon \to 0$. -/
theorem isLittleO_toLp_single_zero_sub_xiPlusC_xiMinusC {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (Pi.single (0 : Fin (k + 1)) (1 : ℂ) -
      ((2 : ℂ)⁻¹ • xiPlusC k ε - (2 : ℂ)⁻¹ • xiMinusC k ε))) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isLittleO_toLp_of_tendsto_zero (tendsto_pi_nhds.mp
    ((Asymptotics.isLittleO_one_iff ℝ).mp (isLittleO_single_zero_sub_xiPlusC_xiMinusC hk)))

/-- Coordinate vector $(p_0(\epsilon), \dots, p_k(\epsilon))^{\mathsf{T}} \in \mathbb{C}^{k+1}$ of
the marked state $|w\rangle = \sum_{\ell=0}^k p_\ell(\epsilon) |\lambda_\ell\rangle$. -/
def redMarkedState (k : ℕ) (ε : ℝ) : Fin (k + 1) → ℂ := fun ℓ ↦ (projWeightReal k ℓ.1 ε : ℂ)
theorem redMarkedState_def (k : ℕ) (ε : ℝ) :
    redMarkedState k ε = fun ℓ ↦ (projWeightReal k ℓ.1 ε : ℂ) := by rfl
@[simp, grind =] theorem redMarkedState_apply (k : ℕ) (ε : ℝ) (ℓ : Fin (k + 1)) :
    redMarkedState k ε ℓ = (projWeightReal k ℓ.1 ε : ℂ) := by rfl

@[simp, grind =] theorem redMarkedState_zero (k : ℕ) :
    redMarkedState k 0 = Pi.single (Fin.last k) (1 : ℂ) := by
  ext ℓ; rw [redMarkedState_apply]
  by_cases h : ℓ = Fin.last k
  · subst h; simp
  · simp [Pi.single_eq_of_ne h, projWeightReal_zero_of_lt
      (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ.2) fun heq ↦ h (Fin.ext heq))]

/-- Embedding `redMarkedState` at $\epsilon = 1 / \sqrt{|V|}$ ($1 \le k$, $2k \le |V|$) recovers
`vertexKet w`. -/
theorem eigCoordEmbed_redMarkedState {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card V) (w : JohnsonVertex V k) :
    eigCoordEmbed w (redMarkedState k (1 / Real.sqrt (Fintype.card V))) = vertexKet w := by
  rw [eigCoordEmbed_def, vertexKet_eq_sum_eigBasisKet h2k]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [redMarkedState_apply,
      projWeightReal_one_div_sqrt_eq_projNormSeq hk h2k (Nat.le_of_lt_succ ℓ.2)]

private lemma continuousAt_redMarkedState_apply {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (k + 1)) :
    ContinuousAt (fun ε : ℝ ↦ redMarkedState k ε ℓ) 0 := by
  have hℓ : ℓ.1 ≤ k := Nat.le_of_lt_succ ℓ.2
  have hdisk : ∀ᶠ ε : ℝ in 𝓝 0, ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ := by
    have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * k - 1 by omega)
    exact ((continuous_pow 2 : Continuous fun ε : ℝ ↦ ε ^ 2).continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using inv_pos.mpr hk'))
  refine ((analyticAt_projWeight_zero hk hℓ).continuousAt.comp_of_eq
    Complex.continuous_ofReal.continuousAt (by simp)).congr ?_
  filter_upwards [hdisk] with ε hε; exact (ofReal_projWeightReal hk hℓ hε).symm

/-- Asymptotic $|w(\epsilon)\rangle = (0, \dots, 0, 1)^{\mathsf{T}} + o(1)$ in $\ell^2$ as
$\epsilon \to 0$. -/
theorem isLittleO_toLp_redMarkedState_sub_single_last {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (redMarkedState k ε - Pi.single (Fin.last k) (1 : ℂ))) =o[𝓝 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  let ek : Fin (k + 1) → ℂ := Pi.single (Fin.last k) 1
  refine isLittleO_toLp_of_tendsto_zero fun ℓ ↦ ?_
  have hc := (continuousAt_redMarkedState_apply hk ℓ).tendsto.sub_const (ek ℓ)
  rwa [congrFun (redMarkedState_zero k) ℓ, sub_self] at hc

/-- Asymptotic decomposition $|w(\epsilon)\rangle =
\frac{1}{2}\xi^+(\epsilon) + \frac{1}{2}\xi^-(\epsilon) + o(1)$ in $\ell^2$ as $\epsilon \to 0$. -/
theorem isLittleO_toLp_redMarkedState_sub_xiPlusC_xiMinusC {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (redMarkedState k ε -
      ((2 : ℂ)⁻¹ • xiPlusC k ε + (2 : ℂ)⁻¹ • xiMinusC k ε))) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine isLittleO_toLp_of_tendsto_zero fun ℓ ↦ ?_
  change Tendsto (fun ε : ℝ ↦ redMarkedState k ε ℓ -
    ((2 : ℂ)⁻¹ * xiPlusC k ε ℓ + (2 : ℂ)⁻¹ * xiMinusC k ε ℓ)) (𝓝 0) (𝓝 0)
  have hlim := (continuousAt_redMarkedState_apply hk ℓ).tendsto.sub
    (((continuousAt_xiPlusC hk ℓ).tendsto.const_mul (2 : ℂ)⁻¹).add
      ((continuousAt_xiMinusC hk ℓ).tendsto.const_mul (2 : ℂ)⁻¹))
  have hval : redMarkedState k 0 ℓ -
      ((2 : ℂ)⁻¹ * xiPlusC k 0 ℓ + (2 : ℂ)⁻¹ * xiMinusC k 0 ℓ) = 0 := by
    have hk0 : k ≠ 0 := by omega
    simp only [redMarkedState_zero, xiPlusC_zero, xiMinusC_zero, perturbBaseVec_apply]
    by_cases hlast : ℓ = Fin.last k
    · subst hlast; simp [hk0]; norm_num
    · simp only [Pi.single_eq_of_ne hlast, show (ℓ : ℕ) ≠ k from fun h ↦ hlast (Fin.ext h),
        ↓reduceIte]
      split_ifs <;> ring
  rwa [hval] at hlim

/-! ### 3. Section 3.1 Derivative of $H(\epsilon, \eta)$, Running Time, and Propagator Closeness -/

/-- Parameter derivative $\partial_\eta H(\epsilon, \eta) =
\eta^{-2}\mathrm{diag}(r_0(\epsilon), \dots, r_k(\epsilon))$. -/
def paramRedHamiltonianDeriv (k : ℕ) (ε η : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  ((η ^ 2 : ℝ)⁻¹ : ℂ) • Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ (rescaledEigReal k ℓ.1 ε : ℂ))
theorem paramRedHamiltonianDeriv_def (k : ℕ) (ε η : ℝ) : paramRedHamiltonianDeriv k ε η =
    ((η ^ 2 : ℝ)⁻¹ : ℂ) •
      Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ (rescaledEigReal k ℓ.1 ε : ℂ)) := by rfl
@[simp, grind =] theorem paramRedHamiltonianDeriv_apply (k : ℕ) (ε η : ℝ) (ℓ ℓ' : Fin (k + 1)) :
    paramRedHamiltonianDeriv k ε η ℓ ℓ' =
      if ℓ = ℓ' then (((η ^ 2)⁻¹ : ℝ) : ℂ) * (rescaledEigReal k ℓ.1 ε : ℂ) else 0 := by
  simp [paramRedHamiltonianDeriv_def, Matrix.diagonal]

/-- Derivative $\partial_\eta H(\epsilon, \eta) =
\eta^{-2}\mathrm{diag}(r_0(\epsilon), \dots, r_k(\epsilon))$ for $\eta \ne 0$. -/
theorem hasDerivAt_paramRedHamiltonian (k : ℕ) (ε : ℝ) {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt (paramRedHamiltonian k ε) (paramRedHamiltonianDeriv k ε η) η := by
  rw [hasDerivAt_matrix_iff]; intro ℓ ℓ'
  by_cases h : ℓ = ℓ'
  · subst h
    have hreal : HasDerivAt (fun x : ℝ ↦ -(x⁻¹ * rescaledEigReal k ℓ.1 ε) -
        projWeightReal k ℓ.1 ε * projWeightReal k ℓ.1 ε)
        ((η ^ 2)⁻¹ * rescaledEigReal k ℓ.1 ε) η := by
      simpa using (((hasDerivAt_inv hη).mul_const (rescaledEigReal k ℓ.1 ε)).neg).sub_const
        (projWeightReal k ℓ.1 ε * projWeightReal k ℓ.1 ε)
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt η hreal).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [paramRedHamiltonian_apply]) |>.congr_deriv ?_
    simp [paramRedHamiltonianDeriv_apply]
  · simp only [paramRedHamiltonian_apply, paramRedHamiltonianDeriv_apply, h, ↓reduceIte,
      mul_zero, neg_zero, zero_sub]
    exact hasDerivAt_const η _

/-- Uniform entrywise bound $\|\partial_\eta H(\epsilon, \eta)_{\ell,\ell'}\| \le 16$ when
$1 \le k$, $|\epsilon| \le 1$, and $k / 2 \le \eta$. -/
theorem norm_paramRedHamiltonianDeriv_apply_le {k : ℕ} (hk : 1 ≤ k) {ε η : ℝ} (hε : |ε| ≤ 1)
    (hη : (k : ℝ) / 2 ≤ η) (ℓ ℓ' : Fin (k + 1)) :
    ‖paramRedHamiltonianDeriv k ε η ℓ ℓ'‖ ≤ 16 := by
  rw [paramRedHamiltonianDeriv_apply]; split_ifs with h
  · have hk_one : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hη_pos : 0 < η := by linarith
    have hε2 : ε ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ε) hε 2
    have hℓ_le : (ℓ.1 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ ℓ.2
    have hsub_le : ((k - ℓ.1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k ℓ.1
    have hsub_nn : (0 : ℝ) ≤ ((k - ℓ.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hadd_le : ((k + ℓ.1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by rw [Nat.cast_add]; linarith
    have hprod_nn : 0 ≤ ((k + ℓ.1 : ℕ) : ℝ) * ε ^ 2 := by positivity
    have hℓ_prod_nn : 0 ≤ (ℓ.1 : ℝ) * ε ^ 2 := by positivity
    have hprod_le : ((k + ℓ.1 : ℕ) : ℝ) * ε ^ 2 ≤ 2 * (k : ℝ) := by nlinarith [sq_nonneg ε]
    have hr_le : |rescaledEigReal k ℓ.1 ε| ≤ 4 * (k : ℝ) ^ 2 := by
      rw [rescaledEigReal_def, abs_le]; constructor <;> nlinarith [sq_nonneg ε]
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hη_pos)), inv_mul_eq_div,
      div_le_iff₀ (sq_pos_of_pos hη_pos)]
    nlinarith
  · simp

/-- Real-orthogonal diagonalization of $\mathrm{e}^{-\mathrm{i} H(\epsilon, \eta) s}$. -/
theorem exp_neg_I_smul_paramRedHamiltonian_eq_orthogonal_conj (k : ℕ) (ε η s : ℝ) :
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • paramRedHamiltonian k ε η) =
      ((Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_paramRedHamiltonianReal k ε η)).eigenvectorUnitary :
            Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).map Complex.ofReal *
        Matrix.diagonal (fun j ↦ Complex.exp (-Complex.I * (s : ℂ) *
          ((Matrix.isHermitian_iff_isSymm.mpr
            (isSymm_paramRedHamiltonianReal k ε η)).eigenvalues j : ℂ))) *
        (((Matrix.isHermitian_iff_isSymm.mpr
            (isSymm_paramRedHamiltonianReal k ε η)).eigenvectorUnitary :
              Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)ᵀ).map Complex.ofReal :=
  paramRedHamiltonian_eq_map_ofReal k ε η ▸
    exp_neg_I_smul_map_ofReal_eq_orthogonal_conj (isSymm_paramRedHamiltonianReal k ε η) s

/-- Every eigenvalue of $\mathrm{e}^{-\mathrm{i} H(\epsilon, \eta) s}$ has unit modulus. -/
theorem norm_eq_one_of_mem_spectrum_exp_paramRedHamiltonian (k : ℕ) (ε η s : ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      (NormedSpace.exp ((-Complex.I * (s : ℂ)) • paramRedHamiltonian k ε η))) : ‖μ‖ = 1 :=
  norm_eq_one_of_mem_spectrum_exp_neg_I_smul (isHermitian_paramRedHamiltonian k ε η) s hμ

/-- Uniform entrywise bound $\|(\mathrm{e}^{-\mathrm{i} H(\epsilon, \eta) s})_{i, j}\| \le k + 1$.
-/
theorem norm_exp_paramRedHamiltonian_apply_le (k : ℕ) (ε η s : ℝ) (i j : Fin (k + 1)) :
    ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) • paramRedHamiltonian k ε η) i j‖ ≤ (k + 1 : ℝ) := by
  simpa [Fintype.card_fin] using
    norm_exp_neg_I_smul_apply_le_card (isHermitian_paramRedHamiltonian k ε η) s i j

/-- Explicit uniform Lipschitz constant $R_k = 16 (k + 1)^2 > 0$ for propagator perturbation. -/
def propagatorLipConst (k : ℕ) : ℝ := 16 * ((k : ℝ) + 1) ^ 2
theorem propagatorLipConst_def (k : ℕ) : propagatorLipConst k = 16 * ((k : ℝ) + 1) ^ 2 := by rfl
/-- Strict positivity $0 < R_k$ for all $k \in \mathbb{N}$. -/
theorem propagatorLipConst_pos (k : ℕ) : 0 < propagatorLipConst k := by
  rw [propagatorLipConst_def]; positivity

/-- Mean-value entrywise perturbation bound for $\mathrm{e}^{-\mathrm{i} H(\epsilon, \eta) t}$ when
$1 \le k$, $|\epsilon| \le 1$, and $k / 2 \le \eta_1, \eta_2$. -/
theorem norm_exp_paramRedHamiltonian_sub_apply_le {k : ℕ} (hk : 1 ≤ k) {ε η₁ η₂ : ℝ}
    (hε : |ε| ≤ 1) (hη₁ : (k : ℝ) / 2 ≤ η₁) (hη₂ : (k : ℝ) / 2 ≤ η₂) (t : ℝ)
    (i j : Fin (k + 1)) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε η₁) i j -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε η₂) i j‖ ≤
      propagatorLipConst k * |t * (η₁ - η₂)| := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmem_ge : ∀ x ∈ Set.uIcc η₁ η₂, (k : ℝ) / 2 ≤ x := fun x hx ↦ (le_inf hη₁ hη₂).trans hx.1
  refine (norm_exp_neg_I_smul_sub_apply_le (fun x _ ↦ isHermitian_paramRedHamiltonian k ε x)
    (fun x hx ↦ hasDerivAt_paramRedHamiltonian k ε (by linarith [hmem_ge x hx]))
    (by norm_num : (0 : ℝ) ≤ 16)
    (fun x hx a b ↦ norm_paramRedHamiltonianDeriv_apply_le hk hε (hmem_ge x hx) a b)
    t i j).trans_eq ?_
  rw [propagatorLipConst_def, Fintype.card_fin, Nat.cast_add, Nat.cast_one]; ring

/-- Euclidean $\ell^2$ perturbation bound for $\mathrm{e}^{-\mathrm{i} H(\epsilon, \eta) t} v$ when
$1 \le k$, $|\epsilon| \le 1$, and $k / 2 \le \eta_1, \eta_2$. -/
theorem norm_toLp_exp_paramRedHamiltonian_sub_mulVec_le {k : ℕ} (hk : 1 ≤ k) {ε η₁ η₂ : ℝ}
    (hε : |ε| ≤ 1) (hη₁ : (k : ℝ) / 2 ≤ η₁) (hη₂ : (k : ℝ) / 2 ≤ η₂) (t : ℝ)
    (v : Fin (k + 1) → ℂ) :
    ‖WithLp.toLp 2 ((NormedSpace.exp ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε η₁) -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε η₂)) *ᵥ v)‖ ≤
      ((k : ℝ) + 1) * propagatorLipConst k * |t * (η₁ - η₂)| * ‖WithLp.toLp 2 v‖ := by
  have hR := propagatorLipConst_pos k
  refine (norm_toLp_mulVec_le_of_norm_apply_le (by positivity)
    (fun i j ↦ norm_exp_paramRedHamiltonian_sub_apply_le hk hε hη₁ hη₂ t i j) v).trans_eq ?_
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; ring

/-- Continuum running time $t_{\mathrm{run}}(\epsilon) = \frac{\pi}{2 \sqrt{k!}\,\epsilon^k}$. -/
def runTimeEps (k : ℕ) (ε : ℝ) : ℝ := Real.pi / (2 * Real.sqrt k.factorial * ε ^ k)
theorem runTimeEps_def (k : ℕ) (ε : ℝ) :
    runTimeEps k ε = Real.pi / (2 * Real.sqrt k.factorial * ε ^ k) := by rfl
/-- Discrete running time $t_{\mathrm{run}}(n, k) = \frac{\pi n^{k/2}}{2 \sqrt{k!}}$. -/
def runTimeNat (n k : ℕ) : ℝ := Real.pi * (n : ℝ) ^ ((k : ℝ) / 2) / (2 * Real.sqrt k.factorial)
theorem runTimeNat_def (n k : ℕ) :
    runTimeNat n k = Real.pi * (n : ℝ) ^ ((k : ℝ) / 2) / (2 * Real.sqrt k.factorial) := by rfl

/-- Exact bridge $t_{\mathrm{run}}(n, k) = t_{\mathrm{run}}(1 / \sqrt{n})$ for $0 < n$. -/
theorem runTimeNat_eq_runTimeEps {n : ℕ} (hn : 0 < n) (k : ℕ) :
    runTimeNat n k = runTimeEps k (1 / Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (Real.sqrt n) ^ k = (n : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n ^ ((1 : ℝ) / 2)),
      ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
  have hk_ne : Real.sqrt k.factorial ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr k.factorial_pos)
  have hpow_ne : (n : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [runTimeNat_def, runTimeEps_def, div_pow, one_pow, hpow]; field_simp [hk_ne, hpow_ne]

/-- Scaling bound $t_{\mathrm{run}}(\epsilon) = O(1 / \epsilon^k)$ along any filter on
$\mathbb{R}$. -/
theorem isBigO_runTimeEps (k : ℕ) (l : Filter ℝ) :
    runTimeEps k =O[l] (fun ε : ℝ ↦ 1 / ε ^ k) := by
  refine Asymptotics.IsBigO.of_bound (Real.pi / (2 * Real.sqrt k.factorial)) ?_
  filter_upwards with ε
  rw [runTimeEps_def, Real.norm_eq_abs, Real.norm_eq_abs,
    show Real.pi / (2 * Real.sqrt k.factorial * ε ^ k) =
      (Real.pi / (2 * Real.sqrt k.factorial)) * (1 / ε ^ k) by ring,
    abs_mul, abs_of_nonneg (by positivity)]

/-- Asymptotic equivalence $t_{\mathrm{run}}(n, k) / (\pi \sqrt{\binom{n}{k}} / 2) \to 1$ as
$n \to \infty$. -/
theorem tendsto_runTimeNat_div_grover (k : ℕ) :
    Tendsto (fun n : ℕ ↦ runTimeNat n k / (Real.pi * Real.sqrt (n.choose k : ℝ) / 2))
      atTop (𝓝 1) := by
  have hsqrt : Tendsto
      (fun n : ℕ ↦ Real.sqrt ((n.choose k : ℝ) / ((n : ℝ) ^ k / (k.factorial : ℝ))))
      atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp (Real.tendsto_choose_div_pow_div_factorial k)
    rw [Real.sqrt_one] at h; exact h.congr fun _ ↦ rfl
  have hinv := hsqrt.inv₀ one_ne_zero
  rw [inv_one] at hinv; refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hkn : k ≤ n := (le_max_left k 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right k 1).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq_choose : Real.sqrt (n.choose k : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hkn))).ne'
  have hk_ne : Real.sqrt k.factorial ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr k.factorial_pos)
  have hpow_ne : (n : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hsqrt_pow : Real.sqrt ((n : ℝ) ^ k) = (n : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn_pos.le]; congr 1; ring
  rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (by positivity), hsqrt_pow, runTimeNat_def]
  field_simp [Real.pi_ne_zero, hsq_choose, hk_ne, hpow_ne]

private lemma continuousAt_etaCircReal {k : ℕ} (hk : 1 ≤ k) : ContinuousAt (etaCircReal k) 0 := by
  have hdisk : ∀ᶠ ε : ℝ in 𝓝 0, ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ := by
    have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * k - 1 by omega)
    exact ((continuous_pow 2 : Continuous fun ε : ℝ ↦ ε ^ 2).continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using inv_pos.mpr hk'))
  refine (Complex.continuous_re.continuousAt.comp
    ((analyticAt_etaCirc hk).continuousAt.comp_of_eq
      Complex.continuous_ofReal.continuousAt (by simp))).congr ?_
  filter_upwards [hdisk] with ε hε
  have hcast : ((etaCircReal k ε : ℝ) : ℂ) = etaCirc k (ε : ℂ) := by
    rw [etaCircReal_def, etaCirc_def, Complex.ofReal_inv, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Complex.ofReal_div, Complex.ofReal_pow,
      ofReal_projWeightReal hk (Finset.mem_Icc.mp hℓ).2 hε,
      Complex.ofReal_sub, ofReal_rescaledEigReal, ofReal_rescaledEigReal]
  simpa using congrArg Complex.re hcast.symm

/-- Uniform operator-norm bound $\mathrm{e}^{-\mathrm{i} H(\epsilon, \eta(\epsilon)) t(\epsilon)} =
O(1)$ along any filter on $\mathbb{R}$. -/
theorem isBigO_exp_paramRedHamiltonian (k : ℕ) (η t : ℝ → ℝ) (l : Filter ℝ) :
    (fun ε : ℝ ↦
      NormedSpace.exp ((-Complex.I * (t ε : ℂ)) • paramRedHamiltonian k ε (η ε))) =O[l]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_; filter_upwards with ε
  rw [Real.norm_eq_abs, abs_one, mul_one, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa [Matrix.toLpLin_apply] using (norm_toLp_exp_neg_I_smul_mulVec
    (isHermitian_paramRedHamiltonian k ε (η ε)) (t ε) x.ofLp).le

private lemma isBigO_runTimeEps_mul_eta_diff {k : ℕ} {η_tilde : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1))) :
    (fun ε : ℝ ↦ runTimeEps k ε * (η_tilde ε - etaCircReal k ε)) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ε) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hη.mono nhdsWithin_le_nhds)
  refine Asymptotics.IsBigO.of_bound (Real.pi / (2 * Real.sqrt k.factorial) * |C|) ?_
  filter_upwards [hC, self_mem_nhdsWithin] with ε hε hε_pos
  have hε_gt : (0 : ℝ) < ε := hε_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hε_gt, pow_succ] at hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε_gt]
  have h1 : |runTimeEps k ε * (η_tilde ε - etaCircReal k ε)| =
      Real.pi / (2 * Real.sqrt k.factorial) * (|η_tilde ε - etaCircReal k ε| / ε ^ k) := by
    rw [runTimeEps_def, abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : 0 < 2 * Real.sqrt k.factorial), abs_of_pos (pow_pos hε_gt k)]
    ring
  have hdiv : |η_tilde ε - etaCircReal k ε| / ε ^ k ≤ |C| * ε := by
    rw [div_le_iff₀ (pow_pos hε_gt k)]
    exact (hε.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))).trans_eq (by ring)
  rw [h1]; exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)

private lemma eventually_coupling_bounds {k : ℕ} (hk : 1 ≤ k) {η_tilde : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1))) :
    ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 ∧ (k : ℝ) / 2 ≤ etaCircReal k ε ∧ (k : ℝ) / 2 ≤ η_tilde ε := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpow0 : Tendsto (fun ε : ℝ ↦ ε ^ (k + 1)) (𝓝 0) (𝓝 0) := by
    have hp := ((continuous_pow (k + 1) : Continuous fun ε : ℝ ↦ ε ^ (k + 1)).continuousAt
      (x := 0)).tendsto
    rwa [zero_pow (by omega : k + 1 ≠ 0)] at hp
  have hcirc_lim : Tendsto (etaCircReal k) (𝓝 0) (𝓝 (k : ℝ)) := by
    simpa only [etaCircReal_zero hk] using (continuousAt_etaCircReal hk).tendsto
  have htilde_lim : Tendsto η_tilde (𝓝 0) (𝓝 (k : ℝ)) := by
    simpa using (hη.trans_tendsto hpow0).add hcirc_lim
  have heps : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num))
  have hlt : (k : ℝ) / 2 < (k : ℝ) := by linarith
  filter_upwards [heps, hcirc_lim.eventually (lt_mem_nhds hlt),
    htilde_lim.eventually (lt_mem_nhds hlt)] with _ h1 h2 h3
  exact ⟨h1.le, h2.le, h3.le⟩

/-- Entrywise propagator closeness at $t_{\mathrm{run}}(\epsilon)$ for any coupling
$\tilde{\eta}(\epsilon) = \eta^\circ(\epsilon) + O(\epsilon^{k+1})$ as $\epsilon \to 0^+$. -/
theorem isLittleO_exp_paramRedHamiltonian_runTimeEps_sub_hamCirc_apply {k : ℕ} (hk : 1 ≤ k)
    {η_tilde : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    (i j : Fin (k + 1)) :
    (fun ε : ℝ ↦
      NormedSpace.exp
          ((-Complex.I * (runTimeEps k ε : ℂ)) • paramRedHamiltonian k ε (η_tilde ε)) i j -
        NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamCirc k ε) i j) =o[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hO : (fun ε : ℝ ↦
      NormedSpace.exp
          ((-Complex.I * (runTimeEps k ε : ℂ)) • paramRedHamiltonian k ε (η_tilde ε)) i j -
        NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamCirc k ε) i j) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ runTimeEps k ε * (η_tilde ε - etaCircReal k ε)) := by
    refine Asymptotics.IsBigO.of_bound (propagatorLipConst k) ?_
    filter_upwards [(eventually_coupling_bounds hk hη).filter_mono nhdsWithin_le_nhds] with
      ε ⟨hε1, hcirc, htilde⟩
    rw [Real.norm_eq_abs, hamCirc_def]
    exact norm_exp_paramRedHamiltonian_sub_apply_le hk hε1 htilde hcirc (runTimeEps k ε) i j
  exact (hO.trans (isBigO_runTimeEps_mul_eta_diff hη)).trans_isLittleO
    ((Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_id.mono_left nhdsWithin_le_nhds))

/-- Operator-norm propagator closeness at $t_{\mathrm{run}}(\epsilon)$ for any coupling
$\tilde{\eta}(\epsilon) = \eta^\circ(\epsilon) + O(\epsilon^{k+1})$ as $\epsilon \to 0^+$. -/
theorem isLittleO_exp_paramRedHamiltonian_runTimeEps_sub_hamCirc {k : ℕ} (hk : 1 ≤ k)
    {η_tilde : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1))) :
    (fun ε : ℝ ↦
      NormedSpace.exp
          ((-Complex.I * (runTimeEps k ε : ℂ)) • paramRedHamiltonian k ε (η_tilde ε)) -
        NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamCirc k ε)) =o[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff ℝ]
  have hsum := tendsto_sum_zero_aux Finset.univ fun (i : Fin (k + 1)) _ ↦
    tendsto_sum_zero_aux Finset.univ fun (j : Fin (k + 1)) _ ↦ by
      simpa using ((Asymptotics.isLittleO_one_iff ℝ).mp
        (isLittleO_exp_paramRedHamiltonian_runTimeEps_sub_hamCirc_apply hk hη i j)).smul_const
          (Matrix.single i j (1 : ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
  exact hsum.congr fun _ ↦ by ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

private lemma isLittleO_toLp_mulVec_of_isLittleO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {v : ℝ → ι → ℂ} {l : Filter ℝ}
    (hM : M =o[l] (fun _ : ℝ ↦ (1 : ℝ)))
    (hv : (fun ε : ℝ ↦ WithLp.toLp 2 (v ε)) =O[l] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (M ε *ᵥ v ε)) =o[l] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hle : (fun ε : ℝ ↦ WithLp.toLp 2 (M ε *ᵥ v ε)) =O[l]
      (fun ε : ℝ ↦ ‖M ε‖ * ‖WithLp.toLp 2 (v ε)‖) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ε ↦ by
      simpa [one_mul] using Matrix.l2_opNorm_mulVec (M ε) (WithLp.toLp 2 (v ε)))
  simpa using hle.trans_isLittleO (hM.norm_left.mul_isBigO hv.norm_left)

/-- Vector propagator closeness in $\ell^2$ at $t_{\mathrm{run}}(\epsilon)$ for any coupling
$\tilde{\eta}(\epsilon) = \eta^\circ(\epsilon) + O(\epsilon^{k+1})$ and $O(1)$ vector family. -/
theorem isLittleO_toLp_exp_paramRedHamiltonian_runTimeEps_sub_hamCirc_mulVec {k : ℕ} (hk : 1 ≤ k)
    {η_tilde : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    {v : ℝ → Fin (k + 1) → ℂ}
    (hv : (fun ε : ℝ ↦ WithLp.toLp 2 (v ε)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ WithLp.toLp 2
      ((NormedSpace.exp
          ((-Complex.I * (runTimeEps k ε : ℂ)) • paramRedHamiltonian k ε (η_tilde ε)) -
        NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamCirc k ε)) *ᵥ v ε)) =o[𝓝[>]
      (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isLittleO_toLp_mulVec_of_isLittleO
    (isLittleO_exp_paramRedHamiltonian_runTimeEps_sub_hamCirc hk hη) hv

/-- Operator-norm closeness $\mathrm{e}^{-\mathrm{i} H^+(\epsilon) t_{\mathrm{run}}(\epsilon)} =
\mathrm{e}^{-\mathrm{i} H^\circ(\epsilon) t_{\mathrm{run}}(\epsilon)} + o(1)$ as $\epsilon \to
0^+$. -/
theorem isLittleO_exp_hamPlus_runTimeEps_sub_hamCirc {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamPlus k ε) -
      NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamCirc k ε)) =o[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [hamPlus_def] using
    isLittleO_exp_paramRedHamiltonian_runTimeEps_sub_hamCirc hk (isBigO_etaPlus_sub_etaCircReal hk)

/-- Vector closeness $(\mathrm{e}^{-\mathrm{i} H^+ t_{\mathrm{run}}} -
\mathrm{e}^{-\mathrm{i} H^\circ t_{\mathrm{run}}}) v(\epsilon) = o(1)$ in $\ell^2$ for $O(1)$
vectors. -/
theorem isLittleO_toLp_exp_hamPlus_runTimeEps_sub_hamCirc_mulVec {k : ℕ} (hk : 1 ≤ k)
    {v : ℝ → Fin (k + 1) → ℂ}
    (hv : (fun ε : ℝ ↦ WithLp.toLp 2 (v ε)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ WithLp.toLp 2
      ((NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamPlus k ε) -
        NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamCirc k ε)) *ᵥ v ε)) =o[𝓝[>]
      (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isLittleO_toLp_mulVec_of_isLittleO (isLittleO_exp_hamPlus_runTimeEps_sub_hamCirc hk) hv

/-- Operator-norm closeness $\mathrm{e}^{-\mathrm{i} H^-(\epsilon) t_{\mathrm{run}}(\epsilon)} =
\mathrm{e}^{-\mathrm{i} H^\circ(\epsilon) t_{\mathrm{run}}(\epsilon)} + o(1)$ as $\epsilon \to
0^+$. -/
theorem isLittleO_exp_hamMinus_runTimeEps_sub_hamCirc {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamMinus k ε) -
      NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamCirc k ε)) =o[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [hamMinus_def] using
    isLittleO_exp_paramRedHamiltonian_runTimeEps_sub_hamCirc hk (isBigO_etaMinus_sub_etaCircReal hk)

/-- Vector closeness $(\mathrm{e}^{-\mathrm{i} H^- t_{\mathrm{run}}} -
\mathrm{e}^{-\mathrm{i} H^\circ t_{\mathrm{run}}}) v(\epsilon) = o(1)$ in $\ell^2$ for $O(1)$
vectors. -/
theorem isLittleO_toLp_exp_hamMinus_runTimeEps_sub_hamCirc_mulVec {k : ℕ} (hk : 1 ≤ k)
    {v : ℝ → Fin (k + 1) → ℂ}
    (hv : (fun ε : ℝ ↦ WithLp.toLp 2 (v ε)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ WithLp.toLp 2
      ((NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamMinus k ε) -
        NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamCirc k ε)) *ᵥ v ε)) =o[𝓝[>]
      (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isLittleO_toLp_mulVec_of_isLittleO (isLittleO_exp_hamMinus_runTimeEps_sub_hamCirc hk) hv

end Papers.arxiv_2108_01992
