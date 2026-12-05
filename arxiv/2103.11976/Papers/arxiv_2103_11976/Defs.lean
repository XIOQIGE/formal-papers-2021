module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Akshay, D. Rabinovich, E. Campos, J.
   Biamonte, "Parameter Concentration in Quantum Approximate Optimization", arXiv:2103.11976v1,
   https://arxiv.org/abs/2103.11976v1, DOI: https://doi.org/10.1103/PhysRevA.104.L010401. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Core Definitions and Operator Identities for QAOA Variational State Preparation

This module formalizes Section 2 and Section 3 of
V. Akshay, D. Rabinovich, E. Campos, and J. Biamonte, *"Parameter Concentration in Quantum
Approximate Optimization"* (`arXiv:2103.11976v1`, DOI `10.1103/PhysRevA.104.L010401`), built on
canonical `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.pauliX`, and
`NormedSpace.exp` matrix exponentials.

## Main definitions

- `Papers.arxiv_2103_11976.QAOAParams`: $p$-depth QAOA parameter tuple
  $(\boldsymbol{\gamma}, \boldsymbol{\beta}) \in \mathbb{R}^p \times \mathbb{R}^p$, its
  fundamental domain $[0, 2\pi)^p \times [0, \pi)^p$ (`QAOAParams.InDomain`), squared Euclidean
  parameter distance (`QAOAParams.sqDist`), and reflection symmetry (`QAOAParams.reflect`).
- `Papers.arxiv_2103_11976.plusState`, `Papers.arxiv_2103_11976.sitePauliX`,
  `Papers.arxiv_2103_11976.mixerHamiltonian`, `Papers.arxiv_2103_11976.targetProj`,
  `Papers.arxiv_2103_11976.problemHamiltonian`: initial state $\ket{+}^{\otimes n}$, one-body
  mixer $\mathcal{H}_x = \sum_{i=1}^n X_i$, projector $\ketbra{t}{t}$, and problem Hamiltonian
  $\mathcal{H}_z = \mathbb{1} - \ketbra{t}{t}$.
- `Papers.arxiv_2103_11976.mixerUnitary`, `Papers.arxiv_2103_11976.phaseUnitary`,
  `Papers.arxiv_2103_11976.qaoaState`: matrix exponentials $e^{-i\beta \mathcal{H}_x}$,
  $e^{-i\gamma \ketbra{t}{t}}$, and the $p$-depth QAOA ansatz state (eq. (1)).
- `Papers.arxiv_2103_11976.qaoaAmplitude`, `Papers.arxiv_2103_11976.qaoaOverlap`,
  `Papers.arxiv_2103_11976.qaoaEnergy`: target amplitude $\braket{t}{\psi}$, overlap
  $|\braket{t}{\psi}|^2$, and energy expectation $\bra{\psi}\mathcal{H}_z\ket{\psi}$.
- `Papers.arxiv_2103_11976.IsOptimalParams`, `Papers.arxiv_2103_11976.optimalParamSet`,
  `Papers.arxiv_2103_11976.ParameterConcentratesWith`,
  `Papers.arxiv_2103_11976.ParameterConcentrates`: formalization of Definition 1
  (`Parameter Concentration`, `main.tex:84-89`).

## Main results

- Exact closed-form evaluation of `phaseUnitary` and `mixerUnitary` from `NormedSpace.exp`
  (`phaseUnitary_eq`, `mixerUnitary_apply`), unitarity, norm preservation of `qaoaState`
  (`norm_qaoaState`), and the pointwise energy–overlap equivalence of eq. (2)
  (`qaoaEnergy_eq_one_sub_overlap`, `isOptimalParams_iff_max_overlap`).
- Bridge from `ParameterConcentratesWith` to `Asymptotics.IsBigO`
  (`ParameterConcentratesWith.exists_isBigO_seq`).
- Additional general-$p$ results (`optimalParamSet_nonempty`,
  `sInf_qaoaEnergy_eq_one_sub_sSup_qaoaOverlap`, `qaoaOverlap_reflect`,
  `qaoaOverlap_target_indep`, `qaoaAmplitude_succ`, `norm_scaledAmplitude_le`, and
  `tendsto_scaledAmplitude_leadingAnsatz`) are proved in `GeneralDepth.lean`.
-/

public section

namespace Papers.arxiv_2103_11976

open Complex Cslib.Quantum Finset Matrix
open scoped BigOperators InnerProductSpace Real

/-! ### Parameter spaces and Definition 1 (Parameter Concentration) -/

/-- A $p$-depth QAOA parameter pair $(\boldsymbol{\gamma}, \boldsymbol{\beta}) \in
\mathbb{R}^p \times \mathbb{R}^p$. -/
@[ext]
structure QAOAParams (p : ℕ) where
  /-- Cost-Hamiltonian angles $\gamma_1, \dots, \gamma_p$. -/
  gamma : Fin p → ℝ
  /-- Mixer-Hamiltonian angles $\beta_1, \dots, \beta_p$. -/
  beta : Fin p → ℝ

namespace QAOAParams

/-- Fundamental parameter domain $\gamma_k \in [0, 2\pi)$ and $\beta_k \in [0, \pi)$ for every
layer $k$ (`main.tex:82`, `main.tex:105`). -/
@[expose]
def InDomain {p : ℕ} (θ : QAOAParams p) : Prop :=
  (∀ k : Fin p, 0 ≤ θ.gamma k ∧ θ.gamma k < 2 * Real.pi) ∧
    (∀ k : Fin p, 0 ≤ θ.beta k ∧ θ.beta k < Real.pi)

/-- Reflection symmetry $(\gamma_k, \beta_k) \mapsto (2\pi - \gamma_k, \pi - \beta_k)$ linking
the two symmetric branches of optimal parameters (`main.tex:175`, Figure 4). -/
noncomputable def reflect {p : ℕ} (θ : QAOAParams p) : QAOAParams p where
  gamma k := 2 * Real.pi - θ.gamma k
  beta k := Real.pi - θ.beta k

@[simp]
theorem reflect_gamma {p : ℕ} (θ : QAOAParams p) (k : Fin p) :
    θ.reflect.gamma k = 2 * Real.pi - θ.gamma k := by rfl

@[simp]
theorem reflect_beta {p : ℕ} (θ : QAOAParams p) (k : Fin p) :
    θ.reflect.beta k = Real.pi - θ.beta k := by rfl

@[simp]
theorem reflect_reflect {p : ℕ} (θ : QAOAParams p) : θ.reflect.reflect = θ := by
  ext k <;> simp [reflect]

/-- Squared Euclidean distance $|\boldsymbol{\beta}' - \boldsymbol{\beta}|^2 +
|\boldsymbol{\gamma}' - \boldsymbol{\gamma}|^2$ between two $p$-depth parameter vectors
(`main.tex:87`). -/
def sqDist {p : ℕ} (θ₁ θ₂ : QAOAParams p) : ℝ :=
  (∑ k : Fin p, (θ₁.beta k - θ₂.beta k) ^ 2) + (∑ k : Fin p, (θ₁.gamma k - θ₂.gamma k) ^ 2)

theorem sqDist_eq_sum {p : ℕ} (θ₁ θ₂ : QAOAParams p) :
    sqDist θ₁ θ₂ =
      (∑ k : Fin p, (θ₁.beta k - θ₂.beta k) ^ 2) + (∑ k : Fin p, (θ₁.gamma k - θ₂.gamma k) ^ 2) :=
  by rfl

theorem sqDist_nonneg {p : ℕ} (θ₁ θ₂ : QAOAParams p) : 0 ≤ sqDist θ₁ θ₂ := by
  unfold sqDist
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem sqDist_comm {p : ℕ} (θ₁ θ₂ : QAOAParams p) : sqDist θ₁ θ₂ = sqDist θ₂ θ₁ := by
  unfold sqDist
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem sqDist_reflect {p : ℕ} (θ₁ θ₂ : QAOAParams p) :
    sqDist θ₁.reflect θ₂.reflect = sqDist θ₁ θ₂ := by
  unfold sqDist
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by simp [reflect]; ring

/-- If all coordinates of `θ` lie in the open interior `(0, 2π) × (0, π)`, then `θ.reflect`
lies in `InDomain`. -/
theorem reflect_inDomain {p : ℕ} {θ : QAOAParams p}
    (hγ : ∀ k, 0 < θ.gamma k ∧ θ.gamma k < 2 * Real.pi)
    (hβ : ∀ k, 0 < θ.beta k ∧ θ.beta k < Real.pi) : θ.reflect.InDomain := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have ⟨h1, h2⟩ := hγ k
    simp only [reflect_gamma]
    exact ⟨by linarith, by linarith⟩
  · have ⟨h1, h2⟩ := hβ k
    simp only [reflect_beta]
    exact ⟨by linarith, by linarith⟩

/-- Construct a `QAOAParams 1` from a single `(γ, β)` pair. -/
def ofOne (γ β : ℝ) : QAOAParams 1 where
  gamma _ := γ
  beta _ := β

/-- Construct a `QAOAParams 2` from two layer pairs `(γ₁, β₁)` and `(γ₂, β₂)`. -/
def ofTwo (γ₁ β₁ γ₂ β₂ : ℝ) : QAOAParams 2 where
  gamma := ![γ₁, γ₂]
  beta := ![β₁, β₂]

/-- Append an additional layer `(γ, β)` to a `p`-depth parameter vector. -/
def snoc {p : ℕ} (θ : QAOAParams p) (γ β : ℝ) : QAOAParams (p + 1) where
  gamma := Fin.snoc θ.gamma γ
  beta := Fin.snoc θ.beta β

/-- Drop the last layer from a `(p + 1)`-depth parameter vector. -/
def init {p : ℕ} (θ : QAOAParams (p + 1)) : QAOAParams p where
  gamma := Fin.init θ.gamma
  beta := Fin.init θ.beta

@[simp]
theorem ofOne_gamma (γ β : ℝ) (k : Fin 1) : (ofOne γ β).gamma k = γ := by rfl

@[simp]
theorem ofOne_beta (γ β : ℝ) (k : Fin 1) : (ofOne γ β).beta k = β := by rfl

@[simp]
theorem ofTwo_gamma_zero (γ₁ β₁ γ₂ β₂ : ℝ) : (ofTwo γ₁ β₁ γ₂ β₂).gamma 0 = γ₁ := by rfl

@[simp]
theorem ofTwo_gamma_one (γ₁ β₁ γ₂ β₂ : ℝ) : (ofTwo γ₁ β₁ γ₂ β₂).gamma 1 = γ₂ := by rfl

@[simp]
theorem ofTwo_beta_zero (γ₁ β₁ γ₂ β₂ : ℝ) : (ofTwo γ₁ β₁ γ₂ β₂).beta 0 = β₁ := by rfl

@[simp]
theorem ofTwo_beta_one (γ₁ β₁ γ₂ β₂ : ℝ) : (ofTwo γ₁ β₁ γ₂ β₂).beta 1 = β₂ := by rfl

@[simp]
theorem snoc_gamma_castSucc {p : ℕ} (θ : QAOAParams p) (γ β : ℝ) (k : Fin p) :
    (θ.snoc γ β).gamma k.castSucc = θ.gamma k := by simp [snoc]

@[simp]
theorem snoc_gamma_last {p : ℕ} (θ : QAOAParams p) (γ β : ℝ) :
    (θ.snoc γ β).gamma (Fin.last p) = γ := by simp [snoc]

@[simp]
theorem snoc_beta_castSucc {p : ℕ} (θ : QAOAParams p) (γ β : ℝ) (k : Fin p) :
    (θ.snoc γ β).beta k.castSucc = θ.beta k := by simp [snoc]

@[simp]
theorem snoc_beta_last {p : ℕ} (θ : QAOAParams p) (γ β : ℝ) :
    (θ.snoc γ β).beta (Fin.last p) = β := by simp [snoc]

@[simp]
theorem init_gamma {p : ℕ} (θ : QAOAParams (p + 1)) (k : Fin p) :
    θ.init.gamma k = θ.gamma k.castSucc := by rfl

@[simp]
theorem init_beta {p : ℕ} (θ : QAOAParams (p + 1)) (k : Fin p) :
    θ.init.beta k = θ.beta k.castSucc := by rfl

@[simp]
theorem init_snoc {p : ℕ} (θ : QAOAParams p) (γ β : ℝ) :
    (θ.snoc γ β).init = θ := by
  ext k <;> simp

theorem ofTwo_eq_snoc_ofOne (γ₁ β₁ γ₂ β₂ : ℝ) :
    ofTwo γ₁ β₁ γ₂ β₂ = (ofOne γ₁ β₁).snoc γ₂ β₂ := by
  ext k <;> fin_cases k <;> rfl

@[simp]
theorem snoc_init {p : ℕ} (θ : QAOAParams (p + 1)) :
    θ.init.snoc (θ.gamma (Fin.last p)) (θ.beta (Fin.last p)) = θ := by
  ext k
  · exact congrFun (Fin.snoc_init_self θ.gamma) k
  · exact congrFun (Fin.snoc_init_self θ.beta) k

theorem sqDist_ofOne (γ₁ β₁ γ₂ β₂ : ℝ) :
    sqDist (ofOne γ₁ β₁) (ofOne γ₂ β₂) = (β₁ - β₂) ^ 2 + (γ₁ - γ₂) ^ 2 := by
  simp [sqDist]

theorem sqDist_ofTwo (γ₁ β₁ γ₂ β₂ γ₁' β₁' γ₂' β₂' : ℝ) :
    sqDist (ofTwo γ₁ β₁ γ₂ β₂) (ofTwo γ₁' β₁' γ₂' β₂') =
      (β₁ - β₁') ^ 2 + (β₂ - β₂') ^ 2 + (γ₁ - γ₁') ^ 2 + (γ₂ - γ₂') ^ 2 := by
  simp [sqDist, Fin.sum_univ_two]
  ring

end QAOAParams

/-- Parameter concentration at exponent `l > 0` for a sequence of optimal-parameter sets
`Opt : ℕ → Set (QAOAParams p)`: for all sufficiently large $n$, `Opt n` is nonempty and every
optimal parameter set at size $n$ has an optimal parameter set at size $n + 1$ within squared
Euclidean distance $C / n^l$ (`main.tex:84-89`). -/
@[expose]
def ParameterConcentratesWith {p : ℕ} (Opt : ℕ → Set (QAOAParams p)) (l : ℝ) : Prop :=
  0 < l ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
    (Opt n).Nonempty ∧
      ∀ θ ∈ Opt n, ∃ θ' ∈ Opt (n + 1), QAOAParams.sqDist θ' θ ≤ C / (n : ℝ) ^ l

/-- Definition 1 (`Parameter Concentration`, `main.tex:84-89`): optimal parameters concentrate iff
there exists $l > 0$ such that `ParameterConcentratesWith Opt l` holds. -/
@[expose]
def ParameterConcentrates {p : ℕ} (Opt : ℕ → Set (QAOAParams p)) : Prop :=
  ∃ l : ℝ, ParameterConcentratesWith Opt l

/-- `ParameterConcentratesWith` implies the `Asymptotics.IsBigO` step bound for every selector
sequence of optimal parameters. -/
theorem ParameterConcentratesWith.exists_isBigO_seq {p : ℕ} {Opt : ℕ → Set (QAOAParams p)}
    {l : ℝ} (h : ParameterConcentratesWith Opt l)
    (θ : ℕ → QAOAParams p) (hθ : ∀ᶠ n in Filter.atTop, θ n ∈ Opt n) :
    ∃ θ' : ℕ → QAOAParams p, (∀ᶠ n in Filter.atTop, θ' n ∈ Opt (n + 1)) ∧
      (fun n : ℕ ↦ QAOAParams.sqDist (θ' n) (θ n)) =O[Filter.atTop]
        (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ l) := by
  classical
  rcases h with ⟨hl, C, hC⟩
  have hcomb : ∀ᶠ n : ℕ in Filter.atTop,
      (∃ θ' ∈ Opt (n + 1), QAOAParams.sqDist θ' (θ n) ≤ C / (n : ℝ) ^ l) ∧ 1 ≤ n := by
    filter_upwards [hC, hθ, Filter.eventually_ge_atTop 1] with n hn hθn hn1
    exact ⟨hn.2 (θ n) hθn, hn1⟩
  let θ' : ℕ → QAOAParams p := fun n ↦
    if hEx : ∃ q ∈ Opt (n + 1), QAOAParams.sqDist q (θ n) ≤ C / (n : ℝ) ^ l
    then hEx.choose else θ n
  refine ⟨θ', ?_, ?_⟩
  · filter_upwards [hcomb] with n ⟨hEx, _⟩
    simp only [θ', hEx, ↓reduceDIte]
    exact hEx.choose_spec.1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨max C 0, ?_⟩
    filter_upwards [hcomb] with n ⟨hEx, hn1⟩
    simp only [θ', hEx, ↓reduceDIte]
    have hpos : (0 : ℝ) < (n : ℝ) ^ l := Real.rpow_pos_of_pos (by positivity) l
    have hsq : 0 ≤ QAOAParams.sqDist hEx.choose (θ n) := QAOAParams.sqDist_nonneg _ _
    rw [Real.norm_of_nonneg hsq, Real.norm_of_nonneg (by positivity)]
    calc QAOAParams.sqDist hEx.choose (θ n)
        ≤ C / (n : ℝ) ^ l := hEx.choose_spec.2
      _ ≤ max C 0 / (n : ℝ) ^ l := by gcongr; exact le_max_left _ _
      _ = max C 0 * (1 / (n : ℝ) ^ l) := by ring

/-! ### Quantum states, Hamiltonians, and matrix exponentials -/

/-- The $n$-qubit uniform superposition $\ket{+}^{\otimes n} = 2^{-n/2} \sum_x \ket{x}$ in
`Cslib.Quantum.Qubits n`. -/
noncomputable def plusState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool ↦ ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ))

theorem plusState_apply (n : ℕ) (x : Fin n → Bool) :
    (plusState n).ofLp x = ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) := by rfl

/-- The uniform superposition $\ket{+}^{\otimes n}$ is normalized: $\|\ket{+}^{\otimes n}\| = 1$.
-/
theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  have hsq : ‖plusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hterm : ∀ x : Fin n → Bool, ‖(plusState n).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := fun x ↦ by
      rw [plusState_apply, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hpos.le]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  nlinarith [norm_nonneg (plusState n)]

/-- Inner product $\braket{t}{+}^{\otimes n} = 1 / \sqrt{2^n}$ for any computational basis state
`t : Fin n → Bool`. -/
theorem inner_ket_plusState {n : ℕ} (t : Fin n → Bool) :
    ⟪ket t, plusState n⟫_ℂ = ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) := by
  rw [PiLp.inner_apply]
  simp only [ket_apply, plusState_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hbt
    simp [hbt]
  · intro h
    exact (h (Finset.mem_univ t)).elim

/-- Single-qubit Pauli $X$ operator acting on wire `i : Fin n`, built directly from
`Cslib.Quantum.pauliX`. -/
noncomputable def sitePauliX (n : ℕ) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    if ∀ j : Fin n, j ≠ i → y j = x j then Cslib.Quantum.pauliX (y i) (x i) else 0

theorem sitePauliX_apply (n : ℕ) (i : Fin n) (y x : Fin n → Bool) :
    sitePauliX n i y x =
      if ∀ j : Fin n, j ≠ i → y j = x j then Cslib.Quantum.pauliX (y i) (x i) else 0 := by rfl

private theorem sitePauliX_apply_eq_ite (n : ℕ) (i : Fin n) (y x : Fin n → Bool) :
    sitePauliX n i y x = if y = Function.update x i (!x i) then 1 else 0 := by
  rw [sitePauliX_apply, pauliX_apply]
  by_cases h : y = Function.update x i (!x i)
  · subst h
    have h1 : ∀ j : Fin n, j ≠ i → Function.update x i (!x i) j = x j :=
      fun j hj ↦ Function.update_of_ne hj _ _
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      Function.update_self, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_cases h1 : ∀ j : Fin n, j ≠ i → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      have h2 : y i ≠ !x i := by
        intro heq
        apply h
        funext j
        by_cases hj : j = i
        · subst hj; simpa using heq
        · rw [Function.update_of_ne hj]; exact h1 j hj
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- The standard one-body mixer Hamiltonian $\mathcal{H}_x = \sum_{i=1}^n X_i$ (`main.tex:105`).
-/
noncomputable def mixerHamiltonian (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, sitePauliX n i

/-- The rank-1 computational-basis projector $\ketbra{t}{t}$ (`main.tex:102`, `main.tex:108`). -/
noncomputable def targetProj {n : ℕ} (t : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x = t then (1 : ℂ) else 0

theorem targetProj_apply {n : ℕ} (t : Fin n → Bool) (y x : Fin n → Bool) :
    targetProj t y x = if y = x then (if y = t then (1 : ℂ) else 0) else 0 := by
  simp [targetProj, Matrix.diagonal_apply]

/-- The variational state-preparation problem Hamiltonian $\mathcal{H}_z = \mathbb{1} -
\ketbra{t}{t}$ (`main.tex:108`). -/
noncomputable def problemHamiltonian {n : ℕ} (t : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  1 - targetProj t

/-- The mixer evolution operator $e^{-i\beta \mathcal{H}_x}$ (`main.tex:102`). -/
noncomputable def mixerUnitary (n : ℕ) (β : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n)

/-- The problem-phase evolution operator $e^{-i\gamma \ketbra{t}{t}}$ (`main.tex:102`). -/
noncomputable def phaseUnitary {n : ℕ} (t : Fin n → Bool) (γ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProj t)

theorem sitePauliX_isHermitian (n : ℕ) (i : Fin n) : (sitePauliX n i).IsHermitian := by
  ext y x
  rw [Matrix.conjTranspose_apply, sitePauliX_apply_eq_ite, sitePauliX_apply_eq_ite]
  have hiff : (x = Function.update y i (!y i)) ↔ (y = Function.update x i (!x i)) := by
    constructor <;> intro h <;> subst h <;> funext j <;> by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  by_cases h : x = Function.update y i (!y i)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h)),
      star_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h)), star_zero]

theorem mixerHamiltonian_isHermitian (n : ℕ) : (mixerHamiltonian n).IsHermitian := by
  unfold mixerHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ sitePauliX_isHermitian n i

theorem targetProj_isHermitian {n : ℕ} (t : Fin n → Bool) : (targetProj t).IsHermitian := by
  ext y x
  rw [Matrix.conjTranspose_apply, targetProj, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

theorem problemHamiltonian_isHermitian {n : ℕ} (t : Fin n → Bool) :
    (problemHamiltonian t).IsHermitian := by
  unfold problemHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    targetProj_isHermitian]

/-! ### Exact closed-form evaluation of `phaseUnitary` and `mixerUnitary` -/

private lemma pi_normed_exp_apply {ι : Type*} [Finite ι] (v : ι → ℂ) (x : ι) :
    (NormedSpace.exp v) x = Complex.exp (v x) := by
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- Exact evaluation $e^{-i\gamma \ketbra{t}{t}} = \mathbb{1} + (e^{-i\gamma} - 1)\ketbra{t}{t}$.
-/
theorem phaseUnitary_eq {n : ℕ} (t : Fin n → Bool) (γ : ℝ) :
    phaseUnitary t γ = 1 + (Complex.exp (-Complex.I * (γ : ℂ)) - 1) • targetProj t := by
  unfold phaseUnitary targetProj
  have hsmul : (-Complex.I * (γ : ℂ)) • Matrix.diagonal (fun x : Fin n → Bool ↦
      if x = t then (1 : ℂ) else 0) =
      Matrix.diagonal (fun x : Fin n → Bool ↦ if x = t then -Complex.I * (γ : ℂ) else 0) := by
    ext y x
    by_cases h : y = x
    · subst h
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      split_ifs <;> simp
    · simp [h]
  rw [hsmul, Matrix.exp_diagonal]
  ext y x
  by_cases hyx : y = x
  · subst hyx
    simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, pi_normed_exp_apply]
    split_ifs <;> simp
  · simp [hyx]

theorem phaseUnitary_mulVec {n : ℕ} (t : Fin n → Bool) (γ : ℝ) (ψ : Qubits n) :
    phaseUnitary t γ *ᵥ ψ.ofLp =
      ψ.ofLp + ((Complex.exp (-Complex.I * (γ : ℂ)) - 1) * ψ.ofLp t) • (ket t).ofLp := by
  rw [phaseUnitary_eq]
  funext y
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  congr 1
  simp only [targetProj, Matrix.mulVec_diagonal]
  split_ifs with h
  · subst h; simp
  · simp

theorem phaseUnitary_conjTranspose {n : ℕ} (t : Fin n → Bool) (γ : ℝ) :
    (phaseUnitary t γ)ᴴ = phaseUnitary t (-γ) := by
  unfold phaseUnitary
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, targetProj_isHermitian]
  congr 1
  simp

theorem phaseUnitary_add {n : ℕ} (t : Fin n → Bool) (γ₁ γ₂ : ℝ) :
    phaseUnitary t (γ₁ + γ₂) = phaseUnitary t γ₁ * phaseUnitary t γ₂ := by
  rw [phaseUnitary_eq, phaseUnitary_eq, phaseUnitary_eq]
  have hidem : targetProj t * targetProj t = targetProj t := by
    ext y x
    unfold targetProj
    rw [Matrix.diagonal_mul_diagonal]
    by_cases h : y = x
    · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
    · simp [h]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, hidem, smul_smul]
  have hexp : Complex.exp (-Complex.I * ((γ₁ + γ₂ : ℝ) : ℂ)) - 1 =
      (Complex.exp (-Complex.I * (γ₁ : ℂ)) - 1) + (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1) +
        (Complex.exp (-Complex.I * (γ₁ : ℂ)) - 1) * (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1) := by
    have ha : -Complex.I * ((γ₁ + γ₂ : ℝ) : ℂ) =
        -Complex.I * (γ₁ : ℂ) + -Complex.I * (γ₂ : ℂ) := by push_cast; ring
    rw [ha, Complex.exp_add]
    ring
  rw [hexp, add_smul, add_smul]
  abel

theorem phaseUnitary_zero {n : ℕ} (t : Fin n → Bool) : phaseUnitary t 0 = 1 := by
  simp [phaseUnitary, NormedSpace.exp_zero]

theorem phaseUnitary_conjTranspose_mul {n : ℕ} (t : Fin n → Bool) (γ : ℝ) :
    (phaseUnitary t γ)ᴴ * phaseUnitary t γ = 1 := by
  rw [phaseUnitary_conjTranspose, ← phaseUnitary_add, neg_add_cancel, phaseUnitary_zero]

theorem phaseUnitary_mul_conjTranspose {n : ℕ} (t : Fin n → Bool) (γ : ℝ) :
    phaseUnitary t γ * (phaseUnitary t γ)ᴴ = 1 := by
  rw [phaseUnitary_conjTranspose, ← phaseUnitary_add, add_neg_cancel, phaseUnitary_zero]

/-- $n$-qubit Walsh–Hadamard matrix $H^{\otimes n}$ diagonalizing the one-body mixer
$\mathcal{H}_x$. -/
private noncomputable def hadamardTensor (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) *
      ∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1

private lemma bool_parity_factor (a b : Bool) :
    (if a && b then (-1 : ℂ) else 1) = (if a then (if b then -1 else 1) else 1) := by
  cases a <;> cases b <;> rfl

private lemma hadamardTensor_mul_self (n : ℕ) :
    hadamardTensor n * hadamardTensor n = 1 := by
  ext y x
  rw [Matrix.mul_apply]
  have hnorm : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ)) =
      ((2 : ℂ) ^ n)⁻¹ := by
    have hr : (Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hc := congrArg ((↑) : ℝ → ℂ) hr
    simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow] using hc
  have hsum :
      ∑ z : Fin n → Bool, hadamardTensor n y z * hadamardTensor n z x =
        ((2 : ℂ) ^ n)⁻¹ *
          ∑ z : Fin n → Bool, ∏ i : Fin n,
            (if y i && z i then (-1 : ℂ) else 1) * (if z i && x i then (-1 : ℂ) else 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [hadamardTensor, Matrix.of_apply]
    calc (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ∏ i : Fin n, if y i && z i then (-1 : ℂ) else 1) *
            (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ∏ i : Fin n, if z i && x i then (-1 : ℂ) else 1)
        = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ)) *
            ((∏ i : Fin n, if y i && z i then (-1 : ℂ) else 1) *
              (∏ i : Fin n, if z i && x i then (-1 : ℂ) else 1)) := by ring
      _ = ((2 : ℂ) ^ n)⁻¹ *
            ∏ i : Fin n, (if y i && z i then (-1 : ℂ) else 1) *
              (if z i && x i then (-1 : ℂ) else 1) := by
            rw [hnorm, ← Finset.prod_mul_distrib]
  have hps :
      (∑ z : Fin n → Bool, ∏ i : Fin n,
          (if y i && z i then (-1 : ℂ) else 1) * (if z i && x i then (-1 : ℂ) else 1)) =
        ∏ i : Fin n, ∑ b : Bool,
          (if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1) :=
    (Fintype.prod_sum (fun i b ↦
      (if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1))).symm
  rw [hsum, hps]
  have hfactor : ∀ i : Fin n,
      (∑ b : Bool, (if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1)) =
        if y i = x i then (2 : ℂ) else 0 := fun i ↦ by
    cases hy : y i <;> cases hx : x i <;> simp
    norm_num
  simp_rw [hfactor]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Matrix.one_apply_eq]
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    exact inv_mul_cancel₀ h2
  · rw [Matrix.one_apply_ne hyx]
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra h
      push Not at h
      exact hyx (funext h)
    rcases hex with ⟨i, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

private lemma hadamardTensor_conj_sitePauliX (n : ℕ) (i : Fin n) :
    hadamardTensor n * sitePauliX n i * hadamardTensor n =
      Matrix.diagonal (fun z : Fin n → Bool ↦ if z i then (-1 : ℂ) else 1) := by
  have hmul : sitePauliX n i * hadamardTensor n =
      hadamardTensor n * Matrix.diagonal (fun z : Fin n → Bool ↦ if z i then (-1 : ℂ) else 1) := by
    ext y z
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    rw [Finset.sum_eq_single (Function.update y i (!y i))]
    · simp only [sitePauliX_apply_eq_ite, hadamardTensor, Matrix.of_apply]
      have hflip : y = Function.update (Function.update y i (!y i)) i
          (!Function.update y i (!y i) i) := by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hflip), one_mul]
      rw [mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest :
          ∏ j ∈ Finset.univ.erase i, (if Function.update y i (!y i) j && z j then (-1 : ℂ) else 1) =
            ∏ j ∈ Finset.univ.erase i, (if y j && z j then (-1 : ℂ) else 1) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Function.update_self]
      cases y i <;> cases z i <;> simp
    · intro w _ hw
      have hne : y ≠ Function.update w i (!w i) := by
        intro heq
        apply hw
        subst heq
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      simp [sitePauliX_apply_eq_ite, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, hadamardTensor_mul_self, Matrix.one_mul]

private lemma hadamardTensor_conj_mixerHamiltonian (n : ℕ) :
    hadamardTensor n * mixerHamiltonian n * hadamardTensor n =
      Matrix.diagonal (fun z : Fin n → Bool ↦ ∑ i : Fin n, if z i then (-1 : ℂ) else 1) := by
  unfold mixerHamiltonian
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [hadamardTensor_conj_sitePauliX]
  ext y x
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Entrywise closed-form evaluation of the mixer unitary $e^{-i\beta \mathcal{H}_x}$:
$\bra{y} e^{-i\beta \mathcal{H}_x} \ket{x} =
\prod_{i=1}^n (\delta_{y_i, x_i} \cos\beta - i (1 - \delta_{y_i, x_i}) \sin\beta)$. -/
theorem mixerUnitary_apply (n : ℕ) (β : ℝ) (y x : Fin n → Bool) :
    mixerUnitary n β y x =
      ∏ i : Fin n, if y i = x i then (Real.cos β : ℂ) else -Complex.I * (Real.sin β : ℂ) := by
  have hH_inv : (hadamardTensor n)⁻¹ = hadamardTensor n :=
    Matrix.inv_eq_right_inv (hadamardTensor_mul_self n)
  have hH_unit : IsUnit (hadamardTensor n) :=
    isUnit_iff_exists_inv.mpr ⟨hadamardTensor n, hadamardTensor_mul_self n⟩
  have hconj :
      hadamardTensor n * ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) * (hadamardTensor n)⁻¹ =
        Matrix.diagonal (fun z : Fin n → Bool ↦
          ∑ i : Fin n, (-Complex.I * (β : ℂ)) * (if z i then (-1 : ℂ) else 1)) := by
    rw [hH_inv, Matrix.mul_smul, Matrix.smul_mul, hadamardTensor_conj_mixerHamiltonian]
    ext a b
    by_cases h : a = b
    · subst h; simp [Finset.mul_sum]
    · simp [h]
  have hexp :
      mixerUnitary n β =
        hadamardTensor n *
          Matrix.diagonal (fun z : Fin n → Bool ↦
            ∏ i : Fin n, Complex.exp ((-Complex.I * (β : ℂ)) * (if z i then (-1 : ℂ) else 1))) *
          hadamardTensor n := by
    have h1 := Matrix.exp_conj (hadamardTensor n) ((-Complex.I * (β : ℂ)) • mixerHamiltonian n)
      hH_unit
    rw [hconj, Matrix.exp_diagonal] at h1
    have h2 :
        hadamardTensor n *
            Matrix.diagonal (NormedSpace.exp fun z : Fin n → Bool ↦
              ∑ i : Fin n, (-Complex.I * (β : ℂ)) * (if z i then (-1 : ℂ) else 1)) *
            hadamardTensor n =
          mixerUnitary n β := by
      rw [hH_inv] at h1
      rw [h1]
      simp only [mixerUnitary, Matrix.mul_assoc]
      rw [hadamardTensor_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, hadamardTensor_mul_self,
        Matrix.one_mul]
    rw [← h2]
    congr 2
    ext a b
    by_cases h : a = b
    · subst h
      simp only [Matrix.diagonal_apply_eq, pi_normed_exp_apply, Complex.exp_sum]
    · simp [h]
  rw [hexp, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  have hnorm : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ)) =
      ((2 : ℂ) ^ n)⁻¹ := by
    have hr : (Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hc := congrArg ((↑) : ℝ → ℂ) hr
    simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow] using hc
  have hsum :
      ∑ z : Fin n → Bool,
          hadamardTensor n y z *
            (∏ i : Fin n, Complex.exp ((-Complex.I * (β : ℂ)) * (if z i then (-1 : ℂ) else 1))) *
            hadamardTensor n z x =
        ∑ z : Fin n → Bool, ∏ i : Fin n,
          ((2 : ℂ)⁻¹ *
            ((if y i && z i then (-1 : ℂ) else 1) * (if z i && x i then (-1 : ℂ) else 1) *
              Complex.exp ((-Complex.I * (β : ℂ)) * (if z i then (-1 : ℂ) else 1)))) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [hadamardTensor, Matrix.of_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    calc _ = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ)) *
              ((∏ i : Fin n, if y i && z i then (-1 : ℂ) else 1) *
                (∏ i : Fin n, if z i && x i then (-1 : ℂ) else 1) *
                (∏ i : Fin n, Complex.exp ((-Complex.I * (β : ℂ)) *
                  (if z i then (-1 : ℂ) else 1)))) := by ring
      _ = _ := by rw [hnorm]
  have hps :
      (∑ z : Fin n → Bool, ∏ i : Fin n,
          ((2 : ℂ)⁻¹ *
            ((if y i && z i then (-1 : ℂ) else 1) * (if z i && x i then (-1 : ℂ) else 1) *
              Complex.exp ((-Complex.I * (β : ℂ)) * (if z i then (-1 : ℂ) else 1))))) =
        ∏ i : Fin n, ∑ b : Bool,
          ((2 : ℂ)⁻¹ *
            ((if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1) *
              Complex.exp ((-Complex.I * (β : ℂ)) * (if b then (-1 : ℂ) else 1)))) :=
    (Fintype.prod_sum (fun i b ↦
      ((2 : ℂ)⁻¹ *
        ((if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1) *
          Complex.exp ((-Complex.I * (β : ℂ)) * (if b then (-1 : ℂ) else 1)))))).symm
  rw [hsum, hps]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcos : (Real.cos β : ℂ) = (Complex.exp (Complex.I * (β : ℂ)) +
      Complex.exp (-Complex.I * (β : ℂ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; ring_nf
  have hsin : -Complex.I * (Real.sin β : ℂ) =
      (Complex.exp (-Complex.I * (β : ℂ)) - Complex.exp (Complex.I * (β : ℂ))) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin,
      show (β : ℂ) * Complex.I = Complex.I * (β : ℂ) by ring,
      show -(β : ℂ) * Complex.I = -Complex.I * (β : ℂ) by ring]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination
      (Complex.exp (Complex.I * (β : ℂ)) - Complex.exp (-(Complex.I * (β : ℂ)))) * hI
  cases hy : y i <;> cases hx : x i <;>
    simp only [Fintype.sum_bool, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_neg_one, one_mul, neg_neg]
  · rw [hcos]; ring_nf
  · rw [hsin]; ring_nf
  · rw [hsin]; ring_nf
  · rw [hcos]; ring_nf

/-- Diagonal entry $\bra{t} e^{-i\beta \mathcal{H}_x} \ket{t} = \cos^n \beta$. -/
@[simp]
theorem mixerUnitary_apply_diag (n : ℕ) (β : ℝ) (t : Fin n → Bool) :
    mixerUnitary n β t t = (Real.cos β : ℂ) ^ n := by
  simp [mixerUnitary_apply]

/-- Action of $e^{-i\beta \mathcal{H}_x}$ on $\ket{+}^{\otimes n}$:
$e^{-i\beta \mathcal{H}_x} \ket{+}^{\otimes n} = e^{-i\beta n} \ket{+}^{\otimes n}$. -/
theorem mixerUnitary_mulVec_plusState (n : ℕ) (β : ℝ) :
    mixerUnitary n β *ᵥ (plusState n).ofLp =
      Complex.exp (-Complex.I * (n : ℂ) * (β : ℂ)) • (plusState n).ofLp := by
  funext y
  rw [Matrix.mulVec, dotProduct]
  simp only [plusState_apply, Pi.smul_apply, smul_eq_mul, mixerUnitary_apply]
  rw [← Finset.sum_mul]
  have hps :
      (∑ x : Fin n → Bool, ∏ i : Fin n,
          if y i = x i then (Real.cos β : ℂ) else -Complex.I * (Real.sin β : ℂ)) =
        ∏ i : Fin n, ∑ b : Bool,
          if y i = b then (Real.cos β : ℂ) else -Complex.I * (Real.sin β : ℂ) :=
    (Fintype.prod_sum (fun i b ↦
      if y i = b then (Real.cos β : ℂ) else -Complex.I * (Real.sin β : ℂ))).symm
  rw [hps]
  have hfactor : ∀ i : Fin n,
      (∑ b : Bool, if y i = b then (Real.cos β : ℂ) else -Complex.I * (Real.sin β : ℂ)) =
        Complex.exp (-Complex.I * (β : ℂ)) := fun i ↦ by
    have heuler : Complex.exp (-Complex.I * (β : ℂ)) =
        (Real.cos β : ℂ) - Complex.I * (Real.sin β : ℂ) := by
      have h := Complex.exp_mul_I (-(β : ℂ))
      rw [show (-(β : ℂ)) * Complex.I = -Complex.I * (β : ℂ) by ring] at h
      rw [h, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    cases hy : y i <;>
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, heuler] <;>
      ring
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 2
  ring

theorem mixerUnitary_zero (n : ℕ) : mixerUnitary n 0 = 1 := by
  simp [mixerUnitary, NormedSpace.exp_zero]

theorem mixerUnitary_add (n : ℕ) (β₁ β₂ : ℝ) :
    mixerUnitary n (β₁ + β₂) = mixerUnitary n β₁ * mixerUnitary n β₂ := by
  ext y x
  rw [Matrix.mul_apply, mixerUnitary_apply]
  simp_rw [mixerUnitary_apply, ← Finset.prod_mul_distrib]
  have hps :
      (∑ z : Fin n → Bool, ∏ i : Fin n,
          (if y i = z i then (Real.cos β₁ : ℂ) else -Complex.I * (Real.sin β₁ : ℂ)) *
          (if z i = x i then (Real.cos β₂ : ℂ) else -Complex.I * (Real.sin β₂ : ℂ))) =
        ∏ i : Fin n, ∑ b : Bool,
          (if y i = b then (Real.cos β₁ : ℂ) else -Complex.I * (Real.sin β₁ : ℂ)) *
          (if b = x i then (Real.cos β₂ : ℂ) else -Complex.I * (Real.sin β₂ : ℂ)) :=
    (Fintype.prod_sum (fun i b ↦
      (if y i = b then (Real.cos β₁ : ℂ) else -Complex.I * (Real.sin β₁ : ℂ)) *
      (if b = x i then (Real.cos β₂ : ℂ) else -Complex.I * (Real.sin β₂ : ℂ)))).symm
  rw [hps]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcos : (Real.cos (β₁ + β₂) : ℂ) =
      (Real.cos β₁ : ℂ) * (Real.cos β₂ : ℂ) - (Real.sin β₁ : ℂ) * (Real.sin β₂ : ℂ) := by
    rw [Real.cos_add]; push_cast; rfl
  have hsin : (Real.sin (β₁ + β₂) : ℂ) =
      (Real.sin β₁ : ℂ) * (Real.cos β₂ : ℂ) + (Real.cos β₁ : ℂ) * (Real.sin β₂ : ℂ) := by
    rw [Real.sin_add]; push_cast; rfl
  cases hy : y i <;> cases hx : x i <;>
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, hcos, hsin]
  · linear_combination -(Real.sin β₁ : ℂ) * (Real.sin β₂ : ℂ) * hI2
  · ring
  · ring
  · linear_combination -(Real.sin β₁ : ℂ) * (Real.sin β₂ : ℂ) * hI2

theorem mixerUnitary_conjTranspose (n : ℕ) (β : ℝ) :
    (mixerUnitary n β)ᴴ = mixerUnitary n (-β) := by
  unfold mixerUnitary
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, mixerHamiltonian_isHermitian]
  congr 1
  simp

theorem mixerUnitary_conjTranspose_mul (n : ℕ) (β : ℝ) :
    (mixerUnitary n β)ᴴ * mixerUnitary n β = 1 := by
  rw [mixerUnitary_conjTranspose, ← mixerUnitary_add, neg_add_cancel, mixerUnitary_zero]

theorem mixerUnitary_mul_conjTranspose (n : ℕ) (β : ℝ) :
    mixerUnitary n β * (mixerUnitary n β)ᴴ = 1 := by
  rw [mixerUnitary_conjTranspose, ← mixerUnitary_add, add_neg_cancel, mixerUnitary_zero]

/-! ### QAOA ansatz state, amplitude, overlap, and energy (eqs. (1), (2)) -/

/-- Apply a complex matrix `U` to an `n`-qubit state `ψ : Qubits n`. -/
noncomputable def applyMatrix {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n) : Qubits n :=
  WithLp.toLp 2 (U *ᵥ ψ.ofLp)

theorem applyMatrix_ofLp {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n) :
    (applyMatrix U ψ).ofLp = U *ᵥ ψ.ofLp := by rfl

/-- Unitary matrices preserve the Euclidean norm on `Qubits n`. -/
theorem norm_applyMatrix_of_unitary {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : Uᴴ * U = 1) (ψ : Qubits n) :
    ‖applyMatrix U ψ‖ = ‖ψ‖ := by
  have hsq : ‖applyMatrix U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ x : Fin n → Bool, ‖(applyMatrix U ψ).ofLp x‖ ^ 2 : ℂ) =
        star (U *ᵥ ψ.ofLp) ⬝ᵥ (U *ᵥ ψ.ofLp) := by
      simp only [applyMatrix, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    have h2 : (∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 : ℂ) = star ψ.ofLp ⬝ᵥ ψ.ofLp := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    have h3 : star (U *ᵥ ψ.ofLp) ⬝ᵥ (U *ᵥ ψ.ofLp) = star ψ.ofLp ⬝ᵥ ψ.ofLp := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
        Matrix.vecMul_one]
    have h4 : ((∑ x : Fin n → Bool, ‖(applyMatrix U ψ).ofLp x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_sum, Complex.ofReal_pow] using h1.trans (h3.trans h2.symm)
    exact Complex.ofReal_injective h4
  nlinarith [norm_nonneg (applyMatrix U ψ), norm_nonneg ψ]

/-- A single QAOA layer $e^{-i\beta \mathcal{H}_x} e^{-i\gamma \ketbra{t}{t}}$ applied to a state
$\ket{\psi} \in \mathrm{Qubits}\ n$. -/
noncomputable def qaoaLayer {n : ℕ} (t : Fin n → Bool) (γ β : ℝ) (ψ : Qubits n) : Qubits n :=
  applyMatrix (mixerUnitary n β) (applyMatrix (phaseUnitary t γ) ψ)

theorem qaoaLayer_eq {n : ℕ} (t : Fin n → Bool) (γ β : ℝ) (ψ : Qubits n) :
    qaoaLayer t γ β ψ =
      applyMatrix (mixerUnitary n β) (applyMatrix (phaseUnitary t γ) ψ) := by rfl

/-- The $p$-depth QAOA variational state
$\ket{\psi(\boldsymbol{\gamma}, \boldsymbol{\beta})} =
\prod_{k=1}^p e^{-i\beta_k \mathcal{H}_x} e^{-i\gamma_k \ketbra{t}{t}} \ket{+}^{\otimes n}$
(eq. (1), `main.tex:102`). -/
noncomputable def qaoaState {n : ℕ} (t : Fin n → Bool) :
    {p : ℕ} → QAOAParams p → Qubits n
  | 0, _ => plusState n
  | _ + 1, θ =>
      qaoaLayer t (θ.gamma (Fin.last _)) (θ.beta (Fin.last _)) (qaoaState t θ.init)

theorem qaoaState_zero {n : ℕ} (t : Fin n → Bool) (θ : QAOAParams 0) :
    qaoaState t θ = plusState n := by rfl

theorem qaoaState_succ {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams (p + 1)) :
    qaoaState t θ =
      qaoaLayer t (θ.gamma (Fin.last p)) (θ.beta (Fin.last p)) (qaoaState t θ.init) := by rfl

theorem qaoaState_snoc {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) (γ β : ℝ) :
    qaoaState t (θ.snoc γ β) = qaoaLayer t γ β (qaoaState t θ) := by
  rw [qaoaState_succ, QAOAParams.init_snoc, QAOAParams.snoc_gamma_last, QAOAParams.snoc_beta_last]

/-- Every $p$-depth QAOA ansatz state is normalized: $\|\ket{\psi(\boldsymbol{\gamma},
\boldsymbol{\beta})}\| = 1$. -/
theorem norm_qaoaState {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    ‖qaoaState t θ‖ = 1 := by
  induction p with
  | zero => exact norm_plusState n
  | succ p ih =>
      rw [qaoaState, qaoaLayer, norm_applyMatrix_of_unitary (mixerUnitary_conjTranspose_mul n _),
        norm_applyMatrix_of_unitary (phaseUnitary_conjTranspose_mul t _)]
      exact ih θ.init

/-- Target amplitude $g_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) =
\braket{t}{\psi(\boldsymbol{\gamma}, \boldsymbol{\beta})}$. -/
noncomputable def qaoaAmplitude {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) : ℂ :=
  ⟪ket t, qaoaState t θ⟫_ℂ

theorem qaoaAmplitude_eq_inner {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    qaoaAmplitude t θ = ⟪ket t, qaoaState t θ⟫_ℂ := by rfl

/-- Target overlap $F_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) =
|\braket{t}{\psi(\boldsymbol{\gamma}, \boldsymbol{\beta})}|^2$ (`main.tex:108`). -/
noncomputable def qaoaOverlap {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) : ℝ :=
  ‖qaoaAmplitude t θ‖ ^ 2

theorem qaoaOverlap_eq_norm_sq {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    qaoaOverlap t θ = ‖qaoaAmplitude t θ‖ ^ 2 := by rfl

/-- Energy expectation value $\bra{\psi(\boldsymbol{\gamma}, \boldsymbol{\beta})}
\mathcal{H}_z \ket{\psi(\boldsymbol{\gamma}, \boldsymbol{\beta})}$ for the problem Hamiltonian
$\mathcal{H}_z = \mathbb{1} - \ketbra{t}{t}$ (`main.tex:108-110`). -/
noncomputable def qaoaEnergy {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) : ℝ :=
  (⟪qaoaState t θ, applyMatrix (problemHamiltonian t) (qaoaState t θ)⟫_ℂ).re

theorem qaoaAmplitude_eq_ofLp {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    qaoaAmplitude t θ = (qaoaState t θ).ofLp t := by
  rw [qaoaAmplitude, PiLp.inner_apply]
  rw [Finset.sum_eq_single t]
  · simp [ket_apply]
  · intro b _ hbt; simp [ket_apply, hbt]
  · intro h; exact (h (Finset.mem_univ t)).elim

/-- Pointwise equivalence between problem-Hamiltonian energy and target overlap
(`main.tex:108-110`):
$\bra{\psi}\mathcal{H}_z\ket{\psi} = 1 - |\braket{t}{\psi}|^2$. -/
theorem qaoaEnergy_eq_one_sub_overlap {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    qaoaEnergy t θ = 1 - qaoaOverlap t θ := by
  unfold qaoaEnergy qaoaOverlap
  rw [qaoaAmplitude_eq_ofLp]
  have hnorm : ‖qaoaState t θ‖ ^ 2 = 1 := by rw [norm_qaoaState]; norm_num
  have hvec : ∀ x : Fin n → Bool,
      (applyMatrix (problemHamiltonian t) (qaoaState t θ)).ofLp x =
        (qaoaState t θ).ofLp x - if x = t then (qaoaState t θ).ofLp x else 0 := by
    intro x
    rw [applyMatrix_ofLp, problemHamiltonian, Matrix.sub_mulVec, Matrix.one_mulVec, targetProj,
      Pi.sub_apply, Matrix.mulVec_diagonal]
    split_ifs <;> simp
  have hinner :
      ⟪qaoaState t θ, applyMatrix (problemHamiltonian t) (qaoaState t θ)⟫_ℂ =
        (1 : ℂ) - ((‖(qaoaState t θ).ofLp t‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    have hterm : ∀ x : Fin n → Bool,
        ⟪(qaoaState t θ).ofLp x,
            (applyMatrix (problemHamiltonian t) (qaoaState t θ)).ofLp x⟫_ℂ =
          ((‖(qaoaState t θ).ofLp x‖ ^ 2 : ℝ) : ℂ) -
            if x = t then ((‖(qaoaState t θ).ofLp x‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro x
      rw [hvec x, inner_sub_right]
      congr 1
      · rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
      · split_ifs
        · rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
        · simp
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hnorm]
      simp
    · rw [Finset.sum_eq_single t]
      · simp
      · intro b _ hbt; simp [hbt]
      · intro h; exact (h (Finset.mem_univ t)).elim
  rw [hinner, Complex.sub_re, Complex.one_re, Complex.ofReal_re]

/-- Optimality predicate for variational state preparation (`main.tex:82`, eq. (2)):
`θ` lies in the fundamental domain $[0, 2\pi)^p \times [0, \pi)^p$ and minimizes
$\bra{\psi(\theta)} \mathcal{H}_z \ket{\psi(\theta)}$ over the fundamental domain. -/
@[expose]
def IsOptimalParams {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) : Prop :=
  θ.InDomain ∧ ∀ θ' : QAOAParams p, θ'.InDomain → qaoaEnergy t θ ≤ qaoaEnergy t θ'

/-- Set of optimal $p$-depth QAOA parameters for target state `t : Fin n → Bool`. -/
@[expose]
def optimalParamSet {n p : ℕ} (t : Fin n → Bool) : Set (QAOAParams p) :=
  {θ | IsOptimalParams t θ}

/-- Equivalence between energy minimization and overlap maximization (eq. (2)). -/
theorem isOptimalParams_iff_max_overlap {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    IsOptimalParams t θ ↔
      θ.InDomain ∧ ∀ θ' : QAOAParams p, θ'.InDomain → qaoaOverlap t θ' ≤ qaoaOverlap t θ := by
  constructor <;> rintro ⟨hdom, hopt⟩ <;> refine ⟨hdom, fun θ' hθ' ↦ ?_⟩
  · have h := hopt θ' hθ'
    rw [qaoaEnergy_eq_one_sub_overlap, qaoaEnergy_eq_one_sub_overlap] at h
    linarith
  · have h := hopt θ' hθ'
    rw [qaoaEnergy_eq_one_sub_overlap, qaoaEnergy_eq_one_sub_overlap]
    linarith


end Papers.arxiv_2103_11976
