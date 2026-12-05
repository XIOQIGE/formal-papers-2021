module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushan He, Hongyuan Zha, Xiaojing Ye,
   "Influence Estimation and Maximization via Neural Mean-Field Dynamics", arXiv:2106.02608
   (v1), https://arxiv.org/abs/2106.02608. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Core Definitions for Neural Mean-Field Dynamics

Canonical mathematical definitions for the continuous-time independent cascade (CIC)
jump process, moment and residual correlation variables, mean-field drift, and
Mori-Zwanzig memory-closure delay and linear-kernel ODE systems.

## Main declarations

- `Papers.arxiv_2106_02608.IsTransmissionMatrix`: Nonnegative off-diagonal transmission
  rate matrix `A : Matrix V V ℝ` (`A j i = α_{ij}` for directed edge `(i, j)`).
- `Papers.arxiv_2106_02608.sourceIndicator`: Binary indicator `χ_S : V → ℝ` of a seed
  set `S : Finset V`.
- `Papers.arxiv_2106_02608.cicGenerator`: Continuous-time Markov generator on `{0,1}^V`
  for progressive exponential-time network diffusion.
- `Papers.arxiv_2106_02608.stateProb`, `Papers.arxiv_2106_02608.subsetMoment`,
  `Papers.arxiv_2106_02608.nodeProb`, `Papers.arxiv_2106_02608.residualMoment`:
  Exact state distribution, subset moments `x_I(t)`, marginal infection probabilities
  `x_i(t)`, and residual correlations `e_I(t) = x_I(t) - ∏_{i ∈ I} x_i(t)`.
- `Papers.arxiv_2106_02608.meanFieldDrift`, `Papers.arxiv_2106_02608.paperResidualDrift`,
  `Papers.arxiv_2106_02608.exactResidualDrift`: Mean-field vector field `f(x; A)` and the
  paper's vs. exact master-equation residual vector fields `f_I(x, e)`.
- `Papers.arxiv_2106_02608.nmfVectorField`: Coupled NMF state-memory vector field `g(m; θ)`.

## Source correspondence

- Diffusion network, transmission matrix `A`, source indicator `χ_S`, and influence `σ`:
  `nmf_arxiv.tex` §1.1–1.4 (`eq:x`, `eq:im`).
- Jump process moments `x_I`, `y_I`, `e_I` and ODE vector fields `f`, `f_I`:
  `nmf_arxiv.tex` §2.1 (`eq:xy`, `eq:z_ode`, `eq:f`, `eq:F`).
- Delay differential equation kernel and coupled NMF system `g(m; θ)`:
  `nmf_arxiv.tex` §2.3–2.4 (`eq:eps`, `eq:dde`, `eq:xh`, `eq:oc`, `eq:g`).

## Formalization notes

See `Papers/arxiv_2106_02608/README.md` (`## Formalization Notes`) for three local source
statement discrepancies documented with standard-Lean-axioms counterexamples and repaired
in this formalization (`thm:z_ode` equation `eq:F`, `prop:rnn` boundary term `K(t)x(0)` and
multi-mode decay, and `thm:infmax-grad` backward full-state adjoint ODE).
-/

namespace Papers.arxiv_2106_02608

open scoped Matrix

public section

section BasicDefs

variable {V : Type*}

/-- A transmission rate matrix `A : Matrix V V ℝ` has zero diagonal (`α_{ii} = 0`) and
nonnegative off-diagonal infection rates `A j i = α_{ij} ≥ 0` from node `i` to node `j`. -/
def IsTransmissionMatrix (A : Matrix V V ℝ) : Prop :=
  (∀ i : V, A i i = 0) ∧ (∀ i j : V, 0 ≤ A j i)

lemma isTransmissionMatrix_def (A : Matrix V V ℝ) :
    IsTransmissionMatrix A = ((∀ i : V, A i i = 0) ∧ (∀ i j : V, 0 ≤ A j i)) := by
  unfold IsTransmissionMatrix; rfl

@[simp, grind =]
lemma isTransmissionMatrix_iff {A : Matrix V V ℝ} :
    IsTransmissionMatrix A ↔ (∀ i : V, A i i = 0) ∧ (∀ i j : V, 0 ≤ A j i) := by
  unfold IsTransmissionMatrix; rfl

lemma IsTransmissionMatrix.diag_zero {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A) (i : V) :
    A i i = 0 := hA.1 i

lemma IsTransmissionMatrix.nonneg {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A) (i j : V) :
    0 ≤ A j i := hA.2 i j

/-- Binary indicator vector `χ_S : V → ℝ` of a source set `S : Finset V`. -/
noncomputable def sourceIndicator (S : Finset V) (i : V) : ℝ := by
  classical
  exact if i ∈ S then 1 else 0

lemma sourceIndicator_apply [DecidableEq V] (S : Finset V) (i : V) :
    sourceIndicator S i = if i ∈ S then 1 else 0 := by
  let f : [DecidableEq V] → ℝ := fun [DecidableEq V] ↦ if i ∈ S then 1 else 0
  have h : ∀ d₁ d₂ : DecidableEq V, @f d₁ = @f d₂ := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  exact h _ _

lemma sourceIndicator_def [DecidableEq V] (S : Finset V) :
    sourceIndicator S = fun i ↦ if i ∈ S then 1 else 0 :=
  funext (sourceIndicator_apply S)

@[simp]
lemma sourceIndicator_mem {S : Finset V} {i : V} (hi : i ∈ S) :
    sourceIndicator S i = 1 := by
  classical
  simp [sourceIndicator, hi]

@[simp]
lemma sourceIndicator_notMem {S : Finset V} {i : V} (hi : i ∉ S) :
    sourceIndicator S i = 0 := by
  classical
  simp [sourceIndicator, hi]

/-- Binary indicator configuration `ξ_S : V → Bool` corresponding to `S : Finset V`. -/
noncomputable def sourceConfig (S : Finset V) (i : V) : Bool := by
  classical
  exact decide (i ∈ S)

lemma sourceConfig_apply [DecidableEq V] (S : Finset V) (i : V) :
    sourceConfig S i = decide (i ∈ S) := by
  let f : [DecidableEq V] → Bool := fun [DecidableEq V] ↦ decide (i ∈ S)
  have h : ∀ d₁ d₂ : DecidableEq V, @f d₁ = @f d₂ := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  exact h _ _

@[simp]
lemma sourceConfig_mem {S : Finset V} {i : V} (hi : i ∈ S) :
    sourceConfig S i = true := by
  classical
  simp [sourceConfig, hi]

@[simp]
lemma sourceConfig_notMem {S : Finset V} {i : V} (hi : i ∉ S) :
    sourceConfig S i = false := by
  classical
  simp [sourceConfig, hi]

/-- Initial Dirac probability distribution `δ_{ξ_S}` on `V → Bool` for seed set `S`. -/
noncomputable def initDist (S : Finset V) (ξ : V → Bool) : ℝ := by
  classical
  exact if ξ = sourceConfig S then 1 else 0

@[simp]
lemma initDist_self (S : Finset V) :
    initDist S (sourceConfig S) = 1 := by
  classical
  simp [initDist]

@[simp]
lemma initDist_of_ne {S : Finset V} {ξ : V → Bool} (h : ξ ≠ sourceConfig S) :
    initDist S ξ = 0 := by
  classical
  simp [initDist, h]

lemma initDist_apply (S : Finset V) (ξ : V → Bool) [Decidable (ξ = sourceConfig S)] :
    initDist S ξ = if ξ = sourceConfig S then 1 else 0 := by
  by_cases h : ξ = sourceConfig S
  · subst h; simp
  · simp [h]

/-- Reconstructed subset moment `y_J(x) + e_J` for `|J| ≥ 2` and `x_k` for `J = {k}`. -/
def reconstructedMoment (x : V → ℝ) (e : Finset V → ℝ) (J : Finset V) : ℝ :=
  if J.card ≤ 1 then ∏ k ∈ J, x k else (∏ k ∈ J, x k) + e J

lemma reconstructedMoment_def (x : V → ℝ) (e : Finset V → ℝ) (J : Finset V) :
    reconstructedMoment x e J =
      if J.card ≤ 1 then ∏ k ∈ J, x k else (∏ k ∈ J, x k) + e J := by
  unfold reconstructedMoment; rfl

end BasicDefs

section FintypeDefs

variable {V : Type*} [Fintype V]

/-- Total infection rate at healthy node `i` in configuration `ξ : V → Bool` under
transmission matrix `A` (`A i j = α_{ji}`). -/
def nodeInfectionRate (A : Matrix V V ℝ) (ξ : V → Bool) (i : V) : ℝ :=
  if ξ i then 0 else ∑ j : V, A i j * (if ξ j then 1 else 0)

lemma nodeInfectionRate_def (A : Matrix V V ℝ) (ξ : V → Bool) (i : V) :
    nodeInfectionRate A ξ i = if ξ i then 0 else ∑ j : V, A i j * (if ξ j then 1 else 0) := by
  unfold nodeInfectionRate; rfl

@[simp]
lemma nodeInfectionRate_of_true (A : Matrix V V ℝ) {ξ : V → Bool} {i : V} (hi : ξ i = true) :
    nodeInfectionRate A ξ i = 0 := by
  simp [nodeInfectionRate, hi]

lemma nodeInfectionRate_of_false (A : Matrix V V ℝ) {ξ : V → Bool} {i : V} (hi : ξ i = false) :
    nodeInfectionRate A ξ i = ∑ j : V, A i j * (if ξ j then 1 else 0) := by
  simp [nodeInfectionRate, hi]

lemma nodeInfectionRate_nonneg {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A)
    (ξ : V → Bool) (i : V) : 0 ≤ nodeInfectionRate A ξ i := by
  rw [nodeInfectionRate_def]
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg j i) ?_
    split_ifs <;> norm_num

/-- Continuous-time independent cascade (CIC) Markov generator `Q` on configurations
`ξ, η : V → Bool`, where `Q ξ η` is the transition rate from `ξ` to `η`. -/
noncomputable def cicGenerator (A : Matrix V V ℝ) : Matrix (V → Bool) (V → Bool) ℝ := by
  classical
  exact Matrix.of fun ξ η ↦
    if η = ξ then
      -∑ i : V, nodeInfectionRate A ξ i
    else
      ∑ i : V,
        if ξ i = false ∧ η = Function.update ξ i true then nodeInfectionRate A ξ i else 0

lemma cicGenerator_diag (A : Matrix V V ℝ) (ξ : V → Bool) :
    cicGenerator A ξ ξ = -∑ i : V, nodeInfectionRate A ξ i := by
  classical
  simp [cicGenerator]

lemma cicGenerator_of_ne (A : Matrix V V ℝ) {ξ η : V → Bool} (hne : η ≠ ξ) :
    cicGenerator A ξ η = by
      classical
      exact ∑ i : V,
        if ξ i = false ∧ η = Function.update ξ i true then nodeInfectionRate A ξ i else 0 := by
  classical
  simp [cicGenerator, hne]

lemma cicGenerator_apply_of_ne [DecidableEq V] (A : Matrix V V ℝ) {ξ η : V → Bool} (hne : η ≠ ξ) :
    cicGenerator A ξ η = ∑ i : V,
      if ξ i = false ∧ η = Function.update ξ i true then nodeInfectionRate A ξ i else 0 := by
  rw [cicGenerator_of_ne A hne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let g : [DecidableEq V] → ℝ := fun [DecidableEq V] ↦
    if ξ i = false ∧ η = Function.update ξ i true then nodeInfectionRate A ξ i else 0
  have h : ∀ d₁ d₂ : DecidableEq V, @g d₁ = @g d₂ := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  exact h _ _

/-- Exact configuration probability distribution `p(t) = exp(t Qᵀ) δ_{ξ_S}` at time `t`. -/
noncomputable def stateProb (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) : (V → Bool) → ℝ := by
  classical
  exact (NormedSpace.exp (t • (cicGenerator A)ᵀ)).mulVec (initDist S)

lemma stateProb_def [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) :
    stateProb A S t = (NormedSpace.exp (t • (cicGenerator A)ᵀ)).mulVec (initDist S) := by
  let g : [Fintype (V → Bool)] → [DecidableEq (V → Bool)] → (V → Bool) → ℝ :=
    fun [Fintype (V → Bool)] [DecidableEq (V → Bool)] ↦
      (NormedSpace.exp (t • (cicGenerator A)ᵀ)).mulVec (initDist S)
  have h : ∀ (f₁ f₂ : Fintype (V → Bool)) (d₁ d₂ : DecidableEq (V → Bool)),
      @g f₁ d₁ = @g f₂ d₂ := fun f₁ f₂ d₁ d₂ ↦ by
    cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl
  exact h _ _ _ _

@[simp]
lemma stateProb_zero (A : Matrix V V ℝ) (S : Finset V) :
    stateProb A S 0 = initDist S := by
  classical
  simp [stateProb]

/-- Joint infection probability `x_I(t) = 𝔼[∏_{i ∈ I} X_i(t)]` for subset `I : Finset V`. -/
noncomputable def subsetMoment (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) (I : Finset V) : ℝ := by
  classical
  exact ∑ ξ : V → Bool, stateProb A S t ξ * (if ∀ i ∈ I, ξ i = true then 1 else 0)

lemma subsetMoment_def [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) (I : Finset V) :
    subsetMoment A S t I =
      ∑ ξ : V → Bool, stateProb A S t ξ * (if ∀ i ∈ I, ξ i = true then 1 else 0) := by
  refine Finset.sum_congr (congrArg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _))
    fun ξ _ ↦ ?_
  congr 2

/-- Marginal infection probability `x_i(t) = 𝔼[X_i(t)]` of node `i` at time `t`. -/
noncomputable def nodeProb (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) (i : V) : ℝ :=
  subsetMoment A S t {i}

lemma nodeProb_def (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) (i : V) :
    nodeProb A S t i = subsetMoment A S t {i} := by
  unfold nodeProb; rfl

/-- Total expected influence `σ(t; χ_S) = ∑_{i ∈ V} x_i(t)` at time `t`. -/
noncomputable def influence (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) : ℝ :=
  ∑ i : V, nodeProb A S t i

lemma influence_def (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) :
    influence A S t = ∑ i : V, nodeProb A S t i := by
  unfold influence; rfl

/-- Mean-field product approximation `y_I(t) = ∏_{i ∈ I} x_i(t)`. -/
noncomputable def prodMoment (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) (I : Finset V) : ℝ :=
  ∏ i ∈ I, nodeProb A S t i

lemma prodMoment_def (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) (I : Finset V) :
    prodMoment A S t I = ∏ i ∈ I, nodeProb A S t i := by
  unfold prodMoment; rfl

/-- Unresolved moment residual `e_I(t) = x_I(t) - y_I(t)`. -/
noncomputable def residualMoment (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) (I : Finset V) : ℝ :=
  subsetMoment A S t I - prodMoment A S t I

lemma residualMoment_def (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) (I : Finset V) :
    residualMoment A S t I = subsetMoment A S t I - prodMoment A S t I := by
  unfold residualMoment; rfl

/-- Mean-field streaming drift `f(x; A)_i = (Ax)_i - x_i (Ax)_i`. -/
def meanFieldDrift (A : Matrix V V ℝ) (x : V → ℝ) (i : V) : ℝ :=
  (A.mulVec x) i - x i * (A.mulVec x) i

lemma meanFieldDrift_def (A : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    meanFieldDrift A x i = (A.mulVec x) i - x i * (A.mulVec x) i := by
  unfold meanFieldDrift; rfl

/-- Literal residual ODE right-hand side `f_I(x, e)` printed in `eq:F` of the paper. -/
noncomputable def paperResidualDrift
    (A : Matrix V V ℝ) (x : V → ℝ) (e : Finset V → ℝ) (I : Finset V) : ℝ := by
  classical
  exact (∑ i ∈ I, ∑ j ∈ Finset.univ \ I,
      A i j * (reconstructedMoment x e I - reconstructedMoment x e (insert j I))) -
    ∑ i ∈ I, (∏ k ∈ I.erase i, x k) *
      ∑ j ∈ Finset.univ.erase i, A i j * (x j - x i * x j - e {i, j})

lemma paperResidualDrift_def [DecidableEq V] (A : Matrix V V ℝ) (x : V → ℝ)
    (e : Finset V → ℝ) (I : Finset V) :
    paperResidualDrift A x e I =
      (∑ i ∈ I, ∑ j ∈ Finset.univ \ I,
          A i j * (reconstructedMoment x e I - reconstructedMoment x e (insert j I))) -
        ∑ i ∈ I, (∏ k ∈ I.erase i, x k) *
          ∑ j ∈ Finset.univ.erase i, A i j * (x j - x i * x j - e {i, j}) := by
  let g : [DecidableEq V] → ℝ := fun [DecidableEq V] ↦
    (∑ i ∈ I, ∑ j ∈ Finset.univ \ I,
        A i j * (reconstructedMoment x e I - reconstructedMoment x e (insert j I))) -
      ∑ i ∈ I, (∏ k ∈ I.erase i, x k) *
        ∑ j ∈ Finset.univ.erase i, A i j * (x j - x i * x j - e {i, j})
  have h : ∀ d₁ d₂ : DecidableEq V, @g d₁ = @g d₂ := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  exact h _ _

/-- Exact Kolmogorov master-equation residual ODE right-hand side for `e_I'(t)`. -/
noncomputable def exactResidualDrift
    (A : Matrix V V ℝ) (x : V → ℝ) (e : Finset V → ℝ) (I : Finset V) : ℝ := by
  classical
  exact (∑ i ∈ I,
      ((∑ j ∈ I.erase i,
          A i j * (reconstructedMoment x e (I.erase i) - reconstructedMoment x e I)) +
       (∑ j ∈ Finset.univ \ I,
          A i j * (reconstructedMoment x e (insert j (I.erase i)) -
            reconstructedMoment x e (insert j I))))) -
    ∑ i ∈ I, (∏ k ∈ I.erase i, x k) *
      ∑ j ∈ Finset.univ.erase i, A i j * (x j - x i * x j - e {i, j})

lemma exactResidualDrift_def [DecidableEq V] (A : Matrix V V ℝ) (x : V → ℝ)
    (e : Finset V → ℝ) (I : Finset V) :
    exactResidualDrift A x e I =
      (∑ i ∈ I,
        ((∑ j ∈ I.erase i,
            A i j * (reconstructedMoment x e (I.erase i) - reconstructedMoment x e I)) +
         (∑ j ∈ Finset.univ \ I,
            A i j * (reconstructedMoment x e (insert j (I.erase i)) -
              reconstructedMoment x e (insert j I))))) -
        ∑ i ∈ I, (∏ k ∈ I.erase i, x k) *
          ∑ j ∈ Finset.univ.erase i, A i j * (x j - x i * x j - e {i, j}) := by
  let g : [DecidableEq V] → ℝ := fun [DecidableEq V] ↦
    (∑ i ∈ I,
      ((∑ j ∈ I.erase i,
          A i j * (reconstructedMoment x e (I.erase i) - reconstructedMoment x e I)) +
       (∑ j ∈ Finset.univ \ I,
          A i j * (reconstructedMoment x e (insert j (I.erase i)) -
            reconstructedMoment x e (insert j I))))) -
      ∑ i ∈ I, (∏ k ∈ I.erase i, x k) *
        ∑ j ∈ Finset.univ.erase i, A i j * (x j - x i * x j - e {i, j})
  have h : ∀ d₁ d₂ : DecidableEq V, @g d₁ = @g d₂ := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  exact h _ _

/-- Combined exact CIC moment-residual ODE vector field `f̄(x, e)` (`eq:z_ode` with repaired
`exactResidualDrift`) on `(V → ℝ) × (Finset V → ℝ)`. -/
noncomputable def cicMomentResidualDrift
    (A : Matrix V V ℝ) (z : (V → ℝ) × (Finset V → ℝ)) : (V → ℝ) × (Finset V → ℝ) := by
  classical
  exact (fun i ↦ meanFieldDrift A z.1 i - ∑ j : V, A i j * z.2 {i, j},
    fun I ↦ exactResidualDrift A z.1 z.2 I)

lemma cicMomentResidualDrift_def [DecidableEq V] (A : Matrix V V ℝ)
    (z : (V → ℝ) × (Finset V → ℝ)) :
    cicMomentResidualDrift A z =
      (fun i ↦ meanFieldDrift A z.1 i - ∑ j : V, A i j * z.2 {i, j},
       fun I ↦ exactResidualDrift A z.1 z.2 I) := by
  let g : [DecidableEq V] → (V → ℝ) × (Finset V → ℝ) := fun [DecidableEq V] ↦
    (fun i ↦ meanFieldDrift A z.1 i - ∑ j : V, A i j * z.2 {i, j},
     fun I ↦ exactResidualDrift A z.1 z.2 I)
  have h : ∀ d₁ d₂ : DecidableEq V, @g d₁ = @g d₂ := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  exact h _ _

@[simp]
lemma cicMomentResidualDrift_fst [DecidableEq V] (A : Matrix V V ℝ)
    (z : (V → ℝ) × (Finset V → ℝ)) (i : V) :
    (cicMomentResidualDrift A z).1 i =
      meanFieldDrift A z.1 i - ∑ j : V, A i j * z.2 {i, j} := by
  rw [cicMomentResidualDrift_def]

@[simp]
lemma cicMomentResidualDrift_snd (A : Matrix V V ℝ) (z : (V → ℝ) × (Finset V → ℝ))
    (I : Finset V) :
    (cicMomentResidualDrift A z).2 I = exactResidualDrift A z.1 z.2 I := by
  classical
  rw [cicMomentResidualDrift_def]

@[simp]
lemma cicMomentResidualDrift_zero_fst (A : Matrix V V ℝ) (x : V → ℝ) :
    (cicMomentResidualDrift A (x, 0)).1 = meanFieldDrift A x := by
  classical
  ext i
  simp [cicMomentResidualDrift_fst]

/-- Exponential-sum memory kernel `K(t) = ∑_{l ∈ L} B_l exp(-t C_l)`. -/
noncomputable def expSumKernel {ι : Type*} [Fintype ι]
    (B C : ι → Matrix V V ℝ) (t : ℝ) : Matrix V V ℝ := by
  classical
  exact ∑ l : ι, B l * NormedSpace.exp ((-t) • C l)

lemma expSumKernel_def {ι : Type*} [Fintype ι] [DecidableEq V]
    (B C : ι → Matrix V V ℝ) (t : ℝ) :
    expSumKernel B C t = ∑ l : ι, B l * NormedSpace.exp ((-t) • C l) := by
  let g : [DecidableEq V] → Matrix V V ℝ := fun [DecidableEq V] ↦
    ∑ l : ι, B l * NormedSpace.exp ((-t) • C l)
  have h : ∀ d₁ d₂ : DecidableEq V, @g d₁ = @g d₂ := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  exact h _ _

/-- Coupled NMF dynamics `g((x, h); (A, B, C, η))` with single exponential memory kernel. -/
def nmfVectorField {Θ : Type*}
    (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A B C : Matrix V V ℝ) (eta : Θ) (m : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  (fun i ↦ meanFieldDrift A m.1 i + eps m.1 m.2 eta i,
   B.mulVec m.1 - C.mulVec m.2)

lemma nmfVectorField_def {Θ : Type*}
    (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A B C : Matrix V V ℝ) (eta : Θ) (m : (V → ℝ) × (V → ℝ)) :
    nmfVectorField eps A B C eta m =
      (fun i ↦ meanFieldDrift A m.1 i + eps m.1 m.2 eta i,
       B.mulVec m.1 - C.mulVec m.2) := by
  unfold nmfVectorField; rfl

@[simp]
lemma nmfVectorField_fst {Θ : Type*}
    (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A B C : Matrix V V ℝ) (eta : Θ) (m : (V → ℝ) × (V → ℝ)) :
    (nmfVectorField eps A B C eta m).1 =
      fun i ↦ meanFieldDrift A m.1 i + eps m.1 m.2 eta i := by
  unfold nmfVectorField; rfl

@[simp]
lemma nmfVectorField_snd {Θ : Type*}
    (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A B C : Matrix V V ℝ) (eta : Θ) (m : (V → ℝ) × (V → ℝ)) :
    (nmfVectorField eps A B C eta m).2 = B.mulVec m.1 - C.mulVec m.2 := by
  unfold nmfVectorField; rfl

end FintypeDefs

end

end Papers.arxiv_2106_02608
