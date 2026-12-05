module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezzat Elokda, Saverio Bolognani, Ashish R.
   Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic
   Risk", arXiv:2109.03182 (v1), https://arxiv.org/abs/2109.03182, DOI:
   https://doi.org/10.1109/CDC45484.2021.9683739. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03182.Model

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import PaperLib.Optimization.GameTheory.Kakutani

/-!
# Bellman Equation, Best Response, and Existence of Stationary Equilibria

This module formalizes Section II.E (`model.tex:153-174`) and Section III (`equilibrium.tex:1-31`)
of Elokda, Bolognani, and Hota (`arXiv:2109.03182v1`):

- Invertibility of $I - \alpha P$ for every row-stochastic matrix $P$ and $\alpha \in [0, 1)$
  (`isUnit_one_sub_smul_rowStochastic`).
- Discounted value function $V(\pi, d) = (I - \alpha P(\pi, d))^{-1} R(\pi)$ (`valueFn`), its
  Bellman fixed-point characterization and uniqueness (`valueFn_eq_bellman`,
  `eq_valueFn_of_bellman`), and continuity on $\Pi \times \mathcal{D}$
  (`continuousOn_valueFn_coord`).
- Single-stage deviation Q-function $Q[s, z, a, \tilde{z}](\pi, d)$ (`qFn`) and its continuity.
- Best-response correspondence $B_{s, z}(\pi, d)$ (`bestResponse`, Definition 1,
  `equilibrium.tex:6-11`) via `GameTheory.bestRespSimplex`, and stationary equilibrium
  (`IsStationaryEquilibrium`, Definition 2, `equilibrium.tex:17-23`).
- Existence of a stationary equilibrium (`exists_stationaryEquilibrium`, Theorem 1,
  `equilibrium.tex:27-29`), proved unconditionally via Kakutani's fixed-point theorem
  (`GameTheory.kakutani_fixed_point`).
-/

namespace Papers.arxiv_2109_03182

noncomputable section

public section

/-- For any row-stochastic matrix $P$ on a finite index set and discount factor $\alpha \in [0, 1)$,
the matrix $I - \alpha P$ is invertible (`model.tex:167`). -/
theorem isUnit_one_sub_smul_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    IsUnit (1 - α • P) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hnonempty : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv_ne (Subsingleton.elim v 0)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
    Finset.univ_nonempty
  have hi₀_pos : 0 < |v i₀| := by
    by_contra hle
    push Not at hle
    apply hv_ne
    funext i
    have hi : |v i| ≤ 0 := (hi₀_max i (Finset.mem_univ i)).trans hle
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  have hrow_eq : v i₀ = α * ∑ j, P i₀ j * v j := by
    have h0 := congr_fun hv_eq i₀
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at h0
    simpa [Matrix.mulVec, dotProduct] using h0
  have hP_nonneg : ∀ i j, 0 ≤ P i j := (Matrix.mem_rowStochastic.mp hP).1
  have hP_sum : ∑ j, P i₀ j = 1 := by
    have h1 := congr_fun (Matrix.mem_rowStochastic.mp hP).2 i₀
    simpa [Matrix.mulVec, dotProduct] using h1
  have hbound : |v i₀| ≤ α * |v i₀| := by
    calc |v i₀|
        = |α * ∑ j, P i₀ j * v j| := by rw [hrow_eq]
      _ = α * |∑ j, P i₀ j * v j| := by rw [abs_mul, abs_of_nonneg hα₀]
      _ ≤ α * ∑ j, |P i₀ j * v j| := by
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hα₀
      _ ≤ α * ∑ j, P i₀ j * |v i₀| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hα₀
            rw [abs_mul, abs_of_nonneg (hP_nonneg i₀ j)]
            exact mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (hP_nonneg i₀ j)
      _ = α * ((∑ j, P i₀ j) * |v i₀|) := by rw [← Finset.sum_mul]
      _ = α * |v i₀| := by rw [hP_sum, one_mul]
  have hstrict : α * |v i₀| < |v i₀| := by nlinarith
  linarith

private lemma continuousOn_sum_bellman {X ι : Type*} [TopologicalSpace X] {A : Set X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_matrix_det {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {A : Set X} {f : X → Matrix ι ι ℝ} (hf : ContinuousOn f A) :
    ContinuousOn (fun x => (f x).det) A := by
  simp_rw [Matrix.det_apply]
  refine continuousOn_sum_bellman _ fun σ _ => ?_
  have hprod : ∀ (s : Finset ι),
      ContinuousOn (fun x => ∏ i ∈ s, f x (σ i) i) A := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      have hcoord : ContinuousOn (fun x => f x (σ a) a) A := by
        rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
        exact ((continuous_apply a).comp (continuous_apply (σ a))).comp hf
      exact hcoord.mul ih
  exact (hprod Finset.univ).const_smul (Equiv.Perm.sign σ)

private lemma continuousOn_matrix_adjugate_entry {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {A : Set X} {f : X → Matrix ι ι ℝ} (hf : ContinuousOn f A) (i j : ι) :
    ContinuousOn (fun x => (f x).adjugate i j) A := by
  simp_rw [Matrix.adjugate_apply]
  refine continuousOn_matrix_det ?_
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
  refine continuous_matrix fun a b => ?_
  change Continuous (fun x : ↥A => ((f x.1).updateRow j (Pi.single i (1 : ℝ))) a b)
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne ha]
    exact ((continuous_apply b).comp (continuous_apply a)).comp hf

private lemma continuousOn_matrix_inv_entry {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {A : Set X} {f : X → Matrix ι ι ℝ} (hf : ContinuousOn f A)
    (hunit : ∀ x ∈ A, IsUnit (f x)) (i j : ι) :
    ContinuousOn (fun x => (f x)⁻¹ i j) A := by
  have heq : ∀ x ∈ A, (f x)⁻¹ i j = (f x).det⁻¹ * (f x).adjugate i j := fun x _ => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.mul ?_ (continuousOn_matrix_adjugate_entry hf i j)
  refine (continuousOn_matrix_det hf).inv₀ fun x hx => ?_
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp (hunit x hx))

namespace EpidemicModel

variable {Z aMax : ℕ} (M : EpidemicModel Z aMax)

lemma isUnit_one_sub_alpha_transMatrix {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) :
    IsUnit (1 - M.alpha • M.transMatrix π d) :=
  isUnit_one_sub_smul_rowStochastic (M.transMatrix_mem_rowStochastic hπ hd)
    M.alpha_nonneg M.alpha_lt_one

/-- Expected discounted infinite-horizon reward $V(\pi, d) = (I - \alpha P(\pi, d))^{-1} R(\pi)$
(`model.tex:165`, Eq. `eq:V-function`). -/
def valueFn (π : Policy Z aMax) (d : StateDist Z) : State Z → ℝ :=
  Matrix.mulVec (1 - M.alpha • M.transMatrix π d)⁻¹ (M.expectedReward π)

lemma valueFn_def (π : Policy Z aMax) (d : StateDist Z) :
    M.valueFn π d = Matrix.mulVec (1 - M.alpha • M.transMatrix π d)⁻¹ (M.expectedReward π) := by
  rfl

/-- Vector Bellman equation $(I - \alpha P(\pi, d)) V(\pi, d) = R(\pi)$ (`model.tex:165`). -/
lemma one_sub_alpha_mulVec_valueFn {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) :
    Matrix.mulVec (1 - M.alpha • M.transMatrix π d) (M.valueFn π d) = M.expectedReward π := by
  rw [valueFn_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (M.isUnit_one_sub_alpha_transMatrix hπ hd)),
    Matrix.one_mulVec]

/-- Coordinatewise Bellman equation (`model.tex:161`):
$V[s, z](\pi, d) = R[s, z](\pi) + \alpha \sum_{s^+, z^+} P[s^+, z^+ \mid s, z](\pi, d)
V[s^+, z^+](\pi, d)$. -/
theorem valueFn_eq_bellman {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (x : State Z) :
    M.valueFn π d x = M.expectedReward π x +
      M.alpha * ∑ x' : State Z, M.transMatrix π d x x' * M.valueFn π d x' := by
  have h := M.one_sub_alpha_mulVec_valueFn hπ hd
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h
  have hx := congr_fun h x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hx
  linarith

/-- Uniqueness of the solution to the Bellman equation (`model.tex:161-167`). -/
theorem eq_valueFn_of_bellman {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z)
    {V : State Z → ℝ}
    (hV : ∀ x : State Z, V x = M.expectedReward π x +
      M.alpha * ∑ x' : State Z, M.transMatrix π d x x' * V x') :
    V = M.valueFn π d := by
  have hlin : Matrix.mulVec (1 - M.alpha • M.transMatrix π d) V = M.expectedReward π := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    linarith [hV x]
  have hdet : IsUnit (1 - M.alpha • M.transMatrix π d).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (M.isUnit_one_sub_alpha_transMatrix hπ hd)
  calc V
      = Matrix.mulVec (1 : Matrix (State Z) (State Z) ℝ) V := (Matrix.one_mulVec V).symm
    _ = Matrix.mulVec ((1 - M.alpha • M.transMatrix π d)⁻¹ *
          (1 - M.alpha • M.transMatrix π d)) V := by
          rw [Matrix.nonsing_inv_mul _ hdet]
    _ = Matrix.mulVec (1 - M.alpha • M.transMatrix π d)⁻¹
          (Matrix.mulVec (1 - M.alpha • M.transMatrix π d) V) := by
          rw [Matrix.mulVec_mulVec]
    _ = M.valueFn π d := by rw [hlin, valueFn_def]

/-- Continuity of the value function $V(\pi, d)$ in the social state $(\pi, d)$ on
$\Pi \times \mathcal{D}$ (`model.tex:167`). -/
theorem continuousOn_valueFn_coord (x : State Z) :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.valueFn p.1 p.2 x)
      (socialStateSet Z aMax) := by
  have hA : ContinuousOn
      (fun p : Policy Z aMax × StateDist Z => 1 - M.alpha • M.transMatrix p.1 p.2)
      (socialStateSet Z aMax) :=
    continuousOn_const.sub (M.continuousOn_transMatrix.const_smul M.alpha)
  have hunit : ∀ p ∈ socialStateSet Z aMax, IsUnit (1 - M.alpha • M.transMatrix p.1 p.2) :=
    fun p hp => M.isUnit_one_sub_alpha_transMatrix
      (mem_socialStateSet_iff.mp hp).1 (mem_socialStateSet_iff.mp hp).2
  simp only [valueFn_def, Matrix.mulVec, dotProduct]
  refine continuousOn_sum_bellman _ fun y _ => ContinuousOn.mul ?_ ?_
  · exact continuousOn_matrix_inv_entry hA hunit x y
  · exact (((continuous_apply y).comp M.continuous_expectedReward).comp continuous_fst).continuousOn

/-- Single-stage deviation Q-function $Q[s, z, a, \tilde{z}](\pi, d)$
(`model.tex:170-173`, Eq. `eq:definitionQ`). -/
def qFn (π : Policy Z aMax) (d : StateDist Z) (x : State Z) (u : Action aMax Z) : ℝ :=
  M.reward x u + M.alpha * ∑ x' : State Z, M.stateTransProb π d x u x' * M.valueFn π d x'

lemma qFn_def (π : Policy Z aMax) (d : StateDist Z) (x : State Z) (u : Action aMax Z) :
    M.qFn π d x u =
      M.reward x u + M.alpha * ∑ x' : State Z, M.stateTransProb π d x u x' * M.valueFn π d x' := by
  rfl

/-- Simplified Q-function formula exploiting deterministic zone transitions
$\mathbb{P}[z^+ \mid z, \tilde{z}] = \mathbf{1}_{z^+ = \tilde{z}}$. -/
lemma qFn_eq_sum_infectionState (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) :
    M.qFn π d x u = M.reward x u + M.alpha *
      ∑ s' : InfectionState, M.infectionTransProb π d x.1 x.2 u.1 s' * M.valueFn π d (s', u.2) := by
  rw [qFn_def, Fintype.sum_prod_type]
  congr 2
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp [stateTransProb_def, zoneTransProb_def]

/-- Expected single-stage deviation reward under policy $\pi$ equals the value function $V(\pi, d)$.
-/
lemma sum_policy_qFn_eq_valueFn {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (x : State Z) :
    ∑ u : Action aMax Z, π x u * M.qFn π d x u = M.valueFn π d x := by
  rw [M.valueFn_eq_bellman hπ hd x, expectedReward_def]
  simp_rw [qFn_def, mul_add, Finset.sum_add_distrib, transMatrix_apply]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun u _ => ?_
  ring

lemma continuousOn_qFn (x : State Z) :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.qFn p.1 p.2 x)
      (socialStateSet Z aMax) := by
  rw [continuousOn_pi]
  intro u
  simp only [qFn_def]
  refine continuousOn_const.add (continuousOn_const.mul ?_)
  exact continuousOn_sum_bellman _ fun x' _ =>
    (M.continuousOn_stateTransProb x u x').mul (M.continuousOn_valueFn_coord x')

/-- Definition 1 (`equilibrium.tex:6-11`, Eq. `eq:BestResponse`): best-response correspondence
$B_{s, z}(\pi, d) \subseteq \Delta(\mathcal{A} \times \mathcal{Z})$ at social state $(\pi, d)$. -/
def bestResponse (π : Policy Z aMax) (d : StateDist Z) (x : State Z) : Set (ActionDist aMax Z) :=
  GameTheory.bestRespSimplex (Action aMax Z) 1 (M.qFn π d x)

lemma bestResponse_def (π : Policy Z aMax) (d : StateDist Z) (x : State Z) :
    M.bestResponse π d x = GameTheory.bestRespSimplex (Action aMax Z) 1 (M.qFn π d x) := by rfl

lemma mem_bestResponse_iff {π : Policy Z aMax} {d : StateDist Z} {x : State Z}
    {σ : ActionDist aMax Z} :
    σ ∈ M.bestResponse π d x ↔
      σ ∈ actionDistSet aMax Z ∧
      ∀ σ' ∈ actionDistSet aMax Z, 0 ≤ ∑ u : Action aMax Z, (σ u - σ' u) * M.qFn π d x u := by
  rw [bestResponse_def, GameTheory.mem_bestRespSimplex_iff, actionDistSet_def]

lemma mem_bestResponse_iff_le_sum {π : Policy Z aMax} {d : StateDist Z} {x : State Z}
    {σ : ActionDist aMax Z} :
    σ ∈ M.bestResponse π d x ↔
      σ ∈ actionDistSet aMax Z ∧
      ∀ u : Action aMax Z, M.qFn π d x u ≤ ∑ v : Action aMax Z, σ v * M.qFn π d x v := by
  rw [bestResponse_def, GameTheory.mem_bestRespSimplex_iff_mul_le_sum zero_le_one,
    actionDistSet_def]
  simp only [one_mul]

/-- Characterization of `(SE.1)` at a single state: for a valid social state $(\pi, d)$,
$\pi[\cdot \mid s, z] \in B_{s, z}(\pi, d)$ iff every action $(a, \tilde{z})$ satisfies
$Q[s, z, a, \tilde{z}](\pi, d) \le V[s, z](\pi, d)$. -/
lemma policy_mem_bestResponse_iff_qFn_le_valueFn {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (x : State Z) :
    π x ∈ M.bestResponse π d x ↔ ∀ u : Action aMax Z, M.qFn π d x u ≤ M.valueFn π d x := by
  rw [mem_bestResponse_iff_le_sum, M.sum_policy_qFn_eq_valueFn hπ hd x]
  exact and_iff_right (mem_policySet_iff.mp hπ x)

/-- One-step state-distribution update $d^+ = d \, P(\pi, d)$
(`equilibrium.tex:21`, `dynamics.tex:5`). -/
def nextStateDist (π : Policy Z aMax) (d : StateDist Z) : StateDist Z :=
  Matrix.vecMul d (M.transMatrix π d)

lemma nextStateDist_def (π : Policy Z aMax) (d : StateDist Z) :
    M.nextStateDist π d = Matrix.vecMul d (M.transMatrix π d) := by rfl

lemma nextStateDist_apply (π : Policy Z aMax) (d : StateDist Z) (x' : State Z) :
    M.nextStateDist π d x' = ∑ x : State Z, d x * M.transMatrix π d x x' := by rfl

lemma nextStateDist_mem_stateDistSet {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) :
    M.nextStateDist π d ∈ stateDistSet Z := by
  have hP := Matrix.mem_rowStochastic.mp (M.transMatrix_mem_rowStochastic hπ hd)
  rw [mem_stateDistSet_iff]
  refine ⟨fun x' => ?_, ?_⟩
  · rw [nextStateDist_apply]
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg ((mem_stateDistSet_iff.mp hd).1 x) (hP.1 x x')
  · simp_rw [nextStateDist_apply]
    rw [Finset.sum_comm]
    have hrow : ∀ x : State Z, ∑ x' : State Z, M.transMatrix π d x x' = 1 := fun x => by
      have h1 := congr_fun hP.2 x
      simpa [Matrix.mulVec, dotProduct] using h1
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    exact (mem_stateDistSet_iff.mp hd).2

lemma continuousOn_nextStateDist :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.nextStateDist p.1 p.2)
      (socialStateSet Z aMax) := by
  rw [continuousOn_pi]
  intro x'
  simp only [nextStateDist_apply]
  refine continuousOn_sum_bellman _ fun x _ => ContinuousOn.mul ?_ ?_
  · exact ((continuous_apply x).comp continuous_snd).continuousOn
  · exact M.continuousOn_transMatrix_entry x x'

/-- Definition 2 (`equilibrium.tex:17-23`, Eqs. `eq:SE-1`, `eq:SE-2`): a social state
$(\boldsymbol{\pi}, \boldsymbol{d}) \in \Pi \times \mathcal{D}$ is a stationary equilibrium iff
$\boldsymbol{\pi}[\cdot \mid s, z] \in B_{s, z}(\boldsymbol{\pi}, \boldsymbol{d})$ for every
$(s, z) \in \mathcal{S} \times \mathcal{Z}$ and
$\boldsymbol{d} = \boldsymbol{d} \, P(\boldsymbol{\pi}, \boldsymbol{d})$. -/
def IsStationaryEquilibrium (π : Policy Z aMax) (d : StateDist Z) : Prop :=
  (π, d) ∈ socialStateSet Z aMax ∧
  (∀ x : State Z, π x ∈ M.bestResponse π d x) ∧
  d = M.nextStateDist π d

lemma isStationaryEquilibrium_def (π : Policy Z aMax) (d : StateDist Z) :
    M.IsStationaryEquilibrium π d =
      ((π, d) ∈ socialStateSet Z aMax ∧
       (∀ x : State Z, π x ∈ M.bestResponse π d x) ∧
       d = M.nextStateDist π d) := by rfl

lemma isStationaryEquilibrium_iff {π : Policy Z aMax} {d : StateDist Z} :
    M.IsStationaryEquilibrium π d ↔
      π ∈ policySet Z aMax ∧ d ∈ stateDistSet Z ∧
      (∀ x : State Z, π x ∈ M.bestResponse π d x) ∧
      d = M.nextStateDist π d := by
  rw [isStationaryEquilibrium_def, mem_socialStateSet_iff, and_assoc]

/-- Theorem 1 (`equilibrium.tex:27-29`, citing Theorem 1 of Elokda–Censi–Bolognani):
a stationary equilibrium $(\boldsymbol{\pi}, \boldsymbol{d})$ for the dynamic population epidemic
game is guaranteed to exist. Proved directly via Kakutani's fixed-point theorem
(`GameTheory.kakutani_fixed_point`) on the compact convex social-state space
$\Pi \times \mathcal{D}$. -/
theorem exists_stationaryEquilibrium [NeZero Z] :
    ∃ π : Policy Z aMax, ∃ d : StateDist Z, M.IsStationaryEquilibrium π d := by
  let K : Set (Policy Z aMax × StateDist Z) := socialStateSet Z aMax
  let B : Policy Z aMax × StateDist Z → Set (Policy Z aMax) :=
    fun p => Set.univ.pi fun x => M.bestResponse p.1 p.2 x
  let D : Policy Z aMax × StateDist Z → Set (StateDist Z) :=
    fun p => {M.nextStateDist p.1 p.2}
  let F : Policy Z aMax × StateDist Z → Set (Policy Z aMax × StateDist Z) :=
    fun p => B p ×ˢ D p
  have hB_closed : GameTheory.HasClosedGraphOn K (policySet Z aMax) B := by
    rw [policySet_def]
    refine GameTheory.HasClosedGraphOn.pi fun x => ?_
    simpa [bestResponse_def, actionDistSet_def] using
      GameTheory.hasClosedGraphOn_bestRespSimplex 1 (M.continuousOn_qFn x)
  have hD_closed : GameTheory.HasClosedGraphOn K (stateDistSet Z) D := by
    rw [GameTheory.hasClosedGraphOn_iff]
    have hcont : Continuous (fun q : ↥K × ↥(stateDistSet Z) =>
        ((q.2 : StateDist Z), M.nextStateDist (q.1 : Policy Z aMax × StateDist Z).1
          (q.1 : Policy Z aMax × StateDist Z).2)) := by
      refine Continuous.prodMk (continuous_subtype_val.comp continuous_snd) ?_
      exact (continuousOn_iff_continuous_domRestrict.mp M.continuousOn_nextStateDist).comp
        continuous_fst
    exact isClosed_diagonal.preimage hcont
  have hF_closed : GameTheory.HasClosedGraphOn K K F := by
    simpa [K, F, socialStateSet_def] using hB_closed.prod hD_closed
  have hF_sub : ∀ p ∈ K, F p ⊆ K := by
    intro p hp q hq
    refine mem_socialStateSet_iff.mpr ⟨?_, ?_⟩
    · rw [mem_policySet_iff]
      intro x
      rw [actionDistSet_def]
      exact GameTheory.bestRespSimplex_subset (hq.1 x (Set.mem_univ x))
    · rw [Set.mem_singleton_iff.mp hq.2]
      exact M.nextStateDist_mem_stateDistSet
        (mem_socialStateSet_iff.mp hp).1 (mem_socialStateSet_iff.mp hp).2
  have hF_ne : ∀ p ∈ K, (F p).Nonempty := by
    intro p _
    have hB_ne : (B p).Nonempty := by
      have h : ∀ x : State Z, (M.bestResponse p.1 p.2 x).Nonempty := fun x =>
        GameTheory.nonempty_bestRespSimplex zero_le_one (M.qFn p.1 p.2 x)
      exact ⟨fun x => (h x).choose, fun x _ => (h x).choose_spec⟩
    exact hB_ne.prod (Set.singleton_nonempty _)
  have hF_conv : ∀ p ∈ K, Convex ℝ (F p) := by
    intro p _
    have hB_conv : Convex ℝ (B p) :=
      convex_pi fun x _ => GameTheory.convex_bestRespSimplex 1 (M.qFn p.1 p.2 x)
    exact hB_conv.prod (convex_singleton _)
  obtain ⟨⟨π, d⟩, hmem, hfix⟩ := GameTheory.kakutani_fixed_point
    (nonempty_socialStateSet Z aMax)
    (isCompact_socialStateSet Z aMax)
    (convex_socialStateSet Z aMax)
    hF_sub hF_ne hF_conv hF_closed
  refine ⟨π, d, hmem, ?_, ?_⟩
  · intro x
    exact hfix.1 x (Set.mem_univ x)
  · exact Set.mem_singleton_iff.mp hfix.2

end EpidemicModel

end

end

end Papers.arxiv_2109_03182
