module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.MatrixNotation
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.StoppedValue
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Markov Chains, Occupation Operator, and Evolution Equation

This module formalizes Sections III and IV of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms:
discrete-time homogeneous Markov chains on `ℕ → X`, taboo transition matrices on `H ⊆ X`,
transience, and the Green (occupation) operator `G = ∑' k, Q ^ k`; stopping times, occupation
measures, hitting operators, reach-avoid identities, the discrete generator `L = P - I`, and the
evolution equation `λ_τ^μ = μ + γ_{<τ}^μ L` on both countable and finite state spaces.

## Main declarations

* `Papers.arxiv_2109_03307.chainLaw`, `Papers.arxiv_2109_03307.chainPointLaw`,
  `Papers.arxiv_2109_03307.transitionMatrix`, `Papers.arxiv_2109_03307.tabooMatrix`,
  `Papers.arxiv_2109_03307.IsTransientOn`, `Papers.arxiv_2109_03307.IsTabooTransientOn`,
  `Papers.arxiv_2109_03307.greenOp`, `Papers.arxiv_2109_03307.greenPotentialVec`
* `Papers.arxiv_2109_03307.pathFiltration`, `Papers.arxiv_2109_03307.firstHitTime`,
  `Papers.arxiv_2109_03307.occupationCount`, `Papers.arxiv_2109_03307.occupationMeasure`,
  `Papers.arxiv_2109_03307.occupationVec`, `Papers.arxiv_2109_03307.hittingDist`,
  `Papers.arxiv_2109_03307.hittingVec`, `Papers.arxiv_2109_03307.generatorMatrix`,
  `Papers.arxiv_2109_03307.evolution_equation_countable`,
  `Papers.arxiv_2109_03307.evolution_equation_tsum_pairing`,
  `Papers.arxiv_2109_03307.evolution_equation_vec`,
  `Papers.arxiv_2109_03307.evolution_equation_dotProduct`

## Source correspondence

* `\label{Sec.MarkovChains}` — `chainLaw`, `chainPointLaw`, `transitionMatrix`, `tabooMatrix`,
  `IsTransientOn`, `IsTabooTransientOn`.
* `\label{EntriesOfTransitionMtx}` — `chainPointLaw_real_eval_eq_transitionMatrix_pow`,
  `chainLaw_real_eval_eq_vecMul_transitionMatrix_pow`.
* `\label{Green_op}` — `greenOp`, `greenOp_eq_tsum`, `greenPotentialVec`.
* `\label{Green_fc}` — `tabooMatrix_pow_apply_eq_chainPointLaw_real`,
  `greenOp_eq_tsum_chainPointLaw_real`.
* `\label{Eq.RelationGreenGenerator}` — `greenOp_eq_one_add_tabooMatrix_mul`,
  `greenOp_eq_one_add_mul_tabooMatrix`, `one_sub_tabooMatrix_mul_greenOp`,
  `greenOp_mul_one_sub_tabooMatrix`, `isUnit_one_sub_tabooMatrix`,
  `eq_sum_tabooMatrix_pow_of_rec`, `tendsto_greenOp_mulVec_of_rec`.
* `\label{Sec.EvolutionEquation}` — `pathFiltration`, `firstHitTime`,
  `chainLaw_firstHitTime_lt_eq_hittingDist`.
* `\label{occ_meas_rv}` — `occupationCount`.
* `\label{occ_meas_est}` — `occupationMeasure`, `occupationMeasure_eq_tsum`,
  `occupationMeasureAsMeasure`.
* `\label{Eq:IntegrationOccupation}` — `occupationVec`, `occupationVec_dotProduct`.
* `\label{hit_prob}` — `hittingDist`, `hittingDist_eq_tsum`.
* `\label{hitting_op}` — `hittingVec`, `hittingVec_dotProduct`.
* `\label{ev_eq}` — `generatorMatrix`, `evolution_equation_countable`, `evolution_equation_vec`.
* `\label{ev_eq_function}` — `evolution_equation_tsum_pairing`, `evolution_equation_dotProduct`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

/-! ### Section III: Homogeneous Markov chains, taboo matrix, and Green operator -/

private theorem sum_eq_sum_subtype_of_eq_zero {α : Type*} [Fintype α] (S : Set α) [Fintype S]
    (g : α → ℝ) (hg : ∀ x ∉ S, g x = 0) : ∑ x : α, g x = ∑ s : S, g s.1 := by
  classical
  rw [← Finset.sum_subset (Finset.filter_subset (· ∈ S) Finset.univ)
    (fun x _ hx ↦ hg x (by simpa using hx))]
  exact (Finset.sum_bij (fun (s : S) _ ↦ s.1)
    (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

private theorem tendsto_matrix_iff {α m n R : Type*} [TopologicalSpace R] {l : Filter α}
    {f : α → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun a ↦ f a i j) l (𝓝 (M i j)) := by
  refine ⟨fun h i j ↦ (continuous_id.matrix_elem i j).continuousAt.tendsto.comp h, fun h ↦ ?_⟩
  exact continuous_id.matrixOf.continuousAt.tendsto.comp
    (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h i j)

private theorem matrix_mul_nonneg {I : Type*} [Fintype I] {A B : Matrix I I ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : I) : 0 ≤ (A * B) i j :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hA i m) (hB m j)

private theorem matrix_rowSum_mul_le {I : Type*} [Fintype I] {A B : Matrix I I ℝ} {c d : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, ∑ j, A i j ≤ c)
    (hd : ∀ i, ∑ j, B i j ≤ d) (hd0 : 0 ≤ d) (i : I) : ∑ k, (A * B) i k ≤ c * d := by
  calc
    ∑ k, (A * B) i k = ∑ j, A i j * ∑ k, B j k := by
          simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, A i j * d := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hd j) (hA i j)
    _ = (∑ j, A i j) * d := (Finset.sum_mul _ _ _).symm
    _ ≤ c * d := mul_le_mul_of_nonneg_right (hc i) hd0

private theorem summable_half_pow_div {N : ℕ} (hN : 0 < N) :
    Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k / N))) := by
  have hgeom : ∀ m : ℕ, ∑ q ∈ Finset.range m, ((1 / 2 : ℝ) ^ q) ≤ 2 := fun m ↦ by
    have hid : ∑ q ∈ Finset.range m, ((1 / 2 : ℝ) ^ q) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => norm_num
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  have hblock : ∀ m : ℕ, ∑ k ∈ Finset.range (N * m), ((1 / 2 : ℝ) ^ (k / N)) =
      (N : ℝ) * ∑ q ∈ Finset.range m, ((1 / 2 : ℝ) ^ q) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N * (m + 1) = N * m + N by ring, Finset.sum_range_add, ih, Finset.sum_range_succ,
        mul_add]; congr 1
      rw [Finset.sum_congr rfl fun r hr ↦ by
        rw [Nat.mul_add_div hN, Nat.div_eq_of_lt (Finset.mem_range.1 hr), add_zero]]; simp
  refine summable_of_sum_range_le (c := 2 * (N : ℝ)) (fun _ ↦ by positivity) fun M ↦ ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_mul_of_pos_left M hN)) (fun _ _ _ ↦ by positivity)).trans
    ((hblock M).le.trans (by linarith [mul_le_mul_of_nonneg_left (hgeom M) (Nat.cast_nonneg N)]))

section MatrixAlgebraicAPI

variable {X : Type*}

/-- Full transition probability matrix `P_{ij} = P(i)(j)` of a homogeneous Markov chain. -/
def transitionMatrix (P : X → PMF X) : Matrix X X ℝ := Matrix.of fun i j ↦ (P i j).toReal
theorem transitionMatrix_def (P : X → PMF X) :
    transitionMatrix P = Matrix.of fun i j ↦ (P i j).toReal := by rfl
@[simp, grind =] theorem transitionMatrix_apply (P : X → PMF X) (i j : X) :
    transitionMatrix P i j = (P i j).toReal := by rfl
theorem transitionMatrix_nonneg (P : X → PMF X) (i j : X) : 0 ≤ transitionMatrix P i j :=
  ENNReal.toReal_nonneg

/-- Taboo transition probability matrix `Q = (P_{ij})_{i, j ∈ H}` restricted to `H ⊆ X`. -/
def tabooMatrix (P : X → PMF X) (H : Set X) : Matrix H H ℝ :=
  Matrix.of fun i j ↦ (P i.1 j.1).toReal
theorem tabooMatrix_def (P : X → PMF X) (H : Set X) :
    tabooMatrix P H = Matrix.of fun i j ↦ (P i.1 j.1).toReal := by rfl
@[simp, grind =] theorem tabooMatrix_apply (P : X → PMF X) (H : Set X) (i j : H) :
    tabooMatrix P H i j = (P i.1 j.1).toReal := by rfl
theorem tabooMatrix_nonneg (P : X → PMF X) (H : Set X) (i j : H) : 0 ≤ tabooMatrix P H i j :=
  ENNReal.toReal_nonneg

/-- Substochasticity of `tabooMatrix P H`: every row sum over finite `H` is at most `1`. -/
theorem sum_tabooMatrix_row_le_one (P : X → PMF X) (H : Set X) [Fintype H] (i : H) :
    ∑ j : H, tabooMatrix P H i j ≤ 1 := by
  let sH : Finset X := (Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩
  have hle : ∑ j : H, P i.1 j.1 ≤ 1 :=
    ((Finset.sum_map Finset.univ ⟨Subtype.val, Subtype.val_injective⟩
      (fun x ↦ P i.1 x)).symm.le.trans (sum_le_tsum sH)).trans (P i.1).tsum_coe.le
  have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rwa [ENNReal.toReal_one, ENNReal.toReal_sum (fun j _ ↦ PMF.apply_ne_top (P i.1) j.1)] at htr

theorem tabooMatrix_mulVec_nonneg (P : X → PMF X) (H : Set X) [Fintype H]
    {v : H → ℝ} (hv : 0 ≤ v) : 0 ≤ tabooMatrix P H *ᵥ v :=
  fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (tabooMatrix_nonneg P H i j) (hv j)

theorem tabooMatrix_mulVec_mono (P : X → PMF X) (H : Set X) [Fintype H]
    {u v : H → ℝ} (huv : u ≤ v) : tabooMatrix P H *ᵥ u ≤ tabooMatrix P H *ᵥ v :=
  fun i ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (huv j) (tabooMatrix_nonneg P H i j)

/-- Each row of `transitionMatrix P` sums to `1`. -/
theorem sum_transitionMatrix_row [Fintype X] (P : X → PMF X) (i : X) :
    ∑ j : X, transitionMatrix P i j = 1 := by
  have h1 : ∑ j : X, P i j = 1 := by simpa [tsum_fintype] using (P i).tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_sum (fun j _ ↦ PMF.apply_ne_top (P i) j), ENNReal.toReal_one] at h2

/-- Right action of `transitionMatrix P` fixes `onesVec X`. -/
@[simp, grind =] theorem transitionMatrix_mulVec_onesVec [Fintype X] (P : X → PMF X) :
    transitionMatrix P *ᵥ onesVec X = onesVec X := by
  ext i; simpa [Matrix.mulVec, dotProduct] using sum_transitionMatrix_row P i

section GreenDefs

variable [DecidableEq X]

theorem tabooMatrix_pow_nonneg (P : X → PMF X) (H : Set X) [Fintype H] (k : ℕ) (i j : H) :
    0 ≤ (tabooMatrix P H ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> positivity
  | succ k ih =>
    rw [pow_succ]; exact matrix_mul_nonneg (fun a b ↦ ih a b) (tabooMatrix_nonneg P H) i j

theorem sum_tabooMatrix_pow_row_le_one (P : X → PMF X) (H : Set X) [Fintype H] (k : ℕ) (i : H) :
    ∑ j : H, (tabooMatrix P H ^ k) i j ≤ 1 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simpa only [mul_one] using matrix_rowSum_mul_le
      (tabooMatrix_pow_nonneg P H k) ih (sum_tabooMatrix_row_le_one P H) zero_le_one i

/-- The Green (occupation) operator `G = ∑' k, Q ^ k` on `H ⊆ X` (`\label{Green_op}`). -/
def greenOp (P : X → PMF X) (H : Set X) [Fintype H] : Matrix H H ℝ :=
  Matrix.of fun i j ↦ ∑' k : ℕ, (tabooMatrix P H ^ k) i j
theorem greenOp_def (P : X → PMF X) (H : Set X) [Fintype H] :
    greenOp P H = Matrix.of fun i j ↦ ∑' k : ℕ, (tabooMatrix P H ^ k) i j := by rfl
@[simp, grind =] theorem greenOp_apply (P : X → PMF X) (H : Set X) [Fintype H] (i j : H) :
    greenOp P H i j = ∑' k : ℕ, (tabooMatrix P H ^ k) i j := by rfl

theorem greenOp_nonneg (P : X → PMF X) (H : Set X) [Fintype H] (i j : H) : 0 ≤ greenOp P H i j :=
  tsum_nonneg fun k ↦ tabooMatrix_pow_nonneg P H k i j

theorem greenOp_mulVec_nonneg (P : X → PMF X) (H : Set X) [Fintype H]
    {f : H → ℝ} (hf : 0 ≤ f) : 0 ≤ greenOp P H *ᵥ f :=
  fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (greenOp_nonneg P H i j) (hf j)

theorem greenOp_mulVec_mono (P : X → PMF X) (H : Set X) [Fintype H]
    {f g : H → ℝ} (hfg : f ≤ g) : greenOp P H *ᵥ f ≤ greenOp P H *ᵥ g :=
  fun i ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfg j) (greenOp_nonneg P H i j)

/-- Potential vector `Gf` of `f : H → ℝ` under the Green operator (`\label{Green_op}`). -/
def greenPotentialVec (P : X → PMF X) (H : Set X) [Fintype H] (f : H → ℝ) : H → ℝ :=
  greenOp P H *ᵥ f
theorem greenPotentialVec_def (P : X → PMF X) (H : Set X) [Fintype H] (f : H → ℝ) :
    greenPotentialVec P H f = greenOp P H *ᵥ f := by rfl
@[simp, grind =]
theorem greenPotentialVec_apply (P : X → PMF X) (H : Set X) [Fintype H] (f : H → ℝ) (i : H) :
    greenPotentialVec P H f i = (greenOp P H *ᵥ f) i := by rfl

/-- Unfolding formula for any sequence satisfying `v_{n+1} = b + Q *ᵥ v_n`
(`\label{Eq.RelationGreenGenerator}`). -/
theorem eq_sum_tabooMatrix_pow_of_rec {P : X → PMF X} {H : Set X} [Fintype H]
    {b v₀ : H → ℝ} {v : ℕ → H → ℝ} (h0 : v 0 = v₀)
    (hstep : ∀ n : ℕ, v (n + 1) = b + tabooMatrix P H *ᵥ v n) (n : ℕ) :
    v n = (∑ k ∈ Finset.range n, (tabooMatrix P H ^ k) *ᵥ b) + (tabooMatrix P H ^ n) *ᵥ v₀ := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hstep n, ih, Matrix.mulVec_add, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [Finset.sum_range_succ']; simp [add_left_comm, add_comm]

end GreenDefs

end MatrixAlgebraicAPI

/-- Natural coordinate filtration `ℱ_t = σ(X_0, …, X_t)` on canonical path space `ℕ → X`. -/
def pathFiltration (X : Type*) [MeasurableSpace X] :
    Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ ↦ X)) := Filtration.piLE (X := fun _ : ℕ ↦ X)
theorem pathFiltration_def (X : Type*) [MeasurableSpace X] :
    pathFiltration X = Filtration.piLE (X := fun _ : ℕ ↦ X) := by rfl

/-- The coordinate process `(t, ω) ↦ ω t` on `ℕ → X` is adapted to `pathFiltration X`. -/
theorem adapted_coord (X : Type*) [MeasurableSpace X] :
    Adapted (pathFiltration X) (fun t (ω : ℕ → X) ↦ ω t) := fun t ↦
  (measurable_pi_apply (⟨t, Set.mem_Iic.2 le_rfl⟩ : Set.Iic t)).comp
    (measurable_iff_comap_le (f := Preorder.restrictLe (π := fun _ : ℕ ↦ X) t).2 le_rfl)

private theorem exists_prefix_preimage_of_measurableSet_pathFiltration
    {X : Type*} [MeasurableSpace X] {t : ℕ} {A : Set (ℕ → X)}
    (hA : MeasurableSet[pathFiltration X t] A) :
    ∃ S : Set (Fin (t + 1) → X), MeasurableSet S ∧
      (fun ω (k : Fin (t + 1)) ↦ ω k.1) ⁻¹' S = A := by
  rw [pathFiltration_def, Filtration.piLE_eq_comap_frestrictLe] at hA
  rcases hA with ⟨S₀, hS₀, rfl⟩
  let φ : (Fin (t + 1) → X) → (∀ j : ↥(Finset.Iic t), X) :=
    fun w j ↦ w ⟨j.1, Nat.lt_succ_iff.2 (Finset.mem_Iic.1 j.2)⟩
  exact ⟨φ ⁻¹' S₀, hS₀.preimage (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _), rfl⟩

private theorem measurableSet_pathFiltration_forall_le_mem {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (H : Set X) (t : ℕ) :
    MeasurableSet[pathFiltration X t] {ω : ℕ → X | ∀ s ≤ t, ω s ∈ H} := by
  rw [show {ω : ℕ → X | ∀ s ≤ t, ω s ∈ H} = ⋂ s ∈ Finset.Iic t, (fun ω : ℕ → X ↦ ω s) ⁻¹' H by
    ext ω; simp [Finset.mem_Iic]]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Iic t)) fun s hs ↦
    (pathFiltration X).mono (Finset.mem_Iic.1 hs) _
      ((adapted_coord X s) (DiscreteMeasurableSpace.forall_measurableSet H))

private theorem measurableSet_tabooVisit {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (H : Set X) (t : ℕ) (x : X) :
    MeasurableSet {ω : ℕ → X | (∀ s < t, ω s ∈ H) ∧ ω t = x} := by
  rw [show {ω : ℕ → X | (∀ s < t, ω s ∈ H) ∧ ω t = x} =
    (⋂ s ∈ Finset.range t, (fun ω : ℕ → X ↦ ω s) ⁻¹' H) ∩ (fun ω ↦ ω t) ⁻¹' {x} by
    ext ω; simp [Finset.mem_range]]
  exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range t)) fun s _ ↦
    (DiscreteMeasurableSpace.forall_measurableSet H).preimage (measurable_pi_apply s)).inter
    ((measurableSet_singleton x).preimage (measurable_pi_apply t))

section CountableChainLaw

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]

/-- Path law on `ℕ → X` of the homogeneous Markov chain with initial measure `μ` and kernel `P`. -/
def chainLaw (μ : Measure X) (P : X → PMF X) : Measure (ℕ → X) :=
  TauCeti.Probability.markovChainLaw μ (Kernel.ofPMF P)
theorem chainLaw_def (μ : Measure X) (P : X → PMF X) :
    chainLaw μ P = TauCeti.Probability.markovChainLaw μ (Kernel.ofPMF P) := by rfl

instance instIsProbabilityMeasureChainLaw (μ : Measure X) (P : X → PMF X)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (chainLaw μ P) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw μ (Kernel.ofPMF P)))
instance instIsFiniteMeasureChainLaw (μ : Measure X) (P : X → PMF X)
    [IsFiniteMeasure μ] : IsFiniteMeasure (chainLaw μ P) :=
  inferInstanceAs (IsFiniteMeasure (TauCeti.Probability.markovChainLaw μ (Kernel.ofPMF P)))
instance instSFiniteChainLaw (μ : Measure X) (P : X → PMF X)
    [SFinite μ] : SFinite (chainLaw μ P) :=
  inferInstanceAs (SFinite (TauCeti.Probability.markovChainLaw μ (Kernel.ofPMF P)))

/-- Path law on `ℕ → X` of the homogeneous Markov chain started deterministically at `i : X`. -/
def chainPointLaw (P : X → PMF X) (i : X) : Measure (ℕ → X) := chainLaw (Measure.dirac i) P
theorem chainPointLaw_def (P : X → PMF X) (i : X) :
    chainPointLaw P i = chainLaw (Measure.dirac i) P := by rfl
instance instIsProbabilityMeasureChainPointLaw (P : X → PMF X) (i : X) :
    IsProbabilityMeasure (chainPointLaw P i) :=
  instIsProbabilityMeasureChainLaw (Measure.dirac i) P
@[simp, grind =] theorem chainLaw_dirac (P : X → PMF X) (i : X) :
    chainLaw (Measure.dirac i) P = chainPointLaw P i := by rfl
@[simp] theorem chainLaw_map_eval_zero (μ : Measure X) (P : X → PMF X) :
    (chainLaw μ P).map (fun ω ↦ ω 0) = μ :=
  TauCeti.Probability.markovChainLaw_map_eval_zero μ (Kernel.ofPMF P)

theorem chainLaw_eval_zero (μ : Measure X) (P : X → PMF X) (j : X) :
    chainLaw μ P {ω | ω 0 = j} = μ {j} := by
  have h := Measure.ext_iff.1 (chainLaw_map_eval_zero μ P) {j} (measurableSet_singleton j)
  rwa [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton j)] at h

theorem chainLaw_apply_eq_tsum (μ : Measure X) (P : X → PMF X)
    {s : Set (ℕ → X)} (hs : MeasurableSet s) :
    chainLaw μ P s = ∑' i : X, μ {i} * chainPointLaw P i s := by
  rw [chainLaw_def, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_countable']
  exact tsum_congr fun i ↦ by rw [Kernel.markovChainKernel_apply, mul_comm]; rfl

/-- One-step Markov identity for any `ℱ_t`-measurable path event `A` on countable state space. -/
theorem chainLaw_inter_eval_succ (μ : Measure X) [SFinite μ] (P : X → PMF X)
    {t : ℕ} {A : Set (ℕ → X)} (hA : MeasurableSet[pathFiltration X t] A) (j : X) :
    chainLaw μ P (A ∩ {ω | ω (t + 1) = j}) =
      ∑' i : X, chainLaw μ P (A ∩ {ω | ω t = i}) * P i j := by
  obtain ⟨S, hS, hAS⟩ := exists_prefix_preimage_of_measurableSet_pathFiltration hA
  have hpair : Measurable (fun ω : ℕ → X ↦ ((fun k : Fin (t + 1) ↦ ω k.1), ω (t + 1))) := by
    fun_prop
  have hpre : A ∩ {ω | ω (t + 1) = j} =
      (fun ω : ℕ → X ↦ ((fun k : Fin (t + 1) ↦ ω k.1), ω (t + 1))) ⁻¹' (S ×ˢ {j}) := by
    rw [← hAS]; ext ω; simp [Set.mem_preimage]
  have hk : Measurable (fun a : Fin (t + 1) → X ↦ (Kernel.ofPMF P) (a (Fin.last t)) {j}) :=
    ((Kernel.ofPMF P).measurable_coe (measurableSet_singleton j)).comp
      (measurable_pi_apply (Fin.last t))
  calc
    chainLaw μ P (A ∩ {ω | ω (t + 1) = j})
        = ((chainLaw μ P).map
            (fun ω : ℕ → X ↦ ((fun k : Fin (t + 1) ↦ ω k.1), ω (t + 1)))) (S ×ˢ {j}) := by
          rw [Measure.map_apply hpair (hS.prod (measurableSet_singleton j)), hpre]
    _ = ∫⁻ ω in A, P (ω t) j ∂chainLaw μ P := by
          rw [chainLaw_def, TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
            Measure.compProd_apply_prod hS (measurableSet_singleton j)]
          simp only [Kernel.comap_apply]
          rw [setLIntegral_map
            (f := fun a : Fin (t + 1) → X ↦ (Kernel.ofPMF P) (a (Fin.last t)) {j})
            hS hk (by fun_prop)]
          simp [hAS, Kernel.ofPMF_apply_singleton]
    _ = ∫⁻ i, P i j ∂(((chainLaw μ P).restrict A).map (fun ω ↦ ω t)) :=
          (lintegral_map (f := fun i : X ↦ P i j)
            (measurable_of_countable _) (measurable_pi_apply t)).symm
    _ = ∑' i : X, chainLaw μ P (A ∩ {ω | ω t = i}) * P i j := by
          rw [lintegral_countable']
          refine tsum_congr fun i ↦ ?_
          rw [Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton i),
            Measure.restrict_apply ((measurableSet_singleton i).preimage (measurable_pi_apply t)),
            Set.inter_comm, mul_comm]; rfl

private theorem ennreal_hasSum_toReal_tsum {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

/-- Real-valued initial-law decomposition on arbitrary countable state spaces. -/
theorem chainLaw_pmf_real_apply_tsum (μ : PMF X) (P : X → PMF X)
    {s : Set (ℕ → X)} (hs : MeasurableSet s) :
    (chainLaw μ.toMeasure P).real s = ∑' i : X, (μ i).toReal * (chainPointLaw P i).real s := by
  have hne : (∑' i : X, μ.toMeasure {i} * chainPointLaw P i s) ≠ ⊤ := by
    rw [← chainLaw_apply_eq_tsum μ.toMeasure P hs]; exact measure_ne_top _ _
  have hhas := ennreal_hasSum_toReal_tsum hne
  rw [measureReal_def, chainLaw_apply_eq_tsum μ.toMeasure P hs, ← hhas.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.toReal_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    measureReal_def]

/-- Real-valued one-step Markov identity for any `ℱ_t`-measurable path event `A` on countable
state spaces. -/
theorem chainLaw_real_inter_eval_succ_tsum (μ : Measure X) [IsFiniteMeasure μ] (P : X → PMF X)
    {t : ℕ} {A : Set (ℕ → X)} (hA : MeasurableSet[pathFiltration X t] A) (j : X) :
    (chainLaw μ P).real (A ∩ {ω | ω (t + 1) = j}) =
      ∑' i : X, (chainLaw μ P).real (A ∩ {ω | ω t = i}) * transitionMatrix P i j := by
  have hne : (∑' i : X, chainLaw μ P (A ∩ {ω | ω t = i}) * P i j) ≠ ⊤ := by
    rw [← chainLaw_inter_eval_succ μ P hA j]; exact measure_ne_top _ _
  have hhas := ennreal_hasSum_toReal_tsum hne
  rw [measureReal_def, chainLaw_inter_eval_succ μ P hA j, ← hhas.tsum_eq]
  exact tsum_congr fun i ↦ by rw [ENNReal.toReal_mul, measureReal_def, transitionMatrix_apply]

/-- Transience on `H ⊆ X`: starting from `i ∈ H`, visiting `H` infinitely often has probability
`0`. -/
def IsTransientOn (P : X → PMF X) (H : Set X) : Prop :=
  ∀ i ∈ H, chainPointLaw P i {ω | ∃ᶠ t in Filter.atTop, ω t ∈ H} = 0
theorem isTransientOn_def (P : X → PMF X) (H : Set X) :
    IsTransientOn P H = ∀ i ∈ H, chainPointLaw P i {ω | ∃ᶠ t in Filter.atTop, ω t ∈ H} = 0 := by
  rfl
@[simp, grind =] theorem isTransientOn_iff (P : X → PMF X) (H : Set X) :
    IsTransientOn P H ↔ ∀ i ∈ H, chainPointLaw P i {ω | ∃ᶠ t in Filter.atTop, ω t ∈ H} = 0 := by
  rfl

/-- Taboo transience on `H ⊆ X`: starting from `i ∈ H`, remaining in `H` forever has probability
`0`. -/
def IsTabooTransientOn (P : X → PMF X) (H : Set X) : Prop :=
  ∀ i ∈ H, chainPointLaw P i {ω | ∀ t : ℕ, ω t ∈ H} = 0
theorem isTabooTransientOn_def (P : X → PMF X) (H : Set X) :
    IsTabooTransientOn P H = ∀ i ∈ H, chainPointLaw P i {ω | ∀ t : ℕ, ω t ∈ H} = 0 := by rfl
@[simp, grind =] theorem isTabooTransientOn_iff (P : X → PMF X) (H : Set X) :
    IsTabooTransientOn P H ↔ ∀ i ∈ H, chainPointLaw P i {ω | ∀ t : ℕ, ω t ∈ H} = 0 := by rfl

/-- Transience on `H` implies taboo transience on `H`. -/
theorem IsTransientOn.isTabooTransientOn {P : X → PMF X} {H : Set X}
    (h : IsTransientOn P H) : IsTabooTransientOn P H :=
  fun i hi ↦ measure_mono_null (fun _ hω ↦ (Filter.Eventually.of_forall hω).frequently) (h i hi)

section TabooAndGreenIdentities

variable [DecidableEq X]

/-- Taboo `t`-step path probability identity: `(Q ^ t)_{ij}` equals the probability starting from
`i` of staying in `H` at all times `< t` and occupying `j` at time `t` (`\label{Green_fc}`). -/
theorem tabooMatrix_pow_apply_eq_chainPointLaw_real (P : X → PMF X) (H : Set X) [Fintype H]
    (t : ℕ) (i j : H) :
    (tabooMatrix P H ^ t) i j =
      (chainPointLaw P i.1).real {ω | (∀ s < t, ω s ∈ H) ∧ ω t = j.1} := by
  induction t generalizing j with
  | zero =>
    rw [show {ω : ℕ → X | (∀ s < 0, ω s ∈ H) ∧ ω 0 = j.1} = {ω | ω 0 = j.1} by ext; simp, pow_zero,
      Matrix.one_apply, chainPointLaw_def, measureReal_def, chainLaw_eval_zero,
      Measure.dirac_apply' i.1 (measurableSet_singleton j.1)]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte,
        Set.indicator_of_notMem (show i.1 ∉ ({j.1} : Set X) from fun h ↦ hij (Subtype.ext h)),
        ENNReal.toReal_zero]
  | succ t ih =>
    let A : Set (ℕ → X) := {ω | ∀ s ≤ t, ω s ∈ H}
    have hA : MeasurableSet[pathFiltration X t] A := measurableSet_pathFiltration_forall_le_mem H t
    have hev : {ω : ℕ → X | (∀ s < t + 1, ω s ∈ H) ∧ ω (t + 1) = j.1} =
        A ∩ {ω | ω (t + 1) = j.1} := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Nat.lt_succ_iff]
    let sH : Finset X := (Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩
    have hstep : chainPointLaw P i.1 (A ∩ {ω | ω (t + 1) = j.1}) =
        ∑ m : H, chainPointLaw P i.1 (A ∩ {ω | ω t = m.1}) * P m.1 j.1 := by
      rw [chainPointLaw_def, chainLaw_inter_eval_succ (Measure.dirac i.1) P hA j.1]
      simp_rw [← chainPointLaw_def]
      rw [tsum_eq_sum (s := sH) (fun x hx ↦ by
        have hxH : x ∉ H := fun h ↦ hx (Finset.mem_map.2 ⟨⟨x, h⟩, Finset.mem_univ _, rfl⟩)
        have hempty : A ∩ {ω : ℕ → X | ω t = x} = ∅ := by
          ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]; exact fun hω htx ↦ hxH (htx ▸ hω t le_rfl)
        simp [hempty]), Finset.sum_map]; rfl
    rw [hev, measureReal_def, hstep, ENNReal.toReal_sum (fun m _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (PMF.apply_ne_top (P m.1) j.1)),
      pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : A ∩ {ω : ℕ → X | ω t = m.1} = {ω | (∀ s < t, ω s ∈ H) ∧ ω t = m.1} := by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
      exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ m.2) (h1 s)
    rw [ENNReal.toReal_mul, ← measureReal_def, hm, ← ih m, tabooMatrix_apply]

theorem sum_tabooMatrix_pow_row_eq_chainPointLaw_real (P : X → PMF X) (H : Set X) [Fintype H]
    (t : ℕ) (i : H) :
    ∑ j : H, (tabooMatrix P H ^ t) i j = (chainPointLaw P i.1).real {ω | ∀ s ≤ t, ω s ∈ H} := by
  simp_rw [tabooMatrix_pow_apply_eq_chainPointLaw_real]
  let E : H → Set (ℕ → X) := fun j ↦ {ω | (∀ s < t, ω s ∈ H) ∧ ω t = j.1}
  have hdisj : Pairwise (Disjoint on E) := fun _ _ hj ↦
    Set.disjoint_left.2 fun _ h₁ h₂ ↦ hj (Subtype.ext (h₁.2.symm.trans h₂.2))
  have hunion : (⋃ j : H, E j) = {ω : ℕ → X | ∀ s ≤ t, ω s ∈ H} := by
    ext ω; simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hlt, hjt⟩ s hs ↦ ?_, fun h ↦ ⟨⟨ω t, h t le_rfl⟩, fun s hs ↦ h s hs.le, rfl⟩⟩
    exact hs.eq_or_lt.elim (fun | rfl => hjt.symm ▸ j.2) (hlt s)
  rw [← measureReal_iUnion_fintype hdisj (fun j ↦ measurableSet_tabooVisit H t j.1), hunion]

/-- Path-occupation series representation of the Green operator entries (`\label{Green_fc}`). -/
theorem greenOp_eq_tsum_chainPointLaw_real (P : X → PMF X) (H : Set X) [Fintype H] (i j : H) :
    greenOp P H i j =
      ∑' t : ℕ, (chainPointLaw P i.1).real {ω | (∀ s < t, ω s ∈ H) ∧ ω t = j.1} := by
  simp_rw [greenOp_apply, tabooMatrix_pow_apply_eq_chainPointLaw_real]

private theorem tendsto_rowSum_tabooMatrix_pow (P : X → PMF X) (H : Set X) [Fintype H] (i : H) :
    Tendsto (fun t : ℕ ↦ ∑ j : H, (tabooMatrix P H ^ t) i j) atTop
      (𝓝 ((chainPointLaw P i.1).real {ω | ∀ t : ℕ, ω t ∈ H})) := by
  let A : ℕ → Set (ℕ → X) := fun t ↦ {ω | ∀ s ≤ t, ω s ∈ H}
  have hmeas : ∀ t : ℕ, NullMeasurableSet (A t) (chainPointLaw P i.1) := fun t ↦
    ((pathFiltration X).le t _ (measurableSet_pathFiltration_forall_le_mem H t)).nullMeasurableSet
  have htend := tendsto_measure_iInter_atTop hmeas (fun _ _ ht _ hω s hs ↦ hω s (hs.trans ht))
    ⟨0, measure_ne_top _ _⟩
  rw [show (⋂ t : ℕ, A t) = {ω : ℕ → X | ∀ t : ℕ, ω t ∈ H} by
    ext ω; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h t ↦ h t t le_rfl, fun h _ s _ ↦ h s⟩] at htend
  have hreal : Tendsto (fun t : ℕ ↦ (chainPointLaw P i.1).real (A t)) atTop
      (𝓝 ((chainPointLaw P i.1).real {ω | ∀ t : ℕ, ω t ∈ H})) :=
    (ENNReal.tendsto_toReal (measure_ne_top (chainPointLaw P i.1) _)).comp htend
  simp_rw [A, ← sum_tabooMatrix_pow_row_eq_chainPointLaw_real P H _ i] at hreal; exact hreal

/-- For finite `H`, `IsTabooTransientOn P H` holds iff `tabooMatrix P H ^ k → 0` as `k → ∞`. -/
theorem isTabooTransientOn_iff_tendsto_tabooMatrix_pow_zero (P : X → PMF X) (H : Set X)
    [Fintype H] :
    IsTabooTransientOn P H ↔ Tendsto (fun k : ℕ ↦ tabooMatrix P H ^ k) atTop (𝓝 0) := by
  rw [tendsto_matrix_iff]; constructor
  · intro hT i j
    have hrow := tendsto_rowSum_tabooMatrix_pow P H i
    rw [show (chainPointLaw P i.1).real {ω | ∀ t : ℕ, ω t ∈ H} = 0 by
      simp [measureReal_def, hT i.1 i.2]] at hrow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrow
      (fun k ↦ tabooMatrix_pow_nonneg P H k i j)
      (fun k ↦ Finset.single_le_sum (fun m _ ↦ tabooMatrix_pow_nonneg P H k i m)
        (Finset.mem_univ j))
  · intro htend x hx
    have hsum : Tendsto (fun k : ℕ ↦ ∑ j : H, (tabooMatrix P H ^ k) ⟨x, hx⟩ j) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ : H, (0 : ℝ) by simp]
      exact tendsto_finsetSum Finset.univ fun j _ ↦ htend ⟨x, hx⟩ j
    exact (measureReal_eq_zero_iff (μ := chainPointLaw P x)).1
      (tendsto_nhds_unique (tendsto_rowSum_tabooMatrix_pow P H ⟨x, hx⟩) hsum)

theorem IsTabooTransientOn.tendsto_tabooMatrix_pow_zero {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) : Tendsto (fun k : ℕ ↦ tabooMatrix P H ^ k) atTop (𝓝 0) :=
  (isTabooTransientOn_iff_tendsto_tabooMatrix_pow_zero P H).1 hT

/-- Under `IsTabooTransientOn P H`, every entry `(tabooMatrix P H ^ k) i j` is summable in `k`. -/
theorem IsTabooTransientOn.summable_tabooMatrix_pow_apply {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) (i j : H) :
    Summable (fun k : ℕ ↦ (tabooMatrix P H ^ k) i j) := by
  have htend := tendsto_matrix_iff.1 hT.tendsto_tabooMatrix_pow_zero
  have hrow : ∀ m : H, ∀ᶠ k in atTop, ∑ l : H, (tabooMatrix P H ^ k) m l ≤ 1 / 2 := fun m ↦ by
    have hm : Tendsto (fun k : ℕ ↦ ∑ l : H, (tabooMatrix P H ^ k) m l) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ : H, (0 : ℝ) by simp]
      exact tendsto_finsetSum Finset.univ fun l _ ↦ htend m l
    exact hm.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (Filter.eventually_all.2 hrow)
  let N : ℕ := max N₀ 1
  have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
  have hQN : ∀ m : H, ∑ l : H, (tabooMatrix P H ^ N) m l ≤ 1 / 2 := hN₀ N (le_max_left N₀ 1)
  have hpowN : ∀ q : ℕ, ∀ m : H, ∑ l : H, ((tabooMatrix P H ^ N) ^ q) m l ≤ (1 / 2 : ℝ) ^ q := by
    intro q; induction q with
    | zero => simp [Matrix.one_apply]
    | succ q ih =>
      intro m; rw [pow_succ, pow_succ]
      exact matrix_rowSum_mul_le
        (fun a b ↦ by rw [← pow_mul]; exact tabooMatrix_pow_nonneg P H (N * q) a b)
        ih hQN (by norm_num) m
  refine Summable.of_nonneg_of_le (fun k ↦ tabooMatrix_pow_nonneg P H k i j) (fun k ↦ ?_)
    (summable_half_pow_div hNpos)
  have hrow_k : ∑ l : H, (tabooMatrix P H ^ k) i l ≤ (1 / 2 : ℝ) ^ (k / N) := by
    rw [show tabooMatrix P H ^ k =
      (tabooMatrix P H ^ N) ^ (k / N) * tabooMatrix P H ^ (k % N) by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]]
    simpa only [mul_one] using matrix_rowSum_mul_le
      (fun a b ↦ by rw [← pow_mul]; exact tabooMatrix_pow_nonneg P H (N * (k / N)) a b)
      (hpowN (k / N)) (sum_tabooMatrix_pow_row_le_one P H (k % N)) zero_le_one i
  exact (Finset.single_le_sum (fun l _ ↦ tabooMatrix_pow_nonneg P H k i l)
    (Finset.mem_univ j)).trans hrow_k

/-- Under `IsTabooTransientOn P H`, `∑' k, tabooMatrix P H ^ k` is summable in `Matrix H H ℝ`. -/
theorem IsTabooTransientOn.summable_tabooMatrix_pow {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) : Summable (fun k : ℕ ↦ tabooMatrix P H ^ k) :=
  Pi.summable.2 fun i ↦ Pi.summable.2 fun j ↦ hT.summable_tabooMatrix_pow_apply i j

theorem IsTabooTransientOn.summable_tabooMatrix_pow_mulVec {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) (f : H → ℝ) (i : H) :
    Summable (fun k : ℕ ↦ (tabooMatrix P H ^ k *ᵥ f) i) := by
  simp_rw [Matrix.mulVec, dotProduct]
  exact summable_sum fun j _ ↦ (hT.summable_tabooMatrix_pow_apply i j).mul_right (f j)

/-- Matrix Neumann series `greenOp P H = ∑' k, tabooMatrix P H ^ k` (`\label{Green_op}`). -/
theorem greenOp_eq_tsum {P : X → PMF X} {H : Set X} [Fintype H] (hT : IsTabooTransientOn P H) :
    greenOp P H = ∑' k : ℕ, tabooMatrix P H ^ k :=
  (Pi.hasSum.2 fun i ↦ Pi.hasSum.2 fun j ↦
    (hT.summable_tabooMatrix_pow_apply i j).hasSum).tsum_eq.symm

/-- Left Green–generator identity `G = I_H + Q * G` (`\label{Eq.RelationGreenGenerator}`). -/
theorem greenOp_eq_one_add_tabooMatrix_mul {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) : greenOp P H = 1 + tabooMatrix P H * greenOp P H := by
  ext i j; rw [greenOp_apply, (hT.summable_tabooMatrix_pow_apply i j).tsum_eq_zero_add]
  simp only [pow_zero, pow_succ', Matrix.add_apply, Matrix.mul_apply]; congr 1
  rw [Summable.tsum_finsetSum (fun m _ ↦
    (hT.summable_tabooMatrix_pow_apply m j).mul_left (tabooMatrix P H i m))]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [tsum_mul_left, greenOp_apply]

/-- Right Green–generator identity `G = I_H + G * Q` (`\label{Eq.RelationGreenGenerator}`). -/
theorem greenOp_eq_one_add_mul_tabooMatrix {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) : greenOp P H = 1 + greenOp P H * tabooMatrix P H := by
  ext i j; rw [greenOp_apply, (hT.summable_tabooMatrix_pow_apply i j).tsum_eq_zero_add]
  simp only [pow_zero, pow_succ, Matrix.add_apply, Matrix.mul_apply]; congr 1
  rw [Summable.tsum_finsetSum (fun m _ ↦
    (hT.summable_tabooMatrix_pow_apply i m).mul_right (tabooMatrix P H m j))]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [tsum_mul_right, greenOp_apply]

/-- Left inverse relation `(I_H - Q) * G = I_H` (`\label{Eq.RelationGreenGenerator}`). -/
theorem one_sub_tabooMatrix_mul_greenOp {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) : (1 - tabooMatrix P H) * greenOp P H = 1 := by
  rw [sub_mul, one_mul]; nth_rw 1 [greenOp_eq_one_add_tabooMatrix_mul hT]
  exact add_sub_cancel_right 1 (tabooMatrix P H * greenOp P H)

/-- Right inverse relation `G * (I_H - Q) = I_H` (`\label{Eq.RelationGreenGenerator}`). -/
theorem greenOp_mul_one_sub_tabooMatrix {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) : greenOp P H * (1 - tabooMatrix P H) = 1 := by
  rw [mul_sub, mul_one]; nth_rw 1 [greenOp_eq_one_add_mul_tabooMatrix hT]
  exact add_sub_cancel_right 1 (greenOp P H * tabooMatrix P H)

/-- Under taboo transience on `H`, the discrete Laplacian `1 - tabooMatrix P H` is invertible. -/
theorem isUnit_one_sub_tabooMatrix {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) : IsUnit (1 - tabooMatrix P H) :=
  ⟨⟨1 - tabooMatrix P H, greenOp P H, one_sub_tabooMatrix_mul_greenOp hT,
    greenOp_mul_one_sub_tabooMatrix hT⟩, rfl⟩

/-- Unique solution of `(1 - Q) *ᵥ v = b` via the Green operator. -/
theorem eq_greenOp_mulVec_of_one_sub_mulVec_eq {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) {v b : H → ℝ} (h : (1 - tabooMatrix P H) *ᵥ v = b) :
    v = greenOp P H *ᵥ b := by
  rw [← h, Matrix.mulVec_mulVec, greenOp_mul_one_sub_tabooMatrix hT, Matrix.one_mulVec]

theorem one_sub_tabooMatrix_mulVec_eq_iff {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) {v b : H → ℝ} :
    (1 - tabooMatrix P H) *ᵥ v = b ↔ v = greenOp P H *ᵥ b := by
  refine ⟨eq_greenOp_mulVec_of_one_sub_mulVec_eq hT, ?_⟩
  rintro rfl; rw [Matrix.mulVec_mulVec, one_sub_tabooMatrix_mul_greenOp hT, Matrix.one_mulVec]

theorem eq_add_tabooMatrix_mulVec_iff {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) {v b : H → ℝ} :
    v = b + tabooMatrix P H *ᵥ v ↔ v = greenOp P H *ᵥ b := by
  rw [← one_sub_tabooMatrix_mulVec_eq_iff hT, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_iff_eq_add]

theorem greenOp_mulVec_eq_tsum {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) (b : H → ℝ) (i : H) :
    (greenOp P H *ᵥ b) i = ∑' k : ℕ, (tabooMatrix P H ^ k *ᵥ b) i := by
  simp_rw [Matrix.mulVec, dotProduct, greenOp_apply]
  rw [Summable.tsum_finsetSum (fun j _ ↦ (hT.summable_tabooMatrix_pow_apply i j).mul_right (b j))]
  exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_right.symm

/-- Any affine iteration `v_{n+1} = b + Q *ᵥ v_n` converges to `greenOp P H *ᵥ b` under taboo
transience (`\label{Eq.RelationGreenGenerator}`). -/
theorem tendsto_greenOp_mulVec_of_rec {P : X → PMF X} {H : Set X} [Fintype H]
    (hT : IsTabooTransientOn P H) {b v₀ : H → ℝ} {v : ℕ → H → ℝ} (h0 : v 0 = v₀)
    (hstep : ∀ n : ℕ, v (n + 1) = b + tabooMatrix P H *ᵥ v n) :
    Tendsto v atTop (𝓝 (greenOp P H *ᵥ b)) := by
  rw [tendsto_pi_nhds]; intro i
  have hexp : ∀ n : ℕ, v n i = (∑ k ∈ Finset.range n, (tabooMatrix P H ^ k *ᵥ b) i) +
      ((tabooMatrix P H ^ n) *ᵥ v₀) i := fun n ↦ by
    rw [eq_sum_tabooMatrix_pow_of_rec h0 hstep n, Pi.add_apply, Finset.sum_apply]
  simp_rw [hexp]
  have h1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (tabooMatrix P H ^ k *ᵥ b) i) atTop
      (𝓝 ((greenOp P H *ᵥ b) i)) := by
    rw [greenOp_mulVec_eq_tsum hT b i]
    exact (hT.summable_tabooMatrix_pow_mulVec b i).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ ↦ ((tabooMatrix P H ^ n) *ᵥ v₀) i) atTop (𝓝 0) := by
    simp_rw [Matrix.mulVec, dotProduct]
    have htend := tendsto_matrix_iff.1 hT.tendsto_tabooMatrix_pow_zero
    rw [show (0 : ℝ) = ∑ _ : H, (0 : ℝ) by simp]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ by simpa using (htend i j).mul_const (v₀ j)
  simpa using h1.add h2

end TabooAndGreenIdentities

end CountableChainLaw

section FiniteStateChainMarginals

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]

theorem chainLaw_pmf_real_apply (μ : PMF X) (P : X → PMF X)
    {s : Set (ℕ → X)} (hs : MeasurableSet s) :
    (chainLaw μ.toMeasure P).real s = ∑ i : X, (μ i).toReal * (chainPointLaw P i).real s := by
  rw [measureReal_def, chainLaw_apply_eq_tsum μ.toMeasure P hs, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), ENNReal.toReal_mul,
      measureReal_def]
  · intro i _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    exact ENNReal.mul_ne_top (PMF.apply_ne_top μ i) (measure_ne_top _ _)

/-- Real-valued one-step Markov identity for any `ℱ_t`-measurable path event `A`. -/
theorem chainLaw_real_inter_eval_succ (μ : Measure X) [IsFiniteMeasure μ] (P : X → PMF X)
    {t : ℕ} {A : Set (ℕ → X)} (hA : MeasurableSet[pathFiltration X t] A) (j : X) :
    (chainLaw μ P).real (A ∩ {ω | ω (t + 1) = j}) =
      ∑ i : X, (chainLaw μ P).real (A ∩ {ω | ω t = i}) * transitionMatrix P i j := by
  rw [measureReal_def, chainLaw_inter_eval_succ μ P hA j, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_mul, measureReal_def, transitionMatrix_apply]
  · intro i _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (PMF.apply_ne_top (P i) j)

/-- The `k`-step transition probability `ℙ^i[X_k = j]` equals `(P ^ k)_{ij}`
(`\label{EntriesOfTransitionMtx}`). -/
theorem chainPointLaw_real_eval_eq_transitionMatrix_pow [DecidableEq X]
    (P : X → PMF X) (k : ℕ) (i j : X) :
    (chainPointLaw P i).real {ω | ω k = j} = (transitionMatrix P ^ k) i j := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, chainPointLaw_def, measureReal_def, chainLaw_eval_zero,
      Measure.dirac_apply' i (measurableSet_singleton j), Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    have huniv : {ω : ℕ → X | ω (k + 1) = j} = Set.univ ∩ {ω | ω (k + 1) = j} :=
      (Set.univ_inter _).symm
    rw [huniv, chainPointLaw_def,
      chainLaw_real_inter_eval_succ (Measure.dirac i) P MeasurableSet.univ j]
    simp_rw [Set.univ_inter, ← chainPointLaw_def, ih, pow_succ, Matrix.mul_apply]

/-- Marginal `k`-step distribution `ℙ^μ[X_k = j] = (μ ᵥ* P ^ k)(j)`
(`\label{EntriesOfTransitionMtx}`). -/
theorem chainLaw_real_eval_eq_vecMul_transitionMatrix_pow [DecidableEq X]
    (μ : PMF X) (P : X → PMF X) (k : ℕ) (j : X) :
    (chainLaw μ.toMeasure P).real {ω | ω k = j} =
      ((fun x ↦ (μ x).toReal) ᵥ* (transitionMatrix P ^ k)) j := by
  rw [chainLaw_pmf_real_apply μ P (s := {ω | ω k = j})
    ((measurableSet_singleton j).preimage (measurable_pi_apply k))]
  simp_rw [chainPointLaw_real_eval_eq_transitionMatrix_pow, Matrix.vecMul, dotProduct]

end FiniteStateChainMarginals

/-! ### Section IV: First hitting times, occupation measure, hitting operator, and evolution -/

section FirstHitTimeAndPathwise

variable {X : Type*}

/-- First hitting time `τ_A(ω) = inf {t ≥ 0 | ω t ∈ A}` (taking value `⊤` if never hit). -/
def firstHitTime (A : Set X) : (ℕ → X) → WithTop ℕ := hittingAfter (fun t (ω : ℕ → X) ↦ ω t) A 0
theorem firstHitTime_def (A : Set X) :
    firstHitTime A = hittingAfter (fun t (ω : ℕ → X) ↦ ω t) A 0 := by rfl

/-- On a discrete state space, `firstHitTime A` is a stopping time for `pathFiltration X`. -/
theorem isStoppingTime_firstHitTime [MeasurableSpace X] [DiscreteMeasurableSpace X] (A : Set X) :
    IsStoppingTime (pathFiltration X) (firstHitTime A) :=
  (adapted_coord X).isStoppingTime_hittingAfter (DiscreteMeasurableSpace.forall_measurableSet A)

@[simp, grind =] theorem firstHitTime_eq_top_iff {A : Set X} {ω : ℕ → X} :
    firstHitTime A ω = ⊤ ↔ ∀ t : ℕ, ω t ∉ A := by simp [firstHitTime_def, hittingAfter_eq_top_iff]

theorem firstHitTime_ne_top_iff {A : Set X} {ω : ℕ → X} :
    firstHitTime A ω ≠ ⊤ ↔ ∃ t : ℕ, ω t ∈ A := by rw [ne_eq, firstHitTime_eq_top_iff]; push Not; rfl

@[simp, grind =] theorem firstHitTime_le_iff {A : Set X} {t : ℕ} {ω : ℕ → X} :
    firstHitTime A ω ≤ (t : WithTop ℕ) ↔ ∃ s ≤ t, ω s ∈ A := by
  change hittingAfter (fun t (ω : ℕ → X) ↦ ω t) A (⊥ : ℕ) ω ≤ (t : WithTop ℕ) ↔ _
  exact hittingAfter_bot_le_iff

@[simp, grind =] theorem lt_firstHitTime_iff {A : Set X} {t : ℕ} {ω : ℕ → X} :
    (t : WithTop ℕ) < firstHitTime A ω ↔ ∀ s ≤ t, ω s ∉ A := by
  rw [← not_le, firstHitTime_le_iff]; push Not; rfl

@[simp, grind =] theorem firstHitTime_lt_iff {A : Set X} {t : ℕ} {ω : ℕ → X} :
    firstHitTime A ω < (t : WithTop ℕ) ↔ ∃ s < t, ω s ∈ A := by
  cases t with
  | zero => simp
  | succ m =>
    have hle : firstHitTime A ω < ((m + 1 : ℕ) : WithTop ℕ) ↔
        firstHitTime A ω ≤ (m : WithTop ℕ) := by
      by_cases htop : firstHitTime A ω = ⊤
      · simp [htop]
      · lift firstHitTime A ω to ℕ using htop with k
        simp only [Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_le_coe, Nat.lt_succ_iff]
    rw [hle, firstHitTime_le_iff]; simp only [Nat.lt_succ_iff]

theorem firstHitTime_eq_zero_of_mem {A : Set X} {ω : ℕ → X} (h : ω 0 ∈ A) : firstHitTime A ω = 0 :=
  le_antisymm ((firstHitTime_le_iff (t := 0)).2 ⟨0, le_rfl, h⟩) bot_le

@[simp, grind =] theorem firstHitTime_eq_zero_iff {A : Set X} {ω : ℕ → X} :
    firstHitTime A ω = 0 ↔ ω 0 ∈ A := by
  change firstHitTime A ω = ((0 : ℕ) : WithTop ℕ) ↔ ω 0 ∈ A
  refine ⟨fun h ↦ ?_, firstHitTime_eq_zero_of_mem⟩
  obtain ⟨s, hs0, hs⟩ := firstHitTime_le_iff.1 h.le; rwa [Nat.le_zero.1 hs0] at hs

theorem firstHitTime_eq_nat_iff {A : Set X} {t : ℕ} {ω : ℕ → X} :
    firstHitTime A ω = (t : WithTop ℕ) ↔ ω t ∈ A ∧ ∀ s < t, ω s ∉ A := by
  constructor
  · intro h
    obtain ⟨s, hst, hsA⟩ := firstHitTime_le_iff.1 h.le
    have hnlt : ¬ firstHitTime A ω < (t : WithTop ℕ) := by simp [h]
    rw [firstHitTime_lt_iff] at hnlt; push Not at hnlt
    exact hst.eq_or_lt.elim (fun heq ↦ ⟨heq ▸ hsA, hnlt⟩) (fun hslt ↦ False.elim (hnlt s hslt hsA))
  · rintro ⟨htA, hall⟩
    refine le_antisymm (firstHitTime_le_iff.2 ⟨t, le_rfl, htA⟩) ?_
    rw [← not_lt, firstHitTime_lt_iff]; push Not; exact hall

theorem stoppedValue_firstHitTime_mem {A : Set X} {ω : ℕ → X} (h : firstHitTime A ω ≠ ⊤) :
    stoppedValue (fun t (w : ℕ → X) ↦ w t) (firstHitTime A) ω ∈ A :=
  hittingAfter_mem_set_of_ne_top h

theorem reachAvoid_set_eq {U E : Set X} (hUE : Disjoint U E) :
    {ω : ℕ → X | firstHitTime U ω < firstHitTime E ω} =
      {ω | firstHitTime (U ∪ E) ω ≠ ⊤ ∧
        stoppedValue (fun t (w : ℕ → X) ↦ w t) (firstHitTime (U ∪ E)) ω ∈ U} := by
  ext ω; simp only [Set.mem_ofPred_eq]
  constructor
  · intro hlt
    lift firstHitTime U ω to ℕ using ne_top_of_lt hlt with t ht
    obtain ⟨htU, hbeforeU⟩ := firstHitTime_eq_nat_iff.1 ht.symm
    have hbeforeE : ∀ s ≤ t, ω s ∉ E := lt_firstHitTime_iff.1 hlt
    have hunion : firstHitTime (U ∪ E) ω = (t : WithTop ℕ) :=
      firstHitTime_eq_nat_iff.2 ⟨Or.inl htU, fun s hs ↦ by simp [hbeforeU s hs, hbeforeE s hs.le]⟩
    exact ⟨by simp [hunion], by rw [stoppedValue_of_eq hunion]; exact htU⟩
  · rintro ⟨hne, hmemU⟩
    lift firstHitTime (U ∪ E) ω to ℕ using hne with t ht
    rw [stoppedValue_of_eq ht.symm] at hmemU
    obtain ⟨_, hbefore⟩ := firstHitTime_eq_nat_iff.1 ht.symm
    have htU : firstHitTime U ω = (t : WithTop ℕ) :=
      firstHitTime_eq_nat_iff.2 ⟨hmemU, fun s hs hu ↦ hbefore s hs (Or.inl hu)⟩
    have htE : (t : WithTop ℕ) < firstHitTime E ω := lt_firstHitTime_iff.2 fun s hs he ↦
      hs.eq_or_lt.elim (fun | rfl => Set.disjoint_left.1 hUE hmemU he)
        (fun hslt ↦ hbefore s hslt (Or.inr he))
    rwa [htU]

private theorem hittingEvent_eq_iUnion (τ : (ℕ → X) → WithTop ℕ) (D : Set X) :
    {ω : ℕ → X | τ ω ≠ ⊤ ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω ∈ D} =
      ⋃ t : ℕ, {ω | τ ω = (t : WithTop ℕ) ∧ ω t ∈ D} := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  cases h : τ ω with
  | top => simp
  | coe t => rw [stoppedValue_of_eq h]; simp

/-- Pathwise occupation count `ρ_{<τ}(D)(ω) = ∑' t, I_{t < τ(ω) ∧ ω t ∈ D}` (`\label{occ_meas_rv}`).
-/
def occupationCount (τ : (ℕ → X) → WithTop ℕ) (D : Set X) (ω : ℕ → X) : ℝ≥0∞ :=
  ∑' t : ℕ, if (t : WithTop ℕ) < τ ω then D.indicator 1 (ω t) else 0
theorem occupationCount_def (τ : (ℕ → X) → WithTop ℕ) (D : Set X) (ω : ℕ → X) :
    occupationCount τ D ω =
      ∑' t : ℕ, if (t : WithTop ℕ) < τ ω then D.indicator 1 (ω t) else 0 := by rfl

@[simp, grind =] theorem occupationCount_apply_decidable (τ : (ℕ → X) → WithTop ℕ) (D : Set X)
    [DecidablePred (· ∈ D)] (ω : ℕ → X) :
    occupationCount τ D ω = ∑' t : ℕ, if (t : WithTop ℕ) < τ ω ∧ ω t ∈ D then 1 else 0 := by
  rw [occupationCount_def]; refine tsum_congr fun t ↦ ?_
  by_cases ht : (t : WithTop ℕ) < τ ω <;> by_cases hD : ω t ∈ D <;> simp [ht, hD]

end FirstHitTimeAndPathwise

private theorem measurableSet_lt_stoppingTime_inter_mem {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime (pathFiltration X) τ) (t : ℕ) (D : Set X) :
    MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω t ∈ D} :=
  ((pathFiltration X).le t _ (hτ.measurableSet_gt t)).inter
    ((DiscreteMeasurableSpace.forall_measurableSet D).preimage (measurable_pi_apply t))

private theorem measurableSet_eq_stoppingTime_inter_mem {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime (pathFiltration X) τ) (t : ℕ) (D : Set X) :
    MeasurableSet {ω : ℕ → X | τ ω = (t : WithTop ℕ) ∧ ω t ∈ D} :=
  ((pathFiltration X).le t _ (hτ.measurableSet_eq_of_countable t)).inter
    ((DiscreteMeasurableSpace.forall_measurableSet D).preimage (measurable_pi_apply t))

private theorem measurableSet_hittingEvent {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime (pathFiltration X) τ) (D : Set X) :
    MeasurableSet {ω : ℕ → X | τ ω ≠ ⊤ ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω ∈ D} := by
  rw [hittingEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun t ↦ measurableSet_eq_stoppingTime_inter_mem hτ t D

section CountableOccupationAndHitting

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]

/-- Expected occupation measure `γ_{<τ}^μ(D) = ∫⁻ ω, ρ_{<τ}(D)(ω) ∂ℙ^μ` (`\label{occ_meas_est}`). -/
def occupationMeasure (μ : Measure X) (P : X → PMF X)
    (τ : (ℕ → X) → WithTop ℕ) (D : Set X) : ℝ≥0∞ := ∫⁻ ω, occupationCount τ D ω ∂chainLaw μ P
theorem occupationMeasure_def (μ : Measure X) (P : X → PMF X)
    (τ : (ℕ → X) → WithTop ℕ) (D : Set X) :
    occupationMeasure μ P τ D = ∫⁻ ω, occupationCount τ D ω ∂chainLaw μ P := by rfl

/-- Time-series formula `γ_{<τ}^μ(D) = ∑' t, ℙ^μ[t < τ ∧ X_t ∈ D]` (`\label{occ_meas_est}`). -/
theorem occupationMeasure_eq_tsum (μ : Measure X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ) (D : Set X) :
    occupationMeasure μ P τ D =
      ∑' t : ℕ, chainLaw μ P {ω | (t : WithTop ℕ) < τ ω ∧ ω t ∈ D} := by
  let E : ℕ → Set (ℕ → X) := fun t ↦ {ω | (t : WithTop ℕ) < τ ω ∧ ω t ∈ D}
  have hE : ∀ t : ℕ, MeasurableSet (E t) := fun t ↦ measurableSet_lt_stoppingTime_inter_mem hτ t D
  have hterm : ∀ (t : ℕ) (ω : ℕ → X),
      (if (t : WithTop ℕ) < τ ω then D.indicator (1 : X → ℝ≥0∞) (ω t) else 0) =
        (E t).indicator 1 ω := fun t ω ↦ by
    by_cases ht : (t : WithTop ℕ) < τ ω <;> by_cases hD : ω t ∈ D <;>
      simp [E, ht, hD, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [occupationMeasure_def]; simp_rw [occupationCount_def, hterm]
  rw [lintegral_tsum fun t ↦ (measurable_one.indicator (hE t)).aemeasurable]
  exact tsum_congr fun t ↦ lintegral_indicator_one (hE t)

/-- Countably additive `Measure X` packaging of `occupationMeasure μ P τ` (`\label{occ_meas_est}`).
-/
def occupationMeasureAsMeasure (μ : Measure X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ) : Measure X :=
  Measure.ofMeasurable (fun D _ ↦ occupationMeasure μ P τ D)
    (by simp only [occupationMeasure_def, occupationCount_def, Set.indicator_empty, ite_self,
      tsum_zero, lintegral_zero])
    (by
      intro D _ hdisj; simp_rw [occupationMeasure_eq_tsum μ P hτ]
      have hstep : ∀ t : ℕ, chainLaw μ P {ω | (t : WithTop ℕ) < τ ω ∧ ω t ∈ ⋃ n, D n} =
          ∑' n : ℕ, chainLaw μ P {ω | (t : WithTop ℕ) < τ ω ∧ ω t ∈ D n} := fun t ↦ by
        rw [show {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω t ∈ ⋃ n, D n} =
          ⋃ n : ℕ, {ω | (t : WithTop ℕ) < τ ω ∧ ω t ∈ D n} by ext; simp]
        exact measure_iUnion
          (fun _ _ hmn ↦ Set.disjoint_left.2 fun _ hm hn ↦
            Set.disjoint_left.1 (hdisj hmn) hm.2 hn.2)
          (fun n ↦ measurableSet_lt_stoppingTime_inter_mem hτ t (D n))
      simp_rw [hstep]; exact tsum_comm)

@[simp, grind =] theorem occupationMeasureAsMeasure_apply (μ : Measure X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ) (D : Set X) :
    occupationMeasureAsMeasure μ P hτ D = occupationMeasure μ P τ D :=
  Measure.ofMeasurable_apply D (DiscreteMeasurableSpace.forall_measurableSet D)

/-- Hitting probability distribution `λ_τ^μ(D) = ℙ^μ[τ < ∞ ∧ X_τ ∈ D]` (`\label{hit_prob}`). -/
def hittingDist (μ : Measure X) (P : X → PMF X)
    (τ : (ℕ → X) → WithTop ℕ) (D : Set X) : ℝ≥0∞ :=
  chainLaw μ P {ω | τ ω ≠ ⊤ ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω ∈ D}
theorem hittingDist_def (μ : Measure X) (P : X → PMF X)
    (τ : (ℕ → X) → WithTop ℕ) (D : Set X) :
    hittingDist μ P τ D =
      chainLaw μ P {ω | τ ω ≠ ⊤ ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω ∈ D} := by rfl

/-- Time-slice decomposition `λ_τ^μ(D) = ∑' t, ℙ^μ[τ = t ∧ X_t ∈ D]` (`\label{hit_prob}`). -/
theorem hittingDist_eq_tsum (μ : Measure X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ) (D : Set X) :
    hittingDist μ P τ D = ∑' t : ℕ, chainLaw μ P {ω | τ ω = (t : WithTop ℕ) ∧ ω t ∈ D} := by
  rw [hittingDist_def, hittingEvent_eq_iUnion]
  exact measure_iUnion
    (fun _ _ hst ↦ Set.disjoint_left.2 fun _ hs ht ↦
      hst (WithTop.coe_injective (hs.1.symm.trans ht.1)))
    (fun t ↦ measurableSet_eq_stoppingTime_inter_mem hτ t D)

/-- Reach-avoid hitting probability identity `ℙ^μ[τ_U < τ_E] = λ_{τ_{U ∪ E}}^μ(U)`
(`\label{Sec.EvolutionEquation}`). -/
theorem chainLaw_firstHitTime_lt_eq_hittingDist (μ : Measure X) (P : X → PMF X)
    {U E : Set X} (hUE : Disjoint U E) :
    chainLaw μ P {ω | firstHitTime U ω < firstHitTime E ω} =
      hittingDist μ P (firstHitTime (U ∪ E)) U := by
  rw [hittingDist_def, reachAvoid_set_eq hUE]

theorem chainPointLaw_real_firstHitTime_lt_eq_hittingDist (P : X → PMF X) (i : X)
    {U E : Set X} (hUE : Disjoint U E) :
    (chainPointLaw P i).real {ω | firstHitTime U ω < firstHitTime E ω} =
      (hittingDist (Measure.dirac i) P (firstHitTime (U ∪ E)) U).toReal := by
  rw [measureReal_def, chainPointLaw_def, chainLaw_firstHitTime_lt_eq_hittingDist _ P hUE]

/-- Real occupation vector `γ_{<τ}^μ(j) = ∑' t, ℙ^μ[t < τ ∧ X_t = j]`
(`\label{Eq:IntegrationOccupation}`). -/
def occupationVec (μ : PMF X) (P : X → PMF X) (τ : (ℕ → X) → WithTop ℕ) (j : X) : ℝ :=
  ∑' t : ℕ, (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j}
theorem occupationVec_def (μ : PMF X) (P : X → PMF X) (τ : (ℕ → X) → WithTop ℕ) :
    occupationVec μ P τ =
      fun j ↦ ∑' t : ℕ, (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} := by
  rfl
@[simp, grind =] theorem occupationVec_apply (μ : PMF X) (P : X → PMF X)
    (τ : (ℕ → X) → WithTop ℕ) (j : X) :
    occupationVec μ P τ j =
      ∑' t : ℕ, (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} := by rfl
theorem occupationVec_nonneg (μ : PMF X) (P : X → PMF X) (τ : (ℕ → X) → WithTop ℕ) (j : X) :
    0 ≤ occupationVec μ P τ j := tsum_nonneg fun _ ↦ measureReal_nonneg

theorem summable_prob_lt_inter_eval {μ : PMF X} {P : X → PMF X} {τ : (ℕ → X) → WithTop ℕ}
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω})
    (j : X) :
    Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} :=
  hsum.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_mono fun _ h ↦ h.1)

/-- Almost-sure finiteness `∀ᵐ ω ∂ℙ^μ, τ ω ≠ ⊤` from `Summable (fun t ↦ ℙ^μ[t < τ])`. -/
theorem ae_ne_top_of_summable_prob_lt {μ : PMF X} {P : X → PMF X} {τ : (ℕ → X) → WithTop ℕ}
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω}) :
    ∀ᵐ ω ∂chainLaw μ.toMeasure P, τ ω ≠ ⊤ := by
  have hle : ∀ t : ℕ, (chainLaw μ.toMeasure P).real {ω | τ ω = ⊤} ≤
      (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω} :=
    fun _ ↦ measureReal_mono fun ω (hω : τ ω = ⊤) ↦ by simp [hω]
  have htend := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hsum.tendsto_atTop_zero (fun _ ↦ measureReal_nonneg) hle
  have h0 := (measureReal_eq_zero_iff (μ := chainLaw μ.toMeasure P)).1
    (tendsto_nhds_unique tendsto_const_nhds htend)
  exact ae_iff.2 (by simpa using h0)

/-- Real hitting distribution vector `λ_τ^μ(j) = (hittingDist μ.toMeasure P τ {j}).toReal`
(`\label{hitting_op}`). -/
def hittingVec (μ : PMF X) (P : X → PMF X) (τ : (ℕ → X) → WithTop ℕ) (j : X) : ℝ :=
  (hittingDist μ.toMeasure P τ {j}).toReal
theorem hittingVec_def (μ : PMF X) (P : X → PMF X) (τ : (ℕ → X) → WithTop ℕ) :
    hittingVec μ P τ = fun j ↦ (hittingDist μ.toMeasure P τ {j}).toReal := by rfl
@[simp, grind =] theorem hittingVec_apply (μ : PMF X) (P : X → PMF X)
    (τ : (ℕ → X) → WithTop ℕ) (j : X) :
    hittingVec μ P τ j = (chainLaw μ.toMeasure P).real
      {ω | τ ω ≠ ⊤ ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω = j} := by
  simp [hittingVec, hittingDist_def, measureReal_def]
theorem hittingVec_nonneg (μ : PMF X) (P : X → PMF X) (τ : (ℕ → X) → WithTop ℕ) (j : X) :
    0 ≤ hittingVec μ P τ j := ENNReal.toReal_nonneg

/-- The hitting distribution of `firstHitTime E` vanishes outside `E`. -/
theorem hittingVec_firstHitTime_eq_zero_of_notMem (μ : PMF X) (P : X → PMF X)
    {E : Set X} {j : X} (hj : j ∉ E) : hittingVec μ P (firstHitTime E) j = 0 := by
  rw [hittingVec_apply, show {ω : ℕ → X | firstHitTime E ω ≠ ⊤ ∧
    stoppedValue (fun t (w : ℕ → X) ↦ w t) (firstHitTime E) ω = j} = ∅ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hne hval ↦ hj (hval ▸ stoppedValue_firstHitTime_mem hne)]; simp

/-- The pre-stopping occupation measure of `firstHitTime E` vanishes on `E`. -/
theorem occupationVec_firstHitTime_eq_zero_of_mem (μ : PMF X) (P : X → PMF X)
    {E : Set X} {j : X} (hj : j ∈ E) : occupationVec μ P (firstHitTime E) j = 0 := by
  rw [occupationVec_apply]
  have hempty : ∀ t : ℕ, {ω : ℕ → X | (t : WithTop ℕ) < firstHitTime E ω ∧ ω t = j} = ∅ := by
    intro t; ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, lt_firstHitTime_iff]
    exact fun hall htj ↦ hall t le_rfl (htj.symm ▸ hj)
  simp_rw [hempty]; simp

/-- Direct Green representation `occupationVec (PMF.pure i.1) P (firstHitTime E) j.1 = G(i, j)`
(`\label{ev_eq_function}`). -/
theorem occupationVec_firstHitTime_eq_greenOp [DecidableEq X] (P : X → PMF X)
    (E : Set X) [Fintype ↥Eᶜ] (i j : ↥Eᶜ) :
    occupationVec (PMF.pure i.1) P (firstHitTime E) j.1 = greenOp P Eᶜ i j := by
  rw [occupationVec_apply, PMF.toMeasure_pure, chainLaw_dirac, greenOp_eq_tsum_chainPointLaw_real]
  refine tsum_congr fun t ↦ ?_
  congr 2; ext ω; simp only [lt_firstHitTime_iff, Set.mem_compl_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
  exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)

private theorem finite_horizon_evolution_step (μ : PMF X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ) (j : X) (N : ℕ) :
    (chainLaw μ.toMeasure P).real
        {ω | τ ω < (N : WithTop ℕ) ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω = j} +
      (chainLaw μ.toMeasure P).real {ω | (N : WithTop ℕ) ≤ τ ω ∧ ω N = j} =
      (μ j).toReal + ∑ t ∈ Finset.range N,
        ((chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = j} -
          (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j}) := by
  let ν := chainLaw μ.toMeasure P
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (chainLaw μ.toMeasure P))
  let u : ℕ → (ℕ → X) → X := fun t w ↦ w t
  let Φ : ℕ → ℝ := fun n ↦ ν.real {ω | τ ω < (n : WithTop ℕ) ∧ stoppedValue u τ ω = j} +
    ν.real {ω | (n : WithTop ℕ) ≤ τ ω ∧ ω n = j}
  have hΦ0 : Φ 0 = (μ j).toReal := by
    dsimp only [Φ, ν]
    rw [show {ω : ℕ → X | τ ω < ((0 : ℕ) : WithTop ℕ) ∧ stoppedValue u τ ω = j} = ∅ by ext; simp,
      show {ω : ℕ → X | ((0 : ℕ) : WithTop ℕ) ≤ τ ω ∧ ω 0 = j} = {ω | ω 0 = j} by ext; simp,
      measureReal_empty, zero_add, measureReal_def, chainLaw_eval_zero,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
  have hstep : ∀ t : ℕ, Φ (t + 1) - Φ t = ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = j} -
      ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} := fun t ↦ by
    have hlt_succ : {ω : ℕ → X | τ ω < ((t + 1 : ℕ) : WithTop ℕ) ∧ stoppedValue u τ ω = j} =
        {ω | τ ω < (t : WithTop ℕ) ∧ stoppedValue u τ ω = j} ∪
          {ω | τ ω = (t : WithTop ℕ) ∧ ω t = j} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
      by_cases htop : τ ω = ⊤
      · simp [htop]
      · lift τ ω to ℕ using htop with s hs
        rw [stoppedValue_of_eq hs.symm]
        simp only [u, Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_inj,
          Nat.lt_succ_iff_lt_or_eq, or_and_right]
        exact or_congr_right (and_congr_right fun hs' ↦ by subst hs'; rfl)
    have hdisj1 : Disjoint {ω : ℕ → X | τ ω < (t : WithTop ℕ) ∧ stoppedValue u τ ω = j}
        {ω : ℕ → X | τ ω = (t : WithTop ℕ) ∧ ω t = j} :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ (ne_of_lt h1.1) h2.1
    have hu1 : ν.real {ω | τ ω < ((t + 1 : ℕ) : WithTop ℕ) ∧ stoppedValue u τ ω = j} =
        ν.real {ω | τ ω < (t : WithTop ℕ) ∧ stoppedValue u τ ω = j} +
          ν.real {ω | τ ω = (t : WithTop ℕ) ∧ ω t = j} := by
      rw [hlt_succ, measureReal_union hdisj1 (measurableSet_eq_stoppingTime_inter_mem hτ t {j})]
    have hle_split : {ω : ℕ → X | (t : WithTop ℕ) ≤ τ ω ∧ ω t = j} =
        {ω | τ ω = (t : WithTop ℕ) ∧ ω t = j} ∪ {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, le_iff_eq_or_lt,
        eq_comm (a := (t : WithTop ℕ)), or_and_right]
    have hdisj2 : Disjoint {ω : ℕ → X | τ ω = (t : WithTop ℕ) ∧ ω t = j}
        {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω t = j} :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ (ne_of_lt h2.1) h1.1.symm
    have hu2 : ν.real {ω | (t : WithTop ℕ) ≤ τ ω ∧ ω t = j} =
        ν.real {ω | τ ω = (t : WithTop ℕ) ∧ ω t = j} +
          ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} := by
      rw [hle_split, measureReal_union hdisj2 (measurableSet_lt_stoppingTime_inter_mem hτ t {j})]
    have hle_succ : {ω : ℕ → X | ((t + 1 : ℕ) : WithTop ℕ) ≤ τ ω ∧ ω (t + 1) = j} =
        {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = j} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      by_cases htop : τ ω = ⊤
      · simp [htop]
      · lift τ ω to ℕ using htop with s
        simp only [Nat.cast_withTop, WithTop.coe_le_coe, WithTop.coe_lt_coe, Nat.succ_le_iff]
    dsimp only [Φ]; rw [hu1, hu2, hle_succ]; ring
  have htel := Finset.sum_range_sub Φ N; simp_rw [hstep] at htel; linarith

end CountableOccupationAndHitting

/-- Under taboo transience on `Eᶜ` over a finite state space, `ℙ^μ[t < firstHitTime E]` is summable
in `t` for every initial distribution `μ : PMF X`. -/
theorem summable_prob_lt_firstHitTime {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite X] (μ : PMF X) {P : X → PMF X} {E : Set X} (hT : IsTabooTransientOn P Eᶜ) :
    Summable fun t : ℕ ↦
      (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < firstHitTime E ω} := by
  cases nonempty_fintype X; classical
  have hm : ∀ t : ℕ, MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < firstHitTime E ω} :=
    fun t ↦ (pathFiltration X).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t)
  have hexp : ∀ t : ℕ, (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < firstHitTime E ω} =
      ∑ x : X, (μ x).toReal * (chainPointLaw P x).real {ω | ∀ s ≤ t, ω s ∈ Eᶜ} := fun t ↦ by
    rw [chainLaw_pmf_real_apply μ P (hm t)]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [show {ω : ℕ → X | (t : WithTop ℕ) < firstHitTime E ω} = {ω | ∀ s ≤ t, ω s ∈ Eᶜ} from
      Set.ext fun _ ↦ lt_firstHitTime_iff]
  simp_rw [hexp]; refine summable_sum fun x _ ↦ ?_
  by_cases hx : x ∈ Eᶜ
  · simp_rw [← sum_tabooMatrix_pow_row_eq_chainPointLaw_real P Eᶜ _ ⟨x, hx⟩]
    exact (summable_sum fun j _ ↦ hT.summable_tabooMatrix_pow_apply ⟨x, hx⟩ j).mul_left (μ x).toReal
  · have hzero : ∀ t : ℕ, (chainPointLaw P x).real {ω | ∀ s ≤ t, ω s ∈ Eᶜ} = 0 := fun t ↦ by
      have hsub : {ω : ℕ → X | ∀ s ≤ t, ω s ∈ Eᶜ} ⊆ {ω | ω 0 ≠ x} :=
        fun ω hω h0 ↦ hx (h0 ▸ hω 0 (Nat.zero_le t))
      have hnull : chainPointLaw P x {ω | ω 0 ≠ x} = 0 :=
        ae_iff.1 (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) x)
      exact measureReal_mono_null hsub (by rw [measureReal_def, hnull, ENNReal.toReal_zero])
    simp_rw [hzero, mul_zero]; exact summable_zero

section FinitePairing

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]

private theorem integrable_and_integral_ite_lt_eval (μ : PMF X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ) (t : ℕ) (g : X → ℝ) :
    Integrable (fun ω : ℕ → X ↦ if (t : WithTop ℕ) < τ ω then g (ω t) else 0)
        (chainLaw μ.toMeasure P) ∧
      (∫ ω, (if (t : WithTop ℕ) < τ ω then g (ω t) else 0) ∂chainLaw μ.toMeasure P) =
        ∑ j : X, (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} * g j := by
  let E : X → Set (ℕ → X) := fun j ↦ {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j}
  have hEm : ∀ j : X, MeasurableSet (E j) :=
    fun j ↦ measurableSet_lt_stoppingTime_inter_mem hτ t {j}
  have hfun : (fun ω : ℕ → X ↦ if (t : WithTop ℕ) < τ ω then g (ω t) else 0) =
      fun ω ↦ ∑ j : X, (E j).indicator (fun _ ↦ g j) ω := by
    ext ω; classical
    by_cases ht : (t : WithTop ℕ) < τ ω
    · simp [ht, Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
        show (E j).indicator (fun _ ↦ g j) ω = if ω t = j then g j else 0 by
          by_cases hj : ω t = j <;> simp [E, ht, hj]]
    · simp only [ht, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (by simp [E, ht]) _
  rw [hfun]
  refine ⟨integrable_finsetSum Finset.univ fun j _ ↦ (integrable_const (g j)).indicator (hEm j), ?_⟩
  rw [integral_finsetSum Finset.univ fun j _ ↦ (integrable_const (g j)).indicator (hEm j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_indicator_const (g j) (hEm j), smul_eq_mul]

/-- Occupation integration identity `⟨γ_{<τ}^μ, f⟩ = 𝔼^μ[∑' t, I_{t < τ} f(X_t)]`
(`\label{Eq:IntegrationOccupation}`). -/
theorem occupationVec_dotProduct {μ : PMF X} {P : X → PMF X} {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime (pathFiltration X) τ)
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω})
    (f : X → ℝ) :
    occupationVec μ P τ ⬝ᵥ f =
      ∫ ω, (∑' t : ℕ, if (t : WithTop ℕ) < τ ω then f (ω t) else 0) ∂chainLaw μ.toMeasure P := by
  let ν := chainLaw μ.toMeasure P
  have hF_int : ∀ t : ℕ, Integrable (fun ω ↦ if (t : WithTop ℕ) < τ ω then f (ω t) else 0) ν :=
    fun t ↦ (integrable_and_integral_ite_lt_eval μ P hτ t f).1
  have hF_norm : Summable fun t : ℕ ↦ ∫ ω, ‖if (t : WithTop ℕ) < τ ω then f (ω t) else 0‖ ∂ν := by
    have hnorm_eq : ∀ t : ℕ, (∫ ω, ‖if (t : WithTop ℕ) < τ ω then f (ω t) else 0‖ ∂ν) =
        ∑ j : X, ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} * ‖f j‖ := fun t ↦ by
      rw [show (fun ω : ℕ → X ↦ ‖if (t : WithTop ℕ) < τ ω then f (ω t) else 0‖) =
        fun ω ↦ if (t : WithTop ℕ) < τ ω then ‖f (ω t)‖ else 0 by
        ext ω; by_cases ht : (t : WithTop ℕ) < τ ω <;> simp [ht]]
      exact (integrable_and_integral_ite_lt_eval μ P hτ t (fun x ↦ ‖f x‖)).2
    simp_rw [hnorm_eq]
    exact summable_sum fun j _ ↦ (summable_prob_lt_inter_eval hsum j).mul_right ‖f j‖
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_norm]
  dsimp only [ν]
  simp_rw [fun t ↦ (integrable_and_integral_ite_lt_eval μ P hτ t f).2]
  rw [Summable.tsum_finsetSum (fun j _ ↦ (summable_prob_lt_inter_eval hsum j).mul_right (f j))]
  simp only [dotProduct, occupationVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_right.symm

/-- Hitting operator pairing identity `⟨λ_τ^μ, f⟩ = 𝔼^μ[f(X_τ) I_{τ < ∞}]` (`\label{hitting_op}`).
-/
theorem hittingVec_dotProduct {μ : PMF X} {P : X → PMF X} {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime (pathFiltration X) τ) (f : X → ℝ) :
    hittingVec μ P τ ⬝ᵥ f =
      ∫ ω, (if τ ω ≠ ⊤ then f (stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω) else 0)
        ∂chainLaw μ.toMeasure P := by
  let E : X → Set (ℕ → X) := fun j ↦ {ω | τ ω ≠ ⊤ ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω = j}
  have hEm : ∀ j : X, MeasurableSet (E j) := fun j ↦ measurableSet_hittingEvent hτ {j}
  have hfun : (fun ω : ℕ → X ↦
        if τ ω ≠ ⊤ then f (stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω) else 0) =
      fun ω ↦ ∑ j : X, (E j).indicator (fun _ ↦ f j) ω := by
    ext ω; classical
    by_cases ht : τ ω ≠ ⊤
    · simp [ht, Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
        show (E j).indicator (fun _ ↦ f j) ω =
            if stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω = j then f j else 0 by
          by_cases hj : stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω = j <;> simp [E, ht, hj]]
    · simp only [ht, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (by simp [E, ht]) _
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ (integrable_const (f j)).indicator (hEm j)]
  simp only [dotProduct, hittingVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_indicator_const (f j) (hEm j), smul_eq_mul]

/-- Reach-avoid probability via pairing `hittingVec` at `firstHitTime (U ∪ E)` with `U.indicator 1`.
-/
theorem hittingVec_firstHitTime_union_dotProduct_indicator (μ : PMF X) (P : X → PMF X)
    {U E : Set X} (hUE : Disjoint U E) :
    hittingVec μ P (firstHitTime (U ∪ E)) ⬝ᵥ U.indicator 1 =
      (chainLaw μ.toMeasure P).real {ω | firstHitTime U ω < firstHitTime E ω} := by
  rw [hittingVec_dotProduct (isStoppingTime_firstHitTime (U ∪ E))]
  let S : Set (ℕ → X) := {ω | firstHitTime (U ∪ E) ω ≠ ⊤ ∧
    stoppedValue (fun t (w : ℕ → X) ↦ w t) (firstHitTime (U ∪ E)) ω ∈ U}
  have hSm : MeasurableSet S := measurableSet_hittingEvent (isStoppingTime_firstHitTime (U ∪ E)) U
  have hind : (fun ω : ℕ → X ↦
        if firstHitTime (U ∪ E) ω ≠ ⊤ then
          U.indicator (1 : X → ℝ)
            (stoppedValue (fun t (w : ℕ → X) ↦ w t) (firstHitTime (U ∪ E)) ω)
        else 0) = S.indicator (1 : (ℕ → X) → ℝ) := by
    ext ω; split_ifs with hne
    · by_cases hU : stoppedValue (fun t (w : ℕ → X) ↦ w t) (firstHitTime (U ∪ E)) ω ∈ U
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (show ω ∈ S from ⟨hne, hU⟩)]; rfl
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h : ω ∈ S ↦ hU h.2)]
    · rw [Set.indicator_of_notMem (fun h : ω ∈ S ↦ hne h.1)]
  rw [hind, integral_indicator_one hSm, measureReal_def, ← hittingDist_def,
    ← chainLaw_firstHitTime_lt_eq_hittingDist _ P hUE, ← measureReal_def]

end FinitePairing

/-! ### Generator, evolution equation, and first-exit Green specialization -/

/-- Discrete-time Markov generator `L = P - I` (`\label{ev_eq}`). -/
def generatorMatrix {X : Type*} [DecidableEq X] (P : X → PMF X) : Matrix X X ℝ :=
  transitionMatrix P - 1
theorem generatorMatrix_def {X : Type*} [DecidableEq X] (P : X → PMF X) :
    generatorMatrix P = transitionMatrix P - 1 := by rfl
@[simp, grind =] theorem generatorMatrix_apply {X : Type*} [DecidableEq X]
    (P : X → PMF X) (i j : X) :
    generatorMatrix P i j = (P i j).toReal - if i = j then 1 else 0 := by
  simp [generatorMatrix_def, Matrix.one_apply]

@[simp, grind =] theorem generatorMatrix_mulVec_onesVec {X : Type*} [Fintype X] [DecidableEq X]
    (P : X → PMF X) : generatorMatrix P *ᵥ onesVec X = 0 := by
  rw [generatorMatrix_def, Matrix.sub_mulVec, transitionMatrix_mulVec_onesVec, Matrix.one_mulVec,
    sub_self]

section EvolutionEquation

section CountableEvolutionEquation

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]

private theorem summable_prob_lt_inter_eval_prod {μ : PMF X} {P : X → PMF X}
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ)
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω}) :
    Summable fun p : ℕ × X ↦
      (chainLaw μ.toMeasure P).real {ω | (p.1 : WithTop ℕ) < τ ω ∧ ω p.1 = p.2} := by
  let ν := chainLaw μ.toMeasure P
  have hrow : ∀ t : ℕ, HasSum (fun i : X ↦ ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i})
      (ν.real {ω | (t : WithTop ℕ) < τ ω}) := fun t ↦ by
    have hdisj : Pairwise (Disjoint on fun i : X ↦ {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω t = i}) :=
      fun a b hab ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)
    have hmeas : ∀ i : X, MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω t = i} :=
      fun i ↦ ((pathFiltration X).le t _ (hτ.measurableSet_gt t)).inter
        ((measurableSet_singleton i).preimage (measurable_pi_apply t))
    have hun : (⋃ i : X, {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω t = i}) =
        {ω | (t : WithTop ℕ) < τ ω} := by ext ω; simp
    have hsum_enn : ∑' i : X, ν {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i} =
        ν {ω | (t : WithTop ℕ) < τ ω} := by rw [← measure_iUnion hdisj hmeas, hun]
    have hne : ∑' i : X, ν {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i} ≠ ⊤ := by
      rw [hsum_enn]; exact measure_ne_top _ _
    have hs := ennreal_hasSum_toReal_tsum hne
    rwa [hsum_enn] at hs
  have htsum : (fun t : ℕ ↦ ∑' i : X, ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i}) =
      fun t : ℕ ↦ ν.real {ω | (t : WithTop ℕ) < τ ω} := funext fun t ↦ (hrow t).tsum_eq
  exact (summable_prod_of_nonneg fun _ ↦ measureReal_nonneg).2
    ⟨fun t ↦ (hrow t).summable, by rw [htsum]; exact hsum⟩

/-- Under `Summable (fun t ↦ ℙ^μ[t < τ])` on any countable state space, `occupationVec μ P τ`
is in `ℓ¹(X)`. -/
theorem summable_occupationVec_of_summable_prob_lt {μ : PMF X} {P : X → PMF X}
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ)
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω}) :
    Summable (occupationVec μ P τ) := by
  have hp : Summable fun p : X × ℕ ↦
      (chainLaw μ.toMeasure P).real {ω | (p.2 : WithTop ℕ) < τ ω ∧ ω p.2 = p.1} :=
    (summable_prob_lt_inter_eval_prod hτ hsum).prod_symm
  exact ((summable_prod_of_nonneg (f := fun p : X × ℕ ↦
    (chainLaw μ.toMeasure P).real {ω | (p.2 : WithTop ℕ) < τ ω ∧ ω p.2 = p.1})
    fun _ ↦ measureReal_nonneg).1 hp).2

/-- Componentwise **Markov Evolution Equation** on arbitrary countable state spaces
(`\label{ev_eq}`): for any `[Countable X]`, initial distribution `μ : PMF X`, and stopping time `τ`
with `Summable (fun t ↦ ℙ^μ[t < τ])`, `λ_τ^μ(j) = μ(j) + ∑' i, γ_{<τ}^μ(i) L(i, j)`. -/
theorem evolution_equation_countable [DecidableEq X] (μ : PMF X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ)
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω})
    (j : X) :
    hittingVec μ P τ j =
      (μ j).toReal + ∑' i : X, occupationVec μ P τ i * generatorMatrix P i j := by
  let ν := chainLaw μ.toMeasure P
  let u : ℕ → (ℕ → X) → X := fun t w ↦ w t
  let S : ℕ → Set (ℕ → X) := fun N ↦ {ω | τ ω < (N : WithTop ℕ) ∧ stoppedValue u τ ω = j}
  have hS_mono : Monotone S := fun _ _ hmn _ hω ↦
    ⟨lt_of_lt_of_le hω.1 (WithTop.coe_le_coe.2 hmn), hω.2⟩
  have hS_union : (⋃ N : ℕ, S N) = {ω | τ ω ≠ ⊤ ∧ stoppedValue u τ ω = j} := by
    ext ω; simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq]
    cases τ ω with
    | top => simp
    | coe t =>
      simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, true_and]
      exact ⟨fun ⟨_, _, hj⟩ ↦ hj, fun hj ↦ ⟨t + 1, WithTop.coe_lt_coe.2 (Nat.lt_succ_self t), hj⟩⟩
  have hlim_hit : Tendsto (fun N : ℕ ↦ ν.real (S N)) atTop (𝓝 (hittingVec μ P τ j)) := by
    have hm := tendsto_measure_iUnion_atTop (μ := ν) hS_mono
    rw [hS_union] at hm
    simpa [Function.comp_def, measureReal_def, hittingVec_apply, ν] using
      (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hm
  have hlim_rem : Tendsto
      (fun M : ℕ ↦ ν.real {ω | ((M + 1 : ℕ) : WithTop ℕ) ≤ τ ω ∧ ω (M + 1) = j}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum.tendsto_atTop_zero
      (fun _ ↦ measureReal_nonneg) fun M ↦ measureReal_mono fun _ hω ↦
        lt_of_lt_of_le (WithTop.coe_lt_coe.2 (Nat.lt_succ_self M)) hω.1
  have hLHS : Tendsto
      (fun M : ℕ ↦ ν.real (S (M + 1)) +
        ν.real {ω | ((M + 1 : ℕ) : WithTop ℕ) ≤ τ ω ∧ ω (M + 1) = j})
      atTop (𝓝 (hittingVec μ P τ j)) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).2 hlim_hit).add hlim_rem
  have hprod := summable_prob_lt_inter_eval_prod hτ hsum
  have hgen_le : ∀ i : X, ‖generatorMatrix P i j‖ ≤ 1 := fun i ↦ by
    rw [generatorMatrix_apply, Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ (P i j).toReal := ENNReal.toReal_nonneg
    have h1 : (P i j).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (P i) j)
    split_ifs <;> constructor <;> linarith
  have hprod_gen : Summable fun p : ℕ × X ↦
      ν.real {ω | (p.1 : WithTop ℕ) < τ ω ∧ ω p.1 = p.2} * generatorMatrix P p.2 j :=
    Summable.of_norm_bounded hprod fun p ↦ by
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right measureReal_nonneg (hgen_le p.2)
  have hmarkov_diff : ∀ t : ℕ,
      ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = j} -
        ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} =
      ∑' i : X, ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i} * generatorMatrix P i j := fun t ↦ by
    have hnext : ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = j} =
        ∑' i : X, ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i} * (P i j).toReal := by
      dsimp only [ν]
      have hm := chainLaw_real_inter_eval_succ_tsum μ.toMeasure P (hτ.measurableSet_gt t) j
      convert hm using 2
      · ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; rfl
      · ext i; simp only [transitionMatrix_apply]; rfl
    have hcur : ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} =
        ∑' i : X, ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i} *
          (if i = j then (1 : ℝ) else 0) := by
      symm; refine (tsum_eq_single j fun i hi ↦ by simp [hi]).trans (by simp)
    have hst : Summable fun i : X ↦
        ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i} * (P i j).toReal :=
      (hprod.prod_factor t).of_nonneg_of_le
        (fun _ ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg) fun i ↦
        mul_le_of_le_one_right measureReal_nonneg (by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (P i) j))
    have hsc : Summable fun i : X ↦
        ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i} * (if i = j then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {j}) fun i hi ↦ by
        simp [Finset.mem_singleton.not.1 hi]
    rw [hnext, hcur, ← hst.tsum_sub hsc]
    exact tsum_congr fun i ↦ by rw [← mul_sub, generatorMatrix_apply]
  have hRHS_N : Tendsto
      (fun N : ℕ ↦ (μ j).toReal + ∑ t ∈ Finset.range N,
        (ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = j} -
          ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j}))
      atTop (𝓝 ((μ j).toReal + ∑' i : X, occupationVec μ P τ i * generatorMatrix P i j)) := by
    simp_rw [hmarkov_diff]
    have hcomm : (∑' t : ℕ, ∑' i : X,
        ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = i} * generatorMatrix P i j) =
        ∑' i : X, occupationVec μ P τ i * generatorMatrix P i j := by
      rw [← hprod_gen.tsum_comm]
      exact tsum_congr fun i ↦ by dsimp only [ν]; simp_rw [occupationVec_apply, tsum_mul_right]
    rw [← hcomm]
    exact tendsto_const_nhds.add hprod_gen.prod.hasSum.tendsto_sum_nat
  have heq : (fun M : ℕ ↦ ν.real (S (M + 1)) +
        ν.real {ω | ((M + 1 : ℕ) : WithTop ℕ) ≤ τ ω ∧ ω (M + 1) = j}) =
      fun M : ℕ ↦ (μ j).toReal + ∑ t ∈ Finset.range (M + 1),
        (ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = j} -
          ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j}) :=
    funext fun M ↦ finite_horizon_evolution_step μ P hτ j (M + 1)
  rw [heq] at hLHS
  exact tendsto_nhds_unique hLHS ((tendsto_add_atTop_iff_nat 1).2 hRHS_N)

/-- Functional / pairing form of the **Markov Evolution Equation** on arbitrary countable state
spaces for bounded `f` (`\label{ev_eq_function}`):
`∑' j, λ_τ^μ(j) f(j) = ∑' j, μ(j) f(j) + ∑' i, γ_{<τ}^μ(i) (∑' j, L(i, j) f(j))`. -/
theorem evolution_equation_tsum_pairing [DecidableEq X] (μ : PMF X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ)
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω})
    {f : X → ℝ} (hf : ∃ C : ℝ, ∀ x : X, |f x| ≤ C) :
    ∑' j : X, hittingVec μ P τ j * f j =
      (∑' j : X, (μ j).toReal * f j) +
        ∑' i : X, occupationVec μ P τ i * ∑' j : X, generatorMatrix P i j * f j := by
  obtain ⟨C₀, hC₀⟩ := hf
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ x : X, |f x| ≤ C := fun x ↦ (hC₀ x).trans (le_max_left C₀ 0)
  have hμ_enn : ∑' j : X, μ j ≠ ⊤ := by rw [μ.tsum_coe]; exact ENNReal.one_ne_top
  have hμf_sum : Summable fun j : X ↦ (μ j).toReal * f j :=
    Summable.of_norm_bounded ((ennreal_hasSum_toReal_tsum hμ_enn).summable.mul_right C) fun j ↦ by
      rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC j) ENNReal.toReal_nonneg
  have hocc_sum := summable_occupationVec_of_summable_prob_lt hτ hsum
  have hrow_dom : ∀ i : X, HasSum
      (fun j : X ↦ occupationVec μ P τ i * ((P i j).toReal + if i = j then 1 else 0) * C)
      (occupationVec μ P τ i * 2 * C) := fun i ↦ by
    have hP_has : HasSum (fun j : X ↦ (P i j).toReal) 1 := by
      have h1 : ∑' j : X, P i j = 1 := (P i).tsum_coe
      have hh := ennreal_hasSum_toReal_tsum (by rw [h1]; exact ENNReal.one_ne_top)
      rwa [h1, ENNReal.toReal_one] at hh
    have hite_has : HasSum (fun j : X ↦ if i = j then (1 : ℝ) else 0) 1 := by
      convert hasSum_ite_eq i (1 : ℝ) using 1; ext j; exact if_congr eq_comm rfl rfl
    have hadd := hP_has.add hite_has
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hadd
    simpa only [mul_assoc] using (hadd.mul_left (occupationVec μ P τ i)).mul_right C
  have hprod_dom : Summable fun p : X × X ↦
      occupationVec μ P τ p.1 * ((P p.1 p.2).toReal + if p.1 = p.2 then 1 else 0) * C :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (mul_nonneg (occupationVec_nonneg μ P τ p.1)
      (add_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))) hC0).2
      ⟨fun i ↦ (hrow_dom i).summable, by
        simpa only [funext fun i ↦ (hrow_dom i).tsum_eq] using (hocc_sum.mul_right 2).mul_right C⟩
  have hprod : Summable fun p : X × X ↦
      occupationVec μ P τ p.1 * (generatorMatrix P p.1 p.2 * f p.2) :=
    Summable.of_norm_bounded hprod_dom fun p ↦ by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (occupationVec_nonneg μ P τ p.1),
        Real.norm_eq_abs, Real.norm_eq_abs, generatorMatrix_apply, ← mul_assoc]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        (le_of_eq (abs_of_nonneg ENNReal.toReal_nonneg))
        (le_of_eq (abs_of_nonneg (by split_ifs <;> norm_num))))) (occupationVec_nonneg μ P τ p.1))
        (hC p.2) (abs_nonneg _)
        (mul_nonneg (occupationVec_nonneg μ P τ p.1)
          (add_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)))
  have hexp : (fun j : X ↦ hittingVec μ P τ j * f j) = fun j : X ↦
      (μ j).toReal * f j + ∑' i : X, occupationVec μ P τ i * (generatorMatrix P i j * f j) := by
    ext j; rw [evolution_equation_countable μ P hτ hsum j, add_mul]; congr 1
    rw [← tsum_mul_right]; exact tsum_congr fun i ↦ mul_assoc _ _ _
  have hcol : Summable fun j : X ↦
      ∑' i : X, occupationVec μ P τ i * (generatorMatrix P i j * f j) :=
    hprod.prod_symm.prod
  rw [hexp, hμf_sum.tsum_add hcol]; congr 1
  have hcomm := hprod.tsum_comm' (hprod.prod_factor) (hprod.prod_symm.prod_factor)
  rw [hcomm]; exact tsum_congr fun i ↦ by dsimp only; exact tsum_mul_left

end CountableEvolutionEquation

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X] [DecidableEq X]

/-- Vector / distribution form of the **Markov Evolution Equation** (`\label{ev_eq}`):
for any initial distribution `μ : PMF X` and stopping time `τ` with
`Summable (fun t ↦ ℙ^μ[t < τ])`, `λ_τ^μ = μ + γ_{<τ}^μ ᵥ* L`. -/
theorem evolution_equation_vec (μ : PMF X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ)
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω}) :
    hittingVec μ P τ = (fun j ↦ (μ j).toReal) + occupationVec μ P τ ᵥ* generatorMatrix P := by
  ext j
  rw [Pi.add_apply, evolution_equation_countable μ P hτ hsum j]
  simp [Matrix.vecMul, dotProduct, tsum_fintype]

/-- Functional / pairing form of the **Markov Evolution Equation** (`\label{ev_eq_function}`):
`⟨λ_τ^μ, f⟩ = ⟨μ, f⟩ + ⟨γ_{<τ}^μ, L *ᵥ f⟩`. -/
theorem evolution_equation_dotProduct (μ : PMF X) (P : X → PMF X)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (pathFiltration X) τ)
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω})
    (f : X → ℝ) :
    hittingVec μ P τ ⬝ᵥ f =
      (fun j ↦ (μ j).toReal) ⬝ᵥ f + occupationVec μ P τ ⬝ᵥ (generatorMatrix P *ᵥ f) := by
  rw [evolution_equation_vec μ P hτ hsum, add_dotProduct, Matrix.dotProduct_mulVec]

end EvolutionEquation

end Papers.arxiv_2109_03307

end

end
