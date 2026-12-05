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

public import Papers.arxiv_2109_03307.MarkovEvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Countable-State Markov Kernels, Green Operators, and Path Shifts

This module extends Sections III and IV of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), to arbitrary countable state spaces
(`[Countable X]`) in Lean under standard Lean axioms: finite-state first-exit Green
representations, multi-step path shifts and the deterministic Markov property, countable taboo
transition kernels `tabooKernelPow`, summability and Green kernels `greenKernel` under
`IsTabooTransientOn` (with left and right generator identities `G = I + Q G = I + G Q`), and
countable occupation/hitting/reach-avoid series identities.

## Main declarations

* `Papers.arxiv_2109_03307.occupationVec_firstHitTime_eq_vecMul_greenOp`,
  `Papers.arxiv_2109_03307.occupationVec_firstHitTime_dotProduct_of_eq_zero_on`
* `Papers.arxiv_2109_03307.transitionKernelPow`, `Papers.arxiv_2109_03307.tabooKernelPow`,
  `Papers.arxiv_2109_03307.greenKernel`,
  `Papers.arxiv_2109_03307.IsTabooTransientOn.summable_tabooKernelPow`,
  `Papers.arxiv_2109_03307.greenKernel_eq_one_add_tsum_left`,
  `Papers.arxiv_2109_03307.greenKernel_eq_one_add_tsum_right`
* `Papers.arxiv_2109_03307.occupationVec_firstHitTime_eq_greenKernel`,
  `Papers.arxiv_2109_03307.occupationVec_firstHitTime_apply_tsum`,
  `Papers.arxiv_2109_03307.occupationVec_tsum_pairing`,
  `Papers.arxiv_2109_03307.hittingVec_tsum_pairing`,
  `Papers.arxiv_2109_03307.hittingVec_firstHitTime_union_tsum_indicator`,
  `Papers.arxiv_2109_03307.reachAvoid_eq_tsum_greenKernel`,
  `Papers.arxiv_2109_03307.reachAvoid_eq_add_tsum_taboo`

## Source correspondence

* `\label{EntriesOfTransitionMtx}` — `transitionKernelPow`,
  `transitionKernelPow_eq_transitionMatrix_pow`.
* `\label{Green_op}`, `\label{Green_fc}` — `tabooKernelPow`, `greenKernel`,
  `greenKernel_eq_greenOp`.
* `\label{Eq.RelationGreenGenerator}` — `IsTabooTransientOn.summable_tabooKernelPow`,
  `greenKernel_eq_one_add_tsum_left`, `greenKernel_eq_one_add_tsum_right`.
* `\label{Eq:IntegrationOccupation}`, `\label{hitting_op}`, `\label{ev_eq_function}` —
  `occupationVec_firstHitTime_eq_vecMul_greenOp`,
  `occupationVec_firstHitTime_dotProduct_of_eq_zero_on`,
  `occupationVec_firstHitTime_eq_greenKernel`, `occupationVec_firstHitTime_apply_tsum`,
  `occupationVec_tsum_pairing`, `hittingVec_tsum_pairing`,
  `hittingVec_firstHitTime_union_tsum_indicator`, `reachAvoid_eq_tsum_greenKernel`,
  `reachAvoid_eq_add_tsum_taboo`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

private theorem sum_eq_sum_subtype_of_eq_zero {α : Type*} [Fintype α] (S : Set α) [Fintype S]
    (g : α → ℝ) (hg : ∀ x ∉ S, g x = 0) : ∑ x : α, g x = ∑ s : S, g s.1 := by
  classical
  rw [← Finset.sum_subset (Finset.filter_subset (· ∈ S) Finset.univ)
    (fun x _ hx ↦ hg x (by simpa using hx))]
  exact (Finset.sum_bij (fun (s : S) _ ↦ s.1)
    (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

private theorem ennreal_hasSum_toReal {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

section FirstExitGreenViaEvolution

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [DecidableEq X]

/-- Evolution-equation derivation of the pre-exit occupation vector for any initial law `μ`:
`γ_{<τ_E}^μ|_{Eᶜ} = μ|_{Eᶜ} ᵥ* G` (`\label{ev_eq_function}`). -/
theorem occupationVec_firstHitTime_eq_vecMul_greenOp [Finite X] (μ : PMF X) {P : X → PMF X}
    {E : Set X} [Fintype ↥Eᶜ] (hT : IsTabooTransientOn P Eᶜ) :
    (fun j : ↥Eᶜ ↦ occupationVec μ P (firstHitTime E) j.1) =
      (fun i : ↥Eᶜ ↦ (μ i.1).toReal) ᵥ* greenOp P Eᶜ := by
  cases nonempty_fintype X
  let γH : ↥Eᶜ → ℝ := fun j ↦ occupationVec μ P (firstHitTime E) j.1
  let μH : ↥Eᶜ → ℝ := fun i ↦ (μ i.1).toReal
  have hlap : γH ᵥ* (1 - tabooMatrix P Eᶜ) = μH := by
    ext j
    have hev := congrFun (evolution_equation_vec μ P (isStoppingTime_firstHitTime E)
      (summable_prob_lt_firstHitTime μ hT)) j.1
    rw [hittingVec_firstHitTime_eq_zero_of_notMem μ P j.2, Pi.add_apply] at hev
    have hsplit : (occupationVec μ P (firstHitTime E) ᵥ* generatorMatrix P) j.1 =
        (γH ᵥ* (tabooMatrix P Eᶜ - 1)) j := by
      simp only [Matrix.vecMul, dotProduct]
      rw [sum_eq_sum_subtype_of_eq_zero Eᶜ
        (fun x ↦ occupationVec μ P (firstHitTime E) x * generatorMatrix P x j.1)
        (fun x hx ↦ by
          rw [occupationVec_firstHitTime_eq_zero_of_mem μ P (Set.notMem_compl_iff.1 hx),
            zero_mul])]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [γH, generatorMatrix_apply, Matrix.one_apply, Subtype.ext_iff]
    rw [hsplit] at hev
    have hneg : (γH ᵥ* (1 - tabooMatrix P Eᶜ)) j = -((γH ᵥ* (tabooMatrix P Eᶜ - 1)) j) := by
      rw [show (1 - tabooMatrix P Eᶜ : Matrix ↥Eᶜ ↥Eᶜ ℝ) = -(tabooMatrix P Eᶜ - 1) by ext; simp,
        Matrix.vecMul_neg, Pi.neg_apply]
    dsimp only [μH]; linarith
  calc
    γH = γH ᵥ* (1 : Matrix ↥Eᶜ ↥Eᶜ ℝ) := (Matrix.vecMul_one γH).symm
    _ = γH ᵥ* ((1 - tabooMatrix P Eᶜ) * greenOp P Eᶜ) := by
          rw [one_sub_tabooMatrix_mul_greenOp hT]
    _ = (γH ᵥ* (1 - tabooMatrix P Eᶜ)) ᵥ* greenOp P Eᶜ := (Matrix.vecMul_vecMul _ _ _).symm
    _ = μH ᵥ* greenOp P Eᶜ := by rw [hlap]

/-- Pairing identity `⟨γ_{<τ_E}^μ, f⟩ = ⟨μ|_{Eᶜ}, G *ᵥ f|_{Eᶜ}⟩` for any `f : X → ℝ` vanishing on
`E` (`\label{ev_eq_function}`). -/
theorem occupationVec_firstHitTime_dotProduct_of_eq_zero_on [Fintype X] (μ : PMF X) {P : X → PMF X}
    {E : Set X} [Fintype ↥Eᶜ] (hT : IsTabooTransientOn P Eᶜ)
    {f : X → ℝ} (hf : ∀ e ∈ E, f e = 0) :
    occupationVec μ P (firstHitTime E) ⬝ᵥ f =
      (fun i : ↥Eᶜ ↦ (μ i.1).toReal) ⬝ᵥ (greenOp P Eᶜ *ᵥ fun j : ↥Eᶜ ↦ f j.1) := by
  have hrestrict : occupationVec μ P (firstHitTime E) ⬝ᵥ f =
      (fun j : ↥Eᶜ ↦ occupationVec μ P (firstHitTime E) j.1) ⬝ᵥ (fun j : ↥Eᶜ ↦ f j.1) := by
    simp only [dotProduct]
    exact sum_eq_sum_subtype_of_eq_zero Eᶜ (fun x ↦ occupationVec μ P (firstHitTime E) x * f x)
      (fun x hx ↦ by rw [hf x (Set.notMem_compl_iff.1 hx), mul_zero])
  rw [hrestrict, occupationVec_firstHitTime_eq_vecMul_greenOp μ hT, Matrix.dotProduct_mulVec]

end FirstExitGreenViaEvolution

section PathShiftDef

/-- Time-shift operator `(pathShift t ω)(k) = ω (k + t)` on infinite paths `ℕ → X`. -/
def pathShift {X : Type*} (t : ℕ) (ω : ℕ → X) : ℕ → X := fun k ↦ ω (k + t)
theorem pathShift_def {X : Type*} (t : ℕ) (ω : ℕ → X) :
    pathShift t ω = fun k ↦ ω (k + t) := by rfl
@[simp, grind =] theorem pathShift_apply {X : Type*} (t : ℕ) (ω : ℕ → X) (k : ℕ) :
    pathShift t ω k = ω (k + t) := by rfl

private lemma measurable_pathShift {X : Type*} [MeasurableSpace X] (t : ℕ) :
    Measurable (pathShift (X := X) t) :=
  measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + t)

private lemma pathShift_succ {X : Type*} (s : ℕ) (ω : ℕ → X) :
    pathShift (s + 1) ω = pathShift s (pathShift 1 ω) := by
  ext k; simp [pathShift, add_assoc]

private def consPath {X : Type*} (x : X) (w : ℕ → X) : ℕ → X
  | 0 => x
  | k + 1 => w k

private lemma measurable_consPath {X : Type*} [MeasurableSpace X] (x : X) :
    Measurable (consPath x) :=
  measurable_pi_iff.2 fun k ↦ by cases k <;> [exact measurable_const; exact measurable_pi_apply _]

private def firstReturnPowSet {X : Type*} (H : Set X) (F : ℕ → Set (ℕ → X)) :
    ℕ → Set (ℕ → X)
  | 0 => {ω | ω 0 ∈ H}
  | n + 1 => ⋃ k : ℕ, F k ∩ {ω | pathShift (k + 1) ω ∈ firstReturnPowSet H F n}

end PathShiftDef

section CountableShiftsAndKernels

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]

omit [DiscreteMeasurableSpace X] [Countable X] in
private lemma exists_prefix_pathFiltration {t : ℕ} {A : Set (ℕ → X)}
    (hA : MeasurableSet[pathFiltration X t] A) :
    ∃ S : Set (Fin (t + 1) → X), MeasurableSet S ∧
      (fun ω (k : Fin (t + 1)) ↦ ω k.1) ⁻¹' S = A := by
  rw [pathFiltration_def, Filtration.piLE_eq_comap_frestrictLe] at hA
  rcases hA with ⟨S₀, hS₀, rfl⟩
  let φ : (Fin (t + 1) → X) → (∀ j : ↥(Finset.Iic t), X) :=
    fun w j ↦ w ⟨j.1, Nat.lt_succ_iff.2 (Finset.mem_Iic.1 j.2)⟩
  exact ⟨φ ⁻¹' S₀, hS₀.preimage (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _), rfl⟩

omit [DiscreteMeasurableSpace X] [Countable X] in
private lemma measurableSet_pathFiltration_of_prefix {t : ℕ} {S : Set (Fin (t + 1) → X)}
    (hS : MeasurableSet S) :
    MeasurableSet[pathFiltration X t] ((fun (ω : ℕ → X) (k : Fin (t + 1)) ↦ ω k.1) ⁻¹' S) := by
  have hm : @Measurable (ℕ → X) (Fin (t + 1) → X) (pathFiltration X t) MeasurableSpace.pi
      (fun ω k ↦ ω k.1) :=
    (@measurable_pi_iff (ℕ → X) (Fin (t + 1)) (fun _ ↦ X) (pathFiltration X t)
      (fun _ ↦ inferInstance) _).2 fun k ↦
      (adapted_coord X k.1).mono ((pathFiltration X).mono (Nat.lt_succ_iff.1 k.2)) le_rfl
  exact hm hS

/-- One-step Markov shift invariance: pushing `chainPointLaw P i` forward by `ω ↦ (ω (t + 1))`
gives `chainLaw (P i).toMeasure P`. -/
theorem chainPointLaw_map_shift_one_eq_chainLaw (P : X → PMF X) (i : X) :
    (chainPointLaw P i).map (pathShift 1) = chainLaw (P i).toMeasure P := by
  classical
  have hm : Measurable (pathShift (X := X) 1) := measurable_pathShift 1
  have hlaw : HasLaw (pathShift 1) (chainLaw (P i).toMeasure P) (chainPointLaw P i) := by
    rw [chainLaw_def, TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (P i).toMeasure (Kernel.ofPMF P) (fun t ↦ ((measurable_pi_apply (t + 1)).comp
        measurable_id).aemeasurable)]
    intro n w
    have hpre : (fun ω (k : Fin (n + 1)) ↦ pathShift 1 ω k.1) ⁻¹' {w} =
        ⋃ x₀ : X, (fun ω (k : Fin (n + 2)) ↦ ω k.1) ⁻¹'
          {Fin.cons (α := fun _ ↦ X) x₀ w} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, funext_iff,
        pathShift_apply]
      refine ⟨fun h ↦ ⟨ω 0, fun k ↦ Fin.cases rfl (fun j ↦ by simp [h j]) k⟩, ?_⟩
      rintro ⟨x₀, hx⟩ k
      simpa using hx k.succ
    have hdisj : Pairwise (Disjoint on fun x₀ : X ↦
        (fun (ω : ℕ → X) (k : Fin (n + 2)) ↦ ω k.1) ⁻¹' {Fin.cons (α := fun _ ↦ X) x₀ w}) := by
      intro x₁ x₂ hne; refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne ?_
      have e1 := congrFun h₁ 0; have e2 := congrFun h₂ 0
      exact e1.symm.trans e2
    have hmeas : ∀ x₀ : X, MeasurableSet
        ((fun (ω : ℕ → X) (k : Fin (n + 2)) ↦ ω k.1) ⁻¹'
          {Fin.cons (α := fun _ ↦ X) x₀ w}) := fun x₀ ↦
      (measurableSet_singleton _).preimage (measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.1)
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_apply (measurable_pi_iff.2 fun k ↦ (measurable_pi_apply (k.1 + 1)))
        (measurableSet_singleton w), hpre, measure_iUnion hdisj hmeas]
    have hterm : ∀ x₀ : X, chainPointLaw P i ((fun (ω : ℕ → X) (k : Fin (n + 2)) ↦ ω k.1) ⁻¹'
        {Fin.cons (α := fun _ ↦ X) x₀ w}) = (if x₀ = i then 1 else 0) * (P x₀ (w 0) *
        ∏ k : Fin n, (Kernel.ofPMF P) (w k.castSucc) {w k.succ}) := fun x₀ ↦ by
      rw [← Measure.map_apply (measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.1)
        (measurableSet_singleton _), chainPointLaw_def, chainLaw_def,
        TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
        Fin.prod_univ_succ, Fin.cons_zero]
      have hdir : (Measure.dirac i) {x₀} = if x₀ = i then 1 else 0 := by
        rw [Measure.dirac_apply' i (measurableSet_singleton x₀), Set.indicator_apply]
        by_cases h : x₀ = i
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hdir]; congr 1
      simp only [Fin.cons_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        Kernel.ofPMF_apply_singleton]; rfl
    simp_rw [hterm]
    rw [tsum_eq_single i (fun x₀ hx₀ ↦ by simp [hx₀])]
    simp [PMF.toMeasure_apply_singleton]
  exact hlaw.map_eq

theorem chainPointLaw_shift_apply (P : X → PMF X) (i : X)
    {s : Set (ℕ → X)} (hs : MeasurableSet s) :
    chainPointLaw P i {ω | pathShift 1 ω ∈ s} = ∑' m : X, P i m * chainPointLaw P m s := by
  have hm : Measurable (pathShift (X := X) 1) := measurable_pathShift 1
  rw [show {ω : ℕ → X | pathShift 1 ω ∈ s} = pathShift 1 ⁻¹' s from rfl,
    ← Measure.map_apply hm hs, chainPointLaw_map_shift_one_eq_chainLaw,
    chainLaw_apply_eq_tsum _ _ hs]
  exact tsum_congr fun m ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m)]

theorem chainPointLaw_real_shift_apply (P : X → PMF X) (i : X)
    {s : Set (ℕ → X)} (hs : MeasurableSet s) :
    (chainPointLaw P i).real {ω | pathShift 1 ω ∈ s} =
      ∑' m : X, (P i m).toReal * (chainPointLaw P m).real s := by
  have hne : ∑' m : X, P i m * chainPointLaw P m s ≠ ⊤ := by
    rw [← chainPointLaw_shift_apply P i hs]; exact measure_ne_top _ _
  have hhas := ennreal_hasSum_toReal hne
  rw [measureReal_def, chainPointLaw_shift_apply P i hs, ← hhas.tsum_eq]
  exact tsum_congr fun m ↦ by rw [ENNReal.toReal_mul, measureReal_def]

/-- Deterministic-time `s`-step Markov property for `chainPointLaw`: if `A` is `ℱ_s`-measurable
and forces `ω s = y`, then `A` and `pathShift s ⁻¹' B` are conditionally independent given `y`. -/
theorem chainPointLaw_inter_shift_pow (P : X → PMF X) {s : ℕ} (x y : X)
    {A B : Set (ℕ → X)} (hA : MeasurableSet[pathFiltration X s] A)
    (hAy : A ⊆ {ω | ω s = y}) (hB : MeasurableSet B) :
    chainPointLaw P x (A ∩ {ω | pathShift s ω ∈ B}) =
      chainPointLaw P x A * chainPointLaw P y B := by
  induction s generalizing x A with
  | zero =>
    have hae : ∀ᵐ ω ∂chainPointLaw P x, ω 0 = x := by
      rw [chainPointLaw_def, chainLaw_def]
      exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) x
    obtain ⟨S, _, rfl⟩ := exists_prefix_pathFiltration hA
    let p₀ : Fin 1 → X := fun _ ↦ x
    have hp₀_eq : ∀ {ω : ℕ → X}, ω 0 = x → (fun k : Fin 1 ↦ ω k.1) = p₀ := fun hω ↦
      funext fun k ↦ by rw [Fin.fin_one_eq_zero k]; exact hω
    by_cases hxy : x = y
    · subst hxy
      by_cases hp : p₀ ∈ S
      · have hnull : chainPointLaw P x ((fun (ω : ℕ → X) (k : Fin 1) ↦ ω k.1) ⁻¹' S)ᶜ = 0 := by
          refine measure_mono_null ?_ (ae_iff.1 hae)
          intro ω hω h0
          simp only [Set.mem_compl_iff, Set.mem_preimage] at hω
          rw [hp₀_eq h0] at hω
          exact hω hp
        have hA1 : chainPointLaw P x ((fun (ω : ℕ → X) (k : Fin 1) ↦ ω k.1) ⁻¹' S) = 1 := by
          have hc := measure_add_measure_compl ((pathFiltration X).le 0 _ hA)
            (μ := chainPointLaw P x)
          rw [hnull, add_zero, measure_univ] at hc; exact hc
        have hAB : chainPointLaw P x (((fun (ω : ℕ → X) (k : Fin 1) ↦ ω k.1) ⁻¹' S) ∩
            {ω | pathShift 0 ω ∈ B}) = chainPointLaw P x B := by
          refine measure_congr (hae.mono fun ω h0 ↦ ?_)
          have hps : pathShift 0 ω = ω := funext fun t ↦ by simp [pathShift_apply]
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hps]
          rw [hp₀_eq h0]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp, h⟩⟩
        rw [hAB, hA1, one_mul]
      · have hA0 : chainPointLaw P x ((fun (ω : ℕ → X) (k : Fin 1) ↦ ω k.1) ⁻¹' S) = 0 := by
          refine measure_mono_null ?_ (ae_iff.1 hae)
          intro ω hω h0; simp only [Set.mem_preimage] at hω
          rw [hp₀_eq h0] at hω; exact hp hω
        rw [measure_mono_null Set.inter_subset_left hA0, hA0, zero_mul]
    · have hA0 : chainPointLaw P x ((fun (ω : ℕ → X) (k : Fin 1) ↦ ω k.1) ⁻¹' S) = 0 := by
        refine measure_mono_null ?_ (ae_iff.1 hae)
        intro ω hω h0; exact hxy (h0.symm.trans (hAy hω))
      rw [measure_mono_null Set.inter_subset_left hA0, hA0, zero_mul]
  | succ s ih =>
    obtain ⟨S, hS, rfl⟩ := exists_prefix_pathFiltration hA
    let A' : Set (ℕ → X) := (fun (w : ℕ → X) (k : Fin (s + 1)) ↦ w k.1) ⁻¹'
      ((Fin.cons (α := fun _ ↦ X) x) ⁻¹' S)
    have hA'_meas : MeasurableSet[pathFiltration X s] A' :=
      measurableSet_pathFiltration_of_prefix
        (hS.preimage (measurable_pi_iff.2 fun k ↦ by
          refine Fin.cases (by simp)
            (fun j ↦ by simpa using measurable_pi_apply j) k))
    have hA'y : A' ⊆ {w | w s = y} := fun w hw ↦ by
      have hw' : consPath x w ∈ (fun (ω : ℕ → X) (k : Fin (s + 2)) ↦ ω k.1) ⁻¹' S := by
        simp only [A', Set.mem_preimage] at hw
        have hfc : (fun (k : Fin (s + 2)) ↦ consPath x w k.1) =
            Fin.cons (α := fun _ ↦ X) x (fun (k : Fin (s + 1)) ↦ w k.1) := by
          ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
        simp only [Set.mem_preimage, hfc]; exact hw
      simpa [consPath] using hAy hw'
    have hae : ∀ᵐ ω ∂chainPointLaw P x, ω 0 = x := by
      rw [chainPointLaw_def, chainLaw_def]
      exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) x
    have hpref : ∀ (ω : ℕ → X), ω 0 = x →
        (ω ∈ (fun (ω : ℕ → X) (k : Fin (s + 2)) ↦ ω k.1) ⁻¹' S ↔ pathShift 1 ω ∈ A') :=
      fun ω h0 ↦ by
        simp only [A', Set.mem_preimage]
        have hfc : Fin.cons (α := fun _ ↦ X) x (fun (k : Fin (s + 1)) ↦ pathShift 1 ω k.1) =
            fun (k : Fin (s + 2)) ↦ ω k.1 := by
          ext k; refine Fin.cases (by simp [h0]) (fun _ ↦ rfl) k
        rw [hfc]
    have hL : chainPointLaw P x (((fun (ω : ℕ → X) (k : Fin (s + 2)) ↦ ω k.1) ⁻¹' S) ∩
        {ω | pathShift (s + 1) ω ∈ B}) =
        chainPointLaw P x {ω | pathShift 1 ω ∈ A' ∩ {w | pathShift s w ∈ B}} := by
      refine measure_congr (hae.mono fun ω h0 ↦ ?_)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hpref ω h0]
      rw [pathShift_succ s ω]
    have hR : chainPointLaw P x ((fun (ω : ℕ → X) (k : Fin (s + 2)) ↦ ω k.1) ⁻¹' S) =
        chainPointLaw P x {ω | pathShift 1 ω ∈ A'} :=
      measure_congr (hae.mono fun ω h0 ↦ hpref ω h0)
    have hA'B_meas : MeasurableSet (A' ∩ {w | pathShift s w ∈ B}) :=
      ((pathFiltration X).le s _ hA'_meas).inter (hB.preimage (measurable_pathShift s))
    rw [hL, hR, chainPointLaw_shift_apply P x hA'B_meas,
      chainPointLaw_shift_apply P x ((pathFiltration X).le s _ hA'_meas)]
    simp_rw [ih _ hA'_meas hA'y, ← mul_assoc]
    exact ENNReal.tsum_mul_right

/-- Real-valued deterministic-time `s`-step Markov property for `chainPointLaw`. -/
theorem chainPointLaw_real_inter_shift_pow (P : X → PMF X) {s : ℕ} (x y : X)
    {A B : Set (ℕ → X)} (hA : MeasurableSet[pathFiltration X s] A)
    (hAy : A ⊆ {ω | ω s = y}) (hB : MeasurableSet B) :
    (chainPointLaw P x).real (A ∩ {ω | pathShift s ω ∈ B}) =
      (chainPointLaw P x).real A * (chainPointLaw P y).real B := by
  simp only [measureReal_def, chainPointLaw_inter_shift_pow P x y hA hAy hB, ENNReal.toReal_mul]

/-- The `k`-step transition probability `ℙ^i[X_k = j]` on countable `X`
(`\label{EntriesOfTransitionMtx}`). -/
def transitionKernelPow (P : X → PMF X) (k : ℕ) (i j : X) : ℝ :=
  (chainPointLaw P i).real {ω | ω k = j}

theorem transitionKernelPow_def (P : X → PMF X) (k : ℕ) (i j : X) :
    transitionKernelPow P k i j = (chainPointLaw P i).real {ω | ω k = j} := by rfl

theorem transitionKernelPow_nonneg (P : X → PMF X) (k : ℕ) (i j : X) :
    0 ≤ transitionKernelPow P k i j := measureReal_nonneg

theorem transitionKernelPow_zero [DecidableEq X] (P : X → PMF X) (i j : X) :
    transitionKernelPow P 0 i j = if i = j then 1 else 0 := by
  rw [transitionKernelPow_def, chainPointLaw_def, measureReal_def, chainLaw_eval_zero,
    Measure.dirac_apply' i (measurableSet_singleton j)]
  by_cases hij : i = j <;> simp [hij]

theorem transitionKernelPow_succ (P : X → PMF X) (k : ℕ) (i j : X) :
    transitionKernelPow P (k + 1) i j =
      ∑' m : X, transitionKernelPow P k i m * (P m j).toReal := by
  have hm := chainLaw_real_inter_eval_succ_tsum (Measure.dirac i) P (t := k)
    (A := Set.univ) MeasurableSet.univ j
  simp only [Set.univ_inter] at hm
  rw [transitionKernelPow_def, chainPointLaw_def, hm]
  exact tsum_congr fun m ↦ by
    rw [transitionKernelPow_def, chainPointLaw_def, transitionMatrix_apply]

theorem transitionKernelPow_eq_transitionMatrix_pow [Fintype X] [DecidableEq X]
    (P : X → PMF X) (k : ℕ) (i j : X) :
    transitionKernelPow P k i j = (transitionMatrix P ^ k) i j :=
  chainPointLaw_real_eval_eq_transitionMatrix_pow P k i j

/-- Taboo `t`-step transition kernel `Q^t(i, j)` on arbitrary `H ⊆ X` over countable `X`
(`\label{Green_fc}`). -/
def tabooKernelPow (P : X → PMF X) (H : Set X) (t : ℕ) (i j : H) : ℝ :=
  (chainPointLaw P i.1).real {ω | (∀ s < t, ω s ∈ H) ∧ ω t = j.1}

theorem tabooKernelPow_def (P : X → PMF X) (H : Set X) (t : ℕ) (i j : H) :
    tabooKernelPow P H t i j = (chainPointLaw P i.1).real {ω | (∀ s < t, ω s ∈ H) ∧ ω t = j.1} :=
  by rfl

theorem tabooKernelPow_nonneg (P : X → PMF X) (H : Set X) (t : ℕ) (i j : H) :
    0 ≤ tabooKernelPow P H t i j := measureReal_nonneg

theorem tabooKernelPow_zero [DecidableEq X] (P : X → PMF X) (H : Set X) (i j : H) :
    tabooKernelPow P H 0 i j = if i = j then 1 else 0 := by
  rw [tabooKernelPow_def, show {ω : ℕ → X | (∀ s < 0, ω s ∈ H) ∧ ω 0 = j.1} = {ω | ω 0 = j.1} by
    ext; simp, ← transitionKernelPow_def, transitionKernelPow_zero]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Subtype.val_injective.ne hij]

omit [Countable X] in
private lemma measurableSet_tabooEvent (H : Set X) (t : ℕ) (x : X) :
    MeasurableSet {ω : ℕ → X | (∀ s < t, ω s ∈ H) ∧ ω t = x} := by
  rw [show {ω : ℕ → X | (∀ s < t, ω s ∈ H) ∧ ω t = x} =
      (⋂ s ∈ Finset.range t, (fun ω : ℕ → X ↦ ω s) ⁻¹' H) ∩ (fun ω ↦ ω t) ⁻¹' {x} by
    ext ω; simp [Finset.mem_range]]
  exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range t)) fun s _ ↦
    (DiscreteMeasurableSpace.forall_measurableSet H).preimage (measurable_pi_apply s)).inter
    ((measurableSet_singleton x).preimage (measurable_pi_apply t))

omit [Countable X] in
private lemma measurableSet_forall_le_mem (H : Set X) (t : ℕ) :
    MeasurableSet[pathFiltration X t] {ω : ℕ → X | ∀ s ≤ t, ω s ∈ H} := by
  rw [show {ω : ℕ → X | ∀ s ≤ t, ω s ∈ H} = ⋂ s ∈ Finset.Iic t, (fun ω : ℕ → X ↦ ω s) ⁻¹' H by
    ext ω; simp [Finset.mem_Iic]]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Iic t)) fun s hs ↦
    (pathFiltration X).mono (Finset.mem_Iic.1 hs) _
      ((adapted_coord X s) (DiscreteMeasurableSpace.forall_measurableSet H))

theorem tabooKernelPow_eq_tabooMatrix_pow [DecidableEq X] (P : X → PMF X) (H : Set X)
    [Fintype H] (t : ℕ) (i j : H) :
    tabooKernelPow P H t i j = (tabooMatrix P H ^ t) i j :=
  (tabooMatrix_pow_apply_eq_chainPointLaw_real P H t i j).symm

/-- Right Chapman–Kolmogorov identity for `tabooKernelPow` on arbitrary `[Countable X]`:
`Q^{t+1}(i, j) = ∑' m : H, Q^t(i, m) Q(m, j)`. -/
theorem tabooKernelPow_succ_right (P : X → PMF X) (H : Set X) (t : ℕ) (i j : H) :
    tabooKernelPow P H (t + 1) i j =
      ∑' m : H, tabooKernelPow P H t i m * (P m.1 j.1).toReal := by
  let A : Set (ℕ → X) := {ω | ∀ s ≤ t, ω s ∈ H}
  have hA := measurableSet_forall_le_mem H t
  have hm := chainLaw_real_inter_eval_succ_tsum (Measure.dirac i.1) P hA j.1
  have hev : {ω : ℕ → X | (∀ s < t + 1, ω s ∈ H) ∧ ω (t + 1) = j.1} =
      A ∩ {ω | ω (t + 1) = j.1} := by
    ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Nat.lt_succ_iff]
  rw [tabooKernelPow_def, hev, chainPointLaw_def, hm]
  have hsub : (∑' m : X, (chainLaw (Measure.dirac i.1) P).real (A ∩ {ω | ω t = m}) *
      transitionMatrix P m j.1) =
      ∑' m : H, (chainLaw (Measure.dirac i.1) P).real (A ∩ {ω | ω t = m.1}) *
        transitionMatrix P m.1 j.1 := by
    refine (tsum_subtype_eq_of_support_subset (s := H)
      (f := fun m : X ↦ (chainLaw (Measure.dirac i.1) P).real (A ∩ {ω | ω t = m}) *
        transitionMatrix P m j.1) ?_).symm.trans (tsum_congr fun _ ↦ rfl)
    rintro m hm_mem; by_contra hmH
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hm_mem
    have hemp : A ∩ {ω : ℕ → X | ω t = m} = ∅ := by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hω htm; exact hmH (htm ▸ hω t le_rfl)
    exact hm_mem.1 (by simp [hemp])
  rw [hsub]; refine tsum_congr fun m ↦ ?_
  have hinter : A ∩ {ω : ℕ → X | ω t = m.1} = {ω | (∀ s < t, ω s ∈ H) ∧ ω t = m.1} := by
    ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
    exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ m.2) (h1 s)
  rw [hinter, tabooKernelPow_def, chainPointLaw_def, transitionMatrix_apply]

/-- Left Chapman–Kolmogorov identity for `tabooKernelPow` on arbitrary `[Countable X]`:
`Q^{t+1}(i, j) = ∑' m : H, Q(i, m) Q^t(m, j)`. -/
theorem tabooKernelPow_succ_left (P : X → PMF X) (H : Set X) (t : ℕ) (i j : H) :
    tabooKernelPow P H (t + 1) i j =
      ∑' m : H, (P i.1 m.1).toReal * tabooKernelPow P H t m j := by
  let B : Set (ℕ → X) := {ω | (∀ s < t, ω s ∈ H) ∧ ω t = j.1}
  have hBm : MeasurableSet B := measurableSet_tabooEvent H t j.1
  have hae : ∀ᵐ ω ∂chainPointLaw P i.1, ω 0 = i.1 := by
    rw [chainPointLaw_def, chainLaw_def]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) i.1
  have heq : (chainPointLaw P i.1).real {ω | (∀ s < t + 1, ω s ∈ H) ∧ ω (t + 1) = j.1} =
      (chainPointLaw P i.1).real {ω | pathShift 1 ω ∈ B} := by
    rw [measureReal_def, measureReal_def]; congr 1
    refine measure_congr (hae.mono fun ω h0 ↦ ?_)
    simp only [B, Set.mem_ofPred_eq, pathShift_apply]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 (s + 1) (Nat.succ_lt_succ hs), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
    cases s with
    | zero => exact h0.symm ▸ i.2
    | succ s => exact h1 s (Nat.lt_of_succ_lt_succ hs)
  rw [tabooKernelPow_def, heq, chainPointLaw_real_shift_apply P i.1 hBm]
  refine (tsum_subtype_eq_of_support_subset (s := H)
    (f := fun m : X ↦ (P i.1 m).toReal * (chainPointLaw P m).real B) ?_).symm.trans
    (tsum_congr fun _ ↦ rfl)
  rintro m hm_mem; by_contra hmH
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hm_mem
  have hae_m : ∀ᵐ w ∂chainPointLaw P m, w 0 = m := by
    rw [chainPointLaw_def, chainLaw_def]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) m
  have hnull : chainPointLaw P m B = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae_m)
    intro w hw hm0
    cases t with
    | zero => exact hmH (hm0 ▸ hw.2.symm ▸ j.2)
    | succ t => exact hmH (hm0 ▸ hw.1 0 (Nat.zero_lt_succ t))
  exact hm_mem.2 (by rw [measureReal_def, hnull, ENNReal.toReal_zero])

omit [Countable X] in
private lemma measurableSet_firstReturn (H : Set X) (j : H) (s : ℕ) :
    MeasurableSet[pathFiltration X s]
      {ω : ℕ → X | (∀ u < s, ω u ∈ H) ∧ (∀ u, 0 < u → u < s → ω u ≠ j.1) ∧ ω s = j.1} := by
  have heq : {ω : ℕ → X | (∀ u < s, ω u ∈ H) ∧
        (∀ u, 0 < u → u < s → ω u ≠ j.1) ∧ ω s = j.1} =
      (⋂ u ∈ Finset.range s, (fun ω : ℕ → X ↦ ω u) ⁻¹' H) ∩
      (⋂ u ∈ (Finset.Ioo 0 s), (fun ω : ℕ → X ↦ ω u) ⁻¹' {j.1}ᶜ) ∩
      (fun ω : ℕ → X ↦ ω s) ⁻¹' {j.1} := by
    ext ω; simp [Finset.mem_range, Finset.mem_Ioo, and_assoc]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_)
    ((adapted_coord X s) (measurableSet_singleton j.1))
  · exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range s)) fun u hu ↦
      (pathFiltration X).mono (Nat.le_of_lt (Finset.mem_range.1 hu)) _
        ((adapted_coord X u) (DiscreteMeasurableSpace.forall_measurableSet H))
  · exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Ioo 0 s)) fun u hu ↦
      (pathFiltration X).mono (Nat.le_of_lt (Finset.mem_Ioo.1 hu).2) _
        ((adapted_coord X u) (measurableSet_singleton j.1).compl)

omit [Countable X] in
private lemma measurableSet_firstHitInH (H : Set X) (j : H) (s : ℕ) :
    MeasurableSet[pathFiltration X s]
      {ω : ℕ → X | (∀ u < s, ω u ∈ H ∧ ω u ≠ j.1) ∧ ω s = j.1} := by
  have heq : {ω : ℕ → X | (∀ u < s, ω u ∈ H ∧ ω u ≠ j.1) ∧ ω s = j.1} =
      (⋂ u ∈ Finset.range s, (fun ω : ℕ → X ↦ ω u) ⁻¹' (H ∩ {j.1}ᶜ)) ∩
      (fun ω : ℕ → X ↦ ω s) ⁻¹' {j.1} := by
    ext ω; simp [Finset.mem_range]
  rw [heq]
  exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range s)) fun u hu ↦
    (pathFiltration X).mono (Nat.le_of_lt (Finset.mem_range.1 hu)) _
      ((adapted_coord X u) ((DiscreteMeasurableSpace.forall_measurableSet H).inter
        (measurableSet_singleton j.1).compl))).inter
    ((adapted_coord X s) (measurableSet_singleton j.1))

private lemma firstReturn_strict_lt_one {P : X → PMF X} {H : Set X}
    (hT : IsTabooTransientOn P H) (j : H) :
    ∑' k : ℕ, (chainPointLaw P j.1).real
        {ω | (∀ u < k + 1, ω u ∈ H) ∧ (∀ u, 0 < u → u < k + 1 → ω u ≠ j.1) ∧
          ω (k + 1) = j.1} < 1 := by
  let F : ℕ → Set (ℕ → X) := fun k ↦
    {ω | (∀ u < k + 1, ω u ∈ H) ∧ (∀ u, 0 < u → u < k + 1 → ω u ≠ j.1) ∧ ω (k + 1) = j.1}
  have hFm : ∀ k : ℕ, MeasurableSet[pathFiltration X (k + 1)] (F k) :=
    fun k ↦ measurableSet_firstReturn H j (k + 1)
  have hF_disj : Pairwise (Disjoint on F) := by
    intro a b hab; refine Set.disjoint_left.2 fun ω ha hb ↦ ?_
    rcases lt_or_gt_of_ne hab with h | h
    · exact hb.2.1 (a + 1) (Nat.succ_pos a) (Nat.succ_lt_succ h) ha.2.2
    · exact ha.2.1 (b + 1) (Nat.succ_pos b) (Nat.succ_lt_succ h) hb.2.2
  let r : ℝ≥0∞ := ∑' k : ℕ, chainPointLaw P j.1 (F k)
  have hr_le : r ≤ 1 := by
    dsimp only [r]
    rw [← measure_iUnion hF_disj fun k ↦ (pathFiltration X).le (k + 1) _ (hFm k)]
    exact prob_le_one
  let R := firstReturnPowSet H F
  have hRm : ∀ n : ℕ, MeasurableSet (R n) := fun n ↦ by
    induction n with
    | zero =>
      exact (DiscreteMeasurableSpace.forall_measurableSet H).preimage (measurable_pi_apply 0)
    | succ n ih =>
      exact MeasurableSet.iUnion fun k ↦ ((pathFiltration X).le (k + 1) _ (hFm k)).inter
        (ih.preimage (measurable_pathShift (k + 1)))
  have hR_sub : ∀ (n : ℕ) (ω : ℕ → X), ω ∈ R n → ∀ t ≤ n, ω t ∈ H := fun n ↦ by
    induction n with
    | zero => intro ω hω t ht; rw [Nat.le_zero.1 ht]; exact hω
    | succ n ih =>
      intro ω hω t ht
      change ω ∈ ⋃ k : ℕ, F k ∩ {ω | pathShift (k + 1) ω ∈ R n} at hω
      simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω
      rcases hω with ⟨k, hkF, hkR⟩
      rcases lt_or_ge t (k + 1) with hlt | hge
      · exact hkF.1 t hlt
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        have hd : d ≤ n := by omega
        simpa [pathShift_apply, Nat.add_comm d (k + 1)] using ih (pathShift (k + 1) ω) hkR d hd
  have hR_prob : ∀ n : ℕ, chainPointLaw P j.1 (R n) = r ^ n := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero]
      have hae : ∀ᵐ ω ∂chainPointLaw P j.1, ω 0 = j.1 := by
        rw [chainPointLaw_def, chainLaw_def]
        exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) j.1
      have h0 : chainPointLaw P j.1 (R 0)ᶜ = 0 := by
        refine measure_mono_null ?_ (ae_iff.1 hae)
        intro ω hω h0; exact hω (show ω 0 ∈ H from h0.symm ▸ j.2)
      have hc := measure_add_measure_compl (hRm 0) (μ := chainPointLaw P j.1)
      rw [h0, add_zero, measure_univ] at hc; exact hc
    | succ n ih =>
      have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ F k ∩ {ω | pathShift (k + 1) ω ∈ R n}) :=
        fun a b hab ↦ (hF_disj hab).mono Set.inter_subset_left Set.inter_subset_left
      rw [show R (n + 1) = ⋃ k : ℕ, F k ∩ {ω | pathShift (k + 1) ω ∈ R n} from rfl,
        measure_iUnion hdisj fun k ↦ ((pathFiltration X).le (k + 1) _ (hFm k)).inter
          ((hRm n).preimage (measurable_pathShift (k + 1)))]
      have hterm : ∀ k : ℕ, chainPointLaw P j.1 (F k ∩ {ω | pathShift (k + 1) ω ∈ R n}) =
          chainPointLaw P j.1 (F k) * r ^ n := fun k ↦ by
        rw [chainPointLaw_inter_shift_pow P j.1 j.1 (hFm k) (fun _ h ↦ h.2.2) (hRm n), ih]
      simp_rw [hterm, ENNReal.tsum_mul_right, pow_succ']; rfl
  have hr_lt : r < 1 := by
    refine lt_of_le_of_ne hr_le fun hr1 ↦ ?_
    have htend := tendsto_measure_iInter_atTop (μ := chainPointLaw P j.1)
      (fun n ↦ ((pathFiltration X).le n _ (measurableSet_forall_le_mem H n)).nullMeasurableSet)
      (fun _ _ hmn _ hω s hs ↦ hω s (hs.trans hmn)) ⟨0, measure_ne_top _ _⟩
    rw [show (⋂ n : ℕ, {ω : ℕ → X | ∀ s ≤ n, ω s ∈ H}) = {ω | ∀ t : ℕ, ω t ∈ H} by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h t ↦ h t t le_rfl, fun h _ s _ ↦ h s⟩,
      (isTabooTransientOn_iff P H).1 hT j.1 j.2] at htend
    have hge1 : ∀ n : ℕ, 1 ≤ chainPointLaw P j.1 {ω | ∀ s ≤ n, ω s ∈ H} := fun n ↦ by
      calc
        (1 : ℝ≥0∞) = r ^ n := by rw [hr1, one_pow]
        _ = chainPointLaw P j.1 (R n) := (hR_prob n).symm
        _ ≤ chainPointLaw P j.1 {ω | ∀ s ≤ n, ω s ∈ H} := measure_mono (hR_sub n)
    have hlim1 : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge1)
    exact one_ne_zero (le_antisymm hlim1 bot_le)
  have hne : ∑' k : ℕ, chainPointLaw P j.1 (F k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr_le
  have hhas := ennreal_hasSum_toReal hne
  simp_rw [measureReal_def]
  rw [show (∑' k : ℕ, ((chainPointLaw P j.1) {ω | (∀ u < k + 1, ω u ∈ H) ∧
      (∀ u, 0 < u → u < k + 1 → ω u ≠ j.1) ∧ ω (k + 1) = j.1}).toReal) =
      (∑' k : ℕ, chainPointLaw P j.1 (F k)).toReal from hhas.tsum_eq]
  exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hr_lt

private lemma sum_range_conv_eq (a b : ℕ → ℝ) : ∀ N : ℕ,
    ∑ t ∈ Finset.range N, ∑ s ∈ Finset.range (t + 1), a s * b (t - s) =
      ∑ s ∈ Finset.range N, a s * ∑ u ∈ Finset.range (N - s), b u
  | 0 => by simp
  | N + 1 => by
    have ih := sum_range_conv_eq a b N
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun s ↦ a s * b (N - s)) N,
      Nat.sub_self, ← add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun s ↦ a s * ∑ u ∈ Finset.range (N + 1 - s), b u) N,
      show N + 1 - N = 1 by omega, Finset.sum_range_one]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [show N + 1 - s = (N - s) + 1 by have := Finset.mem_range.1 hs; omega,
      Finset.sum_range_succ, mul_add]

private def tabooEvent {X : Type*} (H : Set X) (d : ℕ) (x : X) : Set (ℕ → X) :=
  {w | (∀ u < d, w u ∈ H) ∧ w d = x}

private lemma tabooKernelPow_sum_decomp {P : X → PMF X} {H : Set X} (i j : H) (t N : ℕ)
    (F : ℕ → Set (ℕ → X)) (sh : ℕ → ℕ)
    (hFm : ∀ s ∈ Finset.range N, MeasurableSet[pathFiltration X (sh s)] (F s))
    (hFsub : ∀ s ∈ Finset.range N, F s ⊆ {ω | ω (sh s) = j.1})
    (hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) fun s ↦
      F s ∩ {ω | pathShift (sh s) ω ∈ tabooEvent H (t - sh s) j.1})
    (hev : tabooEvent H t j.1 = ⋃ s ∈ Finset.range N,
      F s ∩ {ω | pathShift (sh s) ω ∈ tabooEvent H (t - sh s) j.1}) :
    tabooKernelPow P H t i j =
      ∑ s ∈ Finset.range N, (chainPointLaw P i.1).real (F s) *
        tabooKernelPow P H (t - sh s) j j := by
  rw [tabooKernelPow_def, show {ω : ℕ → X | (∀ u < t, ω u ∈ H) ∧ ω t = j.1} = tabooEvent H t j.1
      from rfl,
    hev, measureReal_def, measure_biUnion_finset hdisj fun s hs ↦
      ((pathFiltration X).le (sh s) _ (hFm s hs)).inter
        ((measurableSet_tabooEvent H (t - sh s) j.1).preimage (measurable_pathShift (sh s))),
    ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  dsimp only [tabooEvent]
  rw [← measureReal_def, chainPointLaw_real_inter_shift_pow P i.1 j.1
    (hFm s hs) (hFsub s hs) (measurableSet_tabooEvent H (t - sh s) j.1)]
  rfl

private lemma tabooKernelPow_self_decomp {P : X → PMF X} {H : Set X} (j : H) {t : ℕ}
    (ht : 0 < t) :
    tabooKernelPow P H t j j =
      ∑ k ∈ Finset.range t, (chainPointLaw P j.1).real
        {ω | (∀ u < k + 1, ω u ∈ H) ∧ (∀ u, 0 < u → u < k + 1 → ω u ≠ j.1) ∧
          ω (k + 1) = j.1} * tabooKernelPow P H (t - (k + 1)) j j := by
  classical
  let F : ℕ → Set (ℕ → X) := fun k ↦
    {ω | (∀ u < k + 1, ω u ∈ H) ∧ (∀ u, 0 < u → u < k + 1 → ω u ≠ j.1) ∧ ω (k + 1) = j.1}
  refine tabooKernelPow_sum_decomp j j t t F (fun k ↦ k + 1)
    (fun k _ ↦ measurableSet_firstReturn H j (k + 1)) (fun _ _ _ h ↦ h.2.2) ?_ ?_
  · intro a _ b _ hab; refine Set.disjoint_left.2 fun ω ha hb ↦ ?_
    rcases lt_or_gt_of_ne hab with h | h
    · exact hb.1.2.1 (a + 1) (Nat.succ_pos a) (Nat.succ_lt_succ h) ha.1.2.2
    · exact ha.1.2.1 (b + 1) (Nat.succ_pos b) (Nat.succ_lt_succ h) hb.1.2.2
  · ext ω; simp only [tabooEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, F, pathShift_apply]; constructor
    · rintro ⟨hH, hjt⟩
      have hex : ∃ s ∈ Finset.Icc 1 t, ω s = j.1 := ⟨t, Finset.mem_Icc.2 ⟨ht, le_rfl⟩, hjt⟩
      let s₀ := Nat.find hex; have hs₀ := Nat.find_spec hex
      have hs₀_1 : 1 ≤ s₀ := (Finset.mem_Icc.1 hs₀.1).1
      have hs₀_t : s₀ ≤ t := (Finset.mem_Icc.1 hs₀.1).2
      have hmin : ∀ u, 0 < u → u < s₀ → ω u ≠ j.1 := fun u hu0 hus hu ↦
        Nat.find_min hex hus ⟨Finset.mem_Icc.2 ⟨hu0, (hus.trans_le hs₀_t).le⟩, hu⟩
      refine ⟨s₀ - 1, by omega, ⟨fun u hu ↦ hH u (by omega), fun u hu0 hus ↦ hmin u hu0
        (by omega), (by rw [show s₀ - 1 + 1 = s₀ by omega]; exact hs₀.2)⟩,
        fun u hu ↦ hH (u + (s₀ - 1 + 1)) (by omega),
        (by rw [show t - (s₀ - 1 + 1) + (s₀ - 1 + 1) = t by omega]; exact hjt)⟩
    · rintro ⟨k, _, ⟨hH1, _, _⟩, hH2, hj_end⟩
      refine ⟨fun u hu ↦ ?_, by simpa [show t - (k + 1) + (k + 1) = t by omega] using hj_end⟩
      rcases lt_or_ge u (k + 1) with h1 | h2
      · exact hH1 u h1
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2; simpa [add_comm] using hH2 d (by omega)

private lemma exists_bound_tabooKernelPow_self {P : X → PMF X} {H : Set X}
    (hT : IsTabooTransientOn P H) (j : H) :
    let r : ℝ := ∑' k : ℕ, (chainPointLaw P j.1).real
      {ω | (∀ u < k + 1, ω u ∈ H) ∧ (∀ u, 0 < u → u < k + 1 → ω u ≠ j.1) ∧ ω (k + 1) = j.1}
    0 ≤ 1 / (1 - r) ∧ r < 1 ∧
      ∀ N : ℕ, ∑ t ∈ Finset.range N, tabooKernelPow P H t j j ≤ 1 / (1 - r) := by
  classical
  let f : ℕ → ℝ := fun k ↦ (chainPointLaw P j.1).real
    {ω | (∀ u < k + 1, ω u ∈ H) ∧ (∀ u, 0 < u → u < k + 1 → ω u ≠ j.1) ∧ ω (k + 1) = j.1}
  let r : ℝ := ∑' k : ℕ, f k
  have hr_lt : r < 1 := firstReturn_strict_lt_one hT j
  have hf_nn : ∀ k, 0 ≤ f k := fun _ ↦ measureReal_nonneg
  have hf_sum : Summable f := by
    let F : ℕ → Set (ℕ → X) := fun k ↦
      {ω | (∀ u < k + 1, ω u ∈ H) ∧ (∀ u, 0 < u → u < k + 1 → ω u ≠ j.1) ∧ ω (k + 1) = j.1}
    have hF_disj : Pairwise (Disjoint on F) := fun a b hab ↦ Set.disjoint_left.2 fun ω ha hb ↦
      (lt_or_gt_of_ne hab).elim
        (fun h ↦ hb.2.1 (a + 1) (Nat.succ_pos a) (Nat.succ_lt_succ h) ha.2.2)
        (fun h ↦ ha.2.1 (b + 1) (Nat.succ_pos b) (Nat.succ_lt_succ h) hb.2.2)
    have hne : ∑' k : ℕ, chainPointLaw P j.1 (F k) ≠ ⊤ := by
      rw [← measure_iUnion hF_disj fun k ↦ (pathFiltration X).le (k + 1) _
        (measurableSet_firstReturn H j (k + 1))]
      exact measure_ne_top _ _
    exact (ennreal_hasSum_toReal hne).summable
  have h1r : 0 < 1 - r := sub_pos.2 hr_lt
  refine ⟨div_nonneg zero_le_one h1r.le, hr_lt, fun N ↦ ?_⟩
  let G_N : ℝ := ∑ t ∈ Finset.range N, tabooKernelPow P H t j j
  have hG_nn : 0 ≤ G_N := Finset.sum_nonneg fun _ _ ↦ tabooKernelPow_nonneg _ _ _ _ _
  have hsum_le : G_N ≤ 1 + r * G_N := by
    cases N with
    | zero => simp [G_N]
    | succ M =>
      have hG_eq : G_N = 1 + ∑ t ∈ Finset.range M, tabooKernelPow P H (t + 1) j j := by
        dsimp only [G_N]; rw [Finset.sum_range_succ' _ M, add_comm, tabooKernelPow_zero]
        simp only [↓reduceIte]
      have h1 : ∑ t ∈ Finset.range M, tabooKernelPow P H (t + 1) j j =
          ∑ t ∈ Finset.range M, ∑ k ∈ Finset.range (t + 1),
            f k * tabooKernelPow P H (t - k) j j :=
        Finset.sum_congr rfl fun t _ ↦ by
          have hd := tabooKernelPow_self_decomp j (Nat.succ_pos t) (P := P) (H := H)
          simp only [Nat.succ_sub_succ_eq_sub] at hd; exact hd
      have h2 : ∑ t ∈ Finset.range M, ∑ k ∈ Finset.range (t + 1),
          f k * tabooKernelPow P H (t - k) j j ≤ ∑ k ∈ Finset.range M, f k * G_N := by
        rw [sum_range_conv_eq f (fun u ↦ tabooKernelPow P H u j j) M]
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hf_nn k)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by simp only [Finset.mem_range] at hk; omega))
          fun _ _ _ ↦ tabooKernelPow_nonneg _ _ _ _ _
      have hstep : ∑ t ∈ Finset.range M, tabooKernelPow P H (t + 1) j j ≤ r * G_N :=
        h1.le.trans (h2.trans (by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hf_sum.sum_le_tsum _ fun _ _ ↦ hf_nn _) hG_nn))
      linarith
  exact (le_div_iff₀ h1r).2 (by linarith)

private lemma tabooKernelPow_general_decomp {P : X → PMF X} {H : Set X} (i j : H) (t : ℕ) :
    tabooKernelPow P H t i j = ∑ s ∈ Finset.range (t + 1),
      (chainPointLaw P i.1).real {ω | (∀ u < s, ω u ∈ H ∧ ω u ≠ j.1) ∧ ω s = j.1} *
        tabooKernelPow P H (t - s) j j := by
  classical
  let F' : ℕ → Set (ℕ → X) := fun s ↦ {ω | (∀ u < s, ω u ∈ H ∧ ω u ≠ j.1) ∧ ω s = j.1}
  have hF'_disj : Pairwise (Disjoint on F') := fun a b hab ↦ Set.disjoint_left.2 fun ω ha hb ↦
    (lt_or_gt_of_ne hab).elim (fun h ↦ (hb.1 a h).2 ha.2) (fun h ↦ (ha.1 b h).2 hb.2)
  refine tabooKernelPow_sum_decomp i j t (t + 1) F' id
    (fun s _ ↦ measurableSet_firstHitInH H j s) (fun _ _ _ h ↦ h.2)
    (fun a _ b _ hab ↦ (hF'_disj hab).mono Set.inter_subset_left Set.inter_subset_left) ?_
  ext ω; simp only [tabooEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
    Set.mem_inter_iff, F', pathShift_apply, id_eq]; constructor
  · rintro ⟨hH, hjt⟩
    have hex : ∃ s ≤ t, ω s = j.1 := ⟨t, le_rfl, hjt⟩
    let s₀ := Nat.find hex; have hs₀ := Nat.find_spec hex
    refine ⟨s₀, Nat.lt_succ_iff.2 hs₀.1, ⟨fun u hu ↦ ⟨hH u (hu.trans_le hs₀.1),
      fun hu' ↦ Nat.find_min hex hu ⟨(hu.le.trans hs₀.1), hu'⟩⟩, hs₀.2⟩,
      fun u hu ↦ hH (u + s₀) (by omega), (by rw [show t - s₀ + s₀ = t by omega]; exact hjt)⟩
  · rintro ⟨s, _, ⟨hH1, _⟩, hH2, hj_end⟩
    refine ⟨fun u hu ↦ ?_, by simpa [show t - s + s = t by omega] using hj_end⟩
    rcases lt_or_ge u s with h1 | h2
    · exact (hH1 u h1).1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2; simpa [add_comm] using hH2 d (by omega)

/-- Uniform partial-sum bound `∑_{t < N} Q^t(i, j) ≤ C` independent of `i : H`, plus
entrywise summability under `IsTabooTransientOn` on arbitrary countable `X`. -/
theorem IsTabooTransientOn.exists_bound_tabooKernelPow_sum {P : X → PMF X} {H : Set X}
    (hT : IsTabooTransientOn P H) (j : H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : H) (N : ℕ), ∑ t ∈ Finset.range N, tabooKernelPow P H t i j ≤ C := by
  classical
  obtain ⟨hc0, _, hself⟩ := exists_bound_tabooKernelPow_self hT j
  refine ⟨_, hc0, fun i N ↦ ?_⟩
  let F' : ℕ → Set (ℕ → X) := fun s ↦ {ω | (∀ u < s, ω u ∈ H ∧ ω u ≠ j.1) ∧ ω s = j.1}
  have hF'_disj : Pairwise (Disjoint on F') := fun a b hab ↦ Set.disjoint_left.2 fun ω ha hb ↦
    (lt_or_gt_of_ne hab).elim (fun h ↦ (hb.1 a h).2 ha.2) (fun h ↦ (ha.1 b h).2 hb.2)
  calc
    ∑ t ∈ Finset.range N, tabooKernelPow P H t i j
        = ∑ t ∈ Finset.range N, ∑ s ∈ Finset.range (t + 1),
            (chainPointLaw P i.1).real (F' s) * tabooKernelPow P H (t - s) j j :=
          Finset.sum_congr rfl fun t _ ↦ tabooKernelPow_general_decomp i j t
    _ = ∑ s ∈ Finset.range N, (chainPointLaw P i.1).real (F' s) *
          ∑ u ∈ Finset.range (N - s), tabooKernelPow P H u j j :=
          sum_range_conv_eq (fun s ↦ (chainPointLaw P i.1).real (F' s))
            (fun u ↦ tabooKernelPow P H u j j) N
    _ ≤ ∑ s ∈ Finset.range N, (chainPointLaw P i.1).real (F' s) * _ :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hself (N - s)) measureReal_nonneg
    _ = (∑ s ∈ Finset.range N, (chainPointLaw P i.1).real (F' s)) * _ :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * _ := by
          refine mul_le_mul_of_nonneg_right ?_ hc0
          rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ hF'_disj hab) fun s _ ↦
            (pathFiltration X).le s _ (measurableSet_firstHitInH H j s)]
          exact measureReal_le_one
    _ = _ := one_mul _

/-- Under `IsTabooTransientOn P H` on arbitrary countable `X`, every entry
`tabooKernelPow P H t i j` is summable in `t : ℕ`. -/
theorem IsTabooTransientOn.summable_tabooKernelPow {P : X → PMF X} {H : Set X}
    (hT : IsTabooTransientOn P H) (i j : H) :
    Summable fun t : ℕ ↦ tabooKernelPow P H t i j := by
  obtain ⟨C, _, hC⟩ := hT.exists_bound_tabooKernelPow_sum j
  exact summable_of_sum_range_le (fun t ↦ tabooKernelPow_nonneg P H t i j) (hC i)

/-- Countable-state Green kernel `G(i, j) = ∑' t, Q^t(i, j)` (`\label{Green_op}`,
`\label{Green_fc}`). -/
def greenKernel (P : X → PMF X) (H : Set X) (i j : H) : ℝ :=
  ∑' t : ℕ, tabooKernelPow P H t i j

theorem greenKernel_def (P : X → PMF X) (H : Set X) (i j : H) :
    greenKernel P H i j = ∑' t : ℕ, tabooKernelPow P H t i j := by rfl

theorem greenKernel_nonneg (P : X → PMF X) (H : Set X) (i j : H) :
    0 ≤ greenKernel P H i j := tsum_nonneg fun t ↦ tabooKernelPow_nonneg P H t i j

theorem greenKernel_eq_greenOp [DecidableEq X] (P : X → PMF X) (H : Set X) [Fintype H] (i j : H) :
    greenKernel P H i j = greenOp P H i j := by
  rw [greenKernel_def, greenOp_apply]
  exact tsum_congr fun t ↦ tabooKernelPow_eq_tabooMatrix_pow P H t i j

private lemma summable_pmf_toReal {α : Type*} (p : PMF α) :
    Summable fun x : α ↦ (p x).toReal :=
  (ennreal_hasSum_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)).summable

private lemma tsum_pmf_toReal {α : Type*} (p : PMF α) :
    ∑' x : α, (p x).toReal = 1 := by
  have h := (ennreal_hasSum_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)).tsum_eq
  simpa [p.tsum_coe] using h

private lemma summable_prob_eval (P : X → PMF X) (i : X) (t : ℕ) :
    Summable fun m : X ↦ (chainPointLaw P i).real {ω | ω t = m} := by
  have hdisj : Pairwise (Disjoint on fun m : X ↦ {ω : ℕ → X | ω t = m}) :=
    fun a b hab ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hab (h1.symm.trans h2)
  have hmeas : ∀ m : X, MeasurableSet {ω : ℕ → X | ω t = m} := fun m ↦
    (measurableSet_singleton m).preimage (measurable_pi_apply t)
  have hsum : ∑' m : X, chainPointLaw P i {ω | ω t = m} = 1 := by
    rw [← measure_iUnion hdisj hmeas,
      show (⋃ m : X, {ω : ℕ → X | ω t = m}) = Set.univ by ext ω; simp, measure_univ]
  exact (ennreal_hasSum_toReal (by rw [hsum]; exact ENNReal.one_ne_top)).summable

private lemma tabooKernelPow_le_prob_eval (P : X → PMF X) (H : Set X) (t : ℕ) (i m : H) :
    tabooKernelPow P H t i m ≤ (chainPointLaw P i.1).real {ω | ω t = m.1} := by
  rw [tabooKernelPow_def]
  exact measureReal_mono fun _ h ↦ h.2

/-- Countable-state left Green–generator identity `G(i, j) = δ_{ij} + ∑' m : H, Q(i, m) G(m, j)`
(`\label{Eq.RelationGreenGenerator}`). -/
theorem greenKernel_eq_one_add_tsum_left [DecidableEq X] {P : X → PMF X} {H : Set X}
    (hT : IsTabooTransientOn P H) (i j : H) :
    greenKernel P H i j =
      (if i = j then 1 else 0) + ∑' m : H, (P i.1 m.1).toReal * greenKernel P H m j := by
  have hsum : Summable fun t : ℕ ↦ tabooKernelPow P H t i j := hT.summable_tabooKernelPow i j
  rw [greenKernel_def, hsum.tsum_eq_zero_add, tabooKernelPow_zero]; congr 1
  have hm_row : ∀ t : ℕ, Summable fun m : H ↦ (P i.1 m.1).toReal * tabooKernelPow P H t m j :=
    fun t ↦ ((summable_pmf_toReal (P i.1)).comp_injective Subtype.coe_injective).of_nonneg_of_le
      (fun m ↦ mul_nonneg ENNReal.toReal_nonneg (tabooKernelPow_nonneg _ _ _ _ _))
      fun m ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        rw [tabooKernelPow_def]; exact measureReal_le_one)
  have hsum_succ : Summable fun t : ℕ ↦ tabooKernelPow P H (t + 1) i j :=
    (summable_nat_add_iff 1).2 hsum
  have hprod : Summable fun p : ℕ × H ↦ (P i.1 p.2.1).toReal * tabooKernelPow P H p.1 p.2 j :=
    (summable_prod_of_nonneg fun p ↦
      mul_nonneg ENNReal.toReal_nonneg (tabooKernelPow_nonneg _ _ _ _ _)).2
      ⟨hm_row, by
        simpa only [funext fun t ↦ (tabooKernelPow_succ_left P H t i j).symm] using hsum_succ⟩
  have hcomm := hprod.tsum_comm' hm_row fun m ↦ (hT.summable_tabooKernelPow m j).mul_left _
  simp_rw [tabooKernelPow_succ_left P H _ i j]
  rw [← hcomm]
  exact tsum_congr fun m ↦ tsum_mul_left

/-- Countable-state right Green–generator identity `G(i, j) = δ_{ij} + ∑' m : H, G(i, m) Q(m, j)`
(`\label{Eq.RelationGreenGenerator}`). -/
theorem greenKernel_eq_one_add_tsum_right [DecidableEq X] {P : X → PMF X} {H : Set X}
    (hT : IsTabooTransientOn P H) (i j : H) :
    greenKernel P H i j =
      (if i = j then 1 else 0) + ∑' m : H, greenKernel P H i m * (P m.1 j.1).toReal := by
  have hsum : Summable fun t : ℕ ↦ tabooKernelPow P H t i j := hT.summable_tabooKernelPow i j
  rw [greenKernel_def, hsum.tsum_eq_zero_add, tabooKernelPow_zero]; congr 1
  have hm_row : ∀ t : ℕ, Summable fun m : H ↦ tabooKernelPow P H t i m * (P m.1 j.1).toReal :=
    fun t ↦ ((summable_prob_eval P i.1 t).comp_injective Subtype.coe_injective).of_nonneg_of_le
      (fun m ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _) ENNReal.toReal_nonneg)
      fun m ↦ (mul_le_of_le_one_right (tabooKernelPow_nonneg _ _ _ _ _) (by
        simpa [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (P m.1) j.1))).trans
        (tabooKernelPow_le_prob_eval P H t i m)
  have hsum_succ : Summable fun t : ℕ ↦ tabooKernelPow P H (t + 1) i j :=
    (summable_nat_add_iff 1).2 hsum
  have hprod : Summable fun p : ℕ × H ↦ tabooKernelPow P H p.1 i p.2 * (P p.2.1 j.1).toReal :=
    (summable_prod_of_nonneg fun p ↦
      mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _) ENNReal.toReal_nonneg).2
      ⟨hm_row, by
        simpa only [funext fun t ↦ (tabooKernelPow_succ_right P H t i j).symm] using hsum_succ⟩
  have hcomm := hprod.tsum_comm' hm_row fun m ↦ (hT.summable_tabooKernelPow i m).mul_right _
  simp_rw [tabooKernelPow_succ_right P H _ i j]
  rw [← hcomm]
  exact tsum_congr fun m ↦ tsum_mul_right

/-- Countable-state direct Green identity
`occupationVec (PMF.pure i.1) P (firstHitTime E) j.1 = greenKernel P Eᶜ i j`
(`\label{ev_eq_function}`). -/
theorem occupationVec_firstHitTime_eq_greenKernel (P : X → PMF X) (E : Set X) (i j : ↥Eᶜ) :
    occupationVec (PMF.pure i.1) P (firstHitTime E) j.1 = greenKernel P Eᶜ i j := by
  rw [occupationVec_apply, PMF.toMeasure_pure, chainLaw_dirac, greenKernel_def]
  refine tsum_congr fun t ↦ ?_
  rw [tabooKernelPow_def]; congr 2; ext ω
  simp only [lt_firstHitTime_iff, Set.mem_compl_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
  exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)

private lemma occupationVec_firstHitTime_step (μ : PMF X) (P : X → PMF X) (E : Set X) (j : ↥Eᶜ)
    (t : ℕ) :
    (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < firstHitTime E ω ∧ ω t = j.1} =
      ∑' i : ↥Eᶜ, (μ i.1).toReal * tabooKernelPow P Eᶜ t i j := by
  have hm_lt : MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < firstHitTime E ω ∧ ω t = j.1} :=
    ((pathFiltration X).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t)).inter
      ((measurableSet_singleton j.1).preimage (measurable_pi_apply t))
  rw [chainLaw_pmf_real_apply_tsum μ P hm_lt]
  refine (tsum_subtype_eq_of_support_subset (s := Eᶜ)
    (f := fun x : X ↦ (μ x).toReal * (chainPointLaw P x).real
      {ω | (t : WithTop ℕ) < firstHitTime E ω ∧ ω t = j.1}) ?_).symm.trans (tsum_congr fun i ↦ ?_)
  · rintro x hx_mem; by_contra hx_not
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx_mem
    have hae : ∀ᵐ ω ∂chainPointLaw P x, ω 0 = x := by
      rw [chainPointLaw_def, chainLaw_def]
      exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) x
    have hnull : chainPointLaw P x {ω | (t : WithTop ℕ) < firstHitTime E ω ∧ ω t = j.1} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hae)
      intro ω hω h0
      exact lt_firstHitTime_iff.1 hω.1 0 (Nat.zero_le t) (h0.symm ▸ Set.notMem_compl_iff.1 hx_not)
    exact hx_mem.2 (by rw [measureReal_def, hnull, ENNReal.toReal_zero])
  · congr 1; rw [tabooKernelPow_def]; congr 2; ext ω
    simp only [lt_firstHitTime_iff, Set.mem_compl_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
    exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)

/-- Countable-state Green representation of pre-exit occupation vector for arbitrary initial law
`μ : PMF X`: `occupationVec μ P (firstHitTime E) j.1 = ∑' i : Eᶜ, μ(i) G(i, j)`. -/
theorem occupationVec_firstHitTime_apply_tsum (μ : PMF X) {P : X → PMF X} {E : Set X}
    (hT : IsTabooTransientOn P Eᶜ) (j : ↥Eᶜ) :
    occupationVec μ P (firstHitTime E) j.1 = ∑' i : ↥Eᶜ, (μ i.1).toReal * greenKernel P Eᶜ i j := by
  obtain ⟨C, _, hC⟩ := hT.exists_bound_tabooKernelPow_sum j
  have hG_le : ∀ i : ↥Eᶜ, greenKernel P Eᶜ i j ≤ C := fun i ↦ by
    rw [greenKernel_def]; exact (hT.summable_tabooKernelPow i j).tsum_le_of_sum_range_le (hC i)
  have hμ_sub : Summable fun i : ↥Eᶜ ↦ (μ i.1).toReal :=
    (summable_pmf_toReal μ).comp_injective Subtype.coe_injective
  let f : ↥Eᶜ → ℕ → ℝ := fun i t ↦ (μ i.1).toReal * tabooKernelPow P Eᶜ t i j
  have hrow : ∀ i : ↥Eᶜ, Summable (f i) := fun i ↦ (hT.summable_tabooKernelPow i j).mul_left _
  have hcol : ∀ t : ℕ, Summable (fun i : ↥Eᶜ ↦ f i t) := fun t ↦
    hμ_sub.of_nonneg_of_le
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (tabooKernelPow_nonneg _ _ _ _ _))
      fun i ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        rw [tabooKernelPow_def]; exact measureReal_le_one)
  have hprod : Summable (fun p : ↥Eᶜ × ℕ ↦ f p.1 p.2) :=
    (summable_prod_of_nonneg fun p ↦
      mul_nonneg ENNReal.toReal_nonneg (tabooKernelPow_nonneg _ _ _ _ _)).2
      ⟨hrow, (hμ_sub.mul_right C).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (tabooKernelPow_nonneg _ _ _ _ _))
        fun i ↦ by
          dsimp only [f]; rw [tsum_mul_left, ← greenKernel_def]
          exact mul_le_mul_of_nonneg_left (hG_le i) ENNReal.toReal_nonneg⟩
  have hprod_t : Summable (fun p : ℕ × ↥Eᶜ ↦ f p.2 p.1) :=
    (Equiv.prodComm ℕ ↥Eᶜ).summable_iff.2 hprod
  rw [occupationVec_apply, tsum_congr (occupationVec_firstHitTime_step μ P E j)]
  calc
    ∑' t : ℕ, ∑' i : ↥Eᶜ, f i t = ∑' p : ℕ × ↥Eᶜ, f p.2 p.1 := (hprod_t.tsum_prod' hcol).symm
    _ = ∑' q : ↥Eᶜ × ℕ, f q.1 q.2 := (Equiv.prodComm ℕ ↥Eᶜ).tsum_eq (fun q : ↥Eᶜ × ℕ ↦ f q.1 q.2)
    _ = ∑' i : ↥Eᶜ, ∑' t : ℕ, f i t := hprod.tsum_prod' hrow
    _ = ∑' i : ↥Eᶜ, (μ i.1).toReal * greenKernel P Eᶜ i j :=
      tsum_congr fun i ↦ by dsimp only [f]; rw [tsum_mul_left, greenKernel_def]

/-- Countable occupation integration identity
`∑' j, γ_{<τ}^μ(j) f(j) = 𝔼^μ[∑' t, I_{t < τ} f(X_t)]` for bounded `f : X → ℝ` under
`Summable (fun t ↦ ℙ^μ[t < τ])` (`\label{Eq:IntegrationOccupation}`). -/
theorem occupationVec_tsum_pairing {μ : PMF X} {P : X → PMF X} {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime (pathFiltration X) τ)
    (hsum : Summable fun t : ℕ ↦ (chainLaw μ.toMeasure P).real {ω | (t : WithTop ℕ) < τ ω})
    {f : X → ℝ} (hf : ∃ C : ℝ, ∀ x : X, |f x| ≤ C) :
    ∑' j : X, occupationVec μ P τ j * f j =
      ∫ ω, (∑' t : ℕ, if (t : WithTop ℕ) < τ ω then f (ω t) else 0) ∂chainLaw μ.toMeasure P := by
  classical
  let ν := chainLaw μ.toMeasure P
  obtain ⟨C₀, hC₀⟩ := hf
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ x : X, |f x| ≤ C := fun x ↦ (hC₀ x).trans (le_max_left C₀ 0)
  let F : ℕ → (ℕ → X) → ℝ := fun t ω ↦ if (t : WithTop ℕ) < τ ω then f (ω t) else 0
  have hstep : ∀ t : ℕ, Integrable (F t) ν ∧
      ∫ ω, F t ω ∂ν = ∑' j : X, ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} * f j := fun t ↦ by
    let A : Set (ℕ → X) := {ω | (t : WithTop ℕ) < τ ω}
    have hAm : MeasurableSet A := (pathFiltration X).le t _ (hτ.measurableSet_gt t)
    have hF_meas : Measurable (F t) :=
      ((measurable_of_countable f).comp (measurable_pi_apply t)).indicator hAm |> fun hm ↦ by
        convert hm using 1; ext ω; by_cases ht : (t : WithTop ℕ) < τ ω <;> simp [F, A, ht]
    have hF_int : Integrable (F t) ν :=
      Integrable.of_bound hF_meas.aestronglyMeasurable C (ae_of_all ν fun ω ↦ by
        dsimp only [F]; by_cases ht : (t : WithTop ℕ) < τ ω
        · simp only [ht, ↓reduceIte, Real.norm_eq_abs]; exact hC (ω t)
        · simp [ht, hC0])
    let E : X → Set (ℕ → X) := fun j ↦ {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j}
    have hEm : ∀ j : X, MeasurableSet (E j) := fun j ↦
      hAm.inter ((measurableSet_singleton j).preimage (measurable_pi_apply t))
    have hdisj : Pairwise (Disjoint on E) := fun a b hab ↦
      Set.disjoint_left.2 fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)
    have hun : A = ⋃ j : X, E j := by ext ω; simp [A, E]
    refine ⟨hF_int, ?_⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)
        fun ω hω ↦ by simp [F, show ¬(t : WithTop ℕ) < τ ω from hω],
      hun, integral_iUnion hEm hdisj hF_int.integrableOn]
    exact tsum_congr fun j ↦ by
      rw [setIntegral_congr_fun (hEm j) (g := fun _ ↦ f j) fun ω hω ↦ by simp [F, hω.1, hω.2],
        setIntegral_const, smul_eq_mul]
  have hF_norm : Summable fun t : ℕ ↦ ∫ ω, ‖F t ω‖ ∂ν := by
    refine (hsum.mul_right C).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun t ↦ ?_
    have hAm : MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < τ ω} :=
      (pathFiltration X).le t _ (hτ.measurableSet_gt t)
    have hbound : ∀ ω : ℕ → X, ‖F t ω‖ ≤ ({ω : ℕ → X | (t : WithTop ℕ) < τ ω}).indicator
        (fun _ ↦ C) ω := fun ω ↦ by
      dsimp only [F]; by_cases ht : (t : WithTop ℕ) < τ ω
      · simp only [ht, ↓reduceIte, Real.norm_eq_abs, Set.mem_ofPred_eq, Set.indicator_of_mem]
        exact hC (ω t)
      · simp [ht]
    calc
      ∫ ω, ‖F t ω‖ ∂ν ≤ ∫ ω, ({ω : ℕ → X | (t : WithTop ℕ) < τ ω}).indicator
          (fun _ ↦ C) ω ∂ν :=
        integral_mono (hstep t).1.norm ((integrable_const C).indicator hAm) hbound
      _ = ν.real {ω | (t : WithTop ℕ) < τ ω} * C := by
        rw [integral_indicator hAm, setIntegral_const, smul_eq_mul]
  rw [← integral_tsum_of_summable_integral_norm (fun t ↦ (hstep t).1) hF_norm]
  simp_rw [(hstep _).2]
  have hdisj_tj : ∀ (t : ℕ), Pairwise
      (Disjoint on fun j : X ↦ {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω t = j}) :=
    fun _ _ _ hab ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)
  have hmeas_tj : ∀ (t : ℕ) (j : X),
      MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω t = j} := fun t j ↦
    ((pathFiltration X).le t _ (hτ.measurableSet_gt t)).inter
      ((measurableSet_singleton j).preimage (measurable_pi_apply t))
  have hrow_abs : ∀ t : ℕ, Summable fun j : X ↦
      ν.real {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} * |f j| := fun t ↦ by
    have hne : ∑' j : X, ν {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} ≠ ⊤ := by
      rw [← measure_iUnion (hdisj_tj t) (hmeas_tj t)]; exact measure_ne_top _ _
    exact ((ennreal_hasSum_toReal hne).summable.mul_right C).of_nonneg_of_le
      (fun _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _))
      fun j ↦ mul_le_mul_of_nonneg_left (hC j) measureReal_nonneg
  have hprod_nn : Summable fun p : ℕ × X ↦
      ν.real {ω | (p.1 : WithTop ℕ) < τ ω ∧ ω p.1 = p.2} * |f p.2| :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg measureReal_nonneg (abs_nonneg _)).2
      ⟨hrow_abs, (hsum.mul_right C).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _)) fun t ↦ by
          have hun : (⋃ j : X, {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω t = j}) =
              {ω | (t : WithTop ℕ) < τ ω} := by ext; simp
          have hsum_enn : ∑' j : X, ν {ω | (t : WithTop ℕ) < τ ω ∧ ω t = j} =
              ν {ω | (t : WithTop ℕ) < τ ω} := by
            rw [← measure_iUnion (hdisj_tj t) (hmeas_tj t), hun]
          have hhs := ennreal_hasSum_toReal (by rw [hsum_enn]; exact measure_ne_top _ _)
          rw [hsum_enn] at hhs
          exact ((hrow_abs t).tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hC j)
            measureReal_nonneg) (hhs.summable.mul_right C)).trans
            (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hhs.tsum_eq.le hC0)⟩
  have hprod : Summable fun p : ℕ × X ↦
      ν.real {ω | (p.1 : WithTop ℕ) < τ ω ∧ ω p.1 = p.2} * f p.2 :=
    Summable.of_norm_bounded hprod_nn fun p ↦ by
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
  rw [← hprod.tsum_comm' (hprod.prod_factor) (hprod.prod_symm.prod_factor)]
  exact tsum_congr fun j ↦ by simp only [occupationVec_apply, tsum_mul_right, ν]

omit [Countable X] in
private lemma measurableSet_stoppedValue_mem {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime (pathFiltration X) τ) (S : Set X) :
    MeasurableSet {ω : ℕ → X | τ ω ≠ ⊤ ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω ∈ S} := by
  have heq : {ω : ℕ → X | τ ω ≠ ⊤ ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω ∈ S} =
      ⋃ t : ℕ, {ω | τ ω = (t : WithTop ℕ) ∧ ω t ∈ S} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases h : τ ω with
    | top => simp
    | coe t =>
      simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, true_and]
      exact ⟨fun hv ↦ ⟨t, rfl, by simpa [stoppedValue_of_eq h] using hv⟩, fun ⟨s, hs, hvs⟩ ↦ by
        obtain rfl := WithTop.coe_inj.1 hs; simpa [stoppedValue_of_eq h] using hvs⟩
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    ((pathFiltration X).le t _ (hτ.measurableSet_eq_of_countable t)).inter
      ((DiscreteMeasurableSpace.forall_measurableSet S).preimage (measurable_pi_apply t))

/-- Countable hitting pairing identity `∑' j, λ_τ^μ(j) f(j) = 𝔼^μ[f(X_τ) I_{τ < ∞}]`
for bounded `f : X → ℝ` (`\label{hitting_op}`). -/
theorem hittingVec_tsum_pairing {μ : PMF X} {P : X → PMF X} {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime (pathFiltration X) τ) {f : X → ℝ} (hf : ∃ C : ℝ, ∀ x : X, |f x| ≤ C) :
    ∑' j : X, hittingVec μ P τ j * f j =
      ∫ ω, (if τ ω ≠ ⊤ then f (stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω) else 0)
        ∂chainLaw μ.toMeasure P := by
  classical
  let ν := chainLaw μ.toMeasure P
  obtain ⟨C₀, hC₀⟩ := hf; let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ x : X, |f x| ≤ C := fun x ↦ (hC₀ x).trans (le_max_left C₀ 0)
  let g : (ℕ → X) → ℝ := fun ω ↦
    if τ ω ≠ ⊤ then f (stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω) else 0
  let E : X → Set (ℕ → X) := fun j ↦
    {ω | τ ω ≠ ⊤ ∧ stoppedValue (fun t (w : ℕ → X) ↦ w t) τ ω = j}
  have hEm : ∀ j : X, MeasurableSet (E j) := fun j ↦ measurableSet_stoppedValue_mem hτ {j}
  have hdisj : Pairwise (Disjoint on E) := fun a b hab ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)
  have hg_meas : Measurable g := by
    intro B hB
    have hpre : g ⁻¹' B = ({ω : ℕ → X | τ ω = ⊤} ∩ {ω | (0 : ℝ) ∈ B}) ∪
        ⋃ t : ℕ, {ω | τ ω = (t : WithTop ℕ)} ∩ ((fun ω ↦ f (ω t)) ⁻¹' B) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, g]
      cases h : τ ω with
      | top => simp
      | coe t =>
        simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ↓reduceIte,
          stoppedValue_of_eq h, WithTop.coe_ne_top, false_and, false_or]
        exact ⟨fun hfB ↦ ⟨t, rfl, hfB⟩,
          fun ⟨s, hts, hfB⟩ ↦ by obtain rfl := WithTop.coe_inj.1 hts; exact hfB⟩
    rw [hpre]
    have htop : MeasurableSet {ω : ℕ → X | τ ω = ⊤} := by
      rw [show {ω : ℕ → X | τ ω = ⊤} = (⋃ t : ℕ, {ω | τ ω = (t : WithTop ℕ)})ᶜ by
        ext ω; simp; cases τ ω <;> simp]
      exact (MeasurableSet.iUnion fun t ↦
        (pathFiltration X).le t _ (hτ.measurableSet_eq_of_countable t)).compl
    refine (htop.inter (by by_cases h0 : (0 : ℝ) ∈ B <;> simp [h0])).union
      (MeasurableSet.iUnion fun t ↦
        ((pathFiltration X).le t _ (hτ.measurableSet_eq_of_countable t)).inter
          (((measurable_of_countable f).comp (measurable_pi_apply t)) hB))
  have hg_int : Integrable g ν :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (ae_of_all ν fun ω ↦ by
      dsimp only [g]; split_ifs with ht
      · simp only [Real.norm_eq_abs]; exact hC _
      · simp [hC0])
  have hun : {ω : ℕ → X | τ ω ≠ ⊤} = ⋃ j : X, E j := by ext ω; simp [E]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω : ℕ → X | τ ω ≠ ⊤})
      fun ω hω ↦ by simp [show τ ω = ⊤ by simpa using hω],
    hun, integral_iUnion hEm hdisj hg_int.integrableOn]
  exact tsum_congr fun j ↦ by
    rw [setIntegral_congr_fun (hEm j) (g := fun _ ↦ f j) fun ω hω ↦ by simp [g, hω.1, hω.2],
      setIntegral_const, smul_eq_mul, hittingVec_apply]

/-- Countable reach-avoid probability via pairing `hittingVec` at `firstHitTime (U ∪ E)` with
`U.indicator 1`. -/
theorem hittingVec_firstHitTime_union_tsum_indicator (μ : PMF X) (P : X → PMF X)
    {U E : Set X} (hUE : Disjoint U E) :
    ∑' j : X, hittingVec μ P (firstHitTime (U ∪ E)) j * U.indicator 1 j =
      (chainLaw μ.toMeasure P).real {ω | firstHitTime U ω < firstHitTime E ω} := by
  have hbd : ∃ C : ℝ, ∀ x : X, |U.indicator (1 : X → ℝ) x| ≤ C := ⟨1, fun x ↦ by
    by_cases hx : x ∈ U <;> simp [hx]⟩
  rw [hittingVec_tsum_pairing (isStoppingTime_firstHitTime (U ∪ E)) hbd]
  let S : Set (ℕ → X) := {ω | firstHitTime (U ∪ E) ω ≠ ⊤ ∧
    stoppedValue (fun t (w : ℕ → X) ↦ w t) (firstHitTime (U ∪ E)) ω ∈ U}
  have hSm : MeasurableSet S := measurableSet_stoppedValue_mem (isStoppingTime_firstHitTime _) U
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

private lemma reachAvoid_step_tsum (P : X → PMF X) {U_forb E : Set X}
    (i : ↥(U_forb ∪ E)ᶜ) (t : ℕ) :
    (chainLaw (Measure.dirac i.1) P).real
        {ω | firstHitTime (U_forb ∪ E) ω = ((t + 1 : ℕ) : WithTop ℕ) ∧ ω (t + 1) ∈ U_forb} =
      ∑' m : ↥(U_forb ∪ E)ᶜ, tabooKernelPow P (U_forb ∪ E)ᶜ t i m *
        ∑' k : ↥U_forb, (P m.1 k.1).toReal := by
  let H := (U_forb ∪ E)ᶜ
  let τ := firstHitTime (U_forb ∪ E)
  have hτ : IsStoppingTime (pathFiltration X) τ := isStoppingTime_firstHitTime (U_forb ∪ E)
  have hdisj_k : Pairwise (Disjoint on fun k : ↥U_forb ↦
      {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = k.1}) :=
    fun a b hab ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hab (Subtype.ext (h1.2.symm.trans h2.2))
  have hmeas_k : ∀ k : ↥U_forb,
      MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = k.1} := fun k ↦
    ((pathFiltration X).le t _ (hτ.measurableSet_gt t)).inter
      ((measurableSet_singleton k.1).preimage (measurable_pi_apply (t + 1)))
  have hun_k : {ω : ℕ → X | τ ω = ((t + 1 : ℕ) : WithTop ℕ) ∧ ω (t + 1) ∈ U_forb} =
      ⋃ k : ↥U_forb, {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = k.1} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hτeq, hk⟩
      have hlt : (t : WithTop ℕ) < τ ω := by
        rw [hτeq]; exact WithTop.coe_lt_coe.2 (Nat.lt_succ_self t)
      exact ⟨⟨ω (t + 1), hk⟩, hlt, rfl⟩
    · rintro ⟨k, hlt, hk⟩
      refine ⟨le_antisymm (firstHitTime_le_iff.2 ⟨t + 1, le_rfl, ?_⟩) ?_, hk ▸ k.2⟩
      · exact hk ▸ Set.mem_union_left E k.2
      · by_cases htop : τ ω = ⊤
        · simp [htop]
        · lift τ ω to ℕ using htop with s
          exact WithTop.coe_le_coe.2 (WithTop.coe_lt_coe.1 hlt)
  have heq_enn : chainLaw (Measure.dirac i.1) P
      {ω | τ ω = ((t + 1 : ℕ) : WithTop ℕ) ∧ ω (t + 1) ∈ U_forb} =
      ∑' k : ↥U_forb, chainLaw (Measure.dirac i.1) P
        {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = k.1} := by
    rw [hun_k, measure_iUnion hdisj_k hmeas_k]
  have hne_k : ∑' k : ↥U_forb, chainLaw (Measure.dirac i.1) P
      {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = k.1} ≠ ⊤ := by
    rw [← heq_enn]; exact measure_ne_top _ _
  rw [measureReal_def, heq_enn, ← (ennreal_hasSum_toReal hne_k).tsum_eq]
  have hinner : ∀ k : ↥U_forb,
      (chainLaw (Measure.dirac i.1) P {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = k.1}).toReal =
        ∑' m : ↥H, tabooKernelPow P H t i m * (P m.1 k.1).toReal := fun k ↦ by
    rw [← measureReal_def]
    have hm := chainLaw_real_inter_eval_succ_tsum (Measure.dirac i.1) P (hτ.measurableSet_gt t) k.1
    have hsub : (∑' m : X, (chainLaw (Measure.dirac i.1) P).real
        ({ω | (t : WithTop ℕ) < τ ω} ∩ {ω | ω t = m}) * transitionMatrix P m k.1) =
        ∑' m : ↥H, tabooKernelPow P H t i m * (P m.1 k.1).toReal := by
      refine (tsum_subtype_eq_of_support_subset (s := H)
        (f := fun m : X ↦ (chainLaw (Measure.dirac i.1) P).real
          ({ω | (t : WithTop ℕ) < τ ω} ∩ {ω | ω t = m}) * transitionMatrix P m k.1)
        ?_).symm.trans (tsum_congr fun m ↦ ?_)
      · rintro m hm_mem; by_contra hmH
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hm_mem
        have hmU : m ∈ U_forb ∪ E := Set.notMem_compl_iff.1 hmH
        have hemp : ({ω : ℕ → X | (t : WithTop ℕ) < τ ω} ∩ {ω | ω t = m}) = ∅ := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and, τ, lt_firstHitTime_iff]
          exact fun h1 h2 ↦ h1 t le_rfl (h2 ▸ hmU)
        exact hm_mem.1 (by simp [hemp])
      · rw [tabooKernelPow_def, chainPointLaw_def, transitionMatrix_apply]; congr 2; ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, τ, lt_firstHitTime_iff, H,
          Set.mem_compl_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
        exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ m.2) (h1 s)
    convert hm.trans hsub using 2
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; rfl
  simp_rw [hinner]
  have hcol_sum : ∀ k : ↥U_forb, Summable fun m : ↥H ↦
      tabooKernelPow P H t i m * (P m.1 k.1).toReal := fun k ↦
    ((summable_prob_eval P i.1 t).comp_injective Subtype.coe_injective).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _) ENNReal.toReal_nonneg)
      fun m ↦ (mul_le_of_le_one_right (tabooKernelPow_nonneg _ _ _ _ _) (by
        simpa [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (P m.1) k.1))).trans
        (tabooKernelPow_le_prob_eval P H t i m)
  have hrow_k : ∀ m : ↥H, Summable fun k : ↥U_forb ↦
      tabooKernelPow P H t i m * (P m.1 k.1).toReal := fun m ↦
    ((summable_pmf_toReal (P m.1)).comp_injective Subtype.coe_injective).mul_left _
  have hprod_k : Summable fun p : ↥U_forb × ↥H ↦
      tabooKernelPow P H t i p.2 * (P p.2.1 p.1.1).toReal :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _)
      ENNReal.toReal_nonneg).2
      ⟨hcol_sum, by
        have hs' : Summable fun k : ↥U_forb ↦ (chainLaw (Measure.dirac i.1) P).real
            {ω | (t : WithTop ℕ) < τ ω ∧ ω (t + 1) = k.1} :=
          (ennreal_hasSum_toReal hne_k).summable
        simpa only [funext fun k ↦ (hinner k).symm, measureReal_def] using hs'⟩
  rw [← hprod_k.tsum_comm' hcol_sum hrow_k]
  exact tsum_congr fun m ↦ tsum_mul_left

private lemma summable_prod_tabooKernelPow_mul_subtype (P : X → PMF X) {U_forb E : Set X}
    (i : ↥(U_forb ∪ E)ᶜ) :
    Summable fun p : ℕ × ↥(U_forb ∪ E)ᶜ ↦
      tabooKernelPow P (U_forb ∪ E)ᶜ p.1 i p.2 * ∑' k : ↥U_forb, (P p.2.1 k.1).toReal := by
  let H := (U_forb ∪ E)ᶜ
  let τ := firstHitTime (U_forb ∪ E)
  have hτ : IsStoppingTime (pathFiltration X) τ := isStoppingTime_firstHitTime (U_forb ∪ E)
  have hne : ∑' t : ℕ, chainLaw (Measure.dirac i.1) P {ω | τ ω = (t : WithTop ℕ) ∧ ω t ∈ U_forb} ≠
      ⊤ := by
    rw [← hittingDist_eq_tsum _ P hτ, hittingDist_def]
    exact measure_ne_top _ _
  have hsum_t : Summable fun t : ℕ ↦
      (chainLaw (Measure.dirac i.1) P).real {ω | τ ω = (t : WithTop ℕ) ∧ ω t ∈ U_forb} :=
    (ennreal_hasSum_toReal hne).summable
  have hsum_m : ∀ t : ℕ, Summable fun m : ↥H ↦
      tabooKernelPow P H t i m * ∑' k : ↥U_forb, (P m.1 k.1).toReal := fun t ↦
    ((summable_prob_eval P i.1 t).comp_injective Subtype.coe_injective).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _)
        (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg))
      fun m ↦ (mul_le_of_le_one_right (tabooKernelPow_nonneg _ _ _ _ _) (by
        have hle1 : ∑' k : ↥U_forb, (P m.1 k.1).toReal ≤ ∑' x : X, (P m.1 x).toReal :=
          ((summable_pmf_toReal (P m.1)).comp_injective Subtype.coe_injective).tsum_le_tsum_of_inj
            Subtype.val Subtype.coe_injective (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)
            (summable_pmf_toReal (P m.1))
        exact hle1.trans_eq (tsum_pmf_toReal (P m.1)))).trans
        (tabooKernelPow_le_prob_eval P H t i m)
  have hsum_t_succ : Summable fun t : ℕ ↦ ∑' m : ↥H,
      tabooKernelPow P H t i m * ∑' k : ↥U_forb, (P m.1 k.1).toReal :=
    ((summable_nat_add_iff 1).2 hsum_t).congr fun t ↦ reachAvoid_step_tsum P i t
  exact (summable_prod_of_nonneg fun p ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _)
    (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)).2 ⟨hsum_m, hsum_t_succ⟩

/-- Countable reach-avoid Green representation on arbitrary `[Countable X]`:
`ℙ^i[τ_{U_forb} < τ_E] = ∑' m : H, G(i, m) (∑' k : U_forb, P(m, k))`. -/
theorem reachAvoid_eq_tsum_greenKernel (P : X → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (i : ↥(U_forb ∪ E)ᶜ) :
    (chainPointLaw P i.1).real {ω | firstHitTime U_forb ω < firstHitTime E ω} =
      ∑' m : ↥(U_forb ∪ E)ᶜ, greenKernel P (U_forb ∪ E)ᶜ i m *
        ∑' k : ↥U_forb, (P m.1 k.1).toReal := by
  let τ := firstHitTime (U_forb ∪ E)
  have hτ : IsStoppingTime (pathFiltration X) τ := isStoppingTime_firstHitTime (U_forb ∪ E)
  rw [chainPointLaw_real_firstHitTime_lt_eq_hittingDist P i.1 hUE, hittingDist_eq_tsum _ P hτ]
  have hne : ∑' t : ℕ, chainLaw (Measure.dirac i.1) P {ω | τ ω = (t : WithTop ℕ) ∧ ω t ∈ U_forb} ≠
      ⊤ := by
    rw [← hittingDist_eq_tsum _ P hτ, hittingDist_def]
    exact measure_ne_top _ _
  rw [← (ennreal_hasSum_toReal hne).tsum_eq]
  have h0 : (chainLaw (Measure.dirac i.1) P).real
      {ω | τ ω = ((0 : ℕ) : WithTop ℕ) ∧ ω 0 ∈ U_forb} = 0 := by
    have hae : ∀ᵐ ω ∂chainPointLaw P i.1, ω 0 = i.1 := by
      rw [chainPointLaw_def, chainLaw_def]
      exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) i.1
    rw [measureReal_def, ← chainPointLaw_def]
    have hnull : chainPointLaw P i.1
        {ω | τ ω = ((0 : ℕ) : WithTop ℕ) ∧ ω 0 ∈ U_forb} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hae)
      intro ω hω h0; exact i.2 (Set.mem_union_left E (by rw [← h0]; exact hω.2))
    rw [hnull, ENNReal.toReal_zero]
  have hsum_t := (ennreal_hasSum_toReal hne).summable
  have hprod_t := summable_prod_tabooKernelPow_mul_subtype P i
  rw [hsum_t.tsum_eq_zero_add]
  simp_rw [← measureReal_def]
  rw [h0, zero_add]
  dsimp only [τ]
  simp_rw [reachAvoid_step_tsum P i]
  rw [← hprod_t.tsum_comm' (hprod_t.prod_factor) (hprod_t.prod_symm.prod_factor)]
  exact tsum_congr fun m ↦ by dsimp only; rw [tsum_mul_right, greenKernel_def]

theorem summable_greenKernel_mul_subtype (P : X → PMF X) (U_forb E : Set X)
    (i : ↥(U_forb ∪ E)ᶜ) :
    Summable fun m : ↥(U_forb ∪ E)ᶜ ↦
      greenKernel P (U_forb ∪ E)ᶜ i m * ∑' k : ↥U_forb, (P m.1 k.1).toReal := by
  have hprod_t := summable_prod_tabooKernelPow_mul_subtype P i
  simpa only [greenKernel_def, ← tsum_mul_right] using
    ((summable_prod_of_nonneg (f := fun p : ↥(U_forb ∪ E)ᶜ × ℕ ↦
      tabooKernelPow P (U_forb ∪ E)ᶜ p.2 i p.1 * ∑' k : ↥U_forb, (P p.1.1 k.1).toReal)
      fun _ ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _)
        (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)).1 hprod_t.prod_symm).2

/-- One-step Markov recursion for countable reach-avoid probabilities:
`ℙ^i[τ_{U_forb} < τ_E] = ∑' k : U_forb, P(i, k) + ∑' j : H, P(i, j) ℙ^j[τ_{U_forb} < τ_E]`. -/
theorem reachAvoid_eq_add_tsum_taboo (P : X → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (i : ↥(U_forb ∪ E)ᶜ) :
    (chainPointLaw P i.1).real {ω | firstHitTime U_forb ω < firstHitTime E ω} =
      (∑' j : ↥(U_forb ∪ E)ᶜ, (P i.1 j.1).toReal *
        (chainPointLaw P j.1).real {ω | firstHitTime U_forb ω < firstHitTime E ω}) +
      ∑' k : ↥U_forb, (P i.1 k.1).toReal := by
  have hm_lt : MeasurableSet {ω : ℕ → X | firstHitTime U_forb ω < firstHitTime E ω} := by
    have heq : {ω : ℕ → X | firstHitTime U_forb ω < firstHitTime E ω} =
        ⋃ t : ℕ, {ω | firstHitTime U_forb ω = (t : WithTop ℕ)} ∩
          {ω | (t : WithTop ℕ) < firstHitTime E ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun h ↦ ?_, fun ⟨t, h1, h2⟩ ↦ h1 ▸ h2⟩
      lift firstHitTime U_forb ω to ℕ using ne_top_of_lt h with t ht
      exact ⟨t, rfl, h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun t ↦
      ((pathFiltration X).le t _
        ((isStoppingTime_firstHitTime U_forb).measurableSet_eq_of_countable t)).inter
        ((pathFiltration X).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t))
  have hae : ∀ᵐ ω ∂chainPointLaw P i.1, ω 0 = i.1 := by
    rw [chainPointLaw_def, chainLaw_def]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) i.1
  have heq : chainPointLaw P i.1 {ω | firstHitTime U_forb ω < firstHitTime E ω} =
      chainPointLaw P i.1 {ω | pathShift 1 ω ∈ {w | firstHitTime U_forb w < firstHitTime E w}} := by
    refine measure_congr (hae.mono fun ω h0 ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    have hiU : ω 0 ∉ U_forb := fun h ↦ i.2 (Set.mem_union_left E (h0 ▸ h))
    have hiE : ω 0 ∉ E := fun h ↦ i.2 (Set.mem_union_right U_forb (h0 ▸ h))
    constructor
    · intro hlt
      lift firstHitTime U_forb ω to ℕ using ne_top_of_lt hlt with t ht
      obtain ⟨htU, hbefU⟩ := firstHitTime_eq_nat_iff.1 ht.symm
      have hbefE := lt_firstHitTime_iff.1 hlt
      cases t with
      | zero => exact False.elim (hiU htU)
      | succ k =>
        have hkU : firstHitTime U_forb (pathShift 1 ω) = (k : WithTop ℕ) :=
          firstHitTime_eq_nat_iff.2 ⟨htU, fun s hs ↦ hbefU (s + 1) (Nat.succ_lt_succ hs)⟩
        have hkE : (k : WithTop ℕ) < firstHitTime E (pathShift 1 ω) :=
          lt_firstHitTime_iff.2 fun s hs ↦ hbefE (s + 1) (Nat.succ_le_succ hs)
        rwa [hkU]
    · intro hlt
      lift firstHitTime U_forb (pathShift 1 ω) to ℕ using ne_top_of_lt hlt with k hk
      obtain ⟨hkU, hbefU⟩ := firstHitTime_eq_nat_iff.1 hk.symm
      have hbefE := lt_firstHitTime_iff.1 hlt
      have htU : firstHitTime U_forb ω = ((k + 1 : ℕ) : WithTop ℕ) :=
        firstHitTime_eq_nat_iff.2 ⟨hkU, fun s hs ↦ by
          cases s with
          | zero => exact hiU
          | succ s => exact hbefU s (Nat.lt_of_succ_lt_succ hs)⟩
      have htE : ((k + 1 : ℕ) : WithTop ℕ) < firstHitTime E ω :=
        lt_firstHitTime_iff.2 fun s hs ↦ by
          cases s with
          | zero => exact hiE
          | succ s => exact hbefE s (Nat.le_of_succ_le_succ hs)
      rwa [htU]
  rw [measureReal_def, heq, ← measureReal_def, chainPointLaw_real_shift_apply P i.1 hm_lt]
  let g : X → ℝ := fun m ↦ (P i.1 m).toReal *
    (chainPointLaw P m).real {w | firstHitTime U_forb w < firstHitTime E w}
  have hg_sum : Summable g := (summable_pmf_toReal (P i.1)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg)
    fun m ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg measureReal_le_one
  have hgU : ∀ k : ↥U_forb, g k.1 = (P i.1 k.1).toReal := fun k ↦ by
    dsimp only [g]
    have hae_k : ∀ᵐ w ∂chainPointLaw P k.1, w 0 = k.1 := by
      rw [chainPointLaw_def, chainLaw_def]
      exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) k.1
    have h1 : chainPointLaw P k.1 {w | firstHitTime U_forb w < firstHitTime E w} = 1 := by
      have hsub : {w : ℕ → X | firstHitTime U_forb w < firstHitTime E w}ᶜ ⊆ {w | w 0 ≠ k.1} := by
        intro w hw h0; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hw
        have h0' : firstHitTime U_forb w = 0 := firstHitTime_eq_zero_of_mem (h0.symm ▸ k.2)
        have hpos : (0 : WithTop ℕ) < firstHitTime E w := by
          rw [← Nat.cast_zero, lt_firstHitTime_iff]
          intro s hs; rw [Nat.le_zero.1 hs, h0]; exact hUE.notMem_of_mem_left k.2
        exact not_lt_of_ge (h0' ▸ hw) hpos
      have hcomp := measure_mono_null hsub (ae_iff.1 hae_k)
      have hc := measure_add_measure_compl hm_lt (μ := chainPointLaw P k.1)
      rw [hcomp, add_zero, measure_univ] at hc; exact hc
    rw [measureReal_def, h1, ENNReal.toReal_one, mul_one]
  have hgE : ∀ e ∈ E, g e = 0 := fun e he ↦ by
    dsimp only [g]
    have hae_e : ∀ᵐ w ∂chainPointLaw P e, w 0 = e := by
      rw [chainPointLaw_def, chainLaw_def]
      exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) e
    have h0 : chainPointLaw P e {w | firstHitTime U_forb w < firstHitTime E w} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hae_e)
      intro w hw h0
      rw [Set.mem_ofPred_eq, firstHitTime_eq_zero_of_mem (A := E) (h0.symm ▸ he)] at hw
      exact not_lt_of_ge bot_le hw
    rw [measureReal_def, h0, ENNReal.toReal_zero, mul_zero]
  classical
  have hpart : g = fun m ↦ (U_forb ∪ E)ᶜ.indicator g m + U_forb.indicator g m := by
    ext m
    by_cases hmH : m ∈ (U_forb ∪ E)ᶜ
    · have hmU : m ∉ U_forb := fun h ↦ hmH (Set.mem_union_left E h)
      rw [Set.indicator_of_mem hmH, Set.indicator_of_notMem hmU, add_zero]
    · simp only [Set.mem_compl_iff, not_not, Set.mem_union] at hmH
      rcases hmH with hmU | hmE
      · simp [hmU]
      · simp [hmE, hUE.notMem_of_mem_right hmE, hgE m hmE]
  have hnn : ∀ m, 0 ≤ g m := fun _ ↦ mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg
  have hsum_H : Summable ((U_forb ∪ E)ᶜ.indicator g) :=
    hg_sum.of_nonneg_of_le (fun m ↦ Set.indicator_nonneg (fun _ _ ↦ hnn _) m) fun m ↦ by
      by_cases hm : m ∈ (U_forb ∪ E)ᶜ
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]; exact hnn m
  have hsum_U : Summable (U_forb.indicator g) :=
    hg_sum.of_nonneg_of_le (fun m ↦ Set.indicator_nonneg (fun _ _ ↦ hnn _) m) fun m ↦ by
      by_cases hm : m ∈ U_forb
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]; exact hnn m
  change ∑' m : X, g m = _
  rw [hpart, hsum_H.tsum_add hsum_U]
  rw [← (_root_.tsum_subtype (U_forb ∪ E)ᶜ g), ← (_root_.tsum_subtype U_forb g)]
  congr 1; exact tsum_congr hgU

end CountableShiftsAndKernels

end Papers.arxiv_2109_03307
