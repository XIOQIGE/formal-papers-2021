module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navjot Singh, Xuanyu Cao, Suhas Diggavi,
   Tamer Basar, "Decentralized Multi-Task Stochastic Optimization With Compressed
   Communications", arXiv:2112.12373, https://arxiv.org/abs/2112.12373. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12373.BanditAlgorithm
public import Papers.arxiv_2112_12373.Problem
public import Papers.arxiv_2112_12373.SampleAlgorithm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Sample-Feedback and Smoothing Discrepancy Counterexamples

Concrete counterexamples under standard Lean axioms establishing three compiled-source
discrepancies in `arXiv:2112.12373v1` on genuine carriers satisfying all standing and local
assumptions (including strict positivity of local costs on the admissible domain):

1. `erratum_m_undirected_fact2b`: undirected edge count `|E|` versus directed edge count
   `2 * |E|` in the primal Lagrangian gradient second-moment bound (`formulation.tex:3,5`,
   `algorithm.tex:6`, `proof.tex:27`, `appendix_oracle.tex:79,102`).
2. `erratum_C_sq_sqrt_typo`: square-root notation discrepancy `C^2 := √(∑ C_{ij}^2)` versus
   `∑ C_{ij}^2` in the dual Lagrangian gradient second-moment bound (`thr_result_sample.tex:28`).
3. `erratum_bandit_smoothing_extraneous_u`: extraneous unit-ball vector factor `u` inside the
   smoothed scalar objective expectation `E_{u ~ U(𝔹)}[φ(x + ζ u) u]`
   (`objective_bandit.tex:5,16`).
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2112_12373

/-! ### 0. Local Geometry, Graph, and Measure Helpers -/

section LocalHelpers

private lemma single0_apply (c : ℝ) : EuclideanSpace.single (0 : Fin 1) c 0 = c := by
  simp [EuclideanSpace.single]

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
    Real.norm_eq_abs, sq_abs]

private lemma norm_single0 (c : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) c‖ = |c| := by
  rw [norm_fin1_eq_abs, single0_apply]

private def dirEdge_k2_equiv : DirEdge (⊤ : SimpleGraph (Fin 2)) ≃ Fin 2 where
  toFun e := e.src
  invFun i := if i = 0 then DirEdge.mk (0, 1) (by decide) else DirEdge.mk (1, 0) (by decide)
  left_inv e := by
    rcases e with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  right_inv i := by fin_cases i <;> rfl

private lemma k2_edgeFinset_card : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide

private lemma k2_dirEdgeCount : dirEdgeCount (⊤ : SimpleGraph (Fin 2)) = 2 := by
  rw [dirEdgeCount_eq_two_mul_card_edgeFinset, k2_edgeFinset_card]

private lemma sum_dirEdge_k2_vec {E : Type*} [AddCommMonoid E]
    (f : DirEdge (⊤ : SimpleGraph (Fin 2)) → E) :
    ∑ e : DirEdge (⊤ : SimpleGraph (Fin 2)), f e =
      f (DirEdge.mk (0, 1) (by decide)) + f (DirEdge.mk (1, 0) (by decide)) := by
  rw [Fintype.sum_equiv dirEdge_k2_equiv _ (fun i ↦
    f (if i = 0 then DirEdge.mk (0, 1) (by decide) else DirEdge.mk (1, 0) (by decide))) (fun e ↦ by
      rcases e with ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)),
    Fin.sum_univ_two]
  rfl

private lemma hasGradientAt_coord0_affine (c b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ c * z 0 + b)
      (EuclideanSpace.single (0 : Fin 1) c) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := c • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hL : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ c * z 0 + b) L x := by
    simpa [L, PiLp.proj_apply, smul_eq_mul] using L.hasFDerivAt.add_const b
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single (0 : Fin 1) c) = L := by
    ext v; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    simp [L, PiLp.proj_apply, smul_eq_mul]
  rwa [hdual]

private lemma convexOn_coord0_affine (s : Set (EuclideanSpace ℝ (Fin 1))) (hs : Convex ℝ s)
    (c b : ℝ) : ConvexOn ℝ s (fun z : EuclideanSpace ℝ (Fin 1) ↦ c * z 0 + b) := by
  refine ⟨hs, fun x _ y _ a b' _ _ hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (calc c * (a * x 0 + b' * y 0) + b
      = c * (a * x 0 + b' * y 0) + (a + b') * b := by rw [hab, one_mul]
    _ = a * (c * x 0 + b) + b' * (c * y 0 + b) := by ring).le

private lemma hasGradientAt_pairAffine (c b : ℝ) (z : PairVec 1) :
    HasGradientAt (fun w : PairVec 1 ↦ c * (w.fst 0 + w.snd 0) + b)
      (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) c, EuclideanSpace.single (0 : Fin 1) c))
      z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p1 : PairVec 1 →L[ℝ] ℝ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let p2 : PairVec 1 →L[ℝ] ℝ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let L : PairVec 1 →L[ℝ] ℝ := c • (p1 + p2)
  have hL : HasFDerivAt (fun w : PairVec 1 ↦ c * (w.fst 0 + w.snd 0) + b) L z :=
    (L.hasFDerivAt (x := z).add_const b).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        simp [L, p1, p2, WithLp.fstL_apply, WithLp.sndL_apply, PiLp.proj_apply]; ring)
  have hdual : InnerProductSpace.toDual ℝ (PairVec 1)
      (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) c, EuclideanSpace.single (0 : Fin 1) c)) =
      L := by
    ext v; rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    change ⟪EuclideanSpace.single (0 : Fin 1) c, v.fst⟫_ℝ +
      ⟪EuclideanSpace.single (0 : Fin 1) c, v.snd⟫_ℝ = L v
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp only [conj_trivial, L, p1, p2, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, PiLp.proj_apply, smul_eq_mul]; ring
  rwa [hdual]

private lemma convexOn_pairAffine (s : Set (PairVec 1)) (hs : Convex ℝ s) (c b : ℝ) :
    ConvexOn ℝ s (fun w : PairVec 1 ↦ c * (w.fst 0 + w.snd 0) + b) := by
  refine ⟨hs, fun z₁ _ z₂ _ a b' _ _ hab ↦ ?_⟩
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  exact (calc c * (a * z₁.fst 0 + b' * z₂.fst 0 + (a * z₁.snd 0 + b' * z₂.snd 0)) + b
      = c * (a * z₁.fst 0 + b' * z₂.fst 0 + (a * z₁.snd 0 + b' * z₂.snd 0)) +
          (a + b') * b := by rw [hab, one_mul]
    _ = a * (c * (z₁.fst 0 + z₁.snd 0) + b) + b' * (c * (z₂.fst 0 + z₂.snd 0) + b) := by ring).le

private lemma norm_pairSingle_sq (c : ℝ) :
    ‖(WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) c,
      EuclideanSpace.single (0 : Fin 1) c) : PairVec 1)‖ ^ 2 = 2 * c ^ 2 := by
  rw [norm_toLp_pairVec_sq, norm_single0, sq_abs]; ring

private lemma iIndep_dirac_singleton {ι Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (m : ι → MeasurableSpace Ω) (ω₀ : Ω) : ProbabilityTheory.iIndep m (Measure.dirac ω₀) := by
  rw [ProbabilityTheory.iIndep_iff]; intro s f _
  by_cases hmem : ∀ i ∈ s, ω₀ ∈ f i
  · exact (Measure.dirac_apply_of_mem (Set.mem_iInter₂.mpr hmem)).trans
      (Finset.prod_eq_one fun i hi ↦ Measure.dirac_apply_of_mem (hmem i hi)).symm
  · push Not at hmem; obtain ⟨i₀, hi₀, hnot⟩ := hmem
    have hnot_inter : ω₀ ∉ ⋂ i ∈ s, f i := fun hx ↦ hnot (Set.mem_iInter₂.mp hx i₀ hi₀)
    have h1 : (Measure.dirac ω₀) (⋂ i ∈ s, f i) = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem hnot_inter]
    refine h1.trans (Finset.prod_eq_zero hi₀ ?_).symm
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnot]

end LocalHelpers

/-! ### 1. Undirected vs. Directed Edge Count (`|E|` vs. `2 * |E|`) -/

section Erratum1Fact2b

/-- Two-node one-dimensional complete-graph problem with strictly positive affine costs
`2 * x 0 + 5` on `closedBall 0 2` and symmetric coupling constraints `u 0 + v 0 + 2 ≤ 0`,
demonstrating that the primal Lagrangian gradient second-moment bound requires the directed
edge count `2 * |E|` rather than the undirected edge count `|E|`. -/
noncomputable def fact2bWitnessProblem :
    MultiTaskProblem 2 1 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Unit) where
  domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2
  sampleLaw _ := Measure.dirac ()
  cost _ x _ := 2 * x 0 + 5
  constr _ u v := u 0 + v 0 + 2
  objectiveBound _ := 2
  constrGradBound _ := 3 / 2
  constrValBound _ := 6

/-- Definitional unfolding of `fact2bWitnessProblem`. -/
theorem fact2bWitnessProblem_def :
    fact2bWitnessProblem =
      { domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2
        sampleLaw := fun _ ↦ Measure.dirac (), cost := fun _ x _ ↦ 2 * x 0 + 5
        constr := fun _ u v ↦ u 0 + v 0 + 2, objectiveBound := fun _ ↦ 2
        constrGradBound := fun _ ↦ 3 / 2, constrValBound := fun _ ↦ 6 } := by rfl

@[simp, grind =] theorem fact2bWitnessProblem_domain :
    fact2bWitnessProblem.domain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by rfl
@[simp, grind =] theorem fact2bWitnessProblem_sampleLaw (i : Fin 2) :
    fact2bWitnessProblem.sampleLaw i = Measure.dirac () := by rfl
@[simp, grind =] theorem fact2bWitnessProblem_cost (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : Unit) : fact2bWitnessProblem.cost i x ξ = 2 * x 0 + 5 := by rfl
@[simp, grind =] theorem fact2bWitnessProblem_constr (e : DirEdge (⊤ : SimpleGraph (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 1)) : fact2bWitnessProblem.constr e u v = u 0 + v 0 + 2 := by rfl
@[simp, grind =] theorem fact2bWitnessProblem_objectiveBound (i : Fin 2) :
    fact2bWitnessProblem.objectiveBound i = 2 := by rfl
@[simp, grind =] theorem fact2bWitnessProblem_constrGradBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) : fact2bWitnessProblem.constrGradBound e = 3 / 2 := by
  rfl
@[simp, grind =] theorem fact2bWitnessProblem_constrValBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) : fact2bWitnessProblem.constrValBound e = 6 := by rfl

/-- Unique global optimizer `(-2, -2)` for `fact2bWitnessProblem`. -/
noncomputable def fact2bWitnessOptimal : PrimalVec 2 1 :=
  stackConst (EuclideanSpace.single (0 : Fin 1) (-2))

/-- Definitional unfolding of `fact2bWitnessOptimal`. -/
theorem fact2bWitnessOptimal_def :
    fact2bWitnessOptimal = stackConst (EuclideanSpace.single (0 : Fin 1) (-2)) := by rfl

@[simp, grind =] theorem fact2bWitnessOptimal_apply (i : Fin 2) :
    fact2bWitnessOptimal i = EuclideanSpace.single (0 : Fin 1) (-2) := by rfl

/-- Deterministic sample-feedback stochastic source initialized at the origin `(0, 0)` on
`fact2bWitnessProblem`. -/
noncomputable def fact2bWitnessSource :
    SampleStochasticSource fact2bWitnessProblem Unit (Measure.dirac ()) Unit where
  prob := Measure.dirac ()
  isProb := Measure.dirac.isProbabilityMeasure
  initRaw _ := stackConst 0
  compSeed _ _ _ := ()
  sample _ _ _ := ()
  initRaw_meas := measurable_const
  initRaw_mem _ _ := by
    rw [fact2bWitnessProblem_domain, stackConst_apply]
    exact Metric.mem_closedBall_self (by positivity)
  compSeed_meas _ _ := measurable_const
  sample_meas _ _ := measurable_const
  compSeed_law _ _ := by simp
  sample_law _ _ := by simp
  indep := iIndep_dirac_singleton _ ()
  costGrad_meas _ := measurable_costGrad_of_continuousOn
    (fun _ ↦ by
      have hsame : ∀ x : EuclideanSpace ℝ (Fin 1),
          gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ 2 * z 0 + 5) x =
            EuclideanSpace.single (0 : Fin 1) 2 :=
        fun x ↦ (hasGradientAt_coord0_affine 2 5 x).gradient
      simp only [fact2bWitnessProblem_cost, hsame]; exact continuous_const.continuousOn)
    (fun _ _ ↦ measurable_of_countable _)

@[simp, grind =] theorem fact2bWitnessSource_prob :
    fact2bWitnessSource.prob = Measure.dirac () := by rfl
@[simp, grind =] theorem fact2bWitnessSource_initRaw (ω : Unit) :
    fact2bWitnessSource.initRaw ω = stackConst 0 := by rfl
@[simp, grind =] theorem fact2bWitnessSource_sample (t : ℕ) (i : Fin 2) (ω : Unit) :
    fact2bWitnessSource.sample t i ω = () := by rfl

private lemma fact2bWitness_valid :
    (∀ i, ∀ x ∈ fact2bWitnessProblem.domain, ∀ ξ, 0 < fact2bWitnessProblem.cost i x ξ) ∧
    IsSymmetricConstr fact2bWitnessProblem ∧ IsRegularProblem fact2bWitnessProblem ∧
    AssumpA1 fact2bWitnessProblem 3 ∧ AssumpA2 fact2bWitnessProblem ∧
    AssumpA3 fact2bWitnessProblem ∧ AssumpA4 fact2bWitnessProblem ∧
    AssumpA5 fact2bWitnessProblem 0 2 ∧ IsOptimal fact2bWitnessProblem fact2bWitnessOptimal ∧
    IsCompressionOp (Measure.dirac ()) (1 / 2) (detScaleComp (EuclideanSpace ℝ (Fin 1)) 1) := by
  have hPos : ∀ i, ∀ x ∈ fact2bWitnessProblem.domain, ∀ ξ,
      0 < fact2bWitnessProblem.cost i x ξ := fun _ x hx _ ↦ by
    rw [fact2bWitnessProblem_domain, Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs] at hx
    rw [fact2bWitnessProblem_cost]; linarith [(abs_le.mp hx).1]
  have hSymm : IsSymmetricConstr fact2bWitnessProblem := fun _ _ _ ↦ by
    simp only [fact2bWitnessProblem_constr]; ring
  have hPairGrad (u v : EuclideanSpace ℝ (Fin 1)) :
      HasGradientAt (fun w : PairVec 1 ↦ w.fst 0 + w.snd 0 + 2)
        (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) 1,
          EuclideanSpace.single (0 : Fin 1) 1)) (WithLp.toLp 2 (u, v)) := by
    simpa using hasGradientAt_pairAffine 1 2 (WithLp.toLp 2 (u, v))
  have hReg : IsRegularProblem fact2bWitnessProblem := by
    refine ⟨fun i ↦ by
        rw [fact2bWitnessProblem_sampleLaw]; exact Measure.dirac.isProbabilityMeasure,
      fun _ _ _ ↦ ?_, fun _ _ x _ ↦ ?_,
      fun _ _ _ ↦ (measurable_of_countable _).aestronglyMeasurable, fun _ u _ v _ ↦ ?_⟩
    · rw [fact2bWitnessProblem_sampleLaw]; exact ⟨measurable_of_countable _, Integrable.of_finite⟩
    · simp only [fact2bWitnessProblem_cost]
      exact (hasGradientAt_coord0_affine 2 5 x).differentiableAt
    · simp only [fact2bWitnessProblem_constr]; exact (hPairGrad u v).differentiableAt
  have hA1 : AssumpA1 fact2bWitnessProblem 3 := by
    refine ⟨⟨0, by rw [fact2bWitnessProblem_domain]; exact mem_closedBall_self (by norm_num)⟩,
      by rw [fact2bWitnessProblem_domain]; exact isClosed_closedBall,
      by rw [fact2bWitnessProblem_domain]; exact convex_closedBall _ _, by norm_num, fun x hx ↦ ?_⟩
    rw [fact2bWitnessProblem_domain, mem_closedBall, dist_zero_right] at hx
    have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; simp only [Nat.cast_ofNat]
    linarith [mul_le_mul hx hsqrt (Real.sqrt_nonneg _) (by norm_num)]
  have hA2 : AssumpA2 fact2bWitnessProblem := by
    refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [fact2bWitnessProblem_domain]; simp only [fact2bWitnessProblem_cost]
      exact convexOn_coord0_affine _ (convex_closedBall _ _) 2 5
    · rw [fact2bWitnessProblem_domain]; simp only [fact2bWitnessProblem_constr]
      simpa using convexOn_pairAffine (pairDomain (Metric.closedBall 0 2))
        (convex_pairDomain (convex_closedBall _ _)) 1 2
  have hA3 : AssumpA3 fact2bWitnessProblem := by
    refine ⟨fun i ↦ by rw [fact2bWitnessProblem_objectiveBound]; norm_num, fun i x _ ↦ ?_,
      fun e ↦ by rw [fact2bWitnessProblem_constrGradBound]; norm_num, fun e u _ v _ ↦ ?_⟩
    · rw [fact2bWitnessProblem_sampleLaw, fact2bWitnessProblem_objectiveBound]
      simp only [fact2bWitnessProblem_cost]; refine ⟨Integrable.of_finite, ?_⟩
      rw [integral_dirac, (hasGradientAt_coord0_affine 2 5 x).gradient, norm_single0]; norm_num
    · rw [fact2bWitnessProblem_constrGradBound]; simp only [fact2bWitnessProblem_constr]
      rw [(hPairGrad u v).gradient, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_pairSingle_sq]
      norm_num
  have hA4 : AssumpA4 fact2bWitnessProblem := by
    refine ⟨fun e ↦ by rw [fact2bWitnessProblem_constrValBound]; norm_num, fun e u hu v hv ↦ ?_⟩
    rw [fact2bWitnessProblem_domain, Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
      at hu hv
    rw [fact2bWitnessProblem_constrValBound, fact2bWitnessProblem_constr]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1, (abs_le.mp hv).1],
      by linarith [(abs_le.mp hu).2, (abs_le.mp hv).2]⟩
  have hA5 : AssumpA5 fact2bWitnessProblem 0 2 :=
    ⟨by norm_num, by rw [fact2bWitnessProblem_domain]⟩
  have hOpt : IsOptimal fact2bWitnessProblem fact2bWitnessOptimal := by
    have hmem : fact2bWitnessOptimal ∈ primalSet fact2bWitnessProblem.domain := fun i ↦ by
      rw [fact2bWitnessProblem_domain, fact2bWitnessOptimal_apply, Metric.mem_closedBall,
        dist_zero_right, norm_single0]; norm_num
    refine ⟨⟨hmem, fun e ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [fact2bWitnessProblem_constr, fact2bWitnessOptimal_apply, fact2bWitnessOptimal_apply,
        single0_apply]; norm_num
    · have hopt_val : expectedCost fact2bWitnessProblem fact2bWitnessOptimal = 2 := by
        simp only [expectedCost_def, expectedNodeCost_def, fact2bWitnessProblem_sampleLaw,
          fact2bWitnessProblem_cost, integral_dirac, fact2bWitnessOptimal_apply, single0_apply,
          Fin.sum_univ_two]; norm_num
      rw [hopt_val, expectedCost_def, Fin.sum_univ_two]
      simp only [expectedNodeCost_def, fact2bWitnessProblem_sampleLaw, fact2bWitnessProblem_cost,
        integral_dirac]
      have h0 := hx.1 0; have h1 := hx.1 1
      rw [fact2bWitnessProblem_domain, Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
        at h0 h1
      linarith [(abs_le.mp h0).1, (abs_le.mp h1).1]
  exact ⟨hPos, hSymm, hReg, hA1, hA2, hA3, hA4, hA5, hOpt,
    isCompressionOp_detScaleComp (by norm_num) (by norm_num) (by norm_num)⟩

/-- Counterexample showing that if `m` is interpreted as the undirected edge count
`G.edgeFinset.card` (`= 1`) rather than the directed edge count `dirEdgeCount G` (`= 2`),
the primal Lagrangian gradient second-moment bound fails strictly at round `1` on
`fact2bWitnessProblem` under all standing assumptions and strictly positive costs. -/
theorem erratum_m_undirected_fact2b :
    (∀ i, ∀ x ∈ fact2bWitnessProblem.domain, ∀ ξ, 0 < fact2bWitnessProblem.cost i x ξ) ∧
    IsSymmetricConstr fact2bWitnessProblem ∧ IsRegularProblem fact2bWitnessProblem ∧
    AssumpA1 fact2bWitnessProblem 3 ∧ AssumpA2 fact2bWitnessProblem ∧
    AssumpA3 fact2bWitnessProblem ∧ AssumpA4 fact2bWitnessProblem ∧
    AssumpA5 fact2bWitnessProblem 0 2 ∧ IsOptimal fact2bWitnessProblem fact2bWitnessOptimal ∧
    IsCompressionOp (Measure.dirac ()) (1 / 2) (detScaleComp (EuclideanSpace ℝ (Fin 1)) 1) ∧
    (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 ∧
    dirEdgeCount (⊤ : SimpleGraph (Fin 2)) = 2 ∧
    ((1 + ((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ)) *
      (gradNormSqSum fact2bWitnessProblem +
        constrLipMax fact2bWitnessProblem ^ 2 *
          ∫ ω, ‖sampleDualState fact2bWitnessProblem
            (detScaleComp (EuclideanSpace ℝ (Fin 1)) 1) fact2bWitnessSource 1 1 1 ω‖ ^ 2
            ∂fact2bWitnessSource.prob)) <
      ∫ ω, ‖primalGradL fact2bWitnessProblem (fun i ↦ fact2bWitnessSource.sample 1 i ω)
        (samplePrimalState fact2bWitnessProblem (detScaleComp (EuclideanSpace ℝ (Fin 1)) 1)
          fact2bWitnessSource 1 1 1 ω)
        (sampleDualState fact2bWitnessProblem (detScaleComp (EuclideanSpace ℝ (Fin 1)) 1)
          fact2bWitnessSource 1 1 1 ω)‖ ^ 2 ∂fact2bWitnessSource.prob := by
  let C := detScaleComp (EuclideanSpace ℝ (Fin 1)) 1
  have hDual1 (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
      sampleDualState fact2bWitnessProblem C fact2bWitnessSource 1 1 1 () e = 2 := by
    rw [sampleDualState_succ, sampleDualState_zero, samplePrimalState_zero_eq_rawState,
      sampleRawState_zero]; simp [dualGradL_apply]
  have hDualNorm :
      ‖sampleDualState fact2bWitnessProblem C fact2bWitnessSource 1 1 1 ()‖ ^ 2 = 8 := by
    rw [PiLp.norm_sq_eq_of_L2, sum_dirEdge_k2_vec]; simp_rw [hDual1, Real.norm_eq_abs]; norm_num
  have hConstrLip : constrLipMax fact2bWitnessProblem = 3 / 2 := by
    let e₀ : DirEdge (⊤ : SimpleGraph (Fin 2)) := DirEdge.mk (0, 1) (by decide)
    refine le_antisymm ?_ (by
      simpa [fact2bWitnessProblem_constrGradBound] using le_constrLipMax fact2bWitnessProblem e₀)
    rw [constrLipMax_def]; split_ifs
    · exact Finset.sup'_le _ _ fun e _ ↦ by rw [fact2bWitnessProblem_constrGradBound]
    · norm_num
  have hGradSq : gradNormSqSum fact2bWitnessProblem = 8 := by
    rw [gradNormSqSum_def, Fin.sum_univ_two, fact2bWitnessProblem_objectiveBound,
      fact2bWitnessProblem_objectiveBound]; norm_num
  have hPrimalNorm :
      ‖primalGradL fact2bWitnessProblem (fun i ↦ fact2bWitnessSource.sample 1 i ())
        (samplePrimalState fact2bWitnessProblem C fact2bWitnessSource 1 1 1 ())
        (sampleDualState fact2bWitnessProblem C fact2bWitnessSource 1 1 1 ())‖ ^ 2 = 72 := by
    let x1 := samplePrimalState fact2bWitnessProblem C fact2bWitnessSource 1 1 1 ()
    let l1 := sampleDualState fact2bWitnessProblem C fact2bWitnessSource 1 1 1 ()
    have hcoord (i : Fin 2) :
        primalGradL fact2bWitnessProblem (fun j ↦ fact2bWitnessSource.sample 1 j ()) x1 l1 i =
          EuclideanSpace.single (0 : Fin 1) 6 := by
      rw [primalGradL_apply]
      have hgcost :
          gradient (fun u ↦ fact2bWitnessProblem.cost i u (fact2bWitnessSource.sample 1 i ()))
            (x1 i) = EuclideanSpace.single (0 : Fin 1) 2 := by
        simp only [fact2bWitnessProblem_cost]
        exact (hasGradientAt_coord0_affine 2 5 (x1 i)).gradient
      have hg1 (b : ℝ) : gradient (fun u : EuclideanSpace ℝ (Fin 1) ↦ 1 * u 0 + b) (x1 i) =
          EuclideanSpace.single (0 : Fin 1) 1 := (hasGradientAt_coord0_affine 1 b (x1 i)).gradient
      have hsrc (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
          gradient (fun u ↦ fact2bWitnessProblem.constr e u (x1 e.dst)) (x1 i) =
            EuclideanSpace.single (0 : Fin 1) 1 := by
        simpa [fact2bWitnessProblem_constr, add_assoc] using hg1 ((x1 e.dst) 0 + 2)
      have hdst (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
          gradient (fun v ↦ fact2bWitnessProblem.constr e (x1 e.src) v) (x1 i) =
            EuclideanSpace.single (0 : Fin 1) 1 := by
        rw [show (fun v ↦ fact2bWitnessProblem.constr e (x1 e.src) v) =
            fun v ↦ 1 * v 0 + ((x1 e.src) 0 + 2) from funext fun v ↦ by
          rw [fact2bWitnessProblem_constr]; ring]
        exact hg1 _
      rw [hgcost]; simp_rw [hsrc, hdst]; dsimp only [l1]; simp_rw [hDual1]
      rw [sum_dirEdge_k2_vec, sum_dirEdge_k2_vec]
      fin_cases i <;> ext k <;> fin_cases k <;> simp [EuclideanSpace.single] <;> norm_num
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖primalGradL fact2bWitnessProblem _ x1 l1 0‖ ^ 2 +
      ‖primalGradL fact2bWitnessProblem _ x1 l1 1‖ ^ 2 = 72
    rw [hcoord 0, hcoord 1, norm_single0]; norm_num
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := fact2bWitness_valid
  refine ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, k2_edgeFinset_card, k2_dirEdgeCount, ?_⟩
  rw [fact2bWitnessSource_prob, integral_dirac, integral_dirac, k2_edgeFinset_card, hGradSq,
    hConstrLip, hDualNorm, hPrimalNorm]; norm_num

end Erratum1Fact2b

/-! ### 2. Square-Root Notation Discrepancy in `C^2` -/

section Erratum2CSqTypo

/-- Two-node two-dimensional quadratically constrained quadratic program with strictly positive
local costs `‖x‖^2 + ⟪witnessSlopeVec, x⟫ + 1` on `closedBall 0 2` and pairwise constraint
`‖u - v‖^2 - 1 ≤ 0`. -/
noncomputable def cSqTypoProblem :
    MultiTaskProblem 2 2 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Unit) where
  domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  sampleLaw _ := Measure.dirac ()
  cost _ x _ := ‖x‖ ^ 2 + ⟪witnessSlopeVec, x⟫_ℝ + 1
  constr _ u v := ‖u - v‖ ^ 2 - 1
  objectiveBound _ := 5
  constrGradBound _ := 12
  constrValBound _ := 15

/-- Definitional unfolding of `cSqTypoProblem`. -/
theorem cSqTypoProblem_def :
    cSqTypoProblem =
      { domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
        sampleLaw := fun _ ↦ Measure.dirac ()
        cost := fun _ x _ ↦ ‖x‖ ^ 2 + ⟪witnessSlopeVec, x⟫_ℝ + 1
        constr := fun _ u v ↦ ‖u - v‖ ^ 2 - 1, objectiveBound := fun _ ↦ 5
        constrGradBound := fun _ ↦ 12, constrValBound := fun _ ↦ 15 } := by rfl

@[simp, grind =] theorem cSqTypoProblem_domain :
    cSqTypoProblem.domain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by rfl
@[simp, grind =] theorem cSqTypoProblem_sampleLaw (i : Fin 2) :
    cSqTypoProblem.sampleLaw i = Measure.dirac () := by rfl
@[simp, grind =] theorem cSqTypoProblem_cost (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (ξ : Unit) : cSqTypoProblem.cost i x ξ = ‖x‖ ^ 2 + ⟪witnessSlopeVec, x⟫_ℝ + 1 := by rfl
@[simp, grind =] theorem cSqTypoProblem_constr (e : DirEdge (⊤ : SimpleGraph (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : cSqTypoProblem.constr e u v = ‖u - v‖ ^ 2 - 1 := by rfl
@[simp, grind =] theorem cSqTypoProblem_objectiveBound (i : Fin 2) :
    cSqTypoProblem.objectiveBound i = 5 := by rfl
@[simp, grind =] theorem cSqTypoProblem_constrGradBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) : cSqTypoProblem.constrGradBound e = 12 := by rfl
@[simp, grind =] theorem cSqTypoProblem_constrValBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) : cSqTypoProblem.constrValBound e = 15 := by rfl

private lemma norm_witnessSlopeVec_aux : ‖witnessSlopeVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1; norm_num

private lemma hasGradientAt_cSqTypo_cost (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ ‖z‖ ^ 2 + ⟪witnessSlopeVec, z⟫_ℝ + 1)
      ((2 : ℝ) • x + witnessSlopeVec) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪witnessSlopeVec, z⟫_ℝ)
      (innerSL ℝ witnessSlopeVec) x := (innerSL ℝ witnessSlopeVec).hasFDerivAt
  exact ((h1.add h2).add_const (1 : ℝ)).congr_fderiv (by ext w; simp [two_smul])

private lemma cSqTypoProblem_valid :
    (∀ i, ∀ x ∈ cSqTypoProblem.domain, ∀ ξ, 0 < cSqTypoProblem.cost i x ξ) ∧
    IsSymmetricConstr cSqTypoProblem ∧ IsRegularProblem cSqTypoProblem ∧
    AssumpA1 cSqTypoProblem 3 ∧ AssumpA2 cSqTypoProblem ∧
    AssumpA3 cSqTypoProblem ∧ AssumpA4 cSqTypoProblem ∧
    AssumpA5 cSqTypoProblem 0 2 ∧ IsOptimal cSqTypoProblem qcqpWitnessOptimal ∧
    IsCompressionOp (uniformFinMeasure 2) (1 / 2) (randCoordComp 2) := by
  have hcomp_sq (x : EuclideanSpace ℝ (Fin 2)) :
      ‖x‖ ^ 2 + ⟪witnessSlopeVec, x⟫_ℝ + 1 = ‖x + (1 / 2 : ℝ) • witnessSlopeVec‖ ^ 2 + 3 / 4 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), norm_witnessSlopeVec_aux, mul_one,
      inner_smul_right, real_inner_comm x witnessSlopeVec]; ring
  obtain ⟨_, hRegQ, hA1Q, hA2Q, hA3Q, hA4Q, hA5Q, _, hCompQ⟩ := qcqpWitnessProblem_joint_witness
  have hdomQ {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ cSqTypoProblem.domain) :
      z ∈ qcqpWitnessProblem.domain := by
    rwa [cSqTypoProblem_domain, ← qcqpWitnessProblem_domain] at hz
  have hPos : ∀ i, ∀ x ∈ cSqTypoProblem.domain, ∀ ξ, 0 < cSqTypoProblem.cost i x ξ :=
    fun _ x _ _ ↦ by
      rw [cSqTypoProblem_cost, hcomp_sq]; nlinarith [sq_nonneg ‖x + (1 / 2 : ℝ) • witnessSlopeVec‖]
  have hSymm : IsSymmetricConstr cSqTypoProblem := fun _ u v ↦ by
    simp only [cSqTypoProblem_constr]; rw [norm_sub_rev]
  have hReg : IsRegularProblem cSqTypoProblem := by
    refine ⟨fun i ↦ by rw [cSqTypoProblem_sampleLaw]; exact Measure.dirac.isProbabilityMeasure,
      fun i _ _ ↦ ?_, fun _ _ x _ ↦ ?_,
      fun _ _ _ ↦ (measurable_of_countable _).aestronglyMeasurable, fun e u hu v hv ↦ ?_⟩
    · rw [cSqTypoProblem_sampleLaw]; exact ⟨measurable_of_countable _, Integrable.of_finite⟩
    · simp only [cSqTypoProblem_cost]; exact (hasGradientAt_cSqTypo_cost x).differentiableAt
    · simpa only [cSqTypoProblem_constr, qcqpWitnessProblem_constr] using
        hRegQ.2.2.2.2 e u (hdomQ hu) v (hdomQ hv)
  have hdom_eq : cSqTypoProblem.domain = qcqpWitnessProblem.domain := by
    rw [cSqTypoProblem_domain, qcqpWitnessProblem_domain]
  have hA1 : AssumpA1 cSqTypoProblem 3 := ⟨hdom_eq ▸ hA1Q.1, hdom_eq ▸ hA1Q.2.1,
    hdom_eq ▸ hA1Q.2.2.1, hA1Q.2.2.2.1, fun x hx ↦ hA1Q.2.2.2.2 x (hdomQ hx)⟩
  have hA2 : AssumpA2 cSqTypoProblem := by
    refine ⟨fun i ξ ↦ ⟨by rw [cSqTypoProblem_domain]; exact convex_closedBall _ _,
        fun x hx y hy a b ha hb hab ↦ ?_⟩, fun e ↦ ?_⟩
    · have hq := (hA2Q.1 i ξ).2 (hdomQ hx) (hdomQ hy) ha hb hab
      simp only [cSqTypoProblem_cost, qcqpWitnessProblem_cost, smul_eq_mul] at hq ⊢; linarith
    · simpa only [cSqTypoProblem_domain, cSqTypoProblem_constr, qcqpWitnessProblem_domain,
        qcqpWitnessProblem_constr] using hA2Q.2 e
  have hA3 : AssumpA3 cSqTypoProblem := by
    refine ⟨fun i ↦ by rw [cSqTypoProblem_objectiveBound]; norm_num, fun i x hx ↦ ?_,
      fun e ↦ by rw [cSqTypoProblem_constrGradBound]; norm_num, fun e u hu v hv ↦ ?_⟩
    · rw [cSqTypoProblem_domain, Metric.mem_closedBall, dist_zero_right] at hx
      rw [cSqTypoProblem_sampleLaw, cSqTypoProblem_objectiveBound]; simp only [cSqTypoProblem_cost]
      refine ⟨Integrable.of_finite, ?_⟩
      rw [integral_dirac, (hasGradientAt_cSqTypo_cost x).gradient]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_witnessSlopeVec_aux]
        linarith)) 2
    · simpa only [cSqTypoProblem_constr, cSqTypoProblem_constrGradBound,
        qcqpWitnessProblem_constr, qcqpWitnessProblem_constrGradBound] using
        hA3Q.2.2.2 e u (hdomQ hu) v (hdomQ hv)
  have hA4 : AssumpA4 cSqTypoProblem := by
    refine ⟨fun e ↦ by rw [cSqTypoProblem_constrValBound]; norm_num, fun e u hu v hv ↦ ?_⟩
    simpa only [cSqTypoProblem_constr, cSqTypoProblem_constrValBound,
      qcqpWitnessProblem_constr, qcqpWitnessProblem_constrValBound] using
      hA4Q.2 e u (hdomQ hu) v (hdomQ hv)
  have hA5 : AssumpA5 cSqTypoProblem 0 2 := ⟨hA5Q.1, by rw [hdom_eq]; exact hA5Q.2⟩
  have hOpt : IsOptimal cSqTypoProblem qcqpWitnessOptimal := by
    have hxStar_mem : qcqpWitnessOptimal ∈ primalSet cSqTypoProblem.domain := fun i ↦ by
      rw [cSqTypoProblem_domain, qcqpWitnessOptimal_apply, Metric.mem_closedBall, dist_zero_right,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_witnessSlopeVec_aux]
      norm_num
    refine ⟨⟨hxStar_mem, fun e ↦ ?_⟩, fun x _ ↦ ?_⟩
    · rw [cSqTypoProblem_constr, qcqpWitnessOptimal_apply, qcqpWitnessOptimal_apply, sub_self,
        norm_zero]; norm_num
    · have hexp (z : PrimalVec 2 2) : expectedCost cSqTypoProblem z =
          ∑ i : Fin 2, (‖z i + (1 / 2 : ℝ) • witnessSlopeVec‖ ^ 2 + 3 / 4) := by
        simp only [expectedCost_def, expectedNodeCost_def, cSqTypoProblem_sampleLaw,
          cSqTypoProblem_cost, integral_dirac, hcomp_sq]
      rw [hexp qcqpWitnessOptimal, hexp x]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show qcqpWitnessOptimal i + (1 / 2 : ℝ) • witnessSlopeVec = 0 by
        rw [qcqpWitnessOptimal_apply]; abel, norm_zero]
      nlinarith [sq_nonneg ‖x i + (1 / 2 : ℝ) • witnessSlopeVec‖]
  exact ⟨hPos, hSymm, hReg, hA1, hA2, hA3, hA4, hA5, hOpt, hCompQ⟩

/-- Antipodal boundary initial iterate `(2 • witnessSlopeVec, -(2 • witnessSlopeVec))` maximizing
initial pairwise constraint violation on `cSqTypoProblem`. -/
noncomputable def cSqTypoInit : PrimalVec 2 2 :=
  WithLp.toLp 2 ![((2 : ℝ) • witnessSlopeVec), -((2 : ℝ) • witnessSlopeVec)]

/-- Definitional unfolding of `cSqTypoInit`. -/
theorem cSqTypoInit_def :
    cSqTypoInit = WithLp.toLp 2 ![((2 : ℝ) • witnessSlopeVec), -((2 : ℝ) • witnessSlopeVec)] := by
  rfl

@[simp, grind =] theorem cSqTypoInit_zero : cSqTypoInit 0 = (2 : ℝ) • witnessSlopeVec := by rfl
@[simp, grind =] theorem cSqTypoInit_one : cSqTypoInit 1 = -((2 : ℝ) • witnessSlopeVec) := by rfl

private lemma cSqTypoInit_mem : cSqTypoInit ∈ primalSet cSqTypoProblem.domain := by
  intro i; rw [cSqTypoProblem_domain, Metric.mem_closedBall, dist_zero_right]
  fin_cases i <;> dsimp
  · rw [cSqTypoInit_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      norm_witnessSlopeVec_aux]; norm_num
  · rw [cSqTypoInit_one, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      norm_witnessSlopeVec_aux]; norm_num

/-- Canonical product-measure `SampleStochasticSource` on `cSqTypoProblem` with randomized
coordinate compression `randCoordComp 2` and deterministic initialization at `cSqTypoInit`. -/
noncomputable def cSqTypoSource :
    SampleStochasticSource cSqTypoProblem (Fin 2) (uniformFinMeasure 2)
      (CanonicalSampleSpace cSqTypoProblem (Fin 2)) :=
  let _ : IsProbabilityMeasure (uniformFinMeasure 2) := cSqTypoProblem_valid.2.2.2.2.2.2.2.2.2.1
  let _ := isProbabilityMeasure_canonicalCoordMeasure cSqTypoProblem (uniformFinMeasure 2)
    (Measure.dirac ⟨cSqTypoInit, cSqTypoInit_mem⟩) cSqTypoProblem_valid.2.2.1.1
  { prob := Measure.infinitePi (canonicalCoordMeasure cSqTypoProblem (uniformFinMeasure 2)
      (Measure.dirac ⟨cSqTypoInit, cSqTypoInit_mem⟩))
    isProb := inferInstance, initRaw _ := cSqTypoInit
    compSeed t i ω := (ω (some (t, Sum.inl i))).down
    sample t i ω := (ω (some (t, Sum.inr i))).down
    initRaw_meas := measurable_const, initRaw_mem _ := cSqTypoInit_mem
    compSeed_meas t i := measurable_down.comp (measurable_pi_apply (some (t, Sum.inl i)))
    sample_meas t i := measurable_down.comp (measurable_pi_apply (some (t, Sum.inr i)))
    compSeed_law t i := by
      rw [show (fun ω : CanonicalSampleSpace cSqTypoProblem (Fin 2) ↦
          (ω (some (t, Sum.inl i))).down) =
          (ULift.down : CanonicalSampleCoord cSqTypoProblem (Fin 2) (some (t, Sum.inl i)) →
            Fin 2) ∘ (fun ω ↦ ω (some (t, Sum.inl i))) from rfl,
        ← Measure.map_map (measurable_down (α := Fin 2)) (measurable_pi_apply _),
        Measure.infinitePi_map_eval _ (some (t, Sum.inl i)), canonicalCoordMeasure_inl,
        Measure.map_map (measurable_down (α := Fin 2)) (measurable_up (α := Fin 2))]
      exact Measure.map_id
    sample_law t i := by
      rw [show (fun ω : CanonicalSampleSpace cSqTypoProblem (Fin 2) ↦
          (ω (some (t, Sum.inr i))).down) =
          (ULift.down : CanonicalSampleCoord cSqTypoProblem (Fin 2) (some (t, Sum.inr i)) →
            Unit) ∘ (fun ω ↦ ω (some (t, Sum.inr i))) from rfl,
        ← Measure.map_map (measurable_down (α := Unit)) (measurable_pi_apply _),
        Measure.infinitePi_map_eval _ (some (t, Sum.inr i)), canonicalCoordMeasure_inr,
        Measure.map_map (measurable_down (α := Unit)) (measurable_up (α := Unit))]
      exact Measure.map_id
    indep := by
      have hpi := ProbabilityTheory.iIndepFun_infinitePi
        (P := canonicalCoordMeasure cSqTypoProblem (uniformFinMeasure 2)
          (Measure.dirac ⟨cSqTypoInit, cSqTypoInit_mem⟩))
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
      refine ProbabilityTheory.iIndep_of_iIndep_of_le hpi.iIndep fun k ↦ ?_
      rcases k with _ | ⟨t, i | i⟩
      · rw [sampleNoiseSigma_none]
        exact (@measurable_const (PrimalVec 2 2) (CanonicalSampleSpace cSqTypoProblem (Fin 2))
          inferInstance (MeasurableSpace.comap (fun ω ↦ ω none) inferInstance) cSqTypoInit).comap_le
      · rw [sampleNoiseSigma_inl]; exact MeasurableSpace.comap_comp.symm.trans_le
          (MeasurableSpace.comap_mono (measurable_down (α := Fin 2)).comap_le)
      · rw [sampleNoiseSigma_inr]; exact MeasurableSpace.comap_comp.symm.trans_le
          (MeasurableSpace.comap_mono (measurable_down (α := Unit)).comap_le)
    costGrad_meas i := measurable_costGrad_of_continuousOn
      (fun ξ ↦ by
        rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
            gradient (fun z ↦ cSqTypoProblem.cost i z ξ) x) =
            fun x ↦ (2 : ℝ) • x + witnessSlopeVec from funext fun x ↦ by
          simp only [cSqTypoProblem_cost]; exact (hasGradientAt_cSqTypo_cost x).gradient]
        exact ((continuous_id.const_smul (2 : ℝ)).add continuous_const).continuousOn)
      (fun _ _ ↦ measurable_of_countable _) }

@[simp, grind =] theorem cSqTypoSource_initRaw
    (ω : CanonicalSampleSpace cSqTypoProblem (Fin 2)) :
    cSqTypoSource.initRaw ω = cSqTypoInit := by rfl

/-- Counterexample showing that defining `C^2` with an extraneous square root `√(∑ C_{ij}^2)`
instead of `constrValNormSq P = ∑ C_{ij}^2` strictly violates the dual Lagrangian gradient
second-moment bound at round `0` on `cSqTypoProblem` for every step-size pair `(η, δ)`. -/
theorem erratum_C_sq_sqrt_typo (η δ : ℝ) :
    (∀ i, ∀ x ∈ cSqTypoProblem.domain, ∀ ξ, 0 < cSqTypoProblem.cost i x ξ) ∧
    IsSymmetricConstr cSqTypoProblem ∧ IsRegularProblem cSqTypoProblem ∧
    AssumpA1 cSqTypoProblem 3 ∧ AssumpA2 cSqTypoProblem ∧
    AssumpA3 cSqTypoProblem ∧ AssumpA4 cSqTypoProblem ∧
    AssumpA5 cSqTypoProblem 0 2 ∧ IsOptimal cSqTypoProblem qcqpWitnessOptimal ∧
    IsCompressionOp (uniformFinMeasure 2) (1 / 2) (randCoordComp 2) ∧
    2 * Real.sqrt (constrValNormSq cSqTypoProblem) +
      2 * δ ^ 2 * η ^ 2 *
        ∫ ω, ‖sampleDualState cSqTypoProblem (randCoordComp 2) cSqTypoSource η δ 0 ω‖ ^ 2
          ∂cSqTypoSource.prob <
      ∫ ω, ‖dualGradL cSqTypoProblem δ η
        (samplePrimalState cSqTypoProblem (randCoordComp 2) cSqTypoSource η δ 0 ω)
        (sampleDualState cSqTypoProblem (randCoordComp 2) cSqTypoSource η δ 0 ω)‖ ^ 2
        ∂cSqTypoSource.prob := by
  have _ : IsProbabilityMeasure cSqTypoSource.prob := cSqTypoSource.isProb
  have hCsq : constrValNormSq cSqTypoProblem = 450 := by
    rw [constrValNormSq_def, sum_dirEdge_k2_vec, cSqTypoProblem_constrValBound,
      cSqTypoProblem_constrValBound]; norm_num
  have hDualInt :
      ∫ ω, ‖sampleDualState cSqTypoProblem (randCoordComp 2) cSqTypoSource η δ 0 ω‖ ^ 2
        ∂cSqTypoSource.prob = 0 := by simp [sampleDualState_zero]
  have hGradSq : ‖constrVec cSqTypoProblem cSqTypoInit‖ ^ 2 = 450 := by
    rw [PiLp.norm_sq_eq_of_L2, sum_dirEdge_k2_vec]
    simp only [constrVec_apply, Real.norm_eq_abs, sq_abs, DirEdge.src_mk, DirEdge.dst_mk,
      cSqTypoProblem_constr, cSqTypoInit_zero, cSqTypoInit_one]
    rw [show (2 : ℝ) • witnessSlopeVec - -((2 : ℝ) • witnessSlopeVec) =
        (4 : ℝ) • witnessSlopeVec by module,
      show -((2 : ℝ) • witnessSlopeVec) - (2 : ℝ) • witnessSlopeVec =
        -((4 : ℝ) • witnessSlopeVec) by module,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_witnessSlopeVec_aux]
    norm_num
  have hLHS : 2 * Real.sqrt (constrValNormSq cSqTypoProblem) < 450 := by
    rw [hCsq]; linarith [show Real.sqrt 450 < 22 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  have hRHS :
      ∫ ω, ‖dualGradL cSqTypoProblem δ η
        (samplePrimalState cSqTypoProblem (randCoordComp 2) cSqTypoSource η δ 0 ω)
        (sampleDualState cSqTypoProblem (randCoordComp 2) cSqTypoSource η δ 0 ω)‖ ^ 2
        ∂cSqTypoSource.prob = 450 := by
    have hpt (ω : CanonicalSampleSpace cSqTypoProblem (Fin 2)) :
        ‖dualGradL cSqTypoProblem δ η
          (samplePrimalState cSqTypoProblem (randCoordComp 2) cSqTypoSource η δ 0 ω)
          (sampleDualState cSqTypoProblem (randCoordComp 2) cSqTypoSource η δ 0 ω)‖ ^ 2 = 450 := by
      rw [sampleDualState_zero, samplePrimalState_zero_eq_rawState, sampleRawState_zero,
        cSqTypoSource_initRaw, dualGradL_def, smul_zero, sub_zero, hGradSq]
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := cSqTypoProblem_valid
  refine ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, ?_⟩
  rw [hDualInt, mul_zero, add_zero, hRHS]; exact hLHS

end Erratum2CSqTypo

/-! ### 3. Extraneous Vector Factor `u` in Uniform Ball Smoothing -/

section Erratum3BanditSmoothing

/-- Strictly positive affine test function `φ(x) = x 0 + 5` on `closedBall 0 3` in `ℝ^1`
witnessing the constant-expectation collapse caused by an extraneous vector factor `u` inside
uniform ball smoothing. -/
def banditSmoothBugFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 + 5

/-- Definitional unfolding of `banditSmoothBugFun`. -/
theorem banditSmoothBugFun_def :
    banditSmoothBugFun = fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + 5 := by rfl

@[simp, grind =] theorem banditSmoothBugFun_apply (x : EuclideanSpace ℝ (Fin 1)) :
    banditSmoothBugFun x = x 0 + 5 := by rfl

/-- Vector-valued expectation `E_{u ~ U(𝔹)}[φ(x + ζ • u) • u]` carrying an extraneous vector
factor `u` inside the integrand. -/
noncomputable def banditSmoothExtraneousU (ζ : ℝ) (φ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ∫ u, φ (x + ζ • u) • u ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1

/-- Definitional unfolding of `banditSmoothExtraneousU`. -/
theorem banditSmoothExtraneousU_def (ζ : ℝ) (φ : EuclideanSpace ℝ (Fin 1) → ℝ) :
    banditSmoothExtraneousU ζ φ =
      fun x ↦ ∫ u, φ (x + ζ • u) • u ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rfl

@[simp, grind =] theorem banditSmoothExtraneousU_apply (ζ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    banditSmoothExtraneousU ζ φ x =
      ∫ u, φ (x + ζ • u) • u ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 := by rfl

/-- Counterexample in dimension `1` with `φ(x) = x 0 + 5` (strictly positive on
`closedBall 0 3`) and smoothing radius `ζ = 1`: the vector expectation `E[φ(x + u) • u]` over
the unit ball is independent of `x` and has identically zero Fréchet derivative, whereas the
spherical boundary integral `(d / ζ) • E_{u ~ U(𝕊)}[φ(x + ζ u) • u]` equals the nonzero
gradient `EuclideanSpace.single 0 1` of scalar `ballSmoothedFun`. -/
theorem erratum_bandit_smoothing_extraneous_u :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3, 0 < banditSmoothBugFun x) ∧
    ConvexOn ℝ Set.univ banditSmoothBugFun ∧ Continuous banditSmoothBugFun ∧
    (∀ x y : EuclideanSpace ℝ (Fin 1),
      banditSmoothExtraneousU 1 banditSmoothBugFun x =
        banditSmoothExtraneousU 1 banditSmoothBugFun y) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (banditSmoothExtraneousU 1 banditSmoothBugFun) x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      ((1 : ℝ) / 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        banditSmoothBugFun (x + (1 : ℝ) • (u : EuclideanSpace ℝ (Fin 1))) •
          (u : EuclideanSpace ℝ (Fin 1))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
        EuclideanSpace.single (0 : Fin 1) 1) ∧
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      gradient (NonsmoothOptimization.ballSmoothedFun 1 banditSmoothBugFun) x =
        EuclideanSpace.single (0 : Fin 1) 1) := by
  have hpos : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3,
      0 < banditSmoothBugFun x := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs] at hx
    rw [banditSmoothBugFun_apply]; linarith [(abs_le.mp hx).1]
  have hcont : Continuous banditSmoothBugFun := by
    rw [banditSmoothBugFun_def]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).add continuous_const
  have hconv : ConvexOn ℝ Set.univ banditSmoothBugFun := by
    rw [banditSmoothBugFun_def]; simpa using convexOn_coord0_affine Set.univ convex_univ 1 5
  have hquad_int : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u 0) • u)
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    have hf : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u 0) • u) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).smul continuous_id
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1))
      1).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable B <| by
      filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1]
        with u hu; exact hB u hu
  have hid_int : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u)
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    (memLp_id_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 1).integrable le_rfl
  have hid_zero :
      ∫ u : EuclideanSpace ℝ (Fin 1), u ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 = 0 :=
    integral_id_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) zero_le_one
  have hconst_val (x : EuclideanSpace ℝ (Fin 1)) :
      banditSmoothExtraneousU 1 banditSmoothBugFun x =
        ∫ u : EuclideanSpace ℝ (Fin 1), (u 0) • u
          ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [banditSmoothExtraneousU_apply, show (fun u : EuclideanSpace ℝ (Fin 1) ↦
        banditSmoothBugFun (x + (1 : ℝ) • u) • u) =
        fun u ↦ (x 0 + 5) • u + (u 0) • u from funext fun u ↦ by
      ext k; simp only [banditSmoothBugFun_apply, PiLp.add_apply, PiLp.smul_apply, one_smul,
        smul_eq_mul]; ring]
    have hint1 : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ (x 0 + 5) • u)
        (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1) := hid_int.smul (x 0 + 5)
    rw [integral_add hint1 hquad_int, integral_smul, hid_zero, smul_zero, zero_add]
  have hgrad_ball (x : EuclideanSpace ℝ (Fin 1)) :
      gradient (NonsmoothOptimization.ballSmoothedFun 1 banditSmoothBugFun) x =
        EuclideanSpace.single (0 : Fin 1) 1 := by
    rw [show NonsmoothOptimization.ballSmoothedFun 1 banditSmoothBugFun =
        fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 * z 0 + 5 from funext fun z ↦ by
      rw [show banditSmoothBugFun =
          fun w : EuclideanSpace ℝ (Fin 1) ↦ ⟪EuclideanSpace.single (0 : Fin 1) 1, w⟫_ℝ + 5 from
        funext fun w ↦ by rw [EuclideanSpace.inner_single_left]; simp [banditSmoothBugFun_apply],
        NonsmoothOptimization.ballSmoothedFun_affine, EuclideanSpace.inner_single_left]; simp]
    exact (hasGradientAt_coord0_affine 1 5 x).gradient
  have hsphere (x : EuclideanSpace ℝ (Fin 1)) :
      ((1 : ℝ) / 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        banditSmoothBugFun (x + (1 : ℝ) • (u : EuclideanSpace ℝ (Fin 1))) •
          (u : EuclideanSpace ℝ (Fin 1))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
        EuclideanSpace.single (0 : Fin 1) 1 := by
    simpa only [Nat.cast_one] using
      (fact4_gradient hcont (by norm_num : (0 : ℝ) < 1) x).symm.trans (hgrad_ball x)
  have hne : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [EuclideanSpace.single] at this
  exact ⟨hpos, hconv, hcont, fun x y ↦ by rw [hconst_val x, hconst_val y],
    fun x ↦ by rw [funext hconst_val]; exact (hasFDerivAt_const _ x).fderiv, hsphere, hne,
    hgrad_ball⟩

end Erratum3BanditSmoothing

end Papers.arxiv_2112_12373
