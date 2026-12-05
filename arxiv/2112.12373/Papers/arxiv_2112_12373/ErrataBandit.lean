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

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Bandit-Feedback Convergence Discrepancy Counterexamples

Concrete counterexamples under standard Lean axioms establishing two compiled-source omitted
hypotheses and terms in the bandit-feedback convergence theorem of `arXiv:2112.12373v1`
(`thr_result_bandit.tex:5-18`) on genuine carriers satisfying all standing and local assumptions
(including strict positivity of local costs on the admissible domain):

1. `erratum_thm2_omitted_zeta_le_r`: omitting the smoothing-radius bound `ζ ≤ r` (`1 / T ≤ r`)
   allows parameters satisfying every stated hypothesis while strictly violating the objective
   suboptimality bound (`\eqref{eq:thmb_1}`).
2. `erratum_thm2_omitted_init_term`: even when `ζ ≤ r` and all stated hypotheses hold, omitting
   the initial constraint-violation term `+ 2 * R / (a * √T)` from the pairwise constraint bound
   (`\eqref{eq:thmb_2}`) yields a strict violation, whereas the repaired bound with
   `+ 2 * R / (a * √T)` holds.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2112_12373

/-! ### 0. Local Geometry, Graph, and Bandit Source Helpers -/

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
  left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  right_inv i := by fin_cases i <;> rfl

private lemma k2_dirEdgeCount : dirEdgeCount (⊤ : SimpleGraph (Fin 2)) = 2 := by
  rw [dirEdgeCount_eq_two_mul_card_edgeFinset,
    show (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 by decide]

private lemma sum_dirEdge_k2_vec {E : Type*} [AddCommMonoid E]
    (f : DirEdge (⊤ : SimpleGraph (Fin 2)) → E) :
    ∑ e : DirEdge (⊤ : SimpleGraph (Fin 2)), f e =
      f (DirEdge.mk (0, 1) (by decide)) + f (DirEdge.mk (1, 0) (by decide)) := by
  rw [Fintype.sum_equiv dirEdge_k2_equiv _ (fun i ↦
    f (if i = 0 then DirEdge.mk (0, 1) (by decide) else DirEdge.mk (1, 0) (by decide)))
    (fun ⟨⟨i, j⟩, hij⟩ ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)),
    Fin.sum_univ_two]; rfl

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
    (L.hasFDerivAt (x := z).add_const b).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by simp [L, p1, p2, WithLp.fstL_apply, WithLp.sndL_apply, PiLp.proj_apply]; ring)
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

private noncomputable def mkConstInitBanditSource {n d : ℕ} {G : SimpleGraph (Fin n)}
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)] {P : MultiTaskProblem n d G Ξ}
    (hd : 1 ≤ d) (y₀ : EuclideanSpace ℝ (Fin d)) (r ζ : ℝ) (hReg : IsRegularProblem P)
    {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ} (hν : IsProbabilityMeasure ν)
    (x₀ : PrimalVec n d) (hx₀ : x₀ ∈ primalSet (shrunkSet P.domain y₀ r ζ)) :
    BanditStochasticSource P Γ ν y₀ r ζ (∀ k, BanditCoordSpace n d Γ Ξ k) :=
  have _ : ∀ k, IsProbabilityMeasure (canonicalBanditMeasure P Γ ν y₀ k) :=
    canonicalBanditMeasure_isProbabilityMeasure hd hReg hν y₀
  { prob := Measure.infinitePi (canonicalBanditMeasure P Γ ν y₀)
    isProb := inferInstance, initRaw := fun _ ↦ x₀
    compSeed := fun t i ω ↦ ULift.down (ω (some (t, Sum.inl i)))
    sample := fun t i ω ↦ ULift.down (ω (some (t, Sum.inr (Sum.inl i))))
    dir := fun t i ω ↦ ULift.down (ω (some (t, Sum.inr (Sum.inr i))))
    initRaw_mem := fun _ ↦ hx₀, initRaw_meas := measurable_const
    compSeed_meas := fun t i ↦ MeasurableEquiv.ulift.measurable.comp
      (measurable_pi_apply (some (t, Sum.inl i)))
    sample_meas := fun t i ↦ MeasurableEquiv.ulift.measurable.comp
      (measurable_pi_apply (some (t, Sum.inr (Sum.inl i))))
    dir_meas := fun t i ↦ MeasurableEquiv.ulift.measurable.comp
      (measurable_pi_apply (some (t, Sum.inr (Sum.inr i))))
    compSeed_law := fun t i ↦ map_equiv_infinitePi (canonicalBanditMeasure P Γ ν y₀)
      (some (t, Sum.inl i)) MeasurableEquiv.ulift ν rfl
    sample_law := fun t i ↦ map_equiv_infinitePi (canonicalBanditMeasure P Γ ν y₀)
      (some (t, Sum.inr (Sum.inl i))) MeasurableEquiv.ulift (P.sampleLaw i) rfl
    dir_law := fun t i ↦ map_equiv_infinitePi (canonicalBanditMeasure P Γ ν y₀)
      (some (t, Sum.inr (Sum.inr i))) MeasurableEquiv.ulift
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) rfl
    indep := by
      have hind := (ProbabilityTheory.iIndepFun_infinitePi
        (P := canonicalBanditMeasure P Γ ν y₀) (X := fun _ x ↦ x) fun _ ↦ measurable_id).iIndep
      refine ProbabilityTheory.iIndep_of_iIndep_of_le hind fun k ↦ ?_
      rcases k with _ | ⟨t, i | i | i⟩
      · rw [banditNoiseSigma_none]
        exact (@measurable_const (PrimalVec n d) (∀ k, BanditCoordSpace n d Γ Ξ k) inferInstance
          (MeasurableSpace.comap (fun ω ↦ ω none) inferInstance) x₀).comap_le
      all_goals
        exact MeasurableSpace.comap_comp.symm.trans_le
          (MeasurableSpace.comap_mono MeasurableEquiv.ulift.measurable.comap_le) }

end LocalHelpers

/-! ### 1. Omitted `ζ ≤ r` Hypothesis in Bandit Convergence -/

section Erratum4OmittedZetaLeR

/-- Two-node one-dimensional problem with `domain = closedBall 0 (1/2)`, interior ball radius
`r = 1/4`, and strictly positive smooth convex cost `10^6 * (max (-x 0 - 1/2) 0)^2 + 1`
(identically `1` on `domain`), witnessing that omitting `ζ ≤ r` allows `shrunkSet` iterates
outside `domain` to violate the bandit suboptimality bound. -/
noncomputable def thm2OmittedZetaProblem :
    MultiTaskProblem 2 1 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Unit) where
  domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  sampleLaw _ := Measure.dirac ()
  cost _ x _ := (10 ^ 6 : ℝ) * (max (-x 0 - 1 / 2) 0) ^ 2 + 1
  constr _ u v := u 0 + v 0 - 1
  objectiveBound _ := 1
  constrGradBound _ := 3 / 2
  constrValBound _ := 2

/-- Definitional unfolding of `thm2OmittedZetaProblem`. -/
theorem thm2OmittedZetaProblem_def :
    thm2OmittedZetaProblem =
      { domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
        sampleLaw := fun _ ↦ Measure.dirac ()
        cost := fun _ x _ ↦ (10 ^ 6 : ℝ) * (max (-x 0 - 1 / 2) 0) ^ 2 + 1
        constr := fun _ u v ↦ u 0 + v 0 - 1, objectiveBound := fun _ ↦ 1
        constrGradBound := fun _ ↦ 3 / 2, constrValBound := fun _ ↦ 2 } := by rfl

@[simp, grind =] theorem thm2OmittedZetaProblem_domain :
    thm2OmittedZetaProblem.domain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
  rfl
@[simp, grind =] theorem thm2OmittedZetaProblem_sampleLaw (i : Fin 2) :
    thm2OmittedZetaProblem.sampleLaw i = Measure.dirac () := by rfl
@[simp, grind =] theorem thm2OmittedZetaProblem_cost (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : Unit) :
    thm2OmittedZetaProblem.cost i x ξ = (10 ^ 6 : ℝ) * (max (-x 0 - 1 / 2) 0) ^ 2 + 1 := by rfl
@[simp, grind =] theorem thm2OmittedZetaProblem_constr (e : DirEdge (⊤ : SimpleGraph (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 1)) :
    thm2OmittedZetaProblem.constr e u v = u 0 + v 0 - 1 := by rfl
@[simp, grind =] theorem thm2OmittedZetaProblem_objectiveBound (i : Fin 2) :
    thm2OmittedZetaProblem.objectiveBound i = 1 := by rfl
@[simp, grind =] theorem thm2OmittedZetaProblem_constrGradBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
    thm2OmittedZetaProblem.constrGradBound e = 3 / 2 := by rfl
@[simp, grind =] theorem thm2OmittedZetaProblem_constrValBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
    thm2OmittedZetaProblem.constrValBound e = 2 := by rfl

private lemma convexOn_posPart_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (max t 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hsq1 : (max (a * x + b * y) 0) ^ 2 ≤ (a * max x 0 + b * max y 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax 2
  have hid : a * (max x 0) ^ 2 + b * (max y 0) ^ 2 - (a * max x 0 + b * max y 0) ^ 2 =
      a * b * (max x 0 - max y 0) ^ 2 := by
    calc a * (max x 0) ^ 2 + b * (max y 0) ^ 2 - (a * max x 0 + b * max y 0) ^ 2
        = a * (a + b) * (max x 0) ^ 2 + b * (a + b) * (max y 0) ^ 2 -
            (a * max x 0 + b * max y 0) ^ 2 := by rw [hab, mul_one, mul_one]
      _ = a * b * (max x 0 - max y 0) ^ 2 := by ring
  linarith [hsq1, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max x 0 - max y 0))]

private lemma hasDerivAt_posPart_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs; rw [max_eq_right hs.le]; norm_num
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [sub_zero, smul_zero, zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    calc (max h 0) ^ 2 ≤ |h| ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self h) (abs_nonneg h)) 2
      _ = |h| * |h| := sq _
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · rw [max_eq_left ht.le]
    refine (by simpa using hasDerivAt_pow 2 t : HasDerivAt _ (2 * t) t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; rw [max_eq_left hs.le]

private lemma hasGradientAt_omittedZeta_cost (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ (10 ^ 6 : ℝ) * (max (-z 0 - 1 / 2) 0) ^ 2 + 1)
      (EuclideanSpace.single (0 : Fin 1) (-(2 * 10 ^ 6 * max (-x 0 - 1 / 2) 0))) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s - 1 / 2) (-1) (x 0) :=
    (hasDerivAt_neg (x 0)).sub_const (1 / 2)
  have hcomp : HasDerivAt (fun s : ℝ ↦ (10 ^ 6 : ℝ) * (max (-s - 1 / 2) 0) ^ 2 + 1)
      (-(2 * 10 ^ 6 * max (-x 0 - 1 / 2) 0)) (x 0) :=
    ((((hasDerivAt_posPart_sq (-x 0 - 1 / 2)).comp (x 0) hlin).const_mul
      (10 ^ 6 : ℝ)).add_const (1 : ℝ)).congr_deriv (by ring)
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  let g : ℝ := -(2 * 10 ^ 6 * max (-x 0 - 1 / 2) 0)
  have hc := hcomp.hasFDerivAt.comp x p0.hasFDerivAt
  have hf : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ (10 ^ 6 : ℝ) * (max (-z 0 - 1 / 2) 0) ^ 2 + 1)
      (g • p0) x :=
    (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [p0]; dsimp only [g]; ring)
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single (0 : Fin 1) g) = g • p0 := by
    ext v; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    simp [p0, PiLp.proj_apply, smul_eq_mul]
  rwa [hdual]

/-- Initial vector `(-3 / 2) • e₀` belonging to `shrunkSet thm2OmittedZetaProblem.domain 0 (1/4) 1`
when `ζ = 1 > r = 1 / 4`. -/
noncomputable def thm2OmittedZetaInitVec : EuclideanSpace ℝ (Fin 1) :=
  (-3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1

/-- Definitional unfolding of `thm2OmittedZetaInitVec`. -/
theorem thm2OmittedZetaInitVec_def :
    thm2OmittedZetaInitVec = (-3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := by rfl

@[simp, grind =] theorem thm2OmittedZetaInitVec_zero : thm2OmittedZetaInitVec 0 = -3 / 2 := by
  simp [thm2OmittedZetaInitVec, EuclideanSpace.single]

private lemma thm2OmittedZetaInitVec_mem :
    thm2OmittedZetaInitVec ∈ shrunkSet thm2OmittedZetaProblem.domain 0 (1 / 4) 1 := by
  refine ⟨(1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1, ?_, ?_⟩
  · rw [thm2OmittedZetaProblem_domain, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num), norm_single0, abs_one, mul_one]
  · simp [thm2OmittedZetaInitVec_def, smul_zero, add_zero, smul_smul]; norm_num

private lemma hasGradientAt_constr_sub1 (u v : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun w : PairVec 1 ↦ w.fst 0 + w.snd 0 - 1)
      (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) 1, EuclideanSpace.single (0 : Fin 1) 1))
      (WithLp.toLp 2 (u, v)) :=
  (hasGradientAt_pairAffine 1 (-1) (WithLp.toLp 2 (u, v))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by dsimp; ring)

private lemma thm2OmittedZetaProblem_valid :
    (∀ i, ∀ x ∈ thm2OmittedZetaProblem.domain, ∀ ξ, 0 < thm2OmittedZetaProblem.cost i x ξ) ∧
    IsSymmetricConstr thm2OmittedZetaProblem ∧ IsRegularProblem thm2OmittedZetaProblem ∧
    AssumpA1 thm2OmittedZetaProblem 1 ∧ AssumpA2 thm2OmittedZetaProblem ∧
    AssumpA3 thm2OmittedZetaProblem ∧ AssumpA4 thm2OmittedZetaProblem ∧
    AssumpA5 thm2OmittedZetaProblem 0 (1 / 4) ∧ IsOptimal thm2OmittedZetaProblem 0 ∧
    IsCompressionOp (Measure.dirac ()) (1 / 2) (detScaleComp (EuclideanSpace ℝ (Fin 1)) 1) := by
  have hPos : ∀ i, ∀ x ∈ thm2OmittedZetaProblem.domain, ∀ ξ,
      0 < thm2OmittedZetaProblem.cost i x ξ := fun _ _ _ _ ↦ by
    rw [thm2OmittedZetaProblem_cost]; positivity
  have hSymm : IsSymmetricConstr thm2OmittedZetaProblem := fun _ _ _ ↦ by
    simp only [thm2OmittedZetaProblem_constr]; ring
  have hReg : IsRegularProblem thm2OmittedZetaProblem := by
    refine ⟨fun i ↦ by
        rw [thm2OmittedZetaProblem_sampleLaw]; exact Measure.dirac.isProbabilityMeasure,
      fun _ _ _ ↦ ?_, fun _ _ x _ ↦ ?_,
      fun _ _ _ ↦ (measurable_of_countable _).aestronglyMeasurable, fun _ u _ v _ ↦ ?_⟩
    · rw [thm2OmittedZetaProblem_sampleLaw]; exact ⟨measurable_of_countable _, Integrable.of_finite⟩
    · simp only [thm2OmittedZetaProblem_cost]
      exact (hasGradientAt_omittedZeta_cost x).differentiableAt
    · simp only [thm2OmittedZetaProblem_constr]
      exact (hasGradientAt_constr_sub1 u v).differentiableAt
  have hA1 : AssumpA1 thm2OmittedZetaProblem 1 := by
    refine ⟨⟨0, by rw [thm2OmittedZetaProblem_domain]; exact mem_closedBall_self (by norm_num)⟩,
      by rw [thm2OmittedZetaProblem_domain]; exact isClosed_closedBall,
      by rw [thm2OmittedZetaProblem_domain]; exact convex_closedBall _ _, by norm_num,
      fun x hx ↦ ?_⟩
    rw [thm2OmittedZetaProblem_domain, mem_closedBall, dist_zero_right] at hx
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; simp only [Nat.cast_ofNat]
    linarith [mul_le_mul hx hsqrt (Real.sqrt_nonneg _) (by norm_num)]
  have hA2 : AssumpA2 thm2OmittedZetaProblem := by
    refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [thm2OmittedZetaProblem_domain]; simp only [thm2OmittedZetaProblem_cost]
      refine ⟨convex_closedBall _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hconv := convexOn_posPart_sq.2 (Set.mem_univ (-x 0 - 1 / 2))
        (Set.mem_univ (-y 0 - 1 / 2)) ha hb hab
      simp only [smul_eq_mul] at hconv ⊢
      have harg : -((a • x + b • y) 0) - 1 / 2 = a * (-x 0 - 1 / 2) + b * (-y 0 - 1 / 2) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc -(a * x 0 + b * y 0) - 1 / 2 = -(a * x 0 + b * y 0) - (a + b) * (1 / 2) := by
              rw [hab, one_mul]
          _ = a * (-x 0 - 1 / 2) + b * (-y 0 - 1 / 2) := by ring
      rw [harg]; linarith [mul_le_mul_of_nonneg_left hconv (by norm_num : (0 : ℝ) ≤ 10 ^ 6)]
    · rw [thm2OmittedZetaProblem_domain]; simp only [thm2OmittedZetaProblem_constr]
      have hc := convexOn_pairAffine (pairDomain (Metric.closedBall 0 (1 / 2)))
        (convex_pairDomain (convex_closedBall _ _)) 1 (-1)
      refine ⟨hc.1, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
      have h := hc.2 hz₁ hz₂ ha hb hab; simp only [smul_eq_mul] at h ⊢; linarith
  have hA3 : AssumpA3 thm2OmittedZetaProblem := by
    refine ⟨fun i ↦ by rw [thm2OmittedZetaProblem_objectiveBound]; norm_num, fun i x hx ↦ ?_,
      fun e ↦ by rw [thm2OmittedZetaProblem_constrGradBound]; norm_num, fun e u _ v _ ↦ ?_⟩
    · rw [thm2OmittedZetaProblem_domain, Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
        at hx
      rw [thm2OmittedZetaProblem_sampleLaw, thm2OmittedZetaProblem_objectiveBound]
      simp only [thm2OmittedZetaProblem_cost]; refine ⟨Integrable.of_finite, ?_⟩
      rw [integral_dirac, (hasGradientAt_omittedZeta_cost x).gradient,
        max_eq_right (by linarith [(abs_le.mp hx).1]), norm_single0]; norm_num
    · rw [thm2OmittedZetaProblem_constrGradBound]; simp only [thm2OmittedZetaProblem_constr]
      rw [(hasGradientAt_constr_sub1 u v).gradient, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        norm_pairSingle_sq]; norm_num
  have hA4 : AssumpA4 thm2OmittedZetaProblem := by
    refine ⟨fun e ↦ by rw [thm2OmittedZetaProblem_constrValBound]; norm_num, fun e u hu v hv ↦ ?_⟩
    rw [thm2OmittedZetaProblem_domain, Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
      at hu hv
    rw [thm2OmittedZetaProblem_constrValBound, thm2OmittedZetaProblem_constr]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1, (abs_le.mp hv).1],
      by linarith [(abs_le.mp hu).2, (abs_le.mp hv).2]⟩
  have hA5 : AssumpA5 thm2OmittedZetaProblem 0 (1 / 4) := ⟨by norm_num, by
    rw [thm2OmittedZetaProblem_domain]; exact closedBall_subset_closedBall (by norm_num)⟩
  have hOpt : IsOptimal thm2OmittedZetaProblem 0 := by
    refine ⟨⟨fun _ ↦ by
        rw [thm2OmittedZetaProblem_domain]; exact Metric.mem_closedBall_self (by norm_num),
      fun e ↦ by rw [thm2OmittedZetaProblem_constr]; simp⟩, fun x _ ↦ ?_⟩
    have h0 : expectedCost thm2OmittedZetaProblem 0 = 2 := by
      simp only [expectedCost_def, expectedNodeCost_def, thm2OmittedZetaProblem_sampleLaw,
        thm2OmittedZetaProblem_cost, integral_dirac, Fin.sum_univ_two, PiLp.zero_apply]; norm_num
    rw [h0, expectedCost_def, Fin.sum_univ_two]
    simp only [expectedNodeCost_def, thm2OmittedZetaProblem_sampleLaw, thm2OmittedZetaProblem_cost,
      integral_dirac]
    linarith [show (0 : ℝ) ≤ (10 ^ 6 : ℝ) * (max (-x 0 0 - 1 / 2) 0) ^ 2 by positivity,
      show (0 : ℝ) ≤ (10 ^ 6 : ℝ) * (max (-x 1 0 - 1 / 2) 0) ^ 2 by positivity]
  exact ⟨hPos, hSymm, hReg, hA1, hA2, hA3, hA4, hA5, hOpt,
    isCompressionOp_detScaleComp (by norm_num) (by norm_num) (by norm_num)⟩

/-- Canonical product-measure `BanditStochasticSource` on `thm2OmittedZetaProblem` with `T = 1`,
`ζ = 1`, `r = 1/4`, and constant initialization at `stackConst thm2OmittedZetaInitVec`. -/
noncomputable def thm2OmittedZetaSource :
    BanditStochasticSource thm2OmittedZetaProblem Unit (Measure.dirac ()) 0 (1 / 4) 1
      (∀ k, BanditCoordSpace 2 1 Unit (fun _ ↦ Unit) k) :=
  mkConstInitBanditSource (by norm_num : 1 ≤ 1) 0 (1 / 4) 1
    thm2OmittedZetaProblem_valid.2.2.1 thm2OmittedZetaProblem_valid.2.2.2.2.2.2.2.2.2.1
    (stackConst thm2OmittedZetaInitVec) (stackConst_mem_primalSet thm2OmittedZetaInitVec_mem)

@[simp, grind =] theorem thm2OmittedZetaSource_initRaw
    (ω : ∀ k, BanditCoordSpace 2 1 Unit (fun _ ↦ Unit) k) :
    thm2OmittedZetaSource.initRaw ω = stackConst thm2OmittedZetaInitVec := by rfl

/-- Counterexample demonstrating that omitting `ζ ≤ r` (`1 / T ≤ r`) from the bandit convergence
theorem allows `T = 1`, `r = 1/4`, `ζ = 1`, `a = 1/100`, `η = 1/100`, `δ = 2500`, `ω = 1/2` to
satisfy every stated hypothesis (including strictly positive costs on `domain`) while strictly
violating the expected suboptimality bound. -/
theorem erratum_thm2_omitted_zeta_le_r :
    let P := thm2OmittedZetaProblem; let C := detScaleComp (EuclideanSpace ℝ (Fin 1)) 1
    let src := thm2OmittedZetaSource; let T : ℕ := 1; let a : ℝ := 1 / 100
    let r : ℝ := 1 / 4; let R : ℝ := 1; let ωc : ℝ := 1 / 2
    let η : ℝ := a / Real.sqrt T; let ζ : ℝ := 1 / (T : ℝ); let δ : ℝ := 2500
    let m : ℝ := (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)
    (∀ i, ∀ x ∈ P.domain, ∀ ξ, 0 < P.cost i x ξ) ∧
    IsSymmetricConstr P ∧ IsRegularProblem P ∧ AssumpA1 P R ∧ AssumpA2 P ∧
    AssumpA3 P ∧ AssumpA4 P ∧ AssumpA5 P 0 r ∧ IsOptimal P 0 ∧
    IsCompressionOp (Measure.dirac ()) ωc C ∧
    1 ≤ T ∧ 0 < a ∧ 0 < η ∧ 0 < δ ∧ r ≤ R / Real.sqrt 2 ∧ r < ζ ∧
    (T : ℝ) ≥ 256 * a ^ 2 * (1 + m) * constrLipMax P ^ 2 / ωc ^ 2 ∧
    (1 - Real.sqrt (1 - 256 * η ^ 2 * (1 + m) * constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ ∧
    δ ≤
      (1 + Real.sqrt (1 - 256 * η ^ 2 * (1 + m) * constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ∧
    (2 * R ^ 2 / (a * Real.sqrt T) +
      (a / Real.sqrt T) *
        ((16 / ωc ^ 2) * ((1 : ℝ) ^ 2) * (1 + m) * gradNormConst P ^ 2 + constrValNorm P ^ 2) +
      2 * Real.sqrt m * constrLipMax P * R * constrValNorm P / (δ * a * r * Real.sqrt T) +
      4 * R * gradNormConst P / (r * T) +
      4 * Real.sqrt 2 * gradNormConst P / T) <
      (∫ ω, expectedCost P (banditAvgState C src δ η T ω) ∂src.prob) - expectedCost P 0 := by
  intro P C src T a r R ωc η ζ δ m
  have _ : IsProbabilityMeasure src.prob := src.isProb
  have hm : m = 2 := by dsimp only [m]; rw [k2_dirEdgeCount]; norm_num
  have hGsq : gradNormSqSum P = 2 := by
    rw [gradNormSqSum_def, Fin.sum_univ_two]; simp [P]; norm_num
  have hG : gradNormConst P = Real.sqrt 2 := by rw [gradNormConst_def, hGsq]
  have hGtilde : constrLipMax P = 3 / 2 := by
    let e₀ : DirEdge (⊤ : SimpleGraph (Fin 2)) := DirEdge.mk (0, 1) (by decide)
    refine le_antisymm ?_ (by simpa [P] using le_constrLipMax P e₀)
    rw [constrLipMax_def]; split_ifs
    · exact Finset.sup'_le _ _ fun e _ ↦ by simp [P]
    · norm_num
  have hCsq : constrValNormSq P = 8 := by
    rw [constrValNormSq_def, sum_dirEdge_k2_vec]; simp [P]; norm_num
  have hCv : constrValNorm P = Real.sqrt 8 := by rw [constrValNorm_def, hCsq]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr_le : r ≤ R / Real.sqrt 2 := by
    dsimp only [r, R]; rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have hT_ge : (T : ℝ) ≥ 256 * a ^ 2 * (1 + m) * constrLipMax P ^ 2 / ωc ^ 2 := by
    rw [hm, hGtilde]; dsimp only [T, a, ωc]; norm_num
  have hnn := Real.sqrt_nonneg (1 - 256 * η ^ 2 * (1 + m) * constrLipMax P ^ 2 / ωc ^ 2)
  have hη : η = 1 / 100 := by dsimp only [η, a, T]; rw [Nat.cast_one, Real.sqrt_one, div_one]
  have h4η : 4 * η ^ 2 = 1 / 2500 := by rw [hη]; norm_num
  have hδ_lo :
      (1 - Real.sqrt (1 - 256 * η ^ 2 * (1 + m) * constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤
        δ := by
    rw [h4η, div_le_iff₀ (by norm_num)]; dsimp only [δ]; linarith
  have hδ_hi : δ ≤
      (1 + Real.sqrt (1 - 256 * η ^ 2 * (1 + m) * constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) := by
    rw [h4η, le_div_iff₀ (by norm_num)]; dsimp only [δ]; linarith
  have hRHS_lt :
      2 * R ^ 2 / (a * Real.sqrt T) +
      (a / Real.sqrt T) *
        ((16 / ωc ^ 2) * ((1 : ℝ) ^ 2) * (1 + m) * gradNormConst P ^ 2 + constrValNorm P ^ 2) +
      2 * Real.sqrt m * constrLipMax P * R * constrValNorm P / (δ * a * r * Real.sqrt T) +
      4 * R * gradNormConst P / (r * T) +
      4 * Real.sqrt 2 * gradNormConst P / T < 250 := by
    rw [hm, hG, hGtilde, hCv]; dsimp only [T, a, r, R, ωc, δ]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h28 : Real.sqrt 2 * (3 / 2 : ℝ) * 1 * Real.sqrt 8 = 6 := by
      calc Real.sqrt 2 * (3 / 2 : ℝ) * 1 * Real.sqrt 8
          = (3 / 2 : ℝ) * Real.sqrt (2 * 8) := by rw [Real.sqrt_mul (by norm_num)]; ring
        _ = 6 := by rw [show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [Nat.cast_one, Real.sqrt_one, hsq2, hsq8, show 4 * Real.sqrt 2 * Real.sqrt 2 =
      4 * (Real.sqrt 2 * Real.sqrt 2) by ring, h22, show 2 * Real.sqrt 2 * (3 / 2) * 1 *
        Real.sqrt 8 = 2 * (Real.sqrt 2 * (3 / 2) * 1 * Real.sqrt 8) by ring, h28]
    ring_nf; linarith [hsqrt2_lt]
  have hLHS :
      (∫ ω, expectedCost P (banditAvgState C src δ η T ω) ∂src.prob) - expectedCost P 0 =
        2 * 10 ^ 6 := by
    have h0 : expectedCost P 0 = 2 := by
      simp only [P, expectedCost_def, expectedNodeCost_def, thm2OmittedZetaProblem_sampleLaw,
        thm2OmittedZetaProblem_cost, integral_dirac, Fin.sum_univ_two, PiLp.zero_apply]; norm_num
    have havg (ω : ∀ k, BanditCoordSpace 2 1 Unit (fun _ ↦ Unit) k) :
        banditAvgState C src δ η T ω = stackConst thm2OmittedZetaInitVec := by
      dsimp only [T, src]; rw [banditAvgState_def, Nat.cast_one, div_one, one_smul,
        Finset.range_one, Finset.sum_singleton, banditPrimalState_zero_eq_rawState,
        banditRawState_zero, thm2OmittedZetaSource_initRaw]
    have hcost_val : expectedCost P (stackConst thm2OmittedZetaInitVec) = 2 * 10 ^ 6 + 2 := by
      simp only [P, expectedCost_def, expectedNodeCost_def, thm2OmittedZetaProblem_sampleLaw,
        thm2OmittedZetaProblem_cost, integral_dirac, stackConst_apply, thm2OmittedZetaInitVec_zero,
        Fin.sum_univ_two]; norm_num
    simp_rw [havg, hcost_val, integral_const, probReal_univ, one_smul, h0]; norm_num
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := thm2OmittedZetaProblem_valid
  refine ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, le_rfl, by norm_num, by rw [hη]; norm_num,
    by norm_num, hr_le, by dsimp only [r, ζ, T]; norm_num, hT_ge, hδ_lo, hδ_hi, ?_⟩
  linarith [hRHS_lt, hLHS]

end Erratum4OmittedZetaLeR

/-! ### 2. Omitted `+ 2R / (a√T)` Term in Bandit Pairwise Constraint Bound -/

section Erratum5OmittedInitTerm

/-- Two-node one-dimensional problem with `domain = closedBall 0 10000`, `r = 10000`, `R = 20000`,
strictly positive constant cost `1`, and pairwise linear constraint `(u 0 + v 0) / 20000 ≤ 0`,
demonstrating that omitting `+ 2 * R / (a * √T)` violates the bandit constraint bound even when
`ζ ≤ r` and all stated hypotheses hold. -/
noncomputable def thm2OmittedInitProblem :
    MultiTaskProblem 2 1 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Unit) where
  domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 10000
  sampleLaw _ := Measure.dirac ()
  cost _ _ _ := 1
  constr _ u v := (u 0 + v 0) / 20000
  objectiveBound _ := 10 ^ (-10 : ℤ)
  constrGradBound _ := 1 / 10000
  constrValBound _ := 1

/-- Definitional unfolding of `thm2OmittedInitProblem`. -/
theorem thm2OmittedInitProblem_def :
    thm2OmittedInitProblem =
      { domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 10000
        sampleLaw := fun _ ↦ Measure.dirac (), cost := fun _ _ _ ↦ 1
        constr := fun _ u v ↦ (u 0 + v 0) / 20000, objectiveBound := fun _ ↦ 10 ^ (-10 : ℤ)
        constrGradBound := fun _ ↦ 1 / 10000, constrValBound := fun _ ↦ 1 } := by rfl

@[simp, grind =] theorem thm2OmittedInitProblem_domain :
    thm2OmittedInitProblem.domain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 10000 := by
  rfl
@[simp, grind =] theorem thm2OmittedInitProblem_sampleLaw (i : Fin 2) :
    thm2OmittedInitProblem.sampleLaw i = Measure.dirac () := by rfl
@[simp, grind =] theorem thm2OmittedInitProblem_cost (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : Unit) : thm2OmittedInitProblem.cost i x ξ = 1 := by rfl
@[simp, grind =] theorem thm2OmittedInitProblem_constr (e : DirEdge (⊤ : SimpleGraph (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 1)) :
    thm2OmittedInitProblem.constr e u v = (u 0 + v 0) / 20000 := by rfl
@[simp, grind =] theorem thm2OmittedInitProblem_objectiveBound (i : Fin 2) :
    thm2OmittedInitProblem.objectiveBound i = 10 ^ (-10 : ℤ) := by rfl
@[simp, grind =] theorem thm2OmittedInitProblem_constrGradBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
    thm2OmittedInitProblem.constrGradBound e = 1 / 10000 := by rfl
@[simp, grind =] theorem thm2OmittedInitProblem_constrValBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
    thm2OmittedInitProblem.constrValBound e = 1 := by rfl

private lemma mem_thm2OmittedInit_shrunkSet {z : EuclideanSpace ℝ (Fin 1)} (hz : ‖z‖ ≤ 9999) :
    z ∈ shrunkSet thm2OmittedInitProblem.domain 0 10000 (1 / 10000) := by
  let c : ℝ := 1 - (1 / 10000 : ℝ) / 10000
  have hc_pos : 0 < c := by norm_num [c]
  refine ⟨c⁻¹ • z, ?_, ?_⟩
  · rw [thm2OmittedInitProblem_domain, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_le_iff₀ hc_pos]
    dsimp only [c]; linarith
  · rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]

private lemma hasGradientAt_constr_div20000 (u v : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun w : PairVec 1 ↦ (w.fst 0 + w.snd 0) / 20000)
      (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 / 20000),
        EuclideanSpace.single (0 : Fin 1) (1 / 20000)))
      (WithLp.toLp 2 (u, v)) :=
  (hasGradientAt_pairAffine (1 / 20000) 0 (WithLp.toLp 2 (u, v))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by dsimp; ring)

private lemma thm2OmittedInitProblem_valid :
    (∀ i, ∀ x ∈ thm2OmittedInitProblem.domain, ∀ ξ, 0 < thm2OmittedInitProblem.cost i x ξ) ∧
    IsSymmetricConstr thm2OmittedInitProblem ∧ IsRegularProblem thm2OmittedInitProblem ∧
    AssumpA1 thm2OmittedInitProblem 20000 ∧ AssumpA2 thm2OmittedInitProblem ∧
    AssumpA3 thm2OmittedInitProblem ∧ AssumpA4 thm2OmittedInitProblem ∧
    AssumpA5 thm2OmittedInitProblem 0 10000 ∧ IsOptimal thm2OmittedInitProblem 0 ∧
    IsCompressionOp (Measure.dirac ()) (4 / 5) (detScaleComp (EuclideanSpace ℝ (Fin 1)) 1) := by
  have hPos : ∀ i, ∀ x ∈ thm2OmittedInitProblem.domain, ∀ ξ,
      0 < thm2OmittedInitProblem.cost i x ξ := fun _ _ _ _ ↦ by
    rw [thm2OmittedInitProblem_cost]; norm_num
  have hSymm : IsSymmetricConstr thm2OmittedInitProblem := fun _ _ _ ↦ by
    simp only [thm2OmittedInitProblem_constr]; ring
  have hReg : IsRegularProblem thm2OmittedInitProblem := by
    refine ⟨fun i ↦ by
        rw [thm2OmittedInitProblem_sampleLaw]; exact Measure.dirac.isProbabilityMeasure,
      fun _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_,
      fun _ _ _ ↦ (measurable_of_countable _).aestronglyMeasurable, fun _ u _ v _ ↦ ?_⟩
    · rw [thm2OmittedInitProblem_sampleLaw]; exact ⟨measurable_of_countable _, Integrable.of_finite⟩
    · simp only [thm2OmittedInitProblem_cost]; exact differentiableAt_const 1
    · simp only [thm2OmittedInitProblem_constr]
      exact (hasGradientAt_constr_div20000 u v).differentiableAt
  have hA1 : AssumpA1 thm2OmittedInitProblem 20000 := by
    refine ⟨⟨0, by rw [thm2OmittedInitProblem_domain]; exact mem_closedBall_self (by norm_num)⟩,
      by rw [thm2OmittedInitProblem_domain]; exact isClosed_closedBall,
      by rw [thm2OmittedInitProblem_domain]; exact convex_closedBall _ _, by norm_num,
      fun x hx ↦ ?_⟩
    rw [thm2OmittedInitProblem_domain, mem_closedBall, dist_zero_right] at hx
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; simp only [Nat.cast_ofNat]
    linarith [mul_le_mul hx hsqrt (Real.sqrt_nonneg _) (by norm_num)]
  have hA2 : AssumpA2 thm2OmittedInitProblem := by
    refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [thm2OmittedInitProblem_domain]; simp only [thm2OmittedInitProblem_cost]
      exact convexOn_const _ (convex_closedBall _ _)
    · rw [thm2OmittedInitProblem_domain]; simp only [thm2OmittedInitProblem_constr]
      have hc := convexOn_pairAffine (pairDomain (Metric.closedBall 0 10000))
        (convex_pairDomain (convex_closedBall _ _)) (1 / 20000) 0
      refine ⟨hc.1, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
      have h := hc.2 hz₁ hz₂ ha hb hab; simp only [smul_eq_mul] at h ⊢; linarith
  have hA3 : AssumpA3 thm2OmittedInitProblem := by
    refine ⟨fun i ↦ by rw [thm2OmittedInitProblem_objectiveBound]; positivity, fun i x _ ↦ ?_,
      fun e ↦ by rw [thm2OmittedInitProblem_constrGradBound]; norm_num, fun e u _ v _ ↦ ?_⟩
    · rw [thm2OmittedInitProblem_sampleLaw, thm2OmittedInitProblem_objectiveBound]
      simp only [thm2OmittedInitProblem_cost]; refine ⟨Integrable.of_finite, ?_⟩
      rw [integral_dirac, (hasGradientAt_const x (1 : ℝ)).gradient, norm_zero, zero_pow two_ne_zero]
      positivity
    · rw [thm2OmittedInitProblem_constrGradBound]; simp only [thm2OmittedInitProblem_constr]
      rw [(hasGradientAt_constr_div20000 u v).gradient, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        norm_pairSingle_sq]; norm_num
  have hA4 : AssumpA4 thm2OmittedInitProblem := by
    refine ⟨fun e ↦ by rw [thm2OmittedInitProblem_constrValBound]; norm_num, fun e u hu v hv ↦ ?_⟩
    rw [thm2OmittedInitProblem_domain, Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
      at hu hv
    rw [thm2OmittedInitProblem_constrValBound, thm2OmittedInitProblem_constr]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1, (abs_le.mp hv).1],
      by linarith [(abs_le.mp hu).2, (abs_le.mp hv).2]⟩
  have hA5 : AssumpA5 thm2OmittedInitProblem 0 10000 :=
    ⟨by norm_num, by rw [thm2OmittedInitProblem_domain]⟩
  have hOpt : IsOptimal thm2OmittedInitProblem 0 := by
    refine ⟨⟨fun _ ↦ by
        rw [thm2OmittedInitProblem_domain]; exact Metric.mem_closedBall_self (by norm_num),
      fun e ↦ by rw [thm2OmittedInitProblem_constr]; simp⟩, fun _ _ ↦ ?_⟩
    simp [expectedCost_def, expectedNodeCost_def]
  exact ⟨hPos, hSymm, hReg, hA1, hA2, hA3, hA4, hA5, hOpt,
    isCompressionOp_detScaleComp (by norm_num) (by norm_num) (by norm_num)⟩

/-- Boundary-interior initial vector `9999 • e₀` inside
`shrunkSet thm2OmittedInitProblem.domain 0 10000 (1/10000)`. -/
noncomputable def thm2OmittedInitVec : EuclideanSpace ℝ (Fin 1) :=
  (9999 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1

/-- Definitional unfolding of `thm2OmittedInitVec`. -/
theorem thm2OmittedInitVec_def :
    thm2OmittedInitVec = (9999 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := by rfl

@[simp, grind =] theorem thm2OmittedInitVec_zero : thm2OmittedInitVec 0 = 9999 := by
  simp [thm2OmittedInitVec, EuclideanSpace.single]

private lemma thm2OmittedInitVec_mem :
    thm2OmittedInitVec ∈ shrunkSet thm2OmittedInitProblem.domain 0 10000 (1 / 10000) := by
  refine mem_thm2OmittedInit_shrunkSet ?_
  rw [thm2OmittedInitVec_def, norm_smul, Real.norm_of_nonneg (by norm_num), norm_single0, abs_one,
    mul_one]

/-- Canonical product-measure `BanditStochasticSource` on `thm2OmittedInitProblem` initialized at
`stackConst thm2OmittedInitVec`. -/
noncomputable def thm2OmittedInitSource :
    BanditStochasticSource thm2OmittedInitProblem Unit (Measure.dirac ()) 0 10000 (1 / 10000)
      (∀ k, BanditCoordSpace 2 1 Unit (fun _ ↦ Unit) k) :=
  mkConstInitBanditSource (by norm_num : 1 ≤ 1) 0 10000 (1 / 10000)
    thm2OmittedInitProblem_valid.2.2.1 thm2OmittedInitProblem_valid.2.2.2.2.2.2.2.2.2.1
    (stackConst thm2OmittedInitVec) (stackConst_mem_primalSet thm2OmittedInitVec_mem)

@[simp, grind =] theorem thm2OmittedInitSource_initRaw
    (ω : ∀ k, BanditCoordSpace 2 1 Unit (fun _ ↦ Unit) k) :
    thm2OmittedInitSource.initRaw ω = stackConst thm2OmittedInitVec := by rfl

private lemma thm2OmittedInit_state_bounds
    (ω : ∀ k, BanditCoordSpace 2 1 Unit (fun _ ↦ Unit) k) :
    let C := detScaleComp (EuclideanSpace ℝ (Fin 1)) 1
    let δ : ℝ := 3 * 10 ^ (-6 : ℤ)
    let η : ℝ := 1 / 10
    ∀ t ≤ 10000,
      banditPrimalState C thm2OmittedInitSource δ η t ω =
        banditRawState C thm2OmittedInitSource δ η t ω ∧
      banditCopyState C thm2OmittedInitSource δ η t ω =
        banditRawState C thm2OmittedInitSource δ η t ω ∧
      (∀ e : DirEdge (⊤ : SimpleGraph (Fin 2)),
        0 ≤ banditDualState C thm2OmittedInitSource δ η t ω e ∧
          banditDualState C thm2OmittedInitSource δ η t ω e ≤ (t : ℝ) / 10) ∧
      (∀ i : Fin 2,
        9999 - (t : ℝ) / 100 ≤ banditRawState C thm2OmittedInitSource δ η t ω i 0 ∧
          banditRawState C thm2OmittedInitSource δ η t ω i 0 ≤ 9999) := by
  intro C δ η t ht
  have hA1 := thm2OmittedInitProblem_valid.2.2.2.1
  have hA4 := thm2OmittedInitProblem_valid.2.2.2.2.2.2.1
  have hA5 := thm2OmittedInitProblem_valid.2.2.2.2.2.2.2.1
  have hmem_raw (k : ℕ) :
      banditRawState C thm2OmittedInitSource δ η k ω ∈
        primalSet (shrunkSet thm2OmittedInitProblem.domain 0 10000 (1 / 10000)) :=
    banditRawState_mem C thm2OmittedInitSource δ η hA1 hA5 k ω
  induction t with
  | zero =>
    exact ⟨banditPrimalState_zero_eq_rawState C thm2OmittedInitSource δ η ω, rfl,
      fun _ ↦ by simp, fun _ ↦ by simp [banditRawState_zero]⟩
  | succ s ih =>
    rcases ih (Nat.le_of_succ_le ht) with ⟨hprim_s, hcopy_s, hdual_s, hraw_s⟩
    have hdual_next (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
        0 ≤ banditDualState C thm2OmittedInitSource δ η (s + 1) ω e ∧
          banditDualState C thm2OmittedInitSource δ η (s + 1) ω e ≤ ((s + 1 : ℕ) : ℝ) / 10 := by
      rw [banditDualState_succ, dualPosPart_apply]
      refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dualGradBanditL_apply]
      have hpm := banditPrimalState_mem_domain C thm2OmittedInitSource δ η hA1 hA5
        (by norm_num) (by norm_num) s ω
      have hcon : thm2OmittedInitProblem.constr e
          (banditPrimalState C thm2OmittedInitSource δ η s ω e.src)
          (banditPrimalState C thm2OmittedInitSource δ η s ω e.dst) ≤ 1 := by
        simpa only [thm2OmittedInitProblem_constrValBound] using
          (abs_le.mp (hA4.2 e _ (hpm e.src) _ (hpm e.dst))).2
      have hlam0 := (hdual_s e).1; have hlam1 := (hdual_s e).2
      dsimp only [C, δ, η] at hcon hlam0 hlam1 ⊢; push_cast; nlinarith
    let gradEst := banditGradEst thm2OmittedInitProblem (1 / 10000)
      (fun i ↦ thm2OmittedInitSource.dir s i ω) (fun i ↦ thm2OmittedInitSource.sample s i ω)
      (banditPrimalState C thm2OmittedInitSource δ η s ω)
      (banditDualState C thm2OmittedInitSource δ η s ω)
    have hgrad_coord (i : Fin 2) : 0 ≤ gradEst i 0 ∧ gradEst i 0 ≤ 1 / 10 := by
      dsimp only [gradEst]; rw [banditGradEst_apply]
      simp_rw [thm2OmittedInitProblem_cost, sub_self, zero_smul, smul_zero, zero_add]
      have hconstr_grad (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
          gradient (fun z ↦ thm2OmittedInitProblem.constr e z
            (banditPrimalState C thm2OmittedInitSource δ η s ω e.dst))
            (banditPrimalState C thm2OmittedInitSource δ η s ω i) =
            EuclideanSpace.single (0 : Fin 1) (1 / 20000) := by
        rw [show (fun z ↦ thm2OmittedInitProblem.constr e z
            (banditPrimalState C thm2OmittedInitSource δ η s ω e.dst)) =
            fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 20000 : ℝ) * z 0 +
              (banditPrimalState C thm2OmittedInitSource δ η s ω e.dst 0 / 20000) from
          funext fun z ↦ by rw [thm2OmittedInitProblem_constr]; ring]
        exact (hasGradientAt_coord0_affine (1 / 20000) _ _).gradient
      simp_rw [hconstr_grad]; rw [sum_dirEdge_k2_vec]
      have hs10000 : (s : ℝ) ≤ 10000 := Nat.cast_le.mpr (Nat.le_of_succ_le ht)
      fin_cases i
      · have hd0 := hdual_s (DirEdge.mk (0, 1) (by decide))
        dsimp; simp; constructor <;> linarith [hd0.1, hd0.2, hs10000]
      · have hd1 := hdual_s (DirEdge.mk (1, 0) (by decide))
        dsimp; simp; constructor <;> linarith [hd1.1, hd1.2, hs10000]
    let rawCand : PrimalVec 2 1 := banditRawState C thm2OmittedInitSource δ η s ω - η • gradEst
    have hcand_bounds (i : Fin 2) :
        9999 - ((s + 1 : ℕ) : ℝ) / 100 ≤ rawCand i 0 ∧ rawCand i 0 ≤ 9999 := by
      have hstep := hgrad_coord i; have hrs := hraw_s i
      change 9999 - ((s + 1 : ℕ) : ℝ) / 100 ≤
        banditRawState C thm2OmittedInitSource δ η s ω i 0 - η * gradEst i 0 ∧
        banditRawState C thm2OmittedInitSource δ η s ω i 0 - η * gradEst i 0 ≤ 9999
      dsimp only [η]; push_cast; constructor <;> nlinarith
    have hcand_mem : rawCand ∈
        primalSet (shrunkSet thm2OmittedInitProblem.domain 0 10000 (1 / 10000)) := fun i ↦ by
      refine mem_thm2OmittedInit_shrunkSet ?_; rw [norm_fin1_eq_abs]
      have hcb := hcand_bounds i; have hs1 : ((s + 1 : ℕ) : ℝ) ≤ 10000 := Nat.cast_le.mpr ht
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hraw_eq : banditRawState C thm2OmittedInitSource δ η (s + 1) ω = rawCand := by
      rw [banditRawState_succ]; exact Optimization.metricProj_eq_self hcand_mem
    have hcopy_eq : banditCopyState C thm2OmittedInitSource δ η (s + 1) ω =
        banditRawState C thm2OmittedInitSource δ η (s + 1) ω := by
      rw [banditCopyState_succ, banditCommUpdate_succ, hcopy_s]
      ext i k; simp [C, detScaleComp_apply]
    have hprim_eq : banditPrimalState C thm2OmittedInitSource δ η (s + 1) ω =
        banditRawState C thm2OmittedInitSource δ η (s + 1) ω := by
      rw [banditPrimalState_succ, hcopy_eq]
      exact Optimization.metricProj_eq_self (hmem_raw (s + 1))
    refine ⟨hprim_eq, hcopy_eq, hdual_next, fun i ↦ ?_⟩; rw [hraw_eq]; exact hcand_bounds i

/-- Counterexample demonstrating that even with `ζ ≤ r` (`T = 10000`, `a = 10`, `r = 10000`,
`R = 20000`, `ζ = 1/10000 ≤ r`) and every stated hypothesis of the bandit convergence theorem
(including strictly positive costs on `domain`), omitting `+ 2 * R / (a * Real.sqrt T)` from the
pairwise constraint bound yields a strict counterexample, whereas the repaired bound holds. -/
theorem erratum_thm2_omitted_init_term :
    let P := thm2OmittedInitProblem; let C := detScaleComp (EuclideanSpace ℝ (Fin 1)) 1
    let src := thm2OmittedInitSource; let T : ℕ := 10000; let a : ℝ := 10
    let r : ℝ := 10000; let R : ℝ := 20000; let ωc : ℝ := 4 / 5
    let η : ℝ := a / Real.sqrt T; let ζ : ℝ := 1 / (T : ℝ); let δ : ℝ := 3 * 10 ^ (-6 : ℤ)
    let m : ℝ := (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)
    let G := gradNormConst P; let Gt := constrLipMax P; let Cv := constrValNorm P
    let rhsUnrepaired :=
      (1 / (T : ℝ) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt (8 * G * R / a) +
          Real.sqrt (8 * δ * a * (R + r * Real.sqrt 2) * G / r + 8 * G * R * δ * a)) +
      (1 / Real.sqrt T) *
        Real.sqrt (((32 / ωc ^ 2) * ((1 : ℝ) ^ 2) * (1 + m) * G ^ 2 + 2 * Cv ^ 2) +
          4 * Real.sqrt m * Gt * R * Cv / (r * δ * a ^ 2) + 4 * R ^ 2 * δ) +
      (1 / Real.sqrt T) *
        Real.sqrt (δ * a ^ 2 * ((32 / ωc ^ 2) * ((1 : ℝ) ^ 2) * (1 + m) * G ^ 2 + 2 * Cv ^ 2) +
          4 * Real.sqrt m * Gt * R * Cv / r) +
      (1 / (T : ℝ) ^ ((3 : ℝ) / 4)) * Real.sqrt (8 * (R + r * Real.sqrt 2) * G / (r * a))
    (∀ i, ∀ x ∈ P.domain, ∀ ξ, 0 < P.cost i x ξ) ∧
    IsSymmetricConstr P ∧ IsRegularProblem P ∧ AssumpA1 P R ∧ AssumpA2 P ∧
    AssumpA3 P ∧ AssumpA4 P ∧ AssumpA5 P 0 r ∧ IsOptimal P 0 ∧
    IsCompressionOp (Measure.dirac ()) ωc C ∧
    1 ≤ T ∧ 0 < a ∧ 0 < η ∧ 0 < δ ∧ r ≤ R / Real.sqrt 2 ∧ ζ ≤ r ∧
    (T : ℝ) ≥ 256 * a ^ 2 * (1 + m) * Gt ^ 2 / ωc ^ 2 ∧
    (1 - Real.sqrt (1 - 256 * η ^ 2 * (1 + m) * Gt ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ ∧
    δ ≤ (1 + Real.sqrt (1 - 256 * η ^ 2 * (1 + m) * Gt ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ∧
    (∀ e : DirEdge (⊤ : SimpleGraph (Fin 2)),
      rhsUnrepaired <
        ∫ ω, P.constr e (banditAvgState C src δ η T ω e.src)
          (banditAvgState C src δ η T ω e.dst) ∂src.prob ∧
      ∫ ω, P.constr e (banditAvgState C src δ η T ω e.src)
        (banditAvgState C src δ η T ω e.dst) ∂src.prob ≤
        rhsUnrepaired + 2 * R / (a * Real.sqrt T)) := by
  intro P C src T a r R ωc η ζ δ m G Gt Cv rhsUnrepaired
  have _ : IsProbabilityMeasure src.prob := src.isProb
  obtain ⟨hPos, hSymm, hReg, hA1, hA2, hA3, hA4, hA5, hOpt, hComp⟩ := thm2OmittedInitProblem_valid
  have h1T : 1 ≤ T := by dsimp only [T]; norm_num
  have hm : m = 2 := by dsimp only [m]; rw [k2_dirEdgeCount]; norm_num
  have hsqrtT : Real.sqrt T = 100 := by
    dsimp only [T]; rw [Nat.cast_ofNat, show (10000 : ℝ) = 100 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hT14 : (T : ℝ) ^ ((1 : ℝ) / 4) = 10 := by
    dsimp only [T]; rw [Nat.cast_ofNat, show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hT34 : (T : ℝ) ^ ((3 : ℝ) / 4) = 1000 := by
    dsimp only [T]; rw [Nat.cast_ofNat, show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [show (4 : ℝ) * (3 / 4) = (3 : ℝ) by norm_num]
  have hGsq : gradNormSqSum P = 2 * 10 ^ (-20 : ℤ) := by
    rw [gradNormSqSum_def, Fin.sum_univ_two]; simp [P]; norm_num
  have hG_sq : G ^ 2 = 2 * 10 ^ (-20 : ℤ) := by dsimp only [G]; rw [gradNormConst_sq, hGsq]
  have hG_nn : 0 ≤ G := gradNormConst_nonneg P
  have hG_le : G ≤ 2 * 10 ^ (-10 : ℤ) := by
    rw [← sq_le_sq₀ hG_nn (by positivity), hG_sq]; norm_num
  have hGt : Gt = 1 / 10000 := by
    let e₀ : DirEdge (⊤ : SimpleGraph (Fin 2)) := DirEdge.mk (0, 1) (by decide)
    refine le_antisymm ?_ (by simpa [Gt, P] using le_constrLipMax P e₀)
    dsimp only [Gt]; rw [constrLipMax_def]; split_ifs
    · exact Finset.sup'_le _ _ fun e _ ↦ by simp [P]
    · norm_num
  have hCv_sq : constrValNormSq P = 2 := by
    rw [constrValNormSq_def, sum_dirEdge_k2_vec]; simp [P]; norm_num
  have hCv : Cv = Real.sqrt 2 := by dsimp only [Cv]; rw [constrValNorm_def, hCv_sq]
  have hCv2 : Cv ^ 2 = 2 := by dsimp only [Cv]; rw [constrValNorm_sq, hCv_sq]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr_le : r ≤ R / Real.sqrt 2 := by
    dsimp only [r, R]; rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have hT_ge : (T : ℝ) ≥ 256 * a ^ 2 * (1 + m) * Gt ^ 2 / ωc ^ 2 := by
    rw [hm, hGt]; dsimp only [T, a, ωc]; norm_num
  have hη : η = 1 / 10 := by dsimp only [η, a]; rw [hsqrtT]; norm_num
  have h4η : 4 * η ^ 2 = 1 / 25 := by rw [hη]; norm_num
  have hδ_lo : (1 - Real.sqrt (1 - 256 * η ^ 2 * (1 + m) * Gt ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ := by
    rw [hη, hm, hGt]; dsimp only [ωc, δ]; rw [div_le_iff₀ (by norm_num), sub_le_comm]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hδ_hi : δ ≤ (1 + Real.sqrt (1 - 256 * η ^ 2 * (1 + m) * Gt ^ 2 / ωc ^ 2)) / (4 * η ^ 2) := by
    have hnn := Real.sqrt_nonneg (1 - 256 * η ^ 2 * (1 + m) * Gt ^ 2 / ωc ^ 2)
    have hcr : δ * (1 / 25 : ℝ) < 1 := by dsimp only [δ]; norm_num
    rw [h4η, le_div_iff₀ (by norm_num)]; linarith
  have hrhs_lt : rhsUnrepaired < 0.74 := by
    dsimp only [rhsUnrepaired]; rw [hT14, hsqrtT, hT34, hm, hG_sq, hGt, hCv2, hCv]
    dsimp only [a, r, R, ωc, δ]
    have ht1a : Real.sqrt (8 * G * 20000 / 10) < 0.1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      exact (show 8 * G * 20000 / 10 ≤ 8 * (2 * 10 ^ (-10 : ℤ)) * 20000 / 10 by gcongr).trans_lt
        (by norm_num)
    have ht1b : Real.sqrt (8 * (3 * 10 ^ (-6 : ℤ)) * 10 * (20000 + 10000 * Real.sqrt 2) * G /
        10000 + 8 * G * 20000 * (3 * 10 ^ (-6 : ℤ)) * 10) < 0.1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have h1 : 8 * (3 * 10 ^ (-6 : ℤ) : ℝ) * 10 * (20000 + 10000 * Real.sqrt 2) * G / 10000 ≤
          8 * (3 * 10 ^ (-6 : ℤ)) * 10 * 40000 * (2 * 10 ^ (-10 : ℤ)) / 10000 := by gcongr; linarith
      have h2 : 8 * G * 20000 * (3 * 10 ^ (-6 : ℤ) : ℝ) * 10 ≤
          8 * (2 * 10 ^ (-10 : ℤ)) * 20000 * (3 * 10 ^ (-6 : ℤ)) * 10 := by gcongr
      exact (add_le_add h1 h2).trans_lt (by norm_num)
    have h22 : 4 * Real.sqrt 2 * (1 / 10000 : ℝ) * 20000 * Real.sqrt 2 = 16 := by
      calc 4 * Real.sqrt 2 * (1 / 10000 : ℝ) * 20000 * Real.sqrt 2
          = 8 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 16 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    have ht2 : Real.sqrt (((32 / (4 / 5 : ℝ) ^ 2) * ((1 : ℝ) ^ 2) * (1 + 2) * (2 * 10 ^ (-20 : ℤ)) +
        2 * 2) + 4 * Real.sqrt 2 * (1 / 10000) * 20000 * Real.sqrt 2 /
        (10000 * (3 * 10 ^ (-6 : ℤ)) * 10 ^ 2) + 4 * 20000 ^ 2 * (3 * 10 ^ (-6 : ℤ))) < 70 := by
      rw [Real.sqrt_lt' (by norm_num), h22]; norm_num
    have ht3 : Real.sqrt ((3 * 10 ^ (-6 : ℤ)) * 10 ^ 2 * ((32 / (4 / 5 : ℝ) ^ 2) * ((1 : ℝ) ^ 2) *
        (1 + 2) * (2 * 10 ^ (-20 : ℤ)) + 2 * 2) +
        4 * Real.sqrt 2 * (1 / 10000) * 20000 * Real.sqrt 2 / 10000) < 1 := by
      rw [Real.sqrt_lt' (by norm_num), h22]; norm_num
    have ht4 : Real.sqrt (8 * (20000 + 10000 * Real.sqrt 2) * G / (10000 * 10)) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr <| (show 8 * (20000 + 10000 * Real.sqrt 2) * G /
        (10000 * 10) ≤ 8 * 40000 * (2 * 10 ^ (-10 : ℤ)) / (10000 * 10) by
          gcongr; linarith).trans_lt (by norm_num)
    linarith
  have hrhs_nn : 0 ≤ rhsUnrepaired := by
    dsimp only [rhsUnrepaired, T, a, r, R, ωc, δ, m, Gt, Cv]; positivity
  have hm_avg_gen (N : ℕ) : Measurable (fun ω ↦ banditAvgState C src δ η N ω) := by
    rw [funext fun ω ↦ banditAvgState_def C src δ η N ω]
    change Measurable
      ((1 / (N : ℝ)) • fun ω ↦ ∑ t ∈ Finset.range N, banditPrimalState C src δ η t ω)
    exact (Finset.measurable_sum (Finset.range N) fun t _ ↦
      banditPrimalState_measurable hA1 hA5 hReg (by norm_num) (by norm_num) hComp src δ η t
        ).const_smul (1 / (N : ℝ))
  have hcoord_gen (ω) (i : Fin 2) (N : ℕ) (hN_pos : 0 < (N : ℝ)) (hN_le : N ≤ 10000)
      (hN_cast : (N : ℝ) ≤ 10000) : (9899 : ℝ) ≤ banditAvgState C src δ (1 / 10) N ω i 0 := by
    rw [banditAvgState_apply, PiLp.smul_apply, smul_eq_mul,
      ← PiLp.proj_apply (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0, map_sum]; simp only [PiLp.proj_apply]
    have hsum : ∑ _ ∈ Finset.range N, (9899 : ℝ) ≤
        ∑ t ∈ Finset.range N, banditPrimalState C src δ (1 / 10) t ω i 0 := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_N : t ≤ N := Nat.le_of_lt (Finset.mem_range.mp ht)
      have hb := thm2OmittedInit_state_bounds ω t (ht_N.trans hN_le)
      have htr : (t : ℝ) ≤ 10000 := (Nat.cast_le.mpr ht_N).trans hN_cast
      dsimp only [C, src, δ]; rw [hb.1]; linarith [(hb.2.2.2 i).1]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    rw [one_div, le_inv_mul_iff₀ hN_pos]; nlinarith
  have hdom_pt (ω) (i : Fin 2) : banditAvgState C src δ η T ω i ∈ P.domain :=
    shrunkSet_subset hA1 hA5 (by norm_num) (by norm_num)
      (banditAvgState_mem C src δ η hA1 hA5 h1T ω i)
  have hint_constr (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
      Integrable (fun ω ↦ P.constr e (banditAvgState C src δ η T ω e.src)
        (banditAvgState C src δ η T ω e.dst)) src.prob := by
    have hm_avg := hm_avg_gen T
    have hm_c : Measurable (fun ω ↦ P.constr e (banditAvgState C src δ η T ω e.src)
        (banditAvgState C src δ η T ω e.dst)) := by
      simp only [P, thm2OmittedInitProblem_constr]
      exact ((((PiLp.continuous_apply 2 _ 0).measurable.comp ((PiLp.continuous_apply 2 _
        e.src).measurable.comp hm_avg)).add ((PiLp.continuous_apply 2 _ 0).measurable.comp
        ((PiLp.continuous_apply 2 _ e.dst).measurable.comp hm_avg))).div_const 20000)
    refine Integrable.of_bound hm_c.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa only [Real.norm_eq_abs, P, thm2OmittedInitProblem_constrValBound] using
      hA4.2 e _ (hdom_pt ω e.src) _ (hdom_pt ω e.dst)
  have hlhs_ge (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
      (0.9899 : ℝ) ≤ ∫ ω, P.constr e (banditAvgState C src δ η T ω e.src)
        (banditAvgState C src δ η T ω e.dst) ∂src.prob := by
    have hpt (ω : ∀ k, BanditCoordSpace 2 1 Unit (fun _ ↦ Unit) k) :
        (0.9899 : ℝ) ≤ P.constr e (banditAvgState C src δ η T ω e.src)
          (banditAvgState C src δ η T ω e.dst) := by
      have hcoord (i : Fin 2) : (9899 : ℝ) ≤ banditAvgState C src δ η T ω i 0 := by
        rw [hη]; exact hcoord_gen ω i T (by dsimp only [T]; rw [Nat.cast_ofNat]; norm_num) le_rfl
          (by dsimp only [T]; rw [Nat.cast_ofNat])
      rw [show P.constr = thm2OmittedInitProblem.constr from rfl, thm2OmittedInitProblem_constr]
      linarith [hcoord e.src, hcoord e.dst]
    refine (le_of_eq ?_).trans (integral_mono (integrable_const _) (hint_constr e) hpt)
    rw [integral_const, probReal_univ, one_smul]
  have hlhs_le (e : DirEdge (⊤ : SimpleGraph (Fin 2))) :
      ∫ ω, P.constr e (banditAvgState C src δ η T ω e.src)
        (banditAvgState C src δ η T ω e.dst) ∂src.prob ≤ 1 := by
    have hpt (ω : ∀ k, BanditCoordSpace 2 1 Unit (fun _ ↦ Unit) k) :
        P.constr e (banditAvgState C src δ η T ω e.src)
          (banditAvgState C src δ η T ω e.dst) ≤ 1 := by
      simpa only [P, thm2OmittedInitProblem_constrValBound] using
        (abs_le.mp (hA4.2 e _ (hdom_pt ω e.src) _ (hdom_pt ω e.dst))).2
    refine (integral_mono (hint_constr e) (integrable_const _) hpt).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hinit_term : 2 * R / (a * Real.sqrt T) = 40 := by rw [hsqrtT]; dsimp only [R, a]; norm_num
  refine ⟨hPos, hSymm, hReg, hA1, hA2, hA3, hA4, hA5, hOpt, hComp, h1T,
    by dsimp only [a]; norm_num, by rw [hη]; norm_num, by dsimp only [δ]; norm_num, hr_le,
    by dsimp only [ζ, T, r]; norm_num, hT_ge, hδ_lo, hδ_hi,
    fun e ↦ ⟨by linarith [hrhs_lt, hlhs_ge e], by linarith [hrhs_nn, hinit_term, hlhs_le e]⟩⟩

end Erratum5OmittedInitTerm

end Papers.arxiv_2112_12373
