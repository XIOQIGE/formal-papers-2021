module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Ahmed Arafa, Tony Q. S.
   Quek, H. Vincent Poor, "Spatiotemporal Analysis for Age of Information in Random Access
   Networks under Last-Come First-Serve with Replacement Protocol", arXiv:2109.08825 (v1),
   https://arxiv.org/abs/2109.08825. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.StationaryPalm.Shift
public import Papers.arxiv_2109_08825.Defs
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LiminfLimsup
import PaperLib.Dynamics.Ergodic.PoissonSuspension
import PaperLib.Dynamics.Ergodic.TempelmanErgodic.AveragingExamples
import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic
import PaperLib.Dynamics.Ergodic.TempelmanErgodic.MaximalPointwise
import Papers.arxiv_2109_08825.SpatialNetwork

/-!
# Quenched Pathwise Spatial Ergodic Theorems for Network AoI (Section II.C, eqs. (3)–(4))

Formalizes the quenched pathwise spatial ergodic identities of Section II.C (`AoI_RAN_TWC_v3.tex`,
lines 283–294, eqs. (3)–(4)) for a homogeneous planar Poisson point process `N` of intensity
`λ > 0`:
$$\limsup_{R \to \infty} \frac{\int_{B(0, R)} f(\theta_x N(\omega))\,dN(\omega)(x)}
  {N(\omega)(B(0, R))} = \mathbb{E}\big[f(N + \delta_0)\big] \quad P\text{-a.s.}$$

The proof combines:
1. Nullity of spatial translations on `(EuclideanSpace ℝ (Fin 2), ENNReal.ofReal λ • volume)`
   and ergodicity of the Poisson suspension via
   `MeasureTheory.isNullFamily_iff_poissonSuspension_ergodic`.
2. Tempelman's pointwise ergodic theorem for growing Euclidean balls via
   `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_of_convex_ball_subset_euclidean`.
3. A unit-ball Fubini–Tonelli smoothing sandwich bridging Lebesgue orbit averages over `B(0, R ± 1)`
   to point-process sums over `B(0, R)`, together with Slivnyak's formula.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma volume_ball_e2 {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure E2) (Metric.ball 0 R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (pow_nonneg hR 2), mul_comm]

private lemma volume_ball_e2_sub (x : E2) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure E2) (Metric.ball x R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hball : Metric.ball x R = (fun y : E2 ↦ y - x) ⁻¹' Metric.ball 0 R := by
    ext y; simp [Metric.mem_ball, dist_eq_norm]
  rw [hball, ← Measure.map_apply (measurable_sub_const x) Metric.isOpen_ball.measurableSet,
    map_sub_right_eq_self, volume_ball_e2 hR]

private instance instSigmaFinite_smul_volume_e2 (lam : ℝ) :
    SigmaFinite (ENNReal.ofReal lam • (volume : Measure E2)) := by
  rw [ENNReal.ofReal]; infer_instance

private lemma smul_volume_isAddRightInvariant (c : ℝ≥0∞) :
    (c • (volume : Measure E2)).IsAddRightInvariant :=
  ⟨fun _ ↦ by
    rw [Measure.map_smul _ (measurable_add_const _).aemeasurable, map_add_right_eq_self]⟩

private lemma isNullFamily_shift_smul_volume {lam : ℝ} (hlam : 0 < lam) :
    IsNullFamily (fun (g : Multiplicative E2) (y : E2) ↦ y - Multiplicative.toAdd g)
      (ENNReal.ofReal lam • (volume : Measure E2)) := by
  let ℓ : Measure E2 := ENNReal.ofReal lam • (volume : Measure E2)
  have hlam_pos : (0 : ℝ≥0∞) < ENNReal.ofReal lam := ENNReal.ofReal_pos.mpr hlam
  intro A hA hinv
  by_cases hAtop : ℓ A = ⊤
  · exact Or.inr hAtop
  · left
    have hvol_lt : volume A < ∞ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hAtop
      simp [ℓ, htop, hlam_pos.ne']
    have hvolA_eq_zero : volume A = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      have hdiff_null : (⋂ n : ℕ, A \ Metric.ball (0 : E2) (n : ℝ)) = ∅ := by
        ext x
        simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall, not_and,
          not_not, Metric.mem_ball, dist_zero_right]
        obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
        exact ⟨n, fun _ ↦ hn⟩
      have hmono : ∀ n m : ℕ, n ≤ m →
          A \ Metric.ball (0 : E2) (m : ℝ) ⊆ A \ Metric.ball (0 : E2) (n : ℝ) :=
        fun _ _ hnm ↦ Set.sdiff_subset_sdiff_right (Metric.ball_subset_ball (Nat.cast_le.mpr hnm))
      have htend : Tendsto (fun n : ℕ ↦ volume (A \ Metric.ball (0 : E2) (n : ℝ)))
          atTop (𝓝 (volume (⋂ n : ℕ, A \ Metric.ball (0 : E2) (n : ℝ)))) :=
        tendsto_measure_iInter_atTop
          (fun n ↦ (hA.diff Metric.isOpen_ball.measurableSet).nullMeasurableSet)
          (fun m n hmn ↦ hmono m n hmn) ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hvol_lt).ne⟩
      rw [hdiff_null, measure_empty] at htend
      have hhalf : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
      have hev := (ENNReal.tendsto_nhds_zero.mp htend) ((ε : ℝ≥0∞) / 2) hhalf
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      let a : E2 := (2 * (N : ℝ) + 2) • unitCircleDir 0
      have ha_norm : ‖a‖ = 2 * (N : ℝ) + 2 := by
        simp [a, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ) + 2)]
      have hmp : MeasurePreserving (fun y : E2 ↦ y - a) volume volume :=
        ⟨measurable_id.sub measurable_const, map_sub_right_eq_self volume a⟩
      have hinv_a : (fun y : E2 ↦ y - a) ⁻¹' A =ᵐ[volume] A := by
        have ha_inv :
            (fun y : E2 ↦ y - Multiplicative.toAdd (Multiplicative.ofAdd a)) ⁻¹' A =ᵐ[ℓ] A :=
          hinv (Multiplicative.ofAdd a)
        rw [toAdd_ofAdd, ae_eq_set] at ha_inv
        rw [ae_eq_set]
        exact ⟨(mul_eq_zero.mp ha_inv.1).resolve_left hlam_pos.ne',
          (mul_eq_zero.mp ha_inv.2).resolve_left hlam_pos.ne'⟩
      have hvol_eq : volume A = volume (A ∩ (fun y : E2 ↦ y - a) ⁻¹' A) :=
        calc volume A = volume (A ∩ A) := by rw [inter_self]
          _ = volume (A ∩ (fun y : E2 ↦ y - a) ⁻¹' A) :=
            measure_congr (ae_eq_set_inter (by rfl) hinv_a.symm)
      have hdisj : Disjoint (Metric.ball (0 : E2) (N : ℝ))
          ((fun y : E2 ↦ y - a) ⁻¹' Metric.ball (0 : E2) (N : ℝ)) := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        simp only [mem_preimage, Metric.mem_ball, dist_zero_right] at hy1 hy2
        have htri : ‖a‖ ≤ ‖y‖ + ‖y - a‖ := by
          calc ‖a‖ = ‖y - (y - a)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖y‖ + ‖y - a‖ := norm_sub_le y (y - a)
        linarith
      have hsub : A ∩ (fun y : E2 ↦ y - a) ⁻¹' A ⊆
          (A \ Metric.ball (0 : E2) (N : ℝ)) ∪
            ((fun y : E2 ↦ y - a) ⁻¹' (A \ Metric.ball (0 : E2) (N : ℝ))) := by
        intro y ⟨hy1, hy2⟩
        by_cases hball : y ∈ Metric.ball (0 : E2) (N : ℝ)
        · right
          refine ⟨hy2, ?_⟩
          exact Set.disjoint_left.mp hdisj hball
        · exact Or.inl ⟨hy1, hball⟩
      have hpre_vol : volume ((fun y : E2 ↦ y - a) ⁻¹' (A \ Metric.ball (0 : E2) (N : ℝ))) =
          volume (A \ Metric.ball (0 : E2) (N : ℝ)) :=
        hmp.measure_preimage (hA.diff Metric.isOpen_ball.measurableSet).nullMeasurableSet
      calc volume A = volume (A ∩ (fun y : E2 ↦ y - a) ⁻¹' A) := hvol_eq
        _ ≤ volume ((A \ Metric.ball (0 : E2) (N : ℝ)) ∪
              ((fun y : E2 ↦ y - a) ⁻¹' (A \ Metric.ball (0 : E2) (N : ℝ)))) :=
            measure_mono hsub
        _ ≤ volume (A \ Metric.ball (0 : E2) (N : ℝ)) +
              volume ((fun y : E2 ↦ y - a) ⁻¹' (A \ Metric.ball (0 : E2) (N : ℝ))) :=
            measure_union_le _ _
        _ = volume (A \ Metric.ball (0 : E2) (N : ℝ)) +
              volume (A \ Metric.ball (0 : E2) (N : ℝ)) := by rw [hpre_vol]
        _ ≤ (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := add_le_add (hN N le_rfl) (hN N le_rfl)
        _ = (ε : ℝ≥0∞) := ENNReal.add_halves _
        _ ≤ 0 + (ε : ℝ≥0∞) := by rw [zero_add]
    simp [hvolA_eq_zero]

private def locFinBall (n : ℕ) : Set E2 := Metric.ball (0 : E2) ((n : ℝ) + 1)

private lemma measurableSet_locFinBall (n : ℕ) : MeasurableSet (locFinBall n) :=
  Metric.isOpen_ball.measurableSet

private lemma iUnion_locFinBall : ⋃ n : ℕ, locFinBall n = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, locFinBall, Metric.mem_ball, dist_zero_right]
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact ⟨n, lt_trans hn (lt_add_one _)⟩

private abbrev LocFinConfig : Type := {ν : Measure E2 // ∀ n : ℕ, ν (locFinBall n) < ∞}

private lemma measurableSet_locFinSet :
    MeasurableSet {ν : Measure E2 | ∀ n : ℕ, ν (locFinBall n) < ∞} := by
  have heq : {ν : Measure E2 | ∀ n : ℕ, ν (locFinBall n) < ∞} =
      ⋂ n : ℕ, {ν : Measure E2 | ν (locFinBall n) < ∞} := by
    ext ν; simp
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_lt (Measure.measurable_coe (measurableSet_locFinBall n)) measurable_const

private lemma shift_mem_locFin {ν : Measure E2} (hν : ∀ n : ℕ, ν (locFinBall n) < ∞)
    (x : E2) (n : ℕ) : ν.shift x (locFinBall n) < ∞ := by
  rw [Measure.shift_apply]
  let m : ℕ := n + Nat.ceil ‖x‖ + 1
  have hsub : (fun y : E2 ↦ y - x) ⁻¹' locFinBall n ⊆ locFinBall m := by
    intro y hy
    simp only [mem_preimage, locFinBall, Metric.mem_ball, dist_zero_right] at hy ⊢
    have hx_le : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    have hm : ((m : ℝ) + 1) = (n : ℝ) + (Nat.ceil ‖x‖ : ℝ) + 2 := by
      simp [m]; ring
    linarith
  exact (measure_mono hsub).trans_lt (hν m)

private def locFinShift (x : E2) (ν : LocFinConfig) : LocFinConfig :=
  ⟨ν.1.shift x, shift_mem_locFin ν.2 x⟩

private lemma locFinConfig_sigmaFinite (ν : LocFinConfig) : SigmaFinite ν.1 :=
  ⟨⟨{ set := locFinBall
      set_mem := fun _ ↦ trivial
      finite := ν.2
      spanning := iUnion_locFinBall }⟩⟩

private lemma measurable_uncurry_locFinShift :
    Measurable (Function.uncurry locFinShift) := by
  refine Measurable.subtype_mk ?_
  let S_prod : Set (E2 × Measure E2) := {q | ∀ n : ℕ, q.2 (locFinBall n) < ∞}
  let tr : E2 × Measure E2 → Measure E2 := S_prod.indicator fun q ↦ q.2.shift q.1
  have htr : Measurable tr :=
    Measure.measurable_indicator_forall_lt_top_shift measurableSet_locFinBall iUnion_locFinBall
  have hcomp : (fun p : E2 × LocFinConfig ↦ p.2.1.shift p.1) =
      fun p ↦ tr (p.1, p.2.1) := funext fun p ↦ by
    dsimp only [tr, S_prod]
    rw [indicator_of_mem (show (p.1, p.2.1) ∈ S_prod from p.2.2)]
  rw [hcomp]
  exact htr.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))

private noncomputable def toLocFinConfig (ν : Measure E2) : LocFinConfig :=
  @dite _ (∀ n : ℕ, ν (locFinBall n) < ∞) (Classical.propDecidable _)
    (fun h ↦ ⟨ν, h⟩) (fun _ ↦ ⟨0, fun _ ↦ by simp⟩)

private lemma measurable_toLocFinConfig : Measurable toLocFinConfig := by
  classical
  refine Measurable.subtype_mk ?_
  have heq : (fun ν : Measure E2 ↦ (toLocFinConfig ν).1) =
      fun ν ↦ @ite _ (ν ∈ {μ : Measure E2 | ∀ n : ℕ, μ (locFinBall n) < ∞})
        (Classical.propDecidable _) ν 0 := by
    ext ν
    by_cases h : ∀ n : ℕ, ν (locFinBall n) < ∞
    · simp [toLocFinConfig, h]
    · simp [toLocFinConfig, h]
  change Measurable (fun ν : Measure E2 ↦ (toLocFinConfig ν).1)
  rw [heq]
  exact Measurable.ite measurableSet_locFinSet measurable_id measurable_const

private lemma isErgodicAddAction_locFinShift {lam : ℝ} (hlam : 0 < lam) :
    let ℓ : Measure E2 := ENNReal.ofReal lam • (volume : Measure E2)
    let P_fin : Measure LocFinConfig := ℓ.poissonLaw.map toLocFinConfig
    IsProbabilityMeasure P_fin ∧
      PaperLib.MeasureTheory.IsMeasurePreservingAddAction locFinShift P_fin ∧
      PaperLib.MeasureTheory.IsErgodicAddAction locFinShift P_fin ∧
      P_fin.map Subtype.val = ℓ.poissonLaw := by
  classical
  intro ℓ P_fin
  have h_ae_fin : ∀ᵐ ν ∂ℓ.poissonLaw, ∀ n : ℕ, ν (locFinBall n) < ∞ := by
    rw [ae_all_iff]
    intro n
    have hprm := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw ℓ
    exact hprm.ae_lt_top (measurableSet_locFinBall n) (by
      change ENNReal.ofReal lam * volume (locFinBall n) < ∞
      rw [locFinBall, volume_ball_e2 (by positivity)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have htoFin_meas : Measurable toLocFinConfig := measurable_toLocFinConfig
  have hmap_val : P_fin.map Subtype.val = ℓ.poissonLaw := by
    dsimp only [P_fin]
    rw [Measure.map_map measurable_subtype_coe htoFin_meas]
    have hae_id : (Subtype.val ∘ toLocFinConfig) =ᵐ[ℓ.poissonLaw] id :=
      h_ae_fin.mono fun ν hν ↦ by simp [toLocFinConfig, hν]
    rw [Measure.map_congr hae_id, Measure.map_id]
  have hprob_P : IsProbabilityMeasure ℓ.poissonLaw :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw ℓ).isProbabilityMeasure
  have hprob_fin : IsProbabilityMeasure P_fin :=
    (Measure.isProbabilityMeasure_map_iff htoFin_meas.aemeasurable).mpr hprob_P
  have hnull : IsNullFamily (fun (g : Multiplicative E2) (y : E2) ↦ y - Multiplicative.toAdd g) ℓ :=
    isNullFamily_shift_smul_volume hlam
  have hT_mp : ∀ g : Multiplicative E2,
      MeasurePreserving (fun y : E2 ↦ y - Multiplicative.toAdd g) ℓ ℓ := fun g ↦
    ⟨measurable_sub_const _, by
      change (ENNReal.ofReal lam • volume).map (fun y ↦ y - Multiplicative.toAdd g) =
        ENNReal.ofReal lam • volume
      rw [Measure.map_smul _ (measurable_sub_const _).aemeasurable, map_sub_right_eq_self]⟩
  have hT_one : (fun y : E2 ↦ y - Multiplicative.toAdd (1 : Multiplicative E2)) =ᵐ[ℓ] id :=
    ae_of_all _ fun y ↦ by simp
  have hT_mul : ∀ g h : Multiplicative E2,
      (fun y : E2 ↦ y - Multiplicative.toAdd (g * h)) =ᵐ[ℓ]
        (fun y : E2 ↦ y - Multiplicative.toAdd g) ∘ (fun y : E2 ↦ y - Multiplicative.toAdd h) :=
    fun g h ↦ ae_of_all _ fun y ↦ by simp [sub_sub, add_comm]
  have herg_fam : IsFamilyErgodic
      (fun (g : Multiplicative E2) (θ : Measure E2) ↦
        θ.map (fun y ↦ y - Multiplicative.toAdd g)) ℓ.poissonLaw :=
    (isNullFamily_iff_poissonSuspension_ergodic hT_mp hT_one hT_mul).mp hnull
  have herg_shift : ∀ s : Set (Measure E2), MeasurableSet s →
      (∀ x : E2, (fun θ : Measure E2 ↦ θ.shift x) ⁻¹' s =ᵐ[ℓ.poissonLaw] s) →
      ℓ.poissonLaw s = 0 ∨ ℓ.poissonLaw sᶜ = 0 := by
    intro s hs hinv
    refine herg_fam.2 s hs fun g ↦ ?_
    simpa only [Measure.shift_def] using hinv (Multiplicative.toAdd g)
  have hmp_shift : ∀ x : E2,
      MeasurePreserving (fun θ : Measure E2 ↦ θ.shift x) ℓ.poissonLaw ℓ.poissonLaw := by
    intro x
    simpa only [Measure.shift_def, toAdd_ofAdd] using herg_fam.1 (Multiplicative.ofAdd x)
  have hmp_fin : ∀ x : E2, MeasurePreserving (locFinShift x) P_fin P_fin := by
    intro x
    have hloc_meas : Measurable (locFinShift x) :=
      measurable_uncurry_locFinShift.comp (measurable_const.prodMk measurable_id)
    refine ⟨hloc_meas, ?_⟩
    have hmap_eq : (P_fin.map (locFinShift x)).map Subtype.val = P_fin.map Subtype.val := by
      rw [Measure.map_map measurable_subtype_coe hloc_meas]
      have hcomm : Subtype.val ∘ locFinShift x = (fun θ : Measure E2 ↦ θ.shift x) ∘ Subtype.val :=
        rfl
      rw [hcomm, ← Measure.map_map (Measure.measurable_shift x) measurable_subtype_coe, hmap_val,
        (hmp_shift x).map_eq]
    have h_emb : MeasurableEmbedding (Subtype.val : LocFinConfig → Measure E2) :=
      MeasurableEmbedding.subtype_coe measurableSet_locFinSet
    exact h_emb.map_injective hmap_eq
  have hmp_act : PaperLib.MeasureTheory.IsMeasurePreservingAddAction locFinShift P_fin :=
    ⟨fun ν ↦ Subtype.ext (Measure.shift_zero ν.1),
     fun x y ν ↦ Subtype.ext (by
       change ν.1.shift (x + y) = (ν.1.shift y).shift x
       rw [Measure.shift_shift, add_comm]),
     measurable_uncurry_locFinShift, hmp_fin⟩
  have herg_act : PaperLib.MeasureTheory.IsErgodicAddAction locFinShift P_fin := by
    rw [PaperLib.MeasureTheory.isErgodicAddAction_iff]
    intro s hs hinv
    have h_emb : MeasurableEmbedding (Subtype.val : LocFinConfig → Measure E2) :=
      MeasurableEmbedding.subtype_coe measurableSet_locFinSet
    let t : Set (Measure E2) := Subtype.val '' s
    have ht_meas : MeasurableSet t := h_emb.measurableSet_image.mpr hs
    have hpre : Subtype.val ⁻¹' t = s := h_emb.injective.preimage_image s
    have ht_inv : ∀ x : E2, (fun θ : Measure E2 ↦ θ.shift x) ⁻¹' t =ᵐ[ℓ.poissonLaw] t := by
      intro x
      have hx := hinv x
      have hpre_shift : Subtype.val ⁻¹' ((fun θ : Measure E2 ↦ θ.shift x) ⁻¹' t) =
          locFinShift x ⁻¹' s := by
        ext ν
        simp only [mem_preimage, t, locFinShift]
        refine ⟨fun ⟨ν', h1, h2⟩ ↦ ?_, fun h ↦ ⟨locFinShift x ν, h, rfl⟩⟩
        have heq : ν' = locFinShift x ν := Subtype.ext h2
        change locFinShift x ν ∈ s
        rw [← heq]; exact h1
      have hsymm : ℓ.poissonLaw (symmDiff t ((fun θ : Measure E2 ↦ θ.shift x) ⁻¹' t)) = 0 := by
        rw [← hmap_val, Measure.map_apply h_emb.measurable (ht_meas.symmDiff
          ((Measure.measurable_shift x) ht_meas)),
          preimage_symmDiff, hpre, hpre_shift]
        exact hx
      rw [ae_eq_set]
      rw [symmDiff_def, measure_union_null_iff] at hsymm
      exact ⟨hsymm.2, hsymm.1⟩
    rcases herg_shift t ht_meas ht_inv with h0 | h0
    · left; rw [← hpre, ← Measure.map_apply h_emb.measurable ht_meas, hmap_val]; exact h0
    · right
      have hpre_c : Subtype.val ⁻¹' tᶜ = sᶜ := by rw [preimage_compl, hpre]
      rw [← hpre_c, ← Measure.map_apply h_emb.measurable ht_meas.compl, hmap_val]; exact h0
  exact ⟨hprob_fin, hmp_act, herg_act, hmap_val⟩

private lemma lt_top_of_mul_lt_top {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hab : a * b < ∞) : b < ∞ := by
  rw [lt_top_iff_ne_top]
  intro htop
  rw [htop, ENNReal.mul_top ha0] at hab
  exact lt_irrefl ⊤ hab

private lemma unitBall_sandwich_lintegral {f : Measure E2 → ℝ≥0∞} (hf : Measurable f)
    (ν : LocFinConfig) {R : ℝ} (hR : 1 < R) :
    (∫⁻ y in Metric.ball (0 : E2) (R - 1),
        ∫⁻ z in Metric.ball (0 : E2) 1, f ((ν.1.shift y).shift z) ∂(ν.1.shift y) ∂volume) ≤
      ENNReal.ofReal Real.pi *
        ∫⁻ x in Metric.ball (0 : E2) R, f (ν.1.shift x) ∂ν.1 ∧
    ENNReal.ofReal Real.pi *
        ∫⁻ x in Metric.ball (0 : E2) R, f (ν.1.shift x) ∂ν.1 ≤
      ∫⁻ y in Metric.ball (0 : E2) (R + 1),
        ∫⁻ z in Metric.ball (0 : E2) 1, f ((ν.1.shift y).shift z) ∂(ν.1.shift y) ∂volume := by
  have _ : SigmaFinite ν.1 := locFinConfig_sigmaFinite ν
  have htr : Measurable fun q : E2 × Measure E2 ↦
      {p : E2 × Measure E2 | ∀ n : ℕ, p.2 (locFinBall n) < ∞}.indicator (fun p ↦ p.2.shift p.1) q :=
    Measure.measurable_indicator_forall_lt_top_shift measurableSet_locFinBall iUnion_locFinBall
  have hf_shift_meas : Measurable fun x : E2 ↦ f (ν.1.shift x) := by
    have heq : (fun x : E2 ↦ f (ν.1.shift x)) = fun x ↦
        f ({p : E2 × Measure E2 | ∀ n : ℕ, p.2 (locFinBall n) < ∞}.indicator
          (fun p ↦ p.2.shift p.1) (x, ν.1)) := by
      ext x
      rw [indicator_of_mem (show (x, ν.1) ∈ {p : E2 × Measure E2 | ∀ n, p.2 (locFinBall n) < ∞}
        from ν.2)]
    rw [heq]; exact hf.comp (htr.comp (measurable_id.prodMk measurable_const))
  have h_identity : ∀ r : ℝ, 0 ≤ r →
      (∫⁻ y in Metric.ball (0 : E2) r,
          ∫⁻ z in Metric.ball (0 : E2) 1, f ((ν.1.shift y).shift z) ∂(ν.1.shift y) ∂volume) =
        ∫⁻ x, f (ν.1.shift x) *
          (volume : Measure E2) (Metric.ball (0 : E2) r ∩ Metric.ball x 1) ∂ν.1 := by
    intro r _
    have hinner : ∀ y : E2,
        (∫⁻ z in Metric.ball (0 : E2) 1, f ((ν.1.shift y).shift z) ∂(ν.1.shift y)) =
          ∫⁻ x, (Metric.ball y 1).indicator (fun x ↦ f (ν.1.shift x)) x ∂ν.1 := by
      intro y
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, Measure.lintegral_shift _ _ (by
        refine Measurable.indicator ?_ Metric.isOpen_ball.measurableSet
        have hcomp : (fun z : E2 ↦ f ((ν.1.shift y).shift z)) =
            fun z ↦ f (ν.1.shift (y + z)) := funext fun z ↦ by rw [Measure.shift_shift]
        rw [hcomp]
        exact hf_shift_meas.comp (measurable_const.add measurable_id))]
      refine lintegral_congr fun x ↦ ?_
      have hmem : x - y ∈ Metric.ball (0 : E2) 1 ↔ x ∈ Metric.ball y 1 := by
        simp [Metric.mem_ball, dist_eq_norm]
      by_cases hx : x ∈ Metric.ball y 1
      · have hx' : x - y ∈ Metric.ball (0 : E2) 1 := hmem.mpr hx
        rw [indicator_of_mem hx', indicator_of_mem hx, Measure.shift_shift, add_sub_cancel]
      · have hx' : x - y ∉ Metric.ball (0 : E2) 1 := fun h ↦ hx (hmem.mp h)
        rw [indicator_of_notMem hx', indicator_of_notMem hx]
    simp_rw [hinner]
    have hjoint : Measurable fun p : E2 × E2 ↦
        (Metric.ball p.1 1).indicator (fun x ↦ f (ν.1.shift x)) p.2 := by
      have hset : MeasurableSet {p : E2 × E2 | p.2 ∈ Metric.ball p.1 1} :=
        measurableSet_lt (measurable_norm.comp (measurable_snd.sub measurable_fst)) measurable_const
      have heq : (fun p : E2 × E2 ↦
          (Metric.ball p.1 1).indicator (fun x ↦ f (ν.1.shift x)) p.2) =
          {p : E2 × E2 | p.2 ∈ Metric.ball p.1 1}.indicator (fun p ↦ f (ν.1.shift p.2)) := by
        ext ⟨y, x⟩
        by_cases h : x ∈ Metric.ball y 1
        · rw [indicator_of_mem h,
            indicator_of_mem (show (y, x) ∈ {p : E2 × E2 | p.2 ∈ Metric.ball p.1 1} from h)]
        · rw [indicator_of_notMem h,
            indicator_of_notMem (show (y, x) ∉ {p : E2 × E2 | p.2 ∈ Metric.ball p.1 1} from h)]
      rw [heq]; exact (hf_shift_meas.comp measurable_snd).indicator hset
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hind : ∀ y : E2, (Metric.ball y 1).indicator (fun z ↦ f (ν.1.shift z)) x =
        (Metric.ball x 1).indicator (fun _ ↦ f (ν.1.shift x)) y := by
      intro y
      by_cases hy : y ∈ Metric.ball x 1
      · have hy' : x ∈ Metric.ball y 1 := by simpa [Metric.mem_ball, dist_comm] using hy
        rw [indicator_of_mem hy, indicator_of_mem hy']
      · have hy' : x ∉ Metric.ball y 1 := by simpa [Metric.mem_ball, dist_comm] using hy
        rw [indicator_of_notMem hy, indicator_of_notMem hy']
    rw [setLIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun y _ ↦ hind y),
      setLIntegral_indicator Metric.isOpen_ball.measurableSet,
      lintegral_const, Measure.restrict_apply_univ, inter_comm]
  constructor
  · rw [h_identity (R - 1) (by linarith), ← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← lintegral_const_mul _ (hf_shift_meas.indicator Metric.isOpen_ball.measurableSet)]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : E2) R
    · rw [indicator_of_mem hx, mul_comm]
      have hvol1 : (volume : Measure E2) (Metric.ball x 1) = ENNReal.ofReal Real.pi := by
        simp [volume_ball_e2_sub x zero_le_one]
      gcongr
      exact (measure_mono inter_subset_right).trans_eq hvol1
    · have hempty : Metric.ball (0 : E2) (R - 1) ∩ Metric.ball x 1 = ∅ := by
        ext y
        simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_empty_iff_false,
          iff_false, not_and] at hx ⊢
        intro hy1 hy2
        have hx_le : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have htri : ‖x‖ ≤ ‖y‖ + dist y x := by
          calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
            _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
            _ = ‖y‖ + dist y x := by rw [dist_comm, dist_eq_norm]
        linarith
      rw [hempty, measure_empty, mul_zero]; exact bot_le
  · rw [h_identity (R + 1) (by linarith), ← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← lintegral_const_mul _ (hf_shift_meas.indicator Metric.isOpen_ball.measurableSet)]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : E2) R
    · rw [indicator_of_mem hx, mul_comm]
      have hsub : Metric.ball x 1 ⊆ Metric.ball (0 : E2) (R + 1) := by
        intro y hy
        simp only [Metric.mem_ball, dist_zero_right] at hx hy ⊢
        have htri : ‖y‖ ≤ ‖x‖ + dist y x := by
          calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
            _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
            _ = ‖x‖ + dist y x := by rw [dist_eq_norm]
        linarith
      rw [inter_eq_right.mpr hsub]
      have hvol1 : (volume : Measure E2) (Metric.ball x 1) = ENNReal.ofReal Real.pi := by
        simp [volume_ball_e2_sub x zero_le_one]
      rw [hvol1]
    · rw [indicator_of_notMem hx, mul_zero]; exact bot_le

/-- **Quenched pathwise disk-area spatial average convergence** for nonnegative Palm-integrable
shift-covariant observables on a homogeneous planar PPP `N` of intensity `lam > 0`. -/
theorem ae_tendsto_spatialAvg_ball_of_ppp_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    {f : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ} (hf : Measurable f)
    (hf0 : ∀ ν, 0 ≤ f ν) (hfint : Integrable (fun ω ↦ f (N ω + Measure.dirac 0)) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹ *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f ((N ω).shift x) ∂N ω)
        atTop (𝓝 (lam * ∫ ω', f (N ω' + Measure.dirac 0) ∂P)) := by
  classical
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let ℓ : Measure E2 := ENNReal.ofReal lam • (volume : Measure E2)
  let P_fin : Measure LocFinConfig := ℓ.poissonLaw.map toLocFinConfig
  obtain ⟨hprob_fin, hmp_act, herg_act, hmap_val⟩ := isErgodicAddAction_locFinShift hlam
  have havg_seq : PaperLib.MeasureTheory.IsPointwiseAveragingSetSeq.{0, 0}
      (volume : Measure E2) locFinBall :=
    PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_of_convex_ball_subset_euclidean
      (fun m n hmn ↦ Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1))
      (fun n ↦ convex_ball _ _)
      measurableSet_locFinBall
      (fun n ↦ Metric.isBounded_ball)
      (fun n ↦ Subset.rfl)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let tr : E2 × Measure E2 → Measure E2 :=
    {p : E2 × Measure E2 | ∀ n : ℕ, p.2 (locFinBall n) < ∞}.indicator fun p ↦ p.2.shift p.1
  have htr : Measurable tr :=
    Measure.measurable_indicator_forall_lt_top_shift measurableSet_locFinBall iUnion_locFinBall
  let G_enn : Measure E2 → ℝ≥0∞ :=
    {μ : Measure E2 | μ (Metric.ball 0 1) < ∞}.indicator fun μ ↦
      ∫⁻ z in Metric.ball (0 : E2) 1, ENNReal.ofReal (f (tr (z, μ))) ∂μ
  have hG_enn_meas : Measurable G_enn :=
    Measure.measurable_indicator_lt_top_setLIntegral Metric.isOpen_ball.measurableSet
      (hf.ennreal_ofReal.comp htr)
  let g_enn : LocFinConfig → ℝ≥0∞ := fun ν ↦
    ∫⁻ z in Metric.ball (0 : E2) 1, ENNReal.ofReal (f (ν.1.shift z)) ∂ν.1
  have hg_enn_eq : g_enn = G_enn ∘ Subtype.val := by
    ext ν
    dsimp only [Function.comp_apply, G_enn, g_enn]
    rw [indicator_of_mem (show ν.1 (Metric.ball 0 1) < ∞ from by simpa [locFinBall] using ν.2 0)]
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
    dsimp only [tr]
    rw [indicator_of_mem (show (z, ν.1) ∈ {p : E2 × Measure E2 | ∀ n, p.2 (locFinBall n) < ∞}
      from ν.2)]
  have hg_enn_meas : Measurable g_enn := hg_enn_eq ▸ hG_enn_meas.comp measurable_subtype_coe
  let g : LocFinConfig → ℝ := fun ν ↦ Real.pi⁻¹ * (g_enn ν).toReal
  have hg_meas : Measurable g := measurable_const.mul hg_enn_meas.ennreal_toReal
  have hL_eq : ∫⁻ ν, g_enn ν ∂P_fin =
      ENNReal.ofReal (lam * Real.pi) * ∫⁻ ω, ENNReal.ofReal (f (N ω + Measure.dirac 0)) ∂P := by
    have hg_comp : ∀ ν, g_enn ν = G_enn ν.1 := fun ν ↦ congrFun hg_enn_eq ν
    simp_rw [hg_comp]
    rw [← lintegral_map hG_enn_meas measurable_subtype_coe, hmap_val,
      ← hN.map_eq_poissonLaw, lintegral_map hG_enn_meas hN.measurable]
    have h_ae_fin : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (locFinBall n) < ∞ := by
      rw [ae_all_iff]; intro n
      exact hN.ae_lt_top (measurableSet_locFinBall n) (by
        change ENNReal.ofReal lam * volume (locFinBall n) < ∞
        rw [locFinBall, volume_ball_e2 (by positivity)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    have hcongr : (fun ω ↦ G_enn (N ω)) =ᵐ[P]
        fun ω ↦ ∫⁻ z in Metric.ball (0 : E2) 1, ENNReal.ofReal (f ((N ω).shift z)) ∂N ω :=
      h_ae_fin.mono fun ω hω ↦ by
        dsimp only [G_enn]
        rw [indicator_of_mem (show N ω (Metric.ball 0 1) < ∞ from by simpa [locFinBall] using hω 0)]
        refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
        dsimp only [tr]
        rw [indicator_of_mem (show (z, N ω) ∈ {p : E2 × Measure E2 | ∀ n, p.2 (locFinBall n) < ∞}
          from hω)]
    rw [lintegral_congr_ae hcongr]
    have hsliv := (lintegral_ball_shift_eq_slivnyak hlam hN zero_lt_one hf.ennreal_ofReal).1
    have hmul := congrArg (ENNReal.ofReal (lam * Real.pi * 1 ^ 2) * ·) hsliv
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top, one_mul] at hmul
    simpa only [mul_one, one_pow] using hmul
  have hg_enn_lint_lt : ∫⁻ ν, g_enn ν ∂P_fin < ∞ := by
    rw [hL_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfint.lintegral_lt_top
  have hg_int : Integrable g P_fin := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have hg_norm : ∀ ν, ‖g ν‖ₑ = ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (g_enn ν).toReal :=
      fun ν ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (by positivity)]
    have hnorm_eq : (fun ν ↦ ‖g ν‖ₑ) =
        fun ν ↦ ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (g_enn ν).toReal :=
      funext hg_norm
    change ∫⁻ ν, ‖g ν‖ₑ ∂P_fin < ∞
    rw [hnorm_eq, lintegral_const_mul _ hg_enn_meas.ennreal_toReal.ennreal_ofReal]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_mono fun ν ↦ ENNReal.ofReal_toReal_le).trans_lt hg_enn_lint_lt)
  have hg_integral_eq : ∫ ν, g ν ∂P_fin = lam * ∫ ω, f (N ω + Measure.dirac 0) ∂P := by
    have hae_lt : ∀ᵐ ν ∂P_fin, g_enn ν < ∞ := ae_lt_top hg_enn_meas hg_enn_lint_lt.ne
    have h1 : ∫ ν, g ν ∂P_fin = Real.pi⁻¹ * ∫ ν, (g_enn ν).toReal ∂P_fin := by
      dsimp only [g]
      rw [integral_const_mul]
    have hadd0_meas : Measurable fun ω ↦ N ω + Measure.dirac (0 : E2) :=
      (Measure.measurable_add_dirac.comp (measurable_const.prodMk measurable_id)).comp hN.measurable
    rw [h1, integral_toReal hg_enn_meas.aemeasurable hae_lt, hL_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ hf0 _)
        (hf.comp hadd0_meas).aestronglyMeasurable]
    field_simp [Real.pi_pos.ne']
  have herg_ae : ∀ᵐ ν ∂P_fin,
      Tendsto (fun n : ℕ ↦
          PaperLib.MeasureTheory.addActionSetAvg volume (locFinBall n) locFinShift g ν)
        atTop (𝓝 (lam * ∫ ω, f (N ω + Measure.dirac 0) ∂P)) := by
    have h := havg_seq.tendsto_integral_of_isErgodicAddAction hmp_act herg_act hg_int
    exact h.mono fun ν hν ↦ by simpa only [← hg_integral_eq] using hν
  have hae_ball_int : ∀ᵐ ν ∂P_fin, ∀ n : ℕ,
      (∀ᵐ y ∂(volume.restrict (locFinBall n)), g_enn (locFinShift y ν) < ∞) ∧
        IntegrableOn (fun y ↦ g (locFinShift y ν)) (locFinBall n) volume := by
    rw [ae_all_iff]
    intro n
    have hvol_fin : volume (locFinBall n) ≠ ∞ := by
      rw [locFinBall, volume_ball_e2 (by positivity)]; exact ENNReal.ofReal_ne_top
    have _ : IsFiniteMeasure (volume.restrict (locFinBall n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin.lt_top⟩
    have h1 := PaperLib.MeasureTheory.ae_integrable_slice_of_integrable
      (volume.restrict (locFinBall n)) hmp_act hg_int
    have hjoint_enn : ∫⁻ p : LocFinConfig × E2, g_enn (locFinShift p.2 p.1)
        ∂(P_fin.prod (volume.restrict (locFinBall n))) < ∞ := by
      have hg_joint : Measurable fun p : LocFinConfig × E2 ↦ g_enn (locFinShift p.2 p.1) :=
        hg_enn_meas.comp (measurable_uncurry_locFinShift.comp measurable_swap)
      rw [lintegral_prod_symm (fun p ↦ g_enn (locFinShift p.2 p.1)) hg_joint.aemeasurable]
      have hswap : (fun x : E2 ↦ ∫⁻ ν, g_enn (locFinShift x ν) ∂P_fin) =
          fun _ ↦ ∫⁻ ν, g_enn ν ∂P_fin := funext fun x ↦ by
        have hmp := hmp_act.measurePreserving x
        rw [← lintegral_map hg_enn_meas hmp.measurable, hmp.map_eq]
      dsimp only
      rw [setLIntegral_congr_fun (measurableSet_locFinBall n) fun y _ ↦ congrFun hswap y]
      simp only [setLIntegral_const]
      exact ENNReal.mul_lt_top hg_enn_lint_lt hvol_fin.lt_top
    have h2 : ∀ᵐ ν ∂P_fin, ∀ᵐ y ∂volume.restrict (locFinBall n), g_enn (locFinShift y ν) < ∞ :=
      Measure.ae_ae_of_ae_prod (ae_lt_top
        (hg_enn_meas.comp (measurable_uncurry_locFinShift.comp measurable_swap)) hjoint_enn.ne)
    exact h1.and h2 |>.mono fun ν ⟨h1ν, h2ν⟩ ↦ ⟨h2ν, h1ν⟩
  have hae_fin_Pfin : ∀ᵐ ν ∂P_fin,
      Tendsto (fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹ *
          ∫ x in Metric.ball (0 : E2) R, f (ν.1.shift x) ∂ν.1)
        atTop (𝓝 (lam * ∫ ω, f (N ω + Measure.dirac 0) ∂P)) := by
    filter_upwards [herg_ae, hae_ball_int] with ν hν_erg hν_int
    have h_ball_eq : ∀ n : ℕ,
        PaperLib.MeasureTheory.addActionSetAvg volume (locFinBall n) locFinShift g ν =
          (Real.pi * ((n : ℝ) + 1) ^ 2)⁻¹ * Real.pi⁻¹ *
            (∫⁻ y in locFinBall n, g_enn (locFinShift y ν) ∂volume).toReal := by
      intro n
      have hvol_n : (volume : Measure E2) (locFinBall n) =
          ENNReal.ofReal (Real.pi * ((n : ℝ) + 1) ^ 2) := by
        simpa [locFinBall] using volume_ball_e2 (by positivity : 0 ≤ (n : ℝ) + 1)
      rw [PaperLib.MeasureTheory.addActionSetAvg_def, setAverage_eq, Measure.real_def,
        hvol_n, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]
      congr 1
      have hae_nn : ∀ᵐ y ∂volume.restrict (locFinBall n), 0 ≤ g (locFinShift y ν) :=
        ae_of_all _ fun y ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
      rw [integral_eq_lintegral_of_nonneg_ae hae_nn (hν_int n).2.aestronglyMeasurable]
      have hcongr_enn :
          (fun y ↦ ENNReal.ofReal (g (locFinShift y ν))) =ᵐ[volume.restrict (locFinBall n)]
            fun y ↦ ENNReal.ofReal Real.pi⁻¹ * g_enn (locFinShift y ν) :=
        (hν_int n).1.mono fun y hy ↦ by
          dsimp only [g]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hy.ne]
      rw [lintegral_congr_ae hcongr_enn,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have h_avg_lim : Tendsto (fun n : ℕ ↦
        (Real.pi * ((n : ℝ) + 1) ^ 2)⁻¹ *
          (Real.pi⁻¹ * (∫⁻ y in locFinBall n, g_enn (locFinShift y ν) ∂volume).toReal))
        atTop (𝓝 (lam * ∫ ω, f (N ω + Measure.dirac 0) ∂P)) := by
      refine hν_erg.congr fun n ↦ ?_
      rw [h_ball_eq n]; ring
    have h_sand : ∀ R : ℝ, 2 ≤ R →
        let n := Nat.floor R
        (∫⁻ y in locFinBall (n - 2), g_enn (locFinShift y ν) ∂volume) ≤
          ENNReal.ofReal Real.pi *
            ∫⁻ x in Metric.ball (0 : E2) R, ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1 ∧
        ENNReal.ofReal Real.pi *
            ∫⁻ x in Metric.ball (0 : E2) R, ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1 ≤
          (∫⁻ y in locFinBall (n + 1), g_enn (locFinShift y ν) ∂volume) := by
      intro R hR2 n
      have hn2 : 2 ≤ n := Nat.le_floor hR2
      have hR1 : 1 < R := by linarith
      have hs := unitBall_sandwich_lintegral hf.ennreal_ofReal ν hR1
      have h_sub_lo : locFinBall (n - 2) ⊆ Metric.ball (0 : E2) (R - 1) := by
        refine Metric.ball_subset_ball ?_
        have h1 : (n : ℝ) ≤ R := Nat.floor_le (by linarith)
        have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub hn2]; norm_num
        rw [h2]; linarith
      have h_sub_hi : Metric.ball (0 : E2) (R + 1) ⊆ locFinBall (n + 1) := by
        refine Metric.ball_subset_ball ?_
        have h1 : R < (n : ℝ) + 1 := Nat.lt_floor_add_one R
        push_cast; linarith
      have hg_shift_eq : ∀ y : E2,
          (∫⁻ z in Metric.ball (0 : E2) 1,
            ENNReal.ofReal (f ((ν.1.shift y).shift z)) ∂(ν.1.shift y)) = g_enn (locFinShift y ν) :=
        fun _ ↦ rfl
      simp_rw [hg_shift_eq] at hs
      exact ⟨(lintegral_mono_set h_sub_lo).trans hs.1, hs.2.trans (lintegral_mono_set h_sub_hi)⟩
    have h_lint_lt : ∀ R : ℝ, 2 ≤ R →
        ∫⁻ x in Metric.ball (0 : E2) R, ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1 < ∞ := by
      intro R hR2
      have hhi := (h_sand R hR2).2
      have hfin_int :
          ∫⁻ y in locFinBall (Nat.floor R + 1), g_enn (locFinShift y ν) ∂volume < ∞ := by
        have := (hν_int (Nat.floor R + 1)).2
        have hlint : ∫⁻ y in locFinBall (Nat.floor R + 1), ‖g (locFinShift y ν)‖ₑ ∂volume < ∞ :=
          this.2
        have h_eq : ∫⁻ y in locFinBall (Nat.floor R + 1), ‖g (locFinShift y ν)‖ₑ ∂volume =
            ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ y in locFinBall (Nat.floor R + 1),
                ENNReal.ofReal (g_enn (locFinShift y ν)).toReal ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun (measurableSet_locFinBall (Nat.floor R + 1)) fun y _ ↦ ?_
          dsimp only [g]
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
            ENNReal.ofReal_mul (by positivity)]
        have h_eq2 : ∫⁻ y in locFinBall (Nat.floor R + 1),
            ENNReal.ofReal (g_enn (locFinShift y ν)).toReal ∂volume =
            ∫⁻ y in locFinBall (Nat.floor R + 1), g_enn (locFinShift y ν) ∂volume :=
          lintegral_congr_ae
            ((hν_int (Nat.floor R + 1)).1.mono fun y hy ↦ ENNReal.ofReal_toReal hy.ne)
        rw [h_eq, h_eq2] at hlint
        exact lt_top_of_mul_lt_top (ENNReal.ofReal_pos.mpr (by positivity)).ne' hlint
      have hmul_lt := hhi.trans_lt hfin_int
      exact lt_top_of_mul_lt_top (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' hmul_lt
    have h_real_sand : ∀ R : ℝ, 2 ≤ R →
        let n := Nat.floor R
        (((n - 2 : ℕ) : ℝ) + 1) ^ 2 / R ^ 2 *
            ((Real.pi * (((n - 2 : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
              (Real.pi⁻¹ * (∫⁻ y in locFinBall (n - 2), g_enn (locFinShift y ν) ∂volume).toReal)) ≤
          (Real.pi * R ^ 2)⁻¹ * ∫ x in Metric.ball (0 : E2) R, f (ν.1.shift x) ∂ν.1 ∧
        (Real.pi * R ^ 2)⁻¹ * ∫ x in Metric.ball (0 : E2) R, f (ν.1.shift x) ∂ν.1 ≤
          (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / R ^ 2 *
            ((Real.pi * (((n + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
              (Real.pi⁻¹ *
                (∫⁻ y in locFinBall (n + 1), g_enn (locFinShift y ν) ∂volume).toReal)) := by
      intro R hR2 n
      have htr2 : Measurable fun x : E2 ↦ f (ν.1.shift x) := by
        have heq : (fun x : E2 ↦ f (ν.1.shift x)) = fun x ↦ f (tr (x, ν.1)) := by
          ext x; dsimp only [tr]
          rw [indicator_of_mem (show (x, ν.1) ∈ {p : E2 × Measure E2 | ∀ n, p.2 (locFinBall n) < ∞}
            from ν.2)]
        rw [heq]; exact hf.comp (htr.comp (measurable_id.prodMk measurable_const))
      have hint_eq : ∫ x in Metric.ball (0 : E2) R, f (ν.1.shift x) ∂ν.1 =
          (∫⁻ x in Metric.ball (0 : E2) R, ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ hf0 _) htr2.aestronglyMeasurable
      have hfin_hi : ∫⁻ y in locFinBall (n + 1), g_enn (locFinShift y ν) ∂volume ≠ ⊤ := by
        have h1 : ∫⁻ y in locFinBall (n + 1), ‖g (locFinShift y ν)‖ₑ ∂volume < ∞ :=
          (hν_int (n + 1)).2.2
        have h_eq : ∫⁻ y in locFinBall (n + 1), ‖g (locFinShift y ν)‖ₑ ∂volume =
            ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ y in locFinBall (n + 1), g_enn (locFinShift y ν) ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr_ae ((hν_int (n + 1)).1.mono fun y hy ↦ ?_)
          dsimp only [g]
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hy.ne]
        rw [h_eq] at h1
        exact (lt_top_of_mul_lt_top (ENNReal.ofReal_pos.mpr (by positivity)).ne' h1).ne
      have hs := h_sand R hR2
      have h_lo_toReal :
          (∫⁻ y in locFinBall (n - 2), g_enn (locFinShift y ν) ∂volume).toReal ≤
            Real.pi *
              (∫⁻ x in Metric.ball (0 : E2) R,
                ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1).toReal := by
        have hmul_ne : ENNReal.ofReal Real.pi *
            ∫⁻ x in Metric.ball (0 : E2) R, ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1 ≠ ⊤ :=
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h_lint_lt R hR2)).ne
        rw [← ENNReal.toReal_ofReal Real.pi_pos.le, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono hmul_ne hs.1
      have h_hi_toReal :
          Real.pi * (∫⁻ x in Metric.ball (0 : E2) R, ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1).toReal ≤
            (∫⁻ y in locFinBall (n + 1), g_enn (locFinShift y ν) ∂volume).toReal := by
        rw [← ENNReal.toReal_ofReal Real.pi_pos.le, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono hfin_hi hs.2
      rw [hint_eq]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hR_pos : 0 < R := by linarith
      constructor
      · have hpos1 : 0 < Real.pi * (((n - 2 : ℕ) : ℝ) + 1) ^ 2 := by positivity
        calc (((n - 2 : ℕ) : ℝ) + 1) ^ 2 / R ^ 2 *
              ((Real.pi * (((n - 2 : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
                (Real.pi⁻¹ * (∫⁻ y in locFinBall (n - 2), g_enn (locFinShift y ν) ∂volume).toReal))
            = (Real.pi * R ^ 2)⁻¹ * Real.pi⁻¹ *
                (∫⁻ y in locFinBall (n - 2), g_enn (locFinShift y ν) ∂volume).toReal := by
              field_simp [hpi_ne, hR_pos.ne', hpos1.ne']
          _ ≤ (Real.pi * R ^ 2)⁻¹ * Real.pi⁻¹ *
                (Real.pi * (∫⁻ x in Metric.ball (0 : E2) R,
                  ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1).toReal) :=
              mul_le_mul_of_nonneg_left h_lo_toReal (by positivity)
          _ = (Real.pi * R ^ 2)⁻¹ *
                (∫⁻ x in Metric.ball (0 : E2) R, ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1).toReal := by
              field_simp [hpi_ne, hR_pos.ne']
      · have hpos2 : 0 < Real.pi * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
        calc (Real.pi * R ^ 2)⁻¹ *
              (∫⁻ x in Metric.ball (0 : E2) R, ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1).toReal
            = (Real.pi * R ^ 2)⁻¹ * Real.pi⁻¹ *
                (Real.pi * (∫⁻ x in Metric.ball (0 : E2) R,
                  ENNReal.ofReal (f (ν.1.shift x)) ∂ν.1).toReal) := by
              field_simp [hpi_ne, hR_pos.ne']
          _ ≤ (Real.pi * R ^ 2)⁻¹ * Real.pi⁻¹ *
                (∫⁻ y in locFinBall (n + 1), g_enn (locFinShift y ν) ∂volume).toReal :=
              mul_le_mul_of_nonneg_left h_hi_toReal (by positivity)
          _ = (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / R ^ 2 *
              ((Real.pi * (((n + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
                (Real.pi⁻¹ *
                  (∫⁻ y in locFinBall (n + 1), g_enn (locFinShift y ν) ∂volume).toReal)) := by
              field_simp [hpi_ne, hR_pos.ne', hpos2.ne']
    have h_floor_tend : Tendsto (fun R : ℝ ↦ Nat.floor R) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun b ↦ ⟨(b : ℝ), fun x hx ↦ Nat.le_floor hx⟩
    have h_ratio_lo : Tendsto (fun R : ℝ ↦ (((Nat.floor R - 2 : ℕ) : ℝ) + 1) ^ 2 / R ^ 2)
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun R : ℝ ↦ (((Nat.floor R - 2 : ℕ) : ℝ) + 1) / R) atTop (𝓝 1) := by
        have h_bnd : ∀ᶠ R : ℝ in atTop,
            (R - 2) / R ≤ (((Nat.floor R - 2 : ℕ) : ℝ) + 1) / R ∧
            (((Nat.floor R - 2 : ℕ) : ℝ) + 1) / R ≤ R / R := by
          filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
          have hn2 : 2 ≤ Nat.floor R := Nat.le_floor hR
          have hc : (((Nat.floor R - 2 : ℕ) : ℝ) + 1) = (Nat.floor R : ℝ) - 1 := by
            rw [Nat.cast_sub hn2]; push_cast; ring
          rw [hc]
          have hfl1 : R - 1 < (Nat.floor R : ℝ) := by linarith [Nat.lt_floor_add_one R]
          have hfl2 : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (by linarith)
          exact ⟨div_le_div_of_nonneg_right (by linarith) (by linarith),
            div_le_div_of_nonneg_right (by linarith) (by linarith)⟩
        have h_left : Tendsto (fun R : ℝ ↦ (R - 2) / R) atTop (𝓝 1) := by
          have : (fun R : ℝ ↦ (R - 2) / R) =ᶠ[atTop] fun R ↦ 1 - 2 / R :=
            (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by field_simp [hR.ne']
          refine Tendsto.congr' this.symm ?_
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
        have h_right : Tendsto (fun R : ℝ ↦ R / R) atTop (𝓝 1) :=
          tendsto_const_nhds.congr'
            ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ (div_self hR.ne').symm)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_left h_right
          (h_bnd.mono fun _ h ↦ h.1) (h_bnd.mono fun _ h ↦ h.2)
      simpa [div_pow] using h1.pow 2
    have h_ratio_hi : Tendsto (fun R : ℝ ↦ (((Nat.floor R + 1 : ℕ) : ℝ) + 1) ^ 2 / R ^ 2)
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun R : ℝ ↦ (((Nat.floor R + 1 : ℕ) : ℝ) + 1) / R) atTop (𝓝 1) := by
        have h_bnd : ∀ᶠ R : ℝ in atTop,
            R / R ≤ (((Nat.floor R + 1 : ℕ) : ℝ) + 1) / R ∧
            (((Nat.floor R + 1 : ℕ) : ℝ) + 1) / R ≤ (R + 2) / R := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
          have hfl1 : R < (Nat.floor R : ℝ) + 1 := Nat.lt_floor_add_one R
          have hfl2 : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (by linarith)
          push_cast
          exact ⟨div_le_div_of_nonneg_right (by linarith) (by linarith),
            div_le_div_of_nonneg_right (by linarith) (by linarith)⟩
        have h_left : Tendsto (fun R : ℝ ↦ R / R) atTop (𝓝 1) :=
          tendsto_const_nhds.congr'
            ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ (div_self hR.ne').symm)
        have h_right : Tendsto (fun R : ℝ ↦ (R + 2) / R) atTop (𝓝 1) := by
          have : (fun R : ℝ ↦ (R + 2) / R) =ᶠ[atTop] fun R ↦ 1 + 2 / R :=
            (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by field_simp [hR.ne']
          refine Tendsto.congr' this.symm ?_
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_left h_right
          (h_bnd.mono fun _ h ↦ h.1) (h_bnd.mono fun _ h ↦ h.2)
      simpa [div_pow] using h1.pow 2
    have h_lo_lim : Tendsto (fun R : ℝ ↦
        (((Nat.floor R - 2 : ℕ) : ℝ) + 1) ^ 2 / R ^ 2 *
          ((Real.pi * (((Nat.floor R - 2 : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
            (Real.pi⁻¹ *
              (∫⁻ y in locFinBall (Nat.floor R - 2), g_enn (locFinShift y ν) ∂volume).toReal)))
        atTop (𝓝 (lam * ∫ ω, f (N ω + Measure.dirac 0) ∂P)) := by
      have h_sub := h_avg_lim.comp ((tendsto_sub_atTop_nat 2).comp h_floor_tend)
      simpa using h_ratio_lo.mul h_sub
    have h_hi_lim : Tendsto (fun R : ℝ ↦
        (((Nat.floor R + 1 : ℕ) : ℝ) + 1) ^ 2 / R ^ 2 *
          ((Real.pi * (((Nat.floor R + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
            (Real.pi⁻¹ *
              (∫⁻ y in locFinBall (Nat.floor R + 1), g_enn (locFinShift y ν) ∂volume).toReal)))
        atTop (𝓝 (lam * ∫ ω, f (N ω + Measure.dirac 0) ∂P)) := by
      have h_add := h_avg_lim.comp ((tendsto_add_atTop_nat 1).comp h_floor_tend)
      simpa using h_ratio_hi.mul h_add
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim
      ((eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦ (h_real_sand R hR).1)
      ((eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦ (h_real_sand R hR).2)
  obtain ⟨t, ht_sub, ht_meas, ht_null⟩ := exists_measurable_superset_of_null
    (ae_iff.mp hae_fin_Pfin)
  have h_emb : MeasurableEmbedding (Subtype.val : LocFinConfig → Measure E2) :=
    MeasurableEmbedding.subtype_coe measurableSet_locFinSet
  let good : Set (Measure E2) := Subtype.val '' tᶜ
  have hgood_meas : MeasurableSet good := h_emb.measurableSet_image.mpr ht_meas.compl
  have hgood_ae_P : ∀ᵐ ω ∂P, N ω ∈ good := by
    rw [ae_iff]
    have hpre_eq : P {ω | N ω ∉ good} = (P.map N) goodᶜ := by
      rw [Measure.map_apply hN.measurable hgood_meas.compl]; rfl
    rw [hpre_eq, hN.map_eq_poissonLaw, ← hmap_val,
      Measure.map_apply h_emb.measurable hgood_meas.compl]
    have hsub_t : Subtype.val ⁻¹' goodᶜ ⊆ t := by
      intro ν hν
      by_contra hnt
      exact hν ⟨ν, hnt, rfl⟩
    exact measure_mono_null hsub_t ht_null
  exact hgood_ae_P.mono fun ω ⟨ν, hνt, hν_eq⟩ ↦ by
    have hν_good : Tendsto (fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹ *
        ∫ x in Metric.ball (0 : E2) R, f (ν.1.shift x) ∂ν.1)
        atTop (𝓝 (lam * ∫ ω', f (N ω' + Measure.dirac 0) ∂P)) := by
      by_contra hnot
      exact hνt (ht_sub hnot)
    simpa [← hν_eq] using hν_good

/-- **Quenched pathwise ball-count convergence** for a homogeneous planar PPP `N` of intensity
`lam > 0`: `(π * R ^ 2)⁻¹ * (N ω).real (Metric.ball 0 R) → lam` as `R → ∞`, `P`-a.s. -/
theorem ae_tendsto_ball_count_div_area_of_ppp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2))))) :
    ∀ᵐ ω ∂P,
      Tendsto (fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹ *
          (N ω).real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
        atTop (𝓝 lam) := by
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have h1 := ae_tendsto_spatialAvg_ball_of_ppp_nonneg hlam hN
    (f := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one) (integrable_const 1)
  refine h1.mono fun ω hω ↦ ?_
  simpa [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] using hω

/-- **Quenched pathwise disk-area spatial average convergence** for signed Palm-integrable
shift-covariant observables on a homogeneous planar PPP `N` of intensity `lam > 0`. -/
theorem ae_tendsto_spatialAvg_ball_of_ppp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    {f : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ} (hf : Measurable f)
    (hfint : Integrable (fun ω ↦ f (N ω + Measure.dirac 0)) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹ *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f ((N ω).shift x) ∂N ω)
        atTop (𝓝 (lam * ∫ ω', f (N ω' + Measure.dirac 0) ∂P)) := by
  let fpos : Measure E2 → ℝ := fun ν ↦ max (f ν) 0
  let fneg : Measure E2 → ℝ := fun ν ↦ max (-f ν) 0
  have hfpos_meas : Measurable fpos := hf.max measurable_const
  have hfneg_meas : Measurable fneg := hf.neg.max measurable_const
  have hpos_lim := ae_tendsto_spatialAvg_ball_of_ppp_nonneg hlam hN hfpos_meas
    (fun _ ↦ le_max_right _ _) hfint.pos_part
  have hneg_lim := ae_tendsto_spatialAvg_ball_of_ppp_nonneg hlam hN hfneg_meas
    (fun _ ↦ le_max_right _ _) hfint.neg_part
  have hae_int_all : ∀ᵐ ω ∂P, ∀ n : ℕ,
      IntegrableOn (fun x ↦ fpos ((N ω).shift x)) (locFinBall n) (N ω) ∧
      IntegrableOn (fun x ↦ fneg ((N ω).shift x)) (locFinBall n) (N ω) := by
    rw [ae_all_iff]
    intro n
    have hp := (integral_ball_shift_eq_slivnyak hlam hN
      (by positivity : 0 < (n : ℝ) + 1) hfpos_meas hfint.pos_part).1
    have hn := (integral_ball_shift_eq_slivnyak hlam hN
      (by positivity : 0 < (n : ℝ) + 1) hfneg_meas hfint.neg_part).1
    exact hp.and hn
  filter_upwards [hpos_lim, hneg_lim, hae_int_all] with ω hpos hneg hint
  have hsub_lim : Tendsto (fun R : ℝ ↦
      (Real.pi * R ^ 2)⁻¹ * ∫ x in Metric.ball (0 : E2) R, fpos ((N ω).shift x) ∂N ω -
      (Real.pi * R ^ 2)⁻¹ * ∫ x in Metric.ball (0 : E2) R, fneg ((N ω).shift x) ∂N ω)
      atTop (𝓝 (lam * ∫ ω', fpos (N ω' + Measure.dirac 0) ∂P -
        lam * ∫ ω', fneg (N ω' + Measure.dirac 0) ∂P)) := hpos.sub hneg
  have heq_fun : (fun R : ℝ ↦
      (Real.pi * R ^ 2)⁻¹ * ∫ x in Metric.ball (0 : E2) R, fpos ((N ω).shift x) ∂N ω -
      (Real.pi * R ^ 2)⁻¹ * ∫ x in Metric.ball (0 : E2) R, fneg ((N ω).shift x) ∂N ω) =
      fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹ *
        ∫ x in Metric.ball (0 : E2) R, f ((N ω).shift x) ∂N ω := by
    ext R
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hball_sub : Metric.ball (0 : E2) R ⊆ locFinBall n :=
      Metric.ball_subset_ball (by linarith)
    have hpR := (hint n).1.mono_set hball_sub
    have hnR := (hint n).2.mono_set hball_sub
    rw [← mul_sub, ← integral_sub hpR hnR]
    congr 2
    ext x
    exact max_zero_sub_max_neg_zero_eq_self (f ((N ω).shift x))
  have heq_lim : lam * ∫ ω', fpos (N ω' + Measure.dirac 0) ∂P -
      lam * ∫ ω', fneg (N ω' + Measure.dirac 0) ∂P =
      lam * ∫ ω', f (N ω' + Measure.dirac 0) ∂P := by
    rw [← mul_sub, ← integral_sub hfint.pos_part hfint.neg_part]
    congr 2
    ext ω'
    exact max_zero_sub_max_neg_zero_eq_self (f (N ω' + Measure.dirac 0))
  rwa [heq_fun, heq_lim] at hsub_lim

/-- **Quenched pathwise network AoI spatial ergodic theorem (Section II.C, eqs. (3)–(4))**:
for a homogeneous planar PPP `N` of intensity `lam > 0` and any measurable real observable
`localAoI` integrable under `N ω + Measure.dirac 0`, the pathwise spatial average over
`B(0, R)` normalized by the random point count `N(ω)(B(0, R))` converges `P`-a.s. (and has
`limsup_{R → ∞}`) equal to the Palm expectation `∫ ω', localAoI (N ω' + Measure.dirac 0) ∂P`. -/
theorem networkAoI_quenched_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (localAoI : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ) (hmeas : Measurable localAoI)
    (hint : Integrable (fun ω ↦ localAoI (N ω + Measure.dirac 0)) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun R : ℝ ↦
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              localAoI ((N ω).shift x) ∂N ω) /
            (N ω).real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
        atTop (𝓝 (∫ ω', localAoI (N ω' + Measure.dirac 0) ∂P)) ∧
      Filter.limsup (fun R : ℝ ↦
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              localAoI ((N ω).shift x) ∂N ω) /
            (N ω).real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) atTop =
        ∫ ω', localAoI (N ω' + Measure.dirac 0) ∂P := by
  have hnum := ae_tendsto_spatialAvg_ball_of_ppp hlam hN hmeas hint
  have hden := ae_tendsto_ball_count_div_area_of_ppp hlam hN
  filter_upwards [hnum, hden] with ω hω_num hω_den
  have hquot : Tendsto (fun R : ℝ ↦
      ((Real.pi * R ^ 2)⁻¹ *
        ∫ x in Metric.ball (0 : E2) R, localAoI ((N ω).shift x) ∂N ω) /
      ((Real.pi * R ^ 2)⁻¹ * (N ω).real (Metric.ball (0 : E2) R)))
      atTop (𝓝 ((lam * ∫ ω', localAoI (N ω' + Measure.dirac 0) ∂P) / lam)) :=
    hω_num.div hω_den hlam.ne'
  have hev_eq : (fun R : ℝ ↦
      ((Real.pi * R ^ 2)⁻¹ *
        ∫ x in Metric.ball (0 : E2) R, localAoI ((N ω).shift x) ∂N ω) /
      ((Real.pi * R ^ 2)⁻¹ * (N ω).real (Metric.ball (0 : E2) R))) =ᶠ[atTop]
      fun R : ℝ ↦
        (∫ x in Metric.ball (0 : E2) R, localAoI ((N ω).shift x) ∂N ω) /
          (N ω).real (Metric.ball (0 : E2) R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hpiR : (Real.pi * R ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    rw [mul_div_mul_left _ _ hpiR]
  have htend : Tendsto (fun R : ℝ ↦
      (∫ x in Metric.ball (0 : E2) R, localAoI ((N ω).shift x) ∂N ω) /
        (N ω).real (Metric.ball (0 : E2) R))
      atTop (𝓝 (∫ ω', localAoI (N ω' + Measure.dirac 0) ∂P)) := by
    rw [mul_div_cancel_left₀ _ hlam.ne'] at hquot
    exact hquot.congr' hev_eq
  exact ⟨htend, htend.limsup_eq⟩

/-- **Network average AoI quenched pathwise spatial average (Section II.C, eq. (3))**:
`P`-almost surely, `(∫_{B(0, R)} timeAvgAoI (Δ (θ_x N(ω))) dN(ω)) / N(ω)(B(0, R))`
converges (and has `limsup_{R → ∞}`) equal to `∫ ω', timeAvgAoI (Δ (N(ω') + δ₀)) ∂P`. -/
theorem networkAvgAoI_quenched_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (Δ : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℝ)
    (hmeas : Measurable fun ν ↦ timeAvgAoI (Δ ν))
    (hint : Integrable (fun ω ↦ timeAvgAoI (Δ (N ω + Measure.dirac 0))) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun R : ℝ ↦
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              timeAvgAoI (Δ ((N ω).shift x)) ∂N ω) /
            (N ω).real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
        atTop (𝓝 (∫ ω', timeAvgAoI (Δ (N ω' + Measure.dirac 0)) ∂P)) ∧
      Filter.limsup (fun R : ℝ ↦
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              timeAvgAoI (Δ ((N ω).shift x)) ∂N ω) /
            (N ω).real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) atTop =
        ∫ ω', timeAvgAoI (Δ (N ω' + Measure.dirac 0)) ∂P :=
  networkAoI_quenched_eq hlam hN (fun ν ↦ timeAvgAoI (Δ ν)) hmeas hint

/-- **Network peak AoI quenched pathwise spatial average (Section II.C, eq. (4))**:
`P`-almost surely, `(∫_{B(0, R)} peakAoI (Δ (θ_x N(ω))) (delivSlot (θ_x N(ω))) dN(ω)) /
N(ω)(B(0, R))` converges (and has `limsup_{R → ∞}`) equal to the Palm expectation
`∫ ω', peakAoI (Δ (N(ω') + δ₀)) (delivSlot (N(ω') + δ₀)) ∂P`. -/
theorem networkPeakAoI_quenched_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (Δ : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℝ)
    (delivSlot : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℕ)
    (hmeas : Measurable fun ν ↦ peakAoI (Δ ν) (delivSlot ν))
    (hint : Integrable (fun ω ↦ peakAoI (Δ (N ω + Measure.dirac 0))
      (delivSlot (N ω + Measure.dirac 0))) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun R : ℝ ↦
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              peakAoI (Δ ((N ω).shift x)) (delivSlot ((N ω).shift x)) ∂N ω) /
            (N ω).real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
        atTop (𝓝 (∫ ω', peakAoI (Δ (N ω' + Measure.dirac 0))
          (delivSlot (N ω' + Measure.dirac 0)) ∂P)) ∧
      Filter.limsup (fun R : ℝ ↦
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              peakAoI (Δ ((N ω).shift x)) (delivSlot ((N ω).shift x)) ∂N ω) /
            (N ω).real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) atTop =
        ∫ ω', peakAoI (Δ (N ω' + Measure.dirac 0)) (delivSlot (N ω' + Measure.dirac 0)) ∂P :=
  networkAoI_quenched_eq hlam hN (fun ν ↦ peakAoI (Δ ν) (delivSlot ν)) hmeas hint

/-- **Unconditional `ℝ≥0∞` quenched pathwise spatial ergodic theorem**: for any measurable
`f : Measure E2 → ℝ≥0∞` (allowing finite or infinite Palm expectation), the pathwise ratio
`(∫⁻ x in B(0, R), f ((N ω).shift x) ∂N ω) / (N ω) (B(0, R))` converges `P`-a.s. (and has
`limsup_{R → ∞}`) equal to `∫⁻ ω', f (N ω' + Measure.dirac 0) ∂P`. -/
theorem ae_tendsto_spatialAvg_ball_of_ppp_ennreal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    {f : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P,
      Tendsto (fun R : ℝ ↦
          (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f ((N ω).shift x) ∂N ω) /
            (N ω) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
        atTop (𝓝 (∫⁻ ω', f (N ω' + Measure.dirac 0) ∂P)) ∧
      Filter.limsup (fun R : ℝ ↦
          (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f ((N ω).shift x) ∂N ω) /
            (N ω) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) atTop =
        ∫⁻ ω', f (N ω' + Measure.dirac 0) ∂P := by
  let L : ℝ≥0∞ := ∫⁻ ω', f (N ω' + Measure.dirac 0) ∂P
  have hadd0 : Measurable fun ω' ↦ N ω' + Measure.dirac (0 : E2) :=
    (Measure.measurable_add_dirac.comp (measurable_const.prodMk measurable_id)).comp hN.measurable
  have hae_fin_balls : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (locFinBall n) < ∞ := by
    rw [ae_all_iff]
    intro n
    exact hN.ae_lt_top (measurableSet_locFinBall n) (by
      change ENNReal.ofReal lam * volume (locFinBall n) < ∞
      rw [locFinBall, volume_ball_e2 (by positivity)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hden := ae_tendsto_ball_count_div_area_of_ppp hlam hN
  by_cases hL : L < ⊤
  · let g : Measure E2 → ℝ := fun ν ↦ if f ν = ⊤ then 0 else (f ν).toReal
    have hg_meas : Measurable g :=
      Measurable.ite (hf (measurableSet_singleton ⊤)) measurable_const hf.ennreal_toReal
    have hae_f_lt : ∀ᵐ ω' ∂P, f (N ω' + Measure.dirac 0) < ⊤ :=
      ae_lt_top (hf.comp hadd0) hL.ne
    have hg_int : Integrable (fun ω' ↦ g (N ω' + Measure.dirac 0)) P := by
      refine ⟨(hg_meas.comp hadd0).aestronglyMeasurable, ?_⟩
      have hcongr : (fun ω' ↦ ‖g (N ω' + Measure.dirac 0)‖ₑ) =ᵐ[P]
          fun ω' ↦ f (N ω' + Measure.dirac 0) :=
        hae_f_lt.mono fun ω' hω' ↦ by
          dsimp only [g]
          rw [ite_eq_right hω'.ne, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω'.ne]
      change ∫⁻ ω', ‖g (N ω' + Measure.dirac 0)‖ₑ ∂P < ⊤
      rw [lintegral_congr_ae hcongr]
      exact hL
    have hg_lim := networkAoI_quenched_eq hlam hN g hg_meas hg_int
    have hL_eq : ENNReal.ofReal (∫ ω', g (N ω' + Measure.dirac 0) ∂P) = L := by
      have hae_nn : ∀ᵐ ω' ∂P, 0 ≤ g (N ω' + Measure.dirac 0) :=
        ae_of_all _ fun ω' ↦ by
          dsimp only [g]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      rw [ofReal_integral_eq_lintegral_ofReal hg_int hae_nn]
      refine lintegral_congr_ae (hae_f_lt.mono fun ω' hω' ↦ ?_)
      dsimp only [g]
      rw [ite_eq_right hω'.ne, ENNReal.ofReal_toReal hω'.ne]
    let indTop : Measure E2 → ℝ≥0∞ := {ν | f ν = ⊤}.indicator (fun _ ↦ 1)
    have hindTop_meas : Measurable indTop :=
      measurable_const.indicator (hf (measurableSet_singleton ⊤))
    let tr : E2 × Measure E2 → Measure E2 :=
      {p : E2 × Measure E2 | ∀ m : ℕ, p.2 (locFinBall m) < ∞}.indicator fun p ↦ p.2.shift p.1
    have htr : Measurable tr :=
      Measure.measurable_indicator_forall_lt_top_shift measurableSet_locFinBall iUnion_locFinBall
    have hae_notTop : ∀ᵐ ω ∂P, ∀ n : ℕ,
        ∫⁻ x in locFinBall n, indTop ((N ω).shift x) ∂N ω = 0 := by
      rw [ae_all_iff]
      intro n
      have hsliv := (lintegral_ball_shift_eq_slivnyak hlam hN
        (by positivity : 0 < (n : ℝ) + 1) hindTop_meas).1
      have hzero_rhs : ∫⁻ ω', indTop (N ω' + Measure.dirac 0) ∂P = 0 := by
        refine (lintegral_eq_zero_iff (hindTop_meas.comp hadd0)).mpr ?_
        exact hae_f_lt.mono fun ω' hω' ↦
          show indTop (N ω' + Measure.dirac 0) = 0 from indicator_of_notMem hω'.ne _
      rw [hzero_rhs] at hsliv
      have hnull_lhs : ∫⁻ ω, ∫⁻ x in locFinBall n, indTop ((N ω).shift x) ∂N ω ∂P = 0 :=
        (mul_eq_zero.mp hsliv).resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      let Fn : Measure E2 → ℝ≥0∞ :=
        {μ : Measure E2 | μ (locFinBall n) < ∞}.indicator fun μ ↦
          ∫⁻ x in locFinBall n, indTop (tr (x, μ)) ∂μ
      have hFn_meas : Measurable Fn :=
        Measure.measurable_indicator_lt_top_setLIntegral (measurableSet_locFinBall n)
          (hindTop_meas.comp htr)
      have hFn_ae : (fun ω ↦ Fn (N ω)) =ᵐ[P]
          fun ω ↦ ∫⁻ x in locFinBall n, indTop ((N ω).shift x) ∂N ω :=
        hae_fin_balls.mono fun ω hω ↦ by
          dsimp only [Fn]
          rw [indicator_of_mem (hω n)]
          refine setLIntegral_congr_fun (measurableSet_locFinBall n) fun x _ ↦ ?_
          dsimp only [tr]
          rw [indicator_of_mem (show (x, N ω) ∈ {p : E2 × Measure E2 |
            ∀ m, p.2 (locFinBall m) < ∞} from hω)]
      have hnull_Fn : ∫⁻ ω, Fn (N ω) ∂P = 0 := by
        rw [lintegral_congr_ae hFn_ae, hnull_lhs]
      have hae_Fn : ∀ᵐ ω ∂P, Fn (N ω) = 0 :=
        (lintegral_eq_zero_iff (hFn_meas.comp hN.measurable)).mp hnull_Fn
      exact (hae_Fn.and hae_fin_balls).mono fun ω ⟨hFn0, hω_fin⟩ ↦ by
        have h1 : Fn (N ω) = ∫⁻ x in locFinBall n, indTop ((N ω).shift x) ∂N ω := by
          dsimp only [Fn]
          rw [indicator_of_mem (hω_fin n)]
          refine setLIntegral_congr_fun (measurableSet_locFinBall n) fun x _ ↦ ?_
          dsimp only [tr]
          rw [indicator_of_mem (show (x, N ω) ∈ {p : E2 × Measure E2 |
            ∀ m, p.2 (locFinBall m) < ∞} from hω_fin)]
        rwa [← h1]
    have hae_int_g : ∀ᵐ ω ∂P, ∀ n : ℕ,
        IntegrableOn (fun x ↦ g ((N ω).shift x)) (locFinBall n) (N ω) := by
      rw [ae_all_iff]
      intro n
      exact (integral_ball_shift_eq_slivnyak hlam hN
        (by positivity : 0 < (n : ℝ) + 1) hg_meas hg_int).1
    filter_upwards [hg_lim, hae_fin_balls, hae_notTop, hae_int_g, hden] with
        ω hω_lim hω_fin hω_top hω_int hω_den
    have hev_pos : ∀ᶠ R : ℝ in atTop, 0 < (N ω).real (Metric.ball (0 : E2) R) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hω_den.eventually (Ioi_mem_nhds (by linarith : lam / 2 < lam))] with R hR hRden
      have hpos_prod : 0 < (Real.pi * R ^ 2)⁻¹ * (N ω).real (Metric.ball (0 : E2) R) :=
        lt_trans (by positivity) hRden
      exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos_prod
    have htend_real := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω_lim.1)
    rw [hL_eq] at htend_real
    have hev_eq : (fun R : ℝ ↦ ENNReal.ofReal
        ((∫ x in Metric.ball (0 : E2) R, g ((N ω).shift x) ∂N ω) /
          (N ω).real (Metric.ball (0 : E2) R))) =ᶠ[atTop]
        fun R : ℝ ↦
          (∫⁻ x in Metric.ball (0 : E2) R, f ((N ω).shift x) ∂N ω) /
            (N ω) (Metric.ball (0 : E2) R) := by
      filter_upwards [hev_pos] with R hRpos
      obtain ⟨n, hn⟩ := exists_nat_gt R
      have hball_sub : Metric.ball (0 : E2) R ⊆ locFinBall n :=
        Metric.ball_subset_ball (by linarith)
      have hball_lt : (N ω) (Metric.ball (0 : E2) R) < ⊤ :=
        (measure_mono hball_sub).trans_lt (hω_fin n)
      have hae_notTop_R : ∀ᵐ x ∂(N ω).restrict (Metric.ball (0 : E2) R),
          f ((N ω).shift x) ≠ ⊤ := by
        have hzero : ∫⁻ x in Metric.ball (0 : E2) R, indTop ((N ω).shift x) ∂N ω = 0 :=
          le_antisymm ((lintegral_mono_set hball_sub).trans_eq (hω_top n)) bot_le
        have hae0 := (lintegral_eq_zero_iff' (by
          have hm : Measurable fun x ↦ indTop ((N ω).shift x) := by
            have heq : (fun x : E2 ↦ indTop ((N ω).shift x)) = fun x ↦ indTop (tr (x, N ω)) := by
              ext x; dsimp only [tr]
              rw [indicator_of_mem (show (x, N ω) ∈ {p : E2 × Measure E2 |
                ∀ m, p.2 (locFinBall m) < ∞} from hω_fin)]
            rw [heq]; exact hindTop_meas.comp (htr.comp (measurable_id.prodMk measurable_const))
          exact hm.aemeasurable)).mp hzero
        exact hae0.mono fun x hx ↦ by
          by_contra htop
          dsimp only at hx
          rw [show indTop ((N ω).shift x) = 1 from indicator_of_mem htop _] at hx
          exact one_ne_zero hx
      have hg_nn : ∀ x, 0 ≤ g ((N ω).shift x) := fun x ↦ by
        dsimp only [g]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      have hnum_eq :
          ENNReal.ofReal (∫ x in Metric.ball (0 : E2) R, g ((N ω).shift x) ∂N ω) =
            ∫⁻ x in Metric.ball (0 : E2) R, f ((N ω).shift x) ∂N ω := by
        rw [ofReal_integral_eq_lintegral_ofReal ((hω_int n).mono_set hball_sub)
          (ae_of_all _ hg_nn)]
        refine lintegral_congr_ae (hae_notTop_R.mono fun x hx ↦ ?_)
        dsimp only [g]
        rw [ite_eq_right hx, ENNReal.ofReal_toReal hx]
      have hden_eq : ENNReal.ofReal ((N ω).real (Metric.ball (0 : E2) R)) =
          (N ω) (Metric.ball (0 : E2) R) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal hball_lt.ne]
      rw [ENNReal.ofReal_div_of_pos hRpos, hnum_eq, hden_eq]
    have htend : Tendsto (fun R : ℝ ↦
        (∫⁻ x in Metric.ball (0 : E2) R, f ((N ω).shift x) ∂N ω) /
          (N ω) (Metric.ball (0 : E2) R)) atTop (𝓝 L) :=
      htend_real.congr' hev_eq
    exact ⟨htend, htend.limsup_eq⟩
  · have hL_top : L = ⊤ := (not_lt.mp hL).antisymm le_top |>.symm
    let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
    let fM : ℕ → Measure E2 → ℝ := fun M ν ↦ (min (f ν) (M : ℝ≥0∞)).toReal
    have hfM_meas : ∀ M : ℕ, Measurable (fM M) :=
      fun M ↦ (hf.min measurable_const).ennreal_toReal
    have hfM_nn : ∀ M ν, 0 ≤ fM M ν := fun _ _ ↦ ENNReal.toReal_nonneg
    have hfM_le : ∀ M ν, fM M ν ≤ M := fun M ν ↦ by
      simpa [fM, ENNReal.toReal_natCast] using
        ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right _ _)
    have hfM_int : ∀ M : ℕ, Integrable (fun ω' ↦ fM M (N ω' + Measure.dirac 0)) P := by
      intro M
      refine Integrable.of_bound ((hfM_meas M).comp hadd0).aestronglyMeasurable (M : ℝ)
        (ae_of_all _ fun ω' ↦ ?_)
      rw [Real.norm_of_nonneg (hfM_nn M _)]
      exact hfM_le M _
    have hae_lim_all : ∀ᵐ ω ∂P, ∀ M : ℕ,
        Tendsto (fun R : ℝ ↦
            (∫ x in Metric.ball (0 : E2) R, fM M ((N ω).shift x) ∂N ω) /
              (N ω).real (Metric.ball (0 : E2) R))
          atTop (𝓝 (∫ ω', fM M (N ω' + Measure.dirac 0) ∂P)) := by
      rw [ae_all_iff]
      intro M
      exact (networkAoI_quenched_eq hlam hN (fM M) (hfM_meas M) (hfM_int M)).mono
        fun _ h ↦ h.1
    have hae_int_all : ∀ᵐ ω ∂P, ∀ M n : ℕ,
        IntegrableOn (fun x ↦ fM M ((N ω).shift x)) (locFinBall n) (N ω) := by
      rw [ae_all_iff]
      intro M
      rw [ae_all_iff]
      intro n
      exact (integral_ball_shift_eq_slivnyak hlam hN
        (by positivity : 0 < (n : ℝ) + 1) (hfM_meas M) (hfM_int M)).1
    filter_upwards [hae_lim_all, hae_fin_balls, hae_int_all, hden] with
        ω hω_lim hω_fin hω_int hω_den
    have hev_pos : ∀ᶠ R : ℝ in atTop, 0 < (N ω).real (Metric.ball (0 : E2) R) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hω_den.eventually (Ioi_mem_nhds (by linarith : lam / 2 < lam))] with R hR hRden
      have hpos_prod : 0 < (Real.pi * R ^ 2)⁻¹ * (N ω).real (Metric.ball (0 : E2) R) :=
        lt_trans (by positivity) hRden
      exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos_prod
    have hsup_L : ⨆ M : ℕ, ∫⁻ ω', min (f (N ω' + Measure.dirac 0)) (M : ℝ≥0∞) ∂P = ⊤ := by
      have hsup_int := lintegral_iSup (μ := P)
        (fun M ↦ (hf.min (measurable_const : Measurable fun _ : Measure E2 ↦ (M : ℝ≥0∞))).comp
          hadd0)
        (fun M N hMN ω' ↦ min_le_min_left _ (Nat.cast_le.mpr hMN))
      have hpt : (fun ω' ↦ ⨆ M : ℕ, min (f (N ω' + Measure.dirac 0)) (M : ℝ≥0∞)) =
          fun ω' ↦ f (N ω' + Measure.dirac 0) := by
        ext ω'
        refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
        by_cases htop : f (N ω' + Measure.dirac 0) = ⊤
        · rw [htop]
          simp only [min_top_left]
          by_contra hlt
          obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (lt_of_not_ge hlt).ne
          exact absurd (le_iSup (fun n : ℕ ↦ (n : ℝ≥0∞)) M) hM.not_ge
        · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt htop
          exact le_iSup_of_le M (le_min le_rfl hM.le)
      calc (⨆ M : ℕ, ∫⁻ ω', min (f (N ω' + Measure.dirac 0)) (M : ℝ≥0∞) ∂P)
          = ∫⁻ ω', ⨆ M : ℕ, min (f (N ω' + Measure.dirac 0)) (M : ℝ≥0∞) ∂P := hsup_int.symm
        _ = L := by rw [hpt]
        _ = ⊤ := hL_top
    have htend : Tendsto (fun R : ℝ ↦
        (∫⁻ x in Metric.ball (0 : E2) R, f ((N ω).shift x) ∂N ω) /
          (N ω) (Metric.ball (0 : E2) R)) atTop (𝓝 ⊤) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro C
      have hC_lt : (C : ℝ≥0∞) <
          ⨆ M : ℕ, ∫⁻ ω', min (f (N ω' + Measure.dirac 0)) (M : ℝ≥0∞) ∂P := by
        rw [hsup_L]; exact ENNReal.coe_lt_top
      obtain ⟨M, hM_gt⟩ := lt_iSup_iff.mp hC_lt
      have hM_eq : ENNReal.ofReal (∫ ω', fM M (N ω' + Measure.dirac 0) ∂P) =
          ∫⁻ ω', min (f (N ω' + Measure.dirac 0)) (M : ℝ≥0∞) ∂P := by
        rw [ofReal_integral_eq_lintegral_ofReal (hfM_int M) (ae_of_all _ fun _ ↦ hfM_nn M _)]
        refine lintegral_congr fun ω' ↦ ENNReal.ofReal_toReal ?_
        exact ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top M)).ne
      have hC_real : (C : ℝ) < ∫ ω', fM M (N ω' + Measure.dirac 0) ∂P := by
        rw [← hM_eq] at hM_gt
        have hC_eq : (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        rw [hC_eq] at hM_gt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hM_gt
      filter_upwards [(hω_lim M).eventually (Ioi_mem_nhds hC_real), hev_pos] with
          R hR_gt hRpos
      obtain ⟨n, hn⟩ := exists_nat_gt R
      have hball_sub : Metric.ball (0 : E2) R ⊆ locFinBall n :=
        Metric.ball_subset_ball (by linarith)
      have hball_lt : (N ω) (Metric.ball (0 : E2) R) < ⊤ :=
        (measure_mono hball_sub).trans_lt (hω_fin n)
      have hM_num_eq :
          ENNReal.ofReal (∫ x in Metric.ball (0 : E2) R, fM M ((N ω).shift x) ∂N ω) =
            ∫⁻ x in Metric.ball (0 : E2) R, min (f ((N ω).shift x)) (M : ℝ≥0∞) ∂N ω := by
        rw [ofReal_integral_eq_lintegral_ofReal ((hω_int M n).mono_set hball_sub)
          (ae_of_all _ fun _ ↦ hfM_nn M _)]
        refine lintegral_congr fun x ↦ ENNReal.ofReal_toReal ?_
        exact ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top M)).ne
      have hden_eq : ENNReal.ofReal ((N ω).real (Metric.ball (0 : E2) R)) =
          (N ω) (Metric.ball (0 : E2) R) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal hball_lt.ne]
      have hC_enn_lt : (C : ℝ≥0∞) <
          (∫⁻ x in Metric.ball (0 : E2) R, min (f ((N ω).shift x)) (M : ℝ≥0∞) ∂N ω) /
            (N ω) (Metric.ball (0 : E2) R) := by
        rw [← hM_num_eq, ← hden_eq, ← ENNReal.ofReal_div_of_pos hRpos, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hR_gt)).mpr hR_gt
      refine hC_enn_lt.trans_le ?_
      exact ENNReal.div_le_div_right (lintegral_mono fun x ↦ min_le_left _ _) _
    change Tendsto _ atTop (𝓝 L) ∧ Filter.limsup _ atTop = L
    rw [hL_top]
    exact ⟨htend, htend.limsup_eq⟩

/-- **Unconditional `ℝ≥0∞` network average AoI quenched pathwise average (Section II.C, eq. (3))**:
without an integrability hypothesis, `(∫⁻_{B(0, R)} ofReal (timeAvgAoI (Δ (θ_x N(ω)))) dN(ω)) /
N(ω)(B(0, R))` converges `P`-a.s. (and has `limsup_{R → ∞}`) equal to
`∫⁻ ω', ofReal (timeAvgAoI (Δ (N(ω') + δ₀))) ∂P`. -/
theorem networkAvgAoI_quenched_eq_ennreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (Δ : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℝ)
    (hmeas : Measurable fun ν ↦ timeAvgAoI (Δ ν)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun R : ℝ ↦
          (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              ENNReal.ofReal (timeAvgAoI (Δ ((N ω).shift x))) ∂N ω) /
            (N ω) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
        atTop (𝓝 (∫⁻ ω', ENNReal.ofReal (timeAvgAoI (Δ (N ω' + Measure.dirac 0))) ∂P)) ∧
      Filter.limsup (fun R : ℝ ↦
          (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              ENNReal.ofReal (timeAvgAoI (Δ ((N ω).shift x))) ∂N ω) /
            (N ω) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) atTop =
        ∫⁻ ω', ENNReal.ofReal (timeAvgAoI (Δ (N ω' + Measure.dirac 0))) ∂P :=
  ae_tendsto_spatialAvg_ball_of_ppp_ennreal hlam hN hmeas.ennreal_ofReal

/-- **Unconditional `ℝ≥0∞` network peak AoI quenched pathwise average (Section II.C, eq. (4))**:
without an integrability hypothesis,
`(∫⁻_{B(0, R)} ofReal (peakAoI (Δ (θ_x N(ω))) (delivSlot (θ_x N(ω)))) dN(ω)) / N(ω)(B(0, R))`
converges `P`-a.s. (and has `limsup_{R → ∞}`) equal to
`∫⁻ ω', ofReal (peakAoI (Δ (N(ω') + δ₀)) (delivSlot (N(ω') + δ₀))) ∂P`. -/
theorem networkPeakAoI_quenched_eq_ennreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} (hlam : 0 < lam)
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (Δ : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℝ)
    (delivSlot : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℕ)
    (hmeas : Measurable fun ν ↦ peakAoI (Δ ν) (delivSlot ν)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun R : ℝ ↦
          (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              ENNReal.ofReal (peakAoI (Δ ((N ω).shift x)) (delivSlot ((N ω).shift x))) ∂N ω) /
            (N ω) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
        atTop (𝓝 (∫⁻ ω', ENNReal.ofReal (peakAoI (Δ (N ω' + Measure.dirac 0))
          (delivSlot (N ω' + Measure.dirac 0))) ∂P)) ∧
      Filter.limsup (fun R : ℝ ↦
          (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              ENNReal.ofReal (peakAoI (Δ ((N ω).shift x)) (delivSlot ((N ω).shift x))) ∂N ω) /
            (N ω) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) atTop =
        ∫⁻ ω', ENNReal.ofReal (peakAoI (Δ (N ω' + Measure.dirac 0))
          (delivSlot (N ω' + Measure.dirac 0))) ∂P :=
  ae_tendsto_spatialAvg_ball_of_ppp_ennreal hlam hN hmeas.ennreal_ofReal

end Papers.arxiv_2109_08825
