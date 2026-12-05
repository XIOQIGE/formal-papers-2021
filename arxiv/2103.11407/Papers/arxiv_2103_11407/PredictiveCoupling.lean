module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.CustomerPredictiveCoupling

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Multi-Group Unseen-Group Predictive Couplings (Corollary 3.3)

Formalizes the multi-group `(J + 1)` unseen-group Bayes predictive couplings for
`hibpJointLaw` (`hibpJointLaw_snoc_eq_coupledSubclusterLaw_compProd`) and the slice predictive
conditioning law (`coupledSubclusterLaw_slice_unseen_predictive_eq_compProd`) corresponding to
Corollary 3.3 of `arXiv:2103.11407v1` under standard Lean axioms.

## Main declarations

- `hibpJointLaw_snoc_eq_coupledSubclusterLaw_compProd`
- `coupledSubclusterLaw_slice_unseen_predictive_eq_compProd`

## Source correspondence

Formalizes the multi-group Bayes predictive conditioning claims of Corollary 3.3 (Section 3.5) of
`arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`) under standard Lean axioms.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `MarkSpecializations` regarding conditioning
Proposition 3.5 and Corollary 3.3 on uncollapsed subcluster counts
`(N_{j,k} = n_{j,k}, \hat{A}_{j,k,l})`.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure

/-- **Multi-group `(J + 1)` unseen-group predictive Bayes coupling (`hibpJointLaw` level)**:
coupling `coupledSubclusterLaw G₀ τ₀ ν G M` with a single-customer `ibpKernel ν_new G_new 1`
draw given `coupledBaseCRM` and pushing forward to `(B₀, Z_{≤ J}, Z_{J+1}^{(1)})` recovers
`hibpJointLaw G₀ τ₀ (Fin.snoc ν ν_new) (Fin.snoc G G_new) (Fin.snoc M 1)` split along
`splitGroupZ M`. -/
theorem hibpJointLaw_snoc_eq_coupledSubclusterLaw_compProd {X : Type*} [MeasurableSpace X]
    {J : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G_new]
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    let ν' : Fin (J + 1) → Measure ℝ≥0 := Fin.snoc (α := fun _ ↦ Measure ℝ≥0) ν ν_new
    let G' : Fin (J + 1) → Kernel ℝ≥0 ℝ≥0 := Fin.snoc (α := fun _ ↦ Kernel ℝ≥0 ℝ≥0) G G_new
    let M' : Fin (J + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ)
    let _ : ∀ j, SigmaFinite (ν' j) := fun j ↦ Fin.lastCases
      (by dsimp only [ν']; rw [Fin.snoc_last]; infer_instance)
      (fun i ↦ by dsimp only [ν']; rw [Fin.snoc_castSucc]; infer_instance) j
    let _ : ∀ j, IsMarkovKernel (G' j) := fun j ↦ Fin.lastCases
      (by dsimp only [G']; rw [Fin.snoc_last]; infer_instance)
      (fun i ↦ by dsimp only [G']; rw [Fin.snoc_castSucc]; infer_instance) j
    let K_unseen := ((ibpKernel (X := X) ν_new G_new 1).map (fun z ↦ z 0)).comap
      (fun ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) ↦
        coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))
      measurable_coupledBaseCRM_sub
    (((coupledSubclusterLaw G₀ τ₀ ν G M) ⊗ₘ K_unseen).map
        (fun q ↦ (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
          (coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2, q.2)))) =
      (hibpJointLaw G₀ τ₀ ν' G' M').map (fun q ↦ (q.1, splitGroupZ M q.2)) := by
  intro ν' G' M' _ _ K_unseen
  obtain ⟨hSub, _, _, _⟩ :=
    isProbabilityMeasure_coupledSubclusterLaw G₀ hG₀ τ₀ ν G M hψ hmtp0 hmtptop
  let _ : IsProbabilityMeasure (coupledSubclusterLaw G₀ τ₀ ν G M) := hSub
  let Ω₂ := (ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))
  let Ω_sub := Measure X × (ℕ × Ω₂)
  have hm_L : Measurable fun q : Ω_sub × Measure X ↦
      (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
        (coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2, q.2)) :=
    (measurable_coupledBaseCRM_sub.comp measurable_fst).prodMk
      ((measurable_coupledIBP_sub.comp measurable_fst).prodMk measurable_snd)
  have hm_R : Measurable fun q : Measure X × (∀ j : Fin (J + 1), Fin (M' j) → Measure X) ↦
      (q.1, splitGroupZ M q.2) :=
    measurable_fst.prodMk ((measurable_splitGroupZ M).comp measurable_snd)
  let _ : IsMarkovKernel K_unseen := ⟨fun ω ↦ by
    dsimp only [K_unseen]
    rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1))]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
      inferInstance⟩
  let _ : IsProbabilityMeasure (((coupledSubclusterLaw G₀ τ₀ ν G M) ⊗ₘ K_unseen).map
      (fun q ↦ (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
        (coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2, q.2)))) :=
    (Measure.isProbabilityMeasure_map_iff hm_L.aemeasurable).mpr inferInstance
  refine measure_hibp_split_eq_of_joint_laplaceFunctional_eq fun f₀ f g hf₀ hf hg ↦ ?_
  have hm_pouter : Measurable fun p : Measure X ×
      ((∀ j : Fin J, Fin (M j) → Measure X) × Measure X) ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 +
        (∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2.1 j i) + ∫⁻ x, g x ∂p.2.2) : ℝ≥0∞) := by fun_prop
  rw [lintegral_map hm_pouter hm_L, lintegral_map hm_pouter hm_R]
  let h_g (y : X) : ℝ≥0∞ :=
    ∫⁻ s, (1 - ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g y) : ℝ≥0∞) ∂G_new s) ∂ν_new
  have hm_hg : Measurable h_g :=
    (measurable_const.sub ((show Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
      (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g r.1.1) : ℝ≥0∞) by
      fun_prop).lintegral_kernel_prod_right'
      (κ := G_new.comap Prod.snd measurable_snd))).lintegral_prod_right'
  have hf₀_tot : Measurable fun y ↦ f₀ y + h_g y := hf₀.add hm_hg
  have hRHS : ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 +
        (∑ j : Fin J, ∑ i : Fin (M j), ∫⁻ x, f j i x ∂(splitGroupZ M p.2).1 j i) +
        ∫⁻ x, g x ∂(splitGroupZ M p.2).2) : ℝ≥0∞) ∂hibpJointLaw G₀ τ₀ ν' G' M' =
      ∫⁻ p, (ENNReal.expNeg (∫⁻ x, (f₀ x + h_g x) ∂p.1 +
        ∑ j : Fin J, ∑ i : Fin (M j), ∫⁻ x, f j i x ∂p.2 j i) : ℝ≥0∞)
        ∂hibpJointLaw G₀ τ₀ ν G M := by
    let p_f : ∀ l : Fin J, Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) l.castSucc) → X → ℝ≥0∞ :=
      fun l u ↦ f l (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := M) (x := 1) l) u)
    let f' : ∀ j : Fin (J + 1), Fin (M' j) → X → ℝ≥0∞ :=
      Fin.snoc (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → X → ℝ≥0∞)
        p_f (fun _ ↦ g)
    have hf' (j : Fin (J + 1)) (i : Fin (M' j)) : Measurable (f' j i) := by
      dsimp only [f']
      induction j using Fin.lastCases with
      | last =>
        have hl := Fin.snoc_last
          (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → X → ℝ≥0∞)
          (p := p_f) (x := fun _ ↦ g)
        rw [hl]; exact hg
      | cast l =>
        have hc := Fin.snoc_castSucc
          (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → X → ℝ≥0∞)
          (p := p_f) (x := fun _ ↦ g) l
        rw [hc]; exact hf l _
    simp_rw [add_assoc (∫⁻ x, f₀ x ∂_), lintegral_sum_splitGroupZ M f g]
    rw [laplace_hibpJointLaw_eq G₀ τ₀ hτ₀ ν' G' hf₀ hf',
      laplace_hibpJointLaw_eq G₀ τ₀ hτ₀ ν G hf₀_tot hf]
    congr 2; refine lintegral_congr fun y ↦ lintegral_congr fun lam ↦ ?_
    simp_rw [add_assoc (f₀ y)]
    refine congrArg (fun z : ℝ≥0∞ ↦ 1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y + z)) : ℝ≥0∞)) ?_
    rw [Fin.sum_univ_castSucc, add_comm (h_g y)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hν_c : ν' j.castSucc = ν j :=
        Fin.snoc_castSucc (α := fun _ ↦ Measure ℝ≥0) (p := ν) (x := ν_new) j
      have hG_c : G' j.castSucc = G j :=
        Fin.snoc_castSucc (α := fun _ ↦ Kernel ℝ≥0 ℝ≥0) (p := G) (x := G_new) j
      rw [hν_c, hG_c]
      refine lintegral_congr fun s ↦ ?_; congr 1
      have hm : M' j.castSucc = M j := Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := M) (x := (1 : ℕ)) j
      refine Fintype.prod_equiv (finCongr hm) _ _ fun i ↦ ?_
      dsimp only [f', p_f]
      have hc := Fin.snoc_castSucc
        (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → X → ℝ≥0∞)
        (p := p_f) (x := fun _ ↦ g) j
      change ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * Fin.snoc
          (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → X → ℝ≥0∞)
          p_f (fun _ ↦ g) j.castSucc i y) : ℝ≥0∞) ∂G j s =
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j (Fin.cast hm i) y) : ℝ≥0∞) ∂G j s
      rw [hc]
    · dsimp only [h_g]
      have hν_last : ν' (Fin.last J) = ν_new :=
        Fin.snoc_last (α := fun _ ↦ Measure ℝ≥0) (p := ν) (x := ν_new)
      have hG_last : G' (Fin.last J) = G_new :=
        Fin.snoc_last (α := fun _ ↦ Kernel ℝ≥0 ℝ≥0) (p := G) (x := G_new)
      rw [hν_last, hG_last]
      refine lintegral_congr fun s ↦ ?_; congr 1
      have hm : M' (Fin.last J) = 1 := Fin.snoc_last (α := fun _ ↦ ℕ) (p := M) (x := (1 : ℕ))
      rw [Fintype.prod_equiv (finCongr hm) _
        (fun i : Fin 1 ↦ ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) *
          f' (Fin.last J) (Fin.cast hm.symm i) y) : ℝ≥0∞) ∂G_new s)
        fun i ↦ by simp [finCongr], Fin.prod_univ_one]
      dsimp only [f']
      have hl := Fin.snoc_last
        (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → X → ℝ≥0∞)
        (p := p_f) (x := fun _ ↦ g)
      rw [hl]
  rw [hRHS, ← hibpJointLaw_eq_coupled_posterior_subclusters G₀ hG₀ τ₀ hτ₀ ν G M hψ hmtp0 hmtptop,
    lintegral_map (by fun_prop) (measurable_coupledBaseCRM_sub.prodMk measurable_coupledIBP_sub)]
  have hm_exp : Measurable fun a : Ω_sub × Measure X ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂(coupledBaseCRM a.1.1 a.1.2.1 a.1.2.2.1
            (fun k ↦ (a.1.2.2.2.1 k).2),
          (coupledIBP a.1.2.1 a.1.2.2.1 (fun k ↦ (a.1.2.2.2.1 k).1) a.1.2.2.2.2, a.2)).1 +
        ∑ j, ∑ i, ∫⁻ x, f j i x ∂(coupledBaseCRM a.1.1 a.1.2.1 a.1.2.2.1
            (fun k ↦ (a.1.2.2.2.1 k).2),
          (coupledIBP a.1.2.1 a.1.2.2.1 (fun k ↦ (a.1.2.2.2.1 k).1) a.1.2.2.2.2, a.2)).2.1 j i +
        ∫⁻ x, g x ∂(coupledBaseCRM a.1.1 a.1.2.1 a.1.2.2.1 (fun k ↦ (a.1.2.2.2.1 k).2),
          (coupledIBP a.1.2.1 a.1.2.2.1 (fun k ↦ (a.1.2.2.2.1 k).1) a.1.2.2.2.2, a.2)).2.2) :
        ℝ≥0∞) :=
    hm_pouter.comp hm_L
  rw [Measure.lintegral_compProd hm_exp]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_isFiniteMeasure_coupledBaseCRM_sub G₀ hG₀ τ₀ hτ₀ ν G M hψ hmtp0 hmtptop]
    with ω hB₀_fin
  let B₀ := coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)
  let _ : IsFiniteMeasure B₀ := hB₀_fin
  simp_rw [ENNReal.expNeg_add, ENNReal.coe_mul]
  have hm_z : Measurable fun z : Measure X ↦ (ENNReal.expNeg (∫⁻ x, g x ∂z) : ℝ≥0∞) := by fun_prop
  rw [lintegral_const_mul _ hm_z]
  have hK : ∫⁻ z, (ENNReal.expNeg (∫⁻ x, g x ∂z) : ℝ≥0∞) ∂K_unseen ω =
      (ENNReal.expNeg (∫⁻ x, h_g x ∂B₀) : ℝ≥0∞) := by
    dsimp only [K_unseen]
    rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_pi_apply 0),
      lintegral_map hm_z (measurable_pi_apply 0), ibpKernel_apply_of_isFiniteMeasure]
    have hL1 := laplaceFunctional_ibpLaw B₀ ν_new G_new 1 (f := fun _ ↦ g) (fun _ ↦ hg)
    simpa only [Fin.sum_univ_one, Fin.prod_univ_one] using hL1
  rw [hK, lintegral_add_left hf₀, ENNReal.expNeg_add, ENNReal.coe_mul]
  dsimp only [B₀]
  ring

/-- **Corollary 3.3 slice Bayes predictive conditioning (`posteriorUnseenPredictiveKernel`)**:
restricting the coupled `(J + 1)` unseen-group law to `{ξ = r ∧ ∀ k, X_k = fun j ↦ n j k}` and
marginalizing out `(coupledBaseCRM, coupledIBP)` yields `((c_r * c_xl) • (Y_law.prod A_obs_law))
⊗ₘ posteriorUnseenPredictiveKernel G₀ τ₀ ν G M ν_new G_new n`. -/
theorem coupledSubclusterLaw_slice_unseen_predictive_eq_compProd {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G_new]
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (n : Fin J → Fin r → ℕ) (hn : ∀ k, 0 < ∑ j, n j k)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ≥0 := ∑ j, ψ j
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
    let K_unseen := ((ibpKernel (X := X) ν_new G_new 1).map (fun z ↦ z 0)).comap
      (fun ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) ↦
        coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))
      measurable_coupledBaseCRM_sub
    ∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
    ((((coupledSubclusterLaw G₀ τ₀ ν G M).restrict
        {ω | ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k}) ⊗ₘ K_unseen).map
        (fun q ↦ (((fun k : Fin r ↦ q.1.2.2.1 k),
            (fun j (k : Fin r) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))), q.2))) =
      ((poissonMeasure rate {r} * ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
        ((Measure.pi fun _ : Fin r ↦ G0_bar).prod
          (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
            jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
        posteriorUnseenPredictiveKernel G₀ τ₀ ν G M ν_new G_new n := by
  intro ψ κ G0_bar rate K_unseen hprob_L
  obtain ⟨hSub, hMark, hG0, _⟩ :=
    isProbabilityMeasure_coupledSubclusterLaw G₀ hG₀ τ₀ ν G M hψ hmtp0 hmtptop
  let _ : IsProbabilityMeasure (coupledSubclusterLaw G₀ τ₀ ν G M) := hSub
  let _ : IsProbabilityMeasure (coupledMarkArrayLaw ν G M) := hMark
  let _ : IsProbabilityMeasure G0_bar := hG0
  let _ (j : Fin J) : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let Ω_sub := Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
    (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))
  let S_sl : Set Ω_sub := {ω | ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k}
  let Obs_n := (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
  let obsProj : Ω_sub → Obs_n := fun ω ↦
    (fun k : Fin r ↦ ω.2.2.1 k,
      fun j (k : Fin r) (l : Fin (n j k)) ↦ ω.2.2.2.2 j (k.val, l.val))
  have hm_obs : Measurable obsProj := by
    dsimp only [obsProj]
    exact (measurable_pi_iff.mpr fun k : Fin r ↦
      ((measurable_pi_apply (k : ℕ)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)) :
          Measurable fun ω : Ω_sub ↦ ω.2.2.1 k)).prodMk
      (measurable_pi_iff.mpr fun j : Fin J ↦ measurable_pi_iff.mpr fun k : Fin r ↦
        measurable_pi_iff.mpr fun l : Fin (n j k) ↦
          ((measurable_pi_apply (k.val, l.val)).comp ((measurable_pi_apply j).comp
            (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
              measurable_snd)))) :
              Measurable fun ω : Ω_sub ↦ ω.2.2.2.2 j (k.val, l.val)))
  let midProj : Ω_sub → Obs_n × Measure X := fun ω ↦
    (obsProj ω, coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))
  have hm_mid : Measurable midProj := hm_obs.prodMk measurable_coupledBaseCRM_sub
  have hmid_law : (((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_sl).map midProj) =
      ((poissonMeasure rate {r} * ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
        ((Measure.pi fun _ : Fin r ↦ G0_bar).prod
          (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
            jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
        ((posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)).comap Prod.fst measurable_fst) :=
    coupledSubclusterLaw_slice_midProj_eq G₀ hG₀ τ₀ ν G M hψ n hn hmtp0 hmtptop
  have hm_Ssl : MeasurableSet S_sl := by
    rw [show S_sl = ((fun ω : Ω_sub ↦ ω.2.1) ⁻¹' {r}) ∩ ⋂ k : Fin r,
        ((fun ω : Ω_sub ↦ (ω.2.2.2.1 k.val).1) ⁻¹' {fun j ↦ n j k}) by ext ω; simp [S_sl]]
    exact ((measurable_fst.comp measurable_snd) (measurableSet_singleton r)).inter
      (MeasurableSet.iInter fun k : Fin r ↦
        (by fun_prop : Measurable fun ω : Ω_sub ↦ (ω.2.2.2.1 k.val).1)
          (measurableSet_singleton _))
  let K_ibp : Kernel (Obs_n × Measure X) (Measure X) :=
    ((ibpKernel (X := X) ν_new G_new 1).map (fun z ↦ z 0)).comap Prod.snd measurable_snd
  have hm_out : Measurable fun q : Ω_sub × Measure X ↦ (obsProj q.1, q.2) :=
    (hm_obs.comp measurable_fst).prodMk measurable_snd
  have hm_proj_out : Measurable fun p : (Obs_n × Measure X) × Measure X ↦ (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hstep_mid :
      (((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_sl) ⊗ₘ K_unseen).map
          (fun q ↦ (obsProj q.1, q.2)) =
        ((((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_sl).map midProj) ⊗ₘ K_ibp).map
          (fun p ↦ (p.1.1, p.2)) := by
    refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    rw [Measure.map_apply hm_out (hE.prod hF), Measure.compProd_apply (hm_out (hE.prod hF)),
      Measure.map_apply hm_proj_out (hE.prod hF),
      Measure.compProd_apply (hm_proj_out (hE.prod hF)),
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hm_proj_out (hE.prod hF))) hm_mid]
    refine setLIntegral_congr_fun hm_Ssl fun ω _ ↦ ?_
    by_cases ho : obsProj ω ∈ E
    · have hpre1 : Prod.mk ω ⁻¹' ((fun q : Ω_sub × Measure X ↦ (obsProj q.1, q.2)) ⁻¹'
          (E ×ˢ F)) = F := by ext z; simp [ho]
      have hpre2 : Prod.mk (midProj ω) ⁻¹' ((fun p : (Obs_n × Measure X) × Measure X ↦
          (p.1.1, p.2)) ⁻¹' (E ×ˢ F)) = F := by ext z; simp [midProj, ho]
      rw [hpre1, hpre2]; rfl
    · have hpre1 : Prod.mk ω ⁻¹' ((fun q : Ω_sub × Measure X ↦ (obsProj q.1, q.2)) ⁻¹'
          (E ×ˢ F)) = ∅ := by ext z; simp [ho]
      have hpre2 : Prod.mk (midProj ω) ⁻¹' ((fun p : (Obs_n × Measure X) × Measure X ↦
          (p.1.1, p.2)) ⁻¹' (E ×ˢ F)) = ∅ := by ext z; simp [midProj, ho]
      rw [hpre1, hpre2, measure_empty, measure_empty]
  rw [show (fun q : Ω_sub × Measure X ↦ (((fun k : Fin r ↦ q.1.2.2.1 k),
      (fun j (k : Fin r) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))), q.2)) =
      fun q : Ω_sub × Measure X ↦ (obsProj q.1, q.2) from rfl,
    hstep_mid, hmid_law, Measure.compProd_smul_left, Measure.compProd_smul_left,
    Measure.map_smul _ hm_proj_out.aemeasurable, Measure.compProd_smul_left]
  congr 1
  let P_obs := (Measure.pi fun _ : Fin r ↦ G0_bar).prod
    (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
      jointTruncMarkMeasure (ν j) (G j) (M j))
  let _ : IsProbabilityMeasure P_obs := inferInstance
  let K_crm : Kernel Obs_n (Measure X) :=
    (posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)).comap Prod.fst measurable_fst
  let _ : IsMarkovKernel K_ibp := ⟨fun p ↦ by
    dsimp only [K_ibp]
    rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1))]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
      inferInstance⟩
  let _ : IsProbabilityMeasure (((P_obs ⊗ₘ K_crm) ⊗ₘ K_ibp).map
      (fun p : (Obs_n × Measure X) × Measure X ↦ (p.1.1, p.2))) :=
    (Measure.isProbabilityMeasure_map_iff hm_proj_out.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  rw [Measure.map_apply hm_proj_out (hE.prod hF),
    Measure.compProd_apply (hm_proj_out (hE.prod hF)),
    Measure.compProd_apply_prod hE hF]
  have hm_k : Measurable fun p : Obs_n × Measure X ↦
      (K_ibp p) (Prod.mk p ⁻¹' ((fun r : (Obs_n × Measure X) × Measure X ↦
        (r.1.1, r.2)) ⁻¹' (E ×ˢ F))) :=
    Kernel.measurable_kernel_prodMk_left (hm_proj_out (hE.prod hF))
  rw [Measure.lintegral_compProd hm_k, ← lintegral_indicator hE]
  refine lintegral_congr fun q ↦ ?_
  by_cases hq : q ∈ E
  · rw [Set.indicator_of_mem hq]
    have hpre (B₀ : Measure X) : Prod.mk (q, B₀) ⁻¹'
        ((fun r : (Obs_n × Measure X) × Measure X ↦ (r.1.1, r.2)) ⁻¹' (E ×ˢ F)) = F := by
      ext z; simp [hq]
    simp_rw [hpre, Kernel.comap_apply, posteriorBaseCRMKernel_apply]
    rw [posteriorUnseenPredictiveKernel_apply, posteriorUnseenPredictiveLaw_def,
      hatZPredictiveLaw_def, Measure.bind_apply hF (by
        exact ((Measure.measurable_map _ (measurable_pi_apply (0 : Fin 1))).comp
          (ibpKernel (X := X) (postThinnedLevyMeasure ν_new G_new 0) G_new 1).measurable
            |>.aemeasurable))]
    have hibp_congr (ν₁ ν₂ : Measure ℝ≥0) [s₁ : SigmaFinite ν₁] [s₂ : SigmaFinite ν₂]
        (hν : ν₁ = ν₂) (B₀ : Measure X) :
        ibpKernel (X := X) ν₁ G_new 1 B₀ = ibpKernel (X := X) ν₂ G_new 1 B₀ := by
      subst hν; rw [Subsingleton.elim s₁ s₂]
    refine lintegral_congr fun B₀ ↦ ?_
    dsimp only [K_ibp]
    rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1)),
      hibp_congr (postThinnedLevyMeasure ν_new G_new 0) ν_new
        (postThinnedLevyMeasure_zero ν_new G_new) B₀]
  · rw [Set.indicator_of_notMem hq]
    have hpre (B₀ : Measure X) : Prod.mk (q, B₀) ⁻¹'
        ((fun r : (Obs_n × Measure X) × Measure X ↦ (r.1.1, r.2)) ⁻¹' (E ×ˢ F)) = ∅ := by
      ext z; simp [hq]
    simp_rw [hpre, measure_empty, lintegral_zero]

end Papers.arxiv_2103_11407
