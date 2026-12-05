module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.HierarchicalPosteriorDefs

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Hierarchical Bayes Slice Disintegration for Group CRMs (Proposition 3.4)

Establishes the full hierarchical Bayes slice disintegration
`coupledHierarchicalLaw_slice_eq_compProd` and its group-CRM marginal
`coupledHierarchicalLaw_slice_snd_eq_compProd` (Proposition 3.4, ``,
Equation ``) under standard Lean axioms.

## Main declarations

- `coupledHierarchicalLaw_slice_eq_compProd`: joint `(Ỹ, Â_{≤ n}), (B₀, μ)` Bayes slice identity.
- `coupledHierarchicalLaw_slice_snd_eq_compProd`: group CRM Bayes slice identity through
  `posteriorGroupCRMKernel`.

## Source correspondence

Formalizes the posterior conditioning identity of Section 3.4 Proposition 3.4
(``, Equation ``) of `arXiv:2103.11407v1`
(`HIBPslabposteriorSubmit.tex`) under standard Lean axioms.

## Formalization notes

Conditioning on the uncollapsed subcluster array `(n_{j,k}, a_{j,k,l})` is essential when marks
can exceed `1`; see `MarkSpecializations.collapsed_atom_count_two_posterior_not_single_gamma`.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure

/-! ### Shared Private Helpers -/

private lemma measurable_smul_dirac_sl {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {c : Ω → ℝ≥0∞} {y : Ω → X} (hc : Measurable c) (hy : Measurable y) :
    Measurable fun ω ↦ c ω • Measure.dirac (y ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hy))

private lemma measurable_finset_sum_smul_dirac_sl {Ω X ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (s : Finset ι) {c : ι → Ω → ℝ≥0∞} (hc : ∀ i, Measurable (c i))
    {y : ι → Ω → X} (hy : ∀ i, Measurable (y i)) :
    Measurable fun ω ↦ ∑ i ∈ s, c i ω • Measure.dirac (y i ω) :=
  Finset.measurable_sum s fun i _ ↦ measurable_smul_dirac_sl (hc i) (hy i)

private lemma map_infinitePi_injective {ι ι' β : Type*} [Fintype ι']
    [MeasurableSpace β] (μ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι' → ι) (hf : Function.Injective f) :
    (Measure.infinitePi μ).map (fun x i' ↦ x (f i')) = Measure.pi fun i' ↦ μ (f i') := by
  classical
  have hm : Measurable fun (x : ι → β) i' ↦ x (f i') :=
    measurable_pi_iff.mpr fun i' ↦ measurable_pi_apply (f i')
  symm; refine Measure.pi_eq fun T hT ↦ ?_
  let S : Finset ι := Finset.univ.image f
  let T' (i : ι) : Set β := if h : ∃ i', f i' = i then T h.choose else Set.univ
  have hT' (i : ι) (_ : i ∈ S) : MeasurableSet (T' i) := by
    dsimp only [T']; split_ifs with h
    · exact hT h.choose
    · exact MeasurableSet.univ
  have hT'_eq (i' : ι') : T' (f i') = T i' := by
    dsimp only [T']
    have hex : ∃ j, f j = f i' := ⟨i', rfl⟩
    rw [dite_eq_left hex, hf hex.choose_spec]
  have hpre : (fun (x : ι → β) i' ↦ x (f i')) ⁻¹' Set.pi Set.univ T = Set.pi (S : Set ι) T' := by
    ext x; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, Finset.mem_coe, S]
    constructor
    · intro hx i hi
      rcases Finset.mem_image.mp hi with ⟨i', _, rfl⟩
      rw [hT'_eq i']; exact hx i'
    · intro hx i'; rw [← hT'_eq i']
      exact hx (f i') (Finset.mem_image_of_mem f (Finset.mem_univ i'))
  rw [Measure.map_apply hm (.univ_pi hT), hpre, Measure.infinitePi_pi μ hT',
    Finset.prod_image (fun a _ b _ hab ↦ hf hab)]
  exact Finset.prod_congr rfl fun i' _ ↦ by rw [hT'_eq i']

private lemma map_infinitePi_natProd_sigma {r : ℕ} {m : Fin r → ℕ} {β : Type*}
    [MeasurableSpace β] (μ : ℕ × ℕ → Measure β) [∀ p, IsProbabilityMeasure (μ p)] :
    (Measure.infinitePi μ).map (fun x (k : Fin r) (l : Fin (m k)) ↦ x (k.val, l.val)) =
      Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (m k) ↦ μ (k.val, l.val) := by
  let f : (Σ k : Fin r, Fin (m k)) → ℕ × ℕ := fun p ↦ (p.1.val, p.2.val)
  have hf : Function.Injective f := fun p₁ p₂ h ↦ by
    have hk : p₁.1 = p₂.1 := Fin.ext (Prod.mk.inj h).1
    rcases p₁ with ⟨k₁, l₁⟩; rcases p₂ with ⟨k₂, l₂⟩
    dsimp only at hk; subst hk
    exact congrArg (Sigma.mk k₁) (Fin.ext (Prod.mk.inj h).2)
  have hm1 : Measurable fun (x : ℕ × ℕ → β) (p : Σ k : Fin r, Fin (m k)) ↦ x (f p) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (f p)
  have heq : (fun (x : ℕ × ℕ → β) (k : Fin r) (l : Fin (m k)) ↦ x (k.val, l.val)) =
      (MeasurableEquiv.piCurry (fun _ _ ↦ β)) ∘ (fun x p ↦ x (f p)) := rfl
  have _ : ∀ (k : Fin r) (l : Fin (m k)), SigmaFinite (μ (k.val, l.val)) := fun _ _ ↦
    inferInstance
  rw [heq, ← Measure.map_map (MeasurableEquiv.piCurry _).measurable hm1,
    map_infinitePi_injective μ f hf]
  exact (TauCeti.measurePreserving_piCurry
    (fun (k : Fin r) (l : Fin (m k)) ↦ μ (k.val, l.val))).map_eq

private lemma map_pi_infinitePi_natProd_sigma {J r : ℕ} {n : Fin J → Fin r → ℕ}
    {β : Fin J → Type*} [∀ j, MeasurableSpace (β j)]
    (μ : ∀ j : Fin J, ℕ × ℕ → Measure (β j)) [∀ j p, IsProbabilityMeasure (μ j p)] :
    (Measure.pi fun j : Fin J ↦ Measure.infinitePi (μ j)).map
        (fun A j (k : Fin r) (l : Fin (n j k)) ↦ A j (k.val, l.val)) =
      Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j k) ↦
        μ j (k.val, l.val) := by
  rw [Measure.pi_map_pi fun j ↦ (measurable_pi_iff.mpr fun k : Fin r ↦
    measurable_pi_iff.mpr fun l : Fin (n j k) ↦
      measurable_pi_apply (k.val, l.val)).aemeasurable]
  exact congrArg Measure.pi (funext fun j ↦ map_infinitePi_natProd_sigma (μ j))

private lemma restrict_compProd_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {S : Set α} (hS : MeasurableSet S) :
    (μ ⊗ₘ κ).restrict (S ×ˢ Set.univ) = (μ.restrict S) ⊗ₘ κ := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.compProd_apply (hE.inter (hS.prod .univ)),
    Measure.compProd_apply hE, ← lintegral_indicator hS]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    congr 1; ext b; simp [ha]
  · rw [Set.indicator_of_notMem ha]
    have hem : Prod.mk a ⁻¹' (E ∩ S ×ˢ Set.univ) = ∅ := by ext b; simp [ha]
    rw [hem, measure_empty]

private lemma measurable_prod_tail_coe {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (P : Measure δ) [IsProbabilityMeasure P]
    {C : Set (β × (γ × δ))} (hC : MeasurableSet C)
    (g : α → β) (h : α → γ) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun a : α ↦ P {s | (g a, (h a, s)) ∈ C} := by
  have hm_pre : MeasurableSet ((fun p : α × δ ↦ (g p.1, (h p.1, p.2))) ⁻¹' C) :=
    ((hg.comp measurable_fst).prodMk ((hh.comp measurable_fst).prodMk measurable_snd)) hC
  convert (Kernel.const α P).measurable_kernel_prodMk_left hm_pre <;> rfl

/-! ### Full Hierarchical Bayes Slice Disintegration (Proposition 3.4) -/

/-- **Full hierarchical Bayes slice disintegration** (Proposition 3.4, joint `(B₀, μ)` form):
on the event `{q | q.1.2.1 = r ∧ ∀ k : Fin r, (q.1.2.2.2.1 k).1 = fun j ↦ n j k}`, pushing
`coupledHierarchicalLaw` forward to `((Ỹ, Â_{≤ n}), (coupledBaseCRM, coupledGroupCRM))`
disintegrates cleanly through `posteriorGroupBaseCRMKernel G₀ τ₀ ν G M n`. -/
theorem coupledHierarchicalLaw_slice_eq_compProd {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (n : Fin J → Fin r → ℕ) (hn : ∀ k, 0 < ∑ j, n j k)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ≥0 := ∑ j, ψ j
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
    ∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
    (((coupledHierarchicalLaw G₀ τ₀ ν G M).restrict
        {q | q.1.2.1 = r ∧ ∀ k : Fin r, (q.1.2.2.2.1 k).1 = fun j ↦ n j k}).map
        (fun q ↦ (((fun k : Fin r ↦ q.1.2.2.1 k),
            (fun j (k : Fin r) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))),
          (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
           coupledGroupCRM q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1)
             q.2.1 q.2.2.1 q.2.2.2)))) =
      ((poissonMeasure rate {r} * ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
        ((Measure.pi fun _ : Fin r ↦ G0_bar).prod
          (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
            jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
        posteriorGroupBaseCRMKernel G₀ τ₀ ν G M n := by
  intro ψ κ G0_bar rate hprob_L
  have hκ : 0 < κ := pos_iff_ne_zero.mpr fun hz ↦ hmtp0 (by
    change mtpTotalRate τ₀ κ = 0; rw [hz, mtpTotalRate_zero])
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  let _ : IsProbabilityMeasure (mtpMeasureNNReal τ₀ ψ) :=
    isProbabilityMeasure_mtpMeasureNNReal hmtp0 hmtptop
  let J_law := (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ
  let _ : IsProbabilityMeasure J_law :=
    isProbabilityMeasure_smul_activeBaseClusterJoint τ₀ ψ hmtp0 hmtptop
  let _ (j : Fin J) : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let _ : IsProbabilityMeasure (coupledMarkArrayLaw ν G M) := by
    rw [coupledMarkArrayLaw_def]; infer_instance
  let _ : IsProbabilityMeasure (coupledSubclusterLaw G₀ τ₀ ν G M) := by
    rw [coupledSubclusterLaw_def]; infer_instance
  let _ : IsProbabilityMeasure (coupledHierarchicalLaw G₀ τ₀ ν G M) := by
    rw [coupledHierarchicalLaw_def]; infer_instance
  let L_law := Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k)
  let B_law := crmLaw (tiltedLevyMeasure τ₀ κ) G₀
  let Y_law := Measure.pi fun _ : Fin r ↦ G0_bar
  let A_obs_law := Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦
    Measure.pi fun _ : Fin (n j k) ↦ jointTruncMarkMeasure (ν j) (G j) (M j)
  let _ : IsProbabilityMeasure L_law := inferInstance
  let _ : IsProbabilityMeasure B_law := inferInstance
  let _ : IsProbabilityMeasure Y_law := inferInstance
  let _ : IsProbabilityMeasure A_obs_law := inferInstance
  let Ω₁ := Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
    (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))
  let Ω₂ := (Fin J → Measure X) × ((Fin J → ℕ → Measure ℝ≥0) × (Fin J → ℕ × ℕ → ℝ≥0))
  let Obs := (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
  let BaseLat := Measure X × (Fin r → ℝ≥0)
  let TailFin := (Fin J → Measure X) × ((Fin J → Fin r → Measure ℝ≥0) ×
    (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0))
  let S_base : Set Ω₁ := {ω | ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k}
  have hm_Sbase : MeasurableSet S_base := by
    rw [show S_base = ((fun ω : Ω₁ ↦ ω.2.1) ⁻¹' {r}) ∩ ⋂ k : Fin r,
        ((fun ω : Ω₁ ↦ (ω.2.2.2.1 k.val).1) ⁻¹' {fun j ↦ n j k}) by ext ω; simp [S_base]]
    exact ((measurable_fst.comp measurable_snd) (measurableSet_singleton r)).inter
      (MeasurableSet.iInter fun k : Fin r ↦
        (by fun_prop : Measurable fun ω : Ω₁ ↦ (ω.2.2.2.1 k.val).1) (measurableSet_singleton _))
  have hm_slice : {q : Ω₁ × Ω₂ |
      q.1.2.1 = r ∧ ∀ k : Fin r, (q.1.2.2.2.1 k).1 = fun j ↦ n j k} = S_base ×ˢ Set.univ := by
    ext q; simp [S_base]
  let obsProj : Ω₁ → Obs := fun ω ↦
    (fun k : Fin r ↦ ω.2.2.1 k, fun j (k : Fin r) (l : Fin (n j k)) ↦ ω.2.2.2.2 j (k.val, l.val))
  let latProj : Ω₁ → BaseLat := fun ω ↦ (ω.1, fun k : Fin r ↦ (ω.2.2.2.1 k).2)
  let tailProj : Ω₂ → TailFin := fun η ↦
    (η.1, (fun j (k : Fin r) ↦ η.2.1 j k,
      fun j (k : Fin r) (l : Fin (n j k)) ↦ η.2.2 j (k.val, l.val)))
  have hm_obs : Measurable obsProj :=
    (measurable_pi_iff.mpr fun k : Fin r ↦ (measurable_pi_apply (k : ℕ)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_pi_iff.mpr fun j : Fin J ↦ measurable_pi_iff.mpr fun k : Fin r ↦
        measurable_pi_iff.mpr fun l : Fin (n j k) ↦ (measurable_pi_apply (k.val, l.val)).comp
          ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp
            (measurable_snd.comp measurable_snd)))))
  have hm_lat : Measurable latProj :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun k : Fin r ↦ measurable_snd.comp
      ((measurable_pi_apply (k : ℕ)).comp (measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))))
  have hm_tail : Measurable tailProj :=
    measurable_fst.prodMk
      ((measurable_pi_iff.mpr fun j : Fin J ↦ measurable_pi_iff.mpr fun k : Fin r ↦
        (measurable_pi_apply (k : ℕ)).comp ((measurable_pi_apply j).comp
          (measurable_fst.comp measurable_snd))).prodMk
       (measurable_pi_iff.mpr fun j : Fin J ↦ measurable_pi_iff.mpr fun k : Fin r ↦
         measurable_pi_iff.mpr fun l : Fin (n j k) ↦ (measurable_pi_apply (k.val, l.val)).comp
           ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))
  let outFn : Obs → BaseLat → TailFin → Measure X × (Fin J → Measure X) := fun o bl tf ↦
    (bl.1 + ∑ k : Fin r, (bl.2 k : ℝ≥0∞) • Measure.dirac (o.1 k),
     fun j : Fin J ↦ tf.1 j +
       ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂tf.2.1 j k) • Measure.dirac (o.1 k) +
       ∑ k : Fin r, (∑ l : Fin (n j k), (tf.2.2 j k l : ℝ≥0∞)) • Measure.dirac (o.1 k))
  have hm_out : Measurable fun q : Obs × (BaseLat × TailFin) ↦ outFn q.1 q.2.1 q.2.2 := by
    have hmY (k : Fin r) : Measurable fun q : Obs × (BaseLat × TailFin) ↦ q.1.1 k :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
    have hmB : Measurable fun q : Obs × (BaseLat × TailFin) ↦
        q.2.1.1 + ∑ k : Fin r, (q.2.1.2 k : ℝ≥0∞) • Measure.dirac (q.1.1 k) :=
      (measurable_fst.comp (measurable_fst.comp measurable_snd)).add
        (measurable_finset_sum_smul_dirac_sl Finset.univ (fun k ↦ measurable_coe_nnreal_ennreal.comp
          ((measurable_pi_apply k).comp (measurable_snd.comp
            (measurable_fst.comp measurable_snd)))) hmY)
    have hmμ : Measurable fun q : Obs × (BaseLat × TailFin) ↦ fun j : Fin J ↦ q.2.2.1 j +
        ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.2.2.1 j k) • Measure.dirac (q.1.1 k) +
        ∑ k : Fin r, (∑ l : Fin (n j k), (q.2.2.2.2 j k l : ℝ≥0∞)) • Measure.dirac (q.1.1 k) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      have h1 : Measurable fun q : Obs × (BaseLat × TailFin) ↦ q.2.2.1 j :=
        (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have h2 : Measurable fun q : Obs × (BaseLat × TailFin) ↦
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.2.2.1 j k) • Measure.dirac (q.1.1 k) :=
        measurable_finset_sum_smul_dirac_sl Finset.univ
          (fun k ↦ (Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp
            ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp
              (measurable_fst.comp (measurable_snd.comp
                (measurable_snd.comp measurable_snd)))))) hmY
      have h3 : Measurable fun q : Obs × (BaseLat × TailFin) ↦
          ∑ k : Fin r, (∑ l : Fin (n j k), (q.2.2.2.2 j k l : ℝ≥0∞)) •
            Measure.dirac (q.1.1 k) :=
        measurable_finset_sum_smul_dirac_sl Finset.univ
          (fun k ↦ Finset.measurable_sum Finset.univ fun l _ ↦
            measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply l).comp
              ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp
                (measurable_snd.comp (measurable_snd.comp
                  (measurable_snd.comp measurable_snd))))))) hmY
      exact (h1.add h2).add h3
    exact hmB.prodMk hmμ
  have hm_pair : Measurable fun q : Obs × (BaseLat × TailFin) ↦
      (q.1, outFn q.1 q.2.1 q.2.2) := measurable_fst.prodMk hm_out
  have hm_full : Measurable fun q : Ω₁ × Ω₂ ↦
      (obsProj q.1, outFn (obsProj q.1) (latProj q.1) (tailProj q.2)) :=
    hm_pair.comp ((hm_obs.comp measurable_fst).prodMk
      ((hm_lat.comp measurable_fst).prodMk (hm_tail.comp measurable_snd)))
  have hae : (fun q : Ω₁ × Ω₂ ↦ (obsProj q.1,
        (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
         coupledGroupCRM q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1)
           q.2.1 q.2.2.1 q.2.2.2))) =ᵐ[
      ((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_base) ⊗ₘ groupCRMDecompositionKernel ν G M]
      fun q : Ω₁ × Ω₂ ↦ (obsProj q.1, outFn (obsProj q.1) (latProj q.1) (tailProj q.2)) := by
    have hae_fst : ∀ᵐ q ∂(((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_base) ⊗ₘ
        groupCRMDecompositionKernel ν G M), q.1 ∈ S_base :=
      Measure.ae_compProd_of_ae_fst _ hm_Sbase (ae_restrict_mem hm_Sbase)
    filter_upwards [hae_fst] with q hq
    rcases hq with ⟨hξ, hX⟩
    dsimp only [obsProj, latProj, tailProj, outFn]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; rw [coupledBaseCRM_def, hξ]
      exact congrArg (q.1.1 + ·) (Fin.sum_univ_eq_sum_range
        (fun k ↦ ((q.1.2.2.2.1 k).2 : ℝ≥0∞) • Measure.dirac (q.1.2.2.1 k)) r).symm
    · funext j; dsimp only; rw [coupledGroupCRM_def, hξ]
      have h1 : (∑ k ∈ Finset.range r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.2.1 j k) •
          Measure.dirac (q.1.2.2.1 k)) =
          ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂q.2.2.1 j k) • Measure.dirac (q.1.2.2.1 k) :=
        (Fin.sum_univ_eq_sum_range _ r).symm
      have h2 : (∑ k ∈ Finset.range r,
          (∑ l ∈ Finset.range ((q.1.2.2.2.1 k).1 j), (q.2.2.2 j (k, l) : ℝ≥0∞)) •
            Measure.dirac (q.1.2.2.1 k)) =
          ∑ k : Fin r, (∑ l : Fin (n j k), (q.2.2.2 j (k.val, l.val) : ℝ≥0∞)) •
            Measure.dirac (q.1.2.2.1 k) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦
          (∑ l ∈ Finset.range ((q.1.2.2.2.1 k).1 j), (q.2.2.2 j (k, l) : ℝ≥0∞)) •
            Measure.dirac (q.1.2.2.1 k)) r]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkj := congrFun (hX k) j
        rw [hkj]
        congr 1; exact (Fin.sum_univ_eq_sum_range (fun l ↦ (q.2.2.2 j (k.val, l) : ℝ≥0∞))
          (n j k)).symm
      rw [h1, h2]
  -- Now define the finite-dimensional conditional kernel `K_fin : Kernel (Obs × BaseLat) TailFin`
  let K_mu : Kernel (Measure X) (Fin J → Measure X) :=
    piMarkovKernel fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
  let K_s : Kernel (Fin r → ℝ≥0) (Fin J → Fin r → Measure ℝ≥0) :=
    piMarkovKernel fun j : Fin J ↦ piMarkovKernel fun k : Fin r ↦
      (scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))).comap
        (fun L : Fin r → ℝ≥0 ↦ L k) (measurable_pi_apply k)
  let K_S : Kernel (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
      (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0) :=
    piMarkovKernel fun j : Fin J ↦ piMarkovKernel fun k : Fin r ↦
      piMarkovKernel fun l : Fin (n j k) ↦
        (groupJumpPosteriorKernel (ν j) (G j) (M j)).comap
          (fun a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0 ↦ a j k l)
          ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp (measurable_pi_apply j)))
  let K_fin : Kernel (Obs × BaseLat) TailFin :=
    (K_mu.comap (fun p : Obs × BaseLat ↦ p.2.1) (measurable_fst.comp measurable_snd)) ×ₖ
      ((K_s.comap (fun p : Obs × BaseLat ↦ p.2.2) (measurable_snd.comp measurable_snd)) ×ₖ
       (K_S.comap (fun p : Obs × BaseLat ↦ p.1.2) (measurable_snd.comp measurable_fst)))
  have htail_eq (ω : Ω₁) :
      (groupCRMDecompositionKernel ν G M ω).map tailProj = K_fin (obsProj ω, latProj ω) := by
    let p_mu := Measure.pi fun j : Fin J ↦
      crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1
    let p_s := Measure.pi fun j : Fin J ↦ Measure.infinitePi fun k : ℕ ↦
      scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (ω.2.2.2.1 k).2
    let p_S := Measure.pi fun j : Fin J ↦ Measure.infinitePi fun kl : ℕ × ℕ ↦
      groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl)
    let f_s : (Fin J → ℕ → Measure ℝ≥0) → (Fin J → Fin r → Measure ℝ≥0) :=
      fun st j (k : Fin r) ↦ st j k
    let f_S : (Fin J → ℕ × ℕ → ℝ≥0) → (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0) :=
      fun Sj j (k : Fin r) (l : Fin (n j k)) ↦ Sj j (k.val, l.val)
    have hms : Measurable f_s := measurable_pi_iff.mpr fun j : Fin J ↦
      measurable_pi_iff.mpr fun k : Fin r ↦
        (measurable_pi_apply (k : ℕ)).comp (measurable_pi_apply j)
    have hmS : Measurable f_S := measurable_pi_iff.mpr fun j : Fin J ↦
      measurable_pi_iff.mpr fun k : Fin r ↦
        measurable_pi_iff.mpr fun l : Fin (n j k) ↦
          (measurable_pi_apply (k.val, l.val)).comp (measurable_pi_apply j)
    have hs_eq : p_s.map f_s = K_s (latProj ω).2 := by
      dsimp only [p_s, f_s]
      change (Measure.pi fun j : Fin J ↦ Measure.infinitePi fun k : ℕ ↦
          scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (ω.2.2.2.1 k).2).map
        (fun st j ↦ (fun x (k : Fin r) ↦ x k) (st j)) = K_s (latProj ω).2
      have hm_s_eval : Measurable fun (x : ℕ → Measure ℝ≥0) (k : Fin r) ↦ x k :=
        measurable_pi_iff.mpr fun k : Fin r ↦ measurable_pi_apply (k : ℕ)
      rw [Measure.pi_map_pi (f := fun _ (x : ℕ → Measure ℝ≥0) (k : Fin r) ↦ x k)
        fun _ ↦ hm_s_eval.aemeasurable]
      simp only [K_s, piMarkovKernel_apply, Kernel.comap_apply, latProj]
      refine congrArg Measure.pi (funext fun j ↦ ?_)
      let q_s (k : ℕ) : ProbabilityMeasure (Measure ℝ≥0) :=
        ⟨scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
          (ω.2.2.2.1 k).2, inferInstance⟩
      exact TauCeti.MeasureTheory.map_prefixProj_infinitePi q_s r
    have hS_eq : p_S.map f_S = K_S (obsProj ω).2 := by
      dsimp only [p_S, f_S, K_S, obsProj]
      simp only [piMarkovKernel_apply, Kernel.comap_apply]
      exact map_pi_infinitePi_natProd_sigma
        (fun j kl ↦ groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl))
    rw [groupCRMDecompositionKernel_apply]
    change (p_mu.prod (p_s.prod p_S)).map (Prod.map id (Prod.map f_s f_S)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (hms.prodMap hmS),
      ← Measure.map_prod_map _ _ hms hmS, Measure.map_id, hs_eq, hS_eq]
    dsimp only [K_fin]
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
      Kernel.comap_apply]
    change p_mu.prod ((K_s (latProj ω).2).prod (K_S (obsProj ω).2)) =
      (K_mu (latProj ω).1).prod ((K_s (latProj ω).2).prod (K_S (obsProj ω).2))
    exact congrArg (fun m : Measure (Fin J → Measure X) ↦
        m.prod ((K_s (latProj ω).2).prod (K_S (obsProj ω).2)))
      (by dsimp only [K_mu]; rw [piMarkovKernel_apply])
  -- Push `(coupledSubclusterLaw.restrict S_base)` forward to `Obs × BaseLat`:
  let c_r : ℝ≥0∞ := poissonMeasure rate {r}
  let c_xl : ℝ≥0∞ := ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}
  have hbase_step : ((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_base).map
      (fun ω : Ω₁ ↦ (obsProj ω, latProj ω)) =
      (c_r * c_xl) • ((Y_law.prod A_obs_law).prod (B_law.prod L_law)) := by
    let E_xl : Set (ℕ → (Fin J → ℕ) × ℝ≥0) := {xl | ∀ k : Fin r, (xl k).1 = fun j ↦ n j k}
    let proj_L : (ℕ → (Fin J → ℕ) × ℝ≥0) → Fin r → ℝ≥0 := fun xl k ↦ (xl k).2
    have hm_projL : Measurable proj_L := by fun_prop
    have hmE_xl : MeasurableSet E_xl := by
      rw [show E_xl = ⋂ k : Fin r, (fun xl : ℕ → (Fin J → ℕ) × ℝ≥0 ↦ (xl k).1) ⁻¹'
        {fun j ↦ n j k} by ext xl; simp [E_xl]]
      exact MeasurableSet.iInter fun k ↦
        (measurable_fst.comp (measurable_pi_apply k.val)) (measurableSet_singleton _)
    have hXL_map : ((Measure.infinitePi fun _ : ℕ ↦ J_law).restrict E_xl).map proj_L =
        c_xl • L_law := by
      let μ := ((Measure.infinitePi fun _ : ℕ ↦ J_law).restrict E_xl).map proj_L
      have huniv_c : μ Set.univ = c_xl := by
        rw [Measure.map_apply hm_projL .univ, preimage_univ, Measure.restrict_apply_univ,
          show E_xl = (Finset.range r : Set ℕ).pi (fun i ↦ if h : i < r then
            ({fun j ↦ n j ⟨i, h⟩} : Set (Fin J → ℕ)) ×ˢ (Set.univ : Set ℝ≥0) else Set.univ) by
            ext xl; simp only [E_xl, Finset.coe_range, Set.mem_pi, mem_Iio, mem_ofPred_eq]
            exact ⟨fun hx i hi ↦ by simp [hi, hx ⟨i, hi⟩],
              fun hx ⟨i, hi⟩ ↦ by simpa [hi] using hx i hi⟩,
          Measure.infinitePi_pi _ fun i hi ↦ by
            rw [Finset.mem_range] at hi; simp [hi, MeasurableSet.of_discrete.prod .univ],
          ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_set : ({fun j ↦ n j ⟨k.val, k.isLt⟩} : Set (Fin J → ℕ)) ×ˢ (Set.univ : Set ℝ≥0) =
            Prod.fst ⁻¹' {fun j ↦ n j k} := by ext p; simp
        rw [dite_eq_left k.isLt, hk_set, ← Measure.fst_apply .of_discrete,
          show J_law = (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ from rfl,
          fst_smul_activeBaseClusterJoint]
      have hc_le1 : c_xl ≤ 1 := Finset.prod_le_one fun _ _ ↦ prob_le_one
      let _ : IsFiniteMeasure μ := ⟨by rw [huniv_c]; exact hc_le1.trans_lt ENNReal.one_lt_top⟩
      let _ : IsFiniteMeasure (c_xl • L_law) := ⟨by simp [hc_le1.trans_lt ENNReal.one_lt_top]⟩
      by_cases hc0 : c_xl = 0
      · have hzero : μ = 0 := by rw [← Measure.measure_univ_eq_zero, huniv_c, hc0]
        change μ = c_xl • L_law; rw [hzero, hc0, zero_smul]
      · have hc_ne : c_xl ≠ 0 := hc0
        have hc_lt : c_xl < ∞ := hc_le1.trans_lt ENNReal.one_lt_top
        have hinv_eq : c_xl⁻¹ • μ = L_law := (Measure.pi_eq fun T hT ↦ by
          have hinter : proj_L ⁻¹' Set.pi Set.univ T ∩ E_xl =
              (Finset.range r : Set ℕ).pi (fun i ↦ if h : i < r then
                ({fun j ↦ n j ⟨i, h⟩} : Set (Fin J → ℕ)) ×ˢ T ⟨i, h⟩ else Set.univ) := by
            ext xl; simp only [mem_inter_iff, mem_preimage, E_xl, mem_ofPred_eq,
              Finset.coe_range, Set.mem_pi, mem_Iio, proj_L]
            constructor
            · rintro ⟨h1, h2⟩ i hi; simp [hi, h1 ⟨i, hi⟩ (mem_univ _), h2 ⟨i, hi⟩]
            · intro h
              refine ⟨fun k _ ↦ ?_, fun k ↦ ?_⟩
              · have hk := h k.val k.isLt
                simp only [dite_eq_left k.isLt, mem_prod] at hk; exact hk.2
              · have hk := h k.val k.isLt
                simp only [dite_eq_left k.isLt, mem_prod, mem_singleton_iff] at hk; exact hk.1
          rw [smul_apply, smul_eq_mul, Measure.map_apply hm_projL (.univ_pi hT),
            Measure.restrict_apply (hm_projL (.univ_pi hT)), hinter,
            Measure.infinitePi_pi _ fun i hi ↦ by
              rw [Finset.mem_range] at hi; simp [hi, MeasurableSet.of_discrete.prod (hT ⟨i, hi⟩)],
            ← Fin.prod_univ_eq_prod_range]
          have hprod : (∏ k : Fin r, J_law ((if h : (k : ℕ) < r then
              ({fun j ↦ n j ⟨(k : ℕ), h⟩} : Set (Fin J → ℕ)) ×ˢ T ⟨(k : ℕ), h⟩ else Set.univ))) =
              c_xl * ∏ k : Fin r, baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k) (T k) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun k _ ↦ by
              have hk_set : ({fun j ↦ n j ⟨k.val, k.isLt⟩} : Set (Fin J → ℕ)) ×ˢ T ⟨k.val, k.isLt⟩ =
                  ({fun j ↦ n j k} : Set (Fin J → ℕ)) ×ˢ T k := rfl
              rw [dite_eq_left k.isLt, hk_set]
              exact smul_activeBaseClusterJoint_singleton_prod τ₀ ψ (hn k)
                (baseJumpMoment_lt_top_of_mtpTotalRate_lt_top hκ (hn k) hmtptop) (hT k)
          rw [hprod, ← mul_assoc, ENNReal.inv_mul_cancel hc_ne hc_lt.ne, one_mul]).symm
        change μ = c_xl • L_law
        rw [← hinv_eq, smul_smul, ENNReal.mul_inv_cancel hc_ne hc_lt.ne, one_smul]
    let pY : ProbabilityMeasure X := ⟨G0_bar, inferInstance⟩
    let fY : (ℕ → X) → (Fin r → X) := fun Y k ↦ Y k
    let fA : (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0) →
        (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :=
      fun A j (k : Fin r) (l : Fin (n j k)) ↦ A j (k.val, l.val)
    have hmfY : Measurable fY := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k : ℕ)
    have hmfA : Measurable fA := measurable_pi_iff.mpr fun j : Fin J ↦
      measurable_pi_iff.mpr fun k : Fin r ↦ measurable_pi_iff.mpr fun l : Fin (n j k) ↦
        (measurable_pi_apply (k.val, l.val)).comp (measurable_pi_apply j)
    have hA_map : (coupledMarkArrayLaw ν G M).map fA = A_obs_law := by
      rw [coupledMarkArrayLaw_def]
      exact map_pi_infinitePi_natProd_sigma
        (fun j _ ↦ jointTruncMarkMeasure (ν j) (G j) (M j))
    let step1 := Prod.map (id : Measure X → Measure X)
      (Prod.map (id : ℕ → ℕ) (Prod.map fY (Prod.map proj_L fA)))
    have hm_step1 : Measurable step1 := measurable_id.prodMap
      (measurable_id.prodMap (hmfY.prodMap (hm_projL.prodMap hmfA)))
    have hS1 : ((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_base).map step1 =
        B_law.prod ((c_r • Measure.dirac r).prod
          (Y_law.prod ((c_xl • L_law).prod A_obs_law))) := by
      have hm_Sbase_prod : S_base = Set.univ ×ˢ ({r} ×ˢ (Set.univ ×ˢ (E_xl ×ˢ Set.univ))) := by
        ext ⟨b, r', y, xl, a⟩
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨trivial, h1, trivial, h2, trivial⟩,
          fun ⟨_, h1, _, h2, _⟩ ↦ ⟨h1, h2⟩⟩
      rw [hm_Sbase_prod, coupledSubclusterLaw_def, ← Measure.prod_restrict, ← Measure.prod_restrict,
        ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_univ, Measure.restrict_univ, Measure.restrict_singleton]
      change Measure.map (Prod.map id (Prod.map id (Prod.map fY (Prod.map proj_L fA))))
        (B_law.prod ((c_r • Measure.dirac r).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (((Measure.infinitePi fun _ : ℕ ↦ J_law).restrict E_xl).prod
            (coupledMarkArrayLaw ν G M))))) = _
      rw [← Measure.map_prod_map _ _ measurable_id
          (measurable_id.prodMap (hmfY.prodMap (hm_projL.prodMap hmfA))),
        ← Measure.map_prod_map _ _ measurable_id (hmfY.prodMap (hm_projL.prodMap hmfA)),
        ← Measure.map_prod_map _ _ hmfY (hm_projL.prodMap hmfA),
        ← Measure.map_prod_map _ _ hm_projL hmfA,
        Measure.map_id, Measure.map_id, hXL_map, hA_map,
        show (Measure.infinitePi fun _ : ℕ ↦ G0_bar).map fY = Y_law from
          TauCeti.MeasureTheory.map_prefixProj_infinitePi_const pY r]
    let rearr : Measure X × (ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) ×
        (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)))) → Obs × BaseLat :=
      fun p ↦ ((p.2.2.1, p.2.2.2.2), (p.1, p.2.2.2.1))
    have hm_rearr : Measurable rearr := by fun_prop
    have hcomp_rearr : (fun ω : Ω₁ ↦ (obsProj ω, latProj ω)) = rearr ∘ step1 := rfl
    rw [hcomp_rearr, ← Measure.map_map hm_rearr hm_step1, hS1,
      show B_law.prod ((c_r • Measure.dirac r).prod (Y_law.prod ((c_xl • L_law).prod A_obs_law))) =
        (c_r * c_xl) • B_law.prod ((Measure.dirac r).prod (Y_law.prod (L_law.prod A_obs_law))) by
        simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, mul_comm c_xl c_r],
      Measure.map_smul _ hm_rearr.aemeasurable]
    congr 1
    let _ : IsProbabilityMeasure
        ((B_law.prod ((Measure.dirac r).prod (Y_law.prod (L_law.prod A_obs_law)))).map rearr) :=
      (Measure.isProbabilityMeasure_map_iff hm_rearr.aemeasurable).mpr inferInstance
    refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    rw [Measure.map_apply hm_rearr (hE.prod hF), Measure.prod_prod E F,
      ← setLIntegral_one
        (μ := B_law.prod ((Measure.dirac r).prod (Y_law.prod (L_law.prod A_obs_law))))
        (rearr ⁻¹' (E ×ˢ F)),
      ← lintegral_indicator (hm_rearr (hE.prod hF))]
    have hm_B_top : Measurable fun q : Measure X × (ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) ×
        (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)))) ↦
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.2.2.1, q.2.2.2.2) *
          F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1, q.2.2.2.1) :=
      ((measurable_const.indicator hE).comp (by fun_prop)).mul
        ((measurable_const.indicator hF).comp (by fun_prop))
    rw [show (∫⁻ q, (rearr ⁻¹' (E ×ˢ F)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q
          ∂(B_law.prod ((Measure.dirac r).prod (Y_law.prod (L_law.prod A_obs_law))))) =
        ∫⁻ q, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.2.2.1, q.2.2.2.2) *
            F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1, q.2.2.2.1)
          ∂(B_law.prod ((Measure.dirac r).prod (Y_law.prod (L_law.prod A_obs_law)))) from
        lintegral_congr fun q ↦ by
          by_cases h1 : (q.2.2.1, q.2.2.2.2) ∈ E <;> by_cases h2 : (q.1, q.2.2.2.1) ∈ F <;>
            simp [rearr, h1, h2],
      lintegral_prod _ hm_B_top.aemeasurable]
    have hinner_b (b : Measure X) :
        ∫⁻ p : ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) ×
            (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0))),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1, p.2.2.2) *
            F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, p.2.2.1)
          ∂((Measure.dirac r).prod (Y_law.prod (L_law.prod A_obs_law))) =
          (Y_law.prod A_obs_law) E *
            (∫⁻ l : Fin r → ℝ≥0, F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, l) ∂L_law) := by
      have hm_p : Measurable fun p : (Fin r → X) × ((Fin r → ℝ≥0) ×
          (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)) ↦
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, p.2.2) *
            F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, p.2.1) :=
        ((measurable_const.indicator hE).comp (by fun_prop)).mul
          ((measurable_const.indicator hF).comp (by fun_prop))
      have hm_p' : Measurable fun p : ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) ×
          (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0))) ↦
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1, p.2.2.2) *
            F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, p.2.2.1) := hm_p.comp measurable_snd
      rw [lintegral_prod _ hm_p'.aemeasurable]
      dsimp only
      rw [lintegral_dirac' r measurable_const, lintegral_prod _ hm_p.aemeasurable]
      have hy (y : Fin r → X) :
          ∫⁻ q : (Fin r → ℝ≥0) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0),
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, q.2) *
              F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, q.1) ∂(L_law.prod A_obs_law) =
            (∫⁻ a' : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0,
              E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, a') ∂A_obs_law) *
              (∫⁻ l : Fin r → ℝ≥0, F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, l) ∂L_law) := by
        have hmq : Measurable fun q : (Fin r → ℝ≥0) ×
            (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) ↦
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, q.2) *
              F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, q.1) :=
          ((measurable_const.indicator hE).comp (measurable_const.prodMk measurable_snd)).mul
            ((measurable_const.indicator hF).comp (measurable_const.prodMk measurable_fst))
        rw [lintegral_prod _ hmq.aemeasurable]
        have hma : Measurable fun a' : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0 ↦
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, a') :=
          (measurable_const.indicator hE).comp (measurable_const.prodMk measurable_id)
        have hml : Measurable fun l : Fin r → ℝ≥0 ↦
            F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, l) :=
          (measurable_const.indicator hF).comp (measurable_const.prodMk measurable_id)
        simp_rw [lintegral_mul_const _ hma]
        exact lintegral_const_mul _ hml
      simp_rw [hy]
      have hmy : Measurable fun y : Fin r → X ↦
          ∫⁻ a' : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0,
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, a') ∂A_obs_law :=
        (show Measurable fun p : (Fin r → X) ×
            (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) ↦
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p from
          measurable_const.indicator hE).lintegral_prod_right'
      rw [lintegral_mul_const _ hmy,
        ← lintegral_prod _ (measurable_const.indicator hE).aemeasurable,
        lintegral_indicator hE, setLIntegral_one]
    simp_rw [hinner_b]
    have hmb : Measurable fun b : Measure X ↦
        ∫⁻ l : Fin r → ℝ≥0, F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, l) ∂L_law :=
      (show Measurable fun p : Measure X × (Fin r → ℝ≥0) ↦
          F.indicator (fun _ ↦ (1 : ℝ≥0∞)) p from
        measurable_const.indicator hF).lintegral_prod_right'
    rw [lintegral_const_mul _ hmb, ← lintegral_prod _ (measurable_const.indicator hF).aemeasurable,
      lintegral_indicator hF, setLIntegral_one]
  -- Now combine `hbase_step` with `htail_eq` via `Measure.ext_prod`:
  have hmid : (((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_base) ⊗ₘ
      groupCRMDecompositionKernel ν G M).map
        (fun q : Ω₁ × Ω₂ ↦ ((obsProj q.1, latProj q.1), tailProj q.2)) =
      ((c_r * c_xl) • ((Y_law.prod A_obs_law).prod (B_law.prod L_law))) ⊗ₘ K_fin := by
    have hm12 : Measurable fun q : Ω₁ × Ω₂ ↦ ((obsProj q.1, latProj q.1), tailProj q.2) :=
      ((hm_obs.prodMk hm_lat).comp measurable_fst).prodMk (hm_tail.comp measurable_snd)
    refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    rw [Measure.map_apply hm12 (hE.prod hF),
      Measure.compProd_apply (hm12 (hE.prod hF)), Measure.compProd_apply_prod hE hF]
    have hpt (ω : Ω₁) : groupCRMDecompositionKernel ν G M ω
        (Prod.mk ω ⁻¹' ((fun q : Ω₁ × Ω₂ ↦ ((obsProj q.1, latProj q.1), tailProj q.2)) ⁻¹'
          (E ×ˢ F))) =
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (obsProj ω, latProj ω) *
          K_fin (obsProj ω, latProj ω) F := by
      by_cases hω : (obsProj ω, latProj ω) ∈ E
      · rw [Set.indicator_of_mem hω, one_mul, ← htail_eq ω, Measure.map_apply hm_tail hF]
        congr 1; ext η; simp [hω]
      · rw [Set.indicator_of_notMem hω, zero_mul]
        have hem : Prod.mk ω ⁻¹' ((fun q : Ω₁ × Ω₂ ↦ ((obsProj q.1, latProj q.1),
            tailProj q.2)) ⁻¹' (E ×ˢ F)) = ∅ := by ext η; simp [hω]
        rw [hem, measure_empty]
    simp_rw [hpt]
    change ∫⁻ ω, (fun p : Obs × BaseLat ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p * K_fin p F)
        (obsProj ω, latProj ω) ∂((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_base) = _
    rw [← lintegral_map (μ := (coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_base)
        (f := fun p : Obs × BaseLat ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p * K_fin p F)
        ((measurable_const.indicator hE).mul (Kernel.measurable_coe K_fin hF))
        (hm_obs.prodMk hm_lat), hbase_step, ← lintegral_indicator hE]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ E <;> simp [hp]
  have hm_map_r : Measurable fun r : (Obs × BaseLat) × TailFin ↦
      (r.1.1, outFn r.1.1 r.1.2 r.2) :=
    hm_pair.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hm_step_all : Measurable fun q : Ω₁ × Ω₂ ↦
      ((obsProj q.1, latProj q.1), tailProj q.2) :=
    ((hm_obs.comp measurable_fst).prodMk (hm_lat.comp measurable_fst)).prodMk
      (hm_tail.comp measurable_snd)
  rw [coupledHierarchicalLaw_def, hm_slice, restrict_compProd_fst _ _ hm_Sbase,
    Measure.map_congr hae,
    show (fun q : Ω₁ × Ω₂ ↦ (obsProj q.1, outFn (obsProj q.1) (latProj q.1) (tailProj q.2))) =
      (fun r : (Obs × BaseLat) × TailFin ↦ (r.1.1, outFn r.1.1 r.1.2 r.2)) ∘
        (fun q : Ω₁ × Ω₂ ↦ ((obsProj q.1, latProj q.1), tailProj q.2)) from rfl,
    ← Measure.map_map hm_map_r hm_step_all,
    hmid, Measure.compProd_smul_left, Measure.map_smul _ hm_map_r.aemeasurable,
    Measure.compProd_smul_left]
  congr 1
  -- Identify `((Y_law.prod A_obs_law).prod (B_law.prod L_law)) ⊗ₘ K_fin` pushforward with
  -- `(Y_law.prod A_obs_law) ⊗ₘ posteriorGroupBaseCRMKernel`:
  let _ : IsProbabilityMeasure
      ((((Y_law.prod A_obs_law).prod (B_law.prod L_law)) ⊗ₘ K_fin).map
        fun r : (Obs × BaseLat) × TailFin ↦ (r.1.1, outFn r.1.1 r.1.2 r.2)) :=
    (Measure.isProbabilityMeasure_map_iff hm_map_r.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  rw [Measure.map_apply hm_map_r (hE.prod hF), Measure.compProd_apply (hm_map_r (hE.prod hF)),
    Measure.compProd_apply_prod hE hF]
  have hL_split : ∫⁻ p : Obs × BaseLat, (K_fin p) (Prod.mk p ⁻¹'
        ((fun r : (Obs × BaseLat) × TailFin ↦ (r.1.1, outFn r.1.1 r.1.2 r.2)) ⁻¹' (E ×ˢ F)))
        ∂((Y_law.prod A_obs_law).prod (B_law.prod L_law)) =
      ∫⁻ o : Obs, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) o *
        ∫⁻ bl : BaseLat, ∫⁻ tf : TailFin,
          F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (outFn o bl tf) ∂K_fin (o, bl) ∂(B_law.prod L_law)
        ∂(Y_law.prod A_obs_law) := by
    have hm_in : Measurable fun p : Obs × BaseLat ↦ (K_fin p) (Prod.mk p ⁻¹'
        ((fun r : (Obs × BaseLat) × TailFin ↦ (r.1.1, outFn r.1.1 r.1.2 r.2)) ⁻¹' (E ×ˢ F))) :=
      Kernel.measurable_kernel_prodMk_left (hm_map_r (hE.prod hF))
    rw [lintegral_prod _ hm_in.aemeasurable]
    refine lintegral_congr fun o ↦ ?_
    by_cases ho : o ∈ E
    · rw [Set.indicator_of_mem ho, one_mul]
      refine lintegral_congr fun bl ↦ ?_
      have hpre : Prod.mk (o, bl) ⁻¹'
          ((fun r : (Obs × BaseLat) × TailFin ↦ (r.1.1, outFn r.1.1 r.1.2 r.2)) ⁻¹' (E ×ˢ F)) =
          (fun tf : TailFin ↦ outFn o bl tf) ⁻¹' F := by ext tf; simp [ho]
      have hm_tf : Measurable fun tf : TailFin ↦ outFn o bl tf :=
        hm_out.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [hpre, ← setLIntegral_one (μ := K_fin (o, bl)) ((fun tf : TailFin ↦ outFn o bl tf) ⁻¹' F),
        ← lintegral_indicator (hm_tf hF)]
      refine lintegral_congr fun tf ↦ ?_
      by_cases htf : outFn o bl tf ∈ F <;> simp [htf]
    · rw [Set.indicator_of_notMem ho, zero_mul]
      have hzero (bl : BaseLat) : (K_fin (o, bl)) (Prod.mk (o, bl) ⁻¹'
          ((fun r : (Obs × BaseLat) × TailFin ↦ (r.1.1, outFn r.1.1 r.1.2 r.2)) ⁻¹'
            (E ×ˢ F))) = 0 := by
        have hpre : Prod.mk (o, bl) ⁻¹'
            ((fun r : (Obs × BaseLat) × TailFin ↦ (r.1.1, outFn r.1.1 r.1.2 r.2)) ⁻¹'
              (E ×ˢ F)) = ∅ := by ext tf; simp [ho]
        rw [hpre, measure_empty]
      simp_rw [hzero, lintegral_zero]
  rw [hL_split, ← lintegral_indicator hE]
  refine lintegral_congr fun o ↦ ?_
  by_cases ho : o ∈ E
  · rw [Set.indicator_of_mem ho, one_mul, Set.indicator_of_mem ho]
    rw [posteriorGroupBaseCRMKernel_apply, posteriorGroupBaseCRMLaw_def]
    let P_Bmu : Measure (Measure X × (Fin J → Measure X)) := B_law ⊗ₘ K_mu
    let P_Ls : Measure ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)) := L_law ⊗ₘ K_s
    let P_S : Measure (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0) := K_S o.2
    let rearrLat : ((Measure X × (Fin J → Measure X)) ×
        ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0))) ×
        (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0) → BaseLat × TailFin :=
      fun w ↦ ((w.1.1.1, w.1.2.1), (w.1.1.2, (w.1.2.2, w.2)))
    have hm_rearrLat : Measurable rearrLat := by fun_prop
    have hm_out_o : Measurable fun q : BaseLat × TailFin ↦ outFn o q.1 q.2 :=
      hm_out.comp (measurable_const.prodMk measurable_id)
    have hlat_law : (B_law.prod L_law) ⊗ₘ K_fin.comap (Prod.mk o) measurable_prodMk_left =
        ((P_Bmu.prod P_Ls).prod P_S).map rearrLat := by
      let _ : IsProbabilityMeasure (((P_Bmu.prod P_Ls).prod P_S).map rearrLat) :=
        (Measure.isProbabilityMeasure_map_iff hm_rearrLat.aemeasurable).mpr inferInstance
      refine Measure.ext_prod fun {A C} hA hC ↦ ?_
      rw [Measure.compProd_apply_prod hA hC, Measure.map_apply hm_rearrLat (hA.prod hC)]
      have hm_C : Measurable fun w : ((Measure X × (Fin J → Measure X)) ×
          ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0))) ×
          (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0) ↦
          (rearrLat ⁻¹' (A ×ˢ C)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w :=
        measurable_const.indicator (hm_rearrLat (hA.prod hC))
      have hm_pre_AC : MeasurableSet (rearrLat ⁻¹' (A ×ˢ C)) := hm_rearrLat (hA.prod hC)
      rw [← setLIntegral_one (μ := (P_Bmu.prod P_Ls).prod P_S) (rearrLat ⁻¹' (A ×ˢ C)),
        ← lintegral_indicator hm_pre_AC,
        lintegral_prod _ hm_C.aemeasurable]
      have hw1 (x : (Measure X × (Fin J → Measure X)) ×
          ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0))) :
          ∫⁻ s : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → ℝ≥0,
            (rearrLat ⁻¹' (A ×ˢ C)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, s) ∂P_S =
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1.1, x.2.1) *
            P_S {s | (x.1.2, (x.2.2, s)) ∈ C} := by
        by_cases hxA : (x.1.1, x.2.1) ∈ A
        · have hm_sec : MeasurableSet {s | (x.1.2, (x.2.2, s)) ∈ C} :=
            measurable_prodMk_left (x := x.2.2) (measurable_prodMk_left (x := x.1.2) hC)
          rw [Set.indicator_of_mem hxA, one_mul,
            ← setLIntegral_one (μ := P_S) {s | (x.1.2, (x.2.2, s)) ∈ C},
            ← lintegral_indicator hm_sec]
          refine lintegral_congr fun s ↦ ?_
          by_cases hsC : (x.1.2, (x.2.2, s)) ∈ C
          · simp [rearrLat, hxA, hsC]
          · simp [rearrLat, hxA, hsC]
        · rw [Set.indicator_of_notMem hxA, zero_mul]
          simp [rearrLat, hxA]
      simp_rw [hw1]
      have hm_w1 : Measurable fun x : (Measure X × (Fin J → Measure X)) ×
          ((Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0)) ↦
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1.1, x.2.1) *
            P_S {s | (x.1.2, (x.2.2, s)) ∈ C} :=
        ((measurable_const.indicator hA).comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
          (measurable_prod_tail_coe P_S hC (Prod.snd ∘ Prod.fst) (Prod.snd ∘ Prod.snd)
            (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))
      rw [lintegral_prod _ hm_w1.aemeasurable]
      have hBmu (bm : Measure X × (Fin J → Measure X)) :
          ∫⁻ ls : (Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0),
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (bm.1, ls.1) *
              P_S {s | (bm.2, (ls.2, s)) ∈ C} ∂P_Ls =
          ∫⁻ l : Fin r → ℝ≥0, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (bm.1, l) *
            ∫⁻ st : Fin J → Fin r → Measure ℝ≥0,
              P_S {s | (bm.2, (st, s)) ∈ C} ∂K_s l ∂L_law := by
        have hmls : Measurable fun ls : (Fin r → ℝ≥0) × (Fin J → Fin r → Measure ℝ≥0) ↦
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (bm.1, ls.1) *
              P_S {s | (bm.2, (ls.2, s)) ∈ C} :=
          hm_w1.comp (measurable_const.prodMk measurable_id)
        rw [Measure.lintegral_compProd hmls]
        refine lintegral_congr fun l ↦ ?_
        dsimp only
        exact lintegral_const_mul _
          (measurable_prod_tail_coe P_S hC (fun _ ↦ bm.2) id measurable_const measurable_id)
      simp_rw [hBmu]
      have hm_bm_int : Measurable fun p : (Measure X × (Fin J → Measure X)) × (Fin r → ℝ≥0) ↦
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1.1, p.2) *
            ∫⁻ st : Fin J → Fin r → Measure ℝ≥0, P_S {s | (p.1.2, (st, s)) ∈ C} ∂K_s p.2 := by
        refine ((measurable_const.indicator hA).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul ?_
        exact (measurable_prod_tail_coe P_S hC
          (fun q : ((Measure X × (Fin J → Measure X)) × (Fin r → ℝ≥0)) ×
            (Fin J → Fin r → Measure ℝ≥0) ↦ q.1.1.2)
          Prod.snd
          (measurable_snd.comp (measurable_fst.comp measurable_fst))
          measurable_snd).lintegral_kernel_prod_right' (κ := K_s.comap Prod.snd measurable_snd)
      rw [Measure.lintegral_compProd hm_bm_int.lintegral_prod_right']
      have h_b (b : Measure X) :
          ∫⁻ mu : Fin J → Measure X, ∫⁻ l : Fin r → ℝ≥0,
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, l) *
                ∫⁻ st : Fin J → Fin r → Measure ℝ≥0,
                  P_S {s | (mu, (st, s)) ∈ C} ∂K_s l ∂L_law ∂K_mu b =
            ∫⁻ l : Fin r → ℝ≥0, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, l) *
              (K_fin (o, (b, l))) C ∂L_law := by
        have hm_mul : Measurable fun p : (Fin J → Measure X) × (Fin r → ℝ≥0) ↦
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, p.2) *
              ∫⁻ st : Fin J → Fin r → Measure ℝ≥0,
                P_S {s | (p.1, (st, s)) ∈ C} ∂K_s p.2 := by
          refine ((measurable_const.indicator hA).comp (measurable_const.prodMk measurable_snd)).mul
            ?_
          exact (measurable_prod_tail_coe P_S hC
            (fun q : ((Fin J → Measure X) × (Fin r → ℝ≥0)) × (Fin J → Fin r → Measure ℝ≥0) ↦
              q.1.1)
            Prod.snd
            (measurable_fst.comp measurable_fst) measurable_snd).lintegral_kernel_prod_right'
            (κ := K_s.comap Prod.snd measurable_snd)
        rw [lintegral_lintegral_swap hm_mul.aemeasurable]
        refine lintegral_congr fun l ↦ ?_
        have hmk2 : Measurable fun mu : Fin J → Measure X ↦
            ∫⁻ st : Fin J → Fin r → Measure ℝ≥0, P_S {s | (mu, (st, s)) ∈ C} ∂K_s l :=
          (measurable_prod_tail_coe P_S hC Prod.fst Prod.snd measurable_fst
            measurable_snd).lintegral_prod_right'
        rw [lintegral_const_mul _ hmk2]; congr 1
        dsimp only [K_fin]
        rw [Kernel.prod_apply, Kernel.comap_apply, Measure.prod_apply hC]
        refine lintegral_congr fun mu ↦ ?_
        rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
          Measure.prod_apply (measurable_prodMk_left hC)]
        rfl
      simp_rw [h_b]
      rw [show (∫⁻ b : Measure X, ∫⁻ l : Fin r → ℝ≥0,
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, l) * (K_fin (o, (b, l))) C ∂L_law ∂B_law) =
          ∫⁻ bl : BaseLat,
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) bl * (K_fin (o, bl)) C ∂(B_law.prod L_law) from
          (lintegral_prod _ (((measurable_const.indicator hA).mul
            ((Kernel.measurable_coe K_fin hC).comp
              (measurable_const.prodMk measurable_id))).aemeasurable)).symm,
        ← lintegral_indicator hA]
      exact lintegral_congr fun bl ↦ by
        by_cases hbl : bl ∈ A <;> simp [hbl, Kernel.comap_apply]
    have hP_S : P_S = Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦
        Measure.pi fun l : Fin (n j k) ↦
          groupJumpPosteriorKernel (ν j) (G j) (M j) (o.2 j k l) := by
      dsimp only [P_S, K_S]; simp [piMarkovKernel_apply]
    have hmapF : (((B_law.prod L_law) ⊗ₘ K_fin.comap (Prod.mk o) measurable_prodMk_left).map
        fun q : BaseLat × TailFin ↦ outFn o q.1 q.2) F =
        ((P_Bmu.prod P_Ls).prod P_S).map (fun q ↦ outFn o (rearrLat q).1 (rearrLat q).2) F := by
      rw [hlat_law, Measure.map_map hm_out_o hm_rearrLat]; rfl
    rw [Measure.map_apply hm_out_o hF, Measure.compProd_apply (hm_out_o hF), hP_S] at hmapF
    have hL_eq : ∫⁻ bl : BaseLat, ∫⁻ tf : TailFin,
          F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (outFn o bl tf) ∂K_fin (o, bl) ∂(B_law.prod L_law) =
        ((P_Bmu.prod P_Ls).prod (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦
          Measure.pi fun l : Fin (n j k) ↦
            groupJumpPosteriorKernel (ν j) (G j) (M j) (o.2 j k l))).map
          (fun q ↦ outFn o (rearrLat q).1 (rearrLat q).2) F := by
      refine Eq.trans ?_ hmapF
      refine lintegral_congr fun bl ↦ ?_
      rw [Kernel.comap_apply,
        ← setLIntegral_one (μ := K_fin (o, bl))
          (Prod.mk bl ⁻¹' ((fun q : BaseLat × TailFin ↦ outFn o q.1 q.2) ⁻¹' F)),
        ← lintegral_indicator (measurable_prodMk_left (hm_out_o hF))]
      refine lintegral_congr fun tf ↦ ?_
      by_cases htf : outFn o bl tf ∈ F <;> simp [htf]
    convert hL_eq
  · simp [ho]

/-- **Hierarchical Bayes slice disintegration for group CRMs** (Proposition 3.4,
``, ``): marginalizing `coupledBaseCRM` out of
`coupledHierarchicalLaw_slice_eq_compProd` disintegrates `(Ỹ, Â_{≤ n}, coupledGroupCRM)` through
`posteriorGroupCRMKernel G₀ τ₀ ν G M n`. -/
theorem coupledHierarchicalLaw_slice_snd_eq_compProd {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (n : Fin J → Fin r → ℕ) (hn : ∀ k, 0 < ∑ j, n j k)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ≥0 := ∑ j, ψ j
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
    ∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
    (((coupledHierarchicalLaw G₀ τ₀ ν G M).restrict
        {q | q.1.2.1 = r ∧ ∀ k : Fin r, (q.1.2.2.2.1 k).1 = fun j ↦ n j k}).map
        (fun q ↦ (((fun k : Fin r ↦ q.1.2.2.1 k),
            (fun j (k : Fin r) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))),
          coupledGroupCRM q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1)
            q.2.1 q.2.2.1 q.2.2.2))) =
      ((poissonMeasure rate {r} * ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
        ((Measure.pi fun _ : Fin r ↦ G0_bar).prod
          (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
            jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
        posteriorGroupCRMKernel G₀ τ₀ ν G M n := by
  intro ψ κ G0_bar rate hprob_L
  have hm_f : Measurable fun q : (Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) ×
      ((Fin J → Measure X) × ((Fin J → ℕ → Measure ℝ≥0) × (Fin J → ℕ × ℕ → ℝ≥0))) ↦
      (((fun k : Fin r ↦ q.1.2.2.1 k),
          (fun j (k : Fin r) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))),
        (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
         coupledGroupCRM q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1)
           q.2.1 q.2.2.1 q.2.2.2)) :=
    (by fun_prop : Measurable fun q ↦ ((fun k : Fin r ↦ q.1.2.2.1 k),
      (fun j (k : Fin r) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val)))).prodMk
      ((measurable_coupledFull_map.comp measurable_id).fst.prodMk measurable_coupledGroupCRM)
  have hmap := congrArg (Measure.map (Prod.map id Prod.snd))
    (coupledHierarchicalLaw_slice_eq_compProd G₀ hG₀ τ₀ ν G M hψ n hn hmtp0 hmtptop)
  rw [Measure.map_map (measurable_id.prodMap measurable_snd) hm_f] at hmap
  refine hmap.trans ?_
  ext S hS
  rw [Measure.map_apply (measurable_id.prodMap measurable_snd) hS,
    Measure.compProd_apply ((measurable_id.prodMap measurable_snd) hS),
    Measure.compProd_apply hS]
  refine lintegral_congr fun p ↦ ?_
  rw [posteriorGroupCRMKernel_apply, posteriorGroupCRMLaw_def, Measure.snd,
    Measure.map_apply measurable_snd (measurable_prodMk_left hS),
    posteriorGroupBaseCRMKernel_apply]
  congr 1

end Papers.arxiv_2103_11407
