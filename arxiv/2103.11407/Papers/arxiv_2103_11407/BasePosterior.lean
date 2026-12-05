module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.MarginalECPF

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Coupled Subcluster Posterior Representation of the Base CRM

Formalizes the coupled subcluster Bayes representation of the joint `(B₀, Z)` law, the Giry
kernel `posteriorBaseCRMKernel`, the conditional slice disintegration yielding the posterior
representation of `B₀` given `(Ỹ, Â, X = n)`, and the sufficient-statistic Poisson-sharing sum
identity under standard Lean axioms.

## Main declarations

- Coupled subcluster laws and maps: `coupledMarkArrayLaw`, `coupledSubclusterLaw`,
  `coupledBaseCRM`, `coupledIBP`, `posteriorBaseCRMKernel`.
- Posterior base CRM and Poisson sharing identities:
  `hibpJointLaw_eq_coupled_posterior_subclusters`,
  `coupledSubclusterLaw_slice_eq_compProd_posteriorBaseCRM`, `map_sum_poissonSharingLaw_eq_mtp`.

## Source correspondence

Formalizes Section 3.3 Proposition 3.3 (``, Equations ``
and ``) of `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`) under standard
Lean axioms.

## Formalization notes

Proposition 3.3 (``) requires conditioning on the uncollapsed subcluster
counts `N_{j,k} = n_{j,k}` rather than solely on the collapsed random measures `Z_j^{(i)}` when
marks can exceed `1`; see `MarkSpecializations` for the Gamma--Poisson counterexample.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure
/-! ### Coupled Subcluster Posterior Representation of the Base CRM -/

private lemma measurable_smul_dirac {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {c : Ω → ℝ≥0∞} {y : Ω → X} (hc : Measurable c) (hy : Measurable y) :
    Measurable fun ω ↦ c ω • Measure.dirac (y ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hy))

private lemma lintegral_finset_sum_measure {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (ν : ι → Measure X) {f : X → ℝ≥0∞} :
    ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma lintegral_pow_poissonMeasure (r : ℝ≥0) {q : ℝ≥0∞} (hq : q ≤ 1) :
    ∫⁻ k : ℕ, q ^ k ∂poissonMeasure r =
      (ENNReal.expNeg ((r : ℝ≥0∞) * (1 - q)) : ℝ≥0∞) := by
  set z : ℝ := q.toReal
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  have hz1 : z ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq)
  have hq_eq : q = ENNReal.ofReal z :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hq)).symm
  simp_rw [show ∀ k : ℕ, q ^ k = ENNReal.ofReal (z ^ k) from fun k ↦ by
    rw [hq_eq, ENNReal.ofReal_pow hz0]]
  rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun k ↦ pow_nonneg hz0 k) r
    (TauCeti.Probability.hasSum_pow_poissonMeasure r z)]
  have hexp : (r : ℝ≥0∞) * (1 - q) = (((r : ℝ) * (1 - z)).toNNReal : ℝ≥0∞) := by
    rw [hq_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hz0, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]; rfl
  rw [hexp, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal,
    Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg r) (sub_nonneg.mpr hz1))]
  congr 2; ring

private lemma lintegral_finset_prod_infinitePi {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset ι) {g : ∀ i, α i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ z, (∏ i ∈ s, g i (z i)) ∂Measure.infinitePi ν = ∏ i ∈ s, ∫⁻ y, g i y ∂ν i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hg)
    fun i ↦ (hg i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_eval_infinitePi ν i).lintegral_comp (hg i)

private lemma measure_prod_hibp_eq_of_joint_laplaceFunctional_eq {X : Type*} [MeasurableSpace X]
    {J : ℕ} {M : Fin J → ℕ}
    {P Q : Measure (Measure X × (∀ j : Fin J, Fin (M j) → Measure X))} [IsFiniteMeasure P]
    (h : ∀ (f₀ : X → ℝ≥0∞) (f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞),
      Measurable f₀ → (∀ j i, Measurable (f j i)) →
      ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2 j i) : ℝ≥0∞) ∂P =
        ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2 j i) : ℝ≥0∞) ∂Q) :
    P = Q := by
  let toOpt : Measure X × (∀ j, Fin (M j) → Measure X) →
      Option (Σ j : Fin J, Fin (M j)) → Measure X :=
    fun p o ↦ match o with | none => p.1 | some s => p.2 s.1 s.2
  let fromOpt : (Option (Σ j : Fin J, Fin (M j)) → Measure X) →
      Measure X × (∀ j, Fin (M j) → Measure X) :=
    fun W ↦ (W none, fun j i ↦ W (some ⟨j, i⟩))
  have hto : Measurable toOpt := measurable_pi_iff.mpr fun o ↦ by
    cases o with
    | none => exact measurable_fst
    | some s => exact (measurable_pi_apply s.2).comp ((measurable_pi_apply s.1).comp measurable_snd)
  have hfrom : Measurable fromOpt := by fun_prop
  have hinv : fromOpt ∘ toOpt = id := rfl
  let e := Fintype.equivFin (Option (Σ j : Fin J, Fin (M j)))
  have hmap : P.map toOpt = Q.map toOpt := by
    let toF (W : Option (Σ j : Fin J, Fin (M j)) → Measure X) k := W (e.symm k)
    let fromF (U : Fin (Fintype.card _) → Measure X) o := U (e o)
    have htF : Measurable toF := by fun_prop
    have hfF : Measurable fromF := by fun_prop
    have hlF : fromF ∘ toF = id := by funext W o; dsimp [fromF, toF]; rw [e.symm_apply_apply]
    have hF : (P.map toOpt).map toF = (Q.map toOpt).map toF :=
      map_pi_eq_of_joint_laplaceFunctional_eq htF.aemeasurable htF.aemeasurable fun g hg ↦ by
        have hsum (p : Measure X × (∀ j, Fin (M j) → Measure X)) :
            (∑ k, ∫⁻ x, g k x ∂toOpt p (e.symm k)) =
              ∫⁻ x, g (e none) x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, g (e (some ⟨j, i⟩)) x ∂p.2 j i := by
          rw [← Equiv.sum_comp e fun k ↦ ∫⁻ x, g k x ∂toOpt p (e.symm k), Fintype.sum_option,
            Fintype.sum_sigma]
          simp only [Equiv.symm_apply_apply]; rfl
        rw [lintegral_map (by fun_prop) hto, lintegral_map (by fun_prop) hto]
        simpa only [toF, Function.comp_apply, hsum] using
          h (g (e none)) (fun j i ↦ g (e (some ⟨j, i⟩))) (hg _) (fun j i ↦ hg _)
    rw [← Measure.map_id (μ := P.map toOpt), ← Measure.map_id (μ := Q.map toOpt), ← hlF,
      ← Measure.map_map hfF htF, ← Measure.map_map hfF htF, hF]
  rw [← Measure.map_id (μ := P), ← Measure.map_id (μ := Q), ← hinv,
    ← Measure.map_map hfrom hto, ← Measure.map_map hfrom hto, hmap]

/-- Product law across groups `j : Fin J` and indices `(k, l) : ℕ × ℕ` of independent active
subcluster mark vectors drawn from `jointTruncMarkMeasure (ν j) (G j) (M j)`. -/
def coupledMarkArrayLaw {J : ℕ} (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    Measure (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0) :=
  Measure.pi fun j : Fin J ↦
    Measure.infinitePi fun _ : ℕ × ℕ ↦ jointTruncMarkMeasure (ν j) (G j) (M j)

/-- Defining equation for `coupledMarkArrayLaw`. -/
theorem coupledMarkArrayLaw_def {J : ℕ} (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    coupledMarkArrayLaw ν G M = Measure.pi fun j : Fin J ↦
      Measure.infinitePi fun _ : ℕ × ℕ ↦ jointTruncMarkMeasure (ν j) (G j) (M j) := (rfl)

/-- Coupled subcluster probability law drawing `(B̃_{0,J}, ξ, Ỹ, (X, L̃), Â)` independently from
the tilted base CRM, Poisson cluster count, normalized base atoms, normalized active
`(count-vector, base-jump)` law, and zero-truncated subcluster mark array. -/
def coupledSubclusterLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) :
    Measure (Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) :=
  let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
  let κ : ℝ≥0 := ∑ j, ψ j
  (crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod
    ((poissonMeasure (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal).prod
      ((Measure.infinitePi fun _ : ℕ ↦ (G₀ Set.univ)⁻¹ • G₀).prod
        ((Measure.infinitePi fun _ : ℕ ↦ (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ).prod
          (coupledMarkArrayLaw ν G M))))

/-- Defining equation for `coupledSubclusterLaw`. -/
theorem coupledSubclusterLaw_def {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) :
    coupledSubclusterLaw G₀ τ₀ ν G M =
      let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
      let κ : ℝ≥0 := ∑ j, ψ j
      (crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod
        ((poissonMeasure (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal).prod
          ((Measure.infinitePi fun _ : ℕ ↦ (G₀ Set.univ)⁻¹ • G₀).prod
            ((Measure.infinitePi fun _ : ℕ ↦
              (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ).prod
              (coupledMarkArrayLaw ν G M)))) := (rfl)

/-- Coupled base completely random measure `B̃_{0,J} + ∑ k ∈ range ξ, L̃_k δ_{Ỹ_k}`. -/
def coupledBaseCRM {X : Type*} [MeasurableSpace X]
    (B_tilde : Measure X) (ξ : ℕ) (Y_tilde : ℕ → X) (L_tilde : ℕ → ℝ≥0) : Measure X :=
  B_tilde + ∑ k ∈ Finset.range ξ, (L_tilde k : ℝ≥0∞) • Measure.dirac (Y_tilde k)

/-- Defining equation for `coupledBaseCRM`. -/
theorem coupledBaseCRM_def {X : Type*} [MeasurableSpace X]
    (B_tilde : Measure X) (ξ : ℕ) (Y_tilde : ℕ → X) (L_tilde : ℕ → ℝ≥0) :
    coupledBaseCRM B_tilde ξ Y_tilde L_tilde =
      B_tilde + ∑ k ∈ Finset.range ξ, (L_tilde k : ℝ≥0∞) • Measure.dirac (Y_tilde k) := (rfl)

/-- Coupled `J`-group customer IBP array
`j i ↦ ∑ k ∈ range ξ, (∑ l ∈ range (X_cnt k j), Â j (k, l) i) • δ_{Ỹ_k}`. -/
def coupledIBP {X : Type*} [MeasurableSpace X] {J : ℕ} {M : Fin J → ℕ}
    (ξ : ℕ) (Y_tilde : ℕ → X) (X_cnt : ℕ → Fin J → ℕ)
    (A_hat : ∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0) (j : Fin J) (i : Fin (M j)) : Measure X :=
  ∑ k ∈ Finset.range ξ,
    (∑ l ∈ Finset.range (X_cnt k j), (A_hat j (k, l) i : ℝ≥0∞)) • Measure.dirac (Y_tilde k)

/-- Defining equation for `coupledIBP`. -/
theorem coupledIBP_def {X : Type*} [MeasurableSpace X] {J : ℕ} {M : Fin J → ℕ}
    (ξ : ℕ) (Y_tilde : ℕ → X) (X_cnt : ℕ → Fin J → ℕ)
    (A_hat : ∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0) (j : Fin J) (i : Fin (M j)) :
    coupledIBP ξ Y_tilde X_cnt A_hat j i = ∑ k ∈ Finset.range ξ,
      (∑ l ∈ Finset.range (X_cnt k j), (A_hat j (k, l) i : ℝ≥0∞)) •
        Measure.dirac (Y_tilde k) := (rfl)

private lemma lintegral_jointTruncMarkMeasure_one_sub_expNeg {M : ℕ}
    (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) (u : Fin M → ℝ≥0∞) :
    (ibpRate ν G M) *
        (1 - ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)
          ∂jointTruncMarkMeasure ν G M) =
      ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s) ∂ν := by
  let _ : IsProbabilityMeasure (jointTruncMarkMeasure ν G M) :=
    isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  have hm : Measurable fun a : Fin M → ℝ≥0 ↦
      (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) := by fun_prop
  have hle (a : Fin M → ℝ≥0) : (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  have h1 : 1 - ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)
        ∂jointTruncMarkMeasure ν G M =
      ∫⁻ a, (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
        ∂jointTruncMarkMeasure ν G M := by
    rw [lintegral_sub hm (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle), lintegral_const, measure_univ,
      mul_one]
  rw [h1, jointTruncMarkMeasure_def, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop.ne, one_mul, activeMarkMeasure_def]
  have hcompl : ∫⁻ a in (activeMarkEvent M)ᶜ,
      (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)) ∂(ν.bind (piMarkKernel G M)) =
      0 := by
    rw [compl_activeMarkEvent_eq_singleton_zero]
    exact setLIntegral_eq_zero (measurableSet_singleton 0) fun a ha ↦ by
      simp [mem_singleton_iff.mp ha]
  have hunion := lintegral_add_compl
    (fun a ↦ 1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
    (measurableSet_activeMarkEvent M) (μ := ν.bind (piMarkKernel G M))
  change _ + ∫⁻ a in (activeMarkEvent M)ᶜ, _ ∂(ν.bind (piMarkKernel G M)) =
    ∫⁻ a, _ ∂(ν.bind (piMarkKernel G M)) at hunion
  rw [hcompl, add_zero] at hunion
  rw [hunion, Measure.lintegral_bind (piMarkKernel G M).measurable.aemeasurable
    (Measurable.aemeasurable (measurable_const.sub hm :
      Measurable fun a ↦ 1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)))]
  refine lintegral_congr fun s ↦ ?_
  rw [piMarkKernel_apply]
  change ∫⁻ a, (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
      ∂(Measure.pi fun _ : Fin M ↦ G s) = _
  rw [lintegral_sub hm (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle), lintegral_const, measure_univ,
    mul_one]
  congr 1; simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  exact lintegral_pi_prod_of_isProbabilityMeasure (fun _ : Fin M ↦ G s)
    fun i ↦ measurable_expNeg_mul_nnreal (u i)

private lemma lintegral_coupledMarkArrayLaw_expNeg {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ) (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (ξ : ℕ) (X_cnt : ℕ → Fin J → ℕ) (v : ∀ j : Fin J, ℕ → Fin (M j) → ℝ≥0∞) :
    ∫⁻ A_hat, (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range ξ, ∑ l ∈ Finset.range (X_cnt k j),
        ∑ i : Fin (M j), (A_hat j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞)
        ∂coupledMarkArrayLaw ν G M =
      ∏ k ∈ Finset.range ξ, ∏ j : Fin J,
        (∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * v j k i) : ℝ≥0∞)
          ∂jointTruncMarkMeasure (ν j) (G j) (M j)) ^ (X_cnt k j) := by
  let μ (j : Fin J) := jointTruncMarkMeasure (ν j) (G j) (M j)
  let _ (j : Fin J) : IsProbabilityMeasure (μ j) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let emb (k : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun l ↦ (k, l), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let S (j : Fin J) : Finset (ℕ × ℕ) :=
    (Finset.range ξ).biUnion fun k ↦ (Finset.range (X_cnt k j)).map (emb k)
  have hdisj (j : Fin J) : ∀ k₁ ∈ Finset.range ξ, ∀ k₂ ∈ Finset.range ξ, k₁ ≠ k₂ →
      Disjoint ((Finset.range (X_cnt k₁ j)).map (emb k₁))
        ((Finset.range (X_cnt k₂ j)).map (emb k₂)) := by
    intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases Finset.mem_map.mp hp₁ with ⟨l₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨l₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hS_sum (j : Fin J) (A_j : ℕ × ℕ → Fin (M j) → ℝ≥0) :
      ∑ k ∈ Finset.range ξ, ∑ l ∈ Finset.range (X_cnt k j),
          ∑ i : Fin (M j), (A_j (k, l) i : ℝ≥0∞) * v j k i =
        ∑ p ∈ S j, ∑ i : Fin (M j), (A_j p i : ℝ≥0∞) * v j p.1 i := by
    dsimp [S]; rw [Finset.sum_biUnion (hdisj j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_map]; rfl
  simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  rw [coupledMarkArrayLaw_def, lintegral_pi_prod_of_isProbabilityMeasure _
    (g := fun j (A_j : ℕ × ℕ → Fin (M j) → ℝ≥0) ↦
      ∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j),
        ∏ i, (ENNReal.expNeg ((A_j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞)) fun j ↦
    Finset.measurable_prod (Finset.range ξ) fun k _ ↦
      Finset.measurable_prod (Finset.range (X_cnt k j)) fun l _ ↦ by fun_prop]
  have hj (j : Fin J) :
      ∫⁻ A_j, (∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j),
          ∏ i, (ENNReal.expNeg ((A_j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞))
          ∂Measure.infinitePi (fun _ : ℕ × ℕ ↦ μ j) =
        ∏ k ∈ Finset.range ξ,
          (∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * v j k i) : ℝ≥0∞) ∂μ j) ^ (X_cnt k j) := by
    have hrew (A_j : ℕ × ℕ → Fin (M j) → ℝ≥0) :
        (∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j),
            ∏ i, (ENNReal.expNeg ((A_j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞)) =
          ∏ p ∈ S j, (ENNReal.expNeg (∑ i, (A_j p i : ℝ≥0∞) * v j p.1 i) : ℝ≥0∞) := by
      have h1 : (∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j),
          ∏ i, (ENNReal.expNeg ((A_j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞)) =
          (ENNReal.expNeg (∑ k ∈ Finset.range ξ, ∑ l ∈ Finset.range (X_cnt k j),
            ∑ i, (A_j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞) := by
        simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      rw [h1, hS_sum j A_j, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    simp_rw [hrew]
    rw [lintegral_finset_prod_infinitePi (fun _ : ℕ × ℕ ↦ μ j) (S j)
      (g := fun (p : ℕ × ℕ) (a : Fin (M j) → ℝ≥0) ↦
        (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * v j p.1 i) : ℝ≥0∞))
      fun p ↦ measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_coe_nnreal_ennreal.comp (measurable_pi_apply i)).mul_const _))]
    dsimp [S]; rw [Finset.prod_biUnion (hdisj j)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_map]
    have hc : ∀ l ∈ Finset.range (X_cnt k j),
        ∫⁻ y, (ENNReal.expNeg (∑ i, (y i : ℝ≥0∞) * v j (emb k l).1 i) : ℝ≥0∞) ∂μ j =
          ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * v j k i) : ℝ≥0∞) ∂μ j := fun _ _ ↦ rfl
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_range]
  rw [Finset.prod_congr rfl fun j _ ↦ hj j, Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [μ]; simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]

private lemma measurable_sum_range_fn {α : Type*} [MeasurableSpace α]
    (n : α → ℕ) (hn : Measurable n) (g : ℕ → α → ℝ≥0∞) (hg : ∀ l, Measurable (g l)) :
    Measurable fun a ↦ ∑ l ∈ Finset.range (n a), g l a :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × α ↦ ∑ l ∈ Finset.range p.1, g l p.2) fun m ↦
    Finset.measurable_sum (Finset.range m) fun l _ ↦ hg l).comp (hn.prodMk measurable_id)

private lemma measurable_coupledBase_and_ibp {X : Type*} [MeasurableSpace X] {J : ℕ}
    {M : Fin J → ℕ} :
    Measurable fun ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) ↦
      (coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2),
        coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2) := by
  let Ω₂ := (ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))
  let Ω₁ := ℕ × Ω₂
  have hmY (k : ℕ) : Measurable fun w : Ω₂ ↦ w.1 k := (measurable_pi_apply k).comp measurable_fst
  have hmL (k : ℕ) : Measurable fun w : Ω₂ ↦ ((w.2.1 k).2 : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (measurable_snd.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd)))
  have hmX (k : ℕ) (j : Fin J) : Measurable fun w : Ω₂ ↦ (w.2.1 k).1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd)))
  have hmA (j : Fin J) (k l : ℕ) (i : Fin (M j)) :
      Measurable fun w : Ω₂ ↦ (w.2.2 j (k, l) i : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply (k, l)).comp ((measurable_pi_apply j).comp
        (measurable_snd.comp measurable_snd))))
  have hm_base : Measurable fun p : Ω₁ ↦
      ∑ k ∈ Finset.range p.1, ((p.2.2.1 k).2 : ℝ≥0∞) • Measure.dirac (p.2.1 k) :=
    measurable_from_prod_countable_right fun r ↦ Finset.measurable_sum (Finset.range r) fun k _ ↦
      measurable_smul_dirac (hmL k) (hmY k)
  have hm_ibp : Measurable fun p : Ω₁ ↦
      coupledIBP p.1 p.2.1 (fun k ↦ (p.2.2.1 k).1) p.2.2.2 :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      measurable_from_prod_countable_right fun r ↦ Finset.measurable_sum (Finset.range r) fun k _ ↦
        measurable_smul_dirac (measurable_sum_range_fn _ (hmX k j)
          (fun l w ↦ (w.2.2 j (k, l) i : ℝ≥0∞)) fun l ↦ hmA j k l i) (hmY k)
  exact (measurable_fst.add (hm_base.comp measurable_snd)).prodMk (hm_ibp.comp measurable_snd)

private lemma laplace_hibpJointLaw_eq {X : Type*} [MeasurableSpace X] {J : ℕ}
    {M : Fin J → ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    {f₀ : X → ℝ≥0∞} (hf₀ : Measurable f₀) {f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞}
    (hf : ∀ j i, Measurable (f j i)) :
    ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2 j i) : ℝ≥0∞)
        ∂hibpJointLaw G₀ τ₀ ν G M =
      (ENNReal.expNeg (∫⁻ y, ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y +
        ∑ j : Fin J, ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞)
          ∂G j s) ∂ν j)) : ℝ≥0∞)) ∂τ₀ ∂G₀) : ℝ≥0∞) := by
  let Ψ (y : X) : ℝ≥0∞ := ∑ j : Fin J, ∫⁻ s,
    (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s) ∂ν j
  have hm_lap : Measurable fun p : Measure X × (∀ j : Fin J, Fin (M j) → Measure X) ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2 j i) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (((Measure.measurable_lintegral hf₀).comp measurable_fst).add
        (Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
          (Measure.measurable_lintegral (hf j i)).comp
            ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)))))
  have hΨ_inner (j : Fin J) : Measurable fun q : X × ℝ≥0 ↦
      (1 : ℝ≥0∞) - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i q.1) : ℝ≥0∞) ∂G j q.2 :=
    measurable_const.sub (Finset.measurable_prod Finset.univ fun i _ ↦
      (show Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
        (ENNReal.expNeg ((r.2 : ℝ≥0∞) * f j i r.1.1) : ℝ≥0∞) by
        fun_prop).lintegral_kernel_prod_right' (κ := (G j).comap Prod.snd measurable_snd))
  have hΨ_m : Measurable Ψ := Finset.measurable_sum Finset.univ fun j _ ↦
    (hΨ_inner j).lintegral_prod_right'
  rw [lintegral_hibpJointLaw G₀ τ₀ ν G M hm_lap]
  have hae : (fun B₀ ↦ ∫⁻ Z,
        (ENNReal.expNeg (∫⁻ x, f₀ x ∂B₀ + ∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞)
        ∂hibpGroupKernel ν G M B₀) =ᵐ[crmLaw τ₀ G₀]
      fun B₀ ↦ (ENNReal.expNeg (∫⁻ y, (f₀ y + Ψ y) ∂B₀) : ℝ≥0∞) := by
    filter_upwards [ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀] with B₀ hB₀
    let _ : IsFiniteMeasure B₀ := hB₀
    rw [hibpGroupKernel_apply_of_isFiniteMeasure]
    simp_rw [ENNReal.expNeg_add, ENNReal.coe_mul]
    have hm_Z : Measurable fun Z : ∀ j : Fin J, Fin (M j) → Measure X ↦
        (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) := by fun_prop
    rw [lintegral_const_mul _ hm_Z,
      show (fun Z : ∀ j : Fin J, Fin (M j) → Measure X ↦
        (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞)) =
        fun Z ↦ ∏ j : Fin J, (ENNReal.expNeg (∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) from
        funext fun _ ↦ by simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]]
    rw [lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ ibpLaw B₀ (ν j) (G j) (M j))
      (g := fun j (Zj : Fin (M j) → Measure X) ↦
        (ENNReal.expNeg (∑ i, ∫⁻ x, f j i x ∂Zj i) : ℝ≥0∞))
      fun j ↦ measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (Measure.measurable_lintegral (hf j i)).comp (measurable_pi_apply i)))]
    simp_rw [laplaceFunctional_ibpLaw B₀ _ _ _ (hf _), ← ENNReal.ofNNReal_finsetProd,
      ← ENNReal.expNeg_sum, ← ENNReal.coe_mul, ← ENNReal.expNeg_add]
    congr 2; rw [lintegral_add_left hf₀, ← lintegral_finsetSum Finset.univ fun j _ ↦
      (hΨ_inner j).lintegral_prod_right']
  rw [lintegral_congr_ae hae]
  have hL := laplaceFunctional_crmLaw τ₀ G₀ (f := fun y ↦ f₀ y + Ψ y) (hf₀.add hΨ_m)
  rw [Measure.laplaceFunctional_def] at hL; simpa only [id_eq] using hL

private lemma piPoissonKernel_singleton_zero' {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (lam : ℝ≥0) :
    piPoissonKernel w lam {0} =
      (ENNReal.expNeg (((∑ i, w i : ℝ≥0) : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [piPoissonKernel_apply, Measure.pi_singleton]; simp only [Pi.zero_apply]
  have hpt (i : ι) : poissonMeasure (w i * lam) {(0 : ℕ)} =
      (ENNReal.expNeg ((w i : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
    rw [poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul]
  simp_rw [hpt, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.sum_mul]
  push_cast; rfl

private lemma lintegral_activeBase_one_sub_expNeg {X : Type*} {J : ℕ}
    {M : Fin J → ℕ} (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞)
    (f₀ : X → ℝ≥0∞) (f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞) (y : X) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ≥0 := ∑ j, ψ j
    let u : Fin J → X → ℝ≥0∞ := fun j y ↦
      ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * f j i y) : ℝ≥0∞)
        ∂jointTruncMarkMeasure (ν j) (G j) (M j)
    let V : X → ℝ≥0∞ := fun y ↦ ∫⁻ p : (Fin J → ℕ) × ℝ≥0,
      (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f₀ y) : ℝ≥0∞) * (∏ j : Fin J, (u j y) ^ (p.1 j))
        ∂((mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ)
    ∫⁻ lam, (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀ y) : ℝ≥0∞)) ∂τ₀ +
      mtpTotalRate τ₀ κ * (1 - V y) =
      ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y +
        ∑ j : Fin J, ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞)
          ∂G j s) ∂ν j)) : ℝ≥0∞)) ∂τ₀ := by
  intro ψ κ u V
  let J_law := (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ
  let _ : IsProbabilityMeasure J_law :=
    isProbabilityMeasure_smul_activeBaseClusterJoint τ₀ ψ hmtp0 hmtptop
  have hu_le (j : Fin J) : u j y ≤ 1 := by
    let _ : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
      isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
    exact (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans
      (by simp)
  have hV_le : V y ≤ 1 := by
    have huniv : J_law Set.univ = 1 := measure_univ
    calc V y ≤ ∫⁻ _ : (Fin J → ℕ) × ℝ≥0, 1 ∂J_law :=
          lintegral_mono fun p ↦ mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
            (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu_le j))
      _ = 1 := by simp [huniv]
  let g (lam : ℝ≥0) (n : Fin J → ℕ) : ℝ≥0∞ :=
    1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀ y) : ℝ≥0∞) * ∏ j : Fin J, (u j y) ^ (n j)
  have hg_m : Measurable (Function.uncurry g) :=
    measurable_const.sub (((measurable_expNeg_mul_nnreal (f₀ y)).comp measurable_fst).mul
      (Finset.measurable_prod Finset.univ fun j _ ↦
        Measurable.pow measurable_const ((measurable_pi_apply j).comp measurable_snd)))
  have hslice0 (lam : ℝ≥0) :
      (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
          (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀ y) : ℝ≥0∞)) =
        ∫⁻ n in ({0} : Set (Fin J → ℕ)), g lam n ∂piPoissonKernel ψ lam := by
    rw [← lintegral_indicator .of_discrete, show ({0} : Set (Fin J → ℕ)).indicator (g lam) =
      ({0} : Set (Fin J → ℕ)).indicator (fun _ ↦ g lam 0) by
      ext n; by_cases hn : n = 0 <;> simp [hn],
      lintegral_indicator_const .of_discrete, piPoissonKernel_singleton_zero']
    dsimp [g, κ]; simp [mul_comm]
  have hV_diff : mtpTotalRate τ₀ κ * (1 - V y) =
      ∫⁻ lam, ∫⁻ n in ({0} : Set (Fin J → ℕ))ᶜ, g lam n ∂piPoissonKernel ψ lam ∂τ₀ := by
    have h1 : 1 - V y = ∫⁻ p, g p.2 p.1 ∂J_law := by
      rw [← show ∫⁻ p, g p.2 p.1 ∂J_law = 1 - V y by
        rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top hV_le)
          (ae_of_all _ fun p ↦ mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
            (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu_le j))),
          lintegral_const, measure_univ, mul_one]]
    rw [h1, show J_law = (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ from rfl,
      lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hmtp0 hmtptop.ne, one_mul, activeBaseClusterJoint_def,
      show (fun p : (Fin J → ℕ) × ℝ≥0 ↦ g p.2 p.1) = Function.uncurry g ∘ Prod.swap from rfl,
      lintegral_map (hg_m.comp measurable_swap) measurable_swap,
      show (fun a : ℝ≥0 × (Fin J → ℕ) ↦ (Function.uncurry g ∘ Prod.swap) a.swap) =
        Function.uncurry g from rfl,
      ← lintegral_indicator (MeasurableSet.univ.prod .of_discrete),
      Measure.lintegral_compProd (hg_m.indicator (MeasurableSet.univ.prod .of_discrete))]
    refine lintegral_congr fun lam ↦ ?_; rw [← lintegral_indicator .of_discrete]
    refine lintegral_congr fun n ↦ ?_
    have hpos_iff : (0 < ∑ j, n j) ↔ n ≠ 0 := by
      simp only [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ,
        forall_true_left, funext_iff, Pi.zero_apply, not_forall]
    by_cases hn : n = 0 <;> simp [hn, hpos_iff, Function.uncurry]
  have hm_0 : Measurable fun lam : ℝ≥0 ↦
      (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀ y) : ℝ≥0∞)) := by fun_prop
  rw [hV_diff]; simp_rw [hslice0]; rw [← lintegral_add_left (by simp_rw [← hslice0]; exact hm_0)]
  refine lintegral_congr fun lam ↦ ?_
  rw [lintegral_add_compl (g lam) .of_discrete]
  have hprod_le (n : Fin J → ℕ) :
      (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀ y) : ℝ≥0∞) * ∏ j : Fin J, (u j y) ^ (n j) ≤ 1 :=
    mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu_le j))
  rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hprod_le).trans (by simp))) (ae_of_all _ hprod_le),
    lintegral_const, measure_univ, mul_one, lintegral_const_mul _ .of_discrete,
    piPoissonKernel_apply,
    lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ poissonMeasure (ψ j * lam))
      (g := fun j m ↦ (u j y) ^ m) fun _ ↦ .of_discrete]
  simp_rw [lintegral_pow_poissonMeasure _ (hu_le _), ← ENNReal.ofNNReal_finsetProd,
    ← ENNReal.expNeg_sum, ENNReal.coe_mul, mul_comm _ (lam : ℝ≥0∞), mul_assoc (lam : ℝ≥0∞),
    ← Finset.mul_sum]
  have hΨ_eq : (∑ j : Fin J, (ψ j : ℝ≥0∞) * (1 - u j y)) =
      ∑ j : Fin J, ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞)
        ∂G j s) ∂ν j :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [ψ, u]; rw [ENNReal.coe_toNNReal (hψ j).2.ne]
      exact lintegral_jointTruncMarkMeasure_one_sub_expNeg (ν j) (G j) (hψ j).1 (hψ j).2 _
  rw [hΨ_eq, ← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← mul_add]

private lemma measurable_coupledBase_expNeg {X : Type*} [MeasurableSpace X] {J : ℕ}
    {M : Fin J → ℕ} {f₀ : X → ℝ≥0∞} (hf₀ : Measurable f₀)
    {f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞} (hf : ∀ j i, Measurable (f j i)) :
    Measurable fun q : ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))) ↦
      (∏ k ∈ Finset.range q.1,
          (ENNReal.expNeg (((q.2.2.1 k).2 : ℝ≥0∞) * f₀ (q.2.1 k)) : ℝ≥0∞)) *
        (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range q.1,
          ∑ l ∈ Finset.range ((q.2.2.1 k).1 j),
            ∑ i : Fin (M j), (q.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (q.2.1 k)) : ℝ≥0∞) := by
  let Ω₂ := (ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))
  have hmY (k : ℕ) : Measurable fun w : Ω₂ ↦ w.1 k := (measurable_pi_apply k).comp measurable_fst
  have hmL (k : ℕ) : Measurable fun w : Ω₂ ↦ ((w.2.1 k).2 : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (measurable_snd.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd)))
  have hmX (k : ℕ) (j : Fin J) : Measurable fun w : Ω₂ ↦ (w.2.1 k).1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd)))
  have hmA (j : Fin J) (k l : ℕ) (i : Fin (M j)) :
      Measurable fun w : Ω₂ ↦ (w.2.2 j (k, l) i : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply (k, l)).comp ((measurable_pi_apply j).comp
        (measurable_snd.comp measurable_snd))))
  have hm1 (k : ℕ) : Measurable fun w : Ω₂ ↦
      (ENNReal.expNeg (((w.2.1 k).2 : ℝ≥0∞) * f₀ (w.1 k)) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((hmL k).mul (hf₀.comp (hmY k))))
  have hm2 (j : Fin J) (k : ℕ) : Measurable fun w : Ω₂ ↦
      ∑ l ∈ Finset.range ((w.2.1 k).1 j),
        ∑ i : Fin (M j), (w.2.2 j (k, l) i : ℝ≥0∞) * f j i (w.1 k) :=
    measurable_sum_range_fn _ (hmX k j)
      (fun l w ↦ ∑ i : Fin (M j), (w.2.2 j (k, l) i : ℝ≥0∞) * f j i (w.1 k))
      fun l ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        (hmA j k l i).mul ((hf j i).comp (hmY k))
  exact measurable_from_prod_countable_right fun r ↦
    (Finset.measurable_prod (Finset.range r) fun k _ ↦ hm1 k).mul
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Finset.measurable_sum Finset.univ fun j _ ↦
          Finset.measurable_sum (Finset.range r) fun k _ ↦ hm2 j k)))

/-- Coupled Bayes representation of `hibpJointLaw G₀ τ₀ ν G M`: pushing `coupledSubclusterLaw`
forward by `(coupledBaseCRM, coupledIBP)` recovers the exact unconditional joint `(B₀, Z)` law. -/
theorem hibpJointLaw_eq_coupled_posterior_subclusters {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    (coupledSubclusterLaw G₀ τ₀ ν G M).map
        (fun ω ↦ (coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2),
          coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2)) =
      hibpJointLaw G₀ τ₀ ν G M := by
  let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
  let κ : ℝ≥0 := ∑ j, ψ j
  let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
  let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
  let J_law : Measure ((Fin J → ℕ) × ℝ≥0) := (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  let _ : IsProbabilityMeasure J_law :=
    isProbabilityMeasure_smul_activeBaseClusterJoint τ₀ ψ hmtp0 hmtptop
  let _ (j : Fin J) : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let _ : IsProbabilityMeasure (coupledMarkArrayLaw ν G M) := by
    rw [coupledMarkArrayLaw_def]; infer_instance
  let _ : IsProbabilityMeasure (coupledSubclusterLaw G₀ τ₀ ν G M) := by
    rw [coupledSubclusterLaw_def]; infer_instance
  have hm_pair := measurable_coupledBase_and_ibp (X := X) (J := J) (M := M)
  let _ : IsProbabilityMeasure ((coupledSubclusterLaw G₀ τ₀ ν G M).map
      (fun ω ↦ (coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2),
        coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2))) :=
    (Measure.isProbabilityMeasure_map_iff hm_pair.aemeasurable).mpr inferInstance
  refine measure_prod_hibp_eq_of_joint_laplaceFunctional_eq fun f₀ f hf₀ hf ↦ ?_
  have hm_lap : Measurable fun p : Measure X × (∀ j : Fin J, Fin (M j) → Measure X) ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2 j i) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (((Measure.measurable_lintegral hf₀).comp measurable_fst).add
        (Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
          (Measure.measurable_lintegral (hf j i)).comp
            ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)))))
  rw [laplace_hibpJointLaw_eq G₀ τ₀ hτ₀ ν G hf₀ hf, lintegral_map hm_lap hm_pair]
  let u (j : Fin J) (y : X) : ℝ≥0∞ :=
    ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * f j i y) : ℝ≥0∞)
      ∂jointTruncMarkMeasure (ν j) (G j) (M j)
  have hu_m (j : Fin J) : Measurable (u j) :=
    (show Measurable fun q : X × (Fin (M j) → ℝ≥0) ↦
      (ENNReal.expNeg (∑ i, (q.2 i : ℝ≥0∞) * f j i q.1) : ℝ≥0∞) by fun_prop).lintegral_prod_right'
  have hu_le (j : Fin J) (y : X) : u j y ≤ 1 :=
    (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans (by simp)
  let V (y : X) : ℝ≥0∞ := ∫⁻ p : (Fin J → ℕ) × ℝ≥0,
    (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f₀ y) : ℝ≥0∞) * (∏ j : Fin J, (u j y) ^ (p.1 j)) ∂J_law
  have hm_Vp : Measurable fun q : X × ((Fin J → ℕ) × ℝ≥0) ↦
      (ENNReal.expNeg ((q.2.2 : ℝ≥0∞) * f₀ q.1) : ℝ≥0∞) * (∏ j : Fin J, (u j q.1) ^ (q.2.1 j)) :=
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_snd)).mul
        (hf₀.comp measurable_fst)))).mul
      (Finset.measurable_prod Finset.univ fun j _ ↦ Measurable.pow ((hu_m j).comp measurable_fst)
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
  have hV_m : Measurable V := hm_Vp.lintegral_prod_right'
  have hV_le (y : X) : V y ≤ 1 :=
    (lintegral_mono fun p ↦ mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu_le j y))).trans (by simp)
  let Ω₂ := (ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))
  have hsplit (ω : Measure X × (ℕ × Ω₂)) :
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2) +
          ∑ j, ∑ i, ∫⁻ x, f j i x
            ∂coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2 j i) : ℝ≥0∞) =
        (ENNReal.expNeg (∫⁻ x, f₀ x ∂ω.1) : ℝ≥0∞) *
          ((∏ k ∈ Finset.range ω.2.1,
              (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * f₀ (ω.2.2.1 k)) : ℝ≥0∞)) *
            (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range ω.2.1,
              ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
                ∑ i : Fin (M j), (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞)) := by
    rw [coupledBaseCRM_def, lintegral_add_measure, lintegral_finset_sum_measure]
    simp_rw [coupledIBP_def, lintegral_finset_sum_measure, lintegral_smul_measure,
      lintegral_dirac' _ hf₀, lintegral_dirac' _ (hf _ _), smul_eq_mul, Finset.sum_mul]
    rw [add_assoc, ENNReal.expNeg_add, ENNReal.coe_mul, ENNReal.expNeg_add, ENNReal.coe_mul,
      ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    congr 4; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  have hm_rhs := measurable_coupledBase_expNeg hf₀ hf
  let P_act : Measure (ℕ × Ω₂) := (poissonMeasure rate).prod
    ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
      ((Measure.infinitePi fun _ : ℕ ↦ J_law).prod (coupledMarkArrayLaw ν G M)))
  let F_act : ℕ × Ω₂ → ℝ≥0∞ := fun q ↦
    (∏ k ∈ Finset.range q.1,
        (ENNReal.expNeg (((q.2.2.1 k).2 : ℝ≥0∞) * f₀ (q.2.1 k)) : ℝ≥0∞)) *
      (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range q.1,
        ∑ l ∈ Finset.range ((q.2.2.1 k).1 j),
          ∑ i : Fin (M j), (q.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (q.2.1 k)) : ℝ≥0∞)
  simp_rw [hsplit]
  rw [coupledSubclusterLaw_def, show (∫⁻ ω : Measure X × (ℕ × Ω₂),
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂ω.1) : ℝ≥0∞) * F_act ω.2
        ∂(crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod P_act) =
      (∫⁻ B, (ENNReal.expNeg (∫⁻ x, f₀ x ∂B) : ℝ≥0∞) ∂crmLaw (tiltedLevyMeasure τ₀ κ) G₀) *
        ∫⁻ q, F_act q ∂P_act from
    lintegral_prod_mul (Measure.measurable_expNeg_lintegral measurable_id hf₀).aemeasurable
      hm_rhs.aemeasurable]
  have hact : ∫⁻ q : ℕ × Ω₂, F_act q ∂P_act =
      (ENNReal.expNeg (∫⁻ y, mtpTotalRate τ₀ κ * (1 - V y) ∂G₀) : ℝ≥0∞) := by
    dsimp only [P_act]
    rw [lintegral_prod _ hm_rhs.aemeasurable]
    have hxi (r : ℕ) : ∫⁻ w : Ω₂, F_act (r, w) ∂((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          ((Measure.infinitePi fun _ : ℕ ↦ J_law).prod (coupledMarkArrayLaw ν G M))) =
        (∫⁻ y, V y ∂G0_bar) ^ r := by
      rw [show (fun w : Ω₂ ↦ F_act (r, w)) = F_act ∘ Prod.mk r from rfl,
        lintegral_prod _ (hm_rhs.comp measurable_prodMk_left).aemeasurable]
      have hy (Y_t : ℕ → X) : ∫⁻ z, F_act (r, (Y_t, z))
            ∂((Measure.infinitePi fun _ : ℕ ↦ J_law).prod (coupledMarkArrayLaw ν G M)) =
          ∏ k ∈ Finset.range r, V (Y_t k) := by
        rw [show (fun z ↦ F_act (r, (Y_t, z))) = (F_act ∘ Prod.mk r) ∘ Prod.mk Y_t from rfl,
          lintegral_prod _ ((hm_rhs.comp measurable_prodMk_left).comp
            measurable_prodMk_left).aemeasurable]
        have hxl (XL : ℕ → (Fin J → ℕ) × ℝ≥0) :
            ∫⁻ A_hat, F_act (r, (Y_t, (XL, A_hat))) ∂coupledMarkArrayLaw ν G M =
              ∏ k ∈ Finset.range r, ((ENNReal.expNeg (((XL k).2 : ℝ≥0∞) * f₀ (Y_t k)) : ℝ≥0∞) *
                ∏ j : Fin J, (u j (Y_t k)) ^ ((XL k).1 j)) := by
          dsimp only [F_act]
          have hm_expA : Measurable fun A_hat : ∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0 ↦
              (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range r,
                ∑ l ∈ Finset.range ((XL k).1 j),
                  ∑ i : Fin (M j), (A_hat j (k, l) i : ℝ≥0∞) * f j i (Y_t k)) : ℝ≥0∞) :=
            measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
              (Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum (Finset.range r)
                fun k _ ↦ Finset.measurable_sum (Finset.range ((XL k).1 j)) fun l _ ↦
                  Finset.measurable_sum Finset.univ fun i _ ↦
                    (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp
                      ((measurable_pi_apply (k, l)).comp (measurable_pi_apply j)))).mul_const _))
          rw [lintegral_const_mul _ hm_expA,
            lintegral_coupledMarkArrayLaw_expNeg ν G M hψ r (fun k ↦ (XL k).1)
              (fun j k i ↦ f j i (Y_t k)), Finset.prod_mul_distrib]
        refine Eq.trans (lintegral_congr fun XL ↦ hxl XL) ?_
        exact lintegral_finset_prod_infinitePi (fun _ : ℕ ↦ J_law) (Finset.range r) fun k ↦
          hm_Vp.comp (measurable_prodMk_left (x := Y_t k))
      refine Eq.trans (lintegral_congr fun Y_t ↦ hy Y_t) ?_
      rw [lintegral_finset_prod_infinitePi (fun _ : ℕ ↦ G0_bar) (Finset.range r)
        fun _ ↦ hV_m, Finset.prod_const, Finset.card_range]
    refine Eq.trans (lintegral_congr fun r ↦ hxi r) ?_
    have hVbar_le : ∫⁻ y, V y ∂G0_bar ≤ 1 := (lintegral_mono hV_le).trans (by simp)
    rw [lintegral_pow_poissonMeasure rate hVbar_le]; congr 2
    have h1sub : 1 - ∫⁻ y, V y ∂G0_bar = (G₀ Set.univ)⁻¹ * ∫⁻ y, (1 - V y) ∂G₀ := by
      have h1eq : ∫⁻ y, (1 - V y) ∂G0_bar = 1 - ∫⁻ y, V y ∂G0_bar := by
        rw [lintegral_sub hV_m (ne_top_of_le_ne_top ENNReal.one_ne_top hVbar_le)
            (ae_of_all _ hV_le), lintegral_one (μ := G0_bar), measure_univ]
      rw [← h1eq, lintegral_smul_measure, smul_eq_mul]
    rw [show (rate : ℝ≥0∞) = G₀ Set.univ * mtpTotalRate τ₀ κ from
      ENNReal.coe_toNNReal (ENNReal.mul_ne_top (measure_ne_top G₀ _) hmtptop.ne),
      h1sub, mul_comm (G₀ Set.univ), mul_assoc, ← mul_assoc (G₀ Set.univ),
      ENNReal.mul_inv_cancel hG₀ (measure_ne_top G₀ _), one_mul]
    exact (lintegral_const_mul _ (measurable_const.sub hV_m)).symm
  rw [hact]
  have hB_lap := laplaceFunctional_crmLaw (tiltedLevyMeasure τ₀ κ) G₀ hf₀
  rw [Measure.laplaceFunctional_def] at hB_lap; simp only [id_eq] at hB_lap
  rw [hB_lap, ← ENNReal.coe_mul, ← ENNReal.expNeg_add]; congr 2
  have hwt (y : X) : ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀ y) : ℝ≥0∞))
        ∂(τ₀.withDensity fun s : ℝ≥0 ↦ (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) =
      ∫⁻ lam, (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀ y) : ℝ≥0∞)) ∂τ₀ :=
    lintegral_withDensity_eq_lintegral_mul₀
      (by fun_prop : Measurable fun s : ℝ≥0 ↦
        (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)).aemeasurable
      (by fun_prop : Measurable fun s : ℝ≥0 ↦
        1 - (ENNReal.expNeg ((s : ℝ≥0∞) * f₀ y) : ℝ≥0∞)).aemeasurable
  have hm_wt : Measurable fun y : X ↦ ∫⁻ lam,
      (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀ y) : ℝ≥0∞)) ∂τ₀ :=
    ((measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_const.mul (measurable_coe_nnreal_ennreal.comp measurable_snd)))).mul
      (measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
          (hf₀.comp measurable_fst)))))).lintegral_prod_right'
  rw [tiltedLevyMeasure_def]; simp_rw [hwt]; rw [← lintegral_add_left hm_wt]
  exact lintegral_congr fun y ↦ lintegral_activeBase_one_sub_expNeg τ₀ ν G hψ hmtp0 hmtptop f₀ f y

/-- Giry-measurable Markov kernel sending observed cluster locations `Y : Fin r → X` to
`posteriorBaseCRMLaw G₀ τ₀ κ Y counts`. -/
def posteriorBaseCRMKernel {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (counts : Fin r → ℕ)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (counts k))] :
    Kernel (Fin r → X) (Measure X) where
  toFun Y := posteriorBaseCRMLaw G₀ τ₀ κ Y counts
  measurable' := by
    let μ := (crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod
      (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (counts k))
    have hmL (k : Fin r) : Measurable fun q : (Fin r → X) × (Measure X × (Fin r → ℝ≥0)) ↦
        (q.2.2 k : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply k).comp
        (measurable_snd.comp measurable_snd))
    have hΦ : Measurable fun q : (Fin r → X) × (Measure X × (Fin r → ℝ≥0)) ↦
        q.2.1 + ∑ k : Fin r, (q.2.2 k : ℝ≥0∞) • Measure.dirac (q.1 k) :=
      (measurable_fst.comp measurable_snd).add (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_smul_dirac (hmL k) ((measurable_pi_apply k).comp measurable_fst))
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq (Y : Fin r → X) : posteriorBaseCRMLaw G₀ τ₀ κ Y counts S =
        ∫⁻ p, S.indicator 1 (p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k)) ∂μ := by
      have hm_fix : Measurable fun p : Measure X × (Fin r → ℝ≥0) ↦
          p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k) :=
        hΦ.comp (measurable_const.prodMk measurable_id)
      rw [posteriorBaseCRMLaw_def, Measure.map_apply hm_fix hS,
        ← lintegral_indicator_one (hm_fix hS)]; rfl
    simp_rw [heq]; exact ((measurable_const.indicator hS).comp hΦ).lintegral_prod_right'

/-- Evaluation of `posteriorBaseCRMKernel`. -/
@[simp, grind =] theorem posteriorBaseCRMKernel_apply {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (counts : Fin r → ℕ)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (counts k))]
    (Y : Fin r → X) :
    posteriorBaseCRMKernel G₀ τ₀ κ counts Y = posteriorBaseCRMLaw G₀ τ₀ κ Y counts := (rfl)

/-- `posteriorBaseCRMKernel` is a Markov kernel. -/
instance isMarkovKernel_posteriorBaseCRMKernel {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (counts : Fin r → ℕ)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (counts k))] :
    IsMarkovKernel (posteriorBaseCRMKernel G₀ τ₀ κ counts) :=
  ⟨fun Y ↦ isProbabilityMeasure_posteriorBaseCRMLaw G₀ τ₀ κ Y counts⟩

private lemma measurable_add_finset_smul_dirac {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {r : ℕ} {b : Ω → Measure X} (hb : Measurable b)
    {l : Ω → Fin r → ℝ≥0} (hl : Measurable l) {y : Ω → Fin r → X} (hy : Measurable y) :
    Measurable fun ω ↦ b ω + ∑ k : Fin r, (l ω k : ℝ≥0∞) • Measure.dirac (y ω k) :=
  hb.add (Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_smul_dirac (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply k).comp hl))
      ((measurable_pi_apply k).comp hy))

private lemma map_prod_add_finset_dirac_eq_compProd
    {X ΩA : Type*} [MeasurableSpace X] [MeasurableSpace ΩA] {r : ℕ}
    (μB : Measure (Measure X)) [IsProbabilityMeasure μB] (r₀ : ℕ)
    (μY : Measure (Fin r → X)) [IsProbabilityMeasure μY]
    (μL : Measure (Fin r → ℝ≥0)) [IsProbabilityMeasure μL]
    (μA : Measure ΩA) [IsProbabilityMeasure μA]
    (κB : Kernel (Fin r → X) (Measure X)) [IsMarkovKernel κB]
    (hκB : ∀ y (F : Set (Measure X)), MeasurableSet F →
      κB y F = ((μB.prod μL).map
        (fun p ↦ p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (y k))) F) :
    (μB.prod ((Measure.dirac r₀).prod (μY.prod (μL.prod μA)))).map
        (fun q : Measure X × (ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) × ΩA))) ↦
          ((q.2.2.1, q.2.2.2.2),
            q.1 + ∑ k : Fin r, (q.2.2.2.1 k : ℝ≥0∞) • Measure.dirac (q.2.2.1 k))) =
      (μY.prod μA) ⊗ₘ (κB.comap Prod.fst measurable_fst) := by
  let step2 : Measure X × (ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) × ΩA))) →
      ((Fin r → X) × ΩA) × Measure X :=
    fun q ↦ ((q.2.2.1, q.2.2.2.2),
      q.1 + ∑ k : Fin r, (q.2.2.2.1 k : ℝ≥0∞) • Measure.dirac (q.2.2.1 k))
  have hm_step2 : Measurable step2 :=
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_add_finset_smul_dirac measurable_fst
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  let _ : IsProbabilityMeasure
      ((μB.prod ((Measure.dirac r₀).prod (μY.prod (μL.prod μA)))).map step2) :=
    (Measure.isProbabilityMeasure_map_iff hm_step2.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  let fE : (Fin r → X) × ΩA → ℝ≥0∞ := E.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let fF : Measure X × ((Fin r → X) × (Fin r → ℝ≥0)) → ℝ≥0∞ := fun p ↦
    F.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (p.1 + ∑ k : Fin r, (p.2.2 k : ℝ≥0∞) • Measure.dirac (p.2.1 k))
  have hm_fE : Measurable fE := measurable_const.indicator hE
  have hm_fF : Measurable fF :=
    (measurable_const.indicator hF).comp
      (measurable_add_finset_smul_dirac measurable_fst
        (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd))
  have hm_all : Measurable fun q : Measure X × ((Fin r → X) × ((Fin r → ℝ≥0) × ΩA)) ↦
      fE (q.2.1, q.2.2.2) * fF (q.1, (q.2.1, q.2.2.1)) :=
    (hm_fE.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).mul
      (hm_fF.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
  have hm_q : Measurable fun q : Measure X × (ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) × ΩA))) ↦
      fE (q.2.2.1, q.2.2.2.2) * fF (q.1, (q.2.2.1, q.2.2.2.1)) :=
    hm_all.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hind (q : Measure X × (ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) × ΩA)))) :
      (step2 ⁻¹' (E ×ˢ F)).indicator 1 q =
        fE (q.2.2.1, q.2.2.2.2) * fF (q.1, (q.2.2.1, q.2.2.2.1)) := by
    dsimp only [fE, fF, step2]
    by_cases h1 : (q.2.2.1, q.2.2.2.2) ∈ E <;>
      by_cases h2 : q.1 + ∑ k : Fin r, (q.2.2.2.1 k : ℝ≥0∞) • Measure.dirac (q.2.2.1 k) ∈ F
    · have hp : q ∈ step2 ⁻¹' (E ×ˢ F) := ⟨h1, h2⟩
      rw [indicator_of_mem hp, indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, mul_one]
    · have hp : q ∉ step2 ⁻¹' (E ×ˢ F) := fun h ↦ h2 h.2
      rw [indicator_of_notMem hp, indicator_of_mem h1, indicator_of_notMem h2, mul_zero]
    · have hp : q ∉ step2 ⁻¹' (E ×ˢ F) := fun h ↦ h1 h.1
      rw [indicator_of_notMem hp, indicator_of_notMem h1, zero_mul]
    · have hp : q ∉ step2 ⁻¹' (E ×ˢ F) := fun h ↦ h1 h.1
      rw [indicator_of_notMem hp, indicator_of_notMem h1, zero_mul]
  rw [Measure.map_apply hm_step2 (hE.prod hF), ← lintegral_indicator_one (hm_step2 (hE.prod hF))]
  simp_rw [hind]
  rw [lintegral_prod _ hm_q.aemeasurable]
  have hdrop (b : Measure X) :
      ∫⁻ p : ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) × ΩA)),
          fE (p.2.1, p.2.2.2) * fF (b, (p.2.1, p.2.2.1))
          ∂((Measure.dirac r₀).prod (μY.prod (μL.prod μA))) =
        ∫⁻ y : Fin r → X,
          (∫⁻ a : ΩA, fE (y, a) ∂μA) * (∫⁻ l : Fin r → ℝ≥0, fF (b, (y, l)) ∂μL) ∂μY := by
    have hm_b : Measurable fun q : (Fin r → X) × ((Fin r → ℝ≥0) × ΩA) ↦
        fE (q.1, q.2.2) * fF (b, (q.1, q.2.1)) :=
      hm_all.comp (measurable_const.prodMk measurable_id)
    have hm_b0 : Measurable fun p : ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) × ΩA)) ↦
        fE (p.2.1, p.2.2.2) * fF (b, (p.2.1, p.2.2.1)) :=
      hm_b.comp measurable_snd
    rw [lintegral_prod _ hm_b0.aemeasurable]
    change (∫⁻ _ : ℕ, ∫⁻ y : (Fin r → X) × ((Fin r → ℝ≥0) × ΩA),
        fE (y.1, y.2.2) * fF (b, (y.1, y.2.1)) ∂(μY.prod (μL.prod μA)) ∂Measure.dirac r₀) = _
    rw [lintegral_dirac' r₀ measurable_const, lintegral_prod _ hm_b.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    have hm_by2 : Measurable fun q : (Fin r → ℝ≥0) × ΩA ↦ fE (y, q.2) * fF (b, (y, q.1)) :=
      hm_b.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm_by2.aemeasurable]
    dsimp only
    have hm_la : Measurable fun a : ΩA ↦ fE (y, a) :=
      hm_fE.comp (measurable_const.prodMk measurable_id)
    have hm_fl : Measurable fun l : Fin r → ℝ≥0 ↦ fF (b, (y, l)) :=
      hm_fF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    simp_rw [lintegral_mul_const _ hm_la]
    exact lintegral_const_mul _ hm_fl
  simp_rw [hdrop]
  have hm_by : Measurable fun q : Measure X × (Fin r → X) ↦
      (∫⁻ a : ΩA, fE (q.2, a) ∂μA) * (∫⁻ l : Fin r → ℝ≥0, fF (q.1, (q.2, l)) ∂μL) := by
    have hm1 : Measurable fun y : Fin r → X ↦ ∫⁻ a : ΩA, fE (y, a) ∂μA :=
      hm_fE.lintegral_prod_right'
    have hm2 : Measurable fun q : Measure X × (Fin r → X) ↦
        ∫⁻ l : Fin r → ℝ≥0, fF (q.1, (q.2, l)) ∂μL :=
      (hm_fF.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
    exact (hm1.comp measurable_snd).mul hm2
  rw [lintegral_lintegral_swap hm_by.aemeasurable]
  have hswap (y : Fin r → X) :
      (∫⁻ b : Measure X,
          (∫⁻ a : ΩA, fE (y, a) ∂μA) * (∫⁻ l : Fin r → ℝ≥0, fF (b, (y, l)) ∂μL) ∂μB) =
        (∫⁻ a : ΩA, fE (y, a) ∂μA) * κB y F := by
    have hm_bl : Measurable fun b : Measure X ↦ ∫⁻ l : Fin r → ℝ≥0, fF (b, (y, l)) ∂μL :=
      (hm_fF.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))).lintegral_prod_right'
    rw [lintegral_const_mul _ hm_bl]; congr 1
    let pairFn : Measure X × (Fin r → ℝ≥0) → Measure X :=
      fun p ↦ p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (y k)
    have hm_pair : Measurable pairFn :=
      measurable_add_finset_smul_dirac measurable_fst measurable_snd measurable_const
    have hm_indp : Measurable fun p : Measure X × (Fin r → ℝ≥0) ↦ fF (p.1, (y, p.2)) :=
      hm_fF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    rw [hκB y F hF, Measure.map_apply hm_pair hF, ← lintegral_indicator_one (hm_pair hF)]
    have h_eq (p : Measure X × (Fin r → ℝ≥0)) :
        fF (p.1, (y, p.2)) = (pairFn ⁻¹' F).indicator 1 p := by
      dsimp only [fF, pairFn]
      by_cases hp : p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (y k) ∈ F
      · have hp' : p ∈ pairFn ⁻¹' F := hp
        rw [indicator_of_mem hp, indicator_of_mem hp', Pi.one_apply]
      · have hp' : p ∉ pairFn ⁻¹' F := hp
        rw [indicator_of_notMem hp, indicator_of_notMem hp']
    rw [← lintegral_prod _ hm_indp.aemeasurable]
    exact lintegral_congr h_eq
  simp_rw [hswap]
  have hm_comp : Measurable fun p : (Fin r → X) × ΩA ↦ fE p * κB p.1 F :=
    hm_fE.mul ((Kernel.measurable_coe κB hF).comp measurable_fst)
  symm
  rw [Measure.compProd_apply_prod hE hF, ← lintegral_indicator hE]
  calc ∫⁻ p : (Fin r → X) × ΩA,
        E.indicator (fun a : (Fin r → X) × ΩA ↦
          (κB.comap Prod.fst measurable_fst) a F) p ∂(μY.prod μA)
      = ∫⁻ p : (Fin r → X) × ΩA, fE p * κB p.1 F ∂(μY.prod μA) := by
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : p ∈ E
          · rw [indicator_of_mem hp, Kernel.comap_apply,
              show fE p = 1 from indicator_of_mem hp _, one_mul]
          · rw [indicator_of_notMem hp, show fE p = 0 from indicator_of_notMem hp _, zero_mul]
    _ = ∫⁻ y : Fin r → X, ∫⁻ a : ΩA, fE (y, a) * κB y F ∂μA ∂μY :=
          lintegral_prod _ hm_comp.aemeasurable
    _ = ∫⁻ y : Fin r → X, (∫⁻ a : ΩA, fE (y, a) ∂μA) * κB y F ∂μY :=
          lintegral_congr fun y ↦
            (lintegral_mul_const _ (hm_fE.comp (measurable_const.prodMk measurable_id)))

/-- On the event `{ξ = r ∧ ∀ k : Fin r, X_k = fun j ↦ n j k}`, the joint distribution of
`((Ỹ_0..Ỹ_{r-1}, Â), coupledBaseCRM)` under `coupledSubclusterLaw` disintegrates via
`posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)`, independently of the mark array `Â`. -/
theorem coupledSubclusterLaw_slice_eq_compProd_posteriorBaseCRM
    {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (n : Fin J → Fin r → ℕ) (hn : ∀ k, 0 < ∑ j, n j k)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ≥0 := ∑ j, ψ j
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
    ∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
    (((coupledSubclusterLaw G₀ τ₀ ν G M).restrict
        {ω | ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k}).map
        (fun ω ↦ (((fun k : Fin r ↦ ω.2.2.1 k), ω.2.2.2.2),
          coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)))) =
      ((poissonMeasure rate {r} * ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
        ((Measure.pi fun _ : Fin r ↦ G0_bar).prod (coupledMarkArrayLaw ν G M))) ⊗ₘ
        ((posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)).comap Prod.fst measurable_fst) := by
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
  let L_law := Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k)
  let B_law := crmLaw (tiltedLevyMeasure τ₀ κ) G₀
  let Y_law := Measure.pi fun _ : Fin r ↦ G0_bar
  let A_law := coupledMarkArrayLaw ν G M
  let E_xl : Set (ℕ → (Fin J → ℕ) × ℝ≥0) := {xl | ∀ k : Fin r, (xl k).1 = fun j ↦ n j k}
  let proj_L : (ℕ → (Fin J → ℕ) × ℝ≥0) → Fin r → ℝ≥0 := fun xl k ↦ (xl k).2
  let c_xl : ℝ≥0∞ := ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}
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
  let c_r := poissonMeasure rate {r}
  let _ : IsProbabilityMeasure L_law := inferInstance
  let _ : IsProbabilityMeasure B_law := inferInstance
  let _ : IsProbabilityMeasure Y_law := inferInstance
  have hmE_full : {ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) |
      ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k} =
      Set.univ ×ˢ ({r} ×ˢ (Set.univ ×ˢ (E_xl ×ˢ Set.univ))) := by
    ext ω; simp [E_xl]
  let pY : ProbabilityMeasure X := ⟨G0_bar, inferInstance⟩
  let fY : (ℕ → X) → (Fin r → X) := fun Y k ↦ Y k
  have hmfY : Measurable fY := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k : ℕ)
  let f2 := Prod.map fY (Prod.map proj_L (id : (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0) → _))
  let step1 := Prod.map (id : Measure X → Measure X) (Prod.map (id : ℕ → ℕ) f2)
  have hm_step1 : Measurable step1 :=
    measurable_id.prodMap (measurable_id.prodMap (hmfY.prodMap (hm_projL.prodMap measurable_id)))
  have hS_step1 : ((coupledSubclusterLaw G₀ τ₀ ν G M).restrict
      {ω | ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k}).map step1 =
      B_law.prod ((c_r • Measure.dirac r).prod
        (Y_law.prod ((c_xl • L_law).prod A_law))) := by
    rw [hmE_full, coupledSubclusterLaw_def, ← Measure.prod_restrict, ← Measure.prod_restrict,
      ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_univ, Measure.restrict_univ, Measure.restrict_singleton]
    change Measure.map (Prod.map id (Prod.map id (Prod.map fY (Prod.map proj_L id))))
      (B_law.prod ((c_r • Measure.dirac r).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
        (((Measure.infinitePi fun _ : ℕ ↦ J_law).restrict E_xl).prod A_law)))) = _
    rw [← Measure.map_prod_map _ _ measurable_id
        (measurable_id.prodMap (hmfY.prodMap (hm_projL.prodMap measurable_id))),
      ← Measure.map_prod_map _ _ measurable_id (hmfY.prodMap (hm_projL.prodMap measurable_id)),
      ← Measure.map_prod_map _ _ hmfY (hm_projL.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hm_projL measurable_id,
      Measure.map_id, Measure.map_id, Measure.map_id, hXL_map,
      show (Measure.infinitePi fun _ : ℕ ↦ G0_bar).map fY = Y_law from
        TauCeti.MeasureTheory.map_prefixProj_infinitePi_const pY r]
  let step2 : Measure X × (ℕ × ((Fin r → X) × ((Fin r → ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) →
      ((Fin r → X) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)) × Measure X :=
    fun q ↦ ((q.2.2.1, q.2.2.2.2),
      q.1 + ∑ k : Fin r, (q.2.2.2.1 k : ℝ≥0∞) • Measure.dirac (q.2.2.1 k))
  have hm_step2 : Measurable step2 :=
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_add_finset_smul_dirac measurable_fst
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hsub_ae : (fun ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) ↦
      (((fun k : Fin r ↦ ω.2.2.1 k), ω.2.2.2.2),
        coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))) =ᵐ[
      (coupledSubclusterLaw G₀ τ₀ ν G M).restrict
        {ω | ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k}]
      (step2 ∘ step1) := by
    have hm_sl : MeasurableSet {ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) |
        ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k} := by
      rw [show {ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
          (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) |
          ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k} =
          ((fun ω ↦ ω.2.1) ⁻¹' {r}) ∩ ⋂ k : Fin r,
            ((fun ω ↦ (ω.2.2.2.1 (k : ℕ)).1) ⁻¹' {fun j ↦ n j k}) by ext ω; simp]
      exact ((measurable_fst.comp measurable_snd) (measurableSet_singleton r)).inter
        (MeasurableSet.iInter fun k : Fin r ↦
          (show Measurable fun ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
              (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) ↦ (ω.2.2.2.1 (k : ℕ)).1 by fun_prop)
            (measurableSet_singleton _))
    filter_upwards [ae_restrict_mem hm_sl] with ω hω
    change (((fun k : Fin r ↦ ω.2.2.1 k), ω.2.2.2.2),
      coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)) =
      ((fun k : Fin r ↦ ω.2.2.1 (k : ℕ), ω.2.2.2.2),
        ω.1 + ∑ k : Fin r, ((ω.2.2.2.1 k).2 : ℝ≥0∞) • Measure.dirac (ω.2.2.1 k))
    rw [coupledBaseCRM_def, hω.1]
    congr 2
    exact (Fin.sum_univ_eq_sum_range
      (fun k ↦ ((ω.2.2.2.1 k).2 : ℝ≥0∞) • Measure.dirac (ω.2.2.1 k)) r).symm
  rw [Measure.map_congr hsub_ae, ← Measure.map_map hm_step2 hm_step1, hS_step1,
    show B_law.prod ((c_r • Measure.dirac r).prod (Y_law.prod ((c_xl • L_law).prod A_law))) =
      (c_r * c_xl) • B_law.prod ((Measure.dirac r).prod (Y_law.prod (L_law.prod A_law))) by
      simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, mul_comm c_xl c_r],
    Measure.map_smul _ hm_step2.aemeasurable, Measure.compProd_smul_left]
  congr 1
  exact map_prod_add_finset_dirac_eq_compProd B_law r Y_law L_law A_law
    (posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)) fun y F _ ↦ by
      rw [posteriorBaseCRMKernel_apply, posteriorBaseCRMLaw_def]

/-- Pushing `poissonSharingLaw G₀ τ₀ ψ` forward by the sufficient-statistic sum `∑ j, N j` yields
the univariate compound-Poisson `MtP(κ, τ₀)` random measure law. -/
theorem map_sum_poissonSharingLaw_eq_mtp {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ψ : Fin J → ℝ≥0) (hmtp0 : mtpTotalRate τ₀ (∑ j, ψ j) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, ψ j) < ∞) :
    let κ : ℝ≥0 := ∑ j, ψ j
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
    (poissonSharingLaw G₀ τ₀ ψ).map (fun N ↦ ∑ j : Fin J, N j) =
      ((poissonMeasure rate).prod
        ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦ (mtpMeasureNNReal τ₀ ψ).map (fun x ↦ ∑ j, x j)))).map
        (fun q ↦ ∑ k ∈ Finset.range q.1, (q.2.2 k : ℝ≥0∞) • Measure.dirac (q.2.1 k)) := by
  intro κ G0_bar rate
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  let _ : IsProbabilityMeasure (mtpMeasureNNReal τ₀ ψ) :=
    isProbabilityMeasure_mtpMeasureNNReal hmtp0 hmtptop
  have hm_sumM : Measurable fun x : Fin J → ℕ ↦ ∑ j, x j := by fun_prop
  have hm_lhs : Measurable fun N : Fin J → Measure X ↦ ∑ j : Fin J, N j := by fun_prop
  have hm_in : Measurable fun q : ℕ × ((ℕ → X) × (ℕ → Fin J → ℕ)) ↦
      (fun j ↦ ∑ k ∈ Finset.range q.1, (q.2.2 k j : ℝ≥0∞) • Measure.dirac (q.2.1 k)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_from_prod_countable_right fun r ↦
      Finset.measurable_sum (Finset.range r) fun k _ ↦ measurable_smul_dirac (by fun_prop)
        (by fun_prop)
  have hm_f : Measurable (Prod.map (id : ℕ → ℕ) (Prod.map (id : (ℕ → X) → (ℕ → X))
      (fun (m : ℕ → Fin J → ℕ) k ↦ ∑ j, m k j))) :=
    measurable_id.prodMap (measurable_id.prodMap (measurable_pi_iff.mpr fun _ ↦ by fun_prop))
  have hm_out : Measurable fun q : ℕ × ((ℕ → X) × (ℕ → ℕ)) ↦
      ∑ k ∈ Finset.range q.1, (q.2.2 k : ℝ≥0∞) • Measure.dirac (q.2.1 k) :=
    measurable_from_prod_countable_right fun r ↦ Finset.measurable_sum (Finset.range r) fun k _ ↦
      measurable_smul_dirac (by fun_prop) (by fun_prop)
  rw [poissonSharingLaw_eq_poisson_sum_mtp G₀ hG₀ τ₀ hτ₀ ψ hmtp0 hmtptop,
    Measure.map_map hm_lhs hm_in, ← Measure.infinitePi_map_pi _ fun _ ↦ hm_sumM,
    ← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ ↦ G0_bar),
    Measure.map_prod_map _ _ measurable_id (measurable_pi_iff.mpr fun _ ↦ by fun_prop),
    ← Measure.map_id (μ := poissonMeasure rate),
    Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop)),
    Measure.map_map hm_out hm_f]
  simp only [Measure.map_id]
  congr 1; funext q
  change (∑ j : Fin J, ∑ k ∈ Finset.range q.1, (q.2.2 k j : ℝ≥0∞) • Measure.dirac (q.2.1 k)) = _
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext s hs
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul, Prod.map, id]
  rw [← Finset.sum_mul, Nat.cast_sum]

end Papers.arxiv_2103_11407
