module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Nader Meskin, Usman A. Khan, "Simultaneous Distributed
   Estimation and Attack Detection/Isolation in Social Networks: Structural Observability,
   Kronecker-Product Network, and Chi-Square Detector", arXiv:2105.10639 (v1),
   https://arxiv.org/abs/2105.10639. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2105_10639.CovarianceBounds
import Mathlib.Probability.Independence.Integration

/-!
# Joint Gaussian Probability-Space Witness for Error Covariance Recursion

Constructs an explicit joint non-degenerate Gaussian probability space on `ℕ → ℝ` via
`Measure.infinitePi` realizing all probabilistic hypotheses of
`secondMomentMatrix_stackedNoiseAttackVec_attackFree` and `secondMomentMatrix_errorCovSeq` from
`Papers.arxiv_2105_10639.CovarianceBounds` on an unstable scalar social plant ($A = [1.1]$)
observed by two sensors ($S = \mathrm{Fin}\ 2$, $H = [1, 1]^\top$, $K_0 = [\frac{1}{2}]$,
$K_1 = [0]$) with row-stochastic fusion matrix $W = \frac{1}{2} \mathbf{1}_{2\times 2}$,
process noise covariance $Q = [0.06]$, and measurement noise covariance $R = (0.06, 0.06)$.

## Main declarations

- `Papers.arxiv_2105_10639.exists_nondegenerate_gaussian_errorCovSeq`
-/

public section

namespace Papers.arxiv_2105_10639

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator NNReal

section GaussianWitness

private noncomputable def gaussPi (v : ℝ≥0) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 v)

private instance instIsProbabilityMeasureGaussPi (v : ℝ≥0) :
    IsProbabilityMeasure (gaussPi v) :=
  show IsProbabilityMeasure (Measure.infinitePi _) from inferInstance

private def witnessNu (ω : ℕ → ℝ) (k : ℕ) (_ : Unit) : ℝ := ω (3 * k + 2)
private def witnessEta (ω : ℕ → ℝ) (k : ℕ) (i : Fin 2) : ℝ := ω (3 * k + i.1)

private abbrev witnessMeas (A : Matrix Unit Unit ℝ) (H : Matrix (Fin 2) Unit ℝ)
    (x₀ : Unit → ℝ) (ω : ℕ → ℝ) (t : ℕ) : Fin 2 → ℝ :=
  stackedMeasurement H (socialStateTrajectory A x₀ (witnessNu ω) t) 0 (witnessEta ω t)

private abbrev witnessEst (W : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix Unit Unit ℝ)
    (H : Matrix (Fin 2) Unit ℝ) (K : Fin 2 → Matrix Unit Unit ℝ)
    (x₀ : Unit → ℝ) (xHat₀ : Fin 2 → Unit → ℝ) (ω : ℕ → ℝ) (k : ℕ) : Fin 2 → Unit → ℝ :=
  estimatorTrajectory W A H K xHat₀ (witnessMeas A H x₀ ω) k

private lemma hasLaw_eval_gaussPi (v : ℝ≥0) (m : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω m) (gaussianReal 0 v) (gaussPi v) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 v) m).hasLaw

private lemma memLp_eval_gaussPi (v : ℝ≥0) (m : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω m) 2 (gaussPi v) :=
  (hasLaw_eval_gaussPi v m).memLp (memLp_id_gaussianReal 2)

private lemma integral_eval_gaussPi (v : ℝ≥0) (m : ℕ) :
    ∫ ω : ℕ → ℝ, ω m ∂(gaussPi v) = 0 := by
  have h : ∫ ω : ℕ → ℝ, id (ω m) ∂(gaussPi v) = ∫ x : ℝ, id x ∂gaussianReal 0 v :=
    (hasLaw_eval_gaussPi v m).integral_comp measurable_id.aestronglyMeasurable
  simpa only [id_eq] using h.trans integral_id_gaussianReal

private lemma integral_eval_mul_eval_same (v : ℝ≥0) (m : ℕ) :
    ∫ ω : ℕ → ℝ, ω m * ω m ∂(gaussPi v) = (v : ℝ) := by
  have h : ∫ ω : ℕ → ℝ, ((fun x : ℝ ↦ x * x) ∘ fun ω : ℕ → ℝ ↦ ω m) ω ∂(gaussPi v) =
      ∫ x : ℝ, x * x ∂gaussianReal 0 v :=
    (hasLaw_eval_gaussPi v m).integral_comp (measurable_id.mul measurable_id).aestronglyMeasurable
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simp only [sub_zero, sq] at hvar; exact h.trans hvar

private lemma iIndepFun_eval_gaussPi (v : ℝ≥0) :
    iIndepFun (fun (m : ℕ) (ω : ℕ → ℝ) ↦ ω m) (gaussPi v) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

private lemma integral_eval_mul_eval_ne (v : ℝ≥0) {m n : ℕ} (hmn : m ≠ n) :
    ∫ ω : ℕ → ℝ, ω m * ω n ∂(gaussPi v) = 0 := by
  have hind := (iIndepFun_eval_gaussPi v).indepFun hmn
  rw [hind.integral_fun_mul_eq_mul_integral
    (measurable_pi_apply m).aestronglyMeasurable (measurable_pi_apply n).aestronglyMeasurable,
    integral_eval_gaussPi, integral_eval_gaussPi, mul_zero]

private def padFinset (S : Finset ℕ) (u : ↥S → ℝ) (m : ℕ) : ℝ :=
  if h : m ∈ S then u ⟨m, h⟩ else 0

private lemma measurable_padFinset (S : Finset ℕ) : Measurable (padFinset S) := by
  refine measurable_pi_iff.mpr fun m ↦ ?_
  by_cases hm : m ∈ S
  · simp only [padFinset, hm, ↓reduceDIte]; exact measurable_pi_apply (⟨m, hm⟩ : ↥S)
  · simp only [padFinset, hm, ↓reduceDIte]; exact measurable_const

private lemma indepFun_of_dependsOn (v : ℝ≥0) {S T : Finset ℕ} (hST : Disjoint S T)
    {F G : (ℕ → ℝ) → ℝ} (hFm : Measurable F) (hGm : Measurable G)
    (hFS : ∀ ω₁ ω₂, (∀ m ∈ S, ω₁ m = ω₂ m) → F ω₁ = F ω₂)
    (hGT : ∀ ω₁ ω₂, (∀ m ∈ T, ω₁ m = ω₂ m) → G ω₁ = G ω₂) :
    IndepFun F G (gaussPi v) := by
  have hF_eq : F = (F ∘ padFinset S) ∘ S.restrict := funext fun ω ↦
    hFS ω (padFinset S (S.restrict ω)) fun m hm ↦ by simp only [padFinset, hm, ↓reduceDIte]; rfl
  have hG_eq : G = (G ∘ padFinset T) ∘ T.restrict := funext fun ω ↦
    hGT ω (padFinset T (T.restrict ω)) fun m hm ↦ by simp only [padFinset, hm, ↓reduceDIte]; rfl
  have hST_ind := (iIndepFun_eval_gaussPi v).indepFun_finset S T hST
    (fun m ↦ measurable_pi_apply m)
  rw [hF_eq, hG_eq]
  exact hST_ind.comp (hFm.comp (measurable_padFinset S)) (hGm.comp (measurable_padFinset T))

private def GoodRV (v : ℝ≥0) (f : (ℕ → ℝ) → ℝ) : Prop :=
  MemLp f 2 (gaussPi v) ∧ Measurable f

private lemma good_const (v : ℝ≥0) (c : ℝ) : GoodRV v (fun _ ↦ c) :=
  ⟨memLp_const c, measurable_const⟩

private lemma good_eval (v : ℝ≥0) (m : ℕ) : GoodRV v (fun ω ↦ ω m) :=
  ⟨memLp_eval_gaussPi v m, measurable_pi_apply m⟩

private lemma good_add {v : ℝ≥0} {f g : (ℕ → ℝ) → ℝ} (hf : GoodRV v f) (hg : GoodRV v g) :
    GoodRV v (fun ω ↦ f ω + g ω) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

private lemma good_sub {v : ℝ≥0} {f g : (ℕ → ℝ) → ℝ} (hf : GoodRV v f) (hg : GoodRV v g) :
    GoodRV v (fun ω ↦ f ω - g ω) := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

private lemma good_constMul {v : ℝ≥0} (c : ℝ) {f : (ℕ → ℝ) → ℝ} (hf : GoodRV v f) :
    GoodRV v (fun ω ↦ c * f ω) := ⟨hf.1.const_mul c, hf.2.const_mul c⟩

private lemma good_mulConst {v : ℝ≥0} (c : ℝ) {f : (ℕ → ℝ) → ℝ} (hf : GoodRV v f) :
    GoodRV v (fun ω ↦ f ω * c) := ⟨hf.1.mul_const c, hf.2.mul measurable_const⟩

private lemma good_finsetSum {v : ℝ≥0} {ι : Type*} (s : Finset ι) {f : ι → (ℕ → ℝ) → ℝ}
    (hf : ∀ i ∈ s, GoodRV v (f i)) : GoodRV v (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact good_const v 0
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact good_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma good_mulVec {v : ℝ≥0} {κ ι : Type*} [Fintype ι] (M : Matrix κ ι ℝ)
    {X : (ℕ → ℝ) → ι → ℝ} (hX : ∀ j, GoodRV v (fun ω ↦ X ω j)) (i : κ) :
    GoodRV v (fun ω ↦ (M *ᵥ X ω) i) := by
  simp only [mulVec, dotProduct]; exact good_finsetSum Finset.univ fun j _ ↦ good_constMul _ (hX j)

private lemma good_dotProduct {v : ℝ≥0} {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {X : (ℕ → ℝ) → ι → ℝ} (hX : ∀ j, GoodRV v (fun ω ↦ X ω j)) :
    GoodRV v (fun ω ↦ c ⬝ᵥ X ω) := by
  simp only [dotProduct]; exact good_finsetSum Finset.univ fun j _ ↦ good_constMul _ (hX j)

private lemma integral_mulVec_eq_zero {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] (M : Matrix κ ι ℝ) {X : Ω → ι → ℝ} (hInt : ∀ j, Integrable (fun ω ↦ X ω j) P)
    (hMean : ∀ j, ∫ ω, X ω j ∂P = 0) (i : κ) : ∫ ω, (M *ᵥ X ω) i ∂P = 0 := by
  simp only [mulVec, dotProduct]; rw [integral_finsetSum _ fun j _ ↦ (hInt j).const_mul (M i j)]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hMean j, mul_zero]

private lemma integrable_mulVec_apply {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] (M : Matrix κ ι ℝ) {X : Ω → ι → ℝ} (hInt : ∀ j, Integrable (fun ω ↦ X ω j) P)
    (i : κ) : Integrable (fun ω ↦ (M *ᵥ X ω) i) P := by
  simp only [mulVec, dotProduct]; exact integrable_finsetSum _ fun j _ ↦ (hInt j).const_mul (M i j)

private def tripleEquiv : ℕ × Fin 3 ≃ ℕ where
  toFun p := 3 * p.1 + p.2.1
  invFun n := (n / 3, ⟨n % 3, Nat.mod_lt n (by norm_num)⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv n := by dsimp; omega

private lemma iIndepFun_blocks_gaussPi (v : ℝ≥0) :
    iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ) ↦ (witnessNu ω t (), witnessEta ω t)) (gaussPi v) := by
  let φ : (ℕ → ℝ) → ℕ → Fin 3 → ℝ := fun ω t j ↦ ω (tripleEquiv (t, j))
  let Q := Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : Fin 3 ↦ gaussianReal 0 v))
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℝ) tripleEquiv
  let c := MeasurableEquiv.curry ℕ (Fin 3) ℝ
  have hmap1 : (gaussPi v).map e.symm =
      Measure.infinitePi (fun _ : ℕ × Fin 3 ↦ gaussianReal 0 v) :=
    ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq e).mp
      (Measure.infinitePi_map_piCongrLeft (fun _ ↦ gaussianReal 0 v) tripleEquiv)).symm
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun t ↦
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (tripleEquiv (t, j))
  have hmap : (gaussPi v).map φ = Q := by
    have hcomp : φ = c ∘ e.symm := by ext ω t j; rfl
    rw [hcomp, ← Measure.map_map c.measurable e.symm.measurable, hmap1]
    exact Measure.infinitePi_map_curry (fun _ _ ↦ gaussianReal 0 v)
  have hmp : MeasurePreserving φ (gaussPi v) Q := ⟨hφ_meas, hmap⟩
  have hindQ : iIndepFun (fun (t : ℕ) (x : ℕ → Fin 3 → ℝ) ↦ x t) Q :=
    iIndepFun_infinitePi (X := fun _ (u : Fin 3 → ℝ) ↦ u) (fun _ ↦ measurable_id)
  have hindφ : iIndepFun (fun (t : ℕ) ω ↦ φ ω t) (gaussPi v) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hsets
    have hpre : (⋂ t ∈ s, (fun ω ↦ φ ω t) ⁻¹' sets t) =
        φ ⁻¹' (⋂ t ∈ s, (fun x : ℕ → Fin 3 → ℝ ↦ x t) ⁻¹' sets t) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
    have hm_set : MeasurableSet (⋂ t ∈ s, (fun x : ℕ → Fin 3 → ℝ ↦ x t) ⁻¹' sets t) :=
      MeasurableSet.biInter s.countable_toSet fun t ht ↦ measurable_pi_apply t (hsets t ht)
    rw [hpre]
    refine (hmp.measure_preimage hm_set.nullMeasurableSet).trans
      ((hindQ.measure_inter_preimage_eq_mul s hsets).trans (Finset.prod_congr rfl fun t ht ↦ ?_))
    exact (hmp.measure_preimage (measurable_pi_apply t (hsets t ht)).nullMeasurableSet).symm
  have hproj : Measurable (fun u : Fin 3 → ℝ ↦ (u 2, fun i : Fin 2 ↦ u i.castSucc)) :=
    (measurable_pi_apply (2 : Fin 3)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
  exact hindφ.comp (fun _ u ↦ (u 2, fun i : Fin 2 ↦ u i.castSucc)) (fun _ ↦ hproj)

private lemma socialState_good (v : ℝ≥0) (A : Matrix Unit Unit ℝ) (x₀ : Unit → ℝ)
    (k : ℕ) (u : Unit) :
    GoodRV v (fun ω ↦ socialStateTrajectory A x₀ (witnessNu ω) k u) := by
  induction k generalizing u with
  | zero => simp only [socialStateTrajectory_zero]; exact good_const v (x₀ u)
  | succ k ih =>
    simp only [socialStateTrajectory_succ, Pi.add_apply, witnessNu]
    exact good_add (good_mulVec A ih u) (good_eval v (3 * k + 2))

private lemma witnessMeas_good (v : ℝ≥0) (A : Matrix Unit Unit ℝ)
    (H : Matrix (Fin 2) Unit ℝ) (x₀ : Unit → ℝ) (t : ℕ) (i : Fin 2) :
    GoodRV v (fun ω ↦ witnessMeas A H x₀ ω t i) := by
  simp only [witnessMeas, stackedMeasurement_apply, sensorMeasurement_def, Pi.zero_apply,
    witnessEta]
  exact good_add (good_add (good_dotProduct (H i) (socialState_good v A x₀ t)) (good_const v 0))
    (good_eval v (3 * t + i.1))

private lemma estimator_good (v : ℝ≥0) (W : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix Unit Unit ℝ)
    (H : Matrix (Fin 2) Unit ℝ) (K : Fin 2 → Matrix Unit Unit ℝ) (x₀ : Unit → ℝ)
    (xHat₀ : Fin 2 → Unit → ℝ) (k : ℕ) (i : Fin 2) (u : Unit) :
    GoodRV v (fun ω ↦ witnessEst W A H K x₀ xHat₀ ω k i u) := by
  induction k generalizing i u with
  | zero => simp only [witnessEst, estimatorTrajectory_zero]; exact good_const v _
  | succ k ih =>
    have hprior : ∀ j v', GoodRV v (fun ω ↦ aprioriEstimate W A
        (witnessEst W A H K x₀ xHat₀ ω k) j v') := fun j v' ↦ by
      simp only [aprioriEstimate_apply]
      exact good_finsetSum Finset.univ fun m _ ↦ good_constMul _ (good_mulVec A (ih m) v')
    have hinnov := good_sub (witnessMeas_good v A H x₀ (k + 1) i) (good_dotProduct (H i) (hprior i))
    have hgain : ∀ v', GoodRV v (fun ω ↦ ((witnessMeas A H x₀ ω (k + 1) i - H i ⬝ᵥ
        aprioriEstimate W A (witnessEst W A H K x₀ xHat₀ ω k) i) • H i) v') := fun v' ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; exact good_mulConst _ hinnov
    simp only [witnessEst, estimatorTrajectory_succ, aposterioriEstimate_def, Pi.add_apply]
    exact good_add (hprior i u) (good_mulVec (K i) hgain u)

private lemma error_good (v : ℝ≥0) (W : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix Unit Unit ℝ)
    (H : Matrix (Fin 2) Unit ℝ) (K : Fin 2 → Matrix Unit Unit ℝ) (x₀ : Unit → ℝ)
    (xHat₀ : Fin 2 → Unit → ℝ) (k : ℕ) (p : Fin 2 × Unit) :
    GoodRV v (fun ω ↦ stackedEstimationError (socialStateTrajectory A x₀ (witnessNu ω) k)
      (witnessEst W A H K x₀ xHat₀ ω k) p) := by
  rcases p with ⟨i, u⟩; simp only [stackedEstimationError_apply]
  exact good_sub (socialState_good v A x₀ k u) (estimator_good v W A H K x₀ xHat₀ k i u)

private lemma noise_good (v : ℝ≥0) (H : Matrix (Fin 2) Unit ℝ)
    (K : Fin 2 → Matrix Unit Unit ℝ) (k : ℕ) (p : Fin 2 × Unit) :
    GoodRV v (fun ω ↦ stackedNoiseAttackVec H K (witnessNu ω k) (witnessEta ω (k + 1)) 0 p) := by
  rcases p with ⟨i, u⟩
  simp only [stackedNoiseAttackVec_apply, localNoiseAttackVec_def, Pi.sub_apply]
  have hvec : ∀ v', GoodRV v (fun ω ↦ (witnessEta ω (k + 1) i • H i + (0 : Fin 2 → ℝ) i • H i +
      (H i ⬝ᵥ witnessNu ω k) • H i) v') := fun v' ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, add_zero,
      witnessEta]
    exact good_add (good_mulConst _ (good_eval v _))
      (good_mulConst _ (good_dotProduct (H i) (fun _ ↦ good_eval v _)))
  simp only [witnessNu]
  exact good_sub (good_eval v (3 * k + 2)) (good_mulVec (K i) hvec u)

private lemma dep_socialState (A : Matrix Unit Unit ℝ) (x₀ : Unit → ℝ) (k : ℕ)
    {ω₁ ω₂ : ℕ → ℝ} (hω : ∀ m ∈ Finset.range (3 * k), ω₁ m = ω₂ m) :
    socialStateTrajectory A x₀ (witnessNu ω₁) k = socialStateTrajectory A x₀ (witnessNu ω₂) k := by
  induction k with
  | zero => simp only [socialStateTrajectory_zero]
  | succ k ih =>
    have hprev := ih fun m hm ↦ hω m (Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega))
    have hνeq : witnessNu ω₁ k = witnessNu ω₂ k :=
      funext fun _ ↦ hω (3 * k + 2) (Finset.mem_range.mpr (by omega))
    simp only [socialStateTrajectory_succ, hprev, hνeq]

private lemma dep_estimator (W : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix Unit Unit ℝ)
    (H : Matrix (Fin 2) Unit ℝ) (K : Fin 2 → Matrix Unit Unit ℝ) (x₀ : Unit → ℝ)
    (xHat₀ : Fin 2 → Unit → ℝ) (k : ℕ) {ω₁ ω₂ : ℕ → ℝ}
    (hω : ∀ m ∈ Finset.range (3 * k + 2), ω₁ m = ω₂ m) :
    witnessEst W A H K x₀ xHat₀ ω₁ k = witnessEst W A H K x₀ xHat₀ ω₂ k := by
  induction k with
  | zero => simp only [witnessEst, estimatorTrajectory_zero]
  | succ k ih =>
    have hprev := ih fun m hm ↦ hω m (Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega))
    have hxEq := dep_socialState A x₀ (k + 1) fun m hm ↦
      hω m (Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega))
    have hηEq : witnessEta ω₁ (k + 1) = witnessEta ω₂ (k + 1) :=
      funext fun i ↦ hω (3 * (k + 1) + i.1) (Finset.mem_range.mpr (by have := i.2; omega))
    simp only [witnessEst, estimatorTrajectory_succ, witnessMeas, hprev, hxEq, hηEq]

private lemma dep_noise (H : Matrix (Fin 2) Unit ℝ) (K : Fin 2 → Matrix Unit Unit ℝ)
    (k : ℕ) {ω₁ ω₂ : ℕ → ℝ} (hω : ∀ m ∈ Finset.Ico (3 * k + 2) (3 * k + 5), ω₁ m = ω₂ m) :
    stackedNoiseAttackVec H K (witnessNu ω₁ k) (witnessEta ω₁ (k + 1)) 0 =
      stackedNoiseAttackVec H K (witnessNu ω₂ k) (witnessEta ω₂ (k + 1)) 0 := by
  have hνEq : witnessNu ω₁ k = witnessNu ω₂ k :=
    funext fun _ ↦ hω (3 * k + 2) (Finset.mem_Ico.mpr (by omega))
  have hηEq : witnessEta ω₁ (k + 1) = witnessEta ω₂ (k + 1) :=
    funext fun i ↦ hω (3 * (k + 1) + i.1) (Finset.mem_Ico.mpr (by have := i.2; omega))
  rw [hνEq, hηEq]

private lemma integral_noise_eq_zero (v : ℝ≥0) (H : Matrix (Fin 2) Unit ℝ)
    (K : Fin 2 → Matrix Unit Unit ℝ) (k : ℕ) (q : Fin 2 × Unit) :
    ∫ ω, stackedNoiseAttackVec H K (witnessNu ω k) (witnessEta ω (k + 1)) 0 q ∂(gaussPi v) = 0 := by
  let M := (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ) -
    blockGainMatrix K * distributedMeasMatrix H
  let N := blockGainMatrix K * distributedNoiseMatrix H
  let νLift : (ℕ → ℝ) → Fin 2 × Unit → ℝ := fun ω p ↦ witnessNu ω k p.2
  have hfn : (fun ω ↦ stackedNoiseAttackVec H K (witnessNu ω k) (witnessEta ω (k + 1)) 0 q) =
      fun ω ↦ (M *ᵥ νLift ω) q - (N *ᵥ witnessEta ω (k + 1)) q := by
    ext ω
    have hones : onesKronVec (Fin 2) (witnessNu ω k) = νLift ω :=
      funext fun ⟨i, u⟩ ↦ onesKronVec_apply (witnessNu ω k) i u
    rw [stackedNoiseAttackVec_def, hones]
    simp only [M, N, Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero,
      Pi.zero_apply, sub_zero]
  have hνInt : ∀ p, Integrable (fun ω ↦ νLift ω p) (gaussPi v) :=
    fun _ ↦ (memLp_eval_gaussPi v _).integrable one_le_two
  have hηInt : ∀ i, Integrable (fun ω ↦ witnessEta ω (k + 1) i) (gaussPi v) :=
    fun _ ↦ (memLp_eval_gaussPi v _).integrable one_le_two
  rw [hfn, integral_sub (integrable_mulVec_apply M hνInt q) (integrable_mulVec_apply N hηInt q),
    integral_mulVec_eq_zero M hνInt (fun _ ↦ integral_eval_gaussPi v _) q,
    integral_mulVec_eq_zero N hηInt (fun _ ↦ integral_eval_gaussPi v _) q, sub_zero]

private lemma secondMomentMatrix_noise_eq (v : ℝ≥0) (H : Matrix (Fin 2) Unit ℝ)
    (K : Fin 2 → Matrix Unit Unit ℝ) (k : ℕ) :
    secondMomentMatrix (gaussPi v)
        (fun ω ↦ stackedNoiseAttackVec H K (witnessNu ω k) (witnessEta ω (k + 1)) 0) =
      attackFreeNoiseCov H K ((v : ℝ) • 1) (fun _ ↦ (v : ℝ)) := by
  refine secondMomentMatrix_stackedNoiseAttackVec_attackFree H K ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact (memLp_eval_gaussPi v _).integrable_mul (memLp_eval_gaussPi v _)
  · intro _ _; exact (memLp_eval_gaussPi v _).integrable_mul (memLp_eval_gaussPi v _)
  · intro _ _; exact (memLp_eval_gaussPi v _).integrable_mul (memLp_eval_gaussPi v _)
  · intro _ _; exact integral_eval_mul_eval_ne v (by omega)
  · ext ⟨⟩ ⟨⟩; simp only [secondMomentMatrix_apply, witnessNu]
    rw [integral_eval_mul_eval_same]; simp
  · ext j₁ j₂; simp only [secondMomentMatrix_apply, witnessEta, diagonal_apply]
    by_cases hjj : j₁ = j₂
    · subst hjj; simp only [↓reduceIte]; exact integral_eval_mul_eval_same v (3 * (k + 1) + j₁.1)
    · simp only [hjj, ↓reduceIte]
      exact integral_eval_mul_eval_ne v fun heq ↦ hjj (Fin.ext (by omega))

/-- **Joint Non-Degenerate Gaussian Probability-Space Witness for Error Covariance Recursion**:
Constructs an explicit probability space `(ℕ → ℝ, P)` using `Measure.infinitePi` of centred real
Gaussians `gaussianReal 0 v` with variance $v = 0.06 > 0$, mutually independent process noise
$\nu_k \sim \mathcal{N}(0, 0.06)$ and sensor measurement noise
$\eta_k \sim \mathcal{N}(0, 0.06 I_2)$, an unstable scalar plant $A = [1.1]$ ($|A| > 1$),
$2$-sensor observation $H = [1, 1]^\top$, row-stochastic fusion matrix
$W = \frac{1}{2} \mathbf{1}_{2\times 2}$, gains $K_0 = [\frac{1}{2}]$, $K_1 = [0]$
(satisfying $\|\overline{A}\|_2 < 1$ and $|1 - H_i K_i H_i^\top| > 0.2$), and non-zero initial
error covariance $\Xi_0 = \mathbf{1}_{2\times 2}$, verifying all hypotheses and conclusions of
`secondMomentMatrix_stackedNoiseAttackVec_attackFree` and `secondMomentMatrix_errorCovSeq` for
every time step $k \in \mathbb{N}$. -/
theorem exists_nondegenerate_gaussian_errorCovSeq :
    let v : ℝ≥0 := ⟨0.06, by norm_num⟩
    ∃ (P : Measure (ℕ → ℝ)) (W : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix Unit Unit ℝ)
      (H : Matrix (Fin 2) Unit ℝ) (K : Fin 2 → Matrix Unit Unit ℝ)
      (Q : Matrix Unit Unit ℝ) (R : Fin 2 → ℝ) (x₀ : Unit → ℝ)
      (xHat₀ : Fin 2 → Unit → ℝ) (ν : (ℕ → ℝ) → ℕ → Unit → ℝ)
      (η : (ℕ → ℝ) → ℕ → Fin 2 → ℝ) (Ξ₀ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ),
      P = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 v) ∧
      IsProbabilityMeasure P ∧
      (∀ k, HasLaw (fun ω ↦ ν ω k ()) (gaussianReal 0 v) P) ∧
      (∀ k i, HasLaw (fun ω ↦ η ω k i) (gaussianReal 0 v) P) ∧
      iIndepFun (fun t ω ↦ (ν ω t (), η ω t)) P ∧
      (∀ k, IndepFun (fun ω ↦ ν ω k ()) (fun ω ↦ η ω (k + 1)) P) ∧
      W ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      ‖errorTransitionMatrix W A H K‖ < 1 ∧
      (∀ i : Fin 2, (0.2 : ℝ) < |1 - sensorGainScalar H K i|) ∧
      Q ≠ 0 ∧ (∀ i, 0 < R i) ∧ Ξ₀ ≠ 0 ∧
      (∀ k, secondMomentMatrix P (fun ω ↦ stackedNoiseAttackVec H K (ν ω k) (η ω (k + 1)) 0) =
        attackFreeNoiseCov H K Q R) ∧
      (∀ k, secondMomentMatrix P (fun ω ↦ stackedEstimationError
        (socialStateTrajectory A x₀ (ν ω) k)
        (estimatorTrajectory W A H K xHat₀ (fun t ↦
          stackedMeasurement H (socialStateTrajectory A x₀ (ν ω) t) 0 (η ω t)) k)) =
        errorCovSeq (errorTransitionMatrix W A H K) Ξ₀ (attackFreeNoiseCov H K Q R) k) := by
  intro v
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let A : Matrix Unit Unit ℝ := (1.1 : ℝ) • 1
  let H : Matrix (Fin 2) Unit ℝ := Matrix.of fun _ _ ↦ 1
  let K : Fin 2 → Matrix Unit Unit ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) • 1 else 0
  let Q : Matrix Unit Unit ℝ := (v : ℝ) • 1
  let R : Fin 2 → ℝ := fun _ ↦ (v : ℝ)
  let x₀ : Unit → ℝ := fun _ ↦ 1
  let xHat₀ : Fin 2 → Unit → ℝ := fun _ _ ↦ 0
  let Ξ₀ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ := onesMatrix (Fin 2 × Unit)
  obtain ⟨hW, _, _, hAbar, hGain, _, _⟩ := errata_sigma_norm_additivity_counterexample
  have hW' : W ∈ Matrix.rowStochastic ℝ (Fin 2) := hW
  have hQne : Q ≠ 0 := fun h ↦ by
    have h00 : (v : ℝ) = 0 := by simpa [Q] using congrFun (congrFun h ()) ()
    change (0.06 : ℝ) = 0 at h00; norm_num at h00
  have hRpos : ∀ i, 0 < R i := fun _ ↦ by change (0 : ℝ) < 0.06; norm_num
  have hΞne : Ξ₀ ≠ 0 := fun h ↦ by
    have h00 : (1 : ℝ) = 0 := by simpa [Ξ₀] using congrFun (congrFun h (0, ())) (0, ())
    exact one_ne_zero h00
  have hStepIndep : ∀ k,
      IndepFun (fun ω ↦ witnessNu ω k ()) (fun ω ↦ witnessEta ω (k + 1)) (gaussPi v) :=
    fun k ↦ ((iIndepFun_blocks_gaussPi v).indepFun (Nat.ne_of_lt (Nat.lt_succ_self k))).comp
      measurable_fst measurable_snd
  have hErrCov : ∀ k,
      secondMomentMatrix (gaussPi v) (fun ω ↦ stackedEstimationError
        (socialStateTrajectory A x₀ (witnessNu ω) k) (witnessEst W A H K x₀ xHat₀ ω k)) =
        errorCovSeq (errorTransitionMatrix W A H K) Ξ₀ (attackFreeNoiseCov H K Q R) k := by
    refine secondMomentMatrix_errorCovSeq hW' A H K (fun _ ↦ x₀) (fun _ ↦ xHat₀) witnessNu 0
      witnessEta Ξ₀ (attackFreeNoiseCov H K Q R) ?_ ?_ ?_ ?_ ?_
      (secondMomentMatrix_noise_eq v H K)
    · ext ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
      simp only [secondMomentMatrix_apply, stackedEstimationError_apply, x₀, xHat₀, Ξ₀,
        onesMatrix_apply, sub_zero, mul_one, integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one]
    · intro k p q; exact (error_good v W A H K x₀ xHat₀ k p).1.integrable_mul
        (error_good v W A H K x₀ xHat₀ k q).1
    · intro k p q; exact (noise_good v H K k p).1.integrable_mul (noise_good v H K k q).1
    · intro k p q
      exact (error_good v W A H K x₀ xHat₀ k p).1.integrable_mul (noise_good v H K k q).1
    · intro k p q; simp only [Pi.zero_apply]
      change ∫ ω, stackedEstimationError (socialStateTrajectory A x₀ (witnessNu ω) k)
          (witnessEst W A H K x₀ xHat₀ ω k) p *
          stackedNoiseAttackVec H K (witnessNu ω k) (witnessEta ω (k + 1)) 0 q ∂(gaussPi v) = 0
      have hDisj : Disjoint (Finset.range (3 * k + 2)) (Finset.Ico (3 * k + 2) (3 * k + 5)) :=
        Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
          rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega
      have hEM := (error_good v W A H K x₀ xHat₀ k p).2
      have hNM := (noise_good v H K k q).2
      have hind := indepFun_of_dependsOn v hDisj hEM hNM
        (fun ω₁ ω₂ hω ↦ by
          rw [dep_socialState A x₀ k fun m hm ↦ hω m (Finset.mem_range.mpr
                (by rw [Finset.mem_range] at hm; omega)),
              dep_estimator W A H K x₀ xHat₀ k hω])
        (fun ω₁ ω₂ hω ↦ by rw [dep_noise H K k hω])
      rw [hind.integral_fun_mul_eq_mul_integral hEM.aestronglyMeasurable hNM.aestronglyMeasurable,
        integral_noise_eq_zero v H K k q, mul_zero]
  exact ⟨gaussPi v, W, A, H, K, Q, R, x₀, xHat₀, witnessNu, witnessEta, Ξ₀,
    rfl, instIsProbabilityMeasureGaussPi v, fun k ↦ hasLaw_eval_gaussPi v (3 * k + 2),
    fun k i ↦ hasLaw_eval_gaussPi v (3 * k + i.1), iIndepFun_blocks_gaussPi v, hStepIndep,
    hW', hAbar, hGain, hQne, hRpos, hΞne, secondMomentMatrix_noise_eq v H K, hErrCov⟩

end GaussianWitness

end Papers.arxiv_2105_10639
