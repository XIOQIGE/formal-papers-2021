module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11205.KantorovichRubinstein
public import Papers.arxiv_2104_11205.Preorders
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Section 2.2 (Direct Sum Duality) and Section 7.1: Anscombe–Aumann Acts

Formalizes the finite direct sum duality of Section 2.2 (`main.tex:462-489`) and Section 7.1
(`main.tex:1610-1657`) of Ok & Weaver, *Lipschitz Bernoulli utility functions* (`arXiv:2104.11205`)
under standard Lean axioms (Section 7.2 continues in `ProbabilisticSophistication.lean`):

- **Section 2.2** (`main.tex:462-489`): `krPiDualEquiv`, `krPiDualEquiv_apply`,
  `krPiDualEquiv_symm_apply`, and `exists_lipZero_family_of_strongDual_piLp`.
- **Section 7.1** (Theorem 7.1, eq. (24), `main.tex:1612-1657`): `Act`, `actW1Dist`, `actMix`,
  `actDiffKR`, `IsActWeaklyAffine`, `IsActAffine`, `act_basiclemma_left`, `act_basiclemma_both`,
  `IsActLipschitz`, `IsActLipZeroMultiUtility`, `actConeOfPreorder`, and Theorem 7.1
  (`act_expected_lipschitz_multi_utility_iff`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open OptimalTransport (LipZero)
open TauCeti (WassersteinSpace)
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2104_11205

/-! ### 1. Section 2.2: Finite direct sum duality (`main.tex:462-489`) -/

section DirectSumDuality

private def piLpSingleLi {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (i : I) : E i →ₗᵢ[ℝ] PiLp 1 E where
  toFun v := PiLp.single 1 i v
  map_add' _ _ := PiLp.single_add 1 i
  map_smul' c v := by
    apply PiLp.ext
    intro j
    rw [PiLp.smul_apply]
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [PiLp.single_eq_of_ne _ hji]
  norm_map' v := PiLp.norm_single 1 E i v

private theorem sum_piLpSingle {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (μ : PiLp 1 E) : ∑ i : I, PiLp.single 1 i (μ i) = μ := by
  apply PiLp.ext
  intro j
  change (PiLp.projₗ (𝕜 := ℝ) 1 E j) (∑ i : I, PiLp.single 1 i (μ i)) = μ j
  rw [map_sum]
  simp only [PiLp.projₗ_apply]
  rw [Fintype.sum_eq_single j]
  · exact PiLp.single_eq_same 1 j (μ j)
  · intro i hij
    exact PiLp.single_eq_of_ne 1 hij.symm (μ i)

private def piLpOneDualMap {I : Type*} [Fintype I]
    (E : I → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (g : PiLp ⊤ (fun i : I ↦ StrongDual ℝ (E i))) : StrongDual ℝ (PiLp 1 E) :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ ∑ i : I, g i (μ i)
      map_add' := fun μ ν ↦ by
        simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c μ ↦ by
        simp only [PiLp.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
    ‖g‖ fun μ ↦ by
      rw [Real.norm_eq_abs, PiLp.norm_eq_of_L1, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      calc |g i (μ i)| = ‖g i (μ i)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g i‖ * ‖μ i‖ := (g i).le_opNorm (μ i)
        _ ≤ ‖g‖ * ‖μ i‖ := mul_le_mul_of_nonneg_right (PiLp.norm_apply_le g i) (norm_nonneg _)

private theorem norm_piLpOneDualMap_le {I : Type*} [Fintype I]
    (E : I → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (g : PiLp ⊤ (fun i : I ↦ StrongDual ℝ (E i))) : ‖piLpOneDualMap E g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun μ ↦ ?_
  change |∑ i : I, g i (μ i)| ≤ ‖g‖ * ‖μ‖
  rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  calc |g i (μ i)| = ‖g i (μ i)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖g i‖ * ‖μ i‖ := (g i).le_opNorm (μ i)
    _ ≤ ‖g‖ * ‖μ i‖ := mul_le_mul_of_nonneg_right (PiLp.norm_apply_le g i) (norm_nonneg _)

private def piLpOneDualEquiv {I : Type*} [Fintype I]
    (E : I → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] :
    StrongDual ℝ (PiLp 1 E) ≃ₗᵢ[ℝ] PiLp ⊤ (fun i : I ↦ StrongDual ℝ (E i)) :=
  let _ : DecidableEq I := Classical.decEq I
  { toFun := fun Φ ↦ WithLp.toLp ⊤ (fun i ↦ Φ.comp (piLpSingleLi E i).toContinuousLinearMap)
    invFun := piLpOneDualMap E
    map_add' := fun Φ₁ Φ₂ ↦ by
      apply PiLp.ext; intro i; ext v
      simp [PiLp.add_apply]
    map_smul' := fun c Φ ↦ by
      apply PiLp.ext; intro i; ext v
      simp [PiLp.smul_apply]
    left_inv := fun Φ ↦ by
      ext μ
      change ∑ i : I, Φ (PiLp.single 1 i (μ i)) = Φ μ
      rw [← map_sum, sum_piLpSingle]
    right_inv := fun g ↦ by
      apply PiLp.ext; intro i; ext v
      change ∑ j : I, g j ((PiLp.single 1 i v) j) = g i v
      rw [Fintype.sum_eq_single i]
      · simp
      · intro j hji
        simp [PiLp.single_eq_of_ne 1 hji]
    norm_map' := fun Φ ↦ by
      refine le_antisymm ?_ ?_
      · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (norm_nonneg Φ)]
        intro i
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun v ↦ ?_
        simpa [piLpSingleLi, PiLp.norm_single] using Φ.le_opNorm (PiLp.single 1 i v)
      · have hleft :
            piLpOneDualMap E
              (WithLp.toLp ⊤ (fun i ↦ Φ.comp (piLpSingleLi E i).toContinuousLinearMap)) = Φ := by
          ext μ
          change ∑ i : I, Φ (PiLp.single 1 i (μ i)) = Φ μ
          rw [← map_sum, sum_piLpSingle]
        simpa [hleft] using norm_piLpOneDualMap_le E
          (WithLp.toLp ⊤ (fun i ↦ Φ.comp (piLpSingleLi E i).toContinuousLinearMap)) }

/-- For a finite family of pointed separable Borel metric spaces `(X i, e i)`, the continuous
dual of the $\ell^1$-direct sum `PiLp 1 (fun i ↦ KRSpace (X i))` is isometrically linearly
isomorphic to the $\ell^\infty$-direct sum
`PiLp ⊤ (fun i ↦ OptimalTransport.LipZero (X i) (e i))`. -/
def krPiDualEquiv {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (e : ∀ i, X i) :
    StrongDual ℝ (PiLp 1 (fun i : I ↦ KRSpace (X i))) ≃ₗᵢ[ℝ]
      PiLp ⊤ (fun i : I ↦ OptimalTransport.LipZero (X i) (e i)) :=
  (piLpOneDualEquiv (fun i : I ↦ KRSpace (X i))).trans
    (LinearIsometryEquiv.piLpCongrRight ⊤ fun i ↦ krDualEquiv (e i))

@[simp]
theorem krPiDualEquiv_symm_apply {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (e : ∀ i, X i) (f : PiLp ⊤ (fun i : I ↦ OptimalTransport.LipZero (X i) (e i)))
    (μ : PiLp 1 (fun i : I ↦ KRSpace (X i))) :
    (krPiDualEquiv e).symm f μ = ∑ i : I, krIntegral (μ i) (f i) := by
  change piLpOneDualMap (fun i : I ↦ KRSpace (X i))
    (WithLp.toLp ⊤ (fun i ↦ (krDualEquiv (e i)).symm (f i))) μ = _
  change ∑ i : I, (krDualEquiv (e i)).symm (f i) (μ i) = _
  simp only [krDualEquiv_symm_apply]

@[simp]
theorem krPiDualEquiv_apply {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (e : ∀ i, X i) (Φ : StrongDual ℝ (PiLp 1 (fun i : I ↦ KRSpace (X i))))
    (i : I) (x : X i) :
    (krPiDualEquiv e Φ) i x =
      Φ (PiLp.single 1 i (pDiffKR (diracDeltaOne x) (diracDeltaOne (e i)))) := by
  change krDualEquiv (e i) ((piLpOneDualEquiv (fun j : I ↦ KRSpace (X j)) Φ) i) x = _
  rw [krDualEquiv_apply]
  change Φ (@PiLp.single 1 I (fun j : I ↦ KRSpace (X j)) (Classical.decEq I) _ i
    (pDiffKR (diracDeltaOne x) (diracDeltaOne (e i)))) = _
  congr 1
  rw [show Classical.decEq I = ‹DecidableEq I› from Subsingleton.elim _ _]

theorem krPiDualEquiv_symm_apply_pDiffKR {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (e : ∀ i, X i) (f : PiLp ⊤ (fun i : I ↦ OptimalTransport.LipZero (X i) (e i)))
    (p q : ∀ i, TauCeti.WassersteinSpace 1 (X i)) :
    (krPiDualEquiv e).symm f (WithLp.toLp 1 (fun i ↦ pDiffKR (p i) (q i))) =
      ∑ i : I, (∫ x, f i x ∂(deltaOneMeasure (p i)) -
        ∫ x, f i x ∂(deltaOneMeasure (q i))) := by
  rw [krPiDualEquiv_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [krIntegral_pDiffKR_lipZero]

/-- Specialization of finite direct sum duality to identical factors `X i = X`, `e i = e`. -/
theorem exists_lipZero_family_of_strongDual_piLp {I : Type*} [Fintype I]
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (e : X)
    (Φ : StrongDual ℝ (PiLp 1 (fun _ : I ↦ KRSpace X))) :
    ∃ f : I → OptimalTransport.LipZero X e,
      ‖WithLp.toLp ⊤ f‖ = ‖Φ‖ ∧
        ∀ μ : PiLp 1 (fun _ : I ↦ KRSpace X), Φ μ = ∑ i : I, krIntegral (μ i) (f i) := by
  let g := krPiDualEquiv (fun _ : I ↦ e) Φ
  refine ⟨fun i ↦ g i, ?_, fun μ ↦ ?_⟩
  · have hge : WithLp.toLp ⊤ (fun i ↦ g i) = g := PiLp.ext fun _ ↦ rfl
    rw [hge]
    exact (krPiDualEquiv (fun _ : I ↦ e)).norm_map Φ
  · calc Φ μ = (krPiDualEquiv (fun _ : I ↦ e)).symm g μ := by
          rw [(krPiDualEquiv (fun _ : I ↦ e)).symm_apply_apply]
      _ = ∑ i : I, krIntegral (μ i) (g i) := krPiDualEquiv_symm_apply _ g μ

end DirectSumDuality

/-! ### 2. Section 7.1: Anscombe–Aumann acts and Theorem 7.1 (eq. (24)) -/

section AnscombeAumannFramework

/-- An Anscombe–Aumann act on state space `Ω` with prize space `X`: a map from `Ω` into
`TauCeti.WassersteinSpace 1 X`. -/
abbrev Act (Ω X : Type*) [MetricSpace X] [MeasurableSpace X] : Type _ :=
  Ω → TauCeti.WassersteinSpace 1 X

section ActMixAndDist

variable {Ω X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Product $W_1$-distance on Anscombe–Aumann acts: `∑ ω : Ω, w1Dist (f ω) (g ω)`. -/
def actW1Dist [Fintype Ω] (f g : Act Ω X) : ℝ := ∑ ω : Ω, w1Dist (f ω) (g ω)

theorem actW1Dist_def [Fintype Ω] (f g : Act Ω X) :
    actW1Dist f g = ∑ ω : Ω, w1Dist (f ω) (g ω) := by rw [actW1Dist]

theorem actW1Dist_nonneg [Fintype Ω] (f g : Act Ω X) : 0 ≤ actW1Dist f g :=
  Finset.sum_nonneg fun ω _ ↦ w1Dist_nonneg (f ω) (g ω)

@[simp]
theorem actW1Dist_self [Fintype Ω] [SecondCountableTopology X] [BorelSpace X] (f : Act Ω X) :
    actW1Dist f f = 0 := by
  simp [actW1Dist_def]

theorem actW1Dist_comm [Fintype Ω] [SecondCountableTopology X] [BorelSpace X] (f g : Act Ω X) :
    actW1Dist f g = actW1Dist g f := by
  rw [actW1Dist_def, actW1Dist_def]
  exact Finset.sum_congr rfl fun ω _ ↦ w1Dist_comm (f ω) (g ω)

theorem actW1Dist_triangle [Fintype Ω] [SecondCountableTopology X] [BorelSpace X]
    (f g h : Act Ω X) : actW1Dist f h ≤ actW1Dist f g + actW1Dist g h := by
  rw [actW1Dist_def, actW1Dist_def, actW1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ ↦ w1Dist_triangle (f ω) (g ω) (h ω)

section ActMix

variable [OpensMeasurableSpace X]

/-- Statewise convex mixture `f ⊕_t g` of two Anscombe–Aumann acts. -/
def actMix (f g : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Act Ω X :=
  fun ω ↦ mix (f ω) (g ω) ht0 ht1

theorem actMix_def (f g : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    actMix f g ht0 ht1 = fun ω ↦ mix (f ω) (g ω) ht0 ht1 := by
  ext1 ω; rw [actMix]

@[simp]
theorem actMix_apply (f g : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ω : Ω) :
    actMix f g ht0 ht1 ω = mix (f ω) (g ω) ht0 ht1 := by rw [actMix]

theorem actMix_eq_actMix_of_params (f g : Act Ω X) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hab : a = b) :
    actMix f g ha0 ha1 = actMix f g hb0 hb1 := by
  subst hab; rfl

@[simp]
theorem actMix_zero (f g : Act Ω X) : actMix f g le_rfl zero_le_one = f := by
  ext1 ω; simp [actMix_apply]

@[simp]
theorem actMix_one (f g : Act Ω X) : actMix f g zero_le_one le_rfl = g := by
  ext1 ω; simp [actMix_apply]

@[simp]
theorem actMix_self (f : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    actMix f f ht0 ht1 = f := by
  ext1 ω; simp [actMix_apply]

theorem actMix_comm (f g : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    actMix f g ht0 ht1 = actMix g f (sub_nonneg.2 ht1) (sub_le_self 1 ht0) := by
  ext1 ω; exact mix_comm (f ω) (g ω) ht0 ht1

end ActMix

theorem actW1Dist_mix_le [Fintype Ω] [SecondCountableTopology X] [BorelSpace X]
    (f f' g g' : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    actW1Dist (actMix f f' ht0 ht1) (actMix g g' ht0 ht1) ≤
      (1 - t) * actW1Dist f g + t * actW1Dist f' g' := by
  rw [actW1Dist_def, actW1Dist_def, actW1Dist_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ ↦ by
    simpa [actMix_apply] using w1Dist_mix_le (f ω) (f' ω) (g ω) (g' ω) ht0 ht1

theorem actW1Dist_mix_left [Fintype Ω] [SecondCountableTopology X] [BorelSpace X]
    (f g h : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    actW1Dist (actMix f h ht0 ht1) (actMix g h ht0 ht1) = (1 - t) * actW1Dist f g := by
  rw [actW1Dist_def, actW1Dist_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    simpa [actMix_apply] using w1Dist_mix_left (f ω) (g ω) (h ω) ht0 ht1

end ActMixAndDist

section ActKR

variable {Ω X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Difference `f - g` of two Anscombe–Aumann acts in `PiLp 1 (fun _ : Ω ↦ KRSpace X)`. -/
def actDiffKR (f g : Act Ω X) : PiLp 1 (fun _ : Ω ↦ KRSpace X) :=
  WithLp.toLp 1 (fun ω ↦ pDiffKR (f ω) (g ω))

theorem actDiffKR_def (f g : Act Ω X) :
    actDiffKR f g = WithLp.toLp 1 (fun ω ↦ pDiffKR (f ω) (g ω)) := by rw [actDiffKR]

@[simp]
theorem actDiffKR_apply (f g : Act Ω X) (ω : Ω) :
    actDiffKR f g ω = pDiffKR (f ω) (g ω) := by rw [actDiffKR_def]

@[simp]
theorem actDiffKR_self (f : Act Ω X) : actDiffKR f f = 0 := by
  apply PiLp.ext; intro ω
  rw [actDiffKR_apply, WithLp.ofLp_zero, Pi.zero_apply, pDiffKR_self]

theorem actDiffKR_neg (f g : Act Ω X) : -actDiffKR f g = actDiffKR g f := by
  apply PiLp.ext; intro ω
  rw [WithLp.ofLp_neg, Pi.neg_apply, actDiffKR_apply, actDiffKR_apply, pDiffKR_neg]

theorem actDiffKR_add_actDiffKR (f g h : Act Ω X) :
    actDiffKR f g + actDiffKR g h = actDiffKR f h := by
  apply PiLp.ext; intro ω
  rw [WithLp.ofLp_add, Pi.add_apply, actDiffKR_apply, actDiffKR_apply, actDiffKR_apply,
    pDiffKR_add_pDiffKR]

private theorem pDiffKR_mix_act (p₁ p₂ q₁ q₂ : TauCeti.WassersteinSpace 1 X) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pDiffKR (mix p₁ p₂ ht0 ht1) (mix q₁ q₂ ht0 ht1) =
      (1 - t) • pDiffKR p₁ q₁ + t • pDiffKR p₂ q₂ := by
  apply KRSpace.toSignedMeasure_injective
  ext s hs
  simp only [toSignedMeasure_pDiffKR, toSignedMeasure_add, toSignedMeasure_smul,
    sub_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.toSignedMeasure_apply_measurable hs]
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have hmix_real (m₁ m₂ : TauCeti.WassersteinSpace 1 X) :
      (deltaOneMeasure (mix m₁ m₂ ht0 ht1)).real s =
        (1 - t) * (deltaOneMeasure m₁).real s + t * (deltaOneMeasure m₂).real s := by
    rw [measureReal_def, deltaOneMeasure_mix, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1t,
      ENNReal.toReal_ofReal ht0, measureReal_def, measureReal_def]
  rw [hmix_real p₁ p₂, hmix_real q₁ q₂]
  ring

theorem actDiffKR_mix (f₁ f₂ g₁ g₂ : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    actDiffKR (actMix f₁ f₂ ht0 ht1) (actMix g₁ g₂ ht0 ht1) =
      (1 - t) • actDiffKR f₁ g₁ + t • actDiffKR f₂ g₂ := by
  apply PiLp.ext
  intro ω
  rw [actDiffKR_apply, actMix_apply, actMix_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    actDiffKR_apply, actDiffKR_apply]
  exact pDiffKR_mix_act (f₁ ω) (f₂ ω) (g₁ ω) (g₂ ω) ht0 ht1

end ActKR

section ActKRBorel

variable {Ω X : Type*} [MetricSpace X] [MeasurableSpace X]

theorem norm_actDiffKR_eq_actW1Dist [Fintype Ω] [SecondCountableTopology X] [BorelSpace X]
    (f g : Act Ω X) : ‖actDiffKR f g‖ = actW1Dist f g := by
  rw [PiLp.norm_eq_of_L1, actW1Dist_def]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [actDiffKR_apply, norm_pDiffKR_eq_w1Dist]

theorem norm_smul_actDiffKR [Fintype Ω] [SecondCountableTopology X] [BorelSpace X] {α : ℝ}
    (hα : 0 ≤ α) (f g : Act Ω X) : ‖α • actDiffKR f g‖ = α * actW1Dist f g := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, norm_actDiffKR_eq_actW1Dist]

private theorem exists_pos_smul_actDiffKR [Finite Ω] [Nonempty X] [BorelSpace X]
    (μ : PiLp 1 (fun _ : Ω ↦ KRSpace X)) :
    ∃ (α : ℝ) (f g : Act Ω X), 0 < α ∧ μ = α • actDiffKR f g := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hcoord : ∀ ω : Ω, ∃ (a : ℝ) (p q : TauCeti.WassersteinSpace 1 X),
      0 ≤ a ∧ μ ω = a • pDiffKR p q :=
    fun ω ↦ exists_nonneg_smul_pDiffKR (μ ω)
  choose a p q ha hμ using hcoord
  let M : ℝ := 1 + ∑ ω : Ω, a ω
  have hsum_nn : 0 ≤ ∑ ω : Ω, a ω := Finset.sum_nonneg fun ω _ ↦ ha ω
  have hM_pos : 0 < M := by linarith
  have ht0 (ω : Ω) : 0 ≤ a ω / M := div_nonneg (ha ω) hM_pos.le
  have ht1 (ω : Ω) : a ω / M ≤ 1 := by
    refine div_le_one_of_le₀ ?_ hM_pos.le
    have hle : a ω ≤ ∑ ν : Ω, a ν :=
      Finset.single_le_sum (fun ν _ ↦ ha ν) (Finset.mem_univ ω)
    linarith
  let f : Act Ω X := fun ω ↦ mix (q ω) (p ω) (ht0 ω) (ht1 ω)
  let g : Act Ω X := q
  refine ⟨M, f, g, hM_pos, PiLp.ext fun ω ↦ ?_⟩
  rw [PiLp.smul_apply, actDiffKR_apply, hμ ω]
  have hmix : pDiffKR (f ω) (g ω) = (a ω / M) • pDiffKR (p ω) (q ω) := by
    have hm := pDiffKR_mix_act (q ω) (p ω) (q ω) (q ω) (ht0 ω) (ht1 ω)
    rw [mix_self, pDiffKR_self, smul_zero, zero_add] at hm
    exact hm
  rw [hmix, smul_smul, mul_div_cancel₀ _ hM_pos.ne']

theorem exists_nonneg_smul_actDiffKR [Finite Ω] [Nonempty X] [BorelSpace X]
    (μ : PiLp 1 (fun _ : Ω ↦ KRSpace X)) :
    ∃ (α : ℝ) (f g : Act Ω X), 0 ≤ α ∧ μ = α • actDiffKR f g :=
  let ⟨α, f, g, hα, heq⟩ := exists_pos_smul_actDiffKR μ
  ⟨α, f, g, hα.le, heq⟩

end ActKRBorel

section ActPreorderDefs

variable {Ω X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Weak affinity of a relation `r` on Anscombe–Aumann acts `Act Ω X`. -/
def IsActWeaklyAffine (r : Act Ω X → Act Ω X → Prop) : Prop :=
  ∀ (f g h : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
    r f g → r (actMix f h ht0 ht1.le) (actMix g h ht0 ht1.le)

theorem isActWeaklyAffine_def (r : Act Ω X → Act Ω X → Prop) :
    IsActWeaklyAffine r = (∀ (f g h : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
      r f g → r (actMix f h ht0 ht1.le) (actMix g h ht0 ht1.le)) := by
  rw [IsActWeaklyAffine]

@[simp]
theorem isActWeaklyAffine_iff (r : Act Ω X → Act Ω X → Prop) :
    IsActWeaklyAffine r ↔ ∀ (f g h : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
      r f g → r (actMix f h ht0 ht1.le) (actMix g h ht0 ht1.le) := by
  rw [IsActWeaklyAffine]

/-- Affinity of a relation `r` on Anscombe–Aumann acts `Act Ω X`. -/
def IsActAffine (r : Act Ω X → Act Ω X → Prop) : Prop :=
  ∀ (f g h : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
    r f g ↔ r (actMix f h ht0 ht1.le) (actMix g h ht0 ht1.le)

theorem isActAffine_def (r : Act Ω X → Act Ω X → Prop) :
    IsActAffine r = (∀ (f g h : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
      r f g ↔ r (actMix f h ht0 ht1.le) (actMix g h ht0 ht1.le)) := by
  rw [IsActAffine]

@[simp]
theorem isActAffine_iff (r : Act Ω X → Act Ω X → Prop) :
    IsActAffine r ↔ ∀ (f g h : Act Ω X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
      r f g ↔ r (actMix f h ht0 ht1.le) (actMix g h ht0 ht1.le) := by
  rw [IsActAffine]

theorem IsActAffine.isActWeaklyAffine {r : Act Ω X → Act Ω X → Prop}
    (h : IsActAffine r) : IsActWeaklyAffine r :=
  fun f g z _ ht0 ht1 hfg ↦ (h f g z ht0 ht1).1 hfg

theorem IsActWeaklyAffine.equivPart {r : Act Ω X → Act Ω X → Prop}
    (h : IsActWeaklyAffine r) : IsActWeaklyAffine (EquivPart r) :=
  fun f g z _ ht0 ht1 hfg ↦ by
    rw [equivPart_apply] at hfg ⊢
    exact ⟨h f g z ht0 ht1 hfg.1, h g f z ht0 ht1 hfg.2⟩

theorem IsActAffine.equivPart {r : Act Ω X → Act Ω X → Prop}
    (h : IsActAffine r) : IsActAffine (EquivPart r) :=
  fun f g z _ ht0 ht1 ↦ by
    rw [equivPart_apply, equivPart_apply]
    exact and_congr (h f g z ht0 ht1) (h g f z ht0 ht1)

theorem IsActAffine.strictPart {r : Act Ω X → Act Ω X → Prop}
    (h : IsActAffine r) : IsActAffine (StrictPart r) :=
  fun f g z _ ht0 ht1 ↦ by
    rw [strictPart_apply, strictPart_apply]
    exact and_congr (h f g z ht0 ht1) (not_congr (h g f z ht0 ht1))

/-- Left-hand mixture monotonicity for weakly affine preorders on Anscombe–Aumann acts. -/
theorem act_basiclemma_left {r : Act Ω X → Act Ω X → Prop}
    (hpre : IsPreorder (Act Ω X) r) (hwa : IsActWeaklyAffine r)
    {f g z : Act Ω X} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hfg : r f g) :
    r (actMix z f ht0 ht1) (actMix z g ht0 ht1) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa [actMix_eq_actMix_of_params z f le_rfl zero_le_one le_rfl zero_le_one rfl,
      actMix_eq_actMix_of_params z g le_rfl zero_le_one le_rfl zero_le_one rfl] using hpre.refl z
  · rw [actMix_comm z f ht0 ht1, actMix_comm z g ht0 ht1]
    exact hwa f g z (sub_nonneg.2 ht1) (sub_lt_self 1 ht_pos) hfg

/-- Two-sided mixture monotonicity for weakly affine preorders on Anscombe–Aumann acts. -/
theorem act_basiclemma_both {r : Act Ω X → Act Ω X → Prop}
    (hpre : IsPreorder (Act Ω X) r) (hwa : IsActWeaklyAffine r)
    {f f' g g' : Act Ω X} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hfg : r f g) (hfg' : r f' g') :
    r (actMix f f' ht0 ht1) (actMix g g' ht0 ht1) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa [actMix_eq_actMix_of_params f f' ht0 le_rfl zero_le_one le_rfl rfl,
      actMix_eq_actMix_of_params g g' ht0 le_rfl zero_le_one le_rfl rfl] using hfg'
  · exact hpre.trans _ _ _ (hwa f g f' ht0 ht_lt hfg)
      (act_basiclemma_left hpre hwa ht0 ht1 hfg')

/-- Lipschitz condition for a relation `r` on Anscombe–Aumann acts. -/
def IsActLipschitz [Fintype Ω] (r : Act Ω X → Act Ω X → Prop) : Prop :=
  ∀ f g : Act Ω X, ¬ r g f →
    ∃ K : ℝ, 0 < K ∧ ∀ (f' g' : Act Ω X) {t : ℝ}
      (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      t < K / (K + actW1Dist f' g') →
        ¬ r (actMix g g' ht0 ht1) (actMix f f' ht0 ht1)

theorem isActLipschitz_def [Fintype Ω] (r : Act Ω X → Act Ω X → Prop) :
    IsActLipschitz r =
      (∀ f g : Act Ω X, ¬ r g f →
        ∃ K : ℝ, 0 < K ∧ ∀ (f' g' : Act Ω X) {t : ℝ}
          (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          t < K / (K + actW1Dist f' g') →
            ¬ r (actMix g g' ht0 ht1) (actMix f f' ht0 ht1)) := by
  rw [IsActLipschitz]

@[simp]
theorem isActLipschitz_iff [Fintype Ω] (r : Act Ω X → Act Ω X → Prop) :
    IsActLipschitz r ↔
      ∀ f g : Act Ω X, ¬ r g f →
        ∃ K : ℝ, 0 < K ∧ ∀ (f' g' : Act Ω X) {t : ℝ}
          (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          t < K / (K + actW1Dist f' g') →
            ¬ r (actMix g g' ht0 ht1) (actMix f f' ht0 ht1) := by
  rw [IsActLipschitz]

/-- State-dependent Lipschitz Bernoulli multi-utility representation on Anscombe–Aumann acts. -/
def IsActLipZeroMultiUtility [Fintype Ω] {e : X} (r : Act Ω X → Act Ω X → Prop)
    (𝕌 : Set (Ω → OptimalTransport.LipZero X e)) : Prop :=
  ∀ f g : Act Ω X, r f g ↔
    ∀ u ∈ 𝕌, ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (f ω)) ≥
      ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (g ω))

omit [OpensMeasurableSpace X] in
theorem isActLipZeroMultiUtility_def [Fintype Ω] {e : X} (r : Act Ω X → Act Ω X → Prop)
    (𝕌 : Set (Ω → OptimalTransport.LipZero X e)) :
    IsActLipZeroMultiUtility r 𝕌 =
      (∀ f g : Act Ω X, r f g ↔
        ∀ u ∈ 𝕌, ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (f ω)) ≥
          ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (g ω))) := by
  rw [IsActLipZeroMultiUtility]

omit [OpensMeasurableSpace X] in
@[simp]
theorem isActLipZeroMultiUtility_iff [Fintype Ω] {e : X} (r : Act Ω X → Act Ω X → Prop)
    (𝕌 : Set (Ω → OptimalTransport.LipZero X e)) :
    IsActLipZeroMultiUtility r 𝕌 ↔
      ∀ f g : Act Ω X, r f g ↔
        ∀ u ∈ 𝕌, ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (f ω)) ≥
          ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (g ω)) := by
  rw [IsActLipZeroMultiUtility]

end ActPreorderDefs

section ActCone

variable {Ω X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Positive cone in `PiLp 1 (fun _ : Ω ↦ KRSpace X)` generated by differences `actDiffKR f g`
with `r f g`. -/
def actConeOfPreorder (r : Act Ω X → Act Ω X → Prop) :
    Set (PiLp 1 (fun _ : Ω ↦ KRSpace X)) :=
  {μ | ∃ (α : ℝ), 0 ≤ α ∧ ∃ f g : Act Ω X, r f g ∧ μ = α • actDiffKR f g}

theorem actConeOfPreorder_def (r : Act Ω X → Act Ω X → Prop) :
    actConeOfPreorder r =
      {μ | ∃ (α : ℝ), 0 ≤ α ∧ ∃ f g : Act Ω X, r f g ∧ μ = α • actDiffKR f g} := by
  rw [actConeOfPreorder]

@[simp]
theorem mem_actConeOfPreorder_iff (r : Act Ω X → Act Ω X → Prop)
    (μ : PiLp 1 (fun _ : Ω ↦ KRSpace X)) :
    μ ∈ actConeOfPreorder r ↔
      ∃ (α : ℝ), 0 ≤ α ∧ ∃ f g : Act Ω X, r f g ∧ μ = α • actDiffKR f g := by
  rw [actConeOfPreorder]; rfl

theorem zero_mem_actConeOfPreorder [Nonempty X] {r : Act Ω X → Act Ω X → Prop}
    (hpre : IsPreorder (Act Ω X) r) :
    (0 : PiLp 1 (fun _ : Ω ↦ KRSpace X)) ∈ actConeOfPreorder r := by
  obtain ⟨e⟩ := ‹Nonempty X›
  let f₀ : Act Ω X := fun _ ↦ diracDeltaOne e
  exact ⟨0, le_rfl, f₀, f₀, hpre.refl f₀, by simp⟩

theorem smul_mem_actConeOfPreorder {r : Act Ω X → Act Ω X → Prop} {c : ℝ} (hc : 0 ≤ c)
    {μ : PiLp 1 (fun _ : Ω ↦ KRSpace X)} (hμ : μ ∈ actConeOfPreorder r) :
    c • μ ∈ actConeOfPreorder r := by
  rw [mem_actConeOfPreorder_iff] at hμ ⊢
  obtain ⟨α, hα, f, g, hfg, rfl⟩ := hμ
  exact ⟨c * α, mul_nonneg hc hα, f, g, hfg, by rw [smul_smul]⟩

theorem actDiffKR_mem_actConeOfPreorder {r : Act Ω X → Act Ω X → Prop}
    {f g : Act Ω X} (hfg : r f g) :
    actDiffKR f g ∈ actConeOfPreorder r :=
  ⟨1, zero_le_one, f, g, hfg, by simp⟩

theorem add_mem_actConeOfPreorder {r : Act Ω X → Act Ω X → Prop}
    (hpre : IsPreorder (Act Ω X) r) (hwa : IsActWeaklyAffine r)
    {μ₁ μ₂ : PiLp 1 (fun _ : Ω ↦ KRSpace X)}
    (h₁ : μ₁ ∈ actConeOfPreorder r) (h₂ : μ₂ ∈ actConeOfPreorder r) :
    μ₁ + μ₂ ∈ actConeOfPreorder r := by
  rw [mem_actConeOfPreorder_iff] at h₁ h₂
  obtain ⟨α₁, hα₁, f₁, g₁, hfg₁, rfl⟩ := h₁
  obtain ⟨α₂, hα₂, f₂, g₂, hfg₂, rfl⟩ := h₂
  rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
  · rw [zero_smul, zero_add]
    exact ⟨α₂, hα₂, f₂, g₂, hfg₂, rfl⟩
  rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
  · rw [zero_smul, add_zero]
    exact ⟨α₁, hα₁, f₁, g₁, hfg₁, rfl⟩
  have hα_pos : 0 < α₁ + α₂ := add_pos hα₁_pos hα₂_pos
  set t : ℝ := α₂ / (α₁ + α₂)
  have ht0 : 0 ≤ t := div_nonneg hα₂ hα_pos.le
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) hα_pos.le
  have h1t : 1 - t = α₁ / (α₁ + α₂) := by dsimp [t]; field_simp [hα_pos.ne']; ring
  have hmix : r (actMix f₁ f₂ ht0 ht1) (actMix g₁ g₂ ht0 ht1) :=
    act_basiclemma_both hpre hwa ht0 ht1 hfg₁ hfg₂
  refine ⟨α₁ + α₂, hα_pos.le, actMix f₁ f₂ ht0 ht1, actMix g₁ g₂ ht0 ht1, hmix, ?_⟩
  rw [actDiffKR_mix, smul_add, smul_smul, smul_smul, h1t]
  have ha1 : (α₁ + α₂) * (α₁ / (α₁ + α₂)) = α₁ := mul_div_cancel₀ α₁ hα_pos.ne'
  have ha2 : (α₁ + α₂) * t = α₂ := by dsimp [t]; exact mul_div_cancel₀ α₂ hα_pos.ne'
  rw [ha1, ha2]

theorem convex_actConeOfPreorder {r : Act Ω X → Act Ω X → Prop}
    (hpre : IsPreorder (Act Ω X) r) (hwa : IsActWeaklyAffine r) :
    Convex ℝ (actConeOfPreorder r) := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb _
  exact add_mem_actConeOfPreorder hpre hwa
    (smul_mem_actConeOfPreorder ha h₁) (smul_mem_actConeOfPreorder hb h₂)

theorem actDiffKR_mem_actConeOfPreorder_iff {r : Act Ω X → Act Ω X → Prop}
    (hpre : IsPreorder (Act Ω X) r) (haff : IsActAffine r) (f g : Act Ω X) :
    r f g ↔ actDiffKR f g ∈ actConeOfPreorder r := by
  refine ⟨actDiffKR_mem_actConeOfPreorder, ?_⟩
  rintro ⟨α, hα, f', g', hfg', heq⟩
  set t : ℝ := α / (α + 1)
  have hα1 : 0 < α + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg hα hα1.le
  have ht1 : t < 1 := (div_lt_one hα1).2 (by linarith)
  have h1t : 1 - t = 1 / (α + 1) := by dsimp [t]; field_simp [hα1.ne']; ring
  have hmix_eq : actMix f g' ht0 ht1.le = actMix g f' ht0 ht1.le := by
    ext1 ω
    rw [actMix_apply, actMix_apply]
    ext : 1
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    have hdiff : (deltaOneMeasure (f ω)).real s - (deltaOneMeasure (g ω)).real s =
        α * ((deltaOneMeasure (f' ω)).real s - (deltaOneMeasure (g' ω)).real s) := by
      have h0 := congrArg (fun μ : PiLp 1 (fun _ : Ω ↦ KRSpace X) ↦
        (μ ω).toSignedMeasure s) heq
      change (actDiffKR f g ω).toSignedMeasure s = ((α • actDiffKR f' g') ω).toSignedMeasure s at h0
      rw [actDiffKR_apply, toSignedMeasure_pDiffKR, sub_apply,
        Measure.toSignedMeasure_apply_measurable hs,
        Measure.toSignedMeasure_apply_measurable hs] at h0
      rw [WithLp.ofLp_smul, Pi.smul_apply, actDiffKR_apply, toSignedMeasure_smul,
        toSignedMeasure_pDiffKR, smul_apply, sub_apply, smul_eq_mul,
        Measure.toSignedMeasure_apply_measurable hs,
        Measure.toSignedMeasure_apply_measurable hs] at h0
      exact h0
    have hmix_eval (m₁ m₂ : TauCeti.WassersteinSpace 1 X) :
        (deltaOneMeasure (mix m₁ m₂ ht0 ht1.le)) s =
          ENNReal.ofReal (1 - t) * (deltaOneMeasure m₁) s +
            ENNReal.ofReal t * (deltaOneMeasure m₂) s := by
      simp [deltaOneMeasure_mix]
    change (deltaOneMeasure (mix (f ω) (g' ω) ht0 ht1.le)) s =
      (deltaOneMeasure (mix (g ω) (f' ω) ht0 ht1.le)) s
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    have hreal_mix (m₁ m₂ : TauCeti.WassersteinSpace 1 X) :
        ((deltaOneMeasure (mix m₁ m₂ ht0 ht1.le)) s).toReal =
          (1 - t) * (deltaOneMeasure m₁).real s + t * (deltaOneMeasure m₂).real s := by
      rw [hmix_eval, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 ht1.le),
        ENNReal.toReal_ofReal ht0, measureReal_def, measureReal_def]
    rw [hreal_mix, hreal_mix]
    have hαt : (1 - t) * α = t := by
      rw [h1t]; dsimp [t]; field_simp [hα1.ne']
    have hscaled :
        (1 - t) * ((deltaOneMeasure (f ω)).real s - (deltaOneMeasure (g ω)).real s) =
          t * ((deltaOneMeasure (f' ω)).real s - (deltaOneMeasure (g' ω)).real s) := by
      rw [hdiff, ← mul_assoc, hαt]
    linarith
  have hleft := act_basiclemma_left hpre haff.isActWeaklyAffine (f := f') (g := g') (z := f)
    ht0 ht1.le hfg'
  rw [hmix_eq] at hleft
  exact ((isActAffine_iff r).1 haff f g f' ht0 ht1).2 hleft

end ActCone

section ActConeClosed

variable {Ω X : Type*} [MetricSpace X] [MeasurableSpace X]

theorem isClosed_actConeOfPreorder [Fintype Ω] [SecondCountableTopology X] [BorelSpace X]
    {r : Act Ω X → Act Ω X → Prop}
    (hpre : IsPreorder (Act Ω X) r) (haff : IsActAffine r) (hlip : IsActLipschitz r) :
    IsClosed (actConeOfPreorder r) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · rcases isEmpty_or_nonempty Ω with hEmpΩ | ⟨⟨ω₀⟩⟩
    · have hC : actConeOfPreorder r = Set.univ := by
        ext μ; simp only [mem_univ, iff_true, mem_actConeOfPreorder_iff]
        let f₀ : Act Ω X := fun ω ↦ hEmpΩ.elim ω
        exact ⟨0, le_rfl, f₀, f₀, hpre.refl f₀, PiLp.ext fun ω ↦ hEmpΩ.elim ω⟩
      rw [hC]; exact isClosed_univ
    · have hC : actConeOfPreorder r = ∅ := by
        ext μ
        simp only [mem_actConeOfPreorder_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro _ _ f
        exact (nonempty_of_isProbabilityMeasure (deltaOneMeasure (f ω₀))).elim isEmptyElim
      rw [hC]; exact isClosed_empty
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro σ hσ_not
    have h0_mem : (0 : PiLp 1 (fun _ : Ω ↦ KRSpace X)) ∈ actConeOfPreorder r :=
      zero_mem_actConeOfPreorder hpre
    have hσ_ne : σ ≠ 0 := by rintro rfl; exact hσ_not h0_mem
    obtain ⟨α, g, f, hα_pos, hσ_eq⟩ := exists_pos_smul_actDiffKR σ
    have hngf : ¬ r g f := fun hgf ↦
      hσ_not ⟨α, hα_pos.le, g, f, hgf, hσ_eq⟩
    obtain ⟨K, hK_pos, hK⟩ := hlip f g hngf
    have hclaim : ∀ (μ : PiLp 1 (fun _ : Ω ↦ KRSpace X)) {θ : ℝ},
        0 ≤ θ → θ < (α * K) / (α * K + ‖μ‖) →
        (1 - θ) • σ + θ • μ ∉ actConeOfPreorder r := by
      intro μ θ hθ0 hθ_lt hmem
      have hαK_pos : 0 < α * K := mul_pos hα_pos hK_pos
      have hden_pos : 0 < α * K + ‖μ‖ := add_pos_of_pos_of_nonneg hαK_pos (norm_nonneg μ)
      have hθ1 : θ < 1 := lt_of_lt_of_le hθ_lt
        (div_le_one_of_le₀ (le_add_of_nonneg_right (norm_nonneg μ)) hden_pos.le)
      obtain ⟨β, g', f', hβ_pos, hμ_eq⟩ := exists_pos_smul_actDiffKR μ
      have hμ_norm : ‖μ‖ = β * actW1Dist f' g' := by
        rw [hμ_eq, norm_smul_actDiffKR hβ_pos.le, actW1Dist_comm]
      let c : ℝ := (1 - θ) * α + θ * β
      have hc_pos : 0 < c := by positivity
      let lam : ℝ := (θ * β) / c
      have hlam0 : 0 ≤ lam := div_nonneg (mul_nonneg hθ0 hβ_pos.le) hc_pos.le
      have hlam1 : lam < 1 :=
        (div_lt_one hc_pos).2 (by dsimp [c]; linarith [mul_pos (sub_pos.2 hθ1) hα_pos])
      have h1lam : 1 - lam = ((1 - θ) * α) / c := by
        dsimp [lam, c]; field_simp [hc_pos.ne']; ring
      have hcomb : (1 - θ) • σ + θ • μ =
          c • actDiffKR (actMix g g' hlam0 hlam1.le) (actMix f f' hlam0 hlam1.le) := by
        rw [actDiffKR_mix, smul_add, smul_smul, smul_smul, h1lam,
          mul_div_cancel₀ _ hc_pos.ne',
          show c * lam = θ * β from mul_div_cancel₀ _ hc_pos.ne',
          hσ_eq, hμ_eq, smul_smul, smul_smul]
      have hlam_lt : lam < K / (K + actW1Dist f' g') := by
        have hKW : 0 < K + actW1Dist f' g' :=
          add_pos_of_pos_of_nonneg hK_pos (actW1Dist_nonneg f' g')
        rw [div_lt_div_iff₀ hc_pos hKW]
        have hθ_mul : θ * (α * K + ‖μ‖) < α * K := (lt_div_iff₀ hden_pos).1 hθ_lt
        rw [hμ_norm] at hθ_mul
        dsimp [c]
        nlinarith
      have hnmix := hK f' g' hlam0 hlam1.le hlam_lt
      rw [hcomb] at hmem
      have hact_mem := smul_mem_actConeOfPreorder (inv_pos.2 hc_pos).le hmem
      rw [inv_smul_smul₀ hc_pos.ne'] at hact_mem
      exact hnmix ((actDiffKR_mem_actConeOfPreorder_iff hpre haff _ _).2 hact_mem)
    refine ⟨α * K, mul_pos hα_pos hK_pos, fun τ hτ ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hτ
    by_cases hτσ : τ = σ
    · subst hτσ; exact hσ_not
    · set γ : ℝ := ‖τ - σ‖
      have hγ_pos : 0 < γ := norm_pos_iff.2 (sub_ne_zero.2 hτσ)
      let μ' : PiLp 1 (fun _ : Ω ↦ KRSpace X) := γ⁻¹ • (τ - σ)
      have hμ'_norm : ‖μ'‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hγ_pos),
          inv_mul_cancel₀ hγ_pos.ne']
      have hαK_sub : 0 < α * K - γ := sub_pos.2 hτ
      obtain ⟨N, hN⟩ := exists_nat_gt ((γ * (α * K + ‖σ‖)) / (α * K - γ) + 1)
      have hN_pos : (0 : ℝ) < N := by
        have h0 : 0 ≤ (γ * (α * K + ‖σ‖)) / (α * K - γ) := by positivity
        linarith
      let μN : PiLp 1 (fun _ : Ω ↦ KRSpace X) := σ + (N : ℝ) • μ'
      let θ : ℝ := γ / (N : ℝ)
      have hθ0 : 0 ≤ θ := div_nonneg hγ_pos.le hN_pos.le
      have hμN_norm : ‖μN‖ ≤ ‖σ‖ + (N : ℝ) := by
        calc ‖σ + (N : ℝ) • μ'‖ ≤ ‖σ‖ + ‖(N : ℝ) • μ'‖ := norm_add_le _ _
          _ = ‖σ‖ + (N : ℝ) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN_pos, hμ'_norm, mul_one]
      have hθ_lt : θ < (α * K) / (α * K + ‖μN‖) := by
        have hden : 0 < α * K + ‖μN‖ :=
          add_pos_of_pos_of_nonneg (mul_pos hα_pos hK_pos) (norm_nonneg μN)
        rw [lt_div_iff₀ hden]
        have hN_mul : γ * (α * K + ‖σ‖) < (N : ℝ) * (α * K - γ) := by
          have hlt : (γ * (α * K + ‖σ‖)) / (α * K - γ) < (N : ℝ) := by linarith
          exact (div_lt_iff₀ hαK_sub).1 hlt
        calc θ * (α * K + ‖μN‖)
            ≤ θ * (α * K + (‖σ‖ + (N : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hθ0
          _ = (γ * (α * K + ‖σ‖)) / (N : ℝ) + γ := by
              dsimp [θ]; field_simp [hN_pos.ne']; ring
          _ < α * K := by
              have hdiv : (γ * (α * K + ‖σ‖)) / (N : ℝ) < α * K - γ :=
                (div_lt_iff₀ hN_pos).2 (by linarith)
              linarith
      have hτ_eq : (1 - θ) • σ + θ • μN = τ := by
        dsimp [μN, θ, μ']
        rw [smul_add, smul_smul, smul_smul, sub_smul, one_smul,
          show (γ / (N : ℝ)) * (N : ℝ) = γ from div_mul_cancel₀ γ hN_pos.ne',
          mul_inv_cancel₀ hγ_pos.ne', one_smul]
        abel
      rw [← hτ_eq]
      exact hclaim μN hθ0 hθ_lt

end ActConeClosed

section Theorem7_1

variable {Ω X : Type*} [Fintype Ω] [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] in
private theorem isActAffine_of_isActLipZeroMultiUtility {e : X}
    {r : Act Ω X → Act Ω X → Prop} {𝕌 : Set (Ω → OptimalTransport.LipZero X e)}
    (h𝕌 : IsActLipZeroMultiUtility r 𝕌) : IsActAffine r := by
  rw [isActLipZeroMultiUtility_iff] at h𝕌
  rw [isActAffine_iff]
  intro f g h t ht0 ht1
  rw [h𝕌 f g, h𝕌 (actMix f h ht0 ht1.le) (actMix g h ht0 ht1.le)]
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hmix_sum (a : Act Ω X) (u : Ω → OptimalTransport.LipZero X e) :
      ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (actMix a h ht0 ht1.le ω)) =
        (1 - t) * (∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (a ω))) +
          t * (∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (h ω))) := by
    have hω (ω : Ω) :
        ∫ x, u ω x ∂(deltaOneMeasure (actMix a h ht0 ht1.le ω)) =
          (1 - t) * ∫ x, u ω x ∂(deltaOneMeasure (a ω)) +
            t * ∫ x, u ω x ∂(deltaOneMeasure (h ω)) := by
      rw [actMix_apply]
      exact integral_mix (a ω) (h ω) ht0 ht1.le
        (integrable_of_lipschitzWith (a ω) (u ω).lipschitzWith_lipschitzConst)
        (integrable_of_lipschitzWith (h ω) (u ω).lipschitzWith_lipschitzConst)
    simp_rw [hω, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨fun hf u hu ↦ ?_, fun hmix u hu ↦ ?_⟩
  · rw [hmix_sum f u, hmix_sum g u]
    linarith [mul_le_mul_of_nonneg_left (hf u hu) h1t.le]
  · have hmu := hmix u hu
    rw [hmix_sum f u, hmix_sum g u] at hmu
    nlinarith

private theorem isActLipschitz_of_isActLipZeroMultiUtility {e : X}
    {r : Act Ω X → Act Ω X → Prop} {𝕌 : Set (Ω → OptimalTransport.LipZero X e)}
    (h𝕌 : IsActLipZeroMultiUtility r 𝕌) : IsActLipschitz r := by
  rw [isActLipZeroMultiUtility_iff] at h𝕌
  rw [isActLipschitz_iff]
  intro f g hngf
  rw [h𝕌 g f] at hngf
  push Not at hngf
  obtain ⟨u, hu𝕌, hu_lt⟩ := hngf
  let uLp : PiLp ⊤ (fun _ : Ω ↦ OptimalTransport.LipZero X e) := WithLp.toLp ⊤ u
  let L : ℝ := ‖uLp‖
  have hL_pos : 0 < L := by
    by_contra hL0
    have hL_zero : L = 0 := le_antisymm (le_of_not_gt hL0) (norm_nonneg _)
    have hu_zero : ∀ ω : Ω, u ω = 0 := fun ω ↦ by
      have hle : ‖u ω‖ ≤ L := by simpa [L, uLp] using PiLp.norm_apply_le uLp ω
      rw [hL_zero] at hle
      exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
    simp only [hu_zero, OptimalTransport.LipZero.zero_apply, integral_zero,
      Finset.sum_const_zero] at hu_lt
    exact lt_irrefl 0 hu_lt
  let v : Ω → X → ℝ := fun ω x ↦ L⁻¹ * u ω x
  have hv_lip (ω : Ω) : LipschitzWith 1 (v ω) := by
    have huω_le : ‖u ω‖ ≤ L := by simpa [L, uLp] using PiLp.norm_apply_le uLp ω
    have huω_lip := (u ω).lipschitzWith_lipschitzConst
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hL_pos)]
    have hdist := huω_lip.dist_le_mul x y
    rw [Real.dist_eq] at hdist
    have h1 : ‖u ω‖ * dist x y ≤ L * dist x y := mul_le_mul_of_nonneg_right huω_le dist_nonneg
    have h2 : |(u ω) x - (u ω) y| ≤ L * dist x y := by
      simpa [OptimalTransport.LipZero.norm_def] using hdist.trans h1
    calc L⁻¹ * |(u ω) x - (u ω) y| ≤ L⁻¹ * (L * dist x y) :=
          mul_le_mul_of_nonneg_left h2 (inv_pos.2 hL_pos).le
      _ = dist x y := by rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
  let V (a : Act Ω X) : ℝ := ∑ ω : Ω, ∫ x, v ω x ∂(deltaOneMeasure (a ω))
  have hV_eq (a : Act Ω X) :
      V a = L⁻¹ * ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (a ω)) := by
    dsimp [V, v]
    simp_rw [integral_const_mul, ← Finset.mul_sum]
  have hV_lt : V g < V f := by
    rw [hV_eq g, hV_eq f]
    exact mul_lt_mul_of_pos_left hu_lt (inv_pos.2 hL_pos)
  refine ⟨V f - V g, sub_pos.2 hV_lt, fun f' g' t ht0 ht1 htlt hmix ↦ ?_⟩
  have hU_mix := (h𝕌 (actMix g g' ht0 ht1) (actMix f f' ht0 ht1)).1 hmix u hu𝕌
  have hV_mix : V (actMix f f' ht0 ht1) ≤ V (actMix g g' ht0 ht1) := by
    rw [hV_eq, hV_eq]
    exact mul_le_mul_of_nonneg_left hU_mix (inv_pos.2 hL_pos).le
  have hV_diff : V g' - V f' ≤ actW1Dist f' g' := by
    have hbd : |V g' - V f'| ≤ actW1Dist f' g' := by
      rw [actW1Dist_comm]
      dsimp [V]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [actW1Dist_def]
      exact Finset.sum_le_sum fun ω _ ↦ abs_integral_sub_le_w1Dist (g' ω) (f' ω) (hv_lip ω)
    exact (le_abs_self _).trans hbd
  have hKW_pos : 0 < (V f - V g) + actW1Dist f' g' :=
    add_pos_of_pos_of_nonneg (sub_pos.2 hV_lt) (actW1Dist_nonneg f' g')
  have ht_mul : t * ((V f - V g) + actW1Dist f' g') < V f - V g :=
    (lt_div_iff₀ hKW_pos).1 htlt
  have hV_mix_eval (a a' : Act Ω X) :
      V (actMix a a' ht0 ht1) = (1 - t) * V a + t * V a' := by
    dsimp [V]
    have hω (ω : Ω) :
        ∫ x, v ω x ∂(deltaOneMeasure (actMix a a' ht0 ht1 ω)) =
          (1 - t) * ∫ x, v ω x ∂(deltaOneMeasure (a ω)) +
            t * ∫ x, v ω x ∂(deltaOneMeasure (a' ω)) := by
      rw [actMix_apply]
      exact integral_mix (a ω) (a' ω) ht0 ht1
        (integrable_of_lipschitzWith (a ω) (hv_lip ω))
        (integrable_of_lipschitzWith (a' ω) (hv_lip ω))
    simp_rw [hω, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hVg_mix := hV_mix_eval g g'
  have hVf_mix := hV_mix_eval f f'
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have h_ineq : V (actMix g g' ht0 ht1) ≤ (1 - t) * V g + t * (V f' + actW1Dist f' g') := by
    rw [hVg_mix]; gcongr; linarith
  have h_strict : V (actMix g g' ht0 ht1) < V (actMix f f' ht0 ht1) := by
    rw [hVf_mix]; nlinarith
  linarith

/-- **State-dependent expected Lipschitz multi-utility theorem**: for a finite state space `Ω`,
a pointed separable Borel metric space `(X, e)`, and a preorder `r` on `Act Ω X`, `r` is Lipschitz
and affine if and only if it admits a state-dependent `OptimalTransport.LipZero X e` multi-utility
representation. -/
theorem act_expected_lipschitz_multi_utility_iff (e : X)
    {r : Act Ω X → Act Ω X → Prop} (hpre : IsPreorder (Act Ω X) r) :
    (IsActLipschitz r ∧ IsActAffine r) ↔
      ∃ 𝕌 : Set (Ω → OptimalTransport.LipZero X e), IsActLipZeroMultiUtility r 𝕌 := by
  have : Nonempty X := ⟨e⟩
  constructor
  · rintro ⟨hlip, haff⟩
    have hconv : Convex ℝ (actConeOfPreorder r) :=
      convex_actConeOfPreorder hpre haff.isActWeaklyAffine
    have hcl : IsClosed (actConeOfPreorder r) := isClosed_actConeOfPreorder hpre haff hlip
    have hsep : ∀ f g : Act Ω X, ¬ r g f →
        ∃ u : Ω → OptimalTransport.LipZero X e,
          (∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (f ω)) >
            ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (g ω))) ∧
          ∀ f' g' : Act Ω X, r f' g' →
            ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (f' ω)) ≥
              ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (g' ω)) := by
      intro f g hngf
      have hnot_mem : actDiffKR g f ∉ actConeOfPreorder r := by
        rwa [← actDiffKR_mem_actConeOfPreorder_iff hpre haff]
      obtain ⟨Ψ, c, hΨ_lt, hΨ_gt⟩ := geometric_hahn_banach_closed_point hconv hcl hnot_mem
      let Φ : StrongDual ℝ (PiLp 1 (fun _ : Ω ↦ KRSpace X)) := -Ψ
      have hc0 : 0 < c := by
        have h0 := hΨ_lt 0 (zero_mem_actConeOfPreorder hpre)
        rwa [map_zero] at h0
      have hΦ_neg : Φ (actDiffKR g f) < 0 := by
        change -(Ψ (actDiffKR g f)) < 0
        linarith
      have hΦ_cone : ∀ μ ∈ actConeOfPreorder r, 0 ≤ Φ μ := by
        intro μ hμ
        change 0 ≤ -(Ψ μ)
        have hle (n : ℕ) (hn : 1 ≤ n) : Ψ μ ≤ c / (n : ℝ) := by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          have hnμ : (n : ℝ) • μ ∈ actConeOfPreorder r :=
            smul_mem_actConeOfPreorder hn_pos.le hμ
          have hcn := hΨ_lt ((n : ℝ) • μ) hnμ
          rw [map_smul, smul_eq_mul] at hcn
          rw [le_div_iff₀' hn_pos]
          linarith
        have hlim : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hnonpos : Ψ μ ≤ 0 :=
          le_of_tendsto_of_tendsto tendsto_const_nhds hlim
            (eventually_atTop.2 ⟨1, fun n hn ↦ hle n hn⟩)
        linarith
      obtain ⟨u, -, hu⟩ := exists_lipZero_family_of_strongDual_piLp e Φ
      have heval (a b : Act Ω X) :
          Φ (actDiffKR a b) =
            ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (a ω)) -
              ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (b ω)) := by
        rw [hu (actDiffKR a b)]
        simp_rw [actDiffKR_apply, krIntegral_pDiffKR_lipZero, Finset.sum_sub_distrib]
      refine ⟨u, ?_, ?_⟩
      · have hgf := heval g f
        linarith
      · intro f' g' hfg'
        have hfg'_eq := heval f' g'
        have hnonneg := hΦ_cone (actDiffKR f' g') (actDiffKR_mem_actConeOfPreorder hfg')
        linarith
    let 𝕌 : Set (Ω → OptimalTransport.LipZero X e) :=
      {u | ∃ f g : Act Ω X, ∃ h : ¬ r g f, u = (hsep f g h).choose}
    refine ⟨𝕌, ?_⟩
    rw [isActLipZeroMultiUtility_iff]
    intro f g
    constructor
    · intro hfg u hu𝕌
      rcases hu𝕌 with ⟨f₀, g₀, hng₀, rfl⟩
      exact (hsep f₀ g₀ hng₀).choose_spec.2 f g hfg
    · intro h_all
      by_contra hnfg
      have hmem : (hsep g f hnfg).choose ∈ 𝕌 := ⟨g, f, hnfg, rfl⟩
      have hgt := (hsep g f hnfg).choose_spec.1
      have hge := h_all _ hmem
      linarith
  · rintro ⟨𝕌, h𝕌⟩
    exact ⟨isActLipschitz_of_isActLipZeroMultiUtility h𝕌,
      isActAffine_of_isActLipZeroMultiUtility h𝕌⟩

end Theorem7_1

end AnscombeAumannFramework

attribute [nolint defsWithUnderscore]
  Act IsActAffine IsActLipZeroMultiUtility IsActLipschitz IsActWeaklyAffine
  actConeOfPreorder actDiffKR actMix actW1Dist krPiDualEquiv

end Papers.arxiv_2104_11205
