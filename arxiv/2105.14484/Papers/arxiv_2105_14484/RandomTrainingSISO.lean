module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Li Wang, Yusha Liu,
   Lu Gan, Lajos Hanzo, "Joint Training of the Superimposed Direct and Reflected Links in
   Reconfigurable Intelligent Surface Assisted Multiuser Communications", arXiv:2105.14484 (v1),
   https://arxiv.org/abs/2105.14484. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2105_14484.ChannelDistributions
public import Papers.arxiv_2105_14484.SystemModel

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Random RIS Configuration for SISO Channel Training: Model, Repair of (4-10), and Proposition 1

Formalization of the SISO random RIS configuration model, squared repair of `(4-10)`, and
Proposition 1 from Section 4.2.1 and Appendix A of `arXiv:2105.14484v1` (see
`Papers/arxiv_2105_14484/RandomTrainingSISOBounds.lean` for the `NQ`-slot elementwise theorem and
the disproofs of Proposition 2 and `eq4-24`, and
`Papers/arxiv_2105_14484/RandomTrainingSISOAsymptotics.lean` for the true `O(N)` bound, optimal
RIS power, and the disproof of Corollary 2-1):

1. **Standing SISO random training model and non-vacuity**: `SisoRandomVarIndex`,
   `IsStandingSisoRandomModel`, and `standingSisoRandomModel_nonempty` constructing a genuine
   product probability space (`Measure.pi`) for every `N, Q` and `0 < ρ_r, 0 < ρ_d`.
2. **Average received power and repair of `(4-10)`**: `sisoMaxChannelGain`,
   `sisoRandomTrainingPower`, `eq4_10_repaired`, and `eq4_10_unsquared_counterexample`.
3. **Proposition 1 (`eq4-11`)**: exact expectation for `N = 1`, `proposition_1`,
   `sisoRandomTrainingPower_one`, and `proposition_1_one`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2105.14484v1`):
  - `eq4-9`, `eq4-10`, `eq4-22`: `IsStandingSisoRandomModel`, `sisoMaxChannelGain`,
    `sisoRandomTrainingPower`, `eq4_10_repaired`, `eq4_10_unsquared_counterexample`.
  - Proposition 1 (`eq4-11`, Appendix A `eq4-13`..`eq4-21`): `proposition_1`,
    `sisoRandomTrainingPower_one`, `proposition_1_one`.

## Formalization notes

- Missing square in `eq4-10` (`bare_jrnl.tex:277`): the literal RHS omits `^2` inside `\max`
  (`|φ_q h_r^* + h_d^*|`). On the non-degenerate standing model at `(P, N, ρ_r, ρ_d) =`
  `(1, 1, 1, 1)`, we prove `E[max_q |φ_q h_r^* + h_d^*|] < E[max_q |φ_q h_r^* + h_d^*|^2]`
  (`eq4_10_unsquared_counterexample`) and formalize the squared version matching `E{|h^*|^2}` and
  Appendix A (`eq4_10_repaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_14484

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Standing SISO Random Training Model and Non-Vacuity -/

/-- Index type for all mutually independent random variables in the SISO random training model:
`Fin N` for reflected channels `h_{r,n}`, `Unit` for direct channel `h_d`, and `Fin Q × Fin N`
for RIS reflection phases `φ_{q,n}`. -/
abbrev SisoRandomVarIndex (N Q : ℕ) : Type :=
  Fin N ⊕ Unit ⊕ (Fin Q × Fin N)

/-- Combined random-variable family `(h_r, h_d, φ)` indexed by `SisoRandomVarIndex N Q`. -/
def sisoRandomVarFamily {Ω : Type*} {N Q : ℕ} (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ)
    (φ : Fin Q → Fin N → Ω → ℂ) (i : SisoRandomVarIndex N Q) : Ω → ℂ :=
  match i with
  | .inl n => h_r n
  | .inr (.inl ()) => h_d
  | .inr (.inr (q, n)) => φ q n

/-- Unfolding formula for `sisoRandomVarFamily`. -/
theorem sisoRandomVarFamily_def {Ω : Type*} {N Q : ℕ} (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ)
    (φ : Fin Q → Fin N → Ω → ℂ) :
    sisoRandomVarFamily h_r h_d φ = fun i ↦
      match i with
      | .inl n => h_r n
      | .inr (.inl ()) => h_d
      | .inr (.inr (q, n)) => φ q n := by rfl

@[simp, grind =]
theorem sisoRandomVarFamily_apply_inl {Ω : Type*} {N Q : ℕ} (h_r : Fin N → Ω → ℂ)
    (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ) (n : Fin N) :
    sisoRandomVarFamily h_r h_d φ (.inl n) = h_r n := by rfl

@[simp, grind =]
theorem sisoRandomVarFamily_apply_inr_inl {Ω : Type*} {N Q : ℕ} (h_r : Fin N → Ω → ℂ)
    (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ) :
    sisoRandomVarFamily h_r h_d φ (.inr (.inl ())) = h_d := by rfl

@[simp, grind =]
theorem sisoRandomVarFamily_apply_inr_inr {Ω : Type*} {N Q : ℕ} (h_r : Fin N → Ω → ℂ)
    (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ) (q : Fin Q) (n : Fin N) :
    sisoRandomVarFamily h_r h_d φ (.inr (.inr (q, n))) = φ q n := by rfl

/-- Marginal probability measure assigned to each index of `SisoRandomVarIndex N Q`. -/
def sisoMarginalMeasure {N Q : ℕ} (ρ_r ρ_d : ℝ) (i : SisoRandomVarIndex N Q) : Measure ℂ :=
  match i with
  | .inl _ => scaledComplexGaussianMeasure ρ_r
  | .inr (.inl ()) => scaledComplexGaussianMeasure ρ_d
  | .inr (.inr _) => unitPhaseMeasure

/-- Unfolding formula for `sisoMarginalMeasure`. -/
theorem sisoMarginalMeasure_def {N Q : ℕ} (ρ_r ρ_d : ℝ) :
    sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d = fun i ↦
      match i with
      | .inl _ => scaledComplexGaussianMeasure ρ_r
      | .inr (.inl ()) => scaledComplexGaussianMeasure ρ_d
      | .inr (.inr _) => unitPhaseMeasure := by rfl

@[simp, grind =]
theorem sisoMarginalMeasure_apply_inl {N Q : ℕ} (ρ_r ρ_d : ℝ) (n : Fin N) :
    sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d (.inl n) =
      scaledComplexGaussianMeasure ρ_r := by rfl

@[simp, grind =]
theorem sisoMarginalMeasure_apply_inr_inl {N Q : ℕ} (ρ_r ρ_d : ℝ) :
    sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d (.inr (.inl ())) =
      scaledComplexGaussianMeasure ρ_d := by rfl

@[simp, grind =]
theorem sisoMarginalMeasure_apply_inr_inr {N Q : ℕ} (ρ_r ρ_d : ℝ) (p : Fin Q × Fin N) :
    sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d (.inr (.inr p)) = unitPhaseMeasure := by rfl

private instance isProbabilityMeasure_sisoMarginalMeasure {N Q : ℕ} (ρ_r ρ_d : ℝ)
    (i : SisoRandomVarIndex N Q) :
    IsProbabilityMeasure (sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d i) := by
  rcases i with n | ⟨⟨⟩ | ⟨q, n⟩⟩
  · rw [sisoMarginalMeasure_apply_inl]; infer_instance
  · rw [sisoMarginalMeasure_apply_inr_inl]; infer_instance
  · rw [sisoMarginalMeasure_apply_inr_inr]; infer_instance

/-- Standing probabilistic assumptions for SISO random RIS channel training:
`h_{r,n} ~ CN(0, ρ_r^2)`, `h_d ~ CN(0, ρ_d^2)`, `φ_{q,n} ~ unitPhaseMeasure`, all jointly
mutually independent. -/
structure IsStandingSisoRandomModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N Q : ℕ) (ρ_r ρ_d : ℝ) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ)
    (φ : Fin Q → Fin N → Ω → ℂ) : Prop where
  isProbability : IsProbabilityMeasure μ
  law_hr : ∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ
  law_hd : HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ
  law_phi : ∀ q : Fin Q, ∀ n : Fin N, HasLaw (φ q n) unitPhaseMeasure μ
  indep : iIndepFun (sisoRandomVarFamily h_r h_d φ) μ

/-- Canonical product probability measure on `SisoRandomVarIndex N Q → ℂ`. -/
def canonicalSisoMeasure (N Q : ℕ) (ρ_r ρ_d : ℝ) : Measure (SisoRandomVarIndex N Q → ℂ) :=
  Measure.pi (sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d)

/-- Unfolding formula for `canonicalSisoMeasure`. -/
theorem canonicalSisoMeasure_def (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    canonicalSisoMeasure N Q ρ_r ρ_d =
      Measure.pi (sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d) := by rfl

instance isProbabilityMeasure_canonicalSisoMeasure (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    IsProbabilityMeasure (canonicalSisoMeasure N Q ρ_r ρ_d) := by
  rw [canonicalSisoMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- The coordinate projections on `canonicalSisoMeasure N Q ρ_r ρ_d` satisfy
`IsStandingSisoRandomModel` for all parameters. -/
theorem isStandingSisoRandomModel_canonical (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    IsStandingSisoRandomModel (canonicalSisoMeasure N Q ρ_r ρ_d) N Q ρ_r ρ_d
      (fun n ω ↦ ω (.inl n)) (fun ω ↦ ω (.inr (.inl ())))
      (fun q n ω ↦ ω (.inr (.inr (q, n)))) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa [canonicalSisoMeasure_def] using
      (measurePreserving_eval (sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d) (.inl n)).hasLaw
  · simpa [canonicalSisoMeasure_def] using
      (measurePreserving_eval (sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d)
        (.inr (.inl ()))).hasLaw
  · intro q n
    simpa [canonicalSisoMeasure_def] using
      (measurePreserving_eval (sisoMarginalMeasure (N := N) (Q := Q) ρ_r ρ_d)
        (.inr (.inr (q, n)))).hasLaw
  · have hfam : sisoRandomVarFamily (fun n ω ↦ ω (.inl n)) (fun ω ↦ ω (.inr (.inl ())))
        (fun q n ω ↦ ω (.inr (.inr (q, n)))) =
        fun (i : SisoRandomVarIndex N Q) (ω : SisoRandomVarIndex N Q → ℂ) ↦ ω i := by
      funext i ω
      rcases i with n | ⟨⟨⟩ | ⟨q, n⟩⟩ <;> rfl
    rw [hfam, canonicalSisoMeasure_def]
    exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Non-vacuity of the standing SISO random training model: for every `N, Q : ℕ` and
`0 < ρ_r, 0 < ρ_d`, a genuine product probability space exists satisfying
`IsStandingSisoRandomModel` with almost-surely nonzero channels and unit-modulus phases. -/
theorem standingSisoRandomModel_nonempty {N Q : ℕ}
    {ρ_r ρ_d : ℝ} (hρr : 0 < ρ_r) (hρd : 0 < ρ_d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ),
      IsStandingSisoRandomModel μ N Q ρ_r ρ_d h_r h_d φ ∧
      (∀ᵐ ω ∂μ, (∀ n : Fin N, h_r n ω ≠ 0) ∧ h_d ω ≠ 0 ∧
        (∀ q : Fin Q, ∀ n : Fin N, ‖φ q n ω‖ = 1)) := by
  let μ := canonicalSisoMeasure N Q ρ_r ρ_d
  let h_r : Fin N → (SisoRandomVarIndex N Q → ℂ) → ℂ := fun n ω ↦ ω (.inl n)
  let h_d : (SisoRandomVarIndex N Q → ℂ) → ℂ := fun ω ↦ ω (.inr (.inl ()))
  let φ : Fin Q → Fin N → (SisoRandomVarIndex N Q → ℂ) → ℂ := fun q n ω ↦ ω (.inr (.inr (q, n)))
  have hModel := isStandingSisoRandomModel_canonical N Q ρ_r ρ_d
  refine ⟨SisoRandomVarIndex N Q → ℂ, inferInstance, μ, h_r, h_d, φ, hModel, ?_⟩
  have h1 : ∀ᵐ ω ∂μ, ∀ n : Fin N, h_r n ω ≠ 0 := by
    refine ae_all_iff.mpr fun n ↦ ?_
    have hm : MeasurableSet {z : ℂ | z ≠ 0} := (measurableSet_singleton (0 : ℂ)).compl
    have hae : ∀ᵐ z ∂scaledComplexGaussianMeasure ρ_r, z ≠ 0 :=
      ae_ne_zero_scaledComplexGaussianMeasure hρr.ne'
    rw [← (hModel.law_hr n).map_eq, ae_map_iff (hModel.law_hr n).aemeasurable hm] at hae
    exact hae
  have h2 : ∀ᵐ ω ∂μ, h_d ω ≠ 0 := by
    have hm : MeasurableSet {z : ℂ | z ≠ 0} := (measurableSet_singleton (0 : ℂ)).compl
    have hae : ∀ᵐ z ∂scaledComplexGaussianMeasure ρ_d, z ≠ 0 :=
      ae_ne_zero_scaledComplexGaussianMeasure hρd.ne'
    rw [← hModel.law_hd.map_eq, ae_map_iff hModel.law_hd.aemeasurable hm] at hae
    exact hae
  have h3 : ∀ᵐ ω ∂μ, ∀ q : Fin Q, ∀ n : Fin N, ‖φ q n ω‖ = 1 := by
    refine ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun n ↦ ?_
    have hae : ∀ᵐ z ∂unitPhaseMeasure, ‖z‖ = 1 := ae_norm_eq_one_unitPhaseMeasure
    rw [← (hModel.law_phi q n).map_eq,
      ae_map_iff (hModel.law_phi q n).aemeasurable
        (measurableSet_eq_fun (by fun_prop) measurable_const)] at hae
    exact hae
  filter_upwards [h1, h2, h3] with ω ha hb hc using ⟨ha, hb, hc⟩

/-- Joint law of the standing SISO random-variable family on the canonical product space. -/
theorem hasLaw_family_of_model {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} {ρ_r ρ_d : ℝ} {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ}
    (hModel : IsStandingSisoRandomModel μ N Q ρ_r ρ_d h_r h_d φ) :
    HasLaw (fun ω i ↦ sisoRandomVarFamily h_r h_d φ i ω) (canonicalSisoMeasure N Q ρ_r ρ_d) μ := by
  rw [canonicalSisoMeasure_def]
  refine hModel.indep.hasLaw_pi fun i ↦ ?_
  rcases i with n | u | ⟨q, n⟩
  · simpa using hModel.law_hr n
  · cases u; simpa using hModel.law_hd
  · simpa using hModel.law_phi q n

private def splitSisoEquiv (N Q : ℕ) :
    (SisoRandomVarIndex N Q → ℂ) ≃ᵐ (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) where
  toFun x := (fun n ↦ x (.inl n), x (.inr (.inl ())), fun q n ↦ x (.inr (.inr (q, n))))
  invFun p i := match i with
    | .inl n => p.1 n
    | .inr (.inl ()) => p.2.1
    | .inr (.inr (q, n)) => p.2.2 q n
  left_inv x := by funext i; rcases i with n | ⟨⟨⟩ | ⟨q, n⟩⟩ <;> rfl
  right_inv p := by rcases p with ⟨r, d, φ⟩; rfl
  measurable_toFun := by
    change Measurable (fun x : SisoRandomVarIndex N Q → ℂ ↦
      (fun n ↦ x (.inl n), x (.inr (.inl ())), fun q n ↦ x (.inr (.inr (q, n)))))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) ↦
      fun i : SisoRandomVarIndex N Q ↦ match i with
        | .inl n => p.1 n
        | .inr (.inl ()) => p.2.1
        | .inr (.inr (q, n)) => p.2.2 q n)
    rw [measurable_pi_iff]
    intro i
    rcases i with n | ⟨⟨⟩ | ⟨q, n⟩⟩ <;> fun_prop

/-- Product measure on `(Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ)` matching `(h_r, h_d, φ)`. -/
def splitSisoTarget (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    Measure ((Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ)) :=
  (Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r).prod
    ((scaledComplexGaussianMeasure ρ_d).prod
      (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin N ↦ unitPhaseMeasure))

/-- Unfolding formula for `splitSisoTarget`. -/
theorem splitSisoTarget_def (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    splitSisoTarget N Q ρ_r ρ_d =
      (Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r).prod
        ((scaledComplexGaussianMeasure ρ_d).prod
          (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin N ↦ unitPhaseMeasure)) := by rfl

instance isProbabilityMeasure_splitSisoTarget (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    IsProbabilityMeasure (splitSisoTarget N Q ρ_r ρ_d) := by
  rw [splitSisoTarget_def]
  infer_instance

private lemma measurePreserving_splitSisoEquiv (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    MeasurePreserving (splitSisoEquiv N Q) (canonicalSisoMeasure N Q ρ_r ρ_d)
      (splitSisoTarget N Q ρ_r ρ_d) := by
  refine (MeasurePreserving.symm (splitSisoEquiv N Q).symm ⟨(splitSisoEquiv N Q).symm.measurable,
    ?_⟩)
  rw [canonicalSisoMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (splitSisoEquiv N Q).symm ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun n ↦ s (.inl n)) ×ˢ
        ((s (.inr (.inl ()))) ×ˢ
          (Set.univ.pi fun q ↦ Set.univ.pi fun n ↦ s (.inr (.inr (q, n))))) := by
    ext ⟨r, d, φ⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      splitSisoEquiv, Sum.forall, Prod.forall]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2 (), h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun _ ↦ h2, h3⟩⟩
  rw [Measure.map_apply (splitSisoEquiv N Q).symm.measurable (MeasurableSet.univ_pi hs), hpre,
    splitSisoTarget_def, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hpi :
      (∏ q : Fin Q, (Measure.pi fun _ : Fin N ↦ unitPhaseMeasure)
        (Set.univ.pi fun n ↦ s (.inr (.inr (q, n))))) =
      ∏ q : Fin Q, ∏ n : Fin N, unitPhaseMeasure (s (.inr (.inr (q, n)))) :=
    Finset.prod_congr rfl fun q _ ↦ Measure.pi_pi _ _
  rw [hpi, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit),
    Fintype.prod_prod_type, show (default : Unit) = () from rfl]
  simp only [sisoMarginalMeasure_apply_inl, sisoMarginalMeasure_apply_inr_inl,
    sisoMarginalMeasure_apply_inr_inr]

private def elemSplitSisoEquiv (N Q : ℕ) :
    (SisoRandomVarIndex N Q → ℂ) ≃ᵐ ℂ × (Fin N → ℂ × (Fin Q → ℂ)) where
  toFun x := (x (.inr (.inl ())), fun n ↦ (x (.inl n), fun q ↦ x (.inr (.inr (q, n)))))
  invFun p i := match i with
    | .inl n => (p.2 n).1
    | .inr (.inl ()) => p.1
    | .inr (.inr (q, n)) => (p.2 n).2 q
  left_inv x := by funext i; rcases i with n | ⟨⟨⟩ | ⟨q, n⟩⟩ <;> rfl
  right_inv p := by rcases p with ⟨d, f⟩; rfl
  measurable_toFun := by
    change Measurable (fun x : SisoRandomVarIndex N Q → ℂ ↦
      (x (.inr (.inl ())), fun n ↦ (x (.inl n), fun q ↦ x (.inr (.inr (q, n))))))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℂ × (Fin N → ℂ × (Fin Q → ℂ)) ↦
      fun i : SisoRandomVarIndex N Q ↦ match i with
        | .inl n => (p.2 n).1
        | .inr (.inl ()) => p.1
        | .inr (.inr (q, n)) => (p.2 n).2 q)
    rw [measurable_pi_iff]
    intro i
    rcases i with n | ⟨⟨⟩ | ⟨q, n⟩⟩ <;> fun_prop

/-- Product measure on `ℂ × (Fin N → ℂ × (Fin Q → ℂ))` grouping `(h_d, n ↦ (h_{r,n}, φ_{·,n}))`
for elementwise conditioning on `h_d`. -/
def elemSplitSisoTarget (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    Measure (ℂ × (Fin N → ℂ × (Fin Q → ℂ))) :=
  (scaledComplexGaussianMeasure ρ_d).prod
    (Measure.pi fun _ : Fin N ↦
      (scaledComplexGaussianMeasure ρ_r).prod (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure))

/-- Unfolding formula for `elemSplitSisoTarget`. -/
theorem elemSplitSisoTarget_def (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    elemSplitSisoTarget N Q ρ_r ρ_d =
      (scaledComplexGaussianMeasure ρ_d).prod
        (Measure.pi fun _ : Fin N ↦
          (scaledComplexGaussianMeasure ρ_r).prod
            (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure)) := by rfl

instance isProbabilityMeasure_elemSplitSisoTarget (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    IsProbabilityMeasure (elemSplitSisoTarget N Q ρ_r ρ_d) := by
  rw [elemSplitSisoTarget_def]
  infer_instance

private lemma measurePreserving_elemSplitSisoEquiv (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    MeasurePreserving (elemSplitSisoEquiv N Q) (canonicalSisoMeasure N Q ρ_r ρ_d)
      (elemSplitSisoTarget N Q ρ_r ρ_d) := by
  refine (MeasurePreserving.symm (elemSplitSisoEquiv N Q).symm
    ⟨(elemSplitSisoEquiv N Q).symm.measurable, ?_⟩)
  rw [canonicalSisoMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (elemSplitSisoEquiv N Q).symm ⁻¹' (Set.univ.pi s) =
      (s (.inr (.inl ()))) ×ˢ
        (Set.univ.pi fun n ↦ (s (.inl n)) ×ˢ (Set.univ.pi fun q ↦ s (.inr (.inr (q, n))))) := by
    ext ⟨d, f⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      elemSplitSisoEquiv, Sum.forall, Prod.forall]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2 (), fun n ↦ ⟨h1 n, fun q ↦ h3 q n⟩⟩,
      fun ⟨h2, h⟩ ↦ ⟨fun n ↦ (h n).1, fun _ ↦ h2, fun q n ↦ (h n).2 q⟩⟩
  rw [Measure.map_apply (elemSplitSisoEquiv N Q).symm.measurable (MeasurableSet.univ_pi hs), hpre,
    elemSplitSisoTarget_def, Measure.prod_prod, Measure.pi_pi]
  have hpi :
      (∏ n : Fin N, ((scaledComplexGaussianMeasure ρ_r).prod
        (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure))
          ((s (.inl n)) ×ˢ (Set.univ.pi fun q ↦ s (.inr (.inr (q, n)))))) =
      (∏ n : Fin N, scaledComplexGaussianMeasure ρ_r (s (.inl n))) *
        (∏ q : Fin Q, ∏ n : Fin N, unitPhaseMeasure (s (.inr (.inr (q, n))))) := by
    simp_rw [Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_comm
  rw [hpi, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit),
    Fintype.prod_prod_type, show (default : Unit) = () from rfl]
  simp only [sisoMarginalMeasure_apply_inl, sisoMarginalMeasure_apply_inr_inl,
    sisoMarginalMeasure_apply_inr_inr]
  simp only [mul_left_comm]

/-- Transport of an integral under `IsStandingSisoRandomModel` to `splitSisoTarget`. -/
theorem integral_model_eq_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} {ρ_r ρ_d : ℝ} {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ}
    (hModel : IsStandingSisoRandomModel μ N Q ρ_r ρ_d h_r h_d φ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) → E)
    (hF : AEStronglyMeasurable F (splitSisoTarget N Q ρ_r ρ_d)) :
    ∫ ω, F (fun n ↦ h_r n ω, h_d ω, fun q n ↦ φ q n ω) ∂μ =
      ∫ p, F p ∂splitSisoTarget N Q ρ_r ρ_d := by
  have hlaw : HasLaw (fun ω ↦ (fun n ↦ h_r n ω, h_d ω, fun q n ↦ φ q n ω))
      (splitSisoTarget N Q ρ_r ρ_d) μ :=
    (measurePreserving_splitSisoEquiv N Q ρ_r ρ_d).fun_comp_hasLaw (hasLaw_family_of_model hModel)
  exact hlaw.integral_comp hF

/-- Transport of an integral under `IsStandingSisoRandomModel` to `elemSplitSisoTarget`. -/
theorem integral_model_eq_elemSplit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} {ρ_r ρ_d : ℝ} {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ}
    (hModel : IsStandingSisoRandomModel μ N Q ρ_r ρ_d h_r h_d φ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ × (Fin N → ℂ × (Fin Q → ℂ)) → E)
    (hF : AEStronglyMeasurable F (elemSplitSisoTarget N Q ρ_r ρ_d)) :
    ∫ ω, F (h_d ω, fun n ↦ (h_r n ω, fun q ↦ φ q n ω)) ∂μ =
      ∫ p, F p ∂elemSplitSisoTarget N Q ρ_r ρ_d := by
  have hlaw : HasLaw (fun ω ↦ (h_d ω, fun n ↦ (h_r n ω, fun q ↦ φ q n ω)))
      (elemSplitSisoTarget N Q ρ_r ρ_d) μ :=
    (measurePreserving_elemSplitSisoEquiv N Q ρ_r ρ_d).fun_comp_hasLaw
      (hasLaw_family_of_model hModel)
  exact hlaw.integral_comp hF

/-! ### 2. Average Received Power (`eq4-10`, `eq4-22`) and Squared Repair of `(4-10)` -/

/-- Instantaneous maximum squared channel gain across `Q` random RIS phase configurations for a
SISO channel with `N` reflecting elements (`eq4-10`, `eq4-22`). -/
def sisoMaxChannelGain {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
    (fun q ↦ ‖(∑ n : Fin N, φ q n * star (h_r n)) + star h_d‖ ^ 2)

/-- Unfolding formula for `sisoMaxChannelGain`. -/
theorem sisoMaxChannelGain_def {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) :
    sisoMaxChannelGain hQ h_r h_d φ =
      Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
        (fun q ↦ ‖(∑ n : Fin N, φ q n * star (h_r n)) + star h_d‖ ^ 2) := by rfl

/-- Nonnegativity of `sisoMaxChannelGain`. -/
theorem sisoMaxChannelGain_nonneg {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) : 0 ≤ sisoMaxChannelGain hQ h_r h_d φ :=
  (sq_nonneg _).trans (Finset.le_sup'
    (fun q ↦ ‖(∑ n : Fin N, φ q n * star (h_r n)) + star h_d‖ ^ 2)
    (Finset.mem_univ ⟨0, hQ⟩))

/-- Canonical deterministic slot index `q_hat : Fin Q` maximizing the squared effective channel
gain `‖∑ n, φ q n * star (h_r n) + star h_d‖ ^ 2`. -/
def sisoBestSlot {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) : Fin Q :=
  let val : Fin Q → ℝ := fun q ↦ ‖(∑ n : Fin N, φ q n * star (h_r n)) + star h_d‖ ^ 2
  let m : ℝ := Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ val
  (Finset.univ.filter (fun q ↦ val q = m)).min' (by
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hQ⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin Q)).Nonempty) val
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq.symm⟩⟩)

/-- Unfolding formula for `sisoBestSlot`. -/
theorem sisoBestSlot_def {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) :
    sisoBestSlot hQ h_r h_d φ =
      let val : Fin Q → ℝ := fun q ↦ ‖(∑ n : Fin N, φ q n * star (h_r n)) + star h_d‖ ^ 2
      let m : ℝ := Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ val
      (Finset.univ.filter (fun q ↦ val q = m)).min' (by
        obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup'
          (⟨⟨0, hQ⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin Q)).Nonempty) val
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq.symm⟩⟩) := by rfl

/-- Evaluating the squared effective channel gain at `sisoBestSlot` equals `sisoMaxChannelGain`. -/
theorem sisoMaxChannelGain_eq_bestSlot {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) :
    sisoMaxChannelGain hQ h_r h_d φ =
      ‖(∑ n : Fin N, φ (sisoBestSlot hQ h_r h_d φ) n * star (h_r n)) + star h_d‖ ^ 2 := by
  let val : Fin Q → ℝ := fun q ↦ ‖(∑ n : Fin N, φ q n * star (h_r n)) + star h_d‖ ^ 2
  let m : ℝ := Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ val
  exact ((Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun q ↦ val q = m)) _)).2).symm

/-- Average received power `P_u` at the SISO user under random RIS configuration over `Q`
training slots (`eq4-10`, `eq4-22`). -/
def sisoRandomTrainingPower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N Q : ℕ}
    (hQ : 1 ≤ Q) (P : ℝ) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ)
    (φ : Fin Q → Fin N → Ω → ℂ) : ℝ :=
  P * ∫ ω, sisoMaxChannelGain hQ (fun n ↦ h_r n ω) (h_d ω) (fun q n ↦ φ q n ω) ∂μ

/-- Unfolding formula for `sisoRandomTrainingPower`. -/
theorem sisoRandomTrainingPower_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N Q : ℕ}
    (hQ : 1 ≤ Q) (P : ℝ) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ)
    (φ : Fin Q → Fin N → Ω → ℂ) :
    sisoRandomTrainingPower μ hQ P h_r h_d φ =
      P * ∫ ω, sisoMaxChannelGain hQ (fun n ↦ h_r n ω) (h_d ω) (fun q n ↦ φ q n ω) ∂μ := by rfl

/-- Nonnegativity of `sisoRandomTrainingPower` when `0 ≤ P`. -/
theorem sisoRandomTrainingPower_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N Q : ℕ}
    (hQ : 1 ≤ Q) {P : ℝ} (hP : 0 ≤ P) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ)
    (φ : Fin Q → Fin N → Ω → ℂ) :
    0 ≤ sisoRandomTrainingPower μ hQ P h_r h_d φ :=
  mul_nonneg hP (integral_nonneg fun _ ↦ sisoMaxChannelGain_nonneg hQ _ _ _)

/-- Measurability of a nonempty `Finset.sup'` of real-valued measurable functions. -/
theorem measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Measurability of `sisoMaxChannelGain` on `(Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ)`. -/
theorem measurable_sisoMaxChannelGain {N Q : ℕ} (hQ : 1 ≤ Q) :
    Measurable (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) ↦
      sisoMaxChannelGain hQ p.1 p.2.1 p.2.2) := by
  simp_rw [sisoMaxChannelGain_def]
  refine measurable_finset_sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ _ fun q _ ↦ ?_
  fun_prop

/-- Integrability of `sisoMaxChannelGain` against `splitSisoTarget N Q ρ_r ρ_d`. -/
theorem integrable_sisoMaxChannelGain_split {N Q : ℕ} (hQ : 1 ≤ Q) (ρ_r ρ_d : ℝ) :
    Integrable (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) ↦
        sisoMaxChannelGain hQ p.1 p.2.1 p.2.2)
      (splitSisoTarget N Q ρ_r ρ_d) := by
  rw [splitSisoTarget_def]
  have hae : ∀ᵐ p ∂((Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r).prod
      ((scaledComplexGaussianMeasure ρ_d).prod
        (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin N ↦ unitPhaseMeasure))),
      ∀ q : Fin Q, ∀ n : Fin N, ‖p.2.2 q n‖ = 1 := by
    refine ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun n ↦ ?_
    have hmp : MeasurePreserving
        (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) ↦ p.2.2 q n)
        ((Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r).prod
          ((scaledComplexGaussianMeasure ρ_d).prod
            (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin N ↦ unitPhaseMeasure)))
        unitPhaseMeasure :=
      ((measurePreserving_eval (fun _ : Fin N ↦ unitPhaseMeasure) n).comp
        (measurePreserving_eval (fun _ : Fin Q ↦ Measure.pi fun _ ↦ unitPhaseMeasure) q)).comp
        (measurePreserving_snd.comp measurePreserving_snd)
    have hae1 : ∀ᵐ z ∂unitPhaseMeasure, ‖z‖ = 1 := ae_norm_eq_one_unitPhaseMeasure
    rw [← hmp.map_eq,
      ae_map_iff hmp.measurable.aemeasurable
        (measurableSet_eq_fun (by fun_prop) measurable_const)] at hae1
    exact hae1
  have hsum : Integrable (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) ↦
      ∑ n : Fin N, ‖p.1 n‖ ^ 2)
      ((Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r).prod
        ((scaledComplexGaussianMeasure ρ_d).prod
          (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin N ↦ unitPhaseMeasure))) := by
    refine integrable_finsetSum Finset.univ fun n _ ↦ ?_
    have hmp : MeasurePreserving
        (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) ↦ p.1 n)
        ((Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r).prod
          ((scaledComplexGaussianMeasure ρ_d).prod
            (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin N ↦ unitPhaseMeasure)))
        (scaledComplexGaussianMeasure ρ_r) :=
      (measurePreserving_eval (fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r) n).comp
        measurePreserving_fst
    exact hmp.integrable_comp_of_integrable (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)
  have hd : Integrable (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) ↦ ‖p.2.1‖ ^ 2)
      ((Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r).prod
        ((scaledComplexGaussianMeasure ρ_d).prod
          (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin N ↦ unitPhaseMeasure))) := by
    have hmp : MeasurePreserving
        (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) ↦ p.2.1)
        ((Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r).prod
          ((scaledComplexGaussianMeasure ρ_d).prod
            (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin N ↦ unitPhaseMeasure)))
        (scaledComplexGaussianMeasure ρ_d) :=
      measurePreserving_fst.comp measurePreserving_snd
    exact hmp.integrable_comp_of_integrable (integrable_norm_sq_scaledComplexGaussianMeasure ρ_d)
  have hdom : Integrable (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) ↦
      ((N + 1 : ℕ) : ℝ) * ((∑ n : Fin N, ‖p.1 n‖ ^ 2) + ‖p.2.1‖ ^ 2))
      ((Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r).prod
        ((scaledComplexGaussianMeasure ρ_d).prod
          (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin N ↦ unitPhaseMeasure))) :=
    (hsum.add hd).const_mul _
  refine hdom.mono' (measurable_sisoMaxChannelGain hQ).aestronglyMeasurable ?_
  filter_upwards [hae] with p hp
  rw [Real.norm_of_nonneg (sisoMaxChannelGain_nonneg hQ _ _ _)]
  refine Finset.sup'_le _ _ fun q _ ↦ ?_
  have hle : ‖(∑ n : Fin N, p.2.2 q n * star (p.1 n)) + star p.2.1‖ ≤
      (∑ n : Fin N, ‖p.1 n‖) + ‖p.2.1‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [norm_mul, hp q n, one_mul, norm_star]
  have hsq1 : ‖(∑ n : Fin N, p.2.2 q n * star (p.1 n)) + star p.2.1‖ ^ 2 ≤
      ((∑ n : Fin N, ‖p.1 n‖) + ‖p.2.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  let c : Fin (N + 1) → ℝ := Fin.cons ‖p.2.1‖ (fun n ↦ ‖p.1 n‖)
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1)))) (f := c)
  simp only [Finset.card_fin, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, c] at hcs
  have hsum_eq : ‖p.2.1‖ + ∑ n : Fin N, ‖p.1 n‖ = (∑ n : Fin N, ‖p.1 n‖) + ‖p.2.1‖ := add_comm _ _
  have hsq_eq : ‖p.2.1‖ ^ 2 + ∑ n : Fin N, ‖p.1 n‖ ^ 2 = (∑ n : Fin N, ‖p.1 n‖ ^ 2) + ‖p.2.1‖ ^ 2 :=
    add_comm _ _
  linarith

/-- Squared repair of `eq4-10`: for `N = 1`, `sisoRandomTrainingPower` (with `^2` inside `\max`)
matches `P * E[‖h^*‖^2]` where `h^*` is the effective channel selected by `sisoBestSlot`. -/
theorem eq4_10_repaired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Q : ℕ} (hQ : 1 ≤ Q)
    (P : ℝ) (h_r : Fin 1 → Ω → ℂ) (h_d : Ω → ℂ) (φ : Fin Q → Fin 1 → Ω → ℂ) :
    sisoRandomTrainingPower μ hQ P h_r h_d φ =
      P * ∫ ω, ‖φ (sisoBestSlot hQ (fun n ↦ h_r n ω) (h_d ω) (fun q n ↦ φ q n ω)) 0 ω *
        star (h_r 0 ω) + star (h_d ω)‖ ^ 2 ∂μ := by
  rw [sisoRandomTrainingPower_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [sisoMaxChannelGain_eq_bestSlot hQ, Fin.sum_univ_one]

/-! ### 3. Proposition 1 (`eq4-11`, Appendix A `eq4-13`..`eq4-21`) -/

/-- Unit direction of a complex number, defaulting to `1` at `0`. -/
def unitDir (w : ℂ) : ℂ :=
  if w = 0 then 1 else w / (‖w‖ : ℂ)

/-- Unfolding formula for `unitDir`. -/
theorem unitDir_def (w : ℂ) :
    unitDir w = if w = 0 then 1 else w / (‖w‖ : ℂ) := by rfl

/-- `unitDir w` always has unit modulus. -/
@[simp, grind =]
theorem norm_unitDir (w : ℂ) : ‖unitDir w‖ = 1 := by
  by_cases hw : w = 0
  · simp [unitDir_def, hw]
  · simp only [unitDir_def, hw, ↓reduceIte, norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr hw)

/-- Multiplying `unitDir w` by `‖w‖` recovers `w`. -/
@[simp, grind =]
theorem norm_mul_unitDir (w : ℂ) : (‖w‖ : ℂ) * unitDir w = w := by
  by_cases hw : w = 0
  · simp [unitDir_def, hw]
  · simp only [unitDir_def, hw, ↓reduceIte]
    exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))

/-- Expansion of `‖ψ * star z₁ + star z₂‖ ^ 2` for unit-modulus `ψ`. -/
theorem norm_sq_phase_mul_add {ψ z₁ z₂ : ℂ} (hψ : ‖ψ‖ = 1) :
    ‖ψ * star z₁ + star z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 +
        2 * ‖z₁‖ * ‖z₂‖ * (star ψ * unitDir (z₁ * star z₂)).re := by
  have h1 : ‖ψ * star z₁ + star z₂‖ ^ 2 =
      ‖ψ * star z₁‖ ^ 2 + ‖star z₂‖ ^ 2 + 2 * (ψ * star z₁ * star (star z₂)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp [Complex.mul_re]
  rw [h1, norm_mul, hψ, one_mul, norm_star, norm_star]
  have hre : (ψ * star z₁ * star (star z₂)).re =
      ‖z₁‖ * ‖z₂‖ * (star ψ * unitDir (z₁ * star z₂)).re := by
    have hconj : (ψ * star z₁ * star (star z₂)).re = (star ψ * (z₁ * star z₂)).re := by
      rw [← Complex.conj_re (ψ * star z₁ * star (star z₂))]
      congr 1
      simp [mul_comm, mul_left_comm]
    rw [hconj]
    nth_rw 1 [← norm_mul_unitDir (z₁ * star z₂)]
    rw [norm_mul, norm_star]
    push_cast
    have hmul : star ψ * ((‖z₁‖ : ℂ) * (‖z₂‖ : ℂ) * unitDir (z₁ * star z₂)) =
        (((‖z₁‖ * ‖z₂‖ : ℝ) : ℂ)) * (star ψ * unitDir (z₁ * star z₂)) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hre]
  ring

/-- Affine scaling commutes with nonempty finite supremum when the multiplier is nonnegative. -/
theorem sup'_const_add_mul_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (f : ι → ℝ) :
    s.sup' hs (fun i ↦ a + b * f i) = a + b * s.sup' hs f := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hb) a
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hfi]
    exact Finset.le_sup' (fun j ↦ a + b * f j) hi

/-- **Proposition 1 (`eq4-11`)**: exact average received power at the SISO user for `N = 1`
under `Q ≥ 1` random RIS phase configurations. -/
theorem proposition_1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Q : ℕ} (hQ : 1 ≤ Q)
    (P : ℝ) {ρ_r ρ_d : ℝ} (hρr : 0 ≤ ρ_r) (hρd : 0 ≤ ρ_d) {h_r h_d : Ω → ℂ}
    {φ : Fin Q → Ω → ℂ}
    (hModel : IsStandingSisoRandomModel μ 1 Q ρ_r ρ_d (fun _ ↦ h_r) h_d (fun q _ ↦ φ q)) :
    P * ∫ ω, Finset.sup' (Finset.univ : Finset (Fin Q)) ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
        (fun q ↦ ‖φ q ω * star (h_r ω) + star (h_d ω)‖ ^ 2) ∂μ =
      P * (ρ_r ^ 2 + ρ_d ^ 2 +
        (Real.pi / 2) * ρ_r * ρ_d * randomTrainingGainCoeff Q) := by
  have heq_gain :
      P * ∫ ω, Finset.sup' (Finset.univ : Finset (Fin Q)) ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
          (fun q ↦ ‖φ q ω * star (h_r ω) + star (h_d ω)‖ ^ 2) ∂μ =
        sisoRandomTrainingPower μ hQ P (fun _ : Fin 1 ↦ h_r) h_d (fun q (_ : Fin 1) ↦ φ q) := by
    rw [sisoRandomTrainingPower_def]
    simp [sisoMaxChannelGain_def]
  rw [heq_gain, sisoRandomTrainingPower_def,
    integral_model_eq_split hModel _ (measurable_sisoMaxChannelGain hQ).aestronglyMeasurable]
  congr 1
  have hint_split := integrable_sisoMaxChannelGain_split (N := 1) hQ ρ_r ρ_d
  rw [splitSisoTarget_def] at hint_split ⊢
  rw [integral_prod _ hint_split]
  have hinner_d : ∀ z_r : Fin 1 → ℂ,
      Integrable (fun p : ℂ × (Fin Q → Fin 1 → ℂ) ↦
          sisoMaxChannelGain hQ z_r p.1 p.2)
        ((scaledComplexGaussianMeasure ρ_d).prod
          (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin 1 ↦ unitPhaseMeasure)) →
      ∫ p : ℂ × (Fin Q → Fin 1 → ℂ), sisoMaxChannelGain hQ z_r p.1 p.2
          ∂((scaledComplexGaussianMeasure ρ_d).prod
            (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin 1 ↦ unitPhaseMeasure)) =
        ‖z_r 0‖ ^ 2 + ρ_d ^ 2 +
          2 * ‖z_r 0‖ * ((Real.sqrt Real.pi / 2) * ρ_d) * randomTrainingGainCoeff Q := by
    intro z_r hz_r
    rw [integral_prod _ hz_r]
    have hphi_eval : ∀ z_d : ℂ,
        ∫ ψ : Fin Q → Fin 1 → ℂ, sisoMaxChannelGain hQ z_r z_d ψ
            ∂(Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin 1 ↦ unitPhaseMeasure) =
          ‖z_r 0‖ ^ 2 + ‖z_d‖ ^ 2 +
            2 * ‖z_r 0‖ * ‖z_d‖ * randomTrainingGainCoeff Q := by
      intro z_d
      let μ_φ : Measure (Fin Q → Fin 1 → ℂ) :=
        Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin 1 ↦ unitPhaseMeasure
      have hae_ψ : ∀ᵐ ψ ∂μ_φ, ∀ q : Fin Q, ‖ψ q 0‖ = 1 := by
        refine ae_all_iff.mpr fun q ↦ ?_
        have hmp : MeasurePreserving (fun ψ : Fin Q → Fin 1 → ℂ ↦ ψ q 0) μ_φ unitPhaseMeasure :=
          (measurePreserving_eval (fun _ : Fin 1 ↦ unitPhaseMeasure) 0).comp
            (measurePreserving_eval _ q)
        have hae1 : ∀ᵐ z ∂unitPhaseMeasure, ‖z‖ = 1 := ae_norm_eq_one_unitPhaseMeasure
        rw [← hmp.map_eq,
          ae_map_iff hmp.measurable.aemeasurable
            (measurableSet_eq_fun (by fun_prop) measurable_const)] at hae1
        exact hae1
      have hae_eq :
          (fun ψ : Fin Q → Fin 1 → ℂ ↦ sisoMaxChannelGain hQ z_r z_d ψ) =ᵐ[μ_φ]
            fun ψ ↦ ‖z_r 0‖ ^ 2 + ‖z_d‖ ^ 2 +
              2 * ‖z_r 0‖ * ‖z_d‖ *
                Finset.sup' (Finset.univ : Finset (Fin Q)) ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
                  (fun q ↦ (star (ψ q 0) * unitDir (z_r 0 * star z_d)).re) := by
        filter_upwards [hae_ψ] with ψ hψ
        simp only [sisoMaxChannelGain_def, Fin.sum_univ_one]
        have hterm : (fun q : Fin Q ↦ ‖ψ q 0 * star (z_r 0) + star z_d‖ ^ 2) =
            fun q ↦ (‖z_r 0‖ ^ 2 + ‖z_d‖ ^ 2) +
              (2 * ‖z_r 0‖ * ‖z_d‖) * (star (ψ q 0) * unitDir (z_r 0 * star z_d)).re := by
          funext q
          rw [norm_sq_phase_mul_add (hψ q), mul_assoc, mul_assoc]
        rw [hterm]
        exact sup'_const_add_mul_nonneg ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ _ (by positivity) _
      rw [integral_congr_ae hae_eq]
      have hsup_int : Integrable (fun ψ : Fin Q → Fin 1 → ℂ ↦
          Finset.sup' (Finset.univ : Finset (Fin Q)) ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
            (fun q ↦ (star (ψ q 0) * unitDir (z_r 0 * star z_d)).re)) μ_φ := by
        refine Integrable.of_bound (measurable_finset_sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ _
          fun q _ ↦ by fun_prop).aestronglyMeasurable 1 ?_
        filter_upwards [hae_ψ] with ψ hψ
        have hbd : ∀ q : Fin Q,
            |(star (ψ q 0) * unitDir (z_r 0 * star z_d)).re| ≤ 1 := fun q ↦ by
          refine (Complex.abs_re_le_norm _).trans_eq ?_
          rw [norm_mul, norm_star, hψ q, norm_unitDir, mul_one]
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(abs_le.mp (hbd ⟨0, hQ⟩)).1.trans
            (Finset.le_sup' (fun q ↦ (star (ψ q 0) * unitDir (z_r 0 * star z_d)).re)
              (Finset.mem_univ ⟨0, hQ⟩)),
          Finset.sup'_le _ _ fun q _ ↦ (abs_le.mp (hbd q)).2⟩
      have _ : IsProbabilityMeasure μ_φ := Measure.pi.instIsProbabilityMeasure _
      rw [integral_add (integrable_const _) (hsup_int.const_mul _), integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul]
      have hmax_re :
          ∫ ψ : Fin Q → Fin 1 → ℂ,
              Finset.sup' (Finset.univ : Finset (Fin Q)) ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
                (fun q ↦ (star (ψ q 0) * unitDir (z_r 0 * star z_d)).re) ∂μ_φ =
            randomTrainingGainCoeff Q := by
        have hindep : iIndepFun (fun q (ψ : Fin Q → Fin 1 → ℂ) ↦ ψ q 0) μ_φ :=
          iIndepFun_pi (X := fun (_ : Fin Q) (f : Fin 1 → ℂ) ↦ f 0)
            fun _ ↦ (measurable_pi_apply 0).aemeasurable
        have hlaw : ∀ q : Fin Q,
            HasLaw (fun ψ : Fin Q → Fin 1 → ℂ ↦ ψ q 0) unitPhaseMeasure μ_φ := fun q ↦
          ((measurePreserving_eval (fun _ : Fin 1 ↦ unitPhaseMeasure) 0).comp
            (measurePreserving_eval _ q)).hasLaw
        exact integral_max_re_star_mul_iid_unitPhaseMeasure hQ hindep hlaw
          (norm_unitDir (z_r 0 * star z_d))
      rw [hmax_re, mul_assoc]
    have hae_z_r : (fun z_d : ℂ ↦ ∫ ψ : Fin Q → Fin 1 → ℂ,
          sisoMaxChannelGain hQ z_r z_d ψ
            ∂(Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin 1 ↦ unitPhaseMeasure)) =
        fun z_d ↦ ‖z_r 0‖ ^ 2 + ‖z_d‖ ^ 2 +
          2 * ‖z_r 0‖ * ‖z_d‖ * randomTrainingGainCoeff Q :=
      funext hphi_eval
    rw [hae_z_r]
    have hint1 : Integrable (fun z_d : ℂ ↦ ‖z_r 0‖ ^ 2 + ‖z_d‖ ^ 2)
        (scaledComplexGaussianMeasure ρ_d) :=
      (integrable_const _).add (integrable_norm_sq_scaledComplexGaussianMeasure ρ_d)
    have hint2 : Integrable (fun z_d : ℂ ↦ 2 * ‖z_r 0‖ * ‖z_d‖ * randomTrainingGainCoeff Q)
        (scaledComplexGaussianMeasure ρ_d) := by
      have hrew : (fun z_d : ℂ ↦ 2 * ‖z_r 0‖ * ‖z_d‖ * randomTrainingGainCoeff Q) =
          fun z_d ↦ (2 * ‖z_r 0‖ * randomTrainingGainCoeff Q) * ‖z_d‖ := by
        funext z_d; ring
      rw [hrew]
      exact (integrable_norm_scaledComplexGaussianMeasure ρ_d).const_mul _
    rw [integral_add hint1 hint2,
      integral_add (integrable_const _) (integrable_norm_sq_scaledComplexGaussianMeasure ρ_d),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_norm_sq_scaledComplexGaussianMeasure]
    have hrew : (fun z_d : ℂ ↦ 2 * ‖z_r 0‖ * ‖z_d‖ * randomTrainingGainCoeff Q) =
        fun z_d ↦ (2 * ‖z_r 0‖ * randomTrainingGainCoeff Q) * ‖z_d‖ := by
      funext z_d; ring
    rw [hrew, integral_const_mul, integral_norm_scaledComplexGaussianMeasure, abs_of_nonneg hρd]
    ring
  have hae_outer :
      (fun z_r : Fin 1 → ℂ ↦
        ∫ p : ℂ × (Fin Q → Fin 1 → ℂ), sisoMaxChannelGain hQ z_r p.1 p.2
          ∂((scaledComplexGaussianMeasure ρ_d).prod
            (Measure.pi fun _ : Fin Q ↦ Measure.pi fun _ : Fin 1 ↦ unitPhaseMeasure))) =ᵐ[
        Measure.pi fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r]
      fun z_r ↦ ‖z_r 0‖ ^ 2 + ρ_d ^ 2 +
        2 * ‖z_r 0‖ * ((Real.sqrt Real.pi / 2) * ρ_d) * randomTrainingGainCoeff Q := by
    filter_upwards [hint_split.prod_right_ae] with z_r hz_r
    exact hinner_d z_r hz_r
  rw [integral_congr_ae hae_outer]
  have hmp0 : MeasurePreserving (fun z_r : Fin 1 → ℂ ↦ z_r 0)
      (Measure.pi fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r)
      (scaledComplexGaussianMeasure ρ_r) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r) 0
  have hint_sq : Integrable (fun z_r : Fin 1 → ℂ ↦ ‖z_r 0‖ ^ 2)
      (Measure.pi fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r) :=
    hmp0.integrable_comp_of_integrable (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)
  have hint_norm : Integrable (fun z_r : Fin 1 → ℂ ↦ ‖z_r 0‖)
      (Measure.pi fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r) :=
    hmp0.integrable_comp_of_integrable (integrable_norm_scaledComplexGaussianMeasure ρ_r)
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r) :=
    Measure.pi.instIsProbabilityMeasure _
  have hint1' : Integrable (fun z_r : Fin 1 → ℂ ↦ ‖z_r 0‖ ^ 2 + ρ_d ^ 2)
      (Measure.pi fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r) :=
    hint_sq.add (integrable_const _)
  have hint2' : Integrable (fun z_r : Fin 1 → ℂ ↦
        2 * ‖z_r 0‖ * ((Real.sqrt Real.pi / 2) * ρ_d) * randomTrainingGainCoeff Q)
      (Measure.pi fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r) := by
    have hrew : (fun z_r : Fin 1 → ℂ ↦
          2 * ‖z_r 0‖ * ((Real.sqrt Real.pi / 2) * ρ_d) * randomTrainingGainCoeff Q) =
        fun z_r ↦ (2 * ((Real.sqrt Real.pi / 2) * ρ_d) * randomTrainingGainCoeff Q) * ‖z_r 0‖ :=
      funext fun _ ↦ by ring
    rw [hrew]; exact hint_norm.const_mul _
  rw [integral_add hint1' hint2', integral_add hint_sq (integrable_const _), integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hrew : (fun z_r : Fin 1 → ℂ ↦
        2 * ‖z_r 0‖ * ((Real.sqrt Real.pi / 2) * ρ_d) * randomTrainingGainCoeff Q) =
      fun z_r ↦ (2 * ((Real.sqrt Real.pi / 2) * ρ_d) * randomTrainingGainCoeff Q) * ‖z_r 0‖ :=
    funext fun _ ↦ by ring
  have hsq_val :
      ∫ z_r : Fin 1 → ℂ, ‖z_r 0‖ ^ 2
          ∂(Measure.pi fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r) =
        ρ_r ^ 2 := by
    rw [show (fun z_r : Fin 1 → ℂ ↦ ‖z_r 0‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ (fun z_r ↦ z_r 0)
        from rfl,
      hmp0.hasLaw.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
        (continuous_norm.pow 2).measurable.aestronglyMeasurable,
      integral_norm_sq_scaledComplexGaussianMeasure]
  have hnorm_val :
      ∫ z_r : Fin 1 → ℂ, ‖z_r 0‖
          ∂(Measure.pi fun _ : Fin 1 ↦ scaledComplexGaussianMeasure ρ_r) =
        (Real.sqrt Real.pi / 2) * ρ_r := by
    rw [show (fun z_r : Fin 1 → ℂ ↦ ‖z_r 0‖) = (fun z : ℂ ↦ ‖z‖) ∘ (fun z_r ↦ z_r 0) from rfl,
      hmp0.hasLaw.integral_comp (f := fun z : ℂ ↦ ‖z‖)
        continuous_norm.measurable.aestronglyMeasurable,
      integral_norm_scaledComplexGaussianMeasure, abs_of_nonneg hρr]
  rw [hrew, integral_const_mul, hsq_val, hnorm_val]
  rw [show 2 * (Real.sqrt Real.pi / 2 * ρ_d) * randomTrainingGainCoeff Q *
      (Real.sqrt Real.pi / 2 * ρ_r) =
      (Real.sqrt Real.pi * Real.sqrt Real.pi) / 2 * ρ_r * ρ_d * randomTrainingGainCoeff Q by ring,
    Real.mul_self_sqrt Real.pi_pos.le]

/-- Average received power at `N = 1` in terms of `sisoRandomTrainingPower`. -/
theorem sisoRandomTrainingPower_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Q : ℕ}
    (hQ : 1 ≤ Q) (P : ℝ) {ρ_r ρ_d : ℝ} (hρr : 0 ≤ ρ_r) (hρd : 0 ≤ ρ_d)
    {h_r : Fin 1 → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin 1 → Ω → ℂ}
    (hModel : IsStandingSisoRandomModel μ 1 Q ρ_r ρ_d h_r h_d φ) :
    sisoRandomTrainingPower μ hQ P h_r h_d φ =
      P * (ρ_r ^ 2 + ρ_d ^ 2 +
        (Real.pi / 2) * ρ_r * ρ_d * randomTrainingGainCoeff Q) := by
  have hModel' : IsStandingSisoRandomModel μ 1 Q ρ_r ρ_d (fun _ : Fin 1 ↦ h_r 0) h_d
      (fun (q : Fin Q) (_ : Fin 1) ↦ φ q 0) := by
    refine ⟨hModel.isProbability, fun _ ↦ hModel.law_hr 0, hModel.law_hd,
      fun q _ ↦ hModel.law_phi q 0, ?_⟩
    have heq : sisoRandomVarFamily (fun _ : Fin 1 ↦ h_r 0) h_d
        (fun (q : Fin Q) (_ : Fin 1) ↦ φ q 0) = sisoRandomVarFamily h_r h_d φ := by
      funext i ω
      rcases i with n | u | ⟨q, n⟩
      · simp [Fin.eq_zero n]
      · cases u; rfl
      · simp [Fin.eq_zero n]
    rw [heq]
    exact hModel.indep
  have hp := proposition_1 hQ P hρr hρd hModel'
  simpa [sisoRandomTrainingPower_def, sisoMaxChannelGain_def, Fin.sum_univ_one] using hp

/-- Special case of Proposition 1 at `Q = 1` (`P_u = P (ρ_r^2 + ρ_d^2)`). -/
theorem proposition_1_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (P : ℝ)
    {ρ_r ρ_d : ℝ} (hρr : 0 ≤ ρ_r) (hρd : 0 ≤ ρ_d) {h_r h_d : Ω → ℂ} {φ : Fin 1 → Ω → ℂ}
    (hModel : IsStandingSisoRandomModel μ 1 1 ρ_r ρ_d (fun _ ↦ h_r) h_d (fun q _ ↦ φ q)) :
    P * ∫ ω, Finset.sup' (Finset.univ : Finset (Fin 1)) ⟨0, Finset.mem_univ _⟩
        (fun q ↦ ‖φ q ω * star (h_r ω) + star (h_d ω)‖ ^ 2) ∂μ =
      P * (ρ_r ^ 2 + ρ_d ^ 2) := by
  rw [proposition_1 (Q := 1) le_rfl P hρr hρd hModel, randomTrainingGainCoeff_one,
    mul_zero, add_zero]

/-- Non-degenerate counterexample to the literal unsquared `eq4-10` (`bare_jrnl.tex:277`): at
`P = 1`, `N = 1`, `ρ_r = 1`, `ρ_d = 1`, for every `1 ≤ Q` there exists a standing SISO model with
almost-surely nonzero channels and unit-modulus phases where the unsquared RHS is strictly less
than the true squared channel gain `sisoRandomTrainingPower` (`2 + (π / 2) * g(Q)`). -/
theorem eq4_10_unsquared_counterexample {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (h_r : Fin 1 → Ω → ℂ) (h_d : Ω → ℂ) (φ : Fin Q → Fin 1 → Ω → ℂ),
      IsStandingSisoRandomModel μ 1 Q 1 1 h_r h_d φ ∧
      (∀ᵐ ω ∂μ, h_r 0 ω ≠ 0 ∧ h_d ω ≠ 0 ∧ ∀ q : Fin Q, ‖φ q 0 ω‖ = 1) ∧
      1 * ∫ ω, Finset.sup' (Finset.univ : Finset (Fin Q)) ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
        (fun q ↦ ‖φ q 0 ω * star (h_r 0 ω) + star (h_d ω)‖) ∂μ <
        sisoRandomTrainingPower μ hQ 1 h_r h_d φ ∧
      1 * ∫ ω, Finset.sup' (Finset.univ : Finset (Fin Q)) ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
        (fun q ↦ ‖φ q 0 ω * star (h_r 0 ω) + star (h_d ω)‖) ∂μ ≠
        sisoRandomTrainingPower μ hQ 1 h_r h_d φ := by
  let Ω := SisoRandomVarIndex 1 Q → ℂ
  let μ : Measure Ω := canonicalSisoMeasure 1 Q 1 1
  let h_r : Fin 1 → Ω → ℂ := fun n ω ↦ ω (.inl n)
  let h_d : Ω → ℂ := fun ω ↦ ω (.inr (.inl ()))
  let φ : Fin Q → Fin 1 → Ω → ℂ := fun q n ω ↦ ω (.inr (.inr (q, n)))
  have hModel := isStandingSisoRandomModel_canonical 1 Q 1 1
  have _ : IsProbabilityMeasure μ := hModel.isProbability
  refine ⟨Ω, inferInstance, μ, h_r, h_d, φ, hModel, ?_, ?_⟩
  · have hm0 : MeasurableSet {z : ℂ | z ≠ 0} := (measurableSet_singleton (0 : ℂ)).compl
    have h1 : ∀ᵐ ω ∂μ, h_r 0 ω ≠ 0 := by
      have hae : ∀ᵐ z ∂scaledComplexGaussianMeasure 1, z ≠ 0 :=
        ae_ne_zero_scaledComplexGaussianMeasure one_ne_zero
      rwa [← (hModel.law_hr 0).map_eq, ae_map_iff (hModel.law_hr 0).aemeasurable hm0] at hae
    have h2 : ∀ᵐ ω ∂μ, h_d ω ≠ 0 := by
      have hae : ∀ᵐ z ∂scaledComplexGaussianMeasure 1, z ≠ 0 :=
        ae_ne_zero_scaledComplexGaussianMeasure one_ne_zero
      rwa [← hModel.law_hd.map_eq, ae_map_iff hModel.law_hd.aemeasurable hm0] at hae
    have h3 : ∀ᵐ ω ∂μ, ∀ q : Fin Q, ‖φ q 0 ω‖ = 1 := by
      refine ae_all_iff.mpr fun q ↦ ?_
      have hae : ∀ᵐ z ∂unitPhaseMeasure, ‖z‖ = 1 := ae_norm_eq_one_unitPhaseMeasure
      rwa [← (hModel.law_phi q 0).map_eq, ae_map_iff (hModel.law_phi q 0).aemeasurable
        (measurableSet_eq_fun (by fun_prop) measurable_const)] at hae
    filter_upwards [h1, h2, h3] with ω ha hb hc using ⟨ha, hb, hc⟩
  · let X : Ω → ℝ := fun ω ↦ Finset.sup' (Finset.univ : Finset (Fin Q)) ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
      (fun q ↦ ‖φ q 0 ω * star (h_r 0 ω) + star (h_d ω)‖)
    have hX_nonneg (ω : Ω) : 0 ≤ X ω :=
      le_trans (norm_nonneg _) (Finset.le_sup' (f := fun q ↦
        ‖φ q 0 ω * star (h_r 0 ω) + star (h_d ω)‖) (Finset.mem_univ ⟨0, hQ⟩))
    have hX_sq (ω : Ω) : X ω ^ 2 =
        sisoMaxChannelGain hQ (fun n ↦ h_r n ω) (h_d ω) (fun q n ↦ φ q n ω) := by
      rw [sisoMaxChannelGain_def]
      have hmono : MonotoneOn (fun r : ℝ ↦ r ^ 2) (Set.Ici 0) :=
        fun a ha b _ hab ↦ pow_le_pow_left₀ ha hab 2
      refine le_antisymm ?_ ?_
      · obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
          (fun q : Fin Q ↦ ‖φ q 0 ω * star (h_r 0 ω) + star (h_d ω)‖)
        rw [show X ω = ‖φ q₀ 0 ω * star (h_r 0 ω) + star (h_d ω)‖ from hq₀]
        simpa only [Fin.sum_univ_one] using Finset.le_sup' (f := fun q : Fin Q ↦
          ‖(∑ n : Fin 1, φ q n ω * star (h_r n ω)) + star (h_d ω)‖ ^ 2) (Finset.mem_univ q₀)
      · refine Finset.sup'_le _ _ fun q _ ↦ ?_
        simpa only [Fin.sum_univ_one] using hmono (norm_nonneg _) (hX_nonneg ω)
          (Finset.le_sup' (f := fun q : Fin Q ↦
            ‖φ q 0 ω * star (h_r 0 ω) + star (h_d ω)‖) (Finset.mem_univ q))
    have hX_meas : Measurable X :=
      measurable_finset_sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ _ fun q _ ↦
        (((measurable_pi_apply (Sum.inr (Sum.inr (q, (0 : Fin 1))) : SisoRandomVarIndex 1 Q)).mul
          (continuous_star.measurable.comp
            (measurable_pi_apply (Sum.inl (0 : Fin 1) : SisoRandomVarIndex 1 Q)))).add
          (continuous_star.measurable.comp
            (measurable_pi_apply (Sum.inr (Sum.inl ()) : SisoRandomVarIndex 1 Q)))).norm
    have hX_sq_int : Integrable (fun ω ↦ X ω ^ 2) μ := by
      have hr_sq : Integrable (fun ω ↦ ‖h_r 0 ω‖ ^ 2) μ :=
        (hModel.law_hr 0).integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure 1)
      have hd_sq : Integrable (fun ω ↦ ‖h_d ω‖ ^ 2) μ :=
        hModel.law_hd.integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure 1)
      have hphi1 : ∀ᵐ ω ∂μ, ∀ q : Fin Q, ‖φ q 0 ω‖ = 1 := by
        refine ae_all_iff.mpr fun q ↦ ?_
        have hae : ∀ᵐ z ∂unitPhaseMeasure, ‖z‖ = 1 := ae_norm_eq_one_unitPhaseMeasure
        rwa [← (hModel.law_phi q 0).map_eq, ae_map_iff (hModel.law_phi q 0).aemeasurable
          (measurableSet_eq_fun (by fun_prop) measurable_const)] at hae
      refine ((hr_sq.add hd_sq).const_mul 2).mono' (hX_meas.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hphi1] with ω hφ1
      rw [Real.norm_of_nonneg (sq_nonneg _), hX_sq ω, sisoMaxChannelGain_def]
      refine Finset.sup'_le _ _ fun q _ ↦ ?_
      have hle : ‖(∑ n : Fin 1, φ q n ω * star (h_r n ω)) + star (h_d ω)‖ ≤
          ‖h_r 0 ω‖ + ‖h_d ω‖ := by
        rw [Fin.sum_univ_one]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hφ1 q, one_mul, norm_star, norm_star]
      have hsq : ‖(∑ n : Fin 1, φ q n ω * star (h_r n ω)) + star (h_d ω)‖ ^ 2 ≤
          (‖h_r 0 ω‖ + ‖h_d ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖h_r 0 ω‖ - ‖h_d ω‖)]
    have hX_int : Integrable X μ := by
      refine ((integrable_const (1 : ℝ)).add hX_sq_int).mono' hX_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hX_nonneg ω)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (X ω - 1)]
    have hpow_eq : sisoRandomTrainingPower μ hQ 1 h_r h_d φ =
        2 + (Real.pi / 2) * randomTrainingGainCoeff Q := by
      rw [sisoRandomTrainingPower_one hQ 1 zero_le_one zero_le_one hModel]
      ring
    have hX_sq_val : ∫ ω, X ω ^ 2 ∂μ = 2 + (Real.pi / 2) * randomTrainingGainCoeff Q := by
      have h1 : sisoRandomTrainingPower μ hQ 1 h_r h_d φ = ∫ ω, X ω ^ 2 ∂μ := by
        rw [sisoRandomTrainingPower_def, one_mul]
        simp_rw [hX_sq]
      linarith
    have hX_sq_ge : 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
      rw [hX_sq_val]
      have hg : 0 ≤ randomTrainingGainCoeff Q := randomTrainingGainCoeff_nonneg Q
      nlinarith [Real.pi_pos]
    let m := ∫ ω, X ω ∂μ
    have hcs : m ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
      have hsub : Integrable (fun ω ↦ X ω ^ 2 - 2 * m * X ω) μ := hX_sq_int.sub (hX_int.const_mul _)
      have hnn : 0 ≤ ∫ ω, (X ω ^ 2 - 2 * m * X ω) + m ^ 2 ∂μ :=
        integral_nonneg fun ω ↦ by
          rw [show (X ω ^ 2 - 2 * m * X ω) + m ^ 2 = (X ω - m) ^ 2 by ring]; exact sq_nonneg _
      rw [integral_add hsub (integrable_const (m ^ 2)), integral_sub hX_sq_int (hX_int.const_mul _),
        integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul] at hnn
      linarith
    have hlt : 1 * m < sisoRandomTrainingPower μ hQ 1 h_r h_d φ := by
      rw [one_mul, hpow_eq, ← hX_sq_val]
      nlinarith
    exact ⟨hlt, hlt.ne⟩

end Papers.arxiv_2105_14484
