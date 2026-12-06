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

public import Papers.arxiv_2104_11205.WassersteinDuality
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Section 3.1–3.4: Preorders, Affinity, Continuity, and Bernoulli Utilities

Formalizes Sections 3.1–3.4 of Ok & Weaver, *Lipschitz Bernoulli utility functions*
(`arXiv:2104.11205`, lines 490–636):

- **Main declarations**: `StrictPart`, `EquivPart`, `IsPreorderOn`, `IsTotalOn`, `probMix`,
  `IsProbConvex`, `IsDeltaOneConvex`, `IsWeaklyAffineOn`, `IsAffineOn`, `IsProbWeaklyAffine`,
  `IsProbAffine`, `IsDeltaOneWeaklyAffineOn`, `IsDeltaOneAffineOn`, `IsWeaklyAffine`,
  `IsAffinePreorder`, `IsTVSWeaklyAffineOn`, `IsTVSAffineOn`, `basiclemma_left`,
  `basiclemma_both`, `deltaOne_basiclemma_left`, `deltaOne_basiclemma_both`,
  `tvs_basiclemma_left`, `tvs_basiclemma_both`, `IsProbPairConvex`, `IsDeltaOnePairConvex`,
  `isWeaklyAffineOn_iff_convex_graph`, `isDeltaOneWeaklyAffineOn_iff_convex_graph`,
  `isWeaklyAffine_iff_convex_graph`, `isTVSWeaklyAffineOn_iff_convex_graph`, `minSupp`,
  `minSuppPreorder`, `discreteMetricSpace`, `minSuppDeltaOnePreorder`, `IsWeaklyContinuousOn`,
  `IsWeaklyContinuous`, `deltaOneWeakTopology`, `IsDeltaOneWeaklyContinuousOn`, `w1Topology`,
  `IsW1ContinuousOn`, `IsW1ContinuousPreorder`, `isW1ContinuousOn_of_isWeaklyContinuousOn`,
  `isW1ContinuousOn_of_isDeltaOneWeaklyContinuousOn`, `IsBernoulliUtilityOn`,
  `AdmitsBernoulliUtilityOn`, `AdmitsContinuousBoundedBernoulliUtilityOn`,
  `AdmitsContinuousBoundedBernoulliUtility`, `IsBernoulliMultiUtilityOn`,
  `IsBernoulliMultiUtility`, `IsLipZeroMultiUtility`, `IsLipschitzMultiUtility`.
- **Source correspondence**: Section 3.1 (lines 492–570, Lemma 3.1, minimum-support
  counterexample on `{1, ..., n}` for `n ≥ 2`), Section 3.2 (lines 571–580), and Sections 3.3–3.4
  (lines 581–635, eq. (12), eq. (13)).
- **Source discrepancies**: None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2104_11205

/-! ### 1. Generic relation parts and on-set preorders -/

section GenericRelations

/-- Strict (asymmetric) part `a ≻ b` of a binary relation `r`. -/
def StrictPart {α : Sort*} (r : α → α → Prop) (a b : α) : Prop := r a b ∧ ¬ r b a
theorem strictPart_def {α : Sort*} (r : α → α → Prop) (a b : α) :
    StrictPart r a b = (r a b ∧ ¬ r b a) := by rw [StrictPart]
@[simp] theorem strictPart_apply {α : Sort*} (r : α → α → Prop) (a b : α) :
    StrictPart r a b ↔ r a b ∧ ¬ r b a := by rw [StrictPart]

/-- Symmetric (indifference) part `a ∼ b` of a binary relation `r`. -/
def EquivPart {α : Sort*} (r : α → α → Prop) (a b : α) : Prop := r a b ∧ r b a
theorem equivPart_def {α : Sort*} (r : α → α → Prop) (a b : α) :
    EquivPart r a b = (r a b ∧ r b a) := by rw [EquivPart]
@[simp] theorem equivPart_apply {α : Sort*} (r : α → α → Prop) (a b : α) :
    EquivPart r a b ↔ r a b ∧ r b a := by rw [EquivPart]

theorem StrictPart.irrefl {α : Sort*} {r : α → α → Prop} (a : α) : ¬ StrictPart r a a :=
  fun h ↦ h.2 h.1
theorem StrictPart.asymm {α : Sort*} {r : α → α → Prop} {a b : α} (h : StrictPart r a b) :
    ¬ StrictPart r b a := fun h' ↦ h.2 h'.1
theorem EquivPart.symm {α : Sort*} {r : α → α → Prop} {a b : α} (h : EquivPart r a b) :
    EquivPart r b a := ⟨h.2, h.1⟩

/-- Reflexivity and transitivity of `r` restricted to a subset `S : Set α`. -/
def IsPreorderOn {α : Type*} (S : Set α) (r : α → α → Prop) : Prop :=
  (∀ a ∈ S, r a a) ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c
theorem isPreorderOn_def {α : Type*} (S : Set α) (r : α → α → Prop) :
    IsPreorderOn S r =
      ((∀ a ∈ S, r a a) ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c) := by
  rw [IsPreorderOn]
@[simp] theorem isPreorderOn_iff {α : Type*} (S : Set α) (r : α → α → Prop) :
    IsPreorderOn S r ↔
      (∀ a ∈ S, r a a) ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c := by
  rw [IsPreorderOn]

theorem IsPreorderOn.refl {α : Type*} {S : Set α} {r : α → α → Prop} (hr : IsPreorderOn S r)
    {a : α} (ha : a ∈ S) : r a a := hr.1 a ha
theorem IsPreorderOn.trans {α : Type*} {S : Set α} {r : α → α → Prop} (hr : IsPreorderOn S r)
    {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : r a b) (hbc : r b c) : r a c :=
  hr.2 a ha b hb c hc hab hbc
theorem IsPreorderOn.mono {α : Type*} {S₁ S₂ : Set α} {r : α → α → Prop} (hsub : S₁ ⊆ S₂)
    (hr : IsPreorderOn S₂ r) : IsPreorderOn S₁ r :=
  ⟨fun a ha ↦ hr.1 a (hsub ha), fun a ha b hb c hc ↦ hr.2 a (hsub ha) b (hsub hb) c (hsub hc)⟩
theorem isPreorderOn_univ_iff {α : Type*} (r : α → α → Prop) :
    IsPreorderOn Set.univ r ↔ IsPreorder α r :=
  ⟨fun h ↦ { refl := fun a ↦ h.1 a (mem_univ a),
             trans := fun a b c ↦ h.2 a (mem_univ a) b (mem_univ b) c (mem_univ c) },
    fun h ↦ ⟨fun a _ ↦ h.refl a, fun a _ b _ c _ hab hbc ↦ h.trans a b c hab hbc⟩⟩
theorem isPreorderOn_of_isPreorder {α : Type*} {r : α → α → Prop} (hr : IsPreorder α r)
    (S : Set α) : IsPreorderOn S r := ((isPreorderOn_univ_iff r).2 hr).mono (subset_univ S)
theorem IsPreorderOn.equivPart {α : Type*} {S : Set α} {r : α → α → Prop}
    (hr : IsPreorderOn S r) : IsPreorderOn S (EquivPart r) :=
  ⟨fun _ ha ↦ ⟨hr.refl ha, hr.refl ha⟩,
    fun _ ha _ hb _ hc hab hbc ↦ ⟨hr.trans ha hb hc hab.1 hbc.1, hr.trans hc hb ha hbc.2 hab.2⟩⟩
theorem IsPreorderOn.strictPart_trans {α : Type*} {S : Set α} {r : α → α → Prop}
    (hr : IsPreorderOn S r) {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : StrictPart r a b) (hbc : StrictPart r b c) : StrictPart r a c :=
  ⟨hr.trans ha hb hc hab.1 hbc.1, fun hca ↦ hbc.2 (hr.trans hc ha hb hca hab.1)⟩

/-- Totalness (completeness) of `r` restricted to `S : Set α`. -/
def IsTotalOn {α : Type*} (S : Set α) (r : α → α → Prop) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, r a b ∨ r b a
theorem isTotalOn_def {α : Type*} (S : Set α) (r : α → α → Prop) :
    IsTotalOn S r = (∀ a ∈ S, ∀ b ∈ S, r a b ∨ r b a) := by rw [IsTotalOn]
@[simp] theorem isTotalOn_iff {α : Type*} (S : Set α) (r : α → α → Prop) :
    IsTotalOn S r ↔ ∀ a ∈ S, ∀ b ∈ S, r a b ∨ r b a := by rw [IsTotalOn]
theorem isTotalOn_univ_iff {α : Type*} (r : α → α → Prop) : IsTotalOn Set.univ r ↔ Std.Total r :=
  ⟨fun h ↦ ⟨fun a b ↦ h a (mem_univ a) b (mem_univ b)⟩, fun h a _ b _ ↦ h.total a b⟩

end GenericRelations

/-! ### 2. Convex mixtures and convex subsets on $\Delta(X)$ and $\Delta_1(X)$ -/

section MixturesAndConvexity

section ProbMix

variable {X : Type*} [MeasurableSpace X]

/-- Convex mixture `(1 - t) • p + t • q` on `ProbabilityMeasure X` for `t ∈ [0, 1]`. -/
def probMix (p q : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ProbabilityMeasure X :=
  p.convexComb (a := ENNReal.ofReal (1 - t)) (b := ENNReal.ofReal t)
    (by rw [← ENNReal.ofReal_add (sub_nonneg.2 ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]) q
theorem probMix_def (p q : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    probMix p q ht0 ht1 =
      p.convexComb (a := ENNReal.ofReal (1 - t)) (b := ENNReal.ofReal t)
        (by rw [← ENNReal.ofReal_add (sub_nonneg.2 ht1) ht0, sub_add_cancel, ENNReal.ofReal_one])
        q := by rw [probMix]
@[simp] theorem toMeasure_probMix (p q : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ((probMix p q ht0 ht1 : ProbabilityMeasure X) : Measure X) =
      ENNReal.ofReal (1 - t) • (p : Measure X) + ENNReal.ofReal t • (q : Measure X) := by
  rw [probMix_def, ProbabilityMeasure.toMeasure_convexComb]
theorem probMix_apply (p q : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (s : Set X) :
    probMix p q ht0 ht1 s =
      (ENNReal.ofReal (1 - t)).toNNReal * p s + (ENNReal.ofReal t).toNNReal * q s := by
  rw [probMix_def, ProbabilityMeasure.convexComb_apply]
theorem probMix_eq_of_params (p q : ProbabilityMeasure X) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hab : a = b) : probMix p q ha0 ha1 = probMix p q hb0 hb1 := by
  subst hab; rfl
@[simp] theorem probMix_zero (p q : ProbabilityMeasure X) :
    probMix p q le_rfl zero_le_one = p := by
  apply ProbabilityMeasure.toMeasure_injective; simp [toMeasure_probMix]
@[simp] theorem probMix_one (p q : ProbabilityMeasure X) :
    probMix p q zero_le_one le_rfl = q := by
  apply ProbabilityMeasure.toMeasure_injective; simp [toMeasure_probMix]
@[simp] theorem probMix_self (p : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    probMix p p ht0 ht1 = p := by rw [probMix_def]; exact ProbabilityMeasure.convexComb_self _ _
theorem probMix_comm (p q : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    probMix p q ht0 ht1 = probMix q p (sub_nonneg.2 ht1) (sub_le_self 1 ht0) := by
  apply ProbabilityMeasure.toMeasure_injective; simp [toMeasure_probMix, add_comm]

theorem integral_probMix (p q : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {f : X → ℝ} (hfp : Integrable f (p : Measure X)) (hfq : Integrable f (q : Measure X)) :
    ∫ x, f x ∂((probMix p q ht0 ht1 : ProbabilityMeasure X) : Measure X) =
      (1 - t) * ∫ x, f x ∂(p : Measure X) + t * ∫ x, f x ∂(q : Measure X) := by
  rw [toMeasure_probMix,
    integral_add_measure (hfp.smul_measure ENNReal.ofReal_ne_top)
      (hfq.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht1), ENNReal.toReal_ofReal ht0]
  simp only [smul_eq_mul]

/-- A subset `S : Set (ProbabilityMeasure X)` is convex if closed under `convexComb`. -/
def IsProbConvex (S : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ⦃p q : ProbabilityMeasure X⦄, p ∈ S → q ∈ S →
    ∀ {a b : ℝ≥0∞} (hab : a + b = 1), p.convexComb hab q ∈ S
theorem isProbConvex_def (S : Set (ProbabilityMeasure X)) :
    IsProbConvex S = (∀ ⦃p q : ProbabilityMeasure X⦄, p ∈ S → q ∈ S →
      ∀ {a b : ℝ≥0∞} (hab : a + b = 1), p.convexComb hab q ∈ S) := by rw [IsProbConvex]
@[simp] theorem isProbConvex_iff (S : Set (ProbabilityMeasure X)) :
    IsProbConvex S ↔ ∀ ⦃p q : ProbabilityMeasure X⦄, p ∈ S → q ∈ S →
      ∀ {a b : ℝ≥0∞} (hab : a + b = 1), p.convexComb hab q ∈ S := by rw [IsProbConvex]

theorem univ_isProbConvex : IsProbConvex (Set.univ : Set (ProbabilityMeasure X)) :=
  fun _ _ _ _ _ _ _ ↦ mem_univ _
theorem IsProbConvex.probMix_mem {S : Set (ProbabilityMeasure X)} (hS : IsProbConvex S)
    {p q : ProbabilityMeasure X} (hp : p ∈ S) (hq : q ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    probMix p q ht0 ht1 ∈ S := hS hp hq _

theorem isProbConvex_iff_probMix (S : Set (ProbabilityMeasure X)) :
    IsProbConvex S ↔ ∀ ⦃p q : ProbabilityMeasure X⦄, p ∈ S → q ∈ S →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1), probMix p q ht0 ht1 ∈ S := by
  refine ⟨fun hS _ _ hp hq _ ht0 ht1 ↦ hS.probMix_mem hp hq ht0 ht1,
    fun h p q hp hq a b hab ↦ ?_⟩
  have ha_ne : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_ne : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  have hb1 : b.toReal ≤ 1 := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hab ▸ le_add_self)
  have ha_eq : ENNReal.ofReal (1 - b.toReal) = a := by
    have hsum : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha_ne hb_ne, hab, ENNReal.toReal_one]
    rw [show 1 - b.toReal = a.toReal by linarith, ENNReal.ofReal_toReal ha_ne]
  have heq : p.convexComb hab q = probMix p q hb0 hb1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_convexComb, toMeasure_probMix, ha_eq,
      ENNReal.ofReal_toReal hb_ne]
  simpa [heq] using h hp hq hb0 hb1

end ProbMix

section DeltaOneMix

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem coe_mix_eq_probMix (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (mix p q ht0 ht1 : ProbabilityMeasure X) =
      probMix (p : ProbabilityMeasure X) (q : ProbabilityMeasure X) ht0 ht1 := by
  rw [coe_mix, probMix_def]

/-- A subset `S : Set (TauCeti.WassersteinSpace 1 X)` is convex if closed under `mix`. -/
def IsDeltaOneConvex (S : Set (TauCeti.WassersteinSpace 1 X)) : Prop :=
  ∀ ⦃p q : TauCeti.WassersteinSpace 1 X⦄, p ∈ S → q ∈ S →
    ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1), mix p q ht0 ht1 ∈ S
theorem isDeltaOneConvex_def (S : Set (TauCeti.WassersteinSpace 1 X)) :
    IsDeltaOneConvex S = (∀ ⦃p q : TauCeti.WassersteinSpace 1 X⦄, p ∈ S → q ∈ S →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1), mix p q ht0 ht1 ∈ S) := by rw [IsDeltaOneConvex]
@[simp] theorem isDeltaOneConvex_iff (S : Set (TauCeti.WassersteinSpace 1 X)) :
    IsDeltaOneConvex S ↔ ∀ ⦃p q : TauCeti.WassersteinSpace 1 X⦄, p ∈ S → q ∈ S →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1), mix p q ht0 ht1 ∈ S := by rw [IsDeltaOneConvex]

theorem univ_isDeltaOneConvex :
    IsDeltaOneConvex (Set.univ : Set (TauCeti.WassersteinSpace 1 X)) :=
  fun _ _ _ _ _ _ _ ↦ mem_univ _

theorem isDeltaOneConvex_iff_isProbConvex_image (S : Set (TauCeti.WassersteinSpace 1 X)) :
    IsDeltaOneConvex S ↔
      IsProbConvex ((TauCeti.WassersteinSpace.toProbabilityMeasure (p := 1)) '' S) := by
  rw [isDeltaOneConvex_iff, isProbConvex_iff_probMix]
  constructor
  · rintro hS _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ t ht0 ht1
    exact ⟨mix p q ht0 ht1, hS hp hq ht0 ht1, coe_mix_eq_probMix p q ht0 ht1⟩
  · intro h p q hp hq t ht0 ht1
    obtain ⟨m, hmS, hm⟩ := h ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ht0 ht1
    rwa [← TauCeti.WassersteinSpace.ext (hm.trans (coe_mix_eq_probMix p q ht0 ht1).symm)]

end DeltaOneMix

end MixturesAndConvexity

/-! ### 3. Weak affinity, affinity, convex graphs, and basic mixture monotonicity -/

section AffinityProbabilityMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Weak affinity (independence) of a relation `r` on `S : Set (ProbabilityMeasure X)`. -/
def IsWeaklyAffineOn (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  ∀ ⦃p q z : ProbabilityMeasure X⦄, p ∈ S → q ∈ S → z ∈ S →
    ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
      r p q → r (probMix p z ht0 ht1.le) (probMix q z ht0 ht1.le)
theorem isWeaklyAffineOn_def (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsWeaklyAffineOn S r = (∀ ⦃p q z : ProbabilityMeasure X⦄, p ∈ S → q ∈ S → z ∈ S →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
        r p q → r (probMix p z ht0 ht1.le) (probMix q z ht0 ht1.le)) := by
  rw [IsWeaklyAffineOn]
@[simp] theorem isWeaklyAffineOn_iff (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsWeaklyAffineOn S r ↔ ∀ ⦃p q z : ProbabilityMeasure X⦄, p ∈ S → q ∈ S → z ∈ S →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
        r p q → r (probMix p z ht0 ht1.le) (probMix q z ht0 ht1.le) := by rw [IsWeaklyAffineOn]

/-- Affinity of a relation `r` on `S : Set (ProbabilityMeasure X)`. -/
def IsAffineOn (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  ∀ ⦃p q z : ProbabilityMeasure X⦄, p ∈ S → q ∈ S → z ∈ S →
    ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
      r p q ↔ r (probMix p z ht0 ht1.le) (probMix q z ht0 ht1.le)
theorem isAffineOn_def (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsAffineOn S r = (∀ ⦃p q z : ProbabilityMeasure X⦄, p ∈ S → q ∈ S → z ∈ S →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
        r p q ↔ r (probMix p z ht0 ht1.le) (probMix q z ht0 ht1.le)) := by rw [IsAffineOn]
@[simp] theorem isAffineOn_iff (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsAffineOn S r ↔ ∀ ⦃p q z : ProbabilityMeasure X⦄, p ∈ S → q ∈ S → z ∈ S →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
        r p q ↔ r (probMix p z ht0 ht1.le) (probMix q z ht0 ht1.le) := by rw [IsAffineOn]

/-- Full-domain weak affinity on `ProbabilityMeasure X`. -/
abbrev IsProbWeaklyAffine (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  IsWeaklyAffineOn Set.univ r
/-- Full-domain affinity on `ProbabilityMeasure X`. -/
abbrev IsProbAffine (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  IsAffineOn Set.univ r

theorem isProbWeaklyAffine_iff (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsProbWeaklyAffine r ↔ ∀ (p q z : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
      r p q → r (probMix p z ht0 ht1.le) (probMix q z ht0 ht1.le) :=
  ⟨fun h p q z _ ht0 ht1 hpq ↦ h (mem_univ p) (mem_univ q) (mem_univ z) ht0 ht1 hpq,
    fun h p q z _ _ _ _ ht0 ht1 hpq ↦ h p q z ht0 ht1 hpq⟩
theorem isProbAffine_iff (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsProbAffine r ↔ ∀ (p q z : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
      r p q ↔ r (probMix p z ht0 ht1.le) (probMix q z ht0 ht1.le) :=
  ⟨fun h p q z _ ht0 ht1 ↦ h (mem_univ p) (mem_univ q) (mem_univ z) ht0 ht1,
    fun h p q z _ _ _ _ ht0 ht1 ↦ h p q z ht0 ht1⟩

theorem IsAffineOn.isWeaklyAffineOn {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} (h : IsAffineOn S r) :
    IsWeaklyAffineOn S r := fun _ _ _ hp hq hz _ ht0 ht1 hpq ↦ (h hp hq hz ht0 ht1).1 hpq
/-- Affinity of `r` implies affinity of `EquivPart r`. -/
theorem IsAffineOn.equivPart {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} (h : IsAffineOn S r) :
    IsAffineOn S (EquivPart r) :=
  fun _ _ _ hp hq hz _ ht0 ht1 ↦ and_congr (h hp hq hz ht0 ht1) (h hq hp hz ht0 ht1)
/-- Affinity of `r` implies affinity of `StrictPart r`. -/
theorem IsAffineOn.strictPart {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} (h : IsAffineOn S r) :
    IsAffineOn S (StrictPart r) :=
  fun _ _ _ hp hq hz _ ht0 ht1 ↦ and_congr (h hp hq hz ht0 ht1) (not_congr (h hq hp hz ht0 ht1))
/-- Weak affinity of `r` implies weak affinity of `EquivPart r`. -/
theorem IsWeaklyAffineOn.equivPart {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} (h : IsWeaklyAffineOn S r) :
    IsWeaklyAffineOn S (EquivPart r) :=
  fun _ _ _ hp hq hz _ ht0 ht1 hpq ↦ ⟨h hp hq hz ht0 ht1 hpq.1, h hq hp hz ht0 ht1 hpq.2⟩

/-- Left-hand mixture monotonicity for weakly affine preorders on `ProbabilityMeasure X`. -/
theorem basiclemma_left {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} (hpre : IsPreorderOn S r)
    (hwa : IsWeaklyAffineOn S r) {p q z : ProbabilityMeasure X} (hp : p ∈ S) (hq : q ∈ S)
    (hz : z ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hpq : r p q) :
    r (probMix z p ht0 ht1) (probMix z q ht0 ht1) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa [probMix_eq_of_params z p le_rfl zero_le_one le_rfl zero_le_one rfl,
      probMix_eq_of_params z q le_rfl zero_le_one le_rfl zero_le_one rfl] using hpre.refl hz
  · rw [probMix_comm z p ht0 ht1, probMix_comm z q ht0 ht1]
    exact hwa hp hq hz (sub_nonneg.2 ht1) (sub_lt_self 1 ht_pos) hpq

/-- Two-sided mixture monotonicity for weakly affine preorders on `ProbabilityMeasure X`. -/
theorem basiclemma_both {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} (hS : IsProbConvex S)
    (hpre : IsPreorderOn S r) (hwa : IsWeaklyAffineOn S r) {p p' q q' : ProbabilityMeasure X}
    (hp : p ∈ S) (hp' : p' ∈ S) (hq : q ∈ S) (hq' : q' ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpq : r p q) (hpq' : r p' q') : r (probMix p p' ht0 ht1) (probMix q q' ht0 ht1) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa [probMix_eq_of_params p p' ht0 le_rfl zero_le_one le_rfl rfl,
      probMix_eq_of_params q q' ht0 le_rfl zero_le_one le_rfl rfl] using hpq'
  · exact hpre.trans (hS.probMix_mem hp hp' ht0 ht1) (hS.probMix_mem hq hp' ht0 ht1)
      (hS.probMix_mem hq hq' ht0 ht1) (hwa hp hq hp' ht0 ht_lt hpq)
      (basiclemma_left hpre hwa hp' hq' hq ht0 ht1 hpq')

/-- Componentwise convexity of a graph `G ⊆ ProbabilityMeasure X × ProbabilityMeasure X`. -/
def IsProbPairConvex (G : Set (ProbabilityMeasure X × ProbabilityMeasure X)) : Prop :=
  ∀ ⦃z₁ z₂ : ProbabilityMeasure X × ProbabilityMeasure X⦄, z₁ ∈ G → z₂ ∈ G →
    ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (probMix z₁.1 z₂.1 ht0 ht1, probMix z₁.2 z₂.2 ht0 ht1) ∈ G
theorem isProbPairConvex_def (G : Set (ProbabilityMeasure X × ProbabilityMeasure X)) :
    IsProbPairConvex G = (∀ ⦃z₁ z₂ : ProbabilityMeasure X × ProbabilityMeasure X⦄,
      z₁ ∈ G → z₂ ∈ G → ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        (probMix z₁.1 z₂.1 ht0 ht1, probMix z₁.2 z₂.2 ht0 ht1) ∈ G) := by rw [IsProbPairConvex]
@[simp] theorem isProbPairConvex_iff (G : Set (ProbabilityMeasure X × ProbabilityMeasure X)) :
    IsProbPairConvex G ↔ ∀ ⦃z₁ z₂ : ProbabilityMeasure X × ProbabilityMeasure X⦄,
      z₁ ∈ G → z₂ ∈ G → ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        (probMix z₁.1 z₂.1 ht0 ht1, probMix z₁.2 z₂.2 ht0 ht1) ∈ G := by rw [IsProbPairConvex]

/-- A preorder on a convex subset `S ⊆ ProbabilityMeasure X` is weakly affine iff its graph is
componentwise convex. -/
theorem isWeaklyAffineOn_iff_convex_graph {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} (hS : IsProbConvex S)
    (hpre : IsPreorderOn S r) :
    IsWeaklyAffineOn S r ↔
      IsProbPairConvex {z : ProbabilityMeasure X × ProbabilityMeasure X |
        z.1 ∈ S ∧ z.2 ∈ S ∧ r z.1 z.2} := by
  constructor
  · rintro hwa ⟨p, q⟩ ⟨p', q'⟩ ⟨hp, hq, hpq⟩ ⟨hp', hq', hpq'⟩ t ht0 ht1
    exact ⟨hS.probMix_mem hp hp' ht0 ht1, hS.probMix_mem hq hq' ht0 ht1,
      basiclemma_both hS hpre hwa hp hp' hq hq' ht0 ht1 hpq hpq'⟩
  · intro hc p q z hp hq hz t ht0 ht1 hpq
    exact (hc (z₁ := (p, q)) (z₂ := (z, z)) ⟨hp, hq, hpq⟩ ⟨hz, hz, hpre.refl hz⟩ ht0 ht1.le).2.2

end AffinityProbabilityMeasure

section AffinityDeltaOne

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Weak affinity of `r` on `S : Set (TauCeti.WassersteinSpace 1 X)`. -/
def IsDeltaOneWeaklyAffineOn (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) : Prop :=
  ∀ ⦃p q z : TauCeti.WassersteinSpace 1 X⦄, p ∈ S → q ∈ S → z ∈ S →
    ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1), r p q → r (mix p z ht0 ht1.le) (mix q z ht0 ht1.le)
theorem isDeltaOneWeaklyAffineOn_def (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsDeltaOneWeaklyAffineOn S r = (∀ ⦃p q z : TauCeti.WassersteinSpace 1 X⦄, p ∈ S → q ∈ S →
      z ∈ S → ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
        r p q → r (mix p z ht0 ht1.le) (mix q z ht0 ht1.le)) := by rw [IsDeltaOneWeaklyAffineOn]
@[simp] theorem isDeltaOneWeaklyAffineOn_iff (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsDeltaOneWeaklyAffineOn S r ↔ ∀ ⦃p q z : TauCeti.WassersteinSpace 1 X⦄, p ∈ S → q ∈ S →
      z ∈ S → ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
        r p q → r (mix p z ht0 ht1.le) (mix q z ht0 ht1.le) := by rw [IsDeltaOneWeaklyAffineOn]

/-- Affinity of `r` on `S : Set (TauCeti.WassersteinSpace 1 X)`. -/
def IsDeltaOneAffineOn (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) : Prop :=
  ∀ ⦃p q z : TauCeti.WassersteinSpace 1 X⦄, p ∈ S → q ∈ S → z ∈ S →
    ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1), r p q ↔ r (mix p z ht0 ht1.le) (mix q z ht0 ht1.le)
theorem isDeltaOneAffineOn_def (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsDeltaOneAffineOn S r = (∀ ⦃p q z : TauCeti.WassersteinSpace 1 X⦄, p ∈ S → q ∈ S →
      z ∈ S → ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
        r p q ↔ r (mix p z ht0 ht1.le) (mix q z ht0 ht1.le)) := by rw [IsDeltaOneAffineOn]
@[simp] theorem isDeltaOneAffineOn_iff (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsDeltaOneAffineOn S r ↔ ∀ ⦃p q z : TauCeti.WassersteinSpace 1 X⦄, p ∈ S → q ∈ S →
      z ∈ S → ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
        r p q ↔ r (mix p z ht0 ht1.le) (mix q z ht0 ht1.le) := by rw [IsDeltaOneAffineOn]

/-- Full-domain weak affinity on `TauCeti.WassersteinSpace 1 X`. -/
abbrev IsWeaklyAffine (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    Prop := IsDeltaOneWeaklyAffineOn Set.univ r
/-- Full-domain affinity on `TauCeti.WassersteinSpace 1 X`. -/
abbrev IsAffinePreorder (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    Prop := IsDeltaOneAffineOn Set.univ r

theorem isWeaklyAffine_iff
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsWeaklyAffine r ↔ ∀ (p q z : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t)
      (ht1 : t < 1), r p q → r (mix p z ht0 ht1.le) (mix q z ht0 ht1.le) :=
  ⟨fun h p q z _ ht0 ht1 hpq ↦ h (mem_univ p) (mem_univ q) (mem_univ z) ht0 ht1 hpq,
    fun h p q z _ _ _ _ ht0 ht1 hpq ↦ h p q z ht0 ht1 hpq⟩
theorem isAffinePreorder_iff
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsAffinePreorder r ↔ ∀ (p q z : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t)
      (ht1 : t < 1), r p q ↔ r (mix p z ht0 ht1.le) (mix q z ht0 ht1.le) :=
  ⟨fun h p q z _ ht0 ht1 ↦ h (mem_univ p) (mem_univ q) (mem_univ z) ht0 ht1,
    fun h p q z _ _ _ _ ht0 ht1 ↦ h p q z ht0 ht1⟩

theorem IsDeltaOneAffineOn.isDeltaOneWeaklyAffineOn {S : Set (TauCeti.WassersteinSpace 1 X)}
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h : IsDeltaOneAffineOn S r) : IsDeltaOneWeaklyAffineOn S r :=
  fun _ _ _ hp hq hz _ ht0 ht1 hpq ↦ (h hp hq hz ht0 ht1).1 hpq
theorem IsAffinePreorder.isWeaklyAffine
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h : IsAffinePreorder r) : IsWeaklyAffine r := h.isDeltaOneWeaklyAffineOn
theorem IsDeltaOneAffineOn.equivPart {S : Set (TauCeti.WassersteinSpace 1 X)}
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h : IsDeltaOneAffineOn S r) : IsDeltaOneAffineOn S (EquivPart r) :=
  fun _ _ _ hp hq hz _ ht0 ht1 ↦ and_congr (h hp hq hz ht0 ht1) (h hq hp hz ht0 ht1)
theorem IsDeltaOneAffineOn.strictPart {S : Set (TauCeti.WassersteinSpace 1 X)}
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h : IsDeltaOneAffineOn S r) : IsDeltaOneAffineOn S (StrictPart r) :=
  fun _ _ _ hp hq hz _ ht0 ht1 ↦ and_congr (h hp hq hz ht0 ht1) (not_congr (h hq hp hz ht0 ht1))
theorem IsDeltaOneWeaklyAffineOn.equivPart {S : Set (TauCeti.WassersteinSpace 1 X)}
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h : IsDeltaOneWeaklyAffineOn S r) : IsDeltaOneWeaklyAffineOn S (EquivPart r) :=
  fun _ _ _ hp hq hz _ ht0 ht1 hpq ↦ ⟨h hp hq hz ht0 ht1 hpq.1, h hq hp hz ht0 ht1 hpq.2⟩
theorem IsAffinePreorder.equivPart
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h : IsAffinePreorder r) : IsAffinePreorder (EquivPart r) := IsDeltaOneAffineOn.equivPart h
theorem IsAffinePreorder.strictPart
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h : IsAffinePreorder r) : IsAffinePreorder (StrictPart r) := IsDeltaOneAffineOn.strictPart h
theorem IsWeaklyAffine.equivPart
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (h : IsWeaklyAffine r) : IsWeaklyAffine (EquivPart r) :=
  IsDeltaOneWeaklyAffineOn.equivPart h

/-- Left-hand mixture monotonicity for weakly affine preorders on `S ⊆ Δ₁(X)`. -/
theorem deltaOne_basiclemma_left {S : Set (TauCeti.WassersteinSpace 1 X)}
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorderOn S r) (hwa : IsDeltaOneWeaklyAffineOn S r)
    {p q z : TauCeti.WassersteinSpace 1 X} (hp : p ∈ S) (hq : q ∈ S) (hz : z ∈ S)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hpq : r p q) :
    r (mix z p ht0 ht1) (mix z q ht0 ht1) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa [mix_eq_mix_of_params z p le_rfl zero_le_one le_rfl zero_le_one rfl,
      mix_eq_mix_of_params z q le_rfl zero_le_one le_rfl zero_le_one rfl] using hpre.refl hz
  · rw [mix_comm z p ht0 ht1, mix_comm z q ht0 ht1]
    exact hwa hp hq hz (sub_nonneg.2 ht1) (sub_lt_self 1 ht_pos) hpq

/-- Two-sided mixture monotonicity for weakly affine preorders on convex `S ⊆ Δ₁(X)`. -/
theorem deltaOne_basiclemma_both {S : Set (TauCeti.WassersteinSpace 1 X)}
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hS : IsDeltaOneConvex S) (hpre : IsPreorderOn S r) (hwa : IsDeltaOneWeaklyAffineOn S r)
    {p p' q q' : TauCeti.WassersteinSpace 1 X} (hp : p ∈ S) (hp' : p' ∈ S)
    (hq : q ∈ S) (hq' : q' ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpq : r p q) (hpq' : r p' q') : r (mix p p' ht0 ht1) (mix q q' ht0 ht1) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa [mix_eq_mix_of_params p p' ht0 le_rfl zero_le_one le_rfl rfl,
      mix_eq_mix_of_params q q' ht0 le_rfl zero_le_one le_rfl rfl] using hpq'
  · exact hpre.trans (hS hp hp' ht0 ht1) (hS hq hp' ht0 ht1) (hS hq hq' ht0 ht1)
      (hwa hp hq hp' ht0 ht_lt hpq) (deltaOne_basiclemma_left hpre hwa hp' hq' hq ht0 ht1 hpq')

theorem IsWeaklyAffine.mix_left
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (hwa : IsWeaklyAffine r)
    {p q z : TauCeti.WassersteinSpace 1 X} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hpq : r p q) :
    r (mix z p ht0 ht1) (mix z q ht0 ht1) :=
  deltaOne_basiclemma_left (isPreorderOn_of_isPreorder hpre Set.univ) hwa
    (mem_univ p) (mem_univ q) (mem_univ z) ht0 ht1 hpq
theorem IsWeaklyAffine.mix_both
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (hwa : IsWeaklyAffine r)
    {p p' q q' : TauCeti.WassersteinSpace 1 X} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpq : r p q) (hpq' : r p' q') : r (mix p p' ht0 ht1) (mix q q' ht0 ht1) :=
  deltaOne_basiclemma_both univ_isDeltaOneConvex (isPreorderOn_of_isPreorder hpre Set.univ) hwa
    (mem_univ p) (mem_univ p') (mem_univ q) (mem_univ q') ht0 ht1 hpq hpq'

/-- Componentwise convexity of a relation graph `G ⊆ Δ₁(X) × Δ₁(X)`. -/
def IsDeltaOnePairConvex (G : Set (TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X)) :
    Prop :=
  ∀ ⦃z₁ z₂ : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X⦄,
    z₁ ∈ G → z₂ ∈ G → ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (mix z₁.1 z₂.1 ht0 ht1, mix z₁.2 z₂.2 ht0 ht1) ∈ G
theorem isDeltaOnePairConvex_def
    (G : Set (TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X)) :
    IsDeltaOnePairConvex G =
      (∀ ⦃z₁ z₂ : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X⦄,
        z₁ ∈ G → z₂ ∈ G → ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          (mix z₁.1 z₂.1 ht0 ht1, mix z₁.2 z₂.2 ht0 ht1) ∈ G) := by rw [IsDeltaOnePairConvex]
@[simp] theorem isDeltaOnePairConvex_iff
    (G : Set (TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X)) :
    IsDeltaOnePairConvex G ↔
      ∀ ⦃z₁ z₂ : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X⦄,
        z₁ ∈ G → z₂ ∈ G → ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          (mix z₁.1 z₂.1 ht0 ht1, mix z₁.2 z₂.2 ht0 ht1) ∈ G := by rw [IsDeltaOnePairConvex]

/-- A preorder on a convex subset `S ⊆ Δ₁(X)` is weakly affine iff its graph is
componentwise convex. -/
theorem isDeltaOneWeaklyAffineOn_iff_convex_graph {S : Set (TauCeti.WassersteinSpace 1 X)}
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hS : IsDeltaOneConvex S) (hpre : IsPreorderOn S r) :
    IsDeltaOneWeaklyAffineOn S r ↔
      IsDeltaOnePairConvex {z : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X |
        z.1 ∈ S ∧ z.2 ∈ S ∧ r z.1 z.2} := by
  constructor
  · rintro hwa ⟨p, q⟩ ⟨p', q'⟩ ⟨hp, hq, hpq⟩ ⟨hp', hq', hpq'⟩ t ht0 ht1
    exact ⟨hS hp hp' ht0 ht1, hS hq hq' ht0 ht1,
      deltaOne_basiclemma_both hS hpre hwa hp hp' hq hq' ht0 ht1 hpq hpq'⟩
  · intro hc p q z hp hq hz t ht0 ht1 hpq
    exact (hc (z₁ := (p, q)) (z₂ := (z, z)) ⟨hp, hq, hpq⟩ ⟨hz, hz, hpre.refl hz⟩ ht0 ht1.le).2.2

/-- Full-domain convex graph characterization on `TauCeti.WassersteinSpace 1 X`. -/
theorem isWeaklyAffine_iff_convex_graph
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) :
    IsWeaklyAffine r ↔
      IsDeltaOnePairConvex {z : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X |
        r z.1 z.2} := by
  have h := isDeltaOneWeaklyAffineOn_iff_convex_graph univ_isDeltaOneConvex
    (isPreorderOn_of_isPreorder hpre Set.univ)
  simpa [IsWeaklyAffine] using h

end AffinityDeltaOne

section AffinityTVS

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Weak affinity of a relation on a subset `S` of a real vector space. -/
def IsTVSWeaklyAffineOn (S : Set E) (r : E → E → Prop) : Prop :=
  ∀ ⦃p q z : E⦄, p ∈ S → q ∈ S → z ∈ S →
    ∀ {t : ℝ}, 0 ≤ t → t < 1 → r p q → r ((1 - t) • p + t • z) ((1 - t) • q + t • z)
theorem isTVSWeaklyAffineOn_def (S : Set E) (r : E → E → Prop) :
    IsTVSWeaklyAffineOn S r = (∀ ⦃p q z : E⦄, p ∈ S → q ∈ S → z ∈ S →
      ∀ {t : ℝ}, 0 ≤ t → t < 1 → r p q → r ((1 - t) • p + t • z) ((1 - t) • q + t • z)) := by
  rw [IsTVSWeaklyAffineOn]
@[simp] theorem isTVSWeaklyAffineOn_iff (S : Set E) (r : E → E → Prop) :
    IsTVSWeaklyAffineOn S r ↔ ∀ ⦃p q z : E⦄, p ∈ S → q ∈ S → z ∈ S →
      ∀ {t : ℝ}, 0 ≤ t → t < 1 → r p q → r ((1 - t) • p + t • z) ((1 - t) • q + t • z) := by
  rw [IsTVSWeaklyAffineOn]

/-- Affinity of a relation on a subset `S` of a real vector space. -/
def IsTVSAffineOn (S : Set E) (r : E → E → Prop) : Prop :=
  ∀ ⦃p q z : E⦄, p ∈ S → q ∈ S → z ∈ S →
    ∀ {t : ℝ}, 0 ≤ t → t < 1 → (r p q ↔ r ((1 - t) • p + t • z) ((1 - t) • q + t • z))
theorem isTVSAffineOn_def (S : Set E) (r : E → E → Prop) :
    IsTVSAffineOn S r = (∀ ⦃p q z : E⦄, p ∈ S → q ∈ S → z ∈ S →
      ∀ {t : ℝ}, 0 ≤ t → t < 1 → (r p q ↔ r ((1 - t) • p + t • z) ((1 - t) • q + t • z))) := by
  rw [IsTVSAffineOn]
@[simp] theorem isTVSAffineOn_iff (S : Set E) (r : E → E → Prop) :
    IsTVSAffineOn S r ↔ ∀ ⦃p q z : E⦄, p ∈ S → q ∈ S → z ∈ S →
      ∀ {t : ℝ}, 0 ≤ t → t < 1 → (r p q ↔ r ((1 - t) • p + t • z) ((1 - t) • q + t • z)) := by
  rw [IsTVSAffineOn]

theorem IsTVSAffineOn.isTVSWeaklyAffineOn {S : Set E} {r : E → E → Prop} (h : IsTVSAffineOn S r) :
    IsTVSWeaklyAffineOn S r := fun _ _ _ hp hq hz _ ht0 ht1 hpq ↦ (h hp hq hz ht0 ht1).1 hpq
theorem IsTVSAffineOn.equivPart {S : Set E} {r : E → E → Prop} (h : IsTVSAffineOn S r) :
    IsTVSAffineOn S (EquivPart r) :=
  fun _ _ _ hp hq hz _ ht0 ht1 ↦ and_congr (h hp hq hz ht0 ht1) (h hq hp hz ht0 ht1)
theorem IsTVSAffineOn.strictPart {S : Set E} {r : E → E → Prop} (h : IsTVSAffineOn S r) :
    IsTVSAffineOn S (StrictPart r) :=
  fun _ _ _ hp hq hz _ ht0 ht1 ↦ and_congr (h hp hq hz ht0 ht1) (not_congr (h hq hp hz ht0 ht1))
theorem IsTVSWeaklyAffineOn.equivPart {S : Set E} {r : E → E → Prop}
    (h : IsTVSWeaklyAffineOn S r) : IsTVSWeaklyAffineOn S (EquivPart r) :=
  fun _ _ _ hp hq hz _ ht0 ht1 hpq ↦ ⟨h hp hq hz ht0 ht1 hpq.1, h hq hp hz ht0 ht1 hpq.2⟩

/-- Left-hand mixture monotonicity for weakly affine preorders on real vector-space subsets. -/
theorem tvs_basiclemma_left {S : Set E} {r : E → E → Prop} (hpre : IsPreorderOn S r)
    (hwa : IsTVSWeaklyAffineOn S r) {p q z : E} (hp : p ∈ S) (hq : q ∈ S) (hz : z ∈ S)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hpq : r p q) :
    r ((1 - t) • z + t • p) ((1 - t) • z + t • q) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using hpre.refl hz
  · have hp_rw : (1 - t) • z + t • p = (1 - (1 - t)) • p + (1 - t) • z := by
      rw [sub_sub_cancel, add_comm]
    have hq_rw : (1 - t) • z + t • q = (1 - (1 - t)) • q + (1 - t) • z := by
      rw [sub_sub_cancel, add_comm]
    rw [hp_rw, hq_rw]
    exact hwa hp hq hz (sub_nonneg.2 ht1) (sub_lt_self 1 ht_pos) hpq

/-- Two-sided mixture monotonicity for weakly affine preorders on convex subsets of a real
vector space. -/
theorem tvs_basiclemma_both {S : Set E} {r : E → E → Prop} (hS : Convex ℝ S)
    (hpre : IsPreorderOn S r) (hwa : IsTVSWeaklyAffineOn S r) {p p' q q' : E}
    (hp : p ∈ S) (hp' : p' ∈ S) (hq : q ∈ S) (hq' : q' ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpq : r p q) (hpq' : r p' q') : r ((1 - t) • p + t • p') ((1 - t) • q + t • q') := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa using hpq'
  · have hsub : (1 - t) + t = 1 := sub_add_cancel 1 t
    exact hpre.trans (hS hp hp' (sub_nonneg.2 ht1) ht0 hsub)
      (hS hq hp' (sub_nonneg.2 ht1) ht0 hsub) (hS hq hq' (sub_nonneg.2 ht1) ht0 hsub)
      (hwa hp hq hp' ht0 ht_lt hpq) (tvs_basiclemma_left hpre hwa hp' hq' hq ht0 ht1 hpq')

/-- Convex graph characterization on convex subsets of real vector spaces. -/
theorem isTVSWeaklyAffineOn_iff_convex_graph {S : Set E} {r : E → E → Prop} (hS : Convex ℝ S)
    (hpre : IsPreorderOn S r) :
    IsTVSWeaklyAffineOn S r ↔ Convex ℝ {z : E × E | z.1 ∈ S ∧ z.2 ∈ S ∧ r z.1 z.2} := by
  rw [convex_iff_forall_pos]
  constructor
  · rintro hwa ⟨p, q⟩ ⟨hp, hq, hpq⟩ ⟨p', q'⟩ ⟨hp', hq', hpq'⟩ a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    refine ⟨hS hp hp' ha.le hb.le hab, hS hq hq' ha.le hb.le hab, ?_⟩
    change r (a • p + b • p') (a • q + b • q')
    rw [show a = 1 - b by linarith]
    exact tvs_basiclemma_both hS hpre hwa hp hp' hq hq' hb.le hb1 hpq hpq'
  · intro hc p q z hp hq hz t ht0 ht1 hpq
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using hpq
    · exact (hc (x := (p, q)) (y := (z, z)) ⟨hp, hq, hpq⟩ ⟨hz, hz, hpre.refl hz⟩
        (sub_pos.2 ht1) ht_pos (sub_add_cancel 1 t)).2.2

end AffinityTVS

/-! ### 4. Minimum-support counterexample on `Fin n` (`2 ≤ n`) -/

section MinSuppCounterexample

theorem minSupp_support_nonempty {n : ℕ} (p : ProbabilityMeasure (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ (0 : ℝ≥0) < p {i}).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ i : Fin n, p {i} = 0 := fun i ↦ by_contra fun hne ↦
    Finset.notMem_empty i (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, pos_iff_ne_zero.2 hne⟩)
  have h1 : (p : Measure (Fin n)) Set.univ = 1 := measure_univ
  rw [← Finset.coe_univ, ← sum_measure_singleton] at h1
  have h0 : ∑ i : Fin n, (p : Measure (Fin n)) {i} = 0 := Finset.sum_eq_zero fun i _ ↦ by
    simpa [ProbabilityMeasure.coeFn_def] using congrArg ENNReal.ofNNReal (hzero i)
  exact zero_ne_one (h0 ▸ h1)

/-- Minimum index in the support of `p : ProbabilityMeasure (Fin n)`. -/
def minSupp {n : ℕ} (p : ProbabilityMeasure (Fin n)) : Fin n :=
  (Finset.univ.filter fun i : Fin n ↦ (0 : ℝ≥0) < p {i}).min' (minSupp_support_nonempty p)
theorem minSupp_def {n : ℕ} (p : ProbabilityMeasure (Fin n)) :
    minSupp p = (Finset.univ.filter fun i : Fin n ↦ (0 : ℝ≥0) < p {i}).min'
      (minSupp_support_nonempty p) := by rw [minSupp]

theorem minSupp_pos {n : ℕ} (p : ProbabilityMeasure (Fin n)) : (0 : ℝ≥0) < p {minSupp p} := by
  rw [minSupp_def]; exact (Finset.mem_filter.1 (Finset.min'_mem _ (minSupp_support_nonempty p))).2

theorem minSupp_le_of_pos {n : ℕ} (p : ProbabilityMeasure (Fin n)) {i : Fin n}
    (hi : (0 : ℝ≥0) < p {i}) : minSupp p ≤ i := by
  rw [minSupp_def]; exact Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

theorem le_minSupp_iff {n : ℕ} (p : ProbabilityMeasure (Fin n)) (k : Fin n) :
    k ≤ minSupp p ↔ ∀ i : Fin n, (0 : ℝ≥0) < p {i} → k ≤ i :=
  ⟨fun hk _ hi ↦ hk.trans (minSupp_le_of_pos p hi), fun h ↦ by
    rw [minSupp_def]; exact Finset.le_min' _ _ _ fun i hi ↦ h i (Finset.mem_filter.1 hi).2⟩

theorem minSupp_eq_sInf {n : ℕ} [NeZero n] (p : ProbabilityMeasure (Fin n)) :
    minSupp p = sInf {i : Fin n | (0 : ℝ≥0) < p {i}} :=
  le_antisymm (le_sInf fun _ hi ↦ minSupp_le_of_pos p hi) (sInf_le (minSupp_pos p))

@[simp] theorem minSupp_diracProba {n : ℕ} (k : Fin n) : minSupp (diracProba k) = k := by
  apply le_antisymm (minSupp_le_of_pos _ (by simp [diracProba]))
  rw [le_minSupp_iff]
  intro i hi
  by_contra hne
  have h0 : diracProba k {i} = 0 := by simp [diracProba, ne_of_lt (not_le.1 hne)]
  rw [h0] at hi; exact lt_irrefl _ hi

theorem minSupp_probMix {n : ℕ} (p q : ProbabilityMeasure (Fin n)) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) : minSupp (probMix p q ht0.le ht1.le) = min (minSupp p) (minSupp q) := by
  have ha_pos : (0 : ℝ≥0) < (ENNReal.ofReal (1 - t)).toNNReal :=
    ENNReal.toNNReal_pos_iff.2 ⟨ENNReal.ofReal_pos.2 (sub_pos.2 ht1), ENNReal.ofReal_lt_top⟩
  have hb_pos : (0 : ℝ≥0) < (ENNReal.ofReal t).toNNReal :=
    ENNReal.toNNReal_pos_iff.2 ⟨ENNReal.ofReal_pos.2 ht0, ENNReal.ofReal_lt_top⟩
  apply le_antisymm
  · refine le_min (minSupp_le_of_pos _ ?_) (minSupp_le_of_pos _ ?_)
    · rw [probMix_apply]; exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (minSupp_pos p)) zero_le
    · rw [probMix_apply]; exact add_pos_of_nonneg_of_pos zero_le (mul_pos hb_pos (minSupp_pos q))
  · rw [le_minSupp_iff]
    intro i hi
    rw [probMix_apply] at hi
    rcases lt_or_ge 0 (p {i}) with hp | hp
    · exact (min_le_left _ _).trans (minSupp_le_of_pos p hp)
    · rw [le_antisymm hp zero_le, mul_zero, zero_add] at hi
      exact (min_le_right _ _).trans (minSupp_le_of_pos q (pos_of_mul_pos_right hi zero_le))

/-- Minimum-support preorder on `ProbabilityMeasure (Fin n)`: `p ≽ q` iff `minSupp p ≥ minSupp q`.
-/
def minSuppPreorder {n : ℕ} (p q : ProbabilityMeasure (Fin n)) : Prop := minSupp q ≤ minSupp p
theorem minSuppPreorder_def {n : ℕ} (p q : ProbabilityMeasure (Fin n)) :
    minSuppPreorder p q = (minSupp q ≤ minSupp p) := by rw [minSuppPreorder]
@[simp] theorem minSuppPreorder_iff {n : ℕ} (p q : ProbabilityMeasure (Fin n)) :
    minSuppPreorder p q ↔ minSupp q ≤ minSupp p := by rw [minSuppPreorder]

theorem minSuppPreorder_iff_sInf {n : ℕ} [NeZero n] (p q : ProbabilityMeasure (Fin n)) :
    minSuppPreorder p q ↔
      sInf {i : Fin n | (0 : ℝ≥0) < p {i}} ≥ sInf {i : Fin n | (0 : ℝ≥0) < q {i}} := by
  rw [minSuppPreorder_iff, minSupp_eq_sInf, minSupp_eq_sInf, ge_iff_le]

theorem minSuppPreorder_isPreorder (n : ℕ) :
    IsPreorder (ProbabilityMeasure (Fin n)) minSuppPreorder :=
  { refl := fun _ ↦ le_rfl, trans := fun _ _ _ hpq hqr ↦ le_trans hqr hpq }

theorem minSuppPreorder_isWeaklyAffine (n : ℕ) :
    IsProbWeaklyAffine (minSuppPreorder (n := n)) := by
  rw [isProbWeaklyAffine_iff]
  intro p q z t ht0 ht1 hpq
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa [probMix_eq_of_params p z le_rfl zero_le_one le_rfl zero_le_one rfl,
      probMix_eq_of_params q z le_rfl zero_le_one le_rfl zero_le_one rfl] using hpq
  · rw [minSuppPreorder_iff, minSupp_probMix p z ht_pos ht1, minSupp_probMix q z ht_pos ht1]
    exact min_le_min hpq le_rfl

theorem minSuppPreorder_not_isAffine {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsProbAffine (minSuppPreorder (n := n)) := by
  rw [isProbAffine_iff]; intro h
  let p : ProbabilityMeasure (Fin n) := diracProba ⟨0, by omega⟩
  let q : ProbabilityMeasure (Fin n) := diracProba ⟨1, by omega⟩
  have h12 : ¬ minSuppPreorder p q := by
    rw [minSuppPreorder_iff, minSupp_diracProba, minSupp_diracProba, Fin.le_iff_val_le_val]
    norm_num
  have hmix : minSuppPreorder (probMix p p (t := 1 / 2) (by norm_num) (by norm_num))
      (probMix q p (t := 1 / 2) (by norm_num) (by norm_num)) := by
    rw [minSuppPreorder_iff, minSupp_probMix p p (by norm_num) (by norm_num),
      minSupp_probMix q p (by norm_num) (by norm_num), minSupp_diracProba, minSupp_diracProba]
    simp
  exact h12 ((h p q p (t := 1 / 2) (by norm_num) (by norm_num)).2 hmix)

theorem strictPart_minSuppPreorder_not_isWeaklyAffine {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsProbWeaklyAffine (StrictPart (minSuppPreorder (n := n))) := by
  rw [isProbWeaklyAffine_iff]; intro h
  let p : ProbabilityMeasure (Fin n) := diracProba ⟨1, by omega⟩
  let q : ProbabilityMeasure (Fin n) := diracProba ⟨0, by omega⟩
  have hstrict : StrictPart minSuppPreorder p q := by
    rw [strictPart_apply, minSuppPreorder_iff, minSuppPreorder_iff, minSupp_diracProba,
      minSupp_diracProba, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]; norm_num
  have hmix := h p q q (t := 1 / 2) (by norm_num) (by norm_num) hstrict
  rw [strictPart_apply] at hmix
  have hback : minSuppPreorder (probMix q q (t := 1 / 2) (by norm_num) (by norm_num))
      (probMix p q (t := 1 / 2) (by norm_num) (by norm_num)) := by
    rw [minSuppPreorder_iff, minSupp_probMix q q (by norm_num) (by norm_num),
      minSupp_probMix p q (by norm_num) (by norm_num), minSupp_diracProba, minSupp_diracProba]
    simp
  exact hmix.2 hback

/-- Non-instance discrete metric (`0` on diagonal, `1` off diagonal) compatible with an existing
discrete topology. Intentionally not registered as an `instance`. -/
@[expose, instance_reducible]
def discreteMetricSpace (α : Type*) [TopologicalSpace α] [DiscreteTopology α]
    [DecidableEq α] : MetricSpace α :=
  MetricSpace.ofDistTopology (fun x y ↦ if x = y then 0 else 1)
    (fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    (fun x y ↦ by split_ifs <;> simp_all [eq_comm]) (fun x y z ↦ by split_ifs <;> simp_all)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hxy ↦ by
        split_ifs at hxy with h
        · subst h; exact hx
        · norm_num at hxy⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun x y h ↦ by by_contra hne; simp [hne] at h)

theorem discreteMetricSpace_dist {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [DecidableEq α] (x y : α) :
    @dist α (discreteMetricSpace α).toPseudoMetricSpace.toDist x y = if x = y then 0 else 1 := rfl

/-- Minimum-support preorder lifted to `TauCeti.WassersteinSpace 1 (Fin n)`. -/
def minSuppDeltaOnePreorder (n : ℕ) [PseudoEMetricSpace (Fin n)]
    (p q : TauCeti.WassersteinSpace 1 (Fin n)) : Prop :=
  minSuppPreorder (p : ProbabilityMeasure (Fin n)) (q : ProbabilityMeasure (Fin n))
theorem minSuppDeltaOnePreorder_def (n : ℕ) [PseudoEMetricSpace (Fin n)]
    (p q : TauCeti.WassersteinSpace 1 (Fin n)) :
    minSuppDeltaOnePreorder n p q =
      minSuppPreorder (p : ProbabilityMeasure (Fin n)) (q : ProbabilityMeasure (Fin n)) := by
  rw [minSuppDeltaOnePreorder]
@[simp] theorem minSuppDeltaOnePreorder_iff (n : ℕ) [PseudoEMetricSpace (Fin n)]
    (p q : TauCeti.WassersteinSpace 1 (Fin n)) :
    minSuppDeltaOnePreorder n p q ↔
      minSupp (q : ProbabilityMeasure (Fin n)) ≤ minSupp (p : ProbabilityMeasure (Fin n)) := by
  rw [minSuppDeltaOnePreorder, minSuppPreorder_iff]

theorem minSuppDeltaOnePreorder_isPreorder (n : ℕ) [PseudoEMetricSpace (Fin n)] :
    IsPreorder (TauCeti.WassersteinSpace 1 (Fin n)) (minSuppDeltaOnePreorder n) :=
  { refl := fun p ↦ (minSuppPreorder_isPreorder n).refl (p : ProbabilityMeasure (Fin n)),
    trans := fun _ _ _ hpq hqs ↦ (minSuppPreorder_isPreorder n).trans _ _ _ hpq hqs }

theorem minSuppDeltaOnePreorder_isWeaklyAffine (n : ℕ) [MetricSpace (Fin n)] :
    IsWeaklyAffine (minSuppDeltaOnePreorder n) := by
  rw [isWeaklyAffine_iff]; intro p q z t ht0 ht1 hpq
  change minSuppPreorder (mix p z ht0 ht1.le : ProbabilityMeasure (Fin n))
    (mix q z ht0 ht1.le : ProbabilityMeasure (Fin n))
  rw [coe_mix_eq_probMix, coe_mix_eq_probMix]
  exact (isProbWeaklyAffine_iff _).1 (minSuppPreorder_isWeaklyAffine n) _ _ _ ht0 ht1 hpq

theorem minSuppDeltaOnePreorder_not_isAffine {n : ℕ} (hn : 2 ≤ n) [MetricSpace (Fin n)] :
    ¬ IsAffinePreorder (minSuppDeltaOnePreorder n) := by
  rw [isAffinePreorder_iff]; intro h
  let p : TauCeti.WassersteinSpace 1 (Fin n) := diracDeltaOne ⟨0, by omega⟩
  let q : TauCeti.WassersteinSpace 1 (Fin n) := diracDeltaOne ⟨1, by omega⟩
  have h12 : ¬ minSuppDeltaOnePreorder n p q := by
    rw [minSuppDeltaOnePreorder_iff]; simp [p, q, Fin.le_iff_val_le_val]
  have hmix : minSuppDeltaOnePreorder n (mix p p (t := 1 / 2) (by norm_num) (by norm_num))
      (mix q p (t := 1 / 2) (by norm_num) (by norm_num)) := by
    change minSuppPreorder (mix p p _ _ : ProbabilityMeasure (Fin n))
      (mix q p _ _ : ProbabilityMeasure (Fin n))
    rw [coe_mix_eq_probMix, coe_mix_eq_probMix, minSuppPreorder_iff,
      minSupp_probMix _ _ (by norm_num) (by norm_num),
      minSupp_probMix _ _ (by norm_num) (by norm_num)]; simp [p, q]
  exact h12 ((h p q p (t := 1 / 2) (by norm_num) (by norm_num)).2 hmix)

theorem strictPart_minSuppDeltaOnePreorder_not_isWeaklyAffine {n : ℕ} (hn : 2 ≤ n)
    [MetricSpace (Fin n)] : ¬ IsWeaklyAffine (StrictPart (minSuppDeltaOnePreorder n)) := by
  rw [isWeaklyAffine_iff]; intro h
  let p : TauCeti.WassersteinSpace 1 (Fin n) := diracDeltaOne ⟨1, by omega⟩
  let q : TauCeti.WassersteinSpace 1 (Fin n) := diracDeltaOne ⟨0, by omega⟩
  have hstrict : StrictPart (minSuppDeltaOnePreorder n) p q := by
    rw [strictPart_apply, minSuppDeltaOnePreorder_iff, minSuppDeltaOnePreorder_iff]
    simp [p, q, Fin.le_iff_val_le_val]
  have hmix := h p q q (t := 1 / 2) (by norm_num) (by norm_num) hstrict
  rw [strictPart_apply] at hmix
  have hback : minSuppDeltaOnePreorder n (mix q q (t := 1 / 2) (by norm_num) (by norm_num))
      (mix p q (t := 1 / 2) (by norm_num) (by norm_num)) := by
    change minSuppPreorder (mix q q _ _ : ProbabilityMeasure (Fin n))
      (mix p q _ _ : ProbabilityMeasure (Fin n))
    rw [coe_mix_eq_probMix, coe_mix_eq_probMix, minSuppPreorder_iff,
      minSupp_probMix _ _ (by norm_num) (by norm_num),
      minSupp_probMix _ _ (by norm_num) (by norm_num)]; simp [p, q]
  exact hmix.2 hback

theorem minSuppDeltaOnePreorder_discrete_isPreorder (n : ℕ) :
    let _inst : MetricSpace (Fin n) := discreteMetricSpace (Fin n)
    IsPreorder (TauCeti.WassersteinSpace 1 (Fin n)) (minSuppDeltaOnePreorder n) :=
  let _inst : MetricSpace (Fin n) := discreteMetricSpace (Fin n)
  minSuppDeltaOnePreorder_isPreorder n

theorem minSuppDeltaOnePreorder_discrete_isWeaklyAffine (n : ℕ) :
    let _inst : MetricSpace (Fin n) := discreteMetricSpace (Fin n)
    IsWeaklyAffine (minSuppDeltaOnePreorder n) :=
  let _inst : MetricSpace (Fin n) := discreteMetricSpace (Fin n)
  minSuppDeltaOnePreorder_isWeaklyAffine n

theorem minSuppDeltaOnePreorder_discrete_not_isAffine {n : ℕ} (hn : 2 ≤ n) :
    let _inst : MetricSpace (Fin n) := discreteMetricSpace (Fin n)
    ¬ IsAffinePreorder (minSuppDeltaOnePreorder n) :=
  let _inst : MetricSpace (Fin n) := discreteMetricSpace (Fin n)
  minSuppDeltaOnePreorder_not_isAffine hn

theorem strictPart_minSuppDeltaOnePreorder_discrete_not_isWeaklyAffine {n : ℕ} (hn : 2 ≤ n) :
    let _inst : MetricSpace (Fin n) := discreteMetricSpace (Fin n)
    ¬ IsWeaklyAffine (StrictPart (minSuppDeltaOnePreorder n)) :=
  let _inst : MetricSpace (Fin n) := discreteMetricSpace (Fin n)
  strictPart_minSuppDeltaOnePreorder_not_isWeaklyAffine hn

end MinSuppCounterexample

/-! ### 5. Weak continuity and $W_1$-continuity -/

section Continuity

section WeakContinuity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A relation `r` on `S : Set (ProbabilityMeasure X)` is weakly continuous if its graph is
closed in `S × S` under the product of subspace weak topologies. -/
def IsWeaklyContinuousOn (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  IsClosed {z : S × S | r z.1.1 z.2.1}
theorem isWeaklyContinuousOn_def (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsWeaklyContinuousOn S r = IsClosed {z : S × S | r z.1.1 z.2.1} := by
  rw [IsWeaklyContinuousOn]
@[simp] theorem isWeaklyContinuousOn_iff (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsWeaklyContinuousOn S r ↔ IsClosed {z : S × S | r z.1.1 z.2.1} := by
  rw [IsWeaklyContinuousOn]

/-- Full-domain weak continuity on `ProbabilityMeasure X`. -/
abbrev IsWeaklyContinuous (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  IsWeaklyContinuousOn Set.univ r

theorem isWeaklyContinuous_iff (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsWeaklyContinuous r ↔
      IsClosed {z : ProbabilityMeasure X × ProbabilityMeasure X | r z.1 z.2} := by
  rw [IsWeaklyContinuous, isWeaklyContinuousOn_iff]
  let e := (Homeomorph.Set.univ (ProbabilityMeasure X)).prodCongr
    (Homeomorph.Set.univ (ProbabilityMeasure X))
  have him : e '' {z : ↥(Set.univ : Set (ProbabilityMeasure X)) ×
      ↥(Set.univ : Set (ProbabilityMeasure X)) | r z.1.1 z.2.1} =
      {z : ProbabilityMeasure X × ProbabilityMeasure X | r z.1 z.2} := by ext ⟨p, q⟩; simp [e]
  rw [← him, e.isClosed_image]

end WeakContinuity

/-- Induced weak topology on `TauCeti.WassersteinSpace 1 X` via `toProbabilityMeasure`. -/
abbrev deltaOneWeakTopology (X : Type*) [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    TopologicalSpace (TauCeti.WassersteinSpace 1 X) :=
  TopologicalSpace.induced
    (TauCeti.WassersteinSpace.toProbabilityMeasure (p := 1)) inferInstance

section DeltaOneWeakContinuity

variable {X : Type*} [PseudoEMetricSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Weak continuity of a relation on `S : Set (TauCeti.WassersteinSpace 1 X)` via
`deltaOneWeakTopology X`. -/
def IsDeltaOneWeaklyContinuousOn (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) : Prop :=
  @IsClosed (S × S)
    (@instTopologicalSpaceProd S S
      (@instTopologicalSpaceSubtype _ (· ∈ S) (deltaOneWeakTopology X))
      (@instTopologicalSpaceSubtype _ (· ∈ S) (deltaOneWeakTopology X)))
    {z : S × S | r z.1.1 z.2.1}
theorem isDeltaOneWeaklyContinuousOn_def (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsDeltaOneWeaklyContinuousOn S r =
      @IsClosed (S × S)
        (@instTopologicalSpaceProd S S
          (@instTopologicalSpaceSubtype _ (· ∈ S) (deltaOneWeakTopology X))
          (@instTopologicalSpaceSubtype _ (· ∈ S) (deltaOneWeakTopology X)))
        {z : S × S | r z.1.1 z.2.1} := by rw [IsDeltaOneWeaklyContinuousOn]
@[simp] theorem isDeltaOneWeaklyContinuousOn_iff (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsDeltaOneWeaklyContinuousOn S r ↔
      @IsClosed (S × S)
        (@instTopologicalSpaceProd S S
          (@instTopologicalSpaceSubtype _ (· ∈ S) (deltaOneWeakTopology X))
          (@instTopologicalSpaceSubtype _ (· ∈ S) (deltaOneWeakTopology X)))
        {z : S × S | r z.1.1 z.2.1} := by rw [IsDeltaOneWeaklyContinuousOn]

end DeltaOneWeakContinuity

/-- Topology on `TauCeti.WassersteinSpace 1 X` induced by `w1MetricSpace X`. -/
abbrev w1Topology (X : Type*) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] : TopologicalSpace (TauCeti.WassersteinSpace 1 X) :=
  (w1MetricSpace X).toUniformSpace.toTopologicalSpace

section W1Continuity

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- `$W_1$-continuity` of a relation on `S : Set (TauCeti.WassersteinSpace 1 X)`. -/
def IsW1ContinuousOn (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) : Prop :=
  @IsClosed (S × S)
    (@instTopologicalSpaceProd S S (@instTopologicalSpaceSubtype _ (· ∈ S) (w1Topology X))
      (@instTopologicalSpaceSubtype _ (· ∈ S) (w1Topology X)))
    {z : S × S | r z.1.1 z.2.1}
theorem isW1ContinuousOn_def (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsW1ContinuousOn S r =
      @IsClosed (S × S)
        (@instTopologicalSpaceProd S S (@instTopologicalSpaceSubtype _ (· ∈ S) (w1Topology X))
          (@instTopologicalSpaceSubtype _ (· ∈ S) (w1Topology X)))
        {z : S × S | r z.1.1 z.2.1} := by rw [IsW1ContinuousOn]
@[simp] theorem isW1ContinuousOn_iff (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsW1ContinuousOn S r ↔
      @IsClosed (S × S)
        (@instTopologicalSpaceProd S S (@instTopologicalSpaceSubtype _ (· ∈ S) (w1Topology X))
          (@instTopologicalSpaceSubtype _ (· ∈ S) (w1Topology X)))
        {z : S × S | r z.1.1 z.2.1} := by rw [IsW1ContinuousOn]

/-- Full-domain `$W_1$-continuity` on `TauCeti.WassersteinSpace 1 X`. -/
abbrev IsW1ContinuousPreorder
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) : Prop :=
  IsW1ContinuousOn Set.univ r

theorem isW1ContinuousPreorder_iff
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsW1ContinuousPreorder r ↔
      @IsClosed (TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X)
        (@instTopologicalSpaceProd _ _ (w1Topology X) (w1Topology X))
        {z : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X | r z.1 z.2} := by
  let _inst : TopologicalSpace (TauCeti.WassersteinSpace 1 X) := w1Topology X
  rw [IsW1ContinuousPreorder, isW1ContinuousOn_iff]
  let e := (Homeomorph.Set.univ (TauCeti.WassersteinSpace 1 X)).prodCongr
    (Homeomorph.Set.univ (TauCeti.WassersteinSpace 1 X))
  have him : e '' {z : ↥(Set.univ : Set (TauCeti.WassersteinSpace 1 X)) ×
      ↥(Set.univ : Set (TauCeti.WassersteinSpace 1 X)) | r z.1.1 z.2.1} =
      {z : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X | r z.1 z.2} := by
    ext ⟨p, q⟩; simp [e]
  rw [← him, e.isClosed_image]

/-- Sequential characterization of `IsW1ContinuousOn` in terms of `w1Dist` convergence. -/
theorem isW1ContinuousOn_iff_seq_closed_w1Dist (S : Set (TauCeti.WassersteinSpace 1 X))
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsW1ContinuousOn S r ↔
      ∀ (ps qs : ℕ → TauCeti.WassersteinSpace 1 X) (p q : TauCeti.WassersteinSpace 1 X),
        (∀ n, ps n ∈ S) → (∀ n, qs n ∈ S) → p ∈ S → q ∈ S → (∀ n, r (ps n) (qs n)) →
        Tendsto (fun n ↦ w1Dist (ps n) p) atTop (𝓝 0) →
        Tendsto (fun n ↦ w1Dist (qs n) q) atTop (𝓝 0) → r p q := by
  let _inst : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
  rw [isW1ContinuousOn_iff]
  constructor
  · intro hcl ps qs p q hps hqs hp hq hr htp htq
    let u : ℕ → S × S := fun n ↦ (⟨ps n, hps n⟩, ⟨qs n, hqs n⟩)
    have hu_lim : Tendsto u atTop (𝓝 (⟨p, hp⟩, ⟨q, hq⟩)) :=
      (tendsto_subtype_rng.2 (tendsto_iff_dist_tendsto_zero.2 htp)).prodMk_nhds
        (tendsto_subtype_rng.2 (tendsto_iff_dist_tendsto_zero.2 htq))
    exact hcl.isSeqClosed hr hu_lim
  · refine fun hseq ↦ IsSeqClosed.isClosed fun u ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ hu_mem hu_lim ↦ ?_
    exact hseq (fun n ↦ (u n).1.1) (fun n ↦ (u n).2.1) p q
      (fun n ↦ (u n).1.2) (fun n ↦ (u n).2.2) hp hq hu_mem
      (tendsto_iff_dist_tendsto_zero.1 (continuous_subtype_val.continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hu_lim)))
      (tendsto_iff_dist_tendsto_zero.1 (continuous_subtype_val.continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hu_lim)))

theorem isW1ContinuousPreorder_iff_seq_closed_w1Dist
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsW1ContinuousPreorder r ↔
      ∀ (ps qs : ℕ → TauCeti.WassersteinSpace 1 X) (p q : TauCeti.WassersteinSpace 1 X),
        (∀ n, r (ps n) (qs n)) → Tendsto (fun n ↦ w1Dist (ps n) p) atTop (𝓝 0) →
        Tendsto (fun n ↦ w1Dist (qs n) q) atTop (𝓝 0) → r p q := by
  rw [IsW1ContinuousPreorder, isW1ContinuousOn_iff_seq_closed_w1Dist]
  exact ⟨fun h ps qs p q hr htp htq ↦ h ps qs p q (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _)
      (mem_univ p) (mem_univ q) hr htp htq,
    fun h ps qs p q _ _ _ _ hr htp htq ↦ h ps qs p q hr htp htq⟩

/-- Every weakly continuous relation on `S' ⊆ ProbabilityMeasure X` restricts to a
$W_1$-continuous relation on any `S ⊆ Δ₁(X)` mapping into `S'`. -/
theorem isW1ContinuousOn_of_isWeaklyContinuousOn
    {S : Set (TauCeti.WassersteinSpace 1 X)} {S' : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    (hsub : (TauCeti.WassersteinSpace.toProbabilityMeasure (p := 1)) '' S ⊆ S')
    (hcont : IsWeaklyContinuousOn S' r) :
    IsW1ContinuousOn S (fun p q ↦ r (p : ProbabilityMeasure X) (q : ProbabilityMeasure X)) := by
  let _inst : TopologicalSpace (TauCeti.WassersteinSpace 1 X) := w1Topology X
  rw [isW1ContinuousOn_iff]
  let f : S → S' := fun p ↦ ⟨(p.1 : ProbabilityMeasure X), hsub ⟨p.1, p.2, rfl⟩⟩
  have hf : Continuous f :=
    (continuous_toProbabilityMeasure_w1.comp continuous_subtype_val).subtype_mk _
  rw [isWeaklyContinuousOn_iff] at hcont
  simpa [Prod.map, f] using hcont.preimage (hf.prodMap hf)

/-- A relation on `S ⊆ Δ₁(X)` continuous in the induced weak topology is $W_1$-continuous. -/
theorem isW1ContinuousOn_of_isDeltaOneWeaklyContinuousOn
    {S : Set (TauCeti.WassersteinSpace 1 X)}
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hcont : IsDeltaOneWeaklyContinuousOn S r) : IsW1ContinuousOn S r := by
  let tW := w1Topology X; let tWeak := deltaOneWeakTopology X
  let tSW : TopologicalSpace S := @instTopologicalSpaceSubtype _ (· ∈ S) tW
  let tSWeak : TopologicalSpace S := @instTopologicalSpaceSubtype _ (· ∈ S) tWeak
  have hf : @Continuous S (ProbabilityMeasure X) tSW inferInstance
      (fun p : S ↦ (p.1 : ProbabilityMeasure X)) :=
    @Continuous.comp S (TauCeti.WassersteinSpace 1 X) (ProbabilityMeasure X) tSW tW
      inferInstance _ _ (continuous_toProbabilityMeasure_w1 (X := X))
      (@continuous_subtype_val _ tW (· ∈ S))
  have hsub : @Continuous S S tSW tSWeak id :=
    continuous_induced_rng.2 (continuous_induced_rng.2 hf)
  have hprod : @Continuous (S × S) (S × S)
      (@instTopologicalSpaceProd S S tSW tSW) (@instTopologicalSpaceProd S S tSWeak tSWeak)
      (Prod.map id id) := @Continuous.prodMap S S S S tSWeak tSWeak tSW tSW id id hsub hsub
  rw [isDeltaOneWeaklyContinuousOn_iff] at hcont; rw [isW1ContinuousOn_iff]
  simpa [Prod.map] using @IsClosed.preimage (S × S) (S × S)
    (@instTopologicalSpaceProd S S tSW tSW) (@instTopologicalSpaceProd S S tSWeak tSWeak)
    (Prod.map id id) hprod _ hcont

theorem isW1ContinuousPreorder_of_isWeaklyContinuous
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} (hcont : IsWeaklyContinuous r) :
    IsW1ContinuousPreorder (fun p q : TauCeti.WassersteinSpace 1 X ↦
      r (p : ProbabilityMeasure X) (q : ProbabilityMeasure X)) :=
  isW1ContinuousOn_of_isWeaklyContinuousOn (S := Set.univ) (subset_univ _) hcont

end W1Continuity

end Continuity

/-! ### 6. Bernoulli utilities and multi-utilities -/

section BernoulliUtilities

section SingleUtility

variable {X : Type*} [MeasurableSpace X]

/-- `u : X → ℝ` is a Bernoulli utility function for `r` on `S : Set (ProbabilityMeasure X)`. -/
def IsBernoulliUtilityOn (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) (u : X → ℝ) : Prop :=
  Measurable u ∧ (∀ p ∈ S, Integrable u (p : Measure X)) ∧
    ∀ p ∈ S, ∀ q ∈ S, r p q ↔ ∫ x, u x ∂(p : Measure X) ≥ ∫ x, u x ∂(q : Measure X)
theorem isBernoulliUtilityOn_def (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) (u : X → ℝ) :
    IsBernoulliUtilityOn S r u = (Measurable u ∧ (∀ p ∈ S, Integrable u (p : Measure X)) ∧
      ∀ p ∈ S, ∀ q ∈ S, r p q ↔ ∫ x, u x ∂(p : Measure X) ≥ ∫ x, u x ∂(q : Measure X)) := by
  rw [IsBernoulliUtilityOn]
@[simp] theorem isBernoulliUtilityOn_iff (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) (u : X → ℝ) :
    IsBernoulliUtilityOn S r u ↔ Measurable u ∧ (∀ p ∈ S, Integrable u (p : Measure X)) ∧
      ∀ p ∈ S, ∀ q ∈ S, r p q ↔ ∫ x, u x ∂(p : Measure X) ≥ ∫ x, u x ∂(q : Measure X) := by
  rw [IsBernoulliUtilityOn]

/-- `r` admits a Bernoulli utility on `S : Set (ProbabilityMeasure X)`. -/
def AdmitsBernoulliUtilityOn (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  ∃ u : X → ℝ, IsBernoulliUtilityOn S r u
theorem admitsBernoulliUtilityOn_def (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    AdmitsBernoulliUtilityOn S r = (∃ u : X → ℝ, IsBernoulliUtilityOn S r u) := by
  rw [AdmitsBernoulliUtilityOn]
@[simp] theorem admitsBernoulliUtilityOn_iff (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    AdmitsBernoulliUtilityOn S r ↔ ∃ u : X → ℝ, IsBernoulliUtilityOn S r u := by
  rw [AdmitsBernoulliUtilityOn]

theorem IsBernoulliUtilityOn.isPreorderOn {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} {u : X → ℝ}
    (hu : IsBernoulliUtilityOn S r u) : IsPreorderOn S r :=
  ⟨fun p hp ↦ (hu.2.2 p hp p hp).2 le_rfl,
    fun p hp q hq s hs hpq hqs ↦
      (hu.2.2 p hp s hs).2 (le_trans ((hu.2.2 q hq s hs).1 hqs) ((hu.2.2 p hp q hq).1 hpq))⟩

theorem IsBernoulliUtilityOn.isTotalOn {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} {u : X → ℝ}
    (hu : IsBernoulliUtilityOn S r u) : IsTotalOn S r := fun p hp q hq ↦ by
  rcases le_total (∫ x, u x ∂(q : Measure X)) (∫ x, u x ∂(p : Measure X)) with h | h
  · exact Or.inl ((hu.2.2 p hp q hq).2 h)
  · exact Or.inr ((hu.2.2 q hq p hp).2 h)

theorem IsBernoulliUtilityOn.isAffineOn {S : Set (ProbabilityMeasure X)}
    {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop} {u : X → ℝ} (hS : IsProbConvex S)
    (hu : IsBernoulliUtilityOn S r u) : IsAffineOn S r := by
  intro p q z hp hq hz t ht0 ht1
  rw [hu.2.2 p hp q hq, hu.2.2 _ (hS.probMix_mem hp hz ht0 ht1.le)
    _ (hS.probMix_mem hq hz ht0 ht1.le),
    integral_probMix p z ht0 ht1.le (hu.2.1 p hp) (hu.2.1 z hz),
    integral_probMix q z ht0 ht1.le (hu.2.1 q hq) (hu.2.1 z hz)]
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  exact ⟨fun h ↦ by linarith [mul_le_mul_of_nonneg_left h h1t.le], fun h ↦ by nlinarith⟩

end SingleUtility

section ContinuousBoundedUtility

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- `r` on `S ⊆ ProbabilityMeasure X` admits a continuous and bounded Bernoulli utility. -/
def AdmitsContinuousBoundedBernoulliUtilityOn (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  ∃ u : X → ℝ, IsBernoulliUtilityOn S r u ∧ Continuous u ∧ ∃ C : ℝ, ∀ x : X, |u x| ≤ C
theorem admitsContinuousBoundedBernoulliUtilityOn_def (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    AdmitsContinuousBoundedBernoulliUtilityOn S r =
      (∃ u : X → ℝ, IsBernoulliUtilityOn S r u ∧ Continuous u ∧ ∃ C : ℝ, ∀ x : X, |u x| ≤ C) :=
  by rw [AdmitsContinuousBoundedBernoulliUtilityOn]
@[simp] theorem admitsContinuousBoundedBernoulliUtilityOn_iff (S : Set (ProbabilityMeasure X))
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    AdmitsContinuousBoundedBernoulliUtilityOn S r ↔
      ∃ u : X → ℝ, IsBernoulliUtilityOn S r u ∧ Continuous u ∧ ∃ C : ℝ, ∀ x : X, |u x| ≤ C :=
  by rw [AdmitsContinuousBoundedBernoulliUtilityOn]

/-- `r` on `ProbabilityMeasure X` admits a continuous and bounded Bernoulli utility. -/
abbrev AdmitsContinuousBoundedBernoulliUtility
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  AdmitsContinuousBoundedBernoulliUtilityOn Set.univ r

theorem admitsContinuousBoundedBernoulliUtilityOn_iff_bcf [OpensMeasurableSpace X]
    (S : Set (ProbabilityMeasure X)) (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    AdmitsContinuousBoundedBernoulliUtilityOn S r ↔
      ∃ u : X →ᵇ ℝ, ∀ p ∈ S, ∀ q ∈ S,
        r p q ↔ ∫ x, u x ∂(p : Measure X) ≥ ∫ x, u x ∂(q : Measure X) := by
  constructor
  · rintro ⟨u, hu, hcont, C, hC⟩
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup u hcont C
      (fun x ↦ by simpa [Real.norm_eq_abs] using hC x), hu.2.2⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, ⟨u.continuous.measurable, fun p _ ↦ u.integrable _, hu⟩, u.continuous, ‖u‖,
      fun x ↦ by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm x⟩

theorem admitsContinuousBoundedBernoulliUtility_iff_bcf [OpensMeasurableSpace X]
    (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    AdmitsContinuousBoundedBernoulliUtility r ↔
      ∃ u : X →ᵇ ℝ, ∀ p q : ProbabilityMeasure X,
        r p q ↔ ∫ x, u x ∂(p : Measure X) ≥ ∫ x, u x ∂(q : Measure X) := by
  rw [AdmitsContinuousBoundedBernoulliUtility, admitsContinuousBoundedBernoulliUtilityOn_iff_bcf]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, fun p q ↦ hu p (mem_univ p) q (mem_univ q)⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, fun p _ q _ ↦ hu p q⟩⟩

end ContinuousBoundedUtility

section MultiUtility

/-- `𝒰 : Set (X → ℝ)` is a Bernoulli multi-utility for `r` on `S : Set (ProbabilityMeasure X)`. -/
def IsBernoulliMultiUtilityOn {X : Type*} [MeasurableSpace X]
    (S : Set (ProbabilityMeasure X)) (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop)
    (𝒰 : Set (X → ℝ)) : Prop :=
  (∀ u ∈ 𝒰, Measurable u) ∧ (∀ u ∈ 𝒰, ∀ p ∈ S, Integrable u (p : Measure X)) ∧
    ∀ p ∈ S, ∀ q ∈ S, r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(p : Measure X) ≥ ∫ x, u x ∂(q : Measure X)
theorem isBernoulliMultiUtilityOn_def {X : Type*} [MeasurableSpace X]
    (S : Set (ProbabilityMeasure X)) (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop)
    (𝒰 : Set (X → ℝ)) :
    IsBernoulliMultiUtilityOn S r 𝒰 =
      ((∀ u ∈ 𝒰, Measurable u) ∧ (∀ u ∈ 𝒰, ∀ p ∈ S, Integrable u (p : Measure X)) ∧
        ∀ p ∈ S, ∀ q ∈ S,
          r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(p : Measure X) ≥ ∫ x, u x ∂(q : Measure X)) := by
  rw [IsBernoulliMultiUtilityOn]
@[simp] theorem isBernoulliMultiUtilityOn_iff {X : Type*} [MeasurableSpace X]
    (S : Set (ProbabilityMeasure X)) (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop)
    (𝒰 : Set (X → ℝ)) :
    IsBernoulliMultiUtilityOn S r 𝒰 ↔
      (∀ u ∈ 𝒰, Measurable u) ∧ (∀ u ∈ 𝒰, ∀ p ∈ S, Integrable u (p : Measure X)) ∧
        ∀ p ∈ S, ∀ q ∈ S,
          r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(p : Measure X) ≥ ∫ x, u x ∂(q : Measure X) := by
  rw [IsBernoulliMultiUtilityOn]

theorem isBernoulliUtilityOn_iff_singleton {X : Type*} [MeasurableSpace X]
    (S : Set (ProbabilityMeasure X)) (r : ProbabilityMeasure X → ProbabilityMeasure X → Prop)
    (u : X → ℝ) : IsBernoulliUtilityOn S r u ↔ IsBernoulliMultiUtilityOn S r {u} := by
  simp [isBernoulliUtilityOn_iff, isBernoulliMultiUtilityOn_iff]

theorem IsBernoulliMultiUtilityOn.isPreorderOn {X : Type*} [MeasurableSpace X]
    {S : Set (ProbabilityMeasure X)} {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    {𝒰 : Set (X → ℝ)} (h𝒰 : IsBernoulliMultiUtilityOn S r 𝒰) : IsPreorderOn S r :=
  ⟨fun p hp ↦ (h𝒰.2.2 p hp p hp).2 fun _ _ ↦ le_rfl,
    fun p hp q hq s hs hpq hqs ↦ (h𝒰.2.2 p hp s hs).2 fun u hu ↦
      le_trans ((h𝒰.2.2 q hq s hs).1 hqs u hu) ((h𝒰.2.2 p hp q hq).1 hpq u hu)⟩

theorem IsBernoulliMultiUtilityOn.isAffineOn {X : Type*} [MeasurableSpace X]
    {S : Set (ProbabilityMeasure X)} {r : ProbabilityMeasure X → ProbabilityMeasure X → Prop}
    {𝒰 : Set (X → ℝ)} (hS : IsProbConvex S) (h𝒰 : IsBernoulliMultiUtilityOn S r 𝒰) :
    IsAffineOn S r := by
  intro p q z hp hq hz t ht0 ht1
  rw [h𝒰.2.2 p hp q hq, h𝒰.2.2 _ (hS.probMix_mem hp hz ht0 ht1.le)
    _ (hS.probMix_mem hq hz ht0 ht1.le)]
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [integral_probMix p z ht0 ht1.le (h𝒰.2.1 u hu p hp) (h𝒰.2.1 u hu z hz),
      integral_probMix q z ht0 ht1.le (h𝒰.2.1 u hu q hq) (h𝒰.2.1 u hu z hz)]
    linarith [mul_le_mul_of_nonneg_left (h u hu) h1t.le]
  · have hmix := h u hu
    rw [integral_probMix p z ht0 ht1.le (h𝒰.2.1 u hu p hp) (h𝒰.2.1 u hu z hz),
      integral_probMix q z ht0 ht1.le (h𝒰.2.1 u hu q hq) (h𝒰.2.1 u hu z hz)] at hmix
    nlinarith

section DeltaOneMultiUtility

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Bernoulli multi-utility for `r` on `TauCeti.WassersteinSpace 1 X` (`𝒰 : Set (X → ℝ)`). -/
def IsBernoulliMultiUtility
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (𝒰 : Set (X → ℝ)) : Prop :=
  (∀ u ∈ 𝒰, Measurable u) ∧
    (∀ u ∈ 𝒰, ∀ p : TauCeti.WassersteinSpace 1 X, Integrable u (deltaOneMeasure p)) ∧
    ∀ p q : TauCeti.WassersteinSpace 1 X,
      r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)
theorem isBernoulliMultiUtility_def
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) (𝒰 : Set (X → ℝ)) :
    IsBernoulliMultiUtility r 𝒰 =
      ((∀ u ∈ 𝒰, Measurable u) ∧
        (∀ u ∈ 𝒰, ∀ p : TauCeti.WassersteinSpace 1 X, Integrable u (deltaOneMeasure p)) ∧
        ∀ p q : TauCeti.WassersteinSpace 1 X,
          r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)) := by
  rw [IsBernoulliMultiUtility]
@[simp] theorem isBernoulliMultiUtility_iff
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) (𝒰 : Set (X → ℝ)) :
    IsBernoulliMultiUtility r 𝒰 ↔
      (∀ u ∈ 𝒰, Measurable u) ∧
        (∀ u ∈ 𝒰, ∀ p : TauCeti.WassersteinSpace 1 X, Integrable u (deltaOneMeasure p)) ∧
        ∀ p q : TauCeti.WassersteinSpace 1 X,
          r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) := by
  rw [IsBernoulliMultiUtility]

theorem IsBernoulliMultiUtility.isPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop} {𝒰 : Set (X → ℝ)}
    (h𝒰 : IsBernoulliMultiUtility r 𝒰) : IsPreorder (TauCeti.WassersteinSpace 1 X) r :=
  { refl := fun p ↦ (h𝒰.2.2 p p).2 fun _ _ ↦ le_rfl,
    trans := fun p q s hpq hqs ↦ (h𝒰.2.2 p s).2 fun u hu ↦
      le_trans ((h𝒰.2.2 q s).1 hqs u hu) ((h𝒰.2.2 p q).1 hpq u hu) }

theorem IsBernoulliMultiUtility.isAffinePreorder [OpensMeasurableSpace X]
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop} {𝒰 : Set (X → ℝ)}
    (h𝒰 : IsBernoulliMultiUtility r 𝒰) : IsAffinePreorder r := by
  rw [isAffinePreorder_iff]
  intro p q z t ht0 ht1
  rw [h𝒰.2.2 p q, h𝒰.2.2 (mix p z ht0 ht1.le) (mix q z ht0 ht1.le)]
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [integral_mix p z ht0 ht1.le (h𝒰.2.1 u hu p) (h𝒰.2.1 u hu z),
      integral_mix q z ht0 ht1.le (h𝒰.2.1 u hu q) (h𝒰.2.1 u hu z)]
    linarith [mul_le_mul_of_nonneg_left (h u hu) h1t.le]
  · have hmix := h u hu
    rw [integral_mix p z ht0 ht1.le (h𝒰.2.1 u hu p) (h𝒰.2.1 u hu z),
      integral_mix q z ht0 ht1.le (h𝒰.2.1 u hu q) (h𝒰.2.1 u hu z)] at hmix
    nlinarith

/-- Bernoulli multi-utility on `Δ₁(X)` given by a set of `OptimalTransport.LipZero X e` maps. -/
def IsLipZeroMultiUtility {e : X}
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (𝒰 : Set (OptimalTransport.LipZero X e)) : Prop :=
  ∀ p q : TauCeti.WassersteinSpace 1 X,
    r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)
theorem isLipZeroMultiUtility_def {e : X}
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (𝒰 : Set (OptimalTransport.LipZero X e)) :
    IsLipZeroMultiUtility r 𝒰 = (∀ p q : TauCeti.WassersteinSpace 1 X,
      r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q)) := by
  rw [IsLipZeroMultiUtility]
@[simp] theorem isLipZeroMultiUtility_iff {e : X}
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (𝒰 : Set (OptimalTransport.LipZero X e)) :
    IsLipZeroMultiUtility r 𝒰 ↔ ∀ p q : TauCeti.WassersteinSpace 1 X,
      r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) := by
  rw [IsLipZeroMultiUtility]

/-- Lipschitz Bernoulli multi-utility for `r` on `TauCeti.WassersteinSpace 1 X`. -/
def IsLipschitzMultiUtility
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (𝒰 : Set (X → ℝ)) : Prop :=
  (∀ u ∈ 𝒰, ∃ K : ℝ≥0, LipschitzWith K u) ∧ IsBernoulliMultiUtility r 𝒰
theorem isLipschitzMultiUtility_def
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) (𝒰 : Set (X → ℝ)) :
    IsLipschitzMultiUtility r 𝒰 =
      ((∀ u ∈ 𝒰, ∃ K : ℝ≥0, LipschitzWith K u) ∧ IsBernoulliMultiUtility r 𝒰) := by
  rw [IsLipschitzMultiUtility]
@[simp] theorem isLipschitzMultiUtility_iff [OpensMeasurableSpace X]
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) (𝒰 : Set (X → ℝ)) :
    IsLipschitzMultiUtility r 𝒰 ↔
      (∀ u ∈ 𝒰, ∃ K : ℝ≥0, LipschitzWith K u) ∧
        ∀ p q : TauCeti.WassersteinSpace 1 X,
          r p q ↔ ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) := by
  rw [IsLipschitzMultiUtility]
  refine ⟨fun ⟨hlip, hmu⟩ ↦ ⟨hlip, hmu.2.2⟩, fun ⟨hlip, hrep⟩ ↦
    ⟨hlip, fun u hu ↦ (hlip u hu).choose_spec.continuous.measurable,
      fun u hu p ↦ integrable_of_lipschitzWith p (hlip u hu).choose_spec, hrep⟩⟩

theorem isLipZeroMultiUtility_iff_isLipschitzMultiUtility [OpensMeasurableSpace X] {e : X}
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop)
    (𝒰 : Set (OptimalTransport.LipZero X e)) :
    IsLipZeroMultiUtility r 𝒰 ↔
      IsLipschitzMultiUtility r ((fun u : OptimalTransport.LipZero X e ↦ (u : X → ℝ)) '' 𝒰) := by
  rw [isLipZeroMultiUtility_iff, isLipschitzMultiUtility_iff]
  constructor
  · intro h
    refine ⟨fun _ ⟨u, _, hu⟩ ↦ hu ▸ ⟨_, u.lipschitzWith_lipschitzConst⟩, fun p q ↦ ?_⟩
    rw [h p q]; simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  · intro h p q
    rw [h.2 p q]; simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem IsLipschitzMultiUtility.isPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop} {𝒰 : Set (X → ℝ)}
    (h𝒰 : IsLipschitzMultiUtility r 𝒰) : IsPreorder (TauCeti.WassersteinSpace 1 X) r := by
  rw [isLipschitzMultiUtility_def] at h𝒰; exact h𝒰.2.isPreorder

theorem IsLipschitzMultiUtility.isAffinePreorder [OpensMeasurableSpace X]
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop} {𝒰 : Set (X → ℝ)}
    (h𝒰 : IsLipschitzMultiUtility r 𝒰) : IsAffinePreorder r := by
  rw [isLipschitzMultiUtility_def] at h𝒰; exact h𝒰.2.isAffinePreorder

end DeltaOneMultiUtility

end MultiUtility

end BernoulliUtilities

attribute [nolint defsWithUnderscore]
  AdmitsBernoulliUtilityOn AdmitsContinuousBoundedBernoulliUtility
  AdmitsContinuousBoundedBernoulliUtilityOn EquivPart IsAffineOn IsAffinePreorder
  IsBernoulliMultiUtility IsBernoulliMultiUtilityOn IsBernoulliUtilityOn IsDeltaOneAffineOn
  IsDeltaOneConvex IsDeltaOnePairConvex IsDeltaOneWeaklyAffineOn IsDeltaOneWeaklyContinuousOn
  IsLipZeroMultiUtility IsLipschitzMultiUtility IsPreorderOn IsProbAffine IsProbConvex
  IsProbPairConvex IsProbWeaklyAffine IsTVSAffineOn IsTVSWeaklyAffineOn IsTotalOn
  IsW1ContinuousOn IsW1ContinuousPreorder IsWeaklyAffine IsWeaklyAffineOn IsWeaklyContinuous
  IsWeaklyContinuousOn StrictPart deltaOneWeakTopology discreteMetricSpace minSupp
  minSuppDeltaOnePreorder minSuppPreorder probMix w1Topology

end Papers.arxiv_2104_11205
