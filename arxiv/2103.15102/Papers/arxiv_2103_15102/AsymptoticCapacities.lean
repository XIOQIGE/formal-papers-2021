module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kupper, José Miguel Zapata, "Weakly
   maxitive set functions and their possibility distributions", arXiv:2103.15102,
   https://arxiv.org/abs/2103.15102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15102.Representation
import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Asymptotic Concentration of Capacities

Formalization of Section 7.1 of Kupper and Zapata, *Weakly maxitive set functions and their
possibility distributions* (`arXiv:2103.15102`, `main.tex:894–1006`): sublinear expectations and
capacities, `asympCapacityConcentration` (`\eqref{UpperLowerConcentrations}`), Lemma 7.1,
Proposition 7.2, and
Remark 7.3, together
with `witness_rem7_3_nonClosed_compact` witnessing non-closedness of Borel compact sets in
non-Hausdorff spaces (so the localization upper bound proceeds directly for Borel compact $K$
without assuming `T2Space`).
-/

public section

namespace Papers.arxiv_2103_15102

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

section SublinearCapacityBasics

variable {E : Type*} [MeasurableSpace E]

private noncomputable def borelInd (A : Set E) (x : E) : EReal := by
  classical exact if x ∈ A then 1 else 0

omit [MeasurableSpace E] in
private lemma borelInd_of_mem {A : Set E} {x : E} (hx : x ∈ A) : borelInd A x = 1 := by
  classical simp [borelInd, hx]

omit [MeasurableSpace E] in
private lemma borelInd_of_notMem {A : Set E} {x : E} (hx : x ∉ A) : borelInd A x = 0 := by
  classical simp [borelInd, hx]

omit [MeasurableSpace E] in
private lemma sublinearCapacity_eq (ℰ : (E → EReal) → EReal) (A : Set E) :
    sublinearCapacity ℰ A = (ℰ (borelInd A)).toENNReal := by rw [sublinearCapacity_def]; rfl

private lemma isBorelBddAbove_const (c : ℝ) : IsBorelBddAbove (fun _ : E ↦ (c : EReal)) :=
  isBorelBddAbove_iff.mpr ⟨measurable_const, fun _ ↦ EReal.coe_ne_top c, c, fun _ ↦ le_rfl⟩

private lemma isBorelBddAbove_add {f g : E → EReal}
    (hf : IsBorelBddAbove f) (hg : IsBorelBddAbove g) : IsBorelBddAbove (fun x ↦ f x + g x) := by
  rcases isBorelBddAbove_iff.mp hf with ⟨hm1, hnt1, M1, hM1⟩
  rcases isBorelBddAbove_iff.mp hg with ⟨hm2, hnt2, M2, hM2⟩
  exact isBorelBddAbove_iff.mpr ⟨hm1.add hm2, fun x ↦ EReal.add_ne_top (hnt1 x) (hnt2 x),
    M1 + M2, fun x ↦ (add_le_add (hM1 x) (hM2 x)).trans_eq (EReal.coe_add M1 M2).symm⟩

private lemma isBorelBddAbove_smul {α : ℝ} (hα : 0 ≤ α) {f : E → EReal}
    (hf : IsBorelBddAbove f) : IsBorelBddAbove (fun x ↦ (α : EReal) * f x) := by
  rcases isBorelBddAbove_iff.mp hf with ⟨hm, _, M, hM⟩
  have hbdd : ∀ x, (α : EReal) * f x ≤ ((α * max M 0 : ℝ) : EReal) := fun x ↦
    (mul_le_mul_of_nonneg_left ((hM x).trans (EReal.coe_le_coe_iff.mpr (le_max_left M 0)))
      (EReal.coe_nonneg.mpr hα)).trans_eq (EReal.coe_mul α _).symm
  exact isBorelBddAbove_iff.mpr ⟨hm.const_mul _,
    fun x ↦ ne_of_lt ((hbdd x).trans_lt (EReal.coe_lt_top _)), α * max M 0, hbdd⟩

private lemma isBorelBddAbove_borelInd {A : Set E} (hA : MeasurableSet A) :
    IsBorelBddAbove (borelInd A) := by
  have hm : Measurable (borelInd A) :=
    (show borelInd A = A.indicator (fun _ ↦ (1 : EReal)) from funext fun x ↦ by
      by_cases hx : x ∈ A <;> simp [borelInd_of_mem, borelInd_of_notMem, hx]) ▸
    measurable_const.indicator hA
  have hbdd : ∀ x, borelInd A x ≤ ((1 : ℝ) : EReal) := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [borelInd_of_mem, borelInd_of_notMem, hx, EReal.coe_one]
  exact isBorelBddAbove_iff.mpr
    ⟨hm, fun x ↦ ne_of_lt ((hbdd x).trans_lt (EReal.coe_lt_top 1)), 1, hbdd⟩

/-- Positive homogeneity with factor zero yields $\mathcal{E}(0) = 0$. -/
theorem IsSublinearExpectationOnBorel.apply_zero {ℰ : (E → EReal) → EReal}
    (hℰ : IsSublinearExpectationOnBorel ℰ) : ℰ (fun _ ↦ 0) = 0 := by
  simpa using hℰ.map_smul_nonneg (isBorelBddAbove_const 0) (le_refl (0 : ℝ))

/-- Translation equivariance applied to zero yields $\mathcal{E}(c) = c$ for real $c$. -/
theorem IsSublinearExpectationOnBorel.apply_const {ℰ : (E → EReal) → EReal}
    (hℰ : IsSublinearExpectationOnBorel ℰ) (c : ℝ) : ℰ (fun _ ↦ (c : EReal)) = (c : EReal) := by
  simpa [hℰ.apply_zero] using hℰ.map_add_const (isBorelBddAbove_const 0) c

private lemma IsSublinearExpectationOnBorel.borelInd_nonneg {ℰ : (E → EReal) → EReal}
    (hℰ : IsSublinearExpectationOnBorel ℰ) {A : Set E} (hA : MeasurableSet A) :
    0 ≤ ℰ (borelInd A) :=
  hℰ.apply_zero.symm.trans_le (hℰ.mono (isBorelBddAbove_const 0) (isBorelBddAbove_borelInd hA)
    fun x ↦ by by_cases hx : x ∈ A <;> simp [borelInd_of_mem, borelInd_of_notMem, hx])

/-- The capacity associated to a sublinear expectation vanishes on the empty set. -/
theorem sublinearCapacity_empty (ℰ : (E → EReal) → EReal)
    (hℰ : IsSublinearExpectationOnBorel ℰ) : sublinearCapacity ℰ (∅ : Set E) = 0 := by
  rw [sublinearCapacity_eq, show borelInd (∅ : Set E) = fun _ ↦ 0 from
    funext fun x ↦ borelInd_of_notMem (Set.notMem_empty x), hℰ.apply_zero, EReal.toENNReal_zero]

/-- The capacity associated to a sublinear expectation assigns mass $1$ to the whole space. -/
theorem sublinearCapacity_univ (ℰ : (E → EReal) → EReal)
    (hℰ : IsSublinearExpectationOnBorel ℰ) : sublinearCapacity ℰ (Set.univ : Set E) = 1 := by
  rw [sublinearCapacity_eq, show borelInd (Set.univ : Set E) = fun _ ↦ ((1 : ℝ) : EReal) from
    funext fun x ↦ by simp [borelInd_of_mem (Set.mem_univ x)], hℰ.apply_const 1, EReal.coe_one,
    ← EReal.coe_ennreal_one, EReal.toENNReal_coe]

/-- The capacity of every measurable set is bounded above by $1$. -/
theorem sublinearCapacity_le_one (ℰ : (E → EReal) → EReal)
    (hℰ : IsSublinearExpectationOnBorel ℰ) {A : Set E} (hA : MeasurableSet A) :
    sublinearCapacity ℰ A ≤ 1 := by
  rw [sublinearCapacity_eq]
  exact (EReal.toENNReal_le_toENNReal ((hℰ.mono (isBorelBddAbove_borelInd hA)
    (isBorelBddAbove_const 1) fun x ↦ by by_cases hx : x ∈ A <;>
      simp [borelInd_of_mem, borelInd_of_notMem, hx, EReal.coe_one]).trans_eq
    (by rw [hℰ.apply_const 1, EReal.coe_one]))).trans_eq
    (by rw [← EReal.coe_ennreal_one, EReal.toENNReal_coe])

/-- The capacity associated to a sublinear expectation is monotone on measurable sets. -/
theorem sublinearCapacity_mono (ℰ : (E → EReal) → EReal)
    (hℰ : IsSublinearExpectationOnBorel ℰ) {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    sublinearCapacity ℰ A ≤ sublinearCapacity ℰ B := by
  rw [sublinearCapacity_eq, sublinearCapacity_eq]
  refine EReal.toENNReal_le_toENNReal (hℰ.mono (isBorelBddAbove_borelInd hA)
    (isBorelBddAbove_borelInd hB) fun x ↦ ?_)
  by_cases hxA : x ∈ A
  · rw [borelInd_of_mem hxA, borelInd_of_mem (hAB hxA)]
  · rw [borelInd_of_notMem hxA]; by_cases hxB : x ∈ B <;>
      simp [borelInd_of_mem, borelInd_of_notMem, hxB]

/-- The capacity associated to a sublinear expectation is finitely subadditive on measurable sets.
-/
theorem sublinearCapacity_union_le (ℰ : (E → EReal) → EReal)
    (hℰ : IsSublinearExpectationOnBorel ℰ) {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    sublinearCapacity ℰ (A ∪ B) ≤ sublinearCapacity ℰ A + sublinearCapacity ℰ B := by
  rw [sublinearCapacity_eq, sublinearCapacity_eq, sublinearCapacity_eq]
  have hpt : borelInd (A ∪ B) ≤ fun x ↦ borelInd A x + borelInd B x := fun x ↦ by
    dsimp only; by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · rw [borelInd_of_mem (Set.mem_union_left B hxA), borelInd_of_mem hxA, borelInd_of_mem hxB]
      exact le_add_of_nonneg_right zero_le_one
    · simp [borelInd_of_mem, borelInd_of_notMem, hxA, hxB]
    · simp [borelInd_of_mem, borelInd_of_notMem, hxA, hxB]
    · simp [borelInd_of_notMem, hxA, hxB]
  have hto := EReal.toENNReal_le_toENNReal ((hℰ.mono (isBorelBddAbove_borelInd (hA.union hB))
    (isBorelBddAbove_add (isBorelBddAbove_borelInd hA) (isBorelBddAbove_borelInd hB)) hpt).trans
    (hℰ.add_le (isBorelBddAbove_borelInd hA) (isBorelBddAbove_borelInd hB)))
  rwa [EReal.toENNReal_add (hℰ.borelInd_nonneg hA) (hℰ.borelInd_nonneg hB)] at hto

/-- Finite subadditivity of `sublinearCapacity` over indexed finite unions of measurable sets. -/
theorem sublinearCapacity_finset_biUnion_le {ι : Type*} (ℰ : (E → EReal) → EReal)
    (hℰ : IsSublinearExpectationOnBorel ℰ) (s : Finset ι) (B : ι → Set E)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    sublinearCapacity ℰ (⋃ i ∈ s, B i) ≤ ∑ i ∈ s, sublinearCapacity ℰ (B i) := by
  classical induction s using Finset.induction with
  | empty => simp [sublinearCapacity_empty ℰ hℰ]
  | insert a s has ih =>
    have hs : ∀ i ∈ s, MeasurableSet (B i) := fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (sublinearCapacity_union_le ℰ hℰ (hB a (Finset.mem_insert_self a s))
      (Finset.measurableSet_biUnion s hs)).trans (add_le_add_right (ih hs) _)

end SublinearCapacityBasics

section AsymptoticConcentration

variable {E : Type*} [TopologicalSpace E] [Preorder E]
variable [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma isOpenOrClosedUpper_measurableSet {A : Set E} (hA : IsOpenOrClosedUpper A) :
    MeasurableSet A :=
  (isOpenOrClosedUpper_iff.mp hA).elim (fun hO ↦ (isOpenUpper_iff.mp hO).1.measurableSet)
    (fun hC ↦ (isClosedUpper_iff.mp hC).1.measurableSet)

private lemma inv_natCast_ereal_nonneg (n : ℕ) :
    (0 : EReal) ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.mpr (by positivity)

private lemma inv_natCast_ereal_pos (n : ℕ) :
    (0 : EReal) < ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)

private lemma tendsto_inv_succ_nnreal :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0)⁻¹)) atTop (𝓝 (0 : ℝ≥0)) := by
  rw [← NNReal.tendsto_coe]; simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The asymptotic concentration $J_A := \limsup_{n \to \infty} \frac{1}{n} \log \mu_n(A)$
associated to a sequence of sublinear expectations $(\mathcal{E}_n)$ on Borel functions. -/
noncomputable def asympCapacityConcentration (ℰ : ℕ → (E → EReal) → EReal)
    (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n)) : Concentration E where
  toFun := asympLogRate (fun n ↦ sublinearCapacity (ℰ n))
  map_empty := by
    rw [asympLogRate_def, show (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (ℰ n) ∅)) = fun _ ↦ (⊥ : EReal) from funext fun n ↦ by
      rw [sublinearCapacity_empty (ℰ n) (hℰ n), ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (inv_natCast_ereal_pos n), limsup_const]
  map_univ := by
    rw [asympLogRate_def, show (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (ℰ n) Set.univ)) = fun _ ↦ (0 : EReal) from
      funext fun n ↦ by rw [sublinearCapacity_univ (ℰ n) (hℰ n), ENNReal.log_one, mul_zero],
      limsup_const]
  le_zero A hA := by
    rw [asympLogRate_def]
    exact (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_nonpos_of_nonneg_of_nonpos
      (inv_natCast_ereal_nonneg n) ((ENNReal.log_monotone (sublinearCapacity_le_one (ℰ n) (hℰ n)
        (isOpenOrClosedUpper_measurableSet hA))).trans_eq ENNReal.log_one))).trans_eq
      (limsup_const (0 : EReal))
  mono A B hA hB hAB := by
    rw [asympLogRate_def, asympLogRate_def]
    exact limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (sublinearCapacity_mono (ℰ n) (hℰ n)
        (isOpenOrClosedUpper_measurableSet hA) (isOpenOrClosedUpper_measurableSet hB) hAB))
      (inv_natCast_ereal_nonneg n))

@[simp]
theorem asympCapacityConcentration_apply (ℰ : ℕ → (E → EReal) → EReal)
    (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n)) (A : Set E) :
    asympCapacityConcentration ℰ hℰ A = asympLogRate (fun n ↦ sublinearCapacity (ℰ n)) A := by
  unfold asympCapacityConcentration; rfl

/-- The asymptotic concentration generated by a sequence of sublinear expectations is weakly
maxitive. -/
theorem isWeaklyMaxitive_asympCapacityConcentration (ℰ : ℕ → (E → EReal) → EReal)
    (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n)) :
    IsWeaklyMaxitive (asympCapacityConcentration ℰ hℰ) := by
  rw [isWeaklyMaxitive_iff]; intro m A B hA hB hAB
  cases m with
  | zero =>
    rw [show A = ∅ from eq_empty_of_forall_notMem fun x hx ↦ by simpa using hAB hx,
      (asympCapacityConcentration ℰ hℰ).apply_empty]; exact bot_le
  | succ k =>
    have hAm := (isClosedUpper_iff.mp hA).1.measurableSet
    have hBm : ∀ i : Fin (k + 1), MeasurableSet (B i) :=
      fun i ↦ (isOpenUpper_iff.mp (hB i)).1.measurableSet
    have hle : ∀ n : ℕ, ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (ℰ n) A) ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (∑ i : Fin (k + 1), sublinearCapacity (ℰ n) (B i)) := fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone ((sublinearCapacity_mono (ℰ n) (hℰ n) hAm
        (MeasurableSet.iUnion hBm) hAB).trans ((by simp : (⋃ i ∈ (Finset.univ : Finset
          (Fin (k + 1))), B i) = ⋃ i, B i) ▸ sublinearCapacity_finset_biUnion_le (ℰ n) (hℰ n)
          Finset.univ B fun i _ ↦ hBm i))) (inv_natCast_ereal_nonneg n)
    have hplt : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∑ i : Fin (k + 1), sublinearCapacity (ℰ n) (B i))) atTop =
        Finset.univ.sup (fun i : Fin (k + 1) ↦ asympCapacityConcentration ℰ hℰ (B i)) := by
      simpa only [asympCapacityConcentration_apply, asympLogRate_def, NNReal.coe_inv,
        NNReal.coe_natCast] using TauCeti.Probability.limsup_mul_log_finset_sum_of_nonempty
        tendsto_inv_succ_nnreal Finset.univ_nonempty (fun i n ↦ sublinearCapacity (ℰ n) (B i))
    rw [asympCapacityConcentration_apply, asympLogRate_def]
    exact ((limsup_le_limsup (Eventually.of_forall hle)).trans_eq hplt).trans
      (Finset.sup_le fun i _ ↦ le_iSup (fun j ↦ asympCapacityConcentration ℰ hℰ (B j)) i)

end AsymptoticConcentration

section RepresentationHelper

variable {E : Type*} [TopologicalSpace E] [Preorder E]

omit [TopologicalSpace E] [Preorder E] in
private lemma ereal_le_of_forall_pos_add_le {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : EReal)) : a ≤ b := by
  cases b with
  | top => exact le_top
  | bot => have h' := h 1 zero_lt_one; rwa [EReal.bot_add] at h'
  | coe r =>
    cases a with
    | bot => exact bot_le
    | top =>
      have h' := h 1 zero_lt_one
      rw [← EReal.coe_add, top_le_iff] at h'
      exact absurd h' (EReal.coe_ne_top _)
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt; push Not at hlt
      have h' := h ((s - r) / 2) (by linarith)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h'
      linarith

private lemma maxitiveIntegral_eq_of_representation (J : Concentration E)
    (ψ : (E → EReal) → EReal) (h0 : ψ (fun _ ↦ 0) = 0)
    (hmono : ∀ ⦃f g : E → EReal⦄, IsIncLscOrUscBddAbove f → IsIncLscOrUscBddAbove g →
      f ≤ g → ψ f ≤ ψ g)
    (htrans : ∀ ⦃f : E → EReal⦄, IsIncLscOrUscBddAbove f → ∀ c : ℝ,
      ψ (fun x ↦ f x + (c : EReal)) = ψ f + (c : EReal))
    (hwm : IsWeaklyMaxitiveBddFunctional ψ)
    (hJ : ∀ ⦃A : Set E⦄, IsOpenOrClosedUpper A → ψ (negInfIndicator A) = J A)
    {f : E → EReal} (hfL : IsIncLscBddAbove f) (hfU : IsIncUscBddAbove f) :
    ψ f = maxitiveIntegral J f := by
  rw [maxitiveIntegral_representation ψ h0 hmono htrans hwm hfL hfU,
    maxitiveIntegral_of_isIncLsc _ hfL.isIncLsc, maxitiveIntegral_of_isIncLsc _ hfL.isIncLsc]
  refine iSup_congr fun c ↦ congrArg ((c : EReal) + ·) ?_
  rw [show (inducedConcentration ψ h0 hmono htrans).toFun {x : E | (c : EReal) < f x} =
      inducedConcentration ψ h0 hmono htrans {x : E | (c : EReal) < f x} from rfl,
    inducedConcentration_apply]
  exact hJ (hfL.isIncLsc.isOpenUpper_gt c).isOpenOrClosedUpper

end RepresentationHelper

section Proposition72

variable {E : Type*} [TopologicalSpace E] [Preorder E]
variable [MeasurableSpace E] [OpensMeasurableSpace E]

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma natCast_succ_mul_bot (n : ℕ) : (((n + 1 : ℕ) : EReal) * ⊥) = ⊥ :=
  EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma natCast_succ_mul_coe (n : ℕ) (r : ℝ) :
    (((n + 1 : ℕ) : EReal) * (r : EReal)) = ((((n + 1 : ℕ) : ℝ) * r : ℝ) : EReal) := by
  rw [← EReal.coe_natCast, ← EReal.coe_mul]

private lemma isIncLscOrUscBddAbove_measurable {f : E → EReal} (hf : IsIncLscOrUscBddAbove f) :
    Measurable f :=
  (isIncLscOrUscBddAbove_iff.mp hf).elim (fun hL ↦ (isIncLsc_iff.mp hL.isIncLsc).2.1.measurable)
    (fun hU ↦ (isIncUsc_iff.mp hU.isIncUsc).2.1.measurable)

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma ereal_exp_natMul_add_const (n : ℕ) (z : EReal) (c : ℝ) :
    EReal.exp (((n + 1 : ℕ) : EReal) * (z + (c : EReal))) =
      ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * c)) *
        EReal.exp (((n + 1 : ℕ) : EReal) * z) := by
  have h1 : (((n + 1 : ℕ) : EReal)) = ((((n + 1 : ℕ) : ℝ)) : EReal) := EReal.coe_natCast.symm
  rw [h1, EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (by positivity))
      (EReal.coe_ne_top _),
    EReal.exp_add, mul_comm, ← EReal.coe_mul, EReal.exp_coe, mul_comm, ← h1]

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma limsup_add_coe_ereal (u : ℕ → EReal) (c : ℝ) :
    limsup (fun n : ℕ ↦ (c : EReal) + u n) atTop = (c : EReal) + limsup u atTop := by
  have hle := EReal.limsup_add_le (f := atTop) (u := fun _ : ℕ ↦ (c : EReal)) (v := u)
    (.inl (by simp [limsup_const])) (.inl (by simp [limsup_const]))
  rw [limsup_const] at hle
  refine le_antisymm hle ?_
  rw [show (fun n : ℕ ↦ (c : EReal) + u n) = u + fun _ : ℕ ↦ (c : EReal) from
    funext fun _ ↦ add_comm _ _, add_comm (c : EReal)]
  simpa [liminf_const] using
    EReal.le_limsup_add (f := atTop) (u := u) (v := fun _ : ℕ ↦ (c : EReal))

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma exists_fin_le_of_le_iSup {k : ℕ} {g₀ : E → EReal} {g : Fin (k + 1) → E → EReal}
    (hle : ∀ x, g₀ x ≤ ⨆ i, g i x) (x : E) : ∃ i₀ : Fin (k + 1), g₀ x ≤ g i₀ x := by
  rcases Finset.exists_max_image Finset.univ (fun i : Fin (k + 1) ↦ g i x)
    Finset.univ_nonempty with ⟨i₀, _, hi₀⟩
  exact ⟨i₀, (hle x).trans (iSup_le fun i ↦ hi₀ i (Finset.mem_univ i))⟩

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma exp_natMul_mono {n : ℕ} {a b : EReal} (hab : a ≤ b) :
    EReal.exp (((n + 1 : ℕ) : EReal) * a) ≤ EReal.exp (((n + 1 : ℕ) : EReal) * b) :=
  EReal.exp_monotone (mul_le_mul_of_nonneg_left hab (by positivity))

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma maxitiveIntegral_eq_limsup_log_of_axioms (J : Concentration E)
    (F : ℕ → (E → EReal) → ℝ≥0∞)
    (hF_mono : ∀ n ⦃g₁ g₂ : E → EReal⦄, IsIncLscOrUscBddAbove g₁ →
      IsIncLscOrUscBddAbove g₂ → g₁ ≤ g₂ → F n g₁ ≤ F n g₂)
    (hF_add : ∀ n ⦃g : E → EReal⦄, IsIncLscOrUscBddAbove g → ∀ c : ℝ,
      F n (fun x ↦ g x + (c : EReal)) =
        ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * c)) * F n g)
    (hF_bot : ∀ n ⦃g₀ : E → EReal⦄, (∀ x, g₀ x = ⊥) → F n g₀ = 0)
    (hF_wm : ∀ n (k : ℕ) (g₀ : E → EReal) (g : Fin (k + 1) → E → EReal),
      IsIncUscBddAbove g₀ → (∀ i, IsIncLscBddAbove (g i)) → (∀ x, g₀ x ≤ ⨆ i, g i x) →
      F n g₀ ≤ ∑ i : Fin (k + 1), F n (g i))
    (r : ℝ) (hr : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (F n (fun _ ↦ 0))) atTop = (r : EReal))
    (hJ : ∀ ⦃A : Set E⦄, IsOpenOrClosedUpper A →
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (F n (negInfIndicator A))) atTop - (r : EReal) = J A)
    {f : E → EReal} (hfL : IsIncLscBddAbove f) (hfU : IsIncUscBddAbove f) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (F n f)) atTop - (r : EReal) = maxitiveIntegral J f := by
  let w : ℕ → EReal := fun n ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal)
  let ψ : (E → EReal) → EReal :=
    fun g ↦ limsup (fun n ↦ w n * ENNReal.log (F n g)) atTop - (r : EReal)
  refine maxitiveIntegral_eq_of_representation J ψ
    (by change limsup (fun n ↦ w n * ENNReal.log (F n fun _ ↦ 0)) atTop - (r : EReal) = 0
        rw [hr, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero])
    (fun g₁ g₂ hg₁ hg₂ hle ↦ add_le_add_left (limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hF_mono n hg₁ hg₂ hle))
        (inv_natCast_ereal_nonneg n))) _)
    (fun g hg c ↦ ?_) ?_ (fun A hA ↦ hJ hA) hfL hfU
  · have heq : (fun n : ℕ ↦ w n * ENNReal.log (F n (fun x ↦ g x + (c : EReal)))) =
        fun n : ℕ ↦ (c : EReal) + w n * ENNReal.log (F n g) := funext fun n ↦ by
      have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hF_add n hg c, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
        Real.log_exp, EReal.left_distrib_of_nonneg_of_ne_top (inv_natCast_ereal_nonneg n)
          (EReal.coe_ne_top _), ← EReal.coe_mul,
        show (((n + 1 : ℕ) : ℝ)⁻¹) * (((n + 1 : ℕ) : ℝ) * c) = c by field_simp [hm]]
    dsimp only [ψ]; rw [heq, limsup_add_coe_ereal, add_comm (c : EReal) _]
    cases limsup (fun n ↦ w n * ENNReal.log (F n g)) atTop with
    | bot => simp | top => simp
    | coe s => simp only [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring
  · rw [isWeaklyMaxitiveBddFunctional_iff]; intro m g₀ g hg₀ hg hle
    cases m with
    | zero =>
      have hg₀_bot : ∀ x, g₀ x = ⊥ := fun x ↦ le_bot_iff.mp (by simpa using hle x)
      have hbot : (fun n : ℕ ↦ w n * ENNReal.log (F n g₀)) = fun _ ↦ (⊥ : EReal) :=
        funext fun n ↦ by
          rw [hF_bot n hg₀_bot, ENNReal.log_zero]
          exact EReal.mul_bot_of_pos (inv_natCast_ereal_pos n)
      dsimp only [ψ]
      rw [hbot, limsup_const, sub_eq_add_neg, ← EReal.coe_neg, EReal.bot_add]
      exact bot_le
    | succ k =>
      have hplt := TauCeti.Probability.limsup_mul_log_finset_sum_of_nonempty
        tendsto_inv_succ_nnreal Finset.univ_nonempty (fun i n ↦ F n (g i))
      have hlim_le : limsup (fun n ↦ w n * ENNReal.log (F n g₀)) atTop ≤
          Finset.univ.sup (fun i : Fin (k + 1) ↦ limsup (fun n ↦ w n * ENNReal.log (F n (g i)))
            atTop) :=
        (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
          (ENNReal.log_monotone (hF_wm n k g₀ g hg₀ hg hle))
          (inv_natCast_ereal_nonneg n))).trans_eq
          (by simpa only [w, NNReal.coe_inv, NNReal.coe_natCast] using hplt)
      rcases Finset.exists_max_image Finset.univ (fun i : Fin (k + 1) ↦
        limsup (fun n ↦ w n * ENNReal.log (F n (g i))) atTop) Finset.univ_nonempty with ⟨im, _, him⟩
      exact (add_le_add_left (hlim_le.trans (Finset.sup_le fun i _ ↦ him i (Finset.mem_univ i)))
        _).trans (le_iSup (fun j ↦ ψ (g j)) im)

private noncomputable def expIndicator (K : Set E) (n : ℕ) (f : E → EReal) (x : E) : EReal := by
  classical exact if x ∈ K then (EReal.exp (((n + 1 : ℕ) : EReal) * f x) : EReal) else 0

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma expIndicator_of_mem {K : Set E} (n : ℕ) (f : E → EReal) {x : E} (hx : x ∈ K) :
    expIndicator K n f x = (EReal.exp (((n + 1 : ℕ) : EReal) * f x) : EReal) := by
  classical simp [expIndicator, hx]

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma expIndicator_of_notMem {K : Set E} (n : ℕ) (f : E → EReal) {x : E} (hx : x ∉ K) :
    expIndicator K n f x = 0 := by
  classical simp [expIndicator, hx]

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma expIndicator_nonneg (K : Set E) (n : ℕ) (f : E → EReal) (x : E) :
    0 ≤ expIndicator K n f x := by
  by_cases hx : x ∈ K
  · rw [expIndicator_of_mem n f hx]; exact EReal.coe_ennreal_nonneg _
  · rw [expIndicator_of_notMem n f hx]

omit [TopologicalSpace E] [Preorder E] [OpensMeasurableSpace E] in
private lemma isBorelBddAbove_expIndicator {K : Set E} (hKm : MeasurableSet K) (n : ℕ)
    {f : E → EReal} (hf : Measurable f) {M : ℝ} (hM : ∀ x ∈ K, f x ≤ (M : EReal)) :
    IsBorelBddAbove (expIndicator K n f) := by
  let α : ℝ := Real.exp (((n + 1 : ℕ) : ℝ) * M)
  have hm : Measurable (expIndicator K n f) :=
    (show expIndicator K n f = K.indicator
      (fun x ↦ (EReal.exp (((n + 1 : ℕ) : EReal) * f x) : EReal)) from funext fun x ↦ by
      by_cases hx : x ∈ K <;> simp [expIndicator_of_mem, expIndicator_of_notMem, hx]) ▸
    (continuous_coe_ennreal_ereal.measurable.comp
      (EReal.measurable_exp.comp (hf.const_mul _))).indicator hKm
  have hbdd : ∀ x, expIndicator K n f x ≤ (max α 0 : EReal) := fun x ↦ by
    by_cases hx : x ∈ K
    · rw [expIndicator_of_mem n f hx]
      have hexp := EReal.exp_monotone (show ((n + 1 : ℕ) : EReal) * f x ≤
          ((((n + 1 : ℕ) : ℝ) * M : ℝ) : EReal) by
        rw [← natCast_succ_mul_coe]; exact mul_le_mul_of_nonneg_left (hM x hx) (by positivity))
      rw [EReal.exp_coe] at hexp
      exact ((EReal.coe_ennreal_le_coe_ennreal_iff.mpr hexp).trans_eq (by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_nonneg _)])).trans
        (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    · rw [expIndicator_of_notMem n f hx]; exact EReal.coe_nonneg.mpr (le_max_right α 0)
  exact isBorelBddAbove_iff.mpr
    ⟨hm, fun x ↦ ne_of_lt ((hbdd x).trans_lt (EReal.coe_lt_top _)), max α 0, hbdd⟩

omit [TopologicalSpace E] [Preorder E] [OpensMeasurableSpace E] in
private lemma isBorelBddAbove_finset_sum {ι : Type*} (s : Finset ι) (h : ι → E → EReal)
    (hh : ∀ i ∈ s, IsBorelBddAbove (h i)) : IsBorelBddAbove (fun x ↦ ∑ i ∈ s, h i x) := by
  classical induction s using Finset.induction with
  | empty => simpa using isBorelBddAbove_const 0
  | insert a s has ih =>
    simpa only [Finset.sum_insert has] using isBorelBddAbove_add
      (hh a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi))

omit [TopologicalSpace E] [Preorder E] [OpensMeasurableSpace E] in
private lemma IsSublinearExpectationOnBorel.finset_sum_le {ι : Type*}
    {ℰ : (E → EReal) → EReal} (hℰ : IsSublinearExpectationOnBorel ℰ)
    (s : Finset ι) (h : ι → E → EReal) (hh : ∀ i ∈ s, IsBorelBddAbove (h i)) :
    ℰ (fun x ↦ ∑ i ∈ s, h i x) ≤ ∑ i ∈ s, ℰ (h i) := by
  classical induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact hℰ.apply_zero.le
  | insert a s has ih =>
    have hs : ∀ i ∈ s, IsBorelBddAbove (h i) := fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a s, h i x) = fun x ↦ h a x + ∑ i ∈ s, h i x from
      funext fun x ↦ Finset.sum_insert has, Finset.sum_insert has]
    exact (hℰ.add_le (hh a (Finset.mem_insert_self a s)) (isBorelBddAbove_finset_sum s h hs)).trans
      (add_le_add_right (ih hs) _)

private lemma maxitiveIntegral_eq_limsup_expIndicator
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {K : Set E} (hKm : MeasurableSet K) (J : Concentration E)
    (r : ℝ) (hr : asympLogRate (fun n ↦ sublinearCapacity (ℰ n)) K = (r : EReal))
    (hJ : ∀ ⦃A : Set E⦄, IsOpenOrClosedUpper A →
      asympLogRate (fun n ↦ sublinearCapacity (ℰ n)) (A ∩ K) - (r : EReal) = J A)
    {g : E → EReal} (hgL : IsIncLscBddAbove g) (hgU : IsIncUscBddAbove g) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (ℰ n (expIndicator K n g)).toENNReal) atTop - (r : EReal) =
      maxitiveIntegral J g := by
  have hbdd : ∀ {g' : E → EReal}, IsIncLscOrUscBddAbove g' → ∀ n : ℕ,
      IsBorelBddAbove (expIndicator K n g') := fun {g'} hg' n ↦
    let ⟨M, hM⟩ := hg'.bddAbove_real
    isBorelBddAbove_expIndicator hKm n (isIncLscOrUscBddAbove_measurable hg') fun x _ ↦ hM x
  refine maxitiveIntegral_eq_limsup_log_of_axioms J
    (fun n g' ↦ (ℰ n (expIndicator K n g')).toENNReal)
    (fun n g₁ g₂ hg₁ hg₂ hle ↦ EReal.toENNReal_le_toENNReal ((hℰ n).mono (hbdd hg₁ n)
      (hbdd hg₂ n) fun x ↦ by
        by_cases hx : x ∈ K
        · rw [expIndicator_of_mem n _ hx, expIndicator_of_mem n _ hx]
          exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (exp_natMul_mono (hle x))
        · rw [expIndicator_of_notMem n _ hx, expIndicator_of_notMem n _ hx]))
    (fun n g' hg' c ↦ by
      let α : ℝ := Real.exp (((n + 1 : ℕ) : ℝ) * c); have hα : 0 < α := Real.exp_pos _
      rw [show expIndicator K n (fun x ↦ g' x + (c : EReal)) =
          fun x ↦ (α : EReal) * expIndicator K n g' x from funext fun x ↦ by
        by_cases hx : x ∈ K
        · rw [expIndicator_of_mem n _ hx, expIndicator_of_mem n _ hx, ereal_exp_natMul_add_const,
            EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hα.le]
        · simp [expIndicator_of_notMem n _ hx],
        (hℰ n).map_smul_nonneg (hbdd hg' n) hα.le, EReal.toENNReal_mul (EReal.coe_nonneg.mpr hα.le),
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe])
    (fun n g₀ hg₀ ↦ by
      rw [show expIndicator K n g₀ = fun _ ↦ 0 from funext fun x ↦ by
        by_cases hx : x ∈ K
        · rw [expIndicator_of_mem n _ hx, hg₀ x, natCast_succ_mul_bot, EReal.exp_bot,
            EReal.coe_ennreal_zero]
        · rw [expIndicator_of_notMem n _ hx], (hℰ n).apply_zero, EReal.toENNReal_zero])
    (fun n k g₀ gs hg₀ hgs hle ↦ by
      have hh : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
          IsBorelBddAbove (expIndicator K n (gs i)) :=
        fun i _ ↦ hbdd (isIncLscOrUscBddAbove_iff.mpr (Or.inl (hgs i))) n
      have hpt : expIndicator K n g₀ ≤ fun x ↦ ∑ i : Fin (k + 1), expIndicator K n (gs i) x :=
        fun x ↦ by
        by_cases hx : x ∈ K
        · obtain ⟨i₀, hi₀⟩ := exists_fin_le_of_le_iSup hle x
          have hexp : expIndicator K n g₀ x ≤ expIndicator K n (gs i₀) x := by
            rw [expIndicator_of_mem n _ hx, expIndicator_of_mem n _ hx]
            exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (exp_natMul_mono hi₀)
          exact hexp.trans (Finset.single_le_sum (f := fun i ↦ expIndicator K n (gs i) x)
            (fun i _ ↦ expIndicator_nonneg K n (gs i) x) (Finset.mem_univ i₀))
        · rw [expIndicator_of_notMem n _ hx]
          exact Finset.sum_nonneg fun i _ ↦ expIndicator_nonneg K n (gs i) x
      have hE_le := ((hℰ n).mono (hbdd (isIncLscOrUscBddAbove_iff.mpr (Or.inr hg₀)) n)
        (isBorelBddAbove_finset_sum Finset.univ _ hh) hpt).trans
        ((hℰ n).finset_sum_le Finset.univ (fun i ↦ expIndicator K n (gs i)) hh)
      have hnn : ∀ i : Fin (k + 1), 0 ≤ ℰ n (expIndicator K n (gs i)) := fun i ↦
        (hℰ n).apply_zero.symm.trans_le ((hℰ n).mono (isBorelBddAbove_const 0)
          (hh i (Finset.mem_univ i)) fun x ↦ expIndicator_nonneg K n (gs i) x)
      have hsum_nn : ∀ s : Finset (Fin (k + 1)),
          (∑ i ∈ s, ℰ n (expIndicator K n (gs i))).toENNReal =
            ∑ i ∈ s, (ℰ n (expIndicator K n (gs i))).toENNReal := fun s ↦ by
        classical induction s using Finset.induction with
        | empty => simp
        | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has,
            EReal.toENNReal_add (hnn a) (Finset.sum_nonneg fun i _ ↦ hnn i), ih]
      exact (EReal.toENNReal_le_toENNReal hE_le).trans_eq (hsum_nn Finset.univ))
    r (by rw [← hr, asympLogRate_def]; congr 2; ext n; congr 2; rw [sublinearCapacity_eq]
          congr 2; ext x; by_cases hx : x ∈ K <;> simp [expIndicator_of_mem,
            expIndicator_of_notMem, borelInd_of_mem, borelInd_of_notMem, hx])
    (fun A hA ↦ by
      rw [← hJ hA, asympLogRate_def]; congr 3; ext n; congr 2; rw [sublinearCapacity_eq]
      congr 2; ext x; by_cases hxK : x ∈ K <;> by_cases hxA : x ∈ A
      · simp [expIndicator_of_mem, borelInd_of_mem, hxK, hxA]
      · rw [expIndicator_of_mem n _ hxK,
          borelInd_of_notMem (show x ∉ A ∩ K from fun h ↦ hxA h.1),
          negInfIndicator_of_notMem hxA, natCast_succ_mul_bot, EReal.exp_bot,
          EReal.coe_ennreal_zero]
      · simp [expIndicator_of_notMem, borelInd_of_notMem, hxK]
      · simp [expIndicator_of_notMem, borelInd_of_notMem, hxK])
    hgL hgU

/-- First identity of Proposition 7.2: on $\overline{L}^\uparrow \cap \overline{U}^\uparrow$, the
maxitive integral $\phi_J(f)$ equals the asymptotic logarithmic moment functional
$\limsup_{n \to \infty} \frac{1}{n} \log \mathcal{E}_n(\exp(nf))$. -/
theorem maxitiveIntegral_asympCapacityConcentration_eq_limsup_exp
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {f : E → EReal} (hfL : IsIncLscBddAbove f) (hfU : IsIncUscBddAbove f) :
    maxitiveIntegral (asympCapacityConcentration ℰ hℰ) f =
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ℰ n (fun x ↦ EReal.exp (((n + 1 : ℕ) : EReal) * f x))).toENNReal)
        atTop := by
  have huniv : asympLogRate (fun n ↦ sublinearCapacity (ℰ n)) Set.univ = ((0 : ℝ) : EReal) := by
    rw [← asympCapacityConcentration_apply ℰ hℰ]; exact (asympCapacityConcentration ℰ hℰ).apply_univ
  have h := maxitiveIntegral_eq_limsup_expIndicator ℰ hℰ MeasurableSet.univ
    (asympCapacityConcentration ℰ hℰ) 0 huniv
    (fun A _ ↦ by rw [inter_univ, asympCapacityConcentration_apply, EReal.coe_zero, sub_zero])
    hfL hfU
  simpa only [show ∀ n, expIndicator Set.univ n f = fun x ↦
    (EReal.exp (((n + 1 : ℕ) : EReal) * f x) : EReal) from fun n ↦
    funext fun x ↦ expIndicator_of_mem n f (mem_univ x), EReal.coe_zero, sub_zero] using h.symm

omit [TopologicalSpace E] [Preorder E] [OpensMeasurableSpace E] in
private lemma measurableSet_superlevel_exp (n : ℕ) {f : E → EReal} (hf : Measurable f) (t : ℝ) :
    MeasurableSet {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * f x)} :=
  (continuous_coe_ennreal_ereal.measurable.comp
    (EReal.measurable_exp.comp (hf.const_mul _))) measurableSet_Ioi

omit [TopologicalSpace E] [Preorder E] [OpensMeasurableSpace E] in
private lemma measurable_sublinearCapacity_superlevel (ℰ : (E → EReal) → EReal)
    (hℰ : IsSublinearExpectationOnBorel ℰ) (n : ℕ) {f : E → EReal} (hf : Measurable f) :
    Measurable (fun t : ℝ ↦ sublinearCapacity ℰ
      {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * f x)}) :=
  Antitone.measurable fun _ _ ht₁₂ ↦ sublinearCapacity_mono ℰ hℰ
    (measurableSet_superlevel_exp n hf _) (measurableSet_superlevel_exp n hf _)
    fun _ hx ↦ lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht₁₂) hx

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma setLIntegral_Ioi_comp_inv_mul {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {α : ℝ} (hα : 0 < α) :
    ∫⁻ t in Set.Ioi (0 : ℝ), g (α⁻¹ * t) =
      ENNReal.ofReal α * ∫⁻ u in Set.Ioi (0 : ℝ), g u := by
  let h : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator g
  have hind : (fun t : ℝ ↦ h (α⁻¹ * t)) = (Set.Ioi (0 : ℝ)).indicator (fun t ↦ g (α⁻¹ * t)) :=
    funext fun t ↦ by
      have hmem : α⁻¹ * t ∈ Set.Ioi (0 : ℝ) ↔ t ∈ Set.Ioi (0 : ℝ) :=
        mul_pos_iff_of_pos_left (inv_pos.mpr hα)
      by_cases ht : t ∈ Set.Ioi (0 : ℝ) <;> simp [h, ht, hmem]
  calc ∫⁻ t in Set.Ioi (0 : ℝ), g (α⁻¹ * t)
      = ∫⁻ t, h (α⁻¹ * t) := by rw [← lintegral_indicator measurableSet_Ioi, ← hind]
    _ = ∫⁻ u, h u ∂(Measure.map (fun t : ℝ ↦ α⁻¹ * t) volume) :=
        (lintegral_map (hg.indicator measurableSet_Ioi) (measurable_const_mul α⁻¹)).symm
    _ = ENNReal.ofReal α * ∫⁻ u in Set.Ioi (0 : ℝ), g u := by
        rw [Real.map_volume_mul_left (inv_ne_zero hα.ne'), lintegral_smul_measure,
          inv_inv, abs_of_pos hα, lintegral_indicator measurableSet_Ioi]; rfl

omit [TopologicalSpace E] [Preorder E] [OpensMeasurableSpace E] in
private lemma choquet_exp_negInfIndicator (ℰ : (E → EReal) → EReal)
    (hℰ : IsSublinearExpectationOnBorel ℰ) (n : ℕ) (A : Set E) :
    (∫⁻ t in Set.Ioi (0 : ℝ), sublinearCapacity ℰ
      {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * negInfIndicator A x)}) =
      sublinearCapacity ℰ A := by
  have hset : ∀ t ∈ Set.Ioi (0 : ℝ), sublinearCapacity ℰ
      {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * negInfIndicator A x)} =
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ sublinearCapacity ℰ A) t := fun t (ht : 0 < t) ↦ by
    have hs : {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * negInfIndicator A x)} =
        if t < 1 then A else ∅ := Set.ext fun x ↦ by
      simp only [mem_ofPred_eq]; by_cases hx : x ∈ A
      · rw [negInfIndicator_of_mem hx, mul_zero, EReal.exp_zero, EReal.coe_ennreal_one,
          ← EReal.coe_one, EReal.coe_lt_coe_iff]
        by_cases ht1 : t < 1 <;> simp [ht1, hx]
      · rw [negInfIndicator_of_notMem hx, natCast_succ_mul_bot, EReal.exp_bot,
          EReal.coe_ennreal_zero, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        split_ifs <;> simp [ht.le, hx]
    rw [hs]; split_ifs with ht1
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) 1 from ⟨ht, ht1⟩)]
    · rw [sublinearCapacity_empty ℰ hℰ,
        Set.indicator_of_notMem (fun (h : t ∈ Set.Ioo 0 1) ↦ ht1 h.2)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hset, lintegral_indicator measurableSet_Ioo,
    setLIntegral_const, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo]; simp

omit [TopologicalSpace E] [Preorder E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma lt_ofReal_mul_exp_iff {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (z : ℝ≥0∞) :
    (t : EReal) < ((ENNReal.ofReal α * z : ℝ≥0∞) : EReal) ↔
      ((α⁻¹ * t : ℝ) : EReal) < (z : EReal) := by
  have ht' : (t : EReal) = ((ENNReal.ofReal t : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left ht.le]
  have hat' : ((α⁻¹ * t : ℝ) : EReal) = ((ENNReal.ofReal (α⁻¹ * t) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (inv_nonneg.mpr hα.le) ht.le)]
  rw [ht', hat', EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_lt_coe_ennreal_iff,
    ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), ENNReal.ofReal_inv_of_pos hα,
    ← ENNReal.div_eq_inv_mul, ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hα).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]

/-- Second identity of Proposition 7.2: on $\overline{L}^\uparrow \cap \overline{U}^\uparrow$, the
maxitive integral $\phi_J(f)$ equals the Choquet integral representation
$\limsup_{n \to \infty} \frac{1}{n} \log \int_0^\infty \mu_n(\exp(nf) > x)\,dx$. -/
theorem maxitiveIntegral_asympCapacityConcentration_eq_limsup_choquet
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {f : E → EReal} (hfL : IsIncLscBddAbove f) (hfU : IsIncUscBddAbove f) :
    maxitiveIntegral (asympCapacityConcentration ℰ hℰ) f =
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ t in Set.Ioi (0 : ℝ), sublinearCapacity (ℰ n)
          {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * f x)})) atTop := by
  let F : ℕ → (E → EReal) → ℝ≥0∞ := fun n g ↦ ∫⁻ t in Set.Ioi (0 : ℝ),
    sublinearCapacity (ℰ n) {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * g x)}
  have hr0 : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (F n (fun _ ↦ 0))) atTop = ((0 : ℝ) : EReal) := by
    have h0_eq : ∀ n : ℕ, F n (fun _ ↦ 0) = 1 := fun n ↦ by
      rw [show (fun _ : E ↦ (0 : EReal)) = negInfIndicator (Set.univ : Set E) from by ext; simp]
      dsimp [F]; rw [choquet_exp_negInfIndicator _ (hℰ _), sublinearCapacity_univ _ (hℰ _)]
    simp [h0_eq, ENNReal.log_one, limsup_const]
  have h := maxitiveIntegral_eq_limsup_log_of_axioms (asympCapacityConcentration ℰ hℰ) F
    (fun n g₁ g₂ hg₁ hg₂ hle ↦ setLIntegral_mono' measurableSet_Ioi fun t _ ↦
      sublinearCapacity_mono (ℰ n) (hℰ n)
        (measurableSet_superlevel_exp n (isIncLscOrUscBddAbove_measurable hg₁) t)
        (measurableSet_superlevel_exp n (isIncLscOrUscBddAbove_measurable hg₂) t)
        fun x hx ↦ lt_of_lt_of_le hx (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (exp_natMul_mono (hle x))))
    (fun n g hg c ↦ by
      let α : ℝ := Real.exp (((n + 1 : ℕ) : ℝ) * c); have hα : 0 < α := Real.exp_pos _
      have hset : ∀ t ∈ Set.Ioi (0 : ℝ),
          {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * (g x + (c : EReal)))} =
            {x : E | ((α⁻¹ * t : ℝ) : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * g x)} :=
        fun t (ht : 0 < t) ↦ Set.ext fun x ↦ by
          simp only [mem_ofPred_eq, ereal_exp_natMul_add_const]; exact lt_ofReal_mul_exp_iff ht hα _
      dsimp only [F]
      rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ congrArg _ (hset t ht)),
        setLIntegral_Ioi_comp_inv_mul (measurable_sublinearCapacity_superlevel (ℰ n) (hℰ n) n
          (isIncLscOrUscBddAbove_measurable hg)) hα])
    (fun n g₀ hg₀ ↦ by
      dsimp only [F]
      rw [setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [show {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * g₀ x)} = ∅ from
          Set.ext fun x ↦ by
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, hg₀ x,
              natCast_succ_mul_bot, EReal.exp_bot, EReal.coe_ennreal_zero]
            exact EReal.coe_nonneg.mpr ht.le, sublinearCapacity_empty (ℰ n) (hℰ n)]]; simp)
    (fun n k g₀ g hg₀ hg hle ↦ by
      have hmi : ∀ (t : ℝ) (i : Fin (k + 1)), MeasurableSet
          {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * g i x)} := fun t i ↦
        measurableSet_superlevel_exp n (isIncLscOrUscBddAbove_measurable
          (isIncLscOrUscBddAbove_iff.mpr (Or.inl (hg i)))) t
      refine (setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_).trans_eq
        (lintegral_finsetSum Finset.univ fun i _ ↦ measurable_sublinearCapacity_superlevel
          (ℰ n) (hℰ n) n (isIncLscOrUscBddAbove_measurable
            (isIncLscOrUscBddAbove_iff.mpr (Or.inl (hg i)))))
      have hsub : {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * g₀ x)} ⊆
          ⋃ i : Fin (k + 1),
            {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * g i x)} := fun x hx ↦ by
        obtain ⟨i₀, hi₀⟩ := exists_fin_le_of_le_iSup hle x
        exact mem_iUnion.mpr ⟨i₀, lt_of_lt_of_le hx (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (exp_natMul_mono hi₀))⟩
      exact (sublinearCapacity_mono (ℰ n) (hℰ n) (measurableSet_superlevel_exp n
        (isIncLscOrUscBddAbove_measurable (isIncLscOrUscBddAbove_iff.mpr (Or.inr hg₀))) t)
        (MeasurableSet.iUnion (hmi t)) hsub).trans ((by simp : (⋃ i ∈ (Finset.univ : Finset
          (Fin (k + 1))), {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * g i x)}) =
          ⋃ i, {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * g i x)}) ▸
        sublinearCapacity_finset_biUnion_le (ℰ n) (hℰ n) Finset.univ
          (fun i ↦ {x : E | (t : EReal) < EReal.exp (((n + 1 : ℕ) : EReal) * g i x)})
          fun i _ ↦ hmi t i))
    0 hr0 (fun A _ ↦ by simp only [F, asympCapacityConcentration_apply, asympLogRate_def,
      choquet_exp_negInfIndicator _ (hℰ _), EReal.coe_zero, sub_zero]) hfL hfU
  simpa only [F, EReal.coe_zero, sub_zero] using h.symm

end Proposition72

section TrivialPreorderHelpers

@[instance_reducible]
private def trivialPreorderOf (α : Type*) : Preorder α where
  le := (· = ·)
  lt a b := a = b ∧ ¬ b = a
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  lt_iff_le_not_ge _ _ := Iff.rfl

variable {E : Type*} [TopologicalSpace E]

private lemma exists_bddAbove_on_compact_of_usc {K : Set E} (hK : IsCompact K)
    {f : E → EReal} (hfU : UpperSemicontinuous f) (hf_nt : ∀ x, f x ≠ ⊤) :
    ∃ M : ℝ, ∀ x ∈ K, f x ≤ (M : EReal) := by
  have hcov : K ⊆ ⋃ n : ℕ, f ⁻¹' Set.Iio ((n : ℝ) : EReal) := fun x _ ↦ by
    cases hfx : f x with
    | top => exact absurd hfx (hf_nt x)
    | bot => exact mem_iUnion.mpr ⟨0, by simp [mem_preimage, hfx]⟩
    | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_gt r
      exact mem_iUnion.mpr ⟨n, by
        simp only [mem_preimage, mem_Iio, hfx]
        exact EReal.coe_lt_coe_iff.mpr hn⟩
  rcases hK.elim_finite_subcover (fun n : ℕ ↦ f ⁻¹' Set.Iio ((n : ℝ) : EReal))
    (fun n ↦ hfU.isOpen_preimage ((n : ℝ) : EReal)) hcov with ⟨s, hs⟩
  refine ⟨((s.sup id : ℕ) : ℝ), fun x hxK ↦ ?_⟩
  rcases mem_iUnion₂.mp (hs hxK) with ⟨n, hns, hfxn⟩
  exact hfxn.le.trans (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr (Finset.le_sup (f := id) hns)))

private lemma trivialPreorder_hasBasisUpperLower :
    @HasBasisUpperLower E _ (trivialPreorderOf E) {S : Set E | IsOpen S} :=
  let p : Preorder E := trivialPreorderOf E
  ⟨TopologicalSpace.isTopologicalBasis_opens,
    fun _ _ hxy Ux hUx hx ↦ ⟨Ux, hUx, hxy ▸ hx, @subset_upperClosure E p Ux⟩,
    fun _ _ hxy Uy hUy hy ↦ ⟨Uy, hUy, hxy ▸ hy, @subset_lowerClosure E p Uy⟩⟩

omit [TopologicalSpace E] in
private lemma trivialPreorder_upperClosure_eq (V : Set E) :
    (@upperClosure E (trivialPreorderOf E) V : Set E) = V := by
  ext y
  simp only [SetLike.mem_coe, @mem_upperClosure E (trivialPreorderOf E)]
  exact ⟨fun ⟨a, ha, hay⟩ ↦ (show a = y from hay) ▸ ha, fun hy ↦ ⟨y, hy, rfl⟩⟩

private lemma lt_coe_ennreal_of_sub_inf_inv_aux (a : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    (((a : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal)) < (a : EReal) := by
  cases a with
  | top =>
    rw [EReal.coe_ennreal_top]
    exact lt_of_le_of_lt inf_le_right (EReal.coe_lt_top _)
  | coe r =>
    rw [EReal.coe_nnreal_eq_coe_real]
    refine lt_of_le_of_lt inf_le_left ?_
    rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith

private lemma le_of_forall_sub_inf_inv_le_aux {a : ℝ≥0∞} {z : EReal}
    (h : ∀ ε : ℝ, 0 < ε → (((a : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal)) ≤ z) :
    (a : EReal) ≤ z := by
  cases a with
  | top =>
    rw [EReal.coe_ennreal_top]
    cases hz : z with
    | top => exact le_rfl
    | bot =>
      have h1 := h 1 zero_lt_one
      rw [EReal.coe_ennreal_top, hz, EReal.top_sub_coe, top_inf_eq] at h1
      exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
    | coe s =>
      set ε := (max (|s| + 1) 1)⁻¹
      have hε : 0 < ε := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      have h1 := h ε hε
      rw [EReal.coe_ennreal_top, hz, EReal.top_sub_coe, top_inf_eq, EReal.coe_le_coe_iff] at h1
      have hinv : ε⁻¹ = max (|s| + 1) 1 := inv_inv _
      have hs : s ≤ |s| := le_abs_self s
      have hm : |s| + 1 ≤ max (|s| + 1) 1 := le_max_left _ _
      linarith
  | coe r =>
    rw [EReal.coe_nnreal_eq_coe_real]
    set x : ℝ := (r : ℝ)
    refine ereal_le_of_forall_pos_add_le fun ε hε ↦ ?_
    set δ := min ε ((|x| + 1)⁻¹)
    have hδ : 0 < δ := lt_min hε (inv_pos.mpr (by positivity))
    have hδ1 : x - δ ≤ δ⁻¹ := by
      have h1 : |x| + 1 ≤ δ⁻¹ := (le_inv_comm₀ hδ (by positivity)).mp (min_le_right _ _)
      have h2 : x ≤ |x| := le_abs_self x
      linarith
    have hle : (((x : EReal) - (δ : EReal)) ⊓ ((δ⁻¹ : ℝ) : EReal)) = ((x - δ : ℝ) : EReal) := by
      rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, ← sub_eq_add_neg, min_eq_left]
      exact EReal.coe_le_coe_iff.mpr hδ1
    have h2 := h δ hδ
    rw [EReal.coe_nnreal_eq_coe_real, hle] at h2
    have h3 : (x : EReal) ≤ ((x - δ : ℝ) : EReal) + (ε : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [min_le_left ε ((|x| + 1)⁻¹)]
    exact h3.trans (add_le_add h2 le_rfl)

variable [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma isOpenOrClosedUpper_trivial_measurableSet {A : Set E}
    (hA : @IsOpenOrClosedUpper E _ (trivialPreorderOf E) A) : MeasurableSet A :=
  ((@isOpenOrClosedUpper_iff E _ (trivialPreorderOf E) A).mp hA).elim
    (fun hO ↦ ((@isOpenUpper_iff E _ (trivialPreorderOf E) A).mp hO).1.measurableSet)
    (fun hC ↦ ((@isClosedUpper_iff E _ (trivialPreorderOf E) A).mp hC).1.measurableSet)

private lemma upperSemicontinuous_measurableSet_gt {f : E → EReal}
    (hfU : UpperSemicontinuous f) (c : ℝ) :
    MeasurableSet {x : E | (c : EReal) < f x} := by
  have heq : {x : E | (c : EReal) < f x} =
      ⋃ n : ℕ, {x : E | ((c + (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℝ) : EReal) ≤ f x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    cases hfx : f x with
    | bot =>
      simp only [not_lt_bot, le_bot_iff, EReal.coe_ne_bot, exists_false]
    | top =>
      refine ⟨fun _ ↦ ⟨0, le_top⟩, fun _ ↦ EReal.coe_lt_top c⟩
    | coe r =>
      simp only [EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]
      constructor
      · intro hcr
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hcr)
        refine ⟨n, ?_⟩
        rw [one_div] at hn
        by_contra! hlt
        push_cast at hlt
        linarith
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) := by positivity
        linarith
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (hfU.isClosed_preimage _).measurableSet

private lemma measurableSet_indicator_ge {K : Set E} (hKm : MeasurableSet K) {f : E → EReal}
    (hfU : UpperSemicontinuous f) (c : ℝ) :
    MeasurableSet {x : E | (c : EReal) ≤ by classical exact if x ∈ K then f x else ⊥} := by
  have hset : {x : E | (c : EReal) ≤ by classical exact if x ∈ K then f x else ⊥} =
      K ∩ {x : E | (c : EReal) ≤ f x} := by
    classical ext x; by_cases hx : x ∈ K <;> simp [hx]
  rw [hset]
  exact hKm.inter (hfU.isClosed_preimage (c : EReal)).measurableSet

private lemma measurableSet_indicator_gt {K : Set E} (hKm : MeasurableSet K) {f : E → EReal}
    (hfU : UpperSemicontinuous f) (c : ℝ) :
    MeasurableSet {x : E | (c : EReal) < by classical exact if x ∈ K then f x else ⊥} := by
  have hset : {x : E | (c : EReal) < by classical exact if x ∈ K then f x else ⊥} =
      K ∩ {x : E | (c : EReal) < f x} := by
    classical ext x; by_cases hx : x ∈ K <;> simp [hx]
  rw [hset]
  exact hKm.inter (upperSemicontinuous_measurableSet_gt hfU c)

private lemma asympCapacity_trivial_mono
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    @asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ A ≤
      @asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ B := by
  simp only [@asympCapacityConcentration_apply E _ (trivialPreorderOf E) _ _ ℰ hℰ,
    asympLogRate_def]
  exact limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (sublinearCapacity_mono (ℰ n) (hℰ n) hA hB hAB))
    (inv_natCast_ereal_nonneg n))

private lemma maxitiveIntegral_trivial_indicator_eq_iSup_ge
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {K : Set E} (hKm : MeasurableSet K) {f : E → EReal} (hfU : UpperSemicontinuous f) :
    (let p : Preorder E := trivialPreorderOf E
     let J₀ : Concentration E := @asympCapacityConcentration E _ p _ _ ℰ hℰ
     let fK : E → EReal := fun x ↦ by classical exact if x ∈ K then f x else ⊥
     @maxitiveIntegral E _ p J₀ fK = ⨆ c : ℝ, (c : EReal) + J₀ {x : E | (c : EReal) ≤ fK x}) := by
  dsimp only
  let p : Preorder E := trivialPreorderOf E
  let J₀ : Concentration E := @asympCapacityConcentration E _ p _ _ ℰ hℰ
  let fK : E → EReal := fun x ↦ by classical exact if x ∈ K then f x else ⊥
  by_cases hL0 : @IsIncLsc E _ p fK
  · rw [@maxitiveIntegral_of_isIncLsc E _ p J₀ fK hL0]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun c ↦ le_iSup_of_le c (add_le_add_right
        (asympCapacity_trivial_mono ℰ hℰ (measurableSet_indicator_gt hKm hfU c)
          (measurableSet_indicator_ge hKm hfU c) fun _ hx ↦
            le_of_lt (show (c : EReal) < fK _ from hx)) _)
    · refine iSup_le fun c ↦ ereal_le_of_forall_pos_add_le fun ε hε ↦ ?_
      have hsub : {x : E | (c : EReal) ≤ fK x} ⊆ {x : E | ((c - ε : ℝ) : EReal) < fK x} :=
        fun x hx ↦ lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hx
      have hJ_le := asympCapacity_trivial_mono ℰ hℰ (measurableSet_indicator_ge hKm hfU c)
        (measurableSet_indicator_gt hKm hfU (c - ε)) hsub
      calc (c : EReal) + J₀ {x : E | (c : EReal) ≤ fK x}
          ≤ (((c - ε : ℝ) : EReal) + (ε : EReal)) +
              J₀ {x : E | ((c - ε : ℝ) : EReal) < fK x} := by
            rw [← EReal.coe_add, sub_add_cancel]
            exact add_le_add_right hJ_le _
        _ = (((c - ε : ℝ) : EReal) + J₀ {x : E | ((c - ε : ℝ) : EReal) < fK x}) +
              (ε : EReal) := add_right_comm _ _ _
        _ ≤ (⨆ d : ℝ, (d : EReal) + J₀ {x : E | (d : EReal) < fK x}) + (ε : EReal) :=
            add_le_add_left (le_iSup (fun d : ℝ ↦ (d : EReal) +
              J₀ {x : E | (d : EReal) < fK x}) (c - ε)) _
  · exact @maxitiveIntegral_of_not_isIncLsc E _ p J₀ fK hL0

private lemma limsup_exp_indicator_compact_eq_aux
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {K : Set E} (hK : IsCompact K) (hKm : MeasurableSet K) {f : E → EReal}
    (hf_lsc : LowerSemicontinuous f) (hf_usc : UpperSemicontinuous f) (hf_nt : ∀ x, f x ≠ ⊤) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (ℰ n (expIndicator K n f)).toENNReal) atTop =
      @maxitiveIntegral E _ (trivialPreorderOf E)
        (@asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ)
        (fun x ↦ by classical exact if x ∈ K then f x else ⊥) := by
  let p : Preorder E := trivialPreorderOf E
  let J₀ : Concentration E := asympCapacityConcentration ℰ hℰ
  let fK : E → EReal := fun x ↦ by classical exact if x ∈ K then f x else ⊥
  obtain ⟨M, hM⟩ := exists_bddAbove_on_compact_of_usc hK hf_usc hf_nt
  have hphi_fK : maxitiveIntegral J₀ fK = ⨆ c : ℝ, (c : EReal) + J₀ {x : E | (c : EReal) ≤ fK x} :=
    maxitiveIntegral_trivial_indicator_eq_iSup_ge ℰ hℰ hKm hf_usc
  by_cases hJK : J₀ K = ⊥
  · have hRHS : maxitiveIntegral J₀ fK = ⊥ := by
      rw [hphi_fK, iSup_eq_bot]; intro c
      have hsub : {x : E | (c : EReal) ≤ fK x} ⊆ K := fun x hx ↦ by
        by_contra hxK; have hx' : (c : EReal) ≤ fK x := hx; simp [fK, hxK] at hx'
      have hleK := asympCapacity_trivial_mono ℰ hℰ (measurableSet_indicator_ge hKm hf_usc c)
        hKm hsub
      rw [le_bot_iff.mp (hleK.trans_eq hJK), EReal.add_bot]
    have hle : ∀ n : ℕ, ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ℰ n (expIndicator K n f)).toENNReal ≤
        (M : EReal) + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sublinearCapacity (ℰ n) K) := fun n ↦ by
      let α : ℝ := Real.exp (((n + 1 : ℕ) : ℝ) * M); have hα : 0 < α := Real.exp_pos _
      have hpt : expIndicator K n f ≤ fun x ↦ (α : EReal) * borelInd K x := fun x ↦ by
        by_cases hx : x ∈ K
        · dsimp only; rw [expIndicator_of_mem n f hx, borelInd_of_mem hx, mul_one]
          have hexp := EReal.exp_monotone (show ((n + 1 : ℕ) : EReal) * f x ≤
              ((((n + 1 : ℕ) : ℝ) * M : ℝ) : EReal) by
            rw [← natCast_succ_mul_coe]; exact mul_le_mul_of_nonneg_left (hM x hx) (by positivity))
          rw [EReal.exp_coe] at hexp
          exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hexp).trans_eq
            (by rw [EReal.coe_ennreal_ofReal, max_eq_left hα.le])
        · dsimp only; rw [expIndicator_of_notMem n f hx, borelInd_of_notMem hx, mul_zero]
      have hto : (ℰ n (expIndicator K n f)).toENNReal ≤
          ENNReal.ofReal α * sublinearCapacity (ℰ n) K :=
        (EReal.toENNReal_le_toENNReal (((hℰ n).mono
          (isBorelBddAbove_expIndicator hKm n hf_lsc.measurable hM)
          (isBorelBddAbove_smul hα.le (isBorelBddAbove_borelInd hKm)) hpt).trans_eq
          ((hℰ n).map_smul_nonneg (isBorelBddAbove_borelInd hKm) hα.le))).trans_eq (by
          rw [EReal.toENNReal_mul (EReal.coe_nonneg.mpr hα.le),
            EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe, sublinearCapacity_eq])
      have hlog := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hto) (inv_natCast_ereal_nonneg n)
      have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rwa [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hα, Real.log_exp,
        EReal.left_distrib_of_nonneg_of_ne_top (inv_natCast_ereal_nonneg n) (EReal.coe_ne_top _),
        ← EReal.coe_mul, show (((n + 1 : ℕ) : ℝ)⁻¹) * (((n + 1 : ℕ) : ℝ) * M) = M by
          field_simp [hm]] at hlog
    have hlim := (limsup_le_limsup (Eventually.of_forall hle)).trans_eq (limsup_add_coe_ereal _ M)
    have hJeq : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (ℰ n) K)) atTop = ⊥ := by
      simpa [J₀, asympCapacityConcentration_apply, asympLogRate_def] using hJK
    rw [hJeq, EReal.add_bot] at hlim; rw [hRHS, le_bot_iff.mp hlim]
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, J₀ K = (r : EReal) := by
      have hJK_le : J₀ K ≤ 0 := by
        simp only [J₀, asympCapacityConcentration_apply, asympLogRate_def]
        exact (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_nonpos_of_nonneg_of_nonpos
          (inv_natCast_ereal_nonneg n) ((ENNReal.log_monotone (sublinearCapacity_le_one (ℰ n)
            (hℰ n) hKm)).trans_eq ENNReal.log_one))).trans_eq (limsup_const (0 : EReal))
      cases hval : J₀ K with
      | bot => exact absurd hval hJK
      | top => rw [hval] at hJK_le; exact absurd hJK_le (not_le.mpr (EReal.coe_lt_top 0))
      | coe r => exact ⟨r, rfl⟩
    have hJ_inter : ∀ {A B : Set E}, IsOpenOrClosedUpper A → IsOpenOrClosedUpper B →
        A ⊆ B → J₀ (A ∩ K) ≤ J₀ (B ∩ K) := fun hA hB hAB ↦
      asympCapacity_trivial_mono ℰ hℰ ((isOpenOrClosedUpper_trivial_measurableSet hA).inter hKm)
        ((isOpenOrClosedUpper_trivial_measurableSet hB).inter hKm) (inter_subset_inter_left K hAB)
    let JK : Concentration E := {
      toFun := fun A ↦ J₀ (A ∩ K) - (r : EReal)
      map_empty := by
        rw [empty_inter, J₀.apply_empty, sub_eq_add_neg, ← EReal.coe_neg, EReal.bot_add]
      map_univ := by
        rw [univ_inter, hr, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
          EReal.coe_zero]
      le_zero := fun A hA ↦ by
        have hsum := add_le_add_left
          ((hJ_inter hA isOpenOrClosedUpper_univ (subset_univ A)).trans_eq
            (by rw [univ_inter, hr])) ((-r : ℝ) : EReal)
        rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero, EReal.coe_neg,
          ← sub_eq_add_neg] at hsum
      mono := fun _ _ hA hB hAB ↦ add_le_add_left (hJ_inter hA hB hAB) _ }
    have hr' : asympLogRate (fun n ↦ sublinearCapacity (ℰ n)) K = (r : EReal) := by
      simpa only [J₀, asympCapacityConcentration_apply] using hr
    let g : E → EReal := fun x ↦ min (f x) (M : EReal)
    have hgL : IsIncLscBddAbove g := isIncLscBddAbove_iff.mpr ⟨isIncLsc_iff.mpr
      ⟨fun _ _ h ↦ h ▸ le_rfl, hf_lsc.inf lowerSemicontinuous_const,
        fun _ ↦ ne_of_lt (inf_le_right.trans_lt (EReal.coe_lt_top M))⟩, M, fun _ ↦ inf_le_right⟩
    have hgU : IsIncUscBddAbove g := isIncUscBddAbove_iff.mpr ⟨isIncUsc_iff.mpr
      ⟨fun _ _ h ↦ h ▸ le_rfl, hf_usc.inf upperSemicontinuous_const,
        fun _ ↦ ne_of_lt (inf_le_right.trans_lt (EReal.coe_lt_top M))⟩, M, fun _ ↦ inf_le_right⟩
    have hrep := maxitiveIntegral_eq_limsup_expIndicator ℰ hℰ hKm JK r hr'
      (fun A _ ↦ by simp only [JK, J₀, asympCapacityConcentration_apply]) hgL hgU
    have hexp_eq : ∀ n : ℕ, expIndicator K n g = expIndicator K n f := fun n ↦ by
      ext x; by_cases hx : x ∈ K
      · simp [expIndicator_of_mem n _ hx, g, min_eq_left (hM x hx)]
      · simp [expIndicator_of_notMem n _ hx]
    have hRHS_sub : maxitiveIntegral JK g = maxitiveIntegral J₀ fK - (r : EReal) := by
      rw [(maxitiveIntegral_eq_of_isIncLsc_and_isIncUsc JK hgL.isIncLsc hgU.isIncUsc).2, hphi_fK]
      have hset : ∀ c : ℝ, {x : E | (c : EReal) ≤ g x} ∩ K = {x : E | (c : EReal) ≤ fK x} :=
        fun c ↦ Set.ext fun x ↦ by
          by_cases hx : x ∈ K
          · simp only [g, fK, min_eq_left (hM x hx), hx, ↓reduceIte, mem_inter_iff,
              mem_ofPred_eq, and_true]
          · simp [fK, hx]
      rw [iSup_congr fun c ↦ by
        change (c : EReal) + (J₀ ({x : E | (c : EReal) ≤ g x} ∩ K) - (r : EReal)) =
          ((c : EReal) + J₀ {x : E | (c : EReal) ≤ fK x}) - (r : EReal)
        rw [hset c, sub_eq_add_neg, sub_eq_add_neg, add_assoc]]
      refine le_antisymm (iSup_le fun c ↦ add_le_add_left
        (le_iSup (fun d : ℝ ↦ (d : EReal) + J₀ {x : E | (d : EReal) ≤ fK x}) c) _) ?_
      have hsup := add_le_add_left (iSup_le fun c : ℝ ↦
        (@EReal.sub_add_cancel ((c : EReal) + J₀ {x : E | (c : EReal) ≤ fK x}) r).symm.trans_le
          (add_le_add_left (le_iSup (fun d : ℝ ↦
            ((d : EReal) + J₀ {x : E | (d : EReal) ≤ fK x}) - (r : EReal)) c) _)) ((-r : ℝ) : EReal)
      rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
        EReal.coe_neg, ← sub_eq_add_neg] at hsup
    have heq_sub := congrArg (· + (r : EReal))
      ((by simp only [hexp_eq] : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ℰ n (expIndicator K n f)).toENNReal) atTop - (r : EReal) =
        limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ℰ n (expIndicator K n g)).toENNReal) atTop - (r : EReal)).trans
        (hrep.trans hRHS_sub))
    rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at heq_sub

private lemma maxitiveIntegral_indicator_compact_le_trivial_minimalRate
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {K : Set E} (hK : IsCompact K) (hKm : MeasurableSet K) {f : E → EReal}
    (hf_usc : UpperSemicontinuous f) :
    @maxitiveIntegral E _ (trivialPreorderOf E)
      (@asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ)
      (fun x ↦ by classical exact if x ∈ K then f x else ⊥) ≤
      ⨆ x : E, f x - ((@minimalRate E _ (trivialPreorderOf E)
        (@asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ) x : ℝ≥0∞) : EReal) := by
  let p : Preorder E := trivialPreorderOf E
  let J₀ : Concentration E := asympCapacityConcentration ℰ hℰ
  let fK : E → EReal := fun x ↦ by classical exact if x ∈ K then f x else ⊥
  rw [maxitiveIntegral_trivial_indicator_eq_iSup_ge ℰ hℰ hKm hf_usc]
  refine iSup_le fun c ↦ ?_
  let A : Set E := {x : E | (c : EReal) ≤ fK x}
  have hAK : A ⊆ K := fun x hx ↦ by
    by_contra hxK; have hx' : (c : EReal) ≤ fK x := hx; simp [fK, hxK] at hx'
  have hA_eq : A = K ∩ {x : E | (c : EReal) ≤ f x} := Set.ext fun x ↦ by
    by_cases hx : x ∈ K <;> simp [A, fK, hx]
  have hA_comp : IsCompact A := hA_eq ▸ hK.inter_right (hf_usc.isClosed_preimage (c : EReal))
  have hA_meas : MeasurableSet A := measurableSet_indicator_ge hKm hf_usc c
  by_cases hAne : A.Nonempty
  · have hJA_le : J₀ A ≤ -((⨅ x ∈ A, @minimalRate E _ p J₀ x : ℝ≥0∞) : EReal) := by
      refine EReal.le_neg_of_le_neg (le_of_forall_sub_inf_inv_le_aux fun ε hε ↦ ?_)
      have hex : ∀ x : A, ∃ Vx : Set E, IsOpen Vx ∧ (x : E) ∈ Vx ∧
          ((((⨅ z ∈ A, @minimalRate E _ p J₀ z : ℝ≥0∞) : EReal) - (ε : EReal)) ⊓
            ((ε⁻¹ : ℝ) : EReal)) ≤ -J₀ Vx := by
        rintro ⟨x, hxA⟩
        have hlt := lt_coe_ennreal_of_sub_inf_inv_aux (@minimalRate E _ p J₀ x) hε
        rw [← EReal.neg_lt_neg_iff, @neg_minimalRate_eq_iInf_nhds E _ p J₀
          {S : Set E | IsOpen S} trivialPreorder_hasBasisUpperLower x] at hlt
        rcases iInf_lt_iff.mp hlt with ⟨Vx, hVx⟩
        rcases iInf_lt_iff.mp hVx with ⟨hVxO, hVx'⟩
        rcases iInf_lt_iff.mp hVx' with ⟨hxVx, hJlt⟩
        refine ⟨Vx, hVxO, hxVx, ?_⟩
        have hinf : (((⨅ z ∈ A, @minimalRate E _ p J₀ z : ℝ≥0∞) : EReal) - (ε : EReal)) ⊓
            ((ε⁻¹ : ℝ) : EReal) ≤
            (((@minimalRate E _ p J₀ x : ℝ≥0∞) : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal) :=
          inf_le_inf_right _ (add_le_add_left
            (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le_of_le x (iInf_le _ hxA))) _)
        rw [trivialPreorder_upperClosure_eq Vx] at hJlt
        exact hinf.trans (EReal.le_neg_of_le_neg (le_of_lt hJlt))
      choose V hVO hxV hJV using hex
      let W : E → Set E := fun x ↦ if hx : x ∈ A then V ⟨x, hx⟩ else ∅
      have hW_open : ∀ x ∈ A, IsOpen (W x) := fun x hx ↦ by
        simp only [W, hx, ↓reduceDIte]; exact hVO ⟨x, hx⟩
      have hcover : A ⊆ ⋃ x ∈ A, W x := fun x hx ↦
        mem_iUnion₂.mpr ⟨x, hx, by simp only [W, hx, ↓reduceDIte]; exact hxV ⟨x, hx⟩⟩
      rcases hA_comp.elim_finite_subcover_image hW_open hcover with ⟨s, hsA, hs_fin, hscover⟩
      let fset : Finset E := hs_fin.toFinset
      have hfsA : ∀ z ∈ fset, z ∈ A := fun z hz ↦ hsA (hs_fin.mem_toFinset.mp hz)
      have hfset_ne : fset.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hAne
        rcases mem_iUnion₂.mp (hscover hx₀) with ⟨z, hzs, _⟩
        exact ⟨z, hs_fin.mem_toFinset.mpr hzs⟩
      have hAB_sub : A ⊆ ⋃ z ∈ fset, W z := fun x hx ↦ by
        rcases mem_iUnion₂.mp (hscover hx) with ⟨z, hzs, hxz⟩
        exact mem_iUnion₂.mpr ⟨z, hs_fin.mem_toFinset.mpr hzs, hxz⟩
      have hW_meas : ∀ z ∈ fset, MeasurableSet (W z) :=
        fun z hz ↦ (hW_open z (hfsA z hz)).measurableSet
      have hJA_sup : J₀ A ≤ fset.sup fun z ↦ J₀ (W z) := by
        have hle_sum : ∀ n : ℕ, ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (sublinearCapacity (ℰ n) A) ≤
            ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (∑ z ∈ fset, sublinearCapacity (ℰ n) (W z)) := fun n ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone
            ((sublinearCapacity_mono (ℰ n) (hℰ n) hA_meas
              (Finset.measurableSet_biUnion fset hW_meas) hAB_sub).trans
              (sublinearCapacity_finset_biUnion_le (ℰ n) (hℰ n) fset W hW_meas)))
            (inv_natCast_ereal_nonneg n)
        have hplt : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (∑ z ∈ fset, sublinearCapacity (ℰ n) (W z))) atTop =
            fset.sup fun z ↦ J₀ (W z) := by
          simpa only [J₀, asympCapacityConcentration_apply, asympLogRate_def, NNReal.coe_inv,
            NNReal.coe_natCast] using TauCeti.Probability.limsup_mul_log_finset_sum_of_nonempty
            tendsto_inv_succ_nnreal hfset_ne (fun z n ↦ sublinearCapacity (ℰ n) (W z))
        simpa only [J₀, asympCapacityConcentration_apply, asympLogRate_def] using
          (limsup_le_limsup (Eventually.of_forall hle_sum)).trans_eq hplt
      refine EReal.le_neg_of_le_neg (hJA_sup.trans (Finset.sup_le fun z hz ↦ ?_))
      have hWz : W z = V ⟨z, hfsA z hz⟩ := by simp [W, hfsA z hz]
      rw [hWz]
      exact EReal.le_neg_of_le_neg (hJV ⟨z, hfsA z hz⟩)
    set m : ℝ≥0∞ := ⨅ x ∈ A, @minimalRate E _ p J₀ x
    by_cases hm_top : m = ⊤
    · rw [hm_top, EReal.coe_ennreal_top, EReal.neg_top] at hJA_le
      rw [le_bot_iff.mp hJA_le, EReal.add_bot]
      exact bot_le
    · refine ereal_le_of_forall_pos_add_le fun ε hε ↦ ?_
      have hlt : m < m + ENNReal.ofReal ε :=
        ENNReal.lt_add_right hm_top (ENNReal.ofReal_pos.mpr hε).ne'
      rcases iInf_lt_iff.mp hlt with ⟨x₀, hx₀⟩
      rcases iInf_lt_iff.mp hx₀ with ⟨hx₀A, hx₀_lt⟩
      have hx₀K : x₀ ∈ K := hAK hx₀A
      have hfx₀ : (c : EReal) ≤ f x₀ := by
        have hx' : (c : EReal) ≤ fK x₀ := hx₀A
        simpa [fK, hx₀K] using hx'
      have hx₀_ne_top : @minimalRate E _ p J₀ x₀ ≠ ⊤ :=
        ne_top_of_lt (hx₀_lt.trans (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hm_top,
          ENNReal.ofReal_lt_top⟩))
      have hm_le : ((@minimalRate E _ p J₀ x₀ : ℝ≥0∞) : EReal) ≤ (m : EReal) + (ε : EReal) := by
        have hm_eq : (m : EReal) = (m.toReal : EReal) := (EReal.coe_ennreal_toReal hm_top).symm
        have hx_eq : ((@minimalRate E _ p J₀ x₀ : ℝ≥0∞) : EReal) =
            (((@minimalRate E _ p J₀ x₀).toReal : ℝ) : EReal) :=
          (EReal.coe_ennreal_toReal hx₀_ne_top).symm
        have hle_real : (@minimalRate E _ p J₀ x₀).toReal ≤ m.toReal + ε := by
          have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ m.toReal + ε)
            (hx₀_lt.le.trans (by
              rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hm_top]))
          exact h1
        rw [hm_eq, hx_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hle_real
      have hneg_le : -((m : ℝ≥0∞) : EReal) ≤
          -((@minimalRate E _ p J₀ x₀ : ℝ≥0∞) : EReal) + (ε : EReal) := by
        have hm_eq : (m : EReal) = (m.toReal : EReal) := (EReal.coe_ennreal_toReal hm_top).symm
        have hx_eq : ((@minimalRate E _ p J₀ x₀ : ℝ≥0∞) : EReal) =
            (((@minimalRate E _ p J₀ x₀).toReal : ℝ) : EReal) :=
          (EReal.coe_ennreal_toReal hx₀_ne_top).symm
        rw [hm_eq, hx_eq] at hm_le ⊢
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hm_le
        rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      have hadd_assoc : f x₀ + (-((@minimalRate E _ p J₀ x₀ : ℝ≥0∞) : EReal) + (ε : EReal)) =
          (f x₀ - ((@minimalRate E _ p J₀ x₀ : ℝ≥0∞) : EReal)) + (ε : EReal) := by
        have hx_eq : -((@minimalRate E _ p J₀ x₀ : ℝ≥0∞) : EReal) =
            ((-(@minimalRate E _ p J₀ x₀).toReal : ℝ) : EReal) := by
          rw [← EReal.coe_ennreal_toReal hx₀_ne_top, EReal.coe_neg]
        rw [sub_eq_add_neg, hx_eq]
        cases f x₀ with
        | bot => simp
        | top => simp
        | coe r => simp only [← EReal.coe_add]; ring_nf
      calc (c : EReal) + J₀ A
          ≤ f x₀ + -((m : ℝ≥0∞) : EReal) := add_le_add hfx₀ hJA_le
        _ ≤ f x₀ + (-((@minimalRate E _ p J₀ x₀ : ℝ≥0∞) : EReal) + (ε : EReal)) :=
            add_le_add_right hneg_le _
        _ = (f x₀ - ((@minimalRate E _ p J₀ x₀ : ℝ≥0∞) : EReal)) + (ε : EReal) := hadd_assoc
        _ ≤ (⨆ x : E, f x - ((@minimalRate E _ p J₀ x : ℝ≥0∞) : EReal)) + (ε : EReal) :=
            add_le_add_left (le_iSup (fun x : E ↦ f x -
              ((@minimalRate E _ p J₀ x : ℝ≥0∞) : EReal)) x₀) _
  · change (c : EReal) + J₀ A ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hAne, J₀.apply_empty, EReal.add_bot]
    exact bot_le

end TrivialPreorderHelpers

section CompactBound

variable {E : Type*} [TopologicalSpace E] [Preorder E]
variable [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma minimalRate_le_trivialPreorder
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n)) (x : E) :
    minimalRate (asympCapacityConcentration ℰ hℰ) x ≤
      @minimalRate E _ (trivialPreorderOf E)
        (@asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ) x := by
  rw [minimalRate_def, @minimalRate_def E _ (trivialPreorderOf E)
    (@asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ) x]
  refine EReal.toENNReal_le_toENNReal (iSup_le fun g ↦ iSup_le fun hg ↦ ?_)
  have hg₀ : @IsIncLsc E _ (trivialPreorderOf E) g :=
    (@isIncLsc_iff E _ (trivialPreorderOf E) g).mpr
      ⟨fun _ _ h ↦ h ▸ le_rfl, (isIncLsc_iff.mp hg).2.1, (isIncLsc_iff.mp hg).2.2⟩
  have hphi : maxitiveIntegral (asympCapacityConcentration ℰ hℰ) g =
      @maxitiveIntegral E _ (trivialPreorderOf E)
        (@asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ) g := by
    rw [maxitiveIntegral_of_isIncLsc _ hg, @maxitiveIntegral_of_isIncLsc E _ (trivialPreorderOf E)
      (@asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ) g hg₀]
    exact iSup_congr fun c ↦ by
      rw [asympCapacityConcentration_apply,
        @asympCapacityConcentration_apply E _ (trivialPreorderOf E) _ _ ℰ hℰ]
  rw [hphi]
  exact le_iSup_of_le g (le_iSup (fun _ : @IsIncLsc E _ (trivialPreorderOf E) g ↦ g x -
    @maxitiveIntegral E _ (trivialPreorderOf E)
      (@asympCapacityConcentration E _ (trivialPreorderOf E) _ _ ℰ hℰ) g) hg₀)

/-- First part of Remark 7.3: localization of the asymptotic logarithmic moment of $\exp(nf) 1_K$
for Borel compact $K \subseteq E$ and $f \in L^\uparrow \cap U^\uparrow$. -/
theorem limsup_exp_indicator_compact_eq_maxitiveIntegral
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {K : Set E} (hK : IsCompact K) (hKm : MeasurableSet K) {f : E → EReal}
    (hfL : IsIncLsc f) (hfU : IsIncUsc f) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (ℰ n (fun x ↦ by
        classical exact if x ∈ K then EReal.exp (((n + 1 : ℕ) : EReal) * f x) else 0)).toENNReal)
      atTop =
      (let trivialPreorder : Preorder E :=
        { le := (· = ·), lt := fun a b ↦ a = b ∧ ¬ b = a,
          le_refl := fun _ ↦ rfl, le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2,
          lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
      @maxitiveIntegral E _ trivialPreorder
        (@asympCapacityConcentration E _ trivialPreorder _ _ ℰ hℰ)
        (fun x ↦ by classical exact if x ∈ K then f x else ⊥)) :=
  limsup_exp_indicator_compact_eq_aux ℰ hℰ hK hKm
    (isIncLsc_iff.mp hfL).2.1 (isIncUsc_iff.mp hfU).2.1 (isIncUsc_iff.mp hfU).2.2

/-- Localized upper bound via the trivial-order maxitive integral (Remark 7.3). -/
theorem maxitiveIntegral_indicator_compact_le_iSup_sub_minimalRate
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {K : Set E} (hK : IsCompact K) (hKm : MeasurableSet K) {f : E → EReal}
    (_ : IsIncLsc f) (hfU : IsIncUsc f) :
    (let trivialPreorder : Preorder E :=
      { le := (· = ·), lt := fun a b ↦ a = b ∧ ¬ b = a,
        le_refl := fun _ ↦ rfl, le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2,
        lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
    @maxitiveIntegral E _ trivialPreorder
      (@asympCapacityConcentration E _ trivialPreorder _ _ ℰ hℰ)
      (fun x ↦ by classical exact if x ∈ K then f x else ⊥)) ≤
      ⨆ x : E, f x - ((minimalRate (asympCapacityConcentration ℰ hℰ) x : ℝ≥0∞) : EReal) :=
  (maxitiveIntegral_indicator_compact_le_trivial_minimalRate ℰ hℰ hK hKm
    (isIncUsc_iff.mp hfU).2.1).trans (iSup_mono fun x ↦ by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add le_rfl (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (minimalRate_le_trivialPreorder ℰ hℰ x))))

/-- Second part of Remark 7.3: compactly localized Cramér-type upper bound in terms of the
minimal rate function $I_{\min}$. -/
theorem limsup_exp_indicator_compact_le_iSup_sub_minimalRate
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {K : Set E} (hK : IsCompact K) (hKm : MeasurableSet K) {f : E → EReal}
    (hfL : IsIncLsc f) (hfU : IsIncUsc f) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (ℰ n (fun x ↦ by
        classical exact if x ∈ K then EReal.exp (((n + 1 : ℕ) : EReal) * f x) else 0)).toENNReal)
      atTop ≤
      ⨆ x : E, f x - ((minimalRate (asympCapacityConcentration ℰ hℰ) x : ℝ≥0∞) : EReal) :=
  (limsup_exp_indicator_compact_eq_maxitiveIntegral ℰ hℰ hK hKm hfL hfU).le.trans
    (maxitiveIntegral_indicator_compact_le_iSup_sub_minimalRate ℰ hℰ hK hKm hfL hfU)

/-- **Proof-technique sharpness witness for Remark 7.3 (`main.tex:998`)**: in a non-Hausdorff
Sierpiński space (`Bool` with nontrivial open set `{true}`) equipped with the equality preorder,
`K = {true}` is compact and Borel measurable (`IsOpen K`), and `f = 0 ∈ L^↑ ∩ U^↑`, yet
`-∞ 1_{Kᶜ} + f 1_K` fails to be upper semicontinuous (`∉ U_c^↑`). The Remark 7.3 theorems above
bypass `main.tex:998` and hold for all Borel compact sets without `T2Space`. -/
theorem witness_rem7_3_nonClosed_compact :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : Preorder E)
      (_ : MeasurableSpace E) (_ : OpensMeasurableSpace E)
      (K : Set E) (f : E → EReal),
      HasBasisUpperLower {S : Set E | IsOpen S} ∧
      IsCompact K ∧
      MeasurableSet K ∧
      IsIncLsc f ∧
      IsIncUsc f ∧
      ¬ IsIncUsc (fun x ↦ by classical exact if x ∈ K then f x else ⊥) := by
  let tSierp : TopologicalSpace Bool := TopologicalSpace.generateFrom {({true} : Set Bool)}
  let pEq : Preorder Bool :=
    { le := (· = ·)
      lt := fun a b ↦ a = b ∧ ¬ b = a
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
  let mBor : MeasurableSpace Bool :=
    @MeasurableSpace.generateFrom Bool {s : Set Bool | @IsOpen Bool tSierp s}
  have hmOm : @OpensMeasurableSpace Bool tSierp mBor :=
    ⟨@MeasurableSpace.generateFrom_le Bool _ mBor fun _ hs ↦
      @MeasurableSpace.measurableSet_generateFrom Bool _ _ hs⟩
  have hK_open : @IsOpen Bool tSierp {true} :=
    @TopologicalSpace.isOpen_generateFrom_of_mem Bool _ _ rfl
  have hbasis : @HasBasisUpperLower Bool tSierp pEq {S : Set Bool | @IsOpen Bool tSierp S} :=
    ⟨@TopologicalSpace.isTopologicalBasis_opens Bool tSierp,
      fun _ _ hxy Ux hUx hx ↦ ⟨Ux, hUx, hxy ▸ hx, @subset_upperClosure Bool pEq _⟩,
      fun _ _ hxy Uy hUy hy ↦ ⟨Uy, hUy, hxy ▸ hy, @subset_lowerClosure Bool pEq _⟩⟩
  have hnot_closed : ¬ @IsClosed Bool tSierp {true} := by
    let _ : TopologicalSpace Bool := tSierp
    intro hcl
    have hfalse_open : IsOpen ({false} : Set Bool) := by
      simpa [show ({true} : Set Bool)ᶜ = {false} by ext b; cases b <;> simp] using
        hcl.isOpen_compl
    have hfalse_gen : ∀ s : Set Bool, IsOpen s → s = ∅ ∨ true ∈ s := by
      intro s hs
      induction hs with
      | basic t ht => exact Or.inr (by simp_all)
      | univ => exact Or.inr (Set.mem_univ true)
      | inter s₁ s₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | h₁
        · exact Or.inl (empty_inter s₂)
        · rcases ih₂ with rfl | h₂
          · exact Or.inl (inter_empty s₁)
          · exact Or.inr ⟨h₁, h₂⟩
      | sUnion S _ ih =>
        by_cases hne : ∃ s ∈ S, true ∈ s
        · rcases hne with ⟨s, hsS, hts⟩
          exact Or.inr (mem_sUnion.mpr ⟨s, hsS, hts⟩)
        · refine Or.inl (sUnion_eq_empty.mpr fun s hsS ↦ ?_)
          exact (ih s hsS).resolve_right fun ht ↦ hne ⟨s, hsS, ht⟩
    rcases hfalse_gen {false} hfalse_open with h0 | h1
    · have : false ∈ (∅ : Set Bool) := h0 ▸ rfl
      exact this
    · exact Bool.noConfusion h1
  refine ⟨Bool, tSierp, pEq, mBor, hmOm, {true}, (fun _ ↦ 0), hbasis,
    @isCompact_singleton Bool tSierp true,
    @IsOpen.measurableSet Bool {true} tSierp mBor hmOm hK_open,
    @isIncLsc_iff Bool tSierp pEq (fun _ ↦ 0) |>.mpr
      ⟨fun _ _ _ ↦ le_rfl, @lowerSemicontinuous_const Bool EReal tSierp _ 0,
        fun _ ↦ EReal.zero_ne_top⟩,
    @isIncUsc_iff Bool tSierp pEq (fun _ ↦ 0) |>.mpr
      ⟨fun _ _ _ ↦ le_rfl, @upperSemicontinuous_const Bool EReal tSierp _ 0,
        fun _ ↦ EReal.zero_ne_top⟩,
    ?_⟩
  intro hU
  have hcl : @IsClosed Bool tSierp {true} := by
    convert (@isIncUsc_iff Bool tSierp pEq _ |>.mp hU).2.1.isClosed_preimage (0 : EReal) using 1
    ext b; cases b <;> simp
  exact hnot_closed hcl

end CompactBound

end Papers.arxiv_2103_15102
