module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.MapLift
public import PaperLib.Dynamics.Topological.LimitShadowing
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Core Definitions, Canonical Spaces, Lifts, and Shadowing Implications (`arXiv:2104.03999`)

Core types, lifts, representatives, $\mathbb{Q}_\pi$, piecewise affine lift classes, outer
homeomorphisms, $\lambda$-equivalence, and affine interval homeomorphisms for `arXiv:2104.03999`
(Sections 1–2 and 3.2).

## Main declarations

- `Papers.arxiv_2104_03999.IsGeneric`: dense $G_\delta$ genericity predicate and bridge to
  Mathlib's `residual` filter.
- `Papers.arxiv_2104_03999.CircleMap`, `Papers.arxiv_2104_03999.CircleLMP`,
  `Papers.arxiv_2104_03999.IntervalMap`, `Papers.arxiv_2104_03999.IntervalLMP`: canonical
  continuous and Lebesgue measure-preserving map spaces on `UnitAddCircle` and `unitInterval`.
- `Papers.arxiv_2104_03999.hasShadowingProperty_of_hasSLimitShadowing`,
  `Papers.arxiv_2104_03999.hasLimitShadowing_of_hasSLimitShadowing`: Remark 7 on the
  unit circle.
- `Papers.arxiv_2104_03999.liftToCircle`, `Papers.arxiv_2104_03999.liftRep`,
  `Papers.arxiv_2104_03999.IsOntoCircleLift`, `Papers.arxiv_2104_03999.IsCircleLMPLift`,
  `Papers.arxiv_2104_03999.surjective_iff_liftRep_image_Ico`: circle lifts, representatives on
  $[0, 1)$, and Remark 8.
- `Papers.arxiv_2104_03999.qPiSet`, `Papers.arxiv_2104_03999.nonDiffSet`,
  `Papers.arxiv_2104_03999.turningSet`, `Papers.arxiv_2104_03999.IsPiecewiseAffineLift`,
  `Papers.arxiv_2104_03999.InTildeF0`, `Papers.arxiv_2104_03999.outerHomeo`: $\mathbb{Q}_\pi$,
  piecewise affine lifts, $\tilde{\mathcal{F}}_0(\mathbb{R})$, and the outer homeomorphism $h$.
- `Papers.arxiv_2104_03999.LambdaEquivOn`, `Papers.arxiv_2104_03999.posAffineMap`,
  `Papers.arxiv_2104_03999.negAffineMap`, `Papers.arxiv_2104_03999.orientAffineMap`:
  $\lambda$-equivalence and oriented affine interval homeomorphisms.

## Source correspondence

- `main.tex`:
  - Introduction (L151): `IsGeneric`.
  - Section 2.1 (Definition 6, Remark 7):
    `hasShadowingProperty_of_hasSLimitShadowing`, `hasLimitShadowing_of_hasSLimitShadowing`.
  - Section 2.2 (Remark 8): `liftToCircle`, `liftRep`,
    `IsOntoCircleLift`, `IsCircleLMPLift`, `surjective_iff_liftRep_image_Ico`.
  - Section 3.2 (L768–776): `qPiSet`,
    `nonDiffSet`, `turningSet`, `IsPiecewiseAffineLift`, `InTildeF0`, `outerHomeo`,
    `LambdaEquivOn`, `posAffineMap`, `negAffineMap`, `orientAffineMap`.
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped unitInterval

section GenericityAndSpaces

/-- A property `P` on a topological space `X` is generic if its satisfaction set contains a dense
$G_\delta$ subset of `X`. -/
def IsGeneric {X : Type*} [TopologicalSpace X] (P : X → Prop) : Prop :=
  ∃ S : Set X, IsGδ S ∧ Dense S ∧ ∀ x ∈ S, P x

/-- Pointwise characterization of `IsGeneric`. -/
@[simp, grind =]
lemma isGeneric_iff {X : Type*} [TopologicalSpace X] {P : X → Prop} :
    IsGeneric P ↔ ∃ S : Set X, IsGδ S ∧ Dense S ∧ ∀ x ∈ S, P x :=
  Iff.rfl

/-- Definitional equality for `IsGeneric`. -/
lemma isGeneric_def {X : Type*} [TopologicalSpace X] (P : X → Prop) :
    IsGeneric P = (∃ S : Set X, IsGδ S ∧ Dense S ∧ ∀ x ∈ S, P x) :=
  propext isGeneric_iff

/-- Monotonicity of genericity under pointwise implication. -/
theorem IsGeneric.mono {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsGeneric P) (himp : ∀ x, P x → Q x) : IsGeneric Q := by
  obtain ⟨S, hG, hD, hPS⟩ := hP
  exact ⟨S, hG, hD, fun x hx ↦ himp x (hPS x hx)⟩

/-- Any generic property holds on a residual set in Mathlib's `residual` filter. -/
theorem IsGeneric.mem_residual {X : Type*} [TopologicalSpace X] {P : X → Prop}
    (hP : IsGeneric P) : {x : X | P x} ∈ residual X := by
  obtain ⟨S, hG, hD, hPS⟩ := hP
  exact mem_of_superset (residual_of_dense_Gδ hG hD) hPS

/-- Any property satisfied on a countable intersection of dense open sets is generic. -/
theorem IsGeneric.of_iInter_dense_open {X : Type*} [TopologicalSpace X] {P : X → Prop}
    (U : ℕ → Set X) (hopen : ∀ n : ℕ, IsOpen (U n)) (hdense : ∀ n : ℕ, Dense (U n))
    (hsub : ∀ x ∈ ⋂ n : ℕ, U n, P x) [BaireSpace X] : IsGeneric P := by
  refine ⟨⋂ n : ℕ, U n, IsGδ.iInter_of_isOpen hopen, ?_, hsub⟩
  exact dense_iInter_of_isOpen hopen hdense

/-- Every generic property holds on a dense subset. -/
theorem IsGeneric.dense {X : Type*} [TopologicalSpace X] {P : X → Prop}
    (hP : IsGeneric P) : Dense {x : X | P x} := by
  obtain ⟨S, hG, hD, hPS⟩ := hP
  exact hD.mono hPS

/-- On a nonempty topological space, every generic property has at least one witness. -/
theorem IsGeneric.nonempty {X : Type*} [TopologicalSpace X] [Nonempty X]
    {P : X → Prop} (hP : IsGeneric P) : ∃ x : X, P x :=
  hP.dense.nonempty

/-- Canonical space $C(\mathbb{S}^1)$ of continuous self-maps of `UnitAddCircle`. -/
abbrev CircleMap := C(UnitAddCircle, UnitAddCircle)

/-- Canonical space $C_{\tilde\lambda}(\mathbb{S}^1)$ of continuous Lebesgue measure-preserving
self-maps of `UnitAddCircle`. -/
abbrev CircleLMP := {f : CircleMap // MeasurePreserving f volume volume}

/-- Canonical space $C(I)$ of continuous self-maps of `unitInterval`. -/
abbrev IntervalMap := C(I, I)

/-- Canonical space $C_\lambda(I)$ of continuous Lebesgue measure-preserving self-maps of
`unitInterval`. -/
abbrev IntervalLMP := {f : IntervalMap // MeasurePreserving f volume volume}

/-- On `UnitAddCircle`, s-limit shadowing implies classical shadowing (Remark 7). -/
theorem hasShadowingProperty_of_hasSLimitShadowing {f : CircleMap}
    (hf : HasSLimitShadowing (f : UnitAddCircle → UnitAddCircle)) :
    HasShadowingProperty (f : UnitAddCircle → UnitAddCircle) :=
  hf.hasShadowingProperty

/-- On `UnitAddCircle`, s-limit shadowing implies limit shadowing (Remark 7). -/
theorem hasLimitShadowing_of_hasSLimitShadowing {f : CircleMap}
    (hf : HasSLimitShadowing (f : UnitAddCircle → UnitAddCircle)) :
    HasLimitShadowing (f : UnitAddCircle → UnitAddCircle) :=
  hf.hasLimitShadowing f.continuous

end GenericityAndSpaces

section LiftsAndRepresentatives

/-- Circle map induced on `UnitAddCircle` by a real function `F : ℝ → ℝ` via the fundamental
domain `[0, 1)`. -/
noncomputable def liftToCircle (F : ℝ → ℝ) (z : UnitAddCircle) : UnitAddCircle :=
  ((F (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) : ℝ) : UnitAddCircle)

/-- Definitional equality for `liftToCircle`. -/
lemma liftToCircle_def (F : ℝ → ℝ) (z : UnitAddCircle) :
    liftToCircle F z = ((F (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) : ℝ) : UnitAddCircle) := by
  rfl

/-- Evaluation of `liftToCircle` on `Ico 0 1`. -/
@[simp]
theorem liftToCircle_coe_of_mem_Ico (F : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    liftToCircle F (x : UnitAddCircle) = (F x : UnitAddCircle) := by
  rw [liftToCircle_def]
  have hmem : x ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by simpa only [zero_add] using hx
  have heq : (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle) : ℝ) = x :=
    congr_arg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hmem)
  rw [heq]

/-- For an integer-equivariant function `F`, `liftToCircle F` projects `F` globally on `ℝ`. -/
theorem liftToCircle_coe (F : ℝ → ℝ) (d : ℤ) (hdeg : ∀ x : ℝ, F (x + 1) = F x + d) (x : ℝ) :
    liftToCircle F (x : UnitAddCircle) = (F x : UnitAddCircle) := by
  have hint : ∀ k : ℤ, ∀ y : ℝ, F (y + k) = F y + (k : ℝ) * d := by
    intro k
    induction k using Int.induction_on with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      calc F (y + ((n + 1 : ℤ) : ℝ))
          = F ((y + ((n : ℤ) : ℝ)) + 1) := by push_cast; ring_nf
        _ = F (y + ((n : ℤ) : ℝ)) + d := hdeg _
        _ = F y + ((n + 1 : ℤ) : ℝ) * d := by rw [ih y]; push_cast; ring
    | pred n ih =>
      intro y
      have hback : F (y - ((n + 1 : ℤ) : ℝ)) + d = F (y - (n : ℝ)) := by
        simpa [sub_eq_add_neg, add_assoc] using (hdeg (y - ((n + 1 : ℤ) : ℝ))).symm
      calc F (y + ((- (n : ℤ) - 1 : ℤ) : ℝ))
          = F (y - ((n + 1 : ℤ) : ℝ)) := by push_cast; ring_nf
        _ = F (y - (n : ℝ)) - d := eq_sub_of_add_eq hback
        _ = F (y + ((- (n : ℤ) : ℤ) : ℝ)) - d := by push_cast; ring_nf
        _ = F y + ((- (n : ℤ) - 1 : ℤ) : ℝ) * d := by
            rw [ih y]; push_cast; ring
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle) : ℝ)
  have hr_coe : (r : UnitAddCircle) = (x : UnitAddCircle) := AddCircle.coe_equivIco
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x r).mp hr_coe.symm
  have hx_eq : x = r + k := by linarith
  rw [liftToCircle_def]
  change (F r : UnitAddCircle) = (F x : UnitAddCircle)
  rw [hx_eq, hint k r]
  exact (UnitAddCircle.coe_add_int (F r) (k * d)).symm.trans (by push_cast; rfl)

/-- A continuous function satisfying `F (x + 1) = F x + d` is a continuous circle lift of
`liftToCircle F`. -/
theorem isCircleMapLift_liftToCircle {F : ℝ → ℝ} (hF : Continuous F) {d : ℤ}
    (hdeg : ∀ x : ℝ, F (x + 1) = F x + d) :
    IsCircleMapLift F (liftToCircle F) :=
  ⟨hF, fun x ↦ (liftToCircle_coe F d hdeg x).symm⟩

/-- Bundled `CircleMap` induced by an integer-equivariant continuous function `F : ℝ → ℝ`. -/
noncomputable def liftToCircleMap (F : ℝ → ℝ) (hF : Continuous F) {d : ℤ}
    (hdeg : ∀ x : ℝ, F (x + 1) = F x + d) : CircleMap :=
  ⟨liftToCircle F, (isCircleMapLift_liftToCircle hF hdeg).continuous_circleMap⟩

@[simp]
lemma liftToCircleMap_apply (F : ℝ → ℝ) (hF : Continuous F) {d : ℤ}
    (hdeg : ∀ x : ℝ, F (x + 1) = F x + d) (z : UnitAddCircle) :
    liftToCircleMap F hF hdeg z = liftToCircle F z := by
  rfl

/-- Uniqueness of the circle map covered by a continuous lift `F`. -/
theorem eq_liftToCircle_of_isCircleMapLift {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) : f = liftToCircle F := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H r =>
  obtain ⟨d, hd⟩ := hF.exists_int_add_one
  rw [liftToCircle_coe F d hd r, hF.semiconj r]

/-- Predicate characterizing $\tilde{\mathcal{F}}(\mathbb{R})$, the set of continuous lifts of
onto circle maps. -/
def IsOntoCircleLift (F : ℝ → ℝ) : Prop :=
  ∃ f : CircleMap, IsCircleMapLift F f ∧ Function.Surjective f

/-- Characterization of `IsOntoCircleLift`. -/
@[simp, grind =]
lemma isOntoCircleLift_iff {F : ℝ → ℝ} :
    IsOntoCircleLift F ↔ ∃ f : CircleMap, IsCircleMapLift F f ∧ Function.Surjective f :=
  Iff.rfl

/-- Definitional equality for `IsOntoCircleLift`. -/
lemma isOntoCircleLift_def (F : ℝ → ℝ) :
    IsOntoCircleLift F = (∃ f : CircleMap, IsCircleMapLift F f ∧ Function.Surjective f) :=
  propext isOntoCircleLift_iff

/-- Predicate characterizing $\tilde{\mathcal{F}}_\lambda(\mathbb{R})$, the set of continuous lifts
of Lebesgue measure-preserving circle maps. -/
def IsCircleLMPLift (F : ℝ → ℝ) : Prop :=
  ∃ f : CircleLMP, IsCircleMapLift F f.1

/-- Characterization of `IsCircleLMPLift`. -/
@[simp, grind =]
lemma isCircleLMPLift_iff {F : ℝ → ℝ} :
    IsCircleLMPLift F ↔ ∃ f : CircleLMP, IsCircleMapLift F f.1 :=
  Iff.rfl

/-- Definitional equality for `IsCircleLMPLift`. -/
lemma isCircleLMPLift_def (F : ℝ → ℝ) :
    IsCircleLMPLift F = (∃ f : CircleLMP, IsCircleMapLift F f.1) :=
  propext isCircleLMPLift_iff

/-- Representative $F = \tilde F \bmod 1$ on $\mathbb{R}$ (used on $[0, 1)$). -/
noncomputable def liftRep (F : ℝ → ℝ) (x : ℝ) : ℝ := Int.fract (F x)

/-- Definitional equality for `liftRep`. -/
lemma liftRep_def (F : ℝ → ℝ) (x : ℝ) : liftRep F x = Int.fract (F x) := by
  rfl

/-- Every value of `liftRep F` lies in `[0, 1)`. -/
theorem liftRep_mem_Ico (F : ℝ → ℝ) (x : ℝ) : liftRep F x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg (F x), Int.fract_lt_one (F x)⟩

/-- Quotient projection of `liftRep F x` agrees with the quotient projection of `F x`. -/
@[simp]
theorem coe_liftRep (F : ℝ → ℝ) (x : ℝ) :
    ((liftRep F x : ℝ) : UnitAddCircle) = (F x : UnitAddCircle) := by
  rw [liftRep_def, Int.fract]
  exact UnitAddCircle.coe_sub_int (F x) ⌊F x⌋

/-- Any two lifts of the same circle map determine the exact same representative `liftRep`. -/
theorem liftRep_eq_of_isCircleMapLift {F₁ F₂ : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (h₁ : IsCircleMapLift F₁ f) (h₂ : IsCircleMapLift F₂ f) : liftRep F₁ = liftRep F₂ := by
  ext x
  obtain ⟨k, hk⟩ := h₁.exists_int_sub_eq_of_isCircleMapLift h₂
  rw [liftRep_def, liftRep_def, hk x, Int.fract, Int.fract, Int.floor_add_intCast]
  push_cast
  ring

/-- Every lift `F` in `IsCircleLMPLift` is continuous and projects onto `[0, 1)`. -/
theorem liftRep_semiconj_of_isCircleMapLift {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) (x : ℝ) :
    ((liftRep F x : ℝ) : UnitAddCircle) = f (x : UnitAddCircle) := by
  rw [coe_liftRep, hF.semiconj x]

/-- Remark 8: a continuous circle map `f` is surjective iff its representative `liftRep F` on
`[0, 1)` maps `[0, 1)` onto `[0, 1)`. -/
theorem surjective_iff_liftRep_image_Ico {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) :
    Function.Surjective f ↔ liftRep F '' Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 := by
  constructor
  · intro hsurj
    refine Set.Subset.antisymm (fun y hy ↦ by rcases hy with ⟨x, _, rfl⟩; exact liftRep_mem_Ico F x)
      (fun y hy ↦ ?_)
    obtain ⟨z, hz⟩ := hsurj (y : UnitAddCircle)
    let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
    have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := by
      simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
    have hx_coe : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
    have heq_coe : ((liftRep F x : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
      rw [liftRep_semiconj_of_isCircleMapLift hF, hx_coe, hz]
    have heq_real := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
      (by simpa using liftRep_mem_Ico F x) (by simpa using hy)).mp heq_coe
    exact ⟨x, hx_mem, heq_real⟩
  · intro himg z
    let y : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
    have hy_mem : y ∈ Set.Ico (0 : ℝ) 1 := by
      simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
    have hy_coe : (y : UnitAddCircle) = z := AddCircle.coe_equivIco
    have hy_im : y ∈ liftRep F '' Set.Ico (0 : ℝ) 1 := himg.symm ▸ hy_mem
    obtain ⟨x, _, hfx⟩ := hy_im
    exact ⟨(x : UnitAddCircle), (liftRep_semiconj_of_isCircleMapLift hF x).symm.trans
      (by rw [hfx, hy_coe])⟩

end LiftsAndRepresentatives

section QPiAndSpecialLiftClasses

/-- The shifted rational set $\mathbb{Q}_\pi := \{r + \pi : r \in \mathbb{Q}\}$. -/
def qPiSet : Set ℝ := {x : ℝ | ∃ r : ℚ, x = (r : ℝ) + Real.pi}

/-- Membership characterization for `qPiSet`. -/
@[simp, grind =]
lemma mem_qPiSet_iff {x : ℝ} : x ∈ qPiSet ↔ ∃ r : ℚ, x = (r : ℝ) + Real.pi :=
  Iff.rfl

/-- Definitional equality for `qPiSet`. -/
lemma qPiSet_def : qPiSet = {x : ℝ | ∃ r : ℚ, x = (r : ℝ) + Real.pi} := by
  rfl

/-- For every rational `r : ℚ`, `r + Real.pi ∈ qPiSet`. -/
lemma rat_add_pi_mem_qPiSet (r : ℚ) : (r : ℝ) + Real.pi ∈ qPiSet :=
  ⟨r, rfl⟩

/-- Differences of elements of `qPiSet` are rational. -/
theorem sub_mem_rat_of_mem_qPiSet {x y : ℝ} (hx : x ∈ qPiSet) (hy : y ∈ qPiSet) :
    ∃ r : ℚ, x - y = (r : ℝ) := by
  rcases hx with ⟨rx, rfl⟩
  rcases hy with ⟨ry, rfl⟩
  exact ⟨rx - ry, by push_cast; ring⟩

/-- Translating an element of `qPiSet` by a rational keeps it in `qPiSet`. -/
theorem add_rat_mem_qPiSet {x : ℝ} (hx : x ∈ qPiSet) (r : ℚ) : x + (r : ℝ) ∈ qPiSet := by
  rcases hx with ⟨rx, rfl⟩
  exact ⟨rx + r, by push_cast; ring⟩

/-- Subtracting a rational from an element of `qPiSet` keeps it in `qPiSet`. -/
theorem sub_rat_mem_qPiSet {x : ℝ} (hx : x ∈ qPiSet) (r : ℚ) : x - (r : ℝ) ∈ qPiSet := by
  rcases hx with ⟨rx, rfl⟩
  exact ⟨rx - r, by push_cast; ring⟩

/-- `qPiSet` is dense in `ℝ`. -/
theorem dense_qPiSet : Dense qPiSet := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - Real.pi - r < x - Real.pi + r by linarith)
  refine ⟨(q : ℝ) + Real.pi, ?_, rat_add_pi_mem_qPiSet q⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- No element of `qPiSet` is rational, by irrationality of $\pi$. -/
theorem not_mem_rat_of_mem_qPiSet {x : ℝ} (hx : x ∈ qPiSet) (q : ℚ) : x ≠ (q : ℝ) := by
  rcases hx with ⟨r, rfl⟩
  intro heq
  apply irrational_pi.ne_rat (q - r)
  push_cast
  linarith

/-- On `UnitAddCircle`, images of `qPiSet` and `ℚ` are disjoint. -/
theorem disjoint_coe_qPiSet_rat {x : ℝ} (hx : x ∈ qPiSet) (q : ℚ) :
    (x : UnitAddCircle) ≠ ((q : ℝ) : UnitAddCircle) := by
  rcases hx with ⟨r, rfl⟩
  intro heq
  obtain ⟨k, hk⟩ :=
    (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((r : ℝ) + Real.pi) (q : ℝ)).mp heq
  apply irrational_pi.ne_rat (q + k - r)
  push_cast
  linarith

/-- Set $D(\tilde F)$ of points in `ℝ` where $\tilde F$ fails to be differentiable. -/
def nonDiffSet (F : ℝ → ℝ) : Set ℝ := {x : ℝ | ¬ DifferentiableAt ℝ F x}

@[simp, grind =]
lemma mem_nonDiffSet_iff {F : ℝ → ℝ} {x : ℝ} :
    x ∈ nonDiffSet F ↔ ¬ DifferentiableAt ℝ F x :=
  Iff.rfl

/-- Set $T(\tilde F)$ of turning points (local extrema) of
$\tilde F : \mathbb{R} \to \mathbb{R}$. -/
def turningSet (F : ℝ → ℝ) : Set ℝ := {x : ℝ | IsLocalExtr F x}

@[simp, grind =]
lemma mem_turningSet_iff {F : ℝ → ℝ} {x : ℝ} :
    x ∈ turningSet F ↔ IsLocalExtr F x :=
  Iff.rfl

/-- A real function `F : ℝ → ℝ` is a piecewise affine circle lift with nonzero slopes if it is
continuous, integer-equivariant (`F (x + 1) = F x + d`), and affine with nonzero slope on each
subinterval of a finite strict subdivision of `[0, 1]`. -/
def IsPiecewiseAffineLift (F : ℝ → ℝ) : Prop :=
  Continuous F ∧ (∃ d : ℤ, ∀ x : ℝ, F (x + 1) = F x + d) ∧
    ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (m : Fin (N + 1) → ℝ),
      Order.IsStrictIntervalSubdivision s 0 1 ∧
      ∀ k : Fin (N + 1), m k ≠ 0 ∧
        ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ), F x = F (s k.castSucc) + m k * (x - s k.castSucc)

/-- Equivalence characterization of `IsPiecewiseAffineLift`. -/
@[simp, grind =]
lemma isPiecewiseAffineLift_iff {F : ℝ → ℝ} :
    IsPiecewiseAffineLift F ↔
      Continuous F ∧ (∃ d : ℤ, ∀ x : ℝ, F (x + 1) = F x + d) ∧
        ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (m : Fin (N + 1) → ℝ),
          Order.IsStrictIntervalSubdivision s 0 1 ∧
          ∀ k : Fin (N + 1), m k ≠ 0 ∧
            ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ),
              F x = F (s k.castSucc) + m k * (x - s k.castSucc) :=
  Iff.rfl

/-- Definitional equality for `IsPiecewiseAffineLift`. -/
lemma isPiecewiseAffineLift_def (F : ℝ → ℝ) :
    IsPiecewiseAffineLift F =
      (Continuous F ∧ (∃ d : ℤ, ∀ x : ℝ, F (x + 1) = F x + d) ∧
        ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (m : Fin (N + 1) → ℝ),
          Order.IsStrictIntervalSubdivision s 0 1 ∧
          ∀ k : Fin (N + 1), m k ≠ 0 ∧
            ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ),
              F x = F (s k.castSucc) + m k * (x - s k.castSucc)) :=
  propext isPiecewiseAffineLift_iff

/-- Predicate defining $\tilde{\mathcal{F}}_0(\mathbb{R})$ (`eq:41`): onto piecewise affine circle
lifts with nonzero slopes whose derivative discontinuities in `[0, 1]` equal the preimage of
`{0} ∪ F(T_{[0,1]}(\tilde F))` and lie inside `qPiSet`. -/
def InTildeF0 (F : ℝ → ℝ) : Prop :=
  IsOntoCircleLift F ∧ IsPiecewiseAffineLift F ∧
    let S : Set ℝ := {0} ∪ liftRep F '' (turningSet F ∩ Set.Icc (0 : ℝ) 1)
    nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 = {x ∈ Set.Ico (0 : ℝ) 1 | liftRep F x ∈ S} ∧
    nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 ⊆ qPiSet

/-- Equivalence characterization of `InTildeF0`. -/
@[simp, grind =]
lemma inTildeF0_iff {F : ℝ → ℝ} :
    InTildeF0 F ↔
      IsOntoCircleLift F ∧ IsPiecewiseAffineLift F ∧
        let S : Set ℝ := {0} ∪ liftRep F '' (turningSet F ∩ Set.Icc (0 : ℝ) 1)
        nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 = {x ∈ Set.Ico (0 : ℝ) 1 | liftRep F x ∈ S} ∧
        nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 ⊆ qPiSet :=
  Iff.rfl

/-- Definitional equality for `InTildeF0`. -/
lemma inTildeF0_def (F : ℝ → ℝ) :
    InTildeF0 F =
      (IsOntoCircleLift F ∧ IsPiecewiseAffineLift F ∧
        let S : Set ℝ := {0} ∪ liftRep F '' (turningSet F ∩ Set.Icc (0 : ℝ) 1)
        nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 = {x ∈ Set.Ico (0 : ℝ) 1 | liftRep F x ∈ S} ∧
        nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 ⊆ qPiSet) :=
  propext inTildeF0_iff

/-- Outer homeomorphism `h : ℝ → ℝ` (`h(0) = 0`, `h(x) = λ(F⁻¹((0, x)))` on `(0, 1]`, extended as
`0` below `0` and `1` above `1`). -/
noncomputable def outerHomeo (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1
    else (volume (liftRep F ⁻¹' Set.Ioo 0 x ∩ Set.Ico 0 1)).toReal

lemma outerHomeo_def (F : ℝ → ℝ) (x : ℝ) :
    outerHomeo F x =
      (if x ≤ 0 then 0 else if 1 ≤ x then 1
        else (volume (liftRep F ⁻¹' Set.Ioo 0 x ∩ Set.Ico 0 1)).toReal) := by
  rfl

@[simp]
lemma outerHomeo_of_le_zero (F : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : outerHomeo F x = 0 := by
  rw [outerHomeo_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp]
lemma outerHomeo_of_one_le (F : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) : outerHomeo F x = 1 := by
  have hx0 : ¬ x ≤ 0 := by linarith
  rw [outerHomeo_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

lemma outerHomeo_of_mem_Ioo (F : ℝ → ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    outerHomeo F x = (volume (liftRep F ⁻¹' Set.Ioo 0 x ∩ Set.Ico 0 1)).toReal := by
  rw [outerHomeo_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx0),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1)]

end QPiAndSpecialLiftClasses

section LambdaEquivalenceAndAffineMaps

/-- Two maps `f, g : ℝ → ℝ` are $\lambda$-equivalent on a set `s ⊆ ℝ` if for every Borel set
`A ⊆ ℝ`, `volume (f⁻¹(A) ∩ s) = volume (g⁻¹(A) ∩ s)`. -/
def LambdaEquivOn (s : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A → volume (f ⁻¹' A ∩ s) = volume (g ⁻¹' A ∩ s)

/-- Characterization of `LambdaEquivOn`. -/
@[simp, grind =]
lemma lambdaEquivOn_iff {s : Set ℝ} {f g : ℝ → ℝ} :
    LambdaEquivOn s f g ↔
      ∀ A : Set ℝ, MeasurableSet A → volume (f ⁻¹' A ∩ s) = volume (g ⁻¹' A ∩ s) :=
  Iff.rfl

/-- Definitional equality for `LambdaEquivOn`. -/
lemma lambdaEquivOn_def (s : Set ℝ) (f g : ℝ → ℝ) :
    LambdaEquivOn s f g =
      (∀ A : Set ℝ, MeasurableSet A → volume (f ⁻¹' A ∩ s) = volume (g ⁻¹' A ∩ s)) :=
  propext lambdaEquivOn_iff

lemma LambdaEquivOn.refl (s : Set ℝ) (f : ℝ → ℝ) : LambdaEquivOn s f f := fun _ _ ↦ rfl

lemma LambdaEquivOn.symm {s : Set ℝ} {f g : ℝ → ℝ} (h : LambdaEquivOn s f g) :
    LambdaEquivOn s g f := fun A hA ↦ (h A hA).symm

lemma LambdaEquivOn.trans {s : Set ℝ} {f g k : ℝ → ℝ}
    (h1 : LambdaEquivOn s f g) (h2 : LambdaEquivOn s g k) : LambdaEquivOn s f k :=
  fun A hA ↦ (h1 A hA).trans (h2 A hA)

/-- Increasing affine map `^+h_{[a,b];[c,d]}` mapping `a ↦ c` and `b ↦ d`. -/
noncomputable def posAffineMap (a b c d x : ℝ) : ℝ :=
  c + (d - c) / (b - a) * (x - a)

/-- Decreasing affine map `^-h_{[a,b];[c,d]}` mapping `a ↦ d` and `b ↦ c`. -/
noncomputable def negAffineMap (a b c d x : ℝ) : ℝ :=
  d - (d - c) / (b - a) * (x - a)

/-- Oriented affine map `^{±}h_{[a,b];[c,d]}` (`pos = true` gives `posAffineMap`, `pos = false`
gives `negAffineMap`). -/
noncomputable def orientAffineMap (pos : Bool) (a b c d x : ℝ) : ℝ :=
  if pos then posAffineMap a b c d x else negAffineMap a b c d x

lemma posAffineMap_def (a b c d x : ℝ) :
    posAffineMap a b c d x = c + (d - c) / (b - a) * (x - a) := by
  rfl

lemma negAffineMap_def (a b c d x : ℝ) :
    negAffineMap a b c d x = d - (d - c) / (b - a) * (x - a) := by
  rfl

@[simp]
lemma orientAffineMap_true (a b c d x : ℝ) :
    orientAffineMap true a b c d x = posAffineMap a b c d x := by
  rfl

@[simp]
lemma orientAffineMap_false (a b c d x : ℝ) :
    orientAffineMap false a b c d x = negAffineMap a b c d x := by
  rfl

@[simp]
lemma posAffineMap_left (a b c d : ℝ) : posAffineMap a b c d a = c := by
  simp [posAffineMap]

@[simp]
lemma posAffineMap_right {a b : ℝ} (hab : a ≠ b) (c d : ℝ) : posAffineMap a b c d b = d := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  dsimp only [posAffineMap]
  rw [div_mul_cancel₀ _ hba]
  ring

@[simp]
lemma negAffineMap_left (a b c d : ℝ) : negAffineMap a b c d a = d := by
  simp [negAffineMap]

@[simp]
lemma negAffineMap_right {a b : ℝ} (hab : a ≠ b) (c d : ℝ) : negAffineMap a b c d b = c := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  dsimp only [negAffineMap]
  rw [div_mul_cancel₀ _ hba]
  ring

theorem continuous_posAffineMap (a b c d : ℝ) : Continuous (posAffineMap a b c d) := by
  unfold posAffineMap
  fun_prop

theorem continuous_negAffineMap (a b c d : ℝ) : Continuous (negAffineMap a b c d) := by
  unfold negAffineMap
  fun_prop

theorem continuous_orientAffineMap (pos : Bool) (a b c d : ℝ) :
    Continuous (orientAffineMap pos a b c d) := by
  cases pos <;> [exact continuous_negAffineMap a b c d; exact continuous_posAffineMap a b c d]

end LambdaEquivalenceAndAffineMaps

end Papers.arxiv_2104_03999
