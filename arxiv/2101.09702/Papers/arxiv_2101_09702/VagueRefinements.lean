module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liangang Ma, "Topological description of the Borel probability space", arXiv:2101.09702 (2021),
https://arxiv.org/abs/2101.09702. Original paper copyright (c) 2021 Liangang Ma, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2101_09702.Basic
public import Papers.arxiv_2101_09702.Topologies
public import Papers.arxiv_2101_09702.ElementaryEvents

import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Vague Topologies: Dieudonné Counterexample and Second-Countability

Dieudonné counterexample on `[0, ω₁]` to Hausdorff separation of vague and weak topologies
(Lemma 4.4, `\label{lem6}`), unrestricted second-countability and separability under countably
many elementary events (Lemma 4.7, `\label{lem8}`), and non-metrizability of vague topologies on
cofinite `ℕ` (Remark 4.5, `\label{rem1}`) for Liangang Ma's *Topological description of the Borel
probability space* (`arXiv:2101.09702v2`).

## Main declarations

- **Dieudonné measure on `ClosedOrdinalOmega1 = [0, ω₁]`**:
  `Omega1`, `ClosedOrdinalOmega1`, `ClosedOrdinalOmega1.some`, `compactSpace_closedOrdinalOmega1`,
  `t2Space_closedOrdinalOmega1`, `locallyCompactSpace_closedOrdinalOmega1`,
  `borelSpace_closedOrdinalOmega1`, `exists_upperBound_omega1`, `IsClub`, `isClub_univ`,
  `isClub_Ici`, `IsClub.nonempty`, `isClub_iInter`, `dieudonneProba`,
  `dieudonneProba_apply_singleton_top`, `dieudonneProba_ne_diracTop`,
  `exists_Ici_eq_top_of_continuous`, `integral_dieudonneProba_eq_integral_diracTop`,
  `not_t2Space_vagueI_closedOrdinalOmega1`, `not_t2Space_vagueII_closedOrdinalOmega1`,
  `not_t2Space_weakI_closedOrdinalOmega1`.
- **Unrestricted second-countability under countable elementary events (`\label{lem8}`)**:
  `secondCountableTopology_vagueI_of_countable_elementaryEvents`,
  `secondCountableTopology_vagueII_of_countable_elementaryEvents`,
  `separableSpace_vagueI_of_countable_elementaryEvents_general`,
  `separableSpace_vagueII_of_countable_elementaryEvents_general`.
- **Non-metrizability on `CofiniteTopology ℕ` (`\label{rem1}`, `\label{thm3}`)**:
  `countable_elementaryEvents_cofinite_nat`, `not_metrizableSpace_vagueI_cofinite_nat`,
  `not_metrizableSpace_vagueII_cofinite_nat`.

## Source correspondence

- `Topological_description_of_the_Borel_probability_space.tex`
  (`arXiv:2101.09702v2`), Section 2 (`\label{thm3}` at lines 221–223) and Section 4
  (`\label{lem6}` at lines 650–667, `\label{rem1}` at lines 669–675, and `\label{lem8}` at
  lines 687–696).

## Formalization notes

1. **Hausdorff separation of vague topologies (`\label{lem6}`, lines 650–667)**: The compact
   Hausdorff (hence LCH) space `ClosedOrdinalOmega1 = [0, ω₁]` equipped with its Borel `σ`-algebra
   supports the Dieudonné probability measure `dieudonneProba`, which is distinct from
   `diracProba ⊤` (`dieudonneProba_ne_diracTop`) yet has identical integrals on all continuous
   real-valued functions (`integral_dieudonneProba_eq_integral_diracTop`). Hence `vagueI`,
   `vagueII`, and `weakI` all fail to be Hausdorff on `ClosedOrdinalOmega1`.
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Ordinal Cardinal

namespace Papers.arxiv_2101_09702

private lemma not_t2Space_fTopology_of_integral_eq {X : Type*} {m : MeasurableSpace X}
    {F : Set (X → ℝ)} {μ ν : ProbabilityMeasure X} (hne : μ ≠ ν)
    (hint : ∀ f ∈ F, ∫ x, f x ∂(μ : Measure X) = ∫ x, f x ∂(ν : Measure X)) :
    ¬ @T2Space (ProbabilityMeasure X) (@fTopology X m F) := by
  intro ht2
  obtain ⟨U, V, hUo, hVo, hμU, hνV, hdisj⟩ := @t2_separation _ (@fTopology X m F) ht2 _ _ hne
  have heq : ∀ {W : Set (ProbabilityMeasure X)}, IsOpen[@fTopology X m F] W → (μ ∈ W ↔ ν ∈ W) :=
    fun {W} hW ↦ by induction hW with
      | basic _ hs =>
        obtain ⟨_, f, hf, _, _, rfl⟩ := hs; simp only [mem_fNeighborhood_iff, hint f hf]
      | univ => simp
      | inter _ _ _ _ ihs iht => exact ihs.and iht
      | sUnion S _ ih =>
        simp only [Set.mem_sUnion]; exact exists_congr fun s ↦ and_congr_right fun hs ↦ ih s hs
  exact Set.disjoint_left.mp hdisj ((heq hUo).mp hμU) hνV

/-! ### Part A: Dieudonné measure on `[0, ω₁]` and non-Hausdorff vague topologies -/

section DieudonneCounterexample

/-- The first uncountable ordinal `ω₁` realized as a well-ordered type. -/
abbrev Omega1 : Type := (Cardinal.aleph.{0} 1).ord.ToType

/-- The closed ordinal space `[0, ω₁]`, obtained by adjoining a top element `ω₁` to `ω₁`. -/
@[ext]
structure ClosedOrdinalOmega1 : Type where
  /-- The underlying element of `WithTop Omega1`. -/
  val : WithTop Omega1

/-- Canonical embedding of `Omega1` into `ClosedOrdinalOmega1`. -/
def ClosedOrdinalOmega1.some (x : Omega1) : ClosedOrdinalOmega1 := ⟨WithTop.some x⟩

@[simp] theorem ClosedOrdinalOmega1.val_some (x : Omega1) :
    (ClosedOrdinalOmega1.some x).val = WithTop.some x := rfl

noncomputable instance : CompleteLinearOrder ClosedOrdinalOmega1 :=
  let : Nonempty Omega1 :=
    Ordinal.nonempty_toType_iff.mpr Cardinal.isRegular_aleph_one.ord_pos.ne'
  let : OrderBot Omega1 := WellFoundedLT.toOrderBot Omega1
  let : ConditionallyCompleteLinearOrderBot Omega1 :=
    WellFoundedLT.conditionallyCompleteLinearOrderBot Omega1
  let : LinearOrder ClosedOrdinalOmega1 :=
    LinearOrder.lift' ClosedOrdinalOmega1.val fun a b h ↦ by cases a; cases b; cases h; rfl
  let : BoundedOrder ClosedOrdinalOmega1 :=
    { top := ⟨⊤⟩, bot := ⟨⊥⟩, le_top := fun a ↦ le_top (a := a.val),
      bot_le := fun a ↦ bot_le (a := a.val) }
  { __ := (inferInstance : LinearOrder ClosedOrdinalOmega1)
    __ := LinearOrder.toBiheytingAlgebra ClosedOrdinalOmega1
    sSup := fun s ↦ ⟨sSup (ClosedOrdinalOmega1.val '' s)⟩
    sInf := fun s ↦ ⟨sInf (ClosedOrdinalOmega1.val '' s)⟩
    top := ⟨⊤⟩, bot := ⟨⊥⟩, le_top := fun a ↦ le_top (a := a.val),
    bot_le := fun a ↦ bot_le (a := a.val)
    isLUB_sSup := fun s ↦ ⟨fun a ha ↦ (WithTop.isLUB_sSup _).1 (Set.mem_image_of_mem _ ha),
      fun b hb ↦ (WithTop.isLUB_sSup _).2 <| by rintro _ ⟨a, ha, rfl⟩; exact hb ha⟩
    isGLB_sInf := fun s ↦ ⟨fun a ha ↦ (WithTop.isGLB_sInf _).1 (Set.mem_image_of_mem _ ha),
      fun b hb ↦ (WithTop.isGLB_sInf _).2 <| by rintro _ ⟨a, ha, rfl⟩; exact hb ha⟩ }

@[simp] theorem ClosedOrdinalOmega1.val_top : (⊤ : ClosedOrdinalOmega1).val = ⊤ := rfl
@[simp] theorem ClosedOrdinalOmega1.some_le_some {x y : Omega1} :
    ClosedOrdinalOmega1.some x ≤ ClosedOrdinalOmega1.some y ↔ x ≤ y := WithTop.coe_le_coe
@[simp] theorem ClosedOrdinalOmega1.some_lt_some {x y : Omega1} :
    ClosedOrdinalOmega1.some x < ClosedOrdinalOmega1.some y ↔ x < y := WithTop.coe_lt_coe
theorem ClosedOrdinalOmega1.some_lt_top (x : Omega1) : ClosedOrdinalOmega1.some x < ⊤ :=
  WithTop.coe_lt_top x

theorem ClosedOrdinalOmega1.eq_top_or_exists_some (z : ClosedOrdinalOmega1) :
    z = ⊤ ∨ ∃ x : Omega1, z = ClosedOrdinalOmega1.some x := by
  cases h : z.val with
  | top => exact Or.inl (ClosedOrdinalOmega1.ext h)
  | coe x => exact Or.inr ⟨x, ClosedOrdinalOmega1.ext h⟩

theorem ClosedOrdinalOmega1.lt_top_iff_exists_some {z : ClosedOrdinalOmega1} :
    z < ⊤ ↔ ∃ x : Omega1, z = ClosedOrdinalOmega1.some x :=
  ⟨fun h ↦ (eq_top_or_exists_some z).elim (fun e ↦ (lt_irrefl _ (e ▸ h)).elim) id,
   fun ⟨x, hx⟩ ↦ hx ▸ some_lt_top x⟩

instance : Nontrivial ClosedOrdinalOmega1 :=
  let ⟨x⟩ := Ordinal.nonempty_toType_iff.mpr Cardinal.isRegular_aleph_one.ord_pos.ne'
  ⟨⟨ClosedOrdinalOmega1.some x, ⊤, (ClosedOrdinalOmega1.some_lt_top x).ne⟩⟩

noncomputable instance : TopologicalSpace ClosedOrdinalOmega1 := Preorder.topology _
instance : OrderTopology ClosedOrdinalOmega1 := ⟨rfl⟩
instance : CompactSpace ClosedOrdinalOmega1 := isCompact_univ_iff.mp
  ((Set.Icc_bot_top (α := ClosedOrdinalOmega1)) ▸
    ConditionallyCompleteLinearOrder.isCompact_Icc ⊥ ⊤)
instance : T2Space ClosedOrdinalOmega1 := inferInstance
instance : LocallyCompactSpace ClosedOrdinalOmega1 := inferInstance
noncomputable instance : MeasurableSpace ClosedOrdinalOmega1 := borel _
instance : BorelSpace ClosedOrdinalOmega1 := ⟨rfl⟩

/-- `ClosedOrdinalOmega1` is compact. -/
theorem compactSpace_closedOrdinalOmega1 : CompactSpace ClosedOrdinalOmega1 := inferInstance
/-- `ClosedOrdinalOmega1` is Hausdorff. -/
theorem t2Space_closedOrdinalOmega1 : T2Space ClosedOrdinalOmega1 := inferInstance
/-- `ClosedOrdinalOmega1` is locally compact. -/
theorem locallyCompactSpace_closedOrdinalOmega1 :
    LocallyCompactSpace ClosedOrdinalOmega1 := inferInstance
/-- `ClosedOrdinalOmega1` carries its Borel `σ`-algebra. -/
theorem borelSpace_closedOrdinalOmega1 : BorelSpace ClosedOrdinalOmega1 := inferInstance

/-- Uncountable cofinality of `ω₁`: every countable sequence in `Omega1` is bounded above. -/
theorem exists_upperBound_omega1 (u : ℕ → Omega1) : ∃ b : Omega1, ∀ n, u n ≤ b := by
  have hsup : ⨆ n, (Ordinal.ToType.mk.symm (u n)).1 < (Cardinal.aleph.{0} 1).ord :=
    lt_of_lt_of_eq (Ordinal.iSup_lt_omega_one fun n ↦
      lt_of_lt_of_eq (Ordinal.ToType.mk.symm (u n)).2 (Cardinal.ord_aleph 1))
      (Cardinal.ord_aleph 1).symm
  refine ⟨Ordinal.ToType.mk ⟨_, hsup⟩, fun n ↦ ?_⟩
  rw [← Ordinal.ToType.mk.apply_symm_apply (u n), OrderIso.le_iff_le]
  exact Ordinal.le_iSup (fun k ↦ (Ordinal.ToType.mk.symm (u k)).1) n

private lemma exists_strictUpperBound_omega1 (u : ℕ → Omega1) : ∃ b : Omega1, ∀ n, u n < b := by
  obtain ⟨b₀, hb₀⟩ := exists_upperBound_omega1 u
  have _ : NoMaxOrder Omega1 :=
    Cardinal.noMaxOrder (by simp : (ℵ₀ : Cardinal.{0}) ≤ Cardinal.aleph 1)
  obtain ⟨b, hb⟩ := exists_gt b₀; exact ⟨b, fun n ↦ lt_of_le_of_lt (hb₀ n) hb⟩

private lemma isEmbedding_some :
    @Topology.IsEmbedding Omega1 ClosedOrdinalOmega1 (Preorder.topology Omega1) inferInstance
      ClosedOrdinalOmega1.some := by
  let _ : TopologicalSpace Omega1 := Preorder.topology Omega1
  have _ : OrderTopology Omega1 := ⟨rfl⟩
  refine ⟨⟨le_antisymm ?_ (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_)⟩,
    fun _ _ h ↦ WithTop.coe_injective (congrArg ClosedOrdinalOmega1.val h)⟩
  · rw [← continuous_iff_le_induced, continuous_iff_continuousAt]
    refine fun x ↦ tendsto_order.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rcases ClosedOrdinalOmega1.eq_top_or_exists_some z with rfl | ⟨a, rfl⟩
      · exact (not_lt_of_ge le_top hz).elim
      · exact eventually_nhds_iff.mpr ⟨Set.Ioi a, fun _ h ↦ ClosedOrdinalOmega1.some_lt_some.mpr h,
          isOpen_Ioi, ClosedOrdinalOmega1.some_lt_some.mp hz⟩
    · rcases ClosedOrdinalOmega1.eq_top_or_exists_some z with rfl | ⟨a, rfl⟩
      · exact Eventually.of_forall ClosedOrdinalOmega1.some_lt_top
      · exact eventually_nhds_iff.mpr ⟨Set.Iio a, fun _ h ↦ ClosedOrdinalOmega1.some_lt_some.mpr h,
          isOpen_Iio, ClosedOrdinalOmega1.some_lt_some.mp hz⟩
  · rintro _ ⟨a, rfl | rfl⟩
    · rw [show Set.Ioi a = ClosedOrdinalOmega1.some ⁻¹' Set.Ioi (ClosedOrdinalOmega1.some a) from
        by ext; simp]; exact isOpen_induced isOpen_Ioi
    · rw [show Set.Iio a = ClosedOrdinalOmega1.some ⁻¹' Set.Iio (ClosedOrdinalOmega1.some a) from
        by ext; simp]; exact isOpen_induced isOpen_Iio

/-- A subset `C ⊆ Omega1` is a club (closed unbounded) set if it is closed in the order topology
on `Omega1` and cofinal in `Omega1`. -/
def IsClub (C : Set Omega1) : Prop :=
  @IsClosed Omega1 (Preorder.topology Omega1) C ∧ ∀ x : Omega1, ∃ y ∈ C, x ≤ y

theorem isClub_def (C : Set Omega1) :
    IsClub C = (@IsClosed Omega1 (Preorder.topology Omega1) C ∧ ∀ x : Omega1, ∃ y ∈ C, x ≤ y) := rfl

@[simp, grind =]
theorem isClub_iff (C : Set Omega1) :
    IsClub C ↔ @IsClosed Omega1 (Preorder.topology Omega1) C ∧ ∀ x : Omega1, ∃ y ∈ C, x ≤ y :=
  Iff.rfl

/-- `Set.univ` is a club in `Omega1`. -/
theorem isClub_univ : IsClub Set.univ :=
  ⟨@isClosed_univ Omega1 (Preorder.topology Omega1), fun x ↦ ⟨x, Set.mem_univ x, le_rfl⟩⟩

/-- Every upper ray `Set.Ici x` is a club in `Omega1`. -/
theorem isClub_Ici (x : Omega1) : IsClub (Set.Ici x) :=
  let _ : TopologicalSpace Omega1 := Preorder.topology Omega1
  have _ : OrderTopology Omega1 := ⟨rfl⟩
  ⟨isClosed_Ici, fun y ↦ ⟨max x y, le_max_left x y, le_max_right x y⟩⟩

/-- Every club in `Omega1` is nonempty. -/
theorem IsClub.nonempty {C : Set Omega1} (hC : IsClub C) : C.Nonempty :=
  let ⟨x₀⟩ := Ordinal.nonempty_toType_iff.mpr Cardinal.isRegular_aleph_one.ord_pos.ne'
  let ⟨y, hy, _⟩ := hC.2 x₀; ⟨y, hy⟩

/-- Countable intersections of club sets in `Omega1` are club sets. -/
theorem isClub_iInter {C : ℕ → Set Omega1} (hC : ∀ n, IsClub (C n)) : IsClub (⋂ n, C n) := by
  let _ : TopologicalSpace Omega1 := Preorder.topology Omega1
  refine ⟨isClosed_iInter fun n ↦ (hC n).1, fun x₀ ↦ ?_⟩
  choose step hstep_mem hstep_le using fun n a ↦ (hC n).2 a
  let seq : ℕ → Omega1 := Nat.rec (step 0 x₀) (fun m prev ↦ step (m + 1).unpair.1 prev)
  have hseq_mono : Monotone seq :=
    monotone_nat_of_le_succ fun m ↦ hstep_le (m + 1).unpair.1 (seq m)
  obtain ⟨b, hb⟩ := exists_upperBound_omega1 seq
  have hS_le : sSup (ClosedOrdinalOmega1.some '' Set.range seq) ≤ ClosedOrdinalOmega1.some b :=
    sSup_le <| by rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact ClosedOrdinalOmega1.some_le_some.mpr (hb m)
  obtain ⟨y, hy_eq⟩ := ClosedOrdinalOmega1.lt_top_iff_exists_some.mp
    (lt_of_le_of_lt hS_le (ClosedOrdinalOmega1.some_lt_top b))
  refine ⟨y, Set.mem_iInter.mpr fun n ↦ ?_, ?_⟩
  · have hT_lub : IsLUB (Set.range fun k ↦ ClosedOrdinalOmega1.some (seq (Nat.pair n (k + 1))))
        (ClosedOrdinalOmega1.some y) := ⟨by
      rintro _ ⟨k, rfl⟩; rw [← hy_eq]; exact le_sSup ⟨_, ⟨_, rfl⟩, rfl⟩,
      fun z hz ↦ by
        rw [← hy_eq]; refine sSup_le ?_; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact le_trans (ClosedOrdinalOmega1.some_le_some.mpr (hseq_mono
          (Nat.le_trans (Nat.le_succ k) (Nat.right_le_pair n (k + 1))))) (hz ⟨k, rfl⟩)⟩
    rw [← (hC n).1.closure_eq, isEmbedding_some.toIsInducing.closure_eq_preimage_closure_image]
    refine closure_mono ?_ (hT_lub.mem_closure (Set.range_nonempty _))
    rintro _ ⟨k, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m + 1 = Nat.pair n (k + 1) :=
      ⟨_, Nat.sub_add_cancel (Nat.le_trans (by omega) (Nat.right_le_pair n (k + 1)))⟩
    exact ⟨seq (m + 1), (by rw [hm, Nat.unpair_pair] : (m + 1).unpair.1 = n) ▸
      hstep_mem _ (seq m), by rw [hm]⟩
  · rw [← ClosedOrdinalOmega1.some_le_some, ← hy_eq]
    exact le_trans (ClosedOrdinalOmega1.some_le_some.mpr (hstep_le 0 x₀))
      (le_sSup ⟨seq 0, ⟨0, rfl⟩, rfl⟩)

private lemma isClosed_closedOrdinalOmega1_dichotomy {F : Set ClosedOrdinalOmega1}
    (hF : IsClosed F) :
    (∃ C, IsClub C ∧ ClosedOrdinalOmega1.some '' C ⊆ F) ∨
      (∃ C, IsClub C ∧ Disjoint (ClosedOrdinalOmega1.some '' C) F) := by
  let _ : TopologicalSpace Omega1 := Preorder.topology Omega1
  have hC_closed : IsClosed (ClosedOrdinalOmega1.some ⁻¹' F) :=
    hF.preimage isEmbedding_some.continuous
  by_cases hunb : ∀ x : Omega1, ∃ y ∈ ClosedOrdinalOmega1.some ⁻¹' F, x ≤ y
  · exact Or.inl ⟨ClosedOrdinalOmega1.some ⁻¹' F, ⟨hC_closed, hunb⟩,
      Set.image_preimage_subset ClosedOrdinalOmega1.some F⟩
  · push Not at hunb; obtain ⟨x₀, hx₀⟩ := hunb
    refine Or.inr ⟨Set.Ici x₀, isClub_Ici x₀, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hyF; exact (not_le_of_gt (hx₀ y hyF)) hy

lemma not_club_subset_and_disjoint {A : Set ClosedOrdinalOmega1} {C₁ C₂ : Set Omega1}
    (hC₁ : IsClub C₁) (hC₂ : IsClub C₂) (hsub : ClosedOrdinalOmega1.some '' C₁ ⊆ A)
    (hdisj : Disjoint (ClosedOrdinalOmega1.some '' C₂) A) : False := by
  let D : ℕ → Set Omega1 := fun n ↦ if n = 0 then C₁ else C₂
  have hD : ∀ n, IsClub (D n) := fun n ↦ by dsimp [D]; split_ifs <;> assumption
  obtain ⟨x, hx⟩ := (isClub_iInter hD).nonempty; rw [Set.mem_iInter] at hx
  exact Set.disjoint_left.mp hdisj
    ⟨x, by simpa [D] using hx 1, rfl⟩ (hsub ⟨x, by simpa [D] using hx 0, rfl⟩)

lemma measurableSet_clubMeasurableSet {A : Set ClosedOrdinalOmega1}
    (hA : MeasurableSet A) :
    (∃ C, IsClub C ∧ ClosedOrdinalOmega1.some '' C ⊆ A) ∨
      (∃ C, IsClub C ∧ Disjoint (ClosedOrdinalOmega1.some '' C) A) := by
  let ℳ : MeasurableSpace ClosedOrdinalOmega1 :=
    { MeasurableSet' := fun S ↦ (∃ C, IsClub C ∧ ClosedOrdinalOmega1.some '' C ⊆ S) ∨
        (∃ C, IsClub C ∧ Disjoint (ClosedOrdinalOmega1.some '' C) S)
      measurableSet_empty := Or.inr ⟨Set.univ, isClub_univ, disjoint_empty _⟩
      measurableSet_compl := fun S hS ↦ hS.elim
        (fun ⟨C, hC, hs⟩ ↦ Or.inr ⟨C, hC, Set.disjoint_compl_right_iff_subset.mpr hs⟩)
        fun ⟨C, hC, hd⟩ ↦ Or.inl ⟨C, hC, Set.disjoint_compl_right_iff_subset.mp (by simpa using hd)⟩
      measurableSet_iUnion := fun f hf ↦ (Classical.em (∃ n, ∃ C, IsClub C ∧
        ClosedOrdinalOmega1.some '' C ⊆ f n)).elim
        (fun ⟨n, C, hC, hs⟩ ↦ Or.inl ⟨C, hC, hs.trans (Set.subset_iUnion f n)⟩)
        fun hex ↦ by
          choose C hC hC_disj using fun n ↦ (hf n).resolve_left fun h ↦ hex ⟨n, h⟩
          exact Or.inr ⟨⋂ n, C n, isClub_iInter hC, Set.disjoint_iUnion_right.mpr fun n ↦
            (hC_disj n).mono_left (Set.image_mono (Set.iInter_subset C n))⟩ }
  exact MeasurableSpace.generateFrom_le (m := ℳ)
    (fun _ hF ↦ isClosed_closedOrdinalOmega1_dichotomy hF) A
    (by rwa [← borel_eq_generateFrom_isClosed])

/-- The Dieudonné probability measure on `ClosedOrdinalOmega1 = [0, ω₁]`. -/
noncomputable def dieudonneProba : ProbabilityMeasure ClosedOrdinalOmega1 := by
  classical
  let m : (A : Set ClosedOrdinalOmega1) → MeasurableSet A → ℝ≥0∞ :=
    fun A _ ↦ if ∃ C, IsClub C ∧ ClosedOrdinalOmega1.some '' C ⊆ A then 1 else 0
  have hempty : m ∅ MeasurableSet.empty = 0 :=
    ite_eq_right_iff.mpr fun ⟨C, hC, hsub⟩ ↦
      let ⟨x, hx⟩ := hC.nonempty; (hsub ⟨x, hx, rfl⟩).elim
  have hadd : ∀ (f : ℕ → Set ClosedOrdinalOmega1) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) →
      m (⋃ n, f n) (MeasurableSet.iUnion hf) = ∑' n, m (f n) (hf n) := by
    intro f hf hpair
    dsimp only [m]
    by_cases hex : ∃ n, ∃ C, IsClub C ∧ ClosedOrdinalOmega1.some '' C ⊆ f n
    · obtain ⟨n₀, C₀, hC₀, hsub₀⟩ := hex
      rw [ite_eq_left_iff.mpr fun h ↦
        (h ⟨C₀, hC₀, hsub₀.trans (Set.subset_iUnion f n₀)⟩).elim, tsum_eq_single n₀]
      · exact (ite_eq_left_iff.mpr fun h ↦ (h ⟨C₀, hC₀, hsub₀⟩).elim).symm
      · exact fun n hn ↦ ite_eq_right_iff.mpr fun ⟨C, hC, hsub⟩ ↦
          (not_club_subset_and_disjoint hC₀ hC hsub₀ ((hpair hn).mono_left hsub)).elim
    · choose C hC hC_disj using
        fun n ↦ (measurableSet_clubMeasurableSet (hf n)).resolve_left fun h ↦ hex ⟨n, h⟩
      have hterm : ∀ n, (if ∃ C, IsClub C ∧ ClosedOrdinalOmega1.some '' C ⊆ f n
          then (1 : ℝ≥0∞) else 0) = 0 := fun n ↦ ite_eq_right_iff.mpr fun h ↦ (hex ⟨n, h⟩).elim
      simp only [hterm, tsum_zero, ite_eq_right_iff]
      rintro ⟨C', hC', hsub'⟩
      exact (not_club_subset_and_disjoint hC' (isClub_iInter hC) hsub'
        (Set.disjoint_iUnion_right.mpr fun n ↦
          (hC_disj n).mono_left (Set.image_mono (Set.iInter_subset C n)))).elim
  let μ := Measure.ofMeasurable m hempty hadd
  have huniv : μ Set.univ = 1 := by
    dsimp only [μ]; rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
    exact ite_eq_left_iff.mpr fun h ↦ (h ⟨Set.univ, isClub_univ, Set.subset_univ _⟩).elim
  exact ⟨μ, ⟨huniv⟩⟩

private lemma dieudonneProba_eq_zero_of_disjoint {A : Set ClosedOrdinalOmega1}
    (hA : MeasurableSet A) {C : Set Omega1} (hC : IsClub C)
    (hdisj : Disjoint (ClosedOrdinalOmega1.some '' C) A) :
    (dieudonneProba : Measure ClosedOrdinalOmega1) A = 0 := by
  classical
  have hdef : (dieudonneProba : Measure ClosedOrdinalOmega1) =
      Measure.ofMeasurable
        (fun S _ ↦ if ∃ C', IsClub C' ∧ ClosedOrdinalOmega1.some '' C' ⊆ S then (1 : ℝ≥0∞) else 0)
        (ite_eq_right_iff.mpr fun ⟨C', hC', hsub'⟩ ↦
          let ⟨x, hx⟩ := hC'.nonempty; (hsub' ⟨x, hx, rfl⟩).elim)
        (fun f hf hpair ↦ by
          by_cases hex : ∃ n, ∃ C', IsClub C' ∧ ClosedOrdinalOmega1.some '' C' ⊆ f n
          · obtain ⟨n₀, C₀, hC₀, hsub₀⟩ := hex
            rw [ite_eq_left_iff.mpr fun h ↦
              (h ⟨C₀, hC₀, hsub₀.trans (Set.subset_iUnion f n₀)⟩).elim, tsum_eq_single n₀]
            · exact (ite_eq_left_iff.mpr fun h ↦ (h ⟨C₀, hC₀, hsub₀⟩).elim).symm
            · exact fun n hn ↦ ite_eq_right_iff.mpr fun ⟨C', hC', hsub'⟩ ↦
                (not_club_subset_and_disjoint hC₀ hC' hsub₀ ((hpair hn).mono_left hsub')).elim
          · choose C' hC' hC_disj using
              fun n ↦ (measurableSet_clubMeasurableSet (hf n)).resolve_left fun h ↦ hex ⟨n, h⟩
            have hterm : ∀ n, (if ∃ C', IsClub C' ∧ ClosedOrdinalOmega1.some '' C' ⊆ f n
                then (1 : ℝ≥0∞) else 0) = 0 :=
              fun n ↦ ite_eq_right_iff.mpr fun h ↦ (hex ⟨n, h⟩).elim
            simp only [hterm, tsum_zero, ite_eq_right_iff]
            rintro ⟨C'', hC'', hsub''⟩
            exact (not_club_subset_and_disjoint hC'' (isClub_iInter hC') hsub''
              (Set.disjoint_iUnion_right.mpr fun n ↦
                (hC_disj n).mono_left (Set.image_mono (Set.iInter_subset C' n)))).elim) := rfl
  rw [hdef, Measure.ofMeasurable_apply _ hA, ite_eq_right_iff]
  rintro ⟨C', hC', hsub'⟩; exact (not_club_subset_and_disjoint hC' hC hsub' hdisj).elim

/-- The Dieudonné probability measure assigns measure `0` to `{⊤}`. -/
theorem dieudonneProba_apply_singleton_top :
    (dieudonneProba : Measure ClosedOrdinalOmega1) {⊤} = 0 :=
  dieudonneProba_eq_zero_of_disjoint (measurableSet_singleton ⊤) isClub_univ
    (Set.disjoint_singleton_right.mpr fun ⟨x, _, h⟩ ↦ (ClosedOrdinalOmega1.some_lt_top x).ne h)

/-- The Dieudonné probability measure is distinct from `diracProba ⊤`. -/
theorem dieudonneProba_ne_diracTop :
    dieudonneProba ≠ diracProba (⊤ : ClosedOrdinalOmega1) := by
  intro h
  have htop : (dieudonneProba : Measure ClosedOrdinalOmega1) {⊤} =
      (diracProba (⊤ : ClosedOrdinalOmega1) : Measure ClosedOrdinalOmega1) {⊤} := by rw [h]
  rw [dieudonneProba_apply_singleton_top, diracProba_toMeasure_apply_of_mem (Set.mem_singleton ⊤)]
    at htop
  exact zero_ne_one htop

/-- Every continuous real-valued function on `[0, ω₁]` is eventually constant below `ω₁`. -/
theorem exists_Ici_eq_top_of_continuous {f : ClosedOrdinalOmega1 → ℝ} (hf : Continuous f) :
    ∃ x₀ : Omega1, ∀ y : Omega1, x₀ ≤ y → f (ClosedOrdinalOmega1.some y) = f ⊤ := by
  have hmem : ∀ n : ℕ, ∃ x : Omega1,
      ∀ y : Omega1, x < y → |f (ClosedOrdinalOmega1.some y) - f ⊤| < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨z, hz_lt, hz_sub⟩ := nhds_top_basis.mem_iff.mp
      (((Metric.isOpen_ball (x := f ⊤) (ε := 1 / ((n : ℝ) + 1))).preimage hf).mem_nhds
        (Metric.mem_ball_self (by positivity)))
    obtain ⟨x, rfl⟩ := ClosedOrdinalOmega1.lt_top_iff_exists_some.mp hz_lt
    exact ⟨x, fun y hy ↦ by
      simpa [Real.dist_eq] using hz_sub (ClosedOrdinalOmega1.some_lt_some.mpr hy)⟩
  choose x hx using hmem; obtain ⟨x₀, hx₀⟩ := exists_strictUpperBound_omega1 x
  refine ⟨x₀, fun y hy ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hε
      by linarith [hx n y (lt_of_lt_of_le (hx₀ n) hy)]) (abs_nonneg _)))⟩

/-- Every continuous function on `[0, ω₁]` has equal integrals under `dieudonneProba` and
`diracProba ⊤`. -/
theorem integral_dieudonneProba_eq_integral_diracTop
    {f : ClosedOrdinalOmega1 → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(dieudonneProba : Measure ClosedOrdinalOmega1) =
      ∫ x, f x ∂(diracProba (⊤ : ClosedOrdinalOmega1) : Measure ClosedOrdinalOmega1) := by
  obtain ⟨x₀, hx₀⟩ := exists_Ici_eq_top_of_continuous hf
  have hnull :
      (dieudonneProba : Measure ClosedOrdinalOmega1) (Set.Iio (ClosedOrdinalOmega1.some x₀)) =
        0 := by
    refine dieudonneProba_eq_zero_of_disjoint measurableSet_Iio (isClub_Ici x₀)
      (Set.disjoint_left.mpr ?_)
    rintro _ ⟨y, hy, rfl⟩ hlt; exact (not_le_of_gt (ClosedOrdinalOmega1.some_lt_some.mp hlt)) hy
  have hae : f =ᵐ[(dieudonneProba : Measure ClosedOrdinalOmega1)] fun _ ↦ f ⊤ := by
    rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null (fun z hz ↦ ?_) hnull
    by_contra hz_not; rw [Set.mem_Iio, not_lt] at hz_not
    rcases ClosedOrdinalOmega1.eq_top_or_exists_some z with rfl | ⟨y, rfl⟩
    · exact hz rfl
    · exact hz (hx₀ y (ClosedOrdinalOmega1.some_le_some.mp hz_not))
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul,
    show (diracProba (⊤ : ClosedOrdinalOmega1) : Measure ClosedOrdinalOmega1) = Measure.dirac ⊤
      from Measure.ext fun A hA ↦
        (diracProba_toMeasure_apply' ⊤ hA).trans (Measure.dirac_apply' ⊤ hA).symm,
    integral_dirac' f ⊤ hf.stronglyMeasurable]

/-- Disproof of Lemma 4.4 (`\label{lem6}`, Type-I vague topology) on `ClosedOrdinalOmega1`. -/
theorem not_t2Space_vagueI_closedOrdinalOmega1 :
    ¬ @T2Space (ProbabilityMeasure ClosedOrdinalOmega1) (vagueI ClosedOrdinalOmega1) :=
  not_t2Space_fTopology_of_integral_eq dieudonneProba_ne_diracTop
    fun _ hf ↦ integral_dieudonneProba_eq_integral_diracTop hf.1

/-- Disproof of Lemma 4.4 (`\label{lem6}`, Type-II vague topology) on `ClosedOrdinalOmega1`. -/
theorem not_t2Space_vagueII_closedOrdinalOmega1 :
    ¬ @T2Space (ProbabilityMeasure ClosedOrdinalOmega1) (vagueII ClosedOrdinalOmega1) :=
  not_t2Space_fTopology_of_integral_eq dieudonneProba_ne_diracTop
    fun _ hf ↦ integral_dieudonneProba_eq_integral_diracTop hf.1

/-- Disproof of Lemma 4.4 (`\label{lem6}`, Type-I weak topology) on `ClosedOrdinalOmega1`. -/
theorem not_t2Space_weakI_closedOrdinalOmega1 :
    ¬ @T2Space (ProbabilityMeasure ClosedOrdinalOmega1) (weakI ClosedOrdinalOmega1) :=
  not_t2Space_fTopology_of_integral_eq dieudonneProba_ne_diracTop
    fun _ hf ↦ integral_dieudonneProba_eq_integral_diracTop hf.1

end DieudonneCounterexample

/-! ### Part B: Unrestricted Lemma 4.7 (`\label{lem8}`) without separation or LCH assumptions -/

section UnrestrictedSecondCountability

private lemma secondCountableTopology_of_countable_compact_t2_aux
    (Y : Type*) [τ₀ : TopologicalSpace Y] [hcomp₀ : CompactSpace Y] [T2Space Y] [Countable Y] :
    SecondCountableTopology Y := by
  classical
  have hsep_ex : ∀ p : Y × Y, ∃ U V : Set Y, IsOpen[τ₀] U ∧ IsOpen[τ₀] V ∧
      (p.1 ≠ p.2 → p.1 ∈ U ∧ p.2 ∈ V ∧ Disjoint U V) := fun p ↦
    (em (p.1 ≠ p.2)).elim (fun hp ↦ let ⟨U, V, hUo, hVo, h1, h2, hd⟩ := t2_separation hp
      ⟨U, V, hUo, hVo, fun _ ↦ ⟨h1, h2, hd⟩⟩)
      fun hp ↦ ⟨∅, ∅, @isOpen_empty Y τ₀, @isOpen_empty Y τ₀, fun h ↦ (hp h).elim⟩
  choose sepU sepV hsepU_open hsepV_open hsep_prop using hsep_ex
  let 𝒮 : Set (Set Y) := Set.range sepU ∪ Set.range sepV
  let τ : TopologicalSpace Y := TopologicalSpace.generateFrom 𝒮
  have hle : τ₀ ≤ τ := TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr <| by
    rintro U (⟨p, rfl⟩ | ⟨p, rfl⟩) <;> [exact hsepU_open p; exact hsepV_open p]
  have ht2_τ : @T2Space Y τ := ⟨fun {a b} hab ↦ by
    obtain ⟨h1, h2, hdisj⟩ := hsep_prop (a, b) hab
    exact ⟨sepU (a, b), sepV (a, b), TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨_, rfl⟩),
      TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨_, rfl⟩), h1, h2, hdisj⟩⟩
  let e : @Homeomorph Y Y τ₀ τ := @Continuous.homeoOfEquivCompactToT2 Y Y τ₀ τ hcomp₀ ht2_τ
    (Equiv.refl Y) (continuous_id_of_le hle)
  refine @SecondCountableTopology.mk Y τ₀
    ⟨𝒮, (Set.countable_range sepU).union (Set.countable_range sepV), le_antisymm hle fun U hU ↦ ?_⟩
  have himg : IsOpen[τ] (e '' U) := (@Homeomorph.isOpen_image Y Y τ₀ τ e U).mpr hU
  have himg_eq : e '' U = U := Set.image_id U; rwa [himg_eq] at himg

private lemma exists_countable_dense_of_countable_elementaryEvents
    (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable)
    {F : Set (X → ℝ)} (hF : F ⊆ zeroAtInftyRealSet X) :
    ∃ ℱ₀ : Set (X → ℝ), ℱ₀.Countable ∧ ℱ₀ ⊆ F ∧
      ∀ f ∈ F, ∀ δ : ℝ, 0 < δ → ∃ h ∈ ℱ₀, ∀ x : X, |h x - f x| ≤ δ := by
  classical
  let Φ : Option X → (zeroAtInftyRealSet X → ℝ) := fun o f ↦
    match o with | none => 0 | some x => f.1 x
  let Y : Type _ := Set.range Φ
  have hΦ_cont : Continuous (fun x : X ↦ Φ (some x)) := continuous_pi fun f ↦ f.2.1
  have hY_comp : CompactSpace Y := by
    rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
    intro ι U hUo hUcov
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ (⟨0, none, rfl⟩ : Y)))
    obtain ⟨W, hWo, hU₀⟩ := isOpen_induced_iff.mp (hUo i₀)
    obtain ⟨s, V, hV, hsW⟩ := isOpen_pi_iff.mp hWo 0 (by rw [← hU₀] at hi₀; exact hi₀)
    choose! ε hε_pos hε_ball using fun (f : zeroAtInftyRealSet X) (hf : f ∈ s) ↦
      Metric.isOpen_iff.mp (hV f hf).1 0 (hV f hf).2
    let K : Set X := ⋃ f ∈ s, f.1 ⁻¹' (Set.Iic (-ε f) ∪ Set.Ici (ε f))
    obtain ⟨t, ht⟩ := ((s.finite_toSet.isCompact_biUnion fun f hf ↦ f.2.2 (ε f)
      (hε_pos f hf)).image (hΦ_cont.subtype_mk _ : Continuous fun x ↦
        (⟨Φ (some x), some x, rfl⟩ : Y))).elim_finite_subcover U hUo fun z _ ↦
          hUcov (Set.mem_univ z)
    refine ⟨insert i₀ t, fun ⟨_, o, rfl⟩ _ ↦ ?_⟩
    rcases o with _ | x
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hi₀⟩
    · by_cases hxK : x ∈ K
      · obtain ⟨i, hit, hi⟩ := Set.mem_iUnion₂.mp (ht ⟨x, hxK, rfl⟩)
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit, hi⟩
      · refine Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, ?_⟩
        rw [← hU₀]; refine hsW (Set.mem_pi.mpr fun f hf ↦ hε_ball f hf ?_)
        have hnot : ¬ (f.1 x ≤ -ε f ∨ ε f ≤ f.1 x) :=
          fun h ↦ hxK (Set.mem_iUnion₂.mpr ⟨f, hf, h⟩)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; push Not at hnot; exact hnot
  have hY_count : Countable Y := by
    let Y₀ := {y : Y // y.1 ≠ 0}
    have hex_atom : ∀ y : Y₀, ∃ M : Set X, M ⊆ {x : X | Φ (some x) = y.1.1} ∧
        IsNonemptyElementaryEvent X M := fun y ↦ by
      let E : Set X := {x : X | Φ (some x) = y.1.1}
      have hE_ne : E.Nonempty := by
        obtain ⟨o, ho⟩ :=
          y.1.2; cases o with | none => exact (y.2 ho.symm).elim | some x => exact ⟨x, ho⟩
      have hE_closed : IsClosed E := isClosed_singleton.preimage hΦ_cont
      obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp y.2
      have hE_comp : IsCompact E :=
        (f₀.2.2 |y.1.1 f₀| (abs_pos.mpr hf₀)).of_isClosed_subset hE_closed fun x hx ↦ by
          have hfx : f₀.1 x = y.1.1 f₀ := congrFun hx f₀
          rw [Set.mem_preimage, hfx, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
          exact (le_total 0 (y.1.1 f₀)).elim (fun hp ↦ Or.inr (abs_of_nonneg hp).le)
            fun hn ↦ Or.inl (by rw [abs_of_nonpos hn, neg_neg])
      obtain ⟨M, hME, hMmin⟩ := zorn_superset_nonempty
        {S : Set X | S ⊆ E ∧ IsClosed S ∧ S.Nonempty}
        (fun c hcS hc_ch ⟨S₀, hS₀⟩ ↦ ⟨⋂₀ c, ⟨(Set.sInter_subset_of_mem hS₀).trans (hcS hS₀).1,
          isClosed_sInter fun S hS ↦ (hcS hS).2.1,
          @IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed _ _ c ⟨⟨S₀, hS₀⟩⟩
            (fun A hA B hB ↦ (hc_ch.total hA hB).elim
              (fun h ↦ ⟨A, hA, le_rfl, h⟩) (fun h ↦ ⟨B, hB, h, le_rfl⟩))
            (fun S hS ↦ (hcS hS).2.2)
            (fun S hS ↦ hE_comp.of_isClosed_subset (hcS hS).2.1 (hcS hS).1)
            (fun S hS ↦ (hcS hS).2.1)⟩, fun S hS ↦ Set.sInter_subset_of_mem hS⟩)
        E ⟨Set.Subset.rfl, hE_closed, hE_ne⟩
      have hsplit : ∀ B : Set X, MeasurableSet B → M ⊆ B ∨ Disjoint M B := fun B hB ↦ by
        have hB' : MeasurableSet[borel X] B := by rwa [← ‹BorelSpace X›.measurable_eq]
        refine MeasurableSpace.generateFrom_induction {U : Set X | IsOpen U}
          (fun s _ ↦ M ⊆ s ∨ Disjoint M s) (fun U hUo _ ↦ ?_) (Or.inr (disjoint_empty M))
          (fun _ _ h ↦ h.elim (fun hs ↦ Or.inr (Set.disjoint_compl_right_iff_subset.mpr hs))
            fun hd ↦ Or.inl (Set.disjoint_compl_right_iff_subset.mp (by simpa using hd)))
          (fun f _ ih ↦ ?_) B hB'
        · by_cases hne : (M \ U).Nonempty
          · exact Or.inr (Set.disjoint_left.mpr fun x hxM hxU ↦ (hMmin.le_of_le
              ⟨Set.sdiff_subset.trans hME, hMmin.prop.2.1.inter hUo.isClosed_compl, hne⟩
              Set.sdiff_subset hxM).2 hxU)
          · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne; exact Or.inl hne
        · by_cases hex : ∃ n, M ⊆ f n
          · obtain ⟨n, hn⟩ := hex; exact Or.inl (hn.trans (Set.subset_iUnion f n))
          · exact Or.inr (Set.disjoint_iUnion_right.mpr fun n ↦
              (ih n).resolve_left fun h ↦ hex ⟨n, h⟩)
      exact ⟨M, hME, hMmin.prop.2.2, hMmin.prop.2.1.measurableSet, fun B hBm hBM hBne ↦
        (hsplit B hBm).elim (fun hs ↦ Set.Subset.antisymm hBM hs)
          fun hd ↦ let ⟨x, hx⟩ := hBne; (Set.disjoint_left.mp hd (hBM hx) hx).elim⟩
    choose M hME hMatom using hex_atom
    have hM_inj : Function.Injective M := fun y₁ y₂ hM ↦ by
      obtain ⟨x, hx₁⟩ := (hMatom y₁).1
      exact Subtype.ext (Subtype.ext ((hME y₁ hx₁).symm.trans (hME y₂ (hM ▸ hx₁))))
    have _ : Countable {A : Set X | IsElementaryEvent X A} := hc.to_subtype
    have hY₀_count : Countable Y₀ := Function.Injective.countable
      (f := fun y : Y₀ ↦ (⟨M y, (hMatom y).2⟩ : {A : Set X | IsElementaryEvent X A}))
      fun y₁ y₂ h ↦ hM_inj (congrArg Subtype.val h)
    exact Countable.of_equiv (Option Y₀)
      { toFun := fun o ↦ match o with | none => ⟨0, none, rfl⟩ | some y => y.1
        invFun := fun y ↦ if hy : y.1 = 0 then none else some ⟨y, hy⟩
        left_inv := fun o ↦ by cases o with | none => simp | some y => simp [y.2]
        right_inv := fun y ↦ by
          dsimp only
          split_ifs with hy
          · exact Subtype.ext hy.symm
          · rfl }
  have hY_sc : SecondCountableTopology Y := secondCountableTopology_of_countable_compact_t2_aux Y
  let ψ : ↥F → C(Y, ℝ) := fun f ↦ ContinuousMap.mk
    (fun y : Y ↦ y.1 (⟨f.1, hF f.2⟩ : zeroAtInftyRealSet X))
    ((continuous_apply (⟨f.1, hF f.2⟩ : zeroAtInftyRealSet X)).comp continuous_subtype_val)
  obtain ⟨𝒟, h𝒟_count, h𝒟_dense⟩ := TopologicalSpace.exists_countable_dense (Set.range ψ)
  have _ : Countable 𝒟 := h𝒟_count.to_subtype
  choose g hg using fun d : 𝒟 ↦ d.1.2; let g₀ : 𝒟 → (X → ℝ) := fun d ↦ (g d).1
  refine ⟨Set.range g₀, Set.countable_range g₀, Set.range_subset_iff.mpr fun d ↦ (g d).2,
    fun f hf δ hδ ↦ ?_⟩
  let fY : C(Y, ℝ) := ψ ⟨f, hf⟩
  have hnhds : {φ : C(Y, ℝ) | ∀ y : Y, dist (fY y) (φ y) < δ} ∈ 𝓝 fY :=
    Metric.tendstoUniformly_iff.mp (ContinuousMap.tendsto_iff_tendstoUniformly.mp tendsto_id) δ hδ
  obtain ⟨d, hd_𝒟, hd_mem⟩ := h𝒟_dense.inter_nhds_nonempty
    (continuous_subtype_val.continuousAt (x := (⟨fY, ⟨⟨f, hf⟩, rfl⟩⟩ : Set.range ψ)) hnhds)
  refine ⟨g₀ ⟨d, hd_𝒟⟩, ⟨⟨d, hd_𝒟⟩, rfl⟩, fun x ↦ ?_⟩
  have hdist := hd_mem ⟨Φ (some x), ⟨some x, rfl⟩⟩
  have h1 : d.1 ⟨Φ (some x), ⟨some x, rfl⟩⟩ = g₀ ⟨d, hd_𝒟⟩ x := by rw [← hg ⟨d, hd_𝒟⟩]; rfl
  rw [h1, Real.dist_eq, abs_sub_comm] at hdist; exact hdist.le

private lemma secondCountableTopology_fTopology_of_countable_dense
    (X : Type*) [MeasurableSpace X] {F : Set (X → ℝ)}
    (hF_bm : F ⊆ boundedMeasurableRealSet X)
    (happrox : ∃ ℱ₀ : Set (X → ℝ), ℱ₀.Countable ∧ ℱ₀ ⊆ F ∧
      ∀ f ∈ F, ∀ δ : ℝ, 0 < δ → ∃ h ∈ ℱ₀, ∀ x : X, |h x - f x| ≤ δ) :
    @SecondCountableTopology (ProbabilityMeasure X) (fTopology X F) := by
  obtain ⟨ℱ₀, hℱ₀_count, hℱ₀_sub, hℱ₀_approx⟩ := happrox
  let strip : (X → ℝ) × ℚ × ℚ → Set (ProbabilityMeasure X) := fun t ↦
    {μ : ProbabilityMeasure X |
      (t.2.1 : ℝ) < ∫ x, t.1 x ∂(μ : Measure X) ∧ ∫ x, t.1 x ∂(μ : Measure X) < (t.2.2 : ℝ)}
  let ℬ₀ : Set (Set (ProbabilityMeasure X)) := strip '' (ℱ₀ ×ˢ (Set.univ ×ˢ Set.univ))
  have heq : fTopology X F = TopologicalSpace.generateFrom ℬ₀ := by
    apply le_antisymm
    · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨⟨h, p, q⟩, ⟨hh, -, -⟩, rfl⟩
      have hcont : Continuous[fTopology X F, inferInstance]
          (fun μ : ProbabilityMeasure X ↦ ∫ x, h x ∂(μ : Measure X)) :=
        (@continuous_iff_continuousAt _ _ (fTopology X F) _).mpr fun μ ↦
          (tendsto_fTopology_iff.mp (tendsto_id : Tendsto id (@nhds _ (fTopology X F) μ)
            (@nhds _ (fTopology X F) μ))) h (hℱ₀_sub hh)
      have hpre : strip (h, p, q) = (fun μ : ProbabilityMeasure X ↦ ∫ x, h x ∂(μ : Measure X)) ⁻¹'
          Set.Ioo (p : ℝ) (q : ℝ) := by ext μ; simp [strip, Set.mem_Ioo]
      change IsOpen[fTopology X F] (strip (h, p, q)); rw [hpre]
      exact @Continuous.isOpen_preimage (ProbabilityMeasure X) ℝ (fTopology X F) _ _ hcont _
        isOpen_Ioo
    · rw [fTopology_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨ν, f, hf, ε, hε, rfl⟩
      change IsOpen[TopologicalSpace.generateFrom ℬ₀] (fNeighborhood ν f ε)
      rw [@isOpen_iff_mem_nhds _ (TopologicalSpace.generateFrom ℬ₀)]
      intro ρ hρ; rw [mem_fNeighborhood_iff] at hρ
      let r : ℝ := ε - |∫ x, f x ∂(ρ : Measure X) - ∫ x, f x ∂(ν : Measure X)|
      have hr : 0 < r := sub_pos.mpr hρ
      obtain ⟨h, hh, hhf⟩ := hℱ₀_approx f hf (r / 8) (by positivity)
      have hint (μ : ProbabilityMeasure X) :
          |∫ x, h x ∂(μ : Measure X) - ∫ x, f x ∂(μ : Measure X)| ≤ r / 8 := by
        have hi1 := integrable_of_mem_boundedMeasurableRealSet (hF_bm (hℱ₀_sub hh)) (μ : Measure X)
        have hi2 := integrable_of_mem_boundedMeasurableRealSet (hF_bm hf) (μ : Measure X)
        rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans ((integral_mono (hi1.sub hi2).norm
          (integrable_const _) fun x ↦ by simpa [Real.norm_eq_abs] using hhf x).trans_eq (by simp))
      obtain ⟨p, _, hp⟩ := exists_rat_btwn (sub_lt_self (∫ x, h x ∂(ρ : Measure X))
        (by positivity : (0 : ℝ) < r / 4))
      obtain ⟨q, hq, _⟩ := exists_rat_btwn (lt_add_of_pos_right (∫ x, h x ∂(ρ : Measure X))
        (by positivity : (0 : ℝ) < r / 4))
      refine @Filter.mem_of_superset _ _ (strip (h, p, q)) _
        (@IsOpen.mem_nhds _ (TopologicalSpace.generateFrom ℬ₀) _ _
          (TopologicalSpace.isOpen_generateFrom_of_mem
            ⟨(h, p, q), ⟨hh, Set.mem_univ p, Set.mem_univ q⟩, rfl⟩) ⟨hp, hq⟩) ?_
      intro μ ⟨hμp, hμq⟩; rw [mem_fNeighborhood_iff]
      have hμρ : |∫ x, h x ∂(μ : Measure X) - ∫ x, h x ∂(ρ : Measure X)| < r / 4 :=
        abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have h4 : |∫ x, f x ∂(μ : Measure X) - ∫ x, h x ∂(μ : Measure X)| ≤ r / 8 :=
        abs_sub_comm (∫ x, f x ∂(μ : Measure X)) _ ▸ hint μ
      linarith [abs_sub_le (∫ x, f x ∂(μ : Measure X)) (∫ x, h x ∂(μ : Measure X))
        (∫ x, f x ∂(ν : Measure X)),
        abs_sub_le (∫ x, h x ∂(μ : Measure X)) (∫ x, h x ∂(ρ : Measure X))
          (∫ x, f x ∂(ν : Measure X)),
        abs_sub_le (∫ x, h x ∂(ρ : Measure X)) (∫ x, f x ∂(ρ : Measure X))
          (∫ x, f x ∂(ν : Measure X)),
        hint ρ, show |∫ x, f x ∂(ρ : Measure X) - ∫ x, f x ∂(ν : Measure X)| = ε - r from by
          dsimp [r]; ring]
  exact @SecondCountableTopology.mk (ProbabilityMeasure X) (fTopology X F)
    ⟨ℬ₀, (hℱ₀_count.prod (Set.countable_univ.prod Set.countable_univ)).image strip, heq⟩

private lemma secondCountableTopology_vague_of_subset
    (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable)
    {F : Set (X → ℝ)} (hF : F ⊆ zeroAtInftyRealSet X) :
    @SecondCountableTopology (ProbabilityMeasure X) (fTopology X F) :=
  secondCountableTopology_fTopology_of_countable_dense X
    (hF.trans ((zeroAtInftyRealSet_subset_boundedContinuousRealSet X).trans
      (boundedContinuousRealSet_subset_boundedMeasurableRealSet X)))
    (exists_countable_dense_of_countable_elementaryEvents X hc hF)

/-- Unrestricted Lemma 4.7 (`\label{lem8}`): second-countability of `vagueI`. -/
theorem secondCountableTopology_vagueI_of_countable_elementaryEvents
    (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable) :
    @SecondCountableTopology (ProbabilityMeasure X) (vagueI X) :=
  secondCountableTopology_vague_of_subset X hc
    (compactSupportRealSet_subset_zeroAtInftyRealSet X)

/-- Unrestricted Lemma 4.7 (`\label{lem8}`): second-countability of `vagueII`. -/
theorem secondCountableTopology_vagueII_of_countable_elementaryEvents
    (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable) :
    @SecondCountableTopology (ProbabilityMeasure X) (vagueII X) :=
  secondCountableTopology_vague_of_subset X hc Subset.rfl

/-- Unrestricted separability (`\label{lem8}`): separability of
`(ProbabilityMeasure X, vagueI X)`. -/
theorem separableSpace_vagueI_of_countable_elementaryEvents_general
    (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (vagueI X) :=
  @TopologicalSpace.SecondCountableTopology.to_separableSpace _ (vagueI X)
    (secondCountableTopology_vagueI_of_countable_elementaryEvents X hc)

/-- Unrestricted separability (`\label{lem8}`): separability of
`(ProbabilityMeasure X, vagueII X)`. -/
theorem separableSpace_vagueII_of_countable_elementaryEvents_general
    (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (vagueII X) :=
  @TopologicalSpace.SecondCountableTopology.to_separableSpace _ (vagueII X)
    (secondCountableTopology_vagueII_of_countable_elementaryEvents X hc)

end UnrestrictedSecondCountability

/-! ### Part C: Explicit non-metrizability witness without local compactness -/

section CofiniteNatNonMetrizability

private lemma constant_of_continuous_cofinite_nat
    {f : CofiniteTopology ℕ → ℝ} (hf : Continuous f) : ∃ c : ℝ, ∀ x, f x = c := by
  let x₀ : CofiniteTopology ℕ := CofiniteTopology.of 0; refine ⟨f x₀, fun x ↦ ?_⟩; by_contra hne
  obtain ⟨U, V, hUo, hVo, hxU, hx₀V, hdisj⟩ := t2_separation hne
  have hU_fin : (f ⁻¹' U)ᶜ.Finite := CofiniteTopology.isOpen_iff.mp (hUo.preimage hf) ⟨x, hxU⟩
  have hV_fin : (f ⁻¹' V)ᶜ.Finite := CofiniteTopology.isOpen_iff.mp (hVo.preimage hf) ⟨x₀, hx₀V⟩
  have _ : Infinite (CofiniteTopology ℕ) :=
    Infinite.of_injective CofiniteTopology.of (@CofiniteTopology.of ℕ).injective
  exact Set.infinite_univ ((hU_fin.union hV_fin).subset fun y _ ↦
    (em (y ∈ f ⁻¹' U)).elim (fun hy ↦ Or.inr fun hyV ↦ Set.disjoint_left.mp hdisj hy hyV) Or.inl)

private lemma not_metrizableSpace_fTopology_cofinite_nat
    {F : Set (CofiniteTopology ℕ → ℝ)} (hF : ∀ f ∈ F, Continuous f) :
    ¬ @TopologicalSpace.MetrizableSpace
      (@ProbabilityMeasure (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)))
      (@fTopology _ (borel (CofiniteTopology ℕ)) F) := by
  intro hmet
  let m := borel (CofiniteTopology ℕ)
  let x₀ : CofiniteTopology ℕ := CofiniteTopology.of 0
  let x₁ : CofiniteTopology ℕ := CofiniteTopology.of 1
  have hxne : x₀ ≠ x₁ := fun h ↦ Nat.zero_ne_one ((@CofiniteTopology.of ℕ).injective h)
  let ν₀ : @ProbabilityMeasure (CofiniteTopology ℕ) m := @diracProba _ m x₀
  let ν₁ : @ProbabilityMeasure (CofiniteTopology ℕ) m := @diracProba _ m x₁
  have hνne : ν₀ ≠ ν₁ := by
    intro h
    have h0 : (ν₀ : Measure (CofiniteTopology ℕ)) {x₀} =
        (ν₁ : Measure (CofiniteTopology ℕ)) {x₀} := by rw [h]
    rw [diracProba_toMeasure_apply_of_mem (Set.mem_singleton x₀), diracProba_toMeasure_apply',
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxne.symm)] at h0
    · exact one_ne_zero h0
    · exact (MeasurableSpace.measurableSet_generateFrom (isOpen_compl_singleton (x := x₀))).of_compl
  refine @not_t2Space_fTopology_of_integral_eq _ m F ν₀ ν₁ hνne (fun f hf ↦ ?_)
    (@TopologicalSpace.t2Space_of_metrizableSpace _ (@fTopology _ m F) hmet)
  obtain ⟨c, hc⟩ := constant_of_continuous_cofinite_nat (hF f hf)
  have hfeq : f = fun _ ↦ c := funext hc
  simp only [hfeq, integral_const, probReal_univ, one_smul]

/-- The Borel `σ`-algebra on `CofiniteTopology ℕ` has at most countably many elementary events. -/
theorem countable_elementaryEvents_cofinite_nat :
    {A : Set (CofiniteTopology ℕ) |
      @IsElementaryEvent (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)) A}.Countable := by
  have _ : Countable (CofiniteTopology ℕ) := Countable.of_equiv ℕ (@CofiniteTopology.of ℕ)
  refine ((Set.countable_range fun x : CofiniteTopology ℕ ↦ ({x} : Set (CofiniteTopology ℕ))).insert
    ∅).mono fun A hA ↦ ?_
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hxA⟩
  · exact Set.mem_insert ∅ _
  · refine Set.mem_insert_of_mem _ ⟨x, ?_⟩
    have hxm : MeasurableSet[borel (CofiniteTopology ℕ)] ({x} : Set (CofiniteTopology ℕ)) :=
      (MeasurableSpace.measurableSet_generateFrom (isOpen_compl_singleton (x := x))).of_compl
    exact hA.2 {x} hxm (Set.singleton_subset_iff.mpr hxA) (Set.singleton_nonempty x)

/-- Without local compactness, countable elementary events do not make `vagueI` metrizable. -/
theorem not_metrizableSpace_vagueI_cofinite_nat :
    ¬ @TopologicalSpace.MetrizableSpace
      (@ProbabilityMeasure (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)))
      (@vagueI (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)) _) :=
  not_metrizableSpace_fTopology_cofinite_nat fun _ hf ↦ hf.1

/-- Without local compactness, countable elementary events do not make `vagueII` metrizable. -/
theorem not_metrizableSpace_vagueII_cofinite_nat :
    ¬ @TopologicalSpace.MetrizableSpace
      (@ProbabilityMeasure (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)))
      (@vagueII (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)) _) :=
  not_metrizableSpace_fTopology_cofinite_nat fun _ hf ↦ hf.1

end CofiniteNatNonMetrizability

end Papers.arxiv_2101_09702
