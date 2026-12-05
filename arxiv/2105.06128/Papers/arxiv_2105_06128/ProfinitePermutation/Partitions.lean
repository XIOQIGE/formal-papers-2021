module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Ardakov, Peter Schneider, "The
   Bernstein center in natural characteristic", arXiv:2105.06128,
   https://arxiv.org/abs/2105.06128. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.DiscreteQuotient
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Clopen Stabilizers and Stable Open Partitions

Stabilizers of clopen subsets and projective identification of a compact profinite `Γ`-space `Y`
with the limit of its finite `Γ`-stable clopen partitions, proved in Lean with standard Lean
axioms.
-/

@[expose] public section

namespace Papers.arxiv_2105_06128

open Topology Filter Set
open scoped Pointwise

/-! ### Stabilizers of clopen sets -/

section ClopenStabilizer

/-- The subgroup of elements of `Γ` stabilizing a subset `P ⊆ Y` setwise. -/
def clopenStabilizer (Γ : Type*) [Group Γ] {Y : Type*} [MulAction Γ Y] (P : Set Y) :
    Subgroup Γ where
  carrier := {g : Γ | g • P = P}
  mul_mem' ha hb := by change (_ * _) • P = P; rw [mul_smul, hb, ha]
  one_mem' := one_smul Γ P
  inv_mem' ha := by change _⁻¹ • P = P; rw [inv_smul_eq_iff, ha]

section
variable {Γ Y : Type*} [Group Γ] [MulAction Γ Y]

@[simp] theorem mem_clopenStabilizer_iff {P : Set Y} {g : Γ} :
    g ∈ clopenStabilizer Γ P ↔ g • P = P := Iff.rfl

theorem mem_clopenStabilizer_iff_forall {P : Set Y} {g : Γ} :
    g ∈ clopenStabilizer Γ P ↔ ∀ y : Y, g • y ∈ P ↔ y ∈ P := by
  refine ⟨fun h y ↦ ⟨fun hy ↦ ?_, fun hy ↦ h ▸ Set.smul_mem_smul_set hy⟩, fun h ↦ ?_⟩
  · have h' : g⁻¹ • (g • y) ∈ g⁻¹ • P := Set.smul_mem_smul_set hy
    rwa [inv_smul_smul, inv_smul_eq_iff.mpr (mem_clopenStabilizer_iff.mp h).symm] at h'
  · ext y; rw [Set.mem_smul_set_iff_inv_smul_mem]; simpa [smul_inv_smul] using (h (g⁻¹ • y)).symm

theorem isOpen_clopenStabilizer [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Y]
    [CompactSpace Y] [ContinuousSMul Γ Y] {P : Set Y} (hP : IsClopen P) :
    IsOpen (clopenStabilizer Γ P : Set Γ) := by
  have hS : IsOpen {q : Γ × Y | q.1 • q.2 ∈ P} := hP.isOpen.preimage continuous_smul
  obtain ⟨u, _, hu, -, h1u, hPv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({1} : Set Γ)) hP.isClosed.isCompact hS fun q hq ↦ by
      rw [Set.mem_prod, Set.mem_singleton_iff] at hq; simpa [hq.1] using hq.2
  refine (clopenStabilizer Γ P).isOpen_of_one_mem_interior (mem_interior.mpr
    ⟨u ∩ u⁻¹, fun g hg ↦ ?_, hu.inter hu.inv, ⟨h1u rfl, by simpa using h1u rfl⟩⟩)
  rw [SetLike.mem_coe, mem_clopenStabilizer_iff_forall]; intro y
  refine ⟨fun hy ↦ ?_, fun hy ↦ huv (Set.mk_mem_prod hg.1 (hPv hy))⟩
  have hgu := huv (Set.mk_mem_prod (by simpa using hg.2 : g⁻¹ ∈ u) (hPv hy))
  dsimp at hgu; rwa [inv_smul_smul] at hgu

end

/-- The open subgroup stabilizing a clopen subset `P ⊆ Y` under a continuous action on a
compact space `Y`. -/
def clopenStabilizerOpen (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
    (P : Set Y) (hP : IsClopen P) : OpenSubgroup Γ :=
  ⟨clopenStabilizer Γ P, isOpen_clopenStabilizer hP⟩

end ClopenStabilizer

/-! ### Open partitions and `Γ`-stable open partitions -/

section Partitions

/-- Finite clopen partition of a topological space `Y`. -/
structure OpenPartition (Y : Type*) [TopologicalSpace Y] where
  /-- The finite set of clopen cells forming the partition. -/
  parts : Finset (Set Y)
  /-- Every cell of the partition is clopen. -/
  isClopen_mem : ∀ P ∈ parts, IsClopen P
  /-- Every cell of the partition is nonempty. -/
  nonempty_mem : ∀ P ∈ parts, P.Nonempty
  /-- Distinct cells are pairwise disjoint. -/
  pairwiseDisjoint : (parts : Set (Set Y)).PairwiseDisjoint id
  /-- The cells cover all of `Y`. -/
  iUnion_eq_univ : ⋃ P ∈ parts, P = Set.univ

namespace OpenPartition
variable {Y : Type*} [TopologicalSpace Y]

instance : SetLike (OpenPartition Y) (Set Y) where
  coe P := (P.parts : Set (Set Y))
  coe_injective P Q h := by cases P; cases Q; congr; exact Finset.coe_injective h
@[ext] theorem ext {P Q : OpenPartition Y} (h : ∀ s : Set Y, s ∈ P ↔ s ∈ Q) : P = Q :=
  SetLike.ext h
instance (P : OpenPartition Y) : Finite P := P.parts.finite_toSet.to_subtype
instance (P : OpenPartition Y) : TopologicalSpace P := ⊥
instance (P : OpenPartition Y) : DiscreteTopology P := ⟨rfl⟩

theorem eq_of_mem_inter {P : OpenPartition Y} {p₁ p₂ : P} {y : Y}
    (h₁ : y ∈ (p₁ : Set Y)) (h₂ : y ∈ (p₂ : Set Y)) : p₁ = p₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwiseDisjoint p₁.2 p₂.2 fun e ↦ hne (Subtype.ext e)) h₁ h₂

theorem exists_unique_mem (P : OpenPartition Y) (y : Y) : ∃! p : P, y ∈ (p : Set Y) := by
  have hy : y ∈ ⋃ s ∈ P.parts, s := P.iUnion_eq_univ ▸ Set.mem_univ y
  simp only [Set.mem_iUnion, exists_prop] at hy; obtain ⟨s, hs, hys⟩ := hy
  exact ⟨⟨s, hs⟩, hys, fun p hp ↦ eq_of_mem_inter hp hys⟩

instance : PartialOrder (OpenPartition Y) where
  le R Q := ∀ q ∈ Q, ∃ r ∈ R, q ⊆ r
  le_refl _ q hq := ⟨q, hq, Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ q hq := by
    obtain ⟨r₂, hr₂, hqr₂⟩ := h₂₃ q hq; obtain ⟨r₁, hr₁, hr₂r₁⟩ := h₁₂ r₂ hr₂
    exact ⟨r₁, hr₁, hqr₂.trans hr₂r₁⟩
  le_antisymm R Q hRQ hQR := by
    ext s; refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · obtain ⟨q, hq, hsq⟩ := hQR s hs; obtain ⟨r, hr, hqr⟩ := hRQ q hq
      obtain ⟨y, hy⟩ := R.nonempty_mem s hs
      have hsr : s = r := congrArg Subtype.val
        (eq_of_mem_inter (P := R) (p₁ := ⟨s, hs⟩) (p₂ := ⟨r, hr⟩) hy (hqr (hsq hy)))
      rw [Subset.antisymm hsq (by rw [hsr]; exact hqr)]; exact hq
    · obtain ⟨r, hr, hsr⟩ := hRQ s hs; obtain ⟨q, hq, hrq⟩ := hQR r hr
      obtain ⟨y, hy⟩ := Q.nonempty_mem s hs
      have hsq : s = q := congrArg Subtype.val
        (eq_of_mem_inter (P := Q) (p₁ := ⟨s, hs⟩) (p₂ := ⟨q, hq⟩) hy (hrq (hsr hy)))
      rw [Subset.antisymm hsr (by rw [hsq]; exact hrq)]; exact hr

noncomputable instance : Bot (OpenPartition Y) := by
  classical
  exact ⟨{
    parts := if (Set.univ : Set Y).Nonempty then ({Set.univ} : Finset (Set Y)) else ∅
    isClopen_mem := by
      intro P hP; split_ifs at hP with h
      · simp_all [isClopen_univ]
      · simp at hP
    nonempty_mem := by intro P hP; split_ifs at hP with h <;> simp_all
    pairwiseDisjoint := by intro P hP Q hQ hne; split_ifs at hP hQ <;> simp_all
    iUnion_eq_univ := by
      split_ifs with h
      · simp
      · simp [Set.not_nonempty_iff_eq_empty.mp h] }⟩

noncomputable instance : OrderBot (OpenPartition Y) where
  bot_le P q hq := by
    classical
    refine ⟨Set.univ, ?_, subset_univ q⟩
    have hne : (Set.univ : Set Y).Nonempty := (P.nonempty_mem q hq).mono (subset_univ q)
    change Set.univ ∈ if (Set.univ : Set Y).Nonempty then ({Set.univ} : Finset (Set Y)) else ∅
    simp [hne]

noncomputable instance : SemilatticeSup (OpenPartition Y) where
  sup P Q := by
    classical
    refine
      { parts := ((P.parts ×ˢ Q.parts).image fun x ↦ x.1 ∩ x.2).filter Set.Nonempty
        isClopen_mem := fun _ hs ↦ by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨⟨p, q⟩, hmem, rfl⟩
          rcases Finset.mem_product.mp hmem with ⟨hp, hq⟩
          exact (P.isClopen_mem p hp).inter (Q.isClopen_mem q hq)
        nonempty_mem := fun _ hs ↦ (Finset.mem_filter.mp hs).2
        pairwiseDisjoint := fun _ hs _ ht hne ↦ by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1 with
            ⟨⟨p₁, q₁⟩, h₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1 with
            ⟨⟨p₂, q₂⟩, h₂, rfl⟩
          rcases Finset.mem_product.mp h₁ with ⟨hp₁, hq₁⟩
          rcases Finset.mem_product.mp h₂ with ⟨hp₂, hq₂⟩
          refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
          have hp : p₁ = p₂ := congrArg Subtype.val
            (eq_of_mem_inter (P := P) (p₁ := ⟨p₁, hp₁⟩) (p₂ := ⟨p₂, hp₂⟩) hy₁.1 hy₂.1)
          have hq : q₁ = q₂ := congrArg Subtype.val
            (eq_of_mem_inter (P := Q) (p₁ := ⟨q₁, hq₁⟩) (p₂ := ⟨q₂, hq₂⟩) hy₁.2 hy₂.2)
          dsimp; rw [hp, hq]
        iUnion_eq_univ := by
          ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop, Finset.mem_filter,
            Finset.mem_image, Finset.mem_product]
          obtain ⟨p, hp, _⟩ := P.exists_unique_mem y; obtain ⟨q, hq, _⟩ := Q.exists_unique_mem y
          exact ⟨(p : Set Y) ∩ q, ⟨⟨⟨p, q⟩, ⟨p.2, q.2⟩, rfl⟩, ⟨y, hp, hq⟩⟩, hp, hq⟩ }
  le_sup_left P Q s hs := by
    classical
    change s ∈ ((P.parts ×ˢ Q.parts).image fun x ↦ x.1 ∩ x.2).filter Set.Nonempty at hs
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨⟨p, _⟩, hmem, rfl⟩
    exact ⟨p, (Finset.mem_product.mp hmem).1, inter_subset_left⟩
  le_sup_right P Q s hs := by
    classical
    change s ∈ ((P.parts ×ˢ Q.parts).image fun x ↦ x.1 ∩ x.2).filter Set.Nonempty at hs
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨⟨_, q⟩, hmem, rfl⟩
    exact ⟨q, (Finset.mem_product.mp hmem).2, inter_subset_right⟩
  sup_le P Q R hPR hQR r hr := by
    classical
    obtain ⟨p, hp, hrp⟩ := hPR r hr; obtain ⟨q, hq, hrq⟩ := hQR r hr
    refine ⟨p ∩ q, ?_, subset_inter hrp hrq⟩
    change p ∩ q ∈ ((P.parts ×ˢ Q.parts).image fun x ↦ x.1 ∩ x.2).filter Set.Nonempty
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨p, q⟩,
      Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩,
      (R.nonempty_mem r hr).mono (subset_inter hrp hrq)⟩

/-- The unique cell of `P` containing `y`. -/
noncomputable def proj (P : OpenPartition Y) (y : Y) : P := Classical.choose (P.exists_unique_mem y)
theorem mem_proj (P : OpenPartition Y) (y : Y) : y ∈ (P.proj y : Set Y) :=
  (Classical.choose_spec (P.exists_unique_mem y)).1
theorem proj_eq_iff {P : OpenPartition Y} {y : Y} {p : P} : P.proj y = p ↔ y ∈ (p : Set Y) :=
  ⟨fun h ↦ h ▸ P.mem_proj y, fun h ↦ eq_of_mem_inter (P.mem_proj y) h⟩
theorem continuous_proj (P : OpenPartition Y) : Continuous P.proj := by
  rw [continuous_discrete_rng]; intro p
  have hpre : P.proj ⁻¹' {p} = (p : Set Y) := by ext y; simp [proj_eq_iff]
  exact hpre ▸ (P.isClopen_mem p.1 p.2).isOpen

/-- Transition projection `Q → R` for a refinement `R ≤ Q`. -/
noncomputable def ofLE {R Q : OpenPartition Y} (h : R ≤ Q) (q : Q) : R :=
  ⟨Classical.choose (h q.1 q.2), (Classical.choose_spec (h q.1 q.2)).1⟩
theorem subset_ofLE {R Q : OpenPartition Y} (h : R ≤ Q) (q : Q) :
    (q : Set Y) ⊆ (ofLE h q : Set Y) := (Classical.choose_spec (h q.1 q.2)).2
theorem ofLE_eq_iff {R Q : OpenPartition Y} (h : R ≤ Q) {q : Q} {r : R} :
    ofLE h q = r ↔ (q : Set Y) ⊆ (r : Set Y) := by
  refine ⟨fun hq ↦ hq ▸ subset_ofLE h q, fun hsub ↦ ?_⟩
  obtain ⟨y, hy⟩ := Q.nonempty_mem q.1 q.2; exact eq_of_mem_inter (subset_ofLE h q hy) (hsub hy)
@[simp] theorem ofLE_refl {P : OpenPartition Y} (p : P) : ofLE (le_refl P) p = p :=
  (ofLE_eq_iff _).mpr Subset.rfl
@[simp] theorem ofLE_ofLE {R P Q : OpenPartition Y} (h₁ : R ≤ P) (h₂ : P ≤ Q) (q : Q) :
    ofLE h₁ (ofLE h₂ q) = ofLE (h₁.trans h₂) q :=
  ((ofLE_eq_iff _).mpr ((subset_ofLE h₂ q).trans (subset_ofLE h₁ (ofLE h₂ q)))).symm
@[simp] theorem ofLE_proj {R Q : OpenPartition Y} (h : R ≤ Q) (y : Y) :
    ofLE h (Q.proj y) = R.proj y := (proj_eq_iff.mpr (subset_ofLE h (Q.proj y) (Q.mem_proj y))).symm

/-- The finite clopen partition induced by a discrete quotient of a compact space `Y`. -/
noncomputable def ofDiscreteQuotient [CompactSpace Y] (S : DiscreteQuotient Y) :
    OpenPartition Y := by
  classical
  have : Finite S := inferInstance; let _ : Fintype S := Fintype.ofFinite S
  refine
    { parts := (Finset.univ : Finset S).image fun s ↦ S.proj ⁻¹' {s}
      isClopen_mem := fun _ hP ↦ by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hP; exact S.isClopen_preimage {s}
      nonempty_mem := fun _ hP ↦ by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hP; exact S.proj_surjective s
      pairwiseDisjoint := fun _ hP _ hQ hne ↦ by
        obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP)
        obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ)
        exact Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne
          (by rw [← (hy₁ : S.proj y = s₁), ← (hy₂ : S.proj y = s₂)])
      iUnion_eq_univ := by
        ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop, Finset.mem_image]
        exact ⟨S.proj ⁻¹' {S.proj y}, ⟨S.proj y, Finset.mem_univ _, rfl⟩, rfl⟩ }

end OpenPartition

/-- A finite clopen partition of `Y` that is stable under the `Γ`-action. -/
structure StableOpenPartition (Γ Y : Type*) [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
    extends OpenPartition Y where
  /-- Every cell of the partition is sent to a cell of the partition by each `g : Γ`. -/
  smul_mem' : ∀ (g : Γ) {P : Set Y}, P ∈ toOpenPartition → g • P ∈ toOpenPartition

namespace StableOpenPartition
variable {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]

instance : SetLike (StableOpenPartition Γ Y) (Set Y) where
  coe Q := (Q.parts : Set (Set Y))
  coe_injective Q₁ Q₂ h := by
    rcases Q₁ with ⟨P₁, _⟩; rcases Q₂ with ⟨P₂, _⟩
    have : P₁ = P₂ := SetLike.coe_injective h; subst this; rfl
@[ext] theorem ext {Q₁ Q₂ : StableOpenPartition Γ Y} (h : ∀ s : Set Y, s ∈ Q₁ ↔ s ∈ Q₂) :
    Q₁ = Q₂ := SetLike.ext h
theorem smul_mem (Q : StableOpenPartition Γ Y) (g : Γ) {P : Set Y} (hP : P ∈ Q) : g • P ∈ Q :=
  Q.smul_mem' g hP

instance (Q : StableOpenPartition Γ Y) : Finite Q := Q.parts.finite_toSet.to_subtype
instance (Q : StableOpenPartition Γ Y) : TopologicalSpace Q := ⊥
instance (Q : StableOpenPartition Γ Y) : DiscreteTopology Q := ⟨rfl⟩
instance (Q : StableOpenPartition Γ Y) : MulAction Γ Q where
  smul g q := ⟨g • (q : Set Y), Q.smul_mem g q.2⟩
  one_smul q := Subtype.ext (one_smul Γ (q : Set Y))
  mul_smul g₁ g₂ q := Subtype.ext (mul_smul g₁ g₂ (q : Set Y))
@[simp] theorem coe_smul (Q : StableOpenPartition Γ Y) (g : Γ) (q : Q) :
    ((g • q : Q) : Set Y) = g • (q : Set Y) := rfl

instance (Q : StableOpenPartition Γ Y) [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Y] [ContinuousSMul Γ Y] : ContinuousSMul Γ Q where
  continuous_smul := by
    rw [continuous_discrete_rng]; intro q₀; rw [isOpen_iff_forall_mem_open]; rintro ⟨g₀, q⟩ hq0
    let H := clopenStabilizerOpen Γ q.1 (Q.isClopen_mem q.1 q.2)
    refine ⟨((fun g : Γ ↦ g₀⁻¹ * g) ⁻¹' (H : Set Γ)) ×ˢ {q}, ?_,
      (H.isOpen.preimage (continuous_const.mul continuous_id)).prod (isOpen_discrete _),
      ⟨by simp, rfl⟩⟩
    rintro ⟨g, q'⟩ ⟨hg, hq'⟩; dsimp at hq0 hq' ⊢; rw [hq', ← hq0]
    apply Subtype.ext; change g • (q : Set Y) = g₀ • (q : Set Y)
    have hg' : (g₀⁻¹ * g) • (q : Set Y) = (q : Set Y) := mem_clopenStabilizer_iff.mp hg
    calc g • (q : Set Y) = (g₀ * (g₀⁻¹ * g)) • (q : Set Y) := by simp
      _ = g₀ • ((g₀⁻¹ * g) • (q : Set Y)) := mul_smul _ _ _
      _ = g₀ • (q : Set Y) := by rw [hg']

instance : PartialOrder (StableOpenPartition Γ Y) :=
  PartialOrder.lift StableOpenPartition.toOpenPartition fun ⟨P₁, _⟩ ⟨P₂, _⟩ h ↦ by subst h; rfl

noncomputable instance : Bot (StableOpenPartition Γ Y) where
  bot :=
    { toOpenPartition := ⊥
      smul_mem' := fun g P hP ↦ by
        classical
        change P ∈ if (Set.univ : Set Y).Nonempty then ({Set.univ} : Finset (Set Y)) else ∅ at hP
        change g • P ∈ if (Set.univ : Set Y).Nonempty then ({Set.univ} : Finset (Set Y)) else ∅
        split_ifs at hP ⊢ with hne <;> simp_all only [Finset.mem_singleton, Finset.notMem_empty]
        subst hP; ext y
        exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨g⁻¹ • y, Set.mem_univ _, smul_inv_smul g y⟩⟩ }
noncomputable instance : OrderBot (StableOpenPartition Γ Y) where
  bot_le Q := @bot_le (OpenPartition Y) _ _ Q.toOpenPartition
noncomputable instance : Inhabited (StableOpenPartition Γ Y) := ⟨⊥⟩

noncomputable instance : SemilatticeSup (StableOpenPartition Γ Y) where
  sup P Q :=
    { toOpenPartition := P.toOpenPartition ⊔ Q.toOpenPartition
      smul_mem' := fun g s hs ↦ by
        classical
        change s ∈ ((P.parts ×ˢ Q.parts).image fun x ↦ x.1 ∩ x.2).filter Set.Nonempty at hs
        change g • s ∈ ((P.parts ×ˢ Q.parts).image fun x ↦ x.1 ∩ x.2).filter Set.Nonempty
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨⟨p, q⟩, hmem, rfl⟩
        rcases Finset.mem_product.mp hmem with ⟨hp, hq⟩
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hs).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨⟨g • p, g • q⟩, Finset.mem_product.mpr ⟨P.smul_mem g hp, Q.smul_mem g hq⟩,
            Set.smul_set_inter.symm⟩, ⟨g • y, Set.smul_mem_smul_set hy⟩⟩ }
  le_sup_left _ _ := le_sup_left (α := OpenPartition Y)
  le_sup_right _ _ := le_sup_right (α := OpenPartition Y)
  sup_le _ _ _ hPR hQR := sup_le (α := OpenPartition Y) hPR hQR

instance : IsDirected (StableOpenPartition Γ Y) (· ≤ ·) where
  directed P Q := ⟨P ⊔ Q, le_sup_left, le_sup_right⟩

/-- The unique cell of `Q` containing `y`. -/
noncomputable abbrev proj (Q : StableOpenPartition Γ Y) : Y → Q := Q.toOpenPartition.proj
theorem mem_proj (Q : StableOpenPartition Γ Y) (y : Y) : y ∈ (Q.proj y : Set Y) :=
  Q.toOpenPartition.mem_proj y
theorem proj_eq_iff {Q : StableOpenPartition Γ Y} {y : Y} {q : Q} :
    Q.proj y = q ↔ y ∈ (q : Set Y) := OpenPartition.proj_eq_iff (P := Q.toOpenPartition)
@[simp] theorem proj_smul (Q : StableOpenPartition Γ Y) (g : Γ) (y : Y) :
    Q.proj (g • y) = g • Q.proj y := proj_eq_iff.mpr (Set.smul_mem_smul_set (Q.mem_proj y))
theorem continuous_proj (Q : StableOpenPartition Γ Y) : Continuous Q.proj :=
  Q.toOpenPartition.continuous_proj
/-- Transition projection `Q → R` for a refinement `R ≤ Q`. -/
noncomputable abbrev ofLE {R Q : StableOpenPartition Γ Y} (h : R ≤ Q) : Q → R :=
  OpenPartition.ofLE (R := R.toOpenPartition) (Q := Q.toOpenPartition) h
theorem ofLE_proj {R Q : StableOpenPartition Γ Y} (h : R ≤ Q) (y : Y) :
    ofLE h (Q.proj y) = R.proj y := OpenPartition.ofLE_proj h y
@[simp] theorem ofLE_smul {R Q : StableOpenPartition Γ Y} (h : R ≤ Q) (g : Γ) (q : Q) :
    ofLE h (g • q) = g • ofLE h q :=
  (OpenPartition.ofLE_eq_iff h).mpr
    (Set.smul_set_subset_smul_set_iff.mpr (OpenPartition.subset_ofLE h q))

end StableOpenPartition

theorem exists_stableOpenPartition_refines {Γ Y : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y] [CompactSpace Y] [MulAction Γ Y]
    [ContinuousSMul Γ Y] (P : OpenPartition Y) :
    ∃ Q : StableOpenPartition Γ Y, P ≤ Q.toOpenPartition := by
  classical
  let H : OpenSubgroup Γ :=
    OpenSubgroup.iInfOfFinite fun p : P ↦ clopenStabilizerOpen Γ p.1 (P.isClopen_mem p.1 p.2)
  have hH : ∀ (p : P) (h : Γ), h ∈ H → h • (p : Set Y) = (p : Set Y) := fun p h hh ↦
    OpenSubgroup.iInfOfFinite_le
      (fun p : P ↦ clopenStabilizerOpen Γ p.1 (P.isClopen_mem p.1 p.2)) p hh
  have : Finite (Γ ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen H.toSubgroup H.isOpen
  let _ : Fintype (Γ ⧸ H.toSubgroup) := Fintype.ofFinite _
  let _ : Fintype P := Fintype.ofFinite _
  let cosetAct : (Γ ⧸ H.toSubgroup) → P → Set Y := fun c p ↦
    Quotient.liftOn' c (fun g ↦ g • (p : Set Y)) fun g₁ g₂ hrel ↦ by
      have hg : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      calc g₁ • (p : Set Y) = g₁ • ((g₁⁻¹ * g₂) • (p : Set Y)) := by rw [hH p _ hg]
        _ = g₂ • (p : Set Y) := by rw [← mul_smul, mul_inv_cancel_left]
  have hcoset_mk (g : Γ) (p : P) : cosetAct (QuotientGroup.mk g) p = g • (p : Set Y) := rfl
  have hcoset_clopen (c : Γ ⧸ H.toSubgroup) (p : P) : IsClopen (cosetAct c p) := by
    induction c using QuotientGroup.induction_on with | _ g =>
    have hcl := P.isClopen_mem p.1 p.2; rw [hcoset_mk]
    exact ⟨hcl.isClosed.smul g, hcl.isOpen.smul g⟩
  have hcoset_smul (x : Γ) (c : Γ ⧸ H.toSubgroup) (p : P) :
      x • cosetAct c p = cosetAct (x • c) p := by
    induction c using QuotientGroup.induction_on with | _ g =>
    change x • (g • (p : Set Y)) = (x * g) • (p : Set Y); rw [mul_smul]
  let part : ((Γ ⧸ H.toSubgroup) → P) → Set Y := fun φ ↦ ⋂ c, cosetAct c (φ c)
  have hpart_smul (x : Γ) (φ) : x • part φ = part (fun c ↦ φ (x⁻¹ • c)) := by
    ext y; simp only [Set.mem_smul_set_iff_inv_smul_mem, part, Set.mem_iInter]
    refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
    · have := h (x⁻¹ • c)
      rwa [← Set.mem_smul_set_iff_inv_smul_mem, hcoset_smul, smul_inv_smul] at this
    · have := h (x • c); rw [inv_smul_smul, ← hcoset_smul] at this
      exact Set.mem_smul_set_iff_inv_smul_mem.mp this
  let Q0 : OpenPartition Y :=
    { parts := (Finset.univ.image part).filter Set.Nonempty
      isClopen_mem := fun _ hs ↦ by
        obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
        exact isClopen_iInter_of_finite fun c ↦ hcoset_clopen c _
      nonempty_mem := fun _ hs ↦ (Finset.mem_filter.mp hs).2
      pairwiseDisjoint := fun _ hs _ ht hne ↦ by
        obtain ⟨φ₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1
        obtain ⟨φ₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
        refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
        have hφ : φ₁ = φ₂ := funext fun c ↦ by
          induction c using QuotientGroup.induction_on with | _ g =>
          have h1 := Set.mem_iInter.mp hy₁ (QuotientGroup.mk g)
          have h2 := Set.mem_iInter.mp hy₂ (QuotientGroup.mk g)
          rw [hcoset_mk, Set.mem_smul_set_iff_inv_smul_mem] at h1 h2; exact P.eq_of_mem_inter h1 h2
        rw [hφ]
      iUnion_eq_univ := by
        ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop, Finset.mem_filter,
          Finset.mem_image]
        let φ : (Γ ⧸ H.toSubgroup) → P := fun c ↦
          Quotient.liftOn' c (fun g ↦ P.proj (g⁻¹ • y)) fun g₁ g₂ hrel ↦ by
            apply Eq.symm; apply P.proj_eq_iff.mpr
            rw [← hH (P.proj (g₁⁻¹ • y)) _ (H.inv_mem (QuotientGroup.leftRel_apply.mp hrel)),
              Set.mem_smul_set_iff_inv_smul_mem]
            simpa [mul_smul, inv_inv] using P.mem_proj (g₁⁻¹ • y)
        have hyφ : y ∈ part φ := Set.mem_iInter.mpr fun c ↦ by
          induction c using QuotientGroup.induction_on with | _ g =>
          rw [hcoset_mk, Set.mem_smul_set_iff_inv_smul_mem]; exact P.mem_proj (g⁻¹ • y)
        exact ⟨part φ, ⟨⟨φ, Finset.mem_univ _, rfl⟩, ⟨y, hyφ⟩⟩, hyφ⟩ }
  refine ⟨⟨Q0, fun g _ hs ↦ ?_⟩, fun _ hq ↦ ?_⟩
  · obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hs).2; rw [hpart_smul]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ⟨g • y, (hpart_smul g φ) ▸ Set.smul_mem_smul_set hy⟩⟩
  · obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    refine ⟨(φ (QuotientGroup.mk 1) : Set Y), (φ _).2, fun y hy ↦ ?_⟩
    simpa [hcoset_mk, one_smul] using Set.mem_iInter.mp hy (QuotientGroup.mk 1)

/-- Homeomorphism identifying a compact profinite `Γ`-space `Y` with the projective limit
of its finite `Γ`-stable open partitions. -/
noncomputable def profiniteSetEquivLimitStableOpenPartition (Γ Y : Type*) [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [MulAction Γ Y]
    [ContinuousSMul Γ Y] :
    Y ≃ₜ {f : ∀ Q : StableOpenPartition Γ Y, Q //
      ∀ (R Q : StableOpenPartition Γ Y) (h : R ≤ Q), StableOpenPartition.ofLE h (f Q) = f R} :=
  let L := {f : ∀ Q : StableOpenPartition Γ Y, Q //
    ∀ (R Q : StableOpenPartition Γ Y) (h : R ≤ Q), StableOpenPartition.ofLE h (f Q) = f R}
  let toFun : Y → L := fun y ↦ ⟨fun Q ↦ Q.proj y, fun _ _ h ↦ OpenPartition.ofLE_proj h y⟩
  have hcont : Continuous toFun := Continuous.subtype_mk (continuous_pi fun Q ↦ Q.continuous_proj) _
  have hinj : Function.Injective toFun := fun y₁ y₂ h ↦ by
    refine DiscreteQuotient.eq_of_forall_proj_eq fun S ↦ ?_
    obtain ⟨Q, hQ⟩ := exists_stableOpenPartition_refines (Γ := Γ)
      (OpenPartition.ofDiscreteQuotient S)
    have hq : Q.proj y₁ = Q.proj y₂ := congrFun (congrArg Subtype.val h) Q
    obtain ⟨s, hs, hqs⟩ := hQ (Q.proj y₁ : Set Y) (Q.proj y₁).2
    classical
    have : Finite S := inferInstance; let _ : Fintype S := Fintype.ofFinite S
    change s ∈ (Finset.univ : Finset S).image (fun a ↦ S.proj ⁻¹' {a}) at hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    exact (hqs (Q.mem_proj y₁) : S.proj y₁ = a).trans
      (hqs (hq ▸ Q.mem_proj y₂) : S.proj y₂ = a).symm
  have hsurj : Function.Surjective toFun := fun f ↦ by
    have hdir : Directed (· ⊇ ·) (fun Q : StableOpenPartition Γ Y ↦ (f.1 Q : Set Y)) := fun Q₁ Q₂ ↦
      ⟨Q₁ ⊔ Q₂, (OpenPartition.ofLE_eq_iff _).mp (f.2 Q₁ (Q₁ ⊔ Q₂) le_sup_left),
        (OpenPartition.ofLE_eq_iff _).mp (f.2 Q₂ (Q₁ ⊔ Q₂) le_sup_right)⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun Q ↦ (f.1 Q : Set Y)) hdir (fun Q ↦ Q.nonempty_mem _ (f.1 Q).2)
      (fun Q ↦ (Q.isClopen_mem _ (f.1 Q).2).isClosed.isCompact)
      (fun Q ↦ (Q.isClopen_mem _ (f.1 Q).2).isClosed)
    exact ⟨y, Subtype.ext (funext fun Q ↦
      StableOpenPartition.proj_eq_iff.mpr (Set.mem_iInter.mp hy Q))⟩
  hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨hinj, hsurj⟩)

@[simp] theorem profiniteSetEquivLimitStableOpenPartition_apply {Γ Y : Type*} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [MulAction Γ Y]
    [ContinuousSMul Γ Y] (y : Y) (Q : StableOpenPartition Γ Y) :
    (profiniteSetEquivLimitStableOpenPartition Γ Y y).1 Q = Q.proj y := rfl

end Partitions

end Papers.arxiv_2105_06128
