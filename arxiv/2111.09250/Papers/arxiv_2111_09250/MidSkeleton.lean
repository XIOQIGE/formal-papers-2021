module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.RibbonDecomposition
public import Papers.arxiv_2111_09250.SparsityAndProjectors

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Ribbon Mid-Skeletons and Boundary/Cross-Edge Partitions (`psdness.tex` §6.3)

Combinatorial infrastructure for grouping Fourier ribbons by their mid-skeletons (`midEdges`):

- `crossEdges`, `Ribbon.bdEdges`, `Ribbon.abEdges`, `Ribbon.allMidEdges`, `Ribbon.midSkeleton`.
- `Ribbon.connFromOuter`, `Ribbon.disconnVerts`, `Ribbon.disconnComps`.
- Invariance of `IsLeft`, `IsMiddle`, and `IsMiddleIntersectionRibbon` under boundary and
  `A ∩ B`-incident edges (`isLeft_iff_midSkeleton`, `isMiddle_iff_midSkeleton`,
  `isMiddleIntersection_iff_midSkeleton`).
- `Ribbon.connected_iff_disconnComps_hit`: connectivity to `A ∪ B` iff every disconnected
  component has an edge to `A ∩ B`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Cross-edges, boundary edges, `A ∩ B`-incident edges, and mid-skeletons -/

/-- Set of non-diagonal edges on `Fin n` with one endpoint in `S` and one endpoint in `T`. -/
@[expose]
def crossEdges {n : ℕ} (S T : Finset (Fin n)) : Finset (NonDiagEdge n) :=
  Finset.univ.filter fun e ↦ (∃ u ∈ S, u ∈ e.1) ∧ (∃ v ∈ T, v ∈ e.1)

/-- Filter formula for `crossEdges`. -/
theorem crossEdges_eq {n : ℕ} (S T : Finset (Fin n)) :
    crossEdges S T = Finset.univ.filter fun e ↦ (∃ u ∈ S, u ∈ e.1) ∧ (∃ v ∈ T, v ∈ e.1) := rfl

/-- Membership characterization of `crossEdges`. -/
theorem mem_crossEdges {n : ℕ} {S T : Finset (Fin n)} {e : NonDiagEdge n} :
    e ∈ crossEdges S T ↔ (∃ u ∈ S, u ∈ e.1) ∧ (∃ v ∈ T, v ∈ e.1) := by
  simp [crossEdges]

/-- Cardinality of `crossEdges S T` equals `|S| * |T|` whenever `S` and `T` are disjoint. -/
theorem card_crossEdges_of_disjoint {n : ℕ} {S T : Finset (Fin n)} (hdisj : Disjoint S T) :
    (crossEdges S T).card = S.card * T.card := by
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun (p : Fin n × Fin n) hp ↦
      ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr (fun heq ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp).1
          (heq ▸ (Finset.mem_product.mp hp).2))⟩) ?_ ?_ ?_).symm
  · intro ⟨u, v⟩ hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    exact mem_crossEdges.mpr ⟨⟨u, hu, Sym2.mem_mk_left u v⟩, ⟨v, hv, Sym2.mem_mk_right u v⟩⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp h₁
    obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp h₂
    have hsym : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val hEq
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (Finset.disjoint_left.mp hdisj hu₁ hv₂).elim
  · intro e he
    obtain ⟨⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩ := mem_crossEdges.mp he
    have hne : u ≠ v := fun hEq ↦ Finset.disjoint_left.mp hdisj hu (hEq ▸ hv)
    have hsym : e.1 = s(u, v) := by
      rcases e with ⟨⟨a, b⟩, hnd⟩
      simp only [Sym2.mem_iff] at hue hve
      rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
      · exact (hne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hne rfl).elim
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, Subtype.ext hsym.symm⟩

/-- Every edge in `crossEdges S T` lies inside `edgesInside (S ∪ T)`. -/
theorem crossEdges_subset_edgesInside {n : ℕ} {S T : Finset (Fin n)} (hdisj : Disjoint S T) :
    crossEdges S T ⊆ edgesInside (S ∪ T) := by
  intro e he
  obtain ⟨⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩ := mem_crossEdges.mp he
  refine mem_edgesInside.mpr fun x hx ↦ ?_
  have hne : u ≠ v := fun hEq ↦ Finset.disjoint_left.mp hdisj hu (hEq ▸ hv)
  rcases e with ⟨⟨a, b⟩, _⟩
  simp only [Sym2.mem_iff] at hue hve hx
  rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
  · exact (hne rfl).elim
  · rcases hx with rfl | rfl
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ hv
  · rcases hx with rfl | rfl
    · exact Finset.mem_union_right _ hv
    · exact Finset.mem_union_left _ hu
  · exact (hne rfl).elim

/-- Product of `indSetIndicator` over a union of edge sets. -/
theorem indSetIndicator_union {ι : Type*} [DecidableEq ι] (A B : Finset ι) (ω : ι → Bool) :
    indSetIndicator A ω * indSetIndicator B ω = indSetIndicator (A ∪ B) ω := by
  rw [indSetIndicator_eq_ite, indSetIndicator_eq_ite, indSetIndicator_eq_ite]
  by_cases hA : ∀ e ∈ A, ω e = false
  · by_cases hB : ∀ e ∈ B, ω e = false
    · have hAB : ∀ e ∈ A ∪ B, ω e = false := fun e he ↦
        (Finset.mem_union.mp he).elim (hA e) (hB e)
      rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hAB, mul_one]
    · have hnot : ¬ ∀ e ∈ A ∪ B, ω e = false := fun h ↦
        hB fun e he ↦ h e (Finset.mem_union_right _ he)
      rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hnot, mul_zero]
  · have hnot : ¬ ∀ e ∈ A ∪ B, ω e = false := fun h ↦
      hA fun e he ↦ h e (Finset.mem_union_left _ he)
    rw [ite_eq_right hA, ite_eq_right hnot, zero_mul]

/-- `pBiasedCharMultiset` on a finset's underlying multiset equals `pBiasedCharSet`. -/
theorem pBiasedCharMultiset_coe {ι : Type*} (p : ℝ) (S : Finset ι) (ω : ι → Bool) :
    pBiasedCharMultiset p S.val ω = pBiasedCharSet p S ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pBiasedCharSet_eq_prod, pBiasedCharMultiset_zero]
  | @insert e T he ih =>
    rw [Finset.insert_val_of_notMem he, pBiasedCharMultiset_cons, pBiasedCharSet_eq_prod,
      Finset.prod_insert he, ← pBiasedCharSet_eq_prod, ih]

/-- `pBiasedCharSet` splits multiplicatively across disjoint unions. -/
theorem pBiasedCharSet_union_of_disjoint {ι : Type*} [DecidableEq ι] (p : ℝ)
    {A B : Finset ι} (hdisj : Disjoint A B) (ω : ι → Bool) :
    pBiasedCharSet p (A ∪ B) ω = pBiasedCharSet p A ω * pBiasedCharSet p B ω := by
  rw [pBiasedCharSet_eq_prod, pBiasedCharSet_eq_prod, pBiasedCharSet_eq_prod,
    Finset.prod_union hdisj]

namespace Ribbon

/-- Boundary edges `edgesInside R.A ∪ edgesInside R.B`. -/
@[expose]
def bdEdges {n : ℕ} (R : Ribbon n) : Finset (NonDiagEdge n) :=
  edgesInside R.A ∪ edgesInside R.B

/-- Set formula for `Ribbon.bdEdges`. -/
theorem bdEdges_eq {n : ℕ} (R : Ribbon n) : R.bdEdges = edgesInside R.A ∪ edgesInside R.B := rfl

/-- Edges between `R.A ∩ R.B` and interior vertices `R.V \ (R.A ∪ R.B)`. -/
@[expose]
def abEdges {n : ℕ} (R : Ribbon n) : Finset (NonDiagEdge n) :=
  crossEdges (R.A ∩ R.B) (R.V \ (R.A ∪ R.B))

/-- Set formula for `Ribbon.abEdges`. -/
theorem abEdges_eq {n : ℕ} (R : Ribbon n) :
    R.abEdges = crossEdges (R.A ∩ R.B) (R.V \ (R.A ∪ R.B)) := rfl

/-- All possible mid-edges inside `R.V`. -/
@[expose]
def allMidEdges {n : ℕ} (R : Ribbon n) : Finset (NonDiagEdge n) :=
  (edgesInside R.V).filter fun e ↦
    (¬ ∀ x ∈ e.1, x ∈ R.A) ∧ (¬ ∀ x ∈ e.1, x ∈ R.B) ∧ ∀ x ∈ e.1, x ∉ R.A ∩ R.B

/-- Cardinality of `bdEdges R`: `C(|A|, 2) + C(|B|, 2) - C(|A ∩ B|, 2)`. -/
theorem card_bdEdges {n : ℕ} (R : Ribbon n) :
    R.bdEdges.card + (R.A ∩ R.B).card.choose 2 = R.A.card.choose 2 + R.B.card.choose 2 := by
  have hinter : edgesInside R.A ∩ edgesInside R.B = edgesInside (R.A ∩ R.B) := by
    ext e; simp only [Finset.mem_inter, mem_edgesInside]
    exact ⟨fun ⟨hA, hB⟩ v hv ↦ ⟨hA v hv, hB v hv⟩,
      fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩⟩
  have h := Finset.card_union_add_card_inter (edgesInside R.A) (edgesInside R.B)
  rw [hinter, card_edgesInside, card_edgesInside, card_edgesInside] at h
  exact h

/-- Cardinality of `edgesInside R.A \ edgesInside R.B`: `C(|A|, 2) - C(|A ∩ B|, 2)`. -/
theorem card_edgesInside_A_sdiff_B {n : ℕ} (R : Ribbon n) :
    (edgesInside R.A \ edgesInside R.B).card + (R.A ∩ R.B).card.choose 2 = R.A.card.choose 2 := by
  have hinter : edgesInside R.A ∩ edgesInside R.B = edgesInside (R.A ∩ R.B) := by
    ext e; simp only [Finset.mem_inter, mem_edgesInside]
    exact ⟨fun ⟨hA, hB⟩ v hv ↦ ⟨hA v hv, hB v hv⟩,
      fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩⟩
  have h := Finset.card_sdiff_add_card_inter (edgesInside R.A) (edgesInside R.B)
  rw [hinter, card_edgesInside, card_edgesInside] at h
  exact h

/-- Cardinality of `abEdges R`: `|A ∩ B| * |V \ (A ∪ B)|`. -/
theorem card_abEdges {n : ℕ} (R : Ribbon n) :
    R.abEdges.card = (R.A ∩ R.B).card * (R.V \ (R.A ∪ R.B)).card := by
  refine card_crossEdges_of_disjoint ?_
  rw [Finset.disjoint_left]; intro x hxAB hxW
  exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hxAB).1)

/-- Partition of `edgesInside R.V` into `allMidEdges R`, `bdEdges R`, and `abEdges R`. -/
theorem edgesInside_V_partition {n : ℕ} (R : Ribbon n) :
    Disjoint R.allMidEdges R.bdEdges ∧
    Disjoint R.allMidEdges R.abEdges ∧
    Disjoint R.bdEdges R.abEdges ∧
    R.allMidEdges ∪ R.bdEdges ∪ R.abEdges = edgesInside R.V := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro e heM heB
    have hM := (Finset.mem_filter.mp heM).2
    rcases Finset.mem_union.mp heB with hA | hB
    · exact hM.1 (mem_edgesInside.mp hA)
    · exact hM.2.1 (mem_edgesInside.mp hB)
  · rw [Finset.disjoint_left]; intro e heM heAB
    have hM := (Finset.mem_filter.mp heM).2
    obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp heAB
    exact hM.2.2 u hue hu
  · rw [Finset.disjoint_left]; intro e heB heAB
    obtain ⟨_, ⟨v, hv, hve⟩⟩ := mem_crossEdges.mp heAB
    have hvnotU : v ∉ R.A ∪ R.B := (Finset.mem_sdiff.mp hv).2
    rcases Finset.mem_union.mp heB with hA | hB
    · exact hvnotU (Finset.mem_union_left _ (mem_edgesInside.mp hA v hve))
    · exact hvnotU (Finset.mem_union_right _ (mem_edgesInside.mp hB v hve))
  · ext e
    simp only [Finset.mem_union, allMidEdges, bdEdges, abEdges, Finset.mem_filter, mem_crossEdges,
      mem_edgesInside]
    constructor
    · rintro ((⟨hV, _⟩ | (hA | hB)) | ⟨⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩)
      · exact hV
      · exact fun x hx ↦ R.hA (hA x hx)
      · exact fun x hx ↦ R.hB (hB x hx)
      · have hdisj : Disjoint (R.A ∩ R.B) (R.V \ (R.A ∪ R.B)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hx1).1)
        exact fun x hx ↦ by
          have hmem := mem_edgesInside.mp (crossEdges_subset_edgesInside hdisj
            (mem_crossEdges.mpr ⟨⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩)) x hx
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact R.hA (Finset.mem_inter.mp h1).1
          · exact (Finset.mem_sdiff.mp h2).1
    · intro hV
      by_cases hA : ∀ x ∈ e.1, x ∈ R.A
      · exact Or.inl (Or.inr (Or.inl hA))
      · by_cases hB : ∀ x ∈ e.1, x ∈ R.B
        · exact Or.inl (Or.inr (Or.inr hB))
        · by_cases hAB : ∀ x ∈ e.1, x ∉ R.A ∩ R.B
          · exact Or.inl (Or.inl ⟨hV, hA, hB, hAB⟩)
          · push Not at hAB
            obtain ⟨u, hue, huAB⟩ := hAB
            rcases e with ⟨⟨a, b⟩, _⟩
            simp only [Sym2.mem_iff] at hue
            have hother : ∃ v ∈ s(a, b), v ∈ R.V \ (R.A ∪ R.B) := by
              rcases hue with rfl | rfl
              · refine ⟨b, Sym2.mem_mk_right _ _,
                  Finset.mem_sdiff.mpr ⟨hV b (Sym2.mem_mk_right _ _), fun hbU ↦ ?_⟩⟩
                rcases Finset.mem_union.mp hbU with hbA | hbB
                · exact hA fun x hx ↦ (Sym2.mem_iff.mp hx).elim
                    (fun h ↦ h ▸ (Finset.mem_inter.mp huAB).1) (fun h ↦ h ▸ hbA)
                · exact hB fun x hx ↦ (Sym2.mem_iff.mp hx).elim
                    (fun h ↦ h ▸ (Finset.mem_inter.mp huAB).2) (fun h ↦ h ▸ hbB)
              · refine ⟨a, Sym2.mem_mk_left _ _,
                  Finset.mem_sdiff.mpr ⟨hV a (Sym2.mem_mk_left _ _), fun haU ↦ ?_⟩⟩
                rcases Finset.mem_union.mp haU with haA | haB
                · exact hA fun x hx ↦ (Sym2.mem_iff.mp hx).elim
                    (fun h ↦ h ▸ haA) (fun h ↦ h ▸ (Finset.mem_inter.mp huAB).1)
                · exact hB fun x hx ↦ (Sym2.mem_iff.mp hx).elim
                    (fun h ↦ h ▸ haB) (fun h ↦ h ▸ (Finset.mem_inter.mp huAB).2)
            obtain ⟨v, hve, hvW⟩ := hother
            exact Or.inr ⟨⟨u, huAB, by rcases hue with rfl | rfl <;> simp⟩, ⟨v, hvW, hve⟩⟩

/-- Predicate: proper ribbon whose Fourier edges are exclusively mid-edges (`E = E_mid`). -/
@[expose]
def IsMidSkeleton {n : ℕ} (R : Ribbon n) : Prop :=
  R.IsProper ∧ R.edgeSupport = R.midEdges

/-- Characterization of `Ribbon.IsMidSkeleton`. -/
theorem isMidSkeleton_iff {n : ℕ} (R : Ribbon n) :
    R.IsMidSkeleton ↔ R.IsProper ∧ R.edgeSupport = R.midEdges := Iff.rfl

/-- The mid-skeleton obtained from `R` by keeping only `R.midEdges`. -/
@[expose]
def midSkeleton {n : ℕ} (R : Ribbon n) : Ribbon n :=
  R.withEdges R.midEdges (fun _ he ↦ (Finset.mem_filter.mp he).1)

/-- Vertex set of `R.midSkeleton`. -/
@[simp] theorem midSkeleton_V {n : ℕ} (R : Ribbon n) : R.midSkeleton.V = R.V := rfl

/-- Edge multiset of `R.midSkeleton`. -/
@[simp] theorem midSkeleton_E {n : ℕ} (R : Ribbon n) : R.midSkeleton.E = R.midEdges.val := rfl

/-- Left boundary of `R.midSkeleton`. -/
@[simp] theorem midSkeleton_A {n : ℕ} (R : Ribbon n) : R.midSkeleton.A = R.A := rfl

/-- Right boundary of `R.midSkeleton`. -/
@[simp] theorem midSkeleton_B {n : ℕ} (R : Ribbon n) : R.midSkeleton.B = R.B := rfl

/-- Edge support of `R.midSkeleton`. -/
@[simp] theorem midSkeleton_edgeSupport {n : ℕ} (R : Ribbon n) :
    R.midSkeleton.edgeSupport = R.midEdges := by
  ext e; simp [Ribbon.edgeSupport_eq]

/-- `R.midSkeleton` is always a mid-skeleton. -/
theorem midSkeleton_isMidSkeleton {n : ℕ} (R : Ribbon n) : R.midSkeleton.IsMidSkeleton := by
  have hE : R.midSkeleton.edgeSupport = R.midEdges := by
    ext e; simp [midSkeleton, Ribbon.edgeSupport_eq]
  refine ⟨Ribbon.isProper_iff.mpr R.midEdges.nodup, ?_⟩
  rw [hE]
  ext e
  simp only [Ribbon.midEdges_eq, Finset.mem_filter]
  rw [hE]
  exact ⟨fun h ↦ ⟨Finset.mem_filter.mpr h, h.2⟩, fun h ↦ Finset.mem_filter.mp h.1⟩

/-- Vertices in `R.V \ (R.A ∪ R.B)` reachable from `(R.A ∪ R.B) \ (R.A ∩ R.B)` via mid-edges. -/
@[expose] noncomputable def connFromOuter {n : ℕ} (R : Ribbon n) : Finset (Fin n) := by
  classical
  exact (R.V \ (R.A ∪ R.B)).filter fun v ↦
    ∃ u ∈ (R.A ∪ R.B) \ (R.A ∩ R.B), R.midSkeleton.simpleGraph.Reachable v u

/-- Filter formula for `Ribbon.connFromOuter`. -/
theorem connFromOuter_eq {n : ℕ} (R : Ribbon n) :
    R.connFromOuter = @Finset.filter _ (fun v ↦
      ∃ u ∈ (R.A ∪ R.B) \ (R.A ∩ R.B), R.midSkeleton.simpleGraph.Reachable v u)
      (Classical.decPred _) (R.V \ (R.A ∪ R.B)) := by
  classical unfold connFromOuter; ext; simp

/-- Vertices in `R.V \ (R.A ∪ R.B)` not reachable from `(R.A ∪ R.B) \ (R.A ∩ R.B)` via mid-edges. -/
@[expose] noncomputable def disconnVerts {n : ℕ} (R : Ribbon n) : Finset (Fin n) :=
  (R.V \ (R.A ∪ R.B)) \ R.connFromOuter

/-- Set-difference formula for `Ribbon.disconnVerts`. -/
theorem disconnVerts_eq {n : ℕ} (R : Ribbon n) :
    R.disconnVerts = (R.V \ (R.A ∪ R.B)) \ R.connFromOuter := rfl

/-- Connected components of `R.midSkeleton.simpleGraph` on `R.disconnVerts`. -/
@[expose] noncomputable def disconnComps {n : ℕ} (R : Ribbon n) : Finset (Finset (Fin n)) := by
  classical
  exact R.disconnVerts.image fun v ↦
    R.disconnVerts.filter fun w ↦ R.midSkeleton.simpleGraph.Reachable v w

/-- Image formula for `Ribbon.disconnComps`. -/
theorem disconnComps_eq {n : ℕ} (R : Ribbon n) :
    R.disconnComps = @Finset.image _ _ (Classical.decEq _) (fun v ↦
      @Finset.filter _ (fun w ↦ R.midSkeleton.simpleGraph.Reachable v w)
        (Classical.decPred _) R.disconnVerts) R.disconnVerts := by
  classical
  unfold disconnComps; ext s; simp only [Finset.mem_image]

/-- Every component `C ∈ R.disconnComps` is nonempty and contained in `R.disconnVerts`. -/
theorem disconnComps_nonempty_and_subset {n : ℕ} (R : Ribbon n) {C : Finset (Fin n)}
    (hC : C ∈ R.disconnComps) : C.Nonempty ∧ C ⊆ R.disconnVerts := by
  classical
  unfold disconnComps at hC
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
  exact ⟨⟨v, Finset.mem_filter.mpr ⟨hv, SimpleGraph.Reachable.refl v⟩⟩, Finset.filter_subset _ _⟩

/-- Distinct components in `R.disconnComps` are disjoint, and their union is `R.disconnVerts`. -/
theorem disconnComps_partition {n : ℕ} (R : Ribbon n) :
    (R.disconnComps : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    R.disconnComps.biUnion id = R.disconnVerts := by
  classical
  constructor
  · intro C₁ hC₁ C₂ hC₂ hne
    unfold disconnComps at hC₁ hC₂
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hC₂
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hr₁ := (Finset.mem_filter.mp hx₁).2
    have hr₂ := (Finset.mem_filter.mp hx₂).2
    apply hne; ext w; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hw, hr⟩ ↦ ⟨hw, (hr₂.trans hr₁.symm).trans hr⟩,
      fun ⟨hw, hr⟩ ↦ ⟨hw, (hr₁.trans hr₂.symm).trans hr⟩⟩
  · ext v
    simp only [Finset.mem_biUnion, id]
    constructor
    · rintro ⟨C, hC, hvC⟩
      exact (disconnComps_nonempty_and_subset R hC).2 hvC
    · intro hv
      refine ⟨R.disconnVerts.filter fun w ↦ R.midSkeleton.simpleGraph.Reachable v w, ?_,
        Finset.mem_filter.mpr ⟨hv, SimpleGraph.Reachable.refl v⟩⟩
      unfold disconnComps
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

/-- `R.abEdges` decomposes disjointly into edges to `connFromOuter` and edges to each component
`C ∈ R.disconnComps`. -/
theorem abEdges_partition {n : ℕ} (R : Ribbon n) :
    Disjoint (crossEdges (R.A ∩ R.B) R.connFromOuter)
      (R.disconnComps.biUnion fun C ↦ crossEdges (R.A ∩ R.B) C) ∧
    (R.disconnComps : Set (Finset (Fin n))).PairwiseDisjoint
      (fun C ↦ crossEdges (R.A ∩ R.B) C) ∧
    crossEdges (R.A ∩ R.B) R.connFromOuter ∪
      (R.disconnComps.biUnion fun C ↦ crossEdges (R.A ∩ R.B) C) = R.abEdges := by
  classical
  have hdisj_AB_W : Disjoint (R.A ∩ R.B) (R.V \ (R.A ∪ R.B)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h1).1)
  have huniq_W : ∀ {e : NonDiagEdge n} {v₁ v₂ : Fin n},
      (∃ u ∈ R.A ∩ R.B, u ∈ e.1) → v₁ ∈ R.V \ (R.A ∪ R.B) → v₂ ∈ R.V \ (R.A ∪ R.B) →
      v₁ ∈ e.1 → v₂ ∈ e.1 → v₁ = v₂ := by
    intro ⟨e, _⟩ v₁ v₂ ⟨u, hu, hue⟩ hv₁ hv₂ hv₁e hv₂e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hue hv₁e hv₂e
      rcases hue with rfl | rfl
      · have ha1 : v₁ ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_AB_W hu (h ▸ hv₁)
        have ha2 : v₂ ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_AB_W hu (h ▸ hv₂)
        rcases hv₁e with h1 | rfl
        · exact (ha1 h1).elim
        · rcases hv₂e with h2 | rfl
          · exact (ha2 h2).elim
          · rfl
      · have hb1 : v₁ ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_AB_W hu (h ▸ hv₁)
        have hb2 : v₂ ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_AB_W hu (h ▸ hv₂)
        rcases hv₁e with rfl | h1
        · rcases hv₂e with rfl | h2
          · rfl
          · exact (hb2 h2).elim
        · exact (hb1 h1).elim
  have hpart := disconnComps_partition R
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨hu, ⟨v₁, hv₁, hv₁e⟩⟩ := mem_crossEdges.mp he1
    obtain ⟨C, hC, heC⟩ := Finset.mem_biUnion.mp he2
    obtain ⟨_, ⟨v₂, hv₂, hv₂e⟩⟩ := mem_crossEdges.mp heC
    have hv₁W : v₁ ∈ R.V \ (R.A ∪ R.B) := (Finset.mem_filter.mp hv₁).1
    have hv₂D : v₂ ∈ R.disconnVerts := (disconnComps_nonempty_and_subset R hC).2 hv₂
    have heq := huniq_W hu hv₁W (Finset.mem_sdiff.mp hv₂D).1 hv₁e hv₂e
    exact (Finset.mem_sdiff.mp hv₂D).2 (heq ▸ hv₁)
  · intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨hu, ⟨v₁, hv₁, hv₁e⟩⟩ := mem_crossEdges.mp he1
    obtain ⟨_, ⟨v₂, hv₂, hv₂e⟩⟩ := mem_crossEdges.mp he2
    have hv₁D := (disconnComps_nonempty_and_subset R hC₁).2 hv₁
    have hv₂D := (disconnComps_nonempty_and_subset R hC₂).2 hv₂
    have heq := huniq_W hu (Finset.mem_sdiff.mp hv₁D).1 (Finset.mem_sdiff.mp hv₂D).1 hv₁e hv₂e
    exact Finset.disjoint_left.mp (hpart.1 hC₁ hC₂ hne) hv₁ (heq ▸ hv₂)
  · ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, abEdges, mem_crossEdges]
    constructor
    · rintro (⟨hu, ⟨v, hv, hve⟩⟩ | ⟨C, hC, hu, ⟨v, hv, hve⟩⟩)
      · exact ⟨hu, ⟨v, (Finset.mem_filter.mp hv).1, hve⟩⟩
      · exact ⟨hu, ⟨v, (Finset.mem_sdiff.mp ((disconnComps_nonempty_and_subset R hC).2 hv)).1,
          hve⟩⟩
    · rintro ⟨hu, ⟨v, hvW, hve⟩⟩
      by_cases hvc : v ∈ R.connFromOuter
      · exact Or.inl ⟨hu, ⟨v, hvc, hve⟩⟩
      · have hvD : v ∈ R.disconnVerts := Finset.mem_sdiff.mpr ⟨hvW, hvc⟩
        rw [← hpart.2, Finset.mem_biUnion] at hvD
        obtain ⟨C, hC, hvC⟩ := hvD
        exact Or.inr ⟨C, hC, hu, ⟨v, hvC, hve⟩⟩

/-! ### Invariance under boundary and `A ∩ B`-incident edges -/

/-- Helper: suffix of a walk from its last visit to a set `S`. -/
private lemma walk_suffix_last_hit {V : Type*} {G : SimpleGraph V} {S : Finset V} {a b : V}
    (w : G.Walk a b) (ha : a ∈ S) :
    ∃ a' ∈ S, ∃ q : G.Walk a' b,
      (∀ x ∈ q.support, x ∈ w.support) ∧ ∀ x ∈ q.support.tail, x ∉ S := by
  induction w with
  | @nil u =>
    exact ⟨u, ha, SimpleGraph.Walk.nil, fun _ hx ↦ hx, fun _ hx ↦ by simp at hx⟩
  | @cons u z v huz p ih =>
    by_cases hp : ∃ s ∈ p.support, s ∈ S
    · -- First take the prefix up to `s`, no — simpler: recurse directly on `p` via strong length!
      have hrec : ∀ {x y : V} (r : G.Walk x y), (∃ s ∈ r.support, s ∈ S) →
          ∃ s ∈ S, ∃ q : G.Walk s y,
            (∀ t ∈ q.support, t ∈ r.support) ∧ ∀ t ∈ q.support.tail, t ∉ S := by
        intro x y r
        induction r with
        | @nil t =>
          intro ⟨s, hs, hsS⟩
          have hst : s = t := by simpa using hs
          subst hst
          exact ⟨s, hsS, SimpleGraph.Walk.nil, fun _ h ↦ h, fun _ h ↦ by simp at h⟩
        | @cons a₁ b₁ c₁ hab₁ r' ihr =>
          intro hhit
          by_cases hr' : ∃ s ∈ r'.support, s ∈ S
          · obtain ⟨s, hsS, q, hqsub, hqtail⟩ := ihr hr'
            exact ⟨s, hsS, q, fun t ht ↦ List.mem_cons_of_mem a₁ (hqsub t ht), hqtail⟩
          · push Not at hr'
            obtain ⟨s, hs, hsS⟩ := hhit
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hs
            rcases hs with rfl | hs'
            · exact ⟨s, hsS, SimpleGraph.Walk.cons hab₁ r', fun _ h ↦ h,
                fun t ht ↦ hr' t (by simpa using ht)⟩
            · exact (hr' s hs' hsS).elim
      obtain ⟨s, hsS, q, hqsub, hqtail⟩ := hrec p hp
      exact ⟨s, hsS, q, fun t ht ↦ List.mem_cons_of_mem u (hqsub t ht), hqtail⟩
    · push Not at hp
      exact ⟨u, ha, SimpleGraph.Walk.cons huz p, fun _ h ↦ h,
        fun t ht ↦ hp t (by simpa using ht)⟩

/-- Helper: any walk in `R` avoiding `R.B` and starting in `R.A` trims to a walk in `R.midSkeleton`
with the same endpoint. -/
theorem reachableAvoiding_midSkeleton {n : ℕ} (R : Ribbon n) :
    reachableAvoiding R.simpleGraph R.A R.B =
      reachableAvoiding R.midSkeleton.simpleGraph R.A R.B := by
  classical
  have hsub : ∀ {u v : Fin n}, R.midSkeleton.simpleGraph.Adj u v → R.simpleGraph.Adj u v := by
    intro u v h
    rw [Ribbon.simpleGraph_adj] at h ⊢
    simp only [midSkeleton, Ribbon.withEdges_E,
      Finset.mem_val] at h
    exact ⟨h.1, Multiset.mem_toFinset.mp (Finset.mem_filter.mp h.2).1⟩
  ext x
  simp only [mem_reachableAvoiding]
  constructor
  · rintro ⟨a, ha, w, hnoB⟩
    obtain ⟨a', ha'A, q, hqsub, hqtail⟩ := walk_suffix_last_hit w ha
    let qp := q.toPath
    have hqp_noB : ∀ y ∈ qp.1.support, y ∉ R.B := fun y hy ↦
      hnoB y (hqsub y (SimpleGraph.Walk.support_toPath_subset_support q hy))
    have hqp_noA : ∀ y ∈ qp.1.support, y ≠ a' → y ∉ R.A := fun y hy hne ↦ by
      have hyq : y ∈ q.support := SimpleGraph.Walk.support_toPath_subset_support q hy
      cases q with
      | nil => exact (hne (by simpa using hyq)).elim
      | cons _ p =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hyq
        exact hqtail y (by simpa using hyq.resolve_left hne)
    have hlift : ∀ {r t : Fin n} (p : R.simpleGraph.Walk r t), p.IsPath →
        (∀ y ∈ p.support, y ∉ R.B) → (∀ y ∈ p.support, y ≠ r → y ∉ R.A) →
        ∃ p' : R.midSkeleton.simpleGraph.Walk r t, p'.support = p.support := by
      intro r t p
      induction p with
      | nil => intro _ _ _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons u v c huv tail iht =>
        intro hp hnb hna
        have hunot_tail : u ∉ tail.support := (List.nodup_cons.mp hp.support_nodup).1
        have hunotB : u ∉ R.B := hnb u (SimpleGraph.Walk.start_mem_support _)
        have hvnotB : v ∉ R.B := hnb v (by simp [SimpleGraph.Walk.support_cons])
        have hvnotA : v ∉ R.A := hna v (by simp [SimpleGraph.Walk.support_cons]) huv.ne.symm
        obtain ⟨hne, hmem⟩ := Ribbon.simpleGraph_adj.mp huv
        have hmid : ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ R.midEdges := by
          refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, ?_, ?_, ?_⟩
          · intro hall; exact hvnotA (hall v (Sym2.mem_mk_right u v))
          · intro hall; exact hunotB (hall u (Sym2.mem_mk_left u v))
          · intro z hz hzAB
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact hunotB (Finset.mem_inter.mp hzAB).2
            · exact hvnotB (Finset.mem_inter.mp hzAB).2
        have huv' : R.midSkeleton.simpleGraph.Adj u v := by
          rw [Ribbon.simpleGraph_adj]
          exact ⟨hne, by simpa [midSkeleton] using hmid⟩
        obtain ⟨q', hq'⟩ := iht hp.of_cons (fun z hz ↦ hnb z (List.mem_cons_of_mem u hz))
          (fun z hz _ ↦ hna z (List.mem_cons_of_mem u hz) (fun hzu ↦ hunot_tail (hzu ▸ hz)))
        exact ⟨SimpleGraph.Walk.cons huv' q', by simp [hq']⟩
    obtain ⟨p', hp'⟩ := hlift qp.1 qp.2 hqp_noB hqp_noA
    exact ⟨a', ha'A, p', fun y hy ↦ hqp_noB y (hp' ▸ hy)⟩
  · rintro ⟨a, ha, w, hnoB⟩
    exact ⟨a, ha, w.map ⟨id, fun h ↦ hsub h⟩, fun y hy ↦ by
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy; exact hnoB z hz⟩

/-- Vertex separators between `R.A` and `T ⊇ R.B` are identical in `R` and `R.midSkeleton`. -/
theorem isVertexSep_midSkeleton_iff {n : ℕ} (R : Ribbon n) {T S : Finset (Fin n)} (hBT : R.B ⊆ T) :
    IsVertexSep R.simpleGraph R.A T S ↔ IsVertexSep R.midSkeleton.simpleGraph R.A T S := by
  classical
  have hsub : ∀ {u v : Fin n}, R.midSkeleton.simpleGraph.Adj u v → R.simpleGraph.Adj u v := by
    intro u v h
    rw [Ribbon.simpleGraph_adj] at h ⊢
    simp only [midSkeleton, Ribbon.withEdges_E,
      Finset.mem_val] at h
    exact ⟨h.1, Multiset.mem_toFinset.mp (Finset.mem_filter.mp h.2).1⟩
  constructor
  · intro hS a ha b hb w
    obtain ⟨x, hx, hxS⟩ := hS a ha b hb (w.map ⟨id, fun h ↦ hsub h⟩)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, hz, hxS⟩
  · intro hS a ha b hb w
    by_contra hnoS
    push Not at hnoS
    obtain ⟨a', ha'A, q₁, hq₁sub, hq₁tail⟩ := walk_suffix_last_hit w ha
    let q₁p := q₁.toPath
    have hq₁p_noS : ∀ y ∈ q₁p.1.support, y ∉ S := fun y hy ↦
      hnoS y (hq₁sub y (SimpleGraph.Walk.support_toPath_subset_support q₁ hy))
    obtain ⟨b₂, hb₂T, q₂, _, hq₂noT, hq₂sub, _⟩ :=
      walk_first_hit q₁p.1 ⟨b, q₁p.1.end_mem_support, hb⟩
    let q₂p := q₂.toPath
    have hq₂p_noS : ∀ y ∈ q₂p.1.support, y ∉ S := fun y hy ↦
      hq₁p_noS y (hq₂sub y (SimpleGraph.Walk.support_toPath_subset_support q₂ hy))
    have hlift : ∀ {r t : Fin n} (p : R.simpleGraph.Walk r t), p.IsPath →
        (∀ y ∈ p.support, y ≠ r → y ∉ R.A) → (∀ y ∈ p.support, y ≠ t → y ∉ T) →
        ∃ p' : R.midSkeleton.simpleGraph.Walk r t, p'.support = p.support := by
      intro r t p
      induction p with
      | nil => intro _ _ _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons u v c huv tail iht =>
        intro hp hna hnt
        have hunot_tail : u ∉ tail.support := (List.nodup_cons.mp hp.support_nodup).1
        have huc : u ≠ c := fun h ↦ hunot_tail (h ▸ tail.end_mem_support)
        have hunotT : u ∉ T := hnt u (SimpleGraph.Walk.start_mem_support _) huc
        have hunotB : u ∉ R.B := fun h ↦ hunotT (hBT h)
        have hvnotA : v ∉ R.A := hna v (by simp [SimpleGraph.Walk.support_cons]) huv.ne.symm
        obtain ⟨hne, hmem⟩ := Ribbon.simpleGraph_adj.mp huv
        have hmid : ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ R.midEdges := by
          refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, ?_, ?_, ?_⟩
          · intro hall; exact hvnotA (hall v (Sym2.mem_mk_right u v))
          · intro hall; exact hunotB (hall u (Sym2.mem_mk_left u v))
          · intro z hz hzAB
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact hunotB (Finset.mem_inter.mp hzAB).2
            · exact hvnotA (Finset.mem_inter.mp hzAB).1
        have huv' : R.midSkeleton.simpleGraph.Adj u v := by
          rw [Ribbon.simpleGraph_adj]
          exact ⟨hne, by simpa [midSkeleton] using hmid⟩
        obtain ⟨q', hq'⟩ := iht hp.of_cons
          (fun z hz _ ↦ hna z (List.mem_cons_of_mem u hz) (fun hzu ↦ hunot_tail (hzu ▸ hz)))
          (fun z hz hzc ↦ hnt z (List.mem_cons_of_mem u hz) hzc)
        exact ⟨SimpleGraph.Walk.cons huv' q', by simp [hq']⟩
    obtain ⟨p', hp'⟩ := hlift q₂p.1 q₂p.2
      (fun y hy hya ↦ by
        have hy1 : y ∈ q₁.support := SimpleGraph.Walk.support_toPath_subset_support q₁
          (hq₂sub y (SimpleGraph.Walk.support_toPath_subset_support q₂ hy))
        cases q₁ with
        | nil => exact (hya (by simpa using hy1)).elim
        | cons _ p =>
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy1
          exact hq₁tail y (by simpa using hy1.resolve_left hya))
      (fun y hy hyb ↦ hq₂noT y (SimpleGraph.Walk.support_toPath_subset_support q₂ hy) hyb)
    obtain ⟨x, hx, hxS⟩ := hS a' ha'A b₂ hb₂T p'
    exact hq₂p_noS x (hp' ▸ hx) hxS

/-- `mvsCard` between `R.A` and `T ⊇ R.B` agrees on `R` and `R.midSkeleton`. -/
theorem mvsCard_midSkeleton_eq {n : ℕ} (R : Ribbon n) {T : Finset (Fin n)} (hBT : R.B ⊆ T) :
    mvsCard R.simpleGraph R.A T = mvsCard R.midSkeleton.simpleGraph R.A T := by
  apply le_antisymm
  · obtain ⟨S, hSsep, hScard⟩ := exists_mvs R.midSkeleton.simpleGraph R.A T
    exact (mvsCard_le_card ((isVertexSep_midSkeleton_iff R hBT).mpr hSsep)).trans_eq hScard
  · obtain ⟨S, hSsep, hScard⟩ := exists_mvs R.simpleGraph R.A T
    exact (mvsCard_le_card ((isVertexSep_midSkeleton_iff R hBT).mp hSsep)).trans_eq hScard

/-- For a proper ribbon `L` with no edges inside `L.B`, `L.IsLeft ↔ L.midSkeleton.IsLeft`. -/
theorem isLeft_iff_midSkeleton {n : ℕ} {L : Ribbon n} (hprop : L.IsProper)
    (hnoB : ∀ e ∈ L.E, ¬ ∀ x ∈ e.1, x ∈ L.B) :
    L.IsLeft ↔ L.midSkeleton.IsLeft := by
  have hmvs := mvsCard_midSkeleton_eq L (Finset.Subset.refl L.B)
  have hreach := reachableAvoiding_midSkeleton L
  have hMVS : ∀ S : Finset (Fin n),
      IsMinVertexSep L.simpleGraph L.A L.B S ↔
        IsMinVertexSep L.midSkeleton.simpleGraph L.A L.B S := fun S ↦ by
    simp only [isMinVertexSep_iff, isVertexSep_midSkeleton_iff L (Finset.Subset.refl L.B), hmvs]
  have hnoB_sk : ∀ e ∈ L.midSkeleton.E, ¬ ∀ x ∈ e.1, x ∈ L.midSkeleton.B := fun e he ↦ by
    simp only [midSkeleton, Ribbon.withEdges_E, Finset.mem_val, Ribbon.midEdges_eq,
      Finset.mem_filter] at he
    exact he.2.2.1
  constructor
  · intro hL
    refine ⟨L.midSkeleton_isMidSkeleton.1, fun S hSV ↦ (hMVS S).symm.trans (hL.2.1 S hSV),
      hnoB_sk, fun x hxV hxnotB ↦ hreach ▸ hL.2.2.2 x hxV hxnotB⟩
  · intro hsk
    refine ⟨hprop, fun S hSV ↦ (hMVS S).trans (hsk.2.1 S hSV), hnoB,
      fun x hxV hxnotB ↦ hreach.symm ▸ hsk.2.2.2 x hxV hxnotB⟩

/-- `T.IsMiddle ↔ T.midSkeleton.IsMiddle` for every ribbon `T`. -/
theorem isMiddle_iff_midSkeleton {n : ℕ} (T : Ribbon n) :
    T.IsMiddle ↔ T.midSkeleton.IsMiddle := by
  have hagree : ∀ e : NonDiagEdge n,
      (¬ ∀ x ∈ e.1, x ∈ T.A) → (¬ ∀ x ∈ e.1, x ∈ T.B) → (∀ x ∈ e.1, x ∉ T.A ∩ T.B) →
      (e ∈ T.E ↔ e ∈ T.midSkeleton.E) := fun e h1 h2 h3 ↦ by
    simp only [midSkeleton, Ribbon.withEdges_E, Finset.mem_val, Ribbon.midEdges_eq,
      Finset.mem_filter, Ribbon.edgeSupport_eq, Multiset.mem_toFinset]
    exact ⟨fun he ↦ ⟨he, h1, h2, h3⟩, fun h ↦ h.1⟩
  have hL := factoring_ignores_indicators (L₁ := T) (L₂ := T.midSkeleton) rfl rfl rfl hagree ∅
  have hR := factoring_ignores_indicators (L₁ := T.transpose) (L₂ := T.midSkeleton.transpose)
    rfl rfl rfl (fun e h1 h2 h3 ↦ hagree e h2 h1
      (fun x hx hxAB ↦ h3 x hx (Finset.inter_comm T.A T.B ▸ hxAB))) ∅
  have htr_g : ∀ R : Ribbon n, R.transpose.simpleGraph = R.simpleGraph := fun R ↦ by
    ext u v; simp [Ribbon.simpleGraph_adj]
  have hlmvs_eq : T.lmvs = T.midSkeleton.lmvs := by
    have h1 := hL.1
    rw [augRight_lmvs, augRight_lmvs] at h1
    simpa [Ribbon.lmvs_eq] using h1
  have hrmvs_eq : T.rmvs = T.midSkeleton.rmvs := by
    have h1 := hR.1
    rw [augRight_lmvs, augRight_lmvs, htr_g, htr_g] at h1
    simpa [Ribbon.rmvs_eq, Ribbon.transpose_lmvs, Ribbon.lmvs_eq] using h1
  have hlmvs_mid : ∀ R : Ribbon n,
      IsLeftmostMVS R.simpleGraph R.A R.B R.A ↔ R.lmvs = R.A := fun R ↦
    ⟨fun h ↦ (eq_lmvs_of_isLeftmostMVS h).symm,
     fun h ↦ Eq.subst (motive := fun S ↦ IsLeftmostMVS R.simpleGraph R.A R.B S) h
       (isLeftmostMVS_lmvs R.simpleGraph R.A R.B)⟩
  have hrmvs_mid : ∀ R : Ribbon n,
      IsRightmostMVS R.simpleGraph R.A R.B R.B ↔ R.rmvs = R.B := fun R ↦
    ⟨fun h ↦ (eq_rmvs_of_isRightmostMVS h).symm,
     fun h ↦ Eq.subst (motive := fun S ↦ IsRightmostMVS R.simpleGraph R.A R.B S) h
       (isRightmostMVS_rmvs R.simpleGraph R.A R.B)⟩
  rw [Ribbon.isMiddle_iff, Ribbon.isMiddle_iff, hlmvs_mid, hrmvs_mid, hlmvs_mid, hrmvs_mid,
    hlmvs_eq, hrmvs_eq]
  rfl

/-- `IsMiddleIntersectionRibbon G Tk G'` depends only on the mid-skeletons of `G, G'` and vertex
sets of `Tk`. -/
theorem isMiddleIntersection_iff_midSkeleton {n : ℕ} {G Tk G' : Ribbon n}
    (hGp : G.IsProper) (hGnoB : ∀ e ∈ G.E, ¬ ∀ x ∈ e.1, x ∈ G.B)
    (hG'p : G'.IsProper) (hG'noB : ∀ e ∈ G'.E, ¬ ∀ x ∈ e.1, x ∈ G'.B) :
    IsMiddleIntersectionRibbon G Tk G' ↔
      IsMiddleIntersectionRibbon G.midSkeleton Tk G'.midSkeleton := by
  have hIL : leftIntersectVerts G.midSkeleton Tk G'.midSkeleton = leftIntersectVerts G Tk G' := rfl
  have hIR : rightIntersectVerts G.midSkeleton Tk G'.midSkeleton =
      rightIntersectVerts G Tk G' := rfl
  have hG_mvs : IsMinVertexSep G.simpleGraph G.A (G.B ∪ leftIntersectVerts G Tk G') G.A ↔
      IsMinVertexSep G.midSkeleton.simpleGraph G.A (G.B ∪ leftIntersectVerts G Tk G') G.A := by
    simp only [isMinVertexSep_iff, isVertexSep_midSkeleton_iff G Finset.subset_union_left,
      mvsCard_midSkeleton_eq G Finset.subset_union_left]
  have hG'_mvs : IsMinVertexSep G'.simpleGraph G'.A (G'.B ∪ rightIntersectVerts G Tk G') G'.A ↔
      IsMinVertexSep G'.midSkeleton.simpleGraph G'.A (G'.B ∪ rightIntersectVerts G Tk G') G'.A := by
    simp only [isMinVertexSep_iff, isVertexSep_midSkeleton_iff G' Finset.subset_union_left,
      mvsCard_midSkeleton_eq G' Finset.subset_union_left]
  simp only [isMiddleIntersectionRibbon_iff]
  rw [hIL, hIR, isLeft_iff_midSkeleton hGp hGnoB, isLeft_iff_midSkeleton hG'p hG'noB,
    hG_mvs, hG'_mvs]
  rfl

/-- For a left ribbon `L`, `L.disconnVerts = ∅` (so `L.disconnComps = ∅`). -/
theorem disconnVerts_eq_empty_of_isLeft {n : ℕ} {L : Ribbon n} (hL : L.IsLeft) :
    L.disconnVerts = ∅ := by
  classical
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hvD
  obtain ⟨hvW, hvnotC⟩ := Finset.mem_sdiff.mp hvD
  have hvV : v ∈ L.V := (Finset.mem_sdiff.mp hvW).1
  have hvnotU : v ∉ L.A ∪ L.B := (Finset.mem_sdiff.mp hvW).2
  have hvnotB : v ∉ L.B := fun h ↦ hvnotU (Finset.mem_union_right _ h)
  have hreach := reachableAvoiding_midSkeleton L ▸ hL.2.2.2 v hvV hvnotB
  obtain ⟨a, haA, w, hnoB⟩ := mem_reachableAvoiding.mp hreach
  have hanotB : a ∉ L.B := hnoB a w.start_mem_support
  exact hvnotC (Finset.mem_filter.mpr ⟨hvW, a, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ haA,
    fun h ↦ hanotB (Finset.mem_inter.mp h).2⟩, ⟨w.reverse⟩⟩)

/-- **Connectivity characterization**: a ribbon `T` is connected to `T.A ∪ T.B` iff every
component `C ∈ T.disconnComps` has at least one edge of `T` to `T.A ∩ T.B`. -/
theorem connected_iff_disconnComps_hit {n : ℕ} (T : Ribbon n) :
    (∀ v ∈ T.V, ∃ u ∈ T.A ∪ T.B, T.simpleGraph.Reachable v u) ↔
      ∀ C ∈ T.disconnComps, (T.edgeSupport ∩ crossEdges (T.A ∩ T.B) C).Nonempty := by
  classical
  have hsk_le : ∀ {u v : Fin n}, T.midSkeleton.simpleGraph.Adj u v → T.simpleGraph.Adj u v := by
    intro u v h
    rw [Ribbon.simpleGraph_adj] at h ⊢
    simp only [midSkeleton, Ribbon.withEdges_E,
      Finset.mem_val] at h
    exact ⟨h.1, Multiset.mem_toFinset.mp (Finset.mem_filter.mp h.2).1⟩
  have hpart := disconnComps_partition T
  constructor
  · intro hconn C hC
    obtain ⟨⟨v₀, hv₀C⟩, hCsub⟩ := disconnComps_nonempty_and_subset T hC
    have hv₀V : v₀ ∈ T.V := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hCsub hv₀C)).1).1
    obtain ⟨u, huU, ⟨w⟩⟩ := hconn v₀ hv₀V
    -- Take first visit to `T.A ∪ T.B` along `w`!
    obtain ⟨u', hu'U, p, _, hpnoU, _, _⟩ := walk_first_hit w ⟨u, w.end_mem_support, huU⟩
    -- Walk `p` has length ≥ 1 (since `v₀ ∉ T.A ∪ T.B`)
    have hv₀notU : v₀ ∉ T.A ∪ T.B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hCsub hv₀C)).1).2
    -- Last edge before `u'` leaves `C` to `u'`!
    have hstep : ∃ x ∈ C, ∃ y ∈ T.A ∪ T.B, T.simpleGraph.Adj x y := by
      have hwalk : ∀ {a b : Fin n} (r : T.simpleGraph.Walk a b),
          a ∈ C → b ∈ T.A ∪ T.B → (∀ z ∈ r.support, z ≠ b → z ∉ T.A ∪ T.B) →
          ∃ x ∈ C, ∃ y ∈ T.A ∪ T.B, T.simpleGraph.Adj x y := by
        intro a b r
        induction r with
        | @nil z =>
          intro hzC hzU _
          exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hCsub hzC)).1).2 hzU).elim
        | @cons a₁ b₁ c₁ hab₁ r' ihr =>
          intro ha₁C hc₁U hno
          by_cases hb₁U : b₁ ∈ T.A ∪ T.B
          · exact ⟨a₁, ha₁C, b₁, hb₁U, hab₁⟩
          · -- `a₁ ∉ T.A ∪ T.B` and `b₁ ∉ T.A ∪ T.B`, so `{a₁, b₁}` is a mid-edge!
            have ha₁D : a₁ ∈ T.disconnVerts := hCsub ha₁C
            have ha₁notU : a₁ ∉ T.A ∪ T.B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha₁D).1).2
            obtain ⟨hne, hmem⟩ := Ribbon.simpleGraph_adj.mp hab₁
            have hmid : ⟨s(a₁, b₁), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ T.midEdges := by
              refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, ?_, ?_, ?_⟩
              · intro hall; exact ha₁notU (Finset.mem_union_left _ (hall a₁ (Sym2.mem_mk_left _ _)))
              · intro hall
                exact ha₁notU (Finset.mem_union_right _ (hall a₁ (Sym2.mem_mk_left _ _)))
              · intro z hz hzAB
                rcases Sym2.mem_iff.mp hz with rfl | rfl
                · exact ha₁notU (Finset.mem_union_left _ (Finset.mem_inter.mp hzAB).1)
                · exact hb₁U (Finset.mem_union_left _ (Finset.mem_inter.mp hzAB).1)
            have hab₁_sk : T.midSkeleton.simpleGraph.Adj a₁ b₁ := by
              rw [Ribbon.simpleGraph_adj]
              exact ⟨hne, by simpa [midSkeleton] using hmid⟩
            have hb₁V : b₁ ∈ T.V := T.hE _ hmem b₁ (Sym2.mem_mk_right _ _)
            have hb₁W : b₁ ∈ T.V \ (T.A ∪ T.B) := Finset.mem_sdiff.mpr ⟨hb₁V, hb₁U⟩
            have hb₁notC : b₁ ∉ T.connFromOuter := fun hbc ↦ by
              obtain ⟨_, u₀, hu₀, hru⟩ := Finset.mem_filter.mp hbc
              exact (Finset.mem_sdiff.mp ha₁D).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha₁D).1, u₀, hu₀,
                  hab₁_sk.reachable.trans hru⟩)
            have hb₁D : b₁ ∈ T.disconnVerts := Finset.mem_sdiff.mpr ⟨hb₁W, hb₁notC⟩
            have hb₁C : b₁ ∈ C := by
              unfold disconnComps at hC
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
              have hra := (Finset.mem_filter.mp ha₁C).2
              exact Finset.mem_filter.mpr ⟨hb₁D, hra.trans hab₁_sk.reachable⟩
            exact ihr hb₁C hc₁U (fun z hz hzc ↦ hno z (List.mem_cons_of_mem a₁ hz) hzc)
      exact hwalk p hv₀C hu'U hpnoU
    obtain ⟨x, hxC, y, hyU, hxy⟩ := hstep
    have hxD : x ∈ T.disconnVerts := hCsub hxC
    have hxnotU : x ∉ T.A ∪ T.B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxD).1).2
    have hyAB : y ∈ T.A ∩ T.B := by
      by_contra hynotAB
      obtain ⟨hne, hmem⟩ := Ribbon.simpleGraph_adj.mp hxy
      have hmid : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ T.midEdges := by
        refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, ?_, ?_, ?_⟩
        · intro hall; exact hxnotU (Finset.mem_union_left _ (hall x (Sym2.mem_mk_left _ _)))
        · intro hall; exact hxnotU (Finset.mem_union_right _ (hall x (Sym2.mem_mk_left _ _)))
        · intro z hz hzAB
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hxnotU (Finset.mem_union_left _ (Finset.mem_inter.mp hzAB).1)
          · exact hynotAB hzAB
      have hxy_sk : T.midSkeleton.simpleGraph.Adj x y := by
        rw [Ribbon.simpleGraph_adj]
        exact ⟨hne, by simpa [midSkeleton] using hmid⟩
      exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hxD).1, y, Finset.mem_sdiff.mpr ⟨hyU, hynotAB⟩, hxy_sk.reachable⟩)
    obtain ⟨hne, hmem⟩ := Ribbon.simpleGraph_adj.mp hxy
    refine ⟨⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩, Finset.mem_inter.mpr
      ⟨Multiset.mem_toFinset.mpr hmem, mem_crossEdges.mpr
        ⟨⟨y, hyAB, Sym2.mem_mk_right _ _⟩, ⟨x, hxC, Sym2.mem_mk_left _ _⟩⟩⟩⟩
  · intro hhit v hvV
    by_cases hvU : v ∈ T.A ∪ T.B
    · exact ⟨v, hvU, SimpleGraph.Reachable.refl v⟩
    · have hvW : v ∈ T.V \ (T.A ∪ T.B) := Finset.mem_sdiff.mpr ⟨hvV, hvU⟩
      by_cases hvc : v ∈ T.connFromOuter
      · obtain ⟨_, u, hu, hru⟩ := Finset.mem_filter.mp hvc
        exact ⟨u, (Finset.mem_sdiff.mp hu).1, SimpleGraph.Reachable.mono (fun _ _ h ↦ hsk_le h) hru⟩
      · have hvD : v ∈ T.disconnVerts := Finset.mem_sdiff.mpr ⟨hvW, hvc⟩
        rw [← hpart.2, Finset.mem_biUnion] at hvD
        obtain ⟨C, hC, hvC⟩ := hvD
        obtain ⟨e, he⟩ := hhit C hC
        obtain ⟨heT, heX⟩ := Finset.mem_inter.mp he
        obtain ⟨⟨u, huAB, hue⟩, ⟨w, hwC, hwe⟩⟩ := mem_crossEdges.mp heX
        have hvw_sk : T.midSkeleton.simpleGraph.Reachable v w := by
          unfold disconnComps at hC
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC
          exact (Finset.mem_filter.mp hvC).2.symm.trans (Finset.mem_filter.mp hwC).2
        have hwu : T.simpleGraph.Adj w u := by
          rcases e with ⟨⟨a, b⟩, hnd⟩
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
          have hwu_ne : w ≠ u := fun h ↦
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
              ((disconnComps_nonempty_and_subset T hC).2 hwC)).1).2
              (h ▸ Finset.mem_union_left _ (Finset.mem_inter.mp huAB).1)
          have hsym : s(w, u) = s(a, b) := by
            simp only [Sym2.mem_iff] at hue hwe
            rcases hwe with rfl | rfl <;> rcases hue with rfl | rfl
            · exact (hwu_ne rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hwu_ne rfl).elim
          rw [Ribbon.simpleGraph_adj]
          refine ⟨hwu_ne, ?_⟩
          have hEq : (⟨s(w, u), Sym2.mk_isDiag_iff.not.mpr hwu_ne⟩ : NonDiagEdge n) =
              ⟨s(a, b), hnd⟩ := Subtype.ext hsym
          rw [hEq]
          exact Multiset.mem_toFinset.mp heT
        exact ⟨u, Finset.mem_union_left _ (Finset.mem_inter.mp huAB).1,
          (SimpleGraph.Reachable.mono (fun _ _ h ↦ hsk_le h) hvw_sk).trans hwu.reachable⟩

end Ribbon


end Papers.arxiv_2111_09250
