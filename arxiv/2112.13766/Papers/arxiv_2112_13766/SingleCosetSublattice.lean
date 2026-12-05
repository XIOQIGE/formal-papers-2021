module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besfort Shala, "The Probabilistic Zeta
   Function of a Finite Lattice", arXiv:2112.13766, https://arxiv.org/abs/2112.13766, DOI:
   https://doi.org/10.1216/rmj.2024.54.1511. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Sublattice
public import Papers.arxiv_2112_13766.CosetEmbedding
public import Papers.arxiv_2112_13766.CosetLike
public import Papers.arxiv_2112_13766.DivisiblePartition
public import Papers.arxiv_2112_13766.GoodSublattices
public import Papers.arxiv_2112_13766.ProbabilisticZeta

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# Single-Coset Good Sublattice Isomorphism, Witnesses, and Open Questions

This module formalizes the closing remarks and open questions of Section 7 ("Questions") of
Besfort Shala, *"The Probabilistic Zeta Function of a Finite Lattice"* (Rocky Mountain J. Math.
54 (5), 1511–1526, 2024; `arXiv:2112.13766`):

* single-coset isomorphism $L \simeq_o \mathscr C(H)$ (`goodSublattice_singleCoset_orderIso`),
  with a proper single-coset witness in $\mathbb Z / 6 \mathbb Z$ (`goodSublatticeZMod6_oneCoset`)
  and impossibility of embedding $\Pi_4$ via a single coset
  (`not_orderIso_finpartition_four_goodSublattice_singleCoset`);
* formal statements of the remaining open questions:
  - `CosetEmbeddingPi4TwoCosetQuestion` (`paper.tex:380`),
  - `WeaklyNotStronglyAtomisticQuestion` (`paper.tex:384`, sentence 1),
  - `DivisiblePartitionWeaklyCosetLikeQuestion` (`paper.tex:384`, sentence 2).

## Main declarations

- `goodSublattice_singleCoset_orderIso`, `goodSublatticeZMod6_oneCoset`,
  `not_orderIso_finpartition_four_goodSublattice_singleCoset`
- `CosetEmbeddingPi4TwoCosetQuestion`, `cosetEmbeddingPi4TwoCosetQuestion_def`
- `WeaklyNotStronglyAtomisticQuestion`, `weaklyNotStronglyAtomisticQuestion_def`
- `DivisiblePartitionWeaklyCosetLikeQuestion`, `divisiblePartitionWeaklyCosetLikeQuestion_def`

## Source correspondence

- `paper.tex`, Section 7 (`lines 380–385`):
  - Single-coset remark & $\Pi_4$ 2-coset question (`paper.tex:380`):
    `goodSublattice_singleCoset_orderIso`,
    `not_orderIso_finpartition_four_goodSublattice_singleCoset`,
    `CosetEmbeddingPi4TwoCosetQuestion`
  - Question 2 (`paper.tex:384`): `WeaklyNotStronglyAtomisticQuestion`,
    `DivisiblePartitionWeaklyCosetLikeQuestion`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2112_13766

open Finset
open scoped Papers.arxiv_2112_13766 Pointwise

public section

/-! ### Single-Coset Good Sublattice Isomorphism and Open Questions -/

section SingleCosetAndOpenQuestions

private def rightMulCoset {G : Type*} [Group G] {H : Subgroup G} (x : G)
    (A : AffineMulCoset H) : AffineMulCoset G where
  carrier := {g : G | ∃ h ∈ A, g = (h : G) * x}
  mul_inv_mul_mem' := by
    rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩ _ ⟨h₃, hh₃, rfl⟩
    refine ⟨h₁ * h₂⁻¹ * h₃, A.mul_inv_mul_mem hh₁ hh₂ hh₃, ?_⟩
    simp [mul_assoc]

/-- **Single-Coset Isomorphism** (Section 7, `paper.tex:380`): if `L` is a good sublattice of
`𝒞(G)` with respect to `H ⊴ G` and all join-irreducible elements of `L` lie in the single coset
`H x = x H` (with `{x} ∈ L`), then `L ≃o 𝒞(H)`. -/
noncomputable def goodSublattice_singleCoset_orderIso {G : Type*} [Group G] [Fintype G]
    {L : Sublattice (AffineMulCoset G)} {H : Subgroup G} (hL : IsGoodSublatticeWith L H)
    {x : G} (hx : singletonCoset x ∈ L)
    (hsingle : ∀ g : G, singletonCoset g ∈ L → g ∈ x • (H : Set G)) :
    L ≃o AffineMulCoset H := by
  classical
  let _ : Nonempty L := ⟨⟨⊥, hL.bot_mem⟩⟩
  let _ : Fintype H := Fintype.ofFinite H
  let _ : BoundedOrder L := Fintype.toBoundedOrder L
  have hx_mem : ∀ h : H, singletonCoset ((h : G) * x) ∈ L := fun h ↦ by
    simpa only [cosetSMul_singletonCoset] using hL.smul_mem h.1 h.2 _ hx
  let φ : L → AffineMulCoset H := fun C ↦
    { carrier := {h : H | (h : G) * x ∈ C.1}
      mul_inv_mul_mem' := fun h₁ hh₁ h₂ hh₂ h₃ hh₃ ↦ by
        change ((h₁ * h₂⁻¹ * h₃ : H) : G) * x ∈ C.1
        have heq : ((h₁ * h₂⁻¹ * h₃ : H) : G) * x =
            ((h₁ : G) * x) * ((h₂ : G) * x)⁻¹ * ((h₃ : G) * x) := by
          simp [mul_assoc]
        rw [heq]
        exact C.1.mul_inv_mul_mem hh₁ hh₂ hh₃ }
  let ψ : AffineMulCoset H → L := fun A ↦
    (Finset.univ.filter (fun h : H ↦ h ∈ A)).sup fun h ↦ ⟨singletonCoset ((h : G) * x), hx_mem h⟩
  have hψ_coe (A : AffineMulCoset H) : (ψ A).1 = rightMulCoset x A := by
    refine le_antisymm ?_ ?_
    · have hcoe_sup (s : Finset H) (hs : ∀ h ∈ s, h ∈ A) :
          (s.sup fun h ↦ (⟨singletonCoset ((h : G) * x), hx_mem h⟩ : L)).1 ≤
            rightMulCoset x A := by
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sup_empty, sublattice_bot_eq_of_mem L hL.bot_mem]
          exact bot_le
        | @insert a s ha ih =>
          rw [Finset.sup_insert]
          refine sup_le ?_ (ih fun h hh ↦ hs h (Finset.mem_insert_of_mem hh))
          exact singletonCoset_le_iff.mpr ⟨a, hs a (Finset.mem_insert_self a s), rfl⟩
      exact hcoe_sup _ fun h hh ↦ (Finset.mem_filter.mp hh).2
    · rintro g ⟨h, hhA, rfl⟩
      have hle : (⟨singletonCoset ((h : G) * x), hx_mem h⟩ : L) ≤ ψ A :=
        Finset.le_sup (f := fun k : H ↦ (⟨singletonCoset ((k : G) * x), hx_mem k⟩ : L))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hhA⟩)
      exact (Subtype.coe_le_coe.mpr hle) (mem_singletonCoset.mpr rfl)
  have hleft (C : L) : ψ (φ C) = C := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun h hh ↦ ?_
      have hmem : (h : G) * x ∈ C.1 := (Finset.mem_filter.mp hh).2
      exact Subtype.coe_le_coe.mp (singletonCoset_le_iff.mpr hmem)
    · conv_lhs => rw [← sup_joinIrredsBelow C]
      refine Finset.sup_le fun j hj ↦ ?_
      obtain ⟨hj_irr, hj_le⟩ := mem_joinIrredsBelow.mp hj
      obtain ⟨g, hg⟩ := (hL.supIrred_iff_exists_singleton).mp hj_irr
      have hgL : singletonCoset g ∈ L := hg ▸ j.2
      have hx' : x⁻¹ * g ∈ H := (mem_leftCoset_iff x).mp (hsingle g hgL)
      have hg_conj : g * x⁻¹ ∈ H := by
        simpa [mul_assoc] using hL.normal.conj_mem (x⁻¹ * g) hx' x
      have hmem_A : ⟨g * x⁻¹, hg_conj⟩ ∈ φ C := by
        change (g * x⁻¹ : G) * x ∈ C.1
        have hj_sub : singletonCoset g ≤ C.1 := hg ▸ Subtype.coe_le_coe.mpr hj_le
        simpa [mul_assoc] using singletonCoset_le_iff.mp hj_sub
      have hle : (⟨singletonCoset ((⟨g * x⁻¹, hg_conj⟩ : H).1 * x),
          hx_mem ⟨g * x⁻¹, hg_conj⟩⟩ : L) ≤ ψ (φ C) :=
        Finset.le_sup (f := fun k : H ↦ (⟨singletonCoset ((k : G) * x), hx_mem k⟩ : L))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_A⟩)
      have hsub : singletonCoset g ≤ (ψ (φ C)).1 := by
        simpa [mul_assoc] using Subtype.coe_le_coe.mpr hle
      exact Subtype.coe_le_coe.mp (hg.symm ▸ hsub)
  have hψ_mono {A B : AffineMulCoset H} (hAB : A ≤ B) : ψ A ≤ ψ B :=
    Finset.sup_le fun h hh ↦ Finset.le_sup
      (f := fun k : H ↦ (⟨singletonCoset ((k : G) * x), hx_mem k⟩ : L))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hAB (Finset.mem_filter.mp hh).2⟩)
  refine
    { toFun := φ
      invFun := ψ
      left_inv := hleft
      right_inv := fun A ↦ ?_
      map_rel_iff' := fun {C₁ C₂} ↦ ?_ }
  · ext h
    change (h : G) * x ∈ (ψ A).1 ↔ h ∈ A
    rw [hψ_coe]
    refine ⟨fun ⟨h', hh'A, heq⟩ ↦ ?_, fun hhA ↦ ⟨h, hhA, rfl⟩⟩
    have h_eq : h = h' := Subtype.ext (mul_right_cancel heq)
    exact h_eq ▸ hh'A
  · refine ⟨fun h ↦ hleft C₁ ▸ hleft C₂ ▸ hψ_mono h, fun h k hk ↦ ?_⟩
    exact Subtype.coe_le_coe.mpr h hk

/-- Non-vacuity witness for `goodSublattice_singleCoset_orderIso`: in `𝒞(ℤ / 6ℤ)`, the
$5$-element sublattice `{⊥, {1}, {3}, {5}, {1, 3, 5}}` is a proper good sublattice whose atoms
occupy the single nontrivial coset `1 + ⟨2⟩ = {1, 3, 5}`. -/
theorem goodSublatticeZMod6_oneCoset :
    ∃ (L : Sublattice (AffineMulCoset (Multiplicative (ZMod 6))))
      (H : Subgroup (Multiplicative (ZMod 6))),
      IsGoodSublatticeWith L H ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
        singletonCoset (.ofAdd (1 : ZMod 6)) ∈ L ∧
        (∀ g, singletonCoset g ∈ L →
          g ∈ Multiplicative.ofAdd (1 : ZMod 6) • (H : Set (Multiplicative (ZMod 6)))) ∧
        (⊤ : AffineMulCoset (Multiplicative (ZMod 6))) ∉ L := by
  let k6 : Subgroup (Multiplicative (ZMod 6)) :=
    Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))
  have hk6 : ∀ {x : Multiplicative (ZMod 6)},
      x ∈ k6 ↔ x = .ofAdd 0 ∨ x = .ofAdd 2 ∨ x = .ofAdd 4 := by
    intro x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have h3 : (Multiplicative.ofAdd (2 : ZMod 6)) ^ (3 : ℤ) = 1 := by
        change Multiplicative.ofAdd ((3 : ℤ) • (2 : ZMod 6)) = 1
        simp only [zsmul_eq_mul]; rfl
      have hmod : m = 3 * (m / 3) + m % 3 := (Int.mul_ediv_add_emod m 3).symm
      rw [hmod, zpow_add, zpow_mul, h3, one_zpow, one_mul]
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;> rw [h]
      · left; rw [zpow_zero]; rfl
      · right; left; exact zpow_one _
      · right; right
        rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, ← ofAdd_add]
        rfl
    · rintro (rfl | rfl | rfl)
      · exact k6.one_mem
      · exact Subgroup.mem_zpowers _
      · have : Multiplicative.ofAdd (4 : ZMod 6) =
            Multiplicative.ofAdd (2 : ZMod 6) * Multiplicative.ofAdd (2 : ZMod 6) := by
          rw [← ofAdd_add]; congr 1
        exact this ▸ k6.mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
  let s1 := singletonCoset (Multiplicative.ofAdd (1 : ZMod 6))
  let s3 := singletonCoset (Multiplicative.ofAdd (3 : ZMod 6))
  let s5 := singletonCoset (Multiplicative.ofAdd (5 : ZMod 6))
  let c135 := AffineMulCoset.ofLeftCoset (Multiplicative.ofAdd (1 : ZMod 6)) k6
  have hmem_c (k : ZMod 6) : Multiplicative.ofAdd k ∈ c135 ↔ k = 1 ∨ k = 3 ∨ k = 5 := by
    simp only [c135, AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff, SetLike.mem_coe, hk6]
    rw [← ofAdd_neg, ← ofAdd_add]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    revert k; decide
  have hs_le (a : ZMod 6) (ha : a = 1 ∨ a = 3 ∨ a = 5) :
      singletonCoset (Multiplicative.ofAdd a) ≤ c135 :=
    singletonCoset_le_iff.mpr ((hmem_c a).mpr ha)
  have hc_eq (a : ZMod 6) (ha : a = 1 ∨ a = 3 ∨ a = 5) :
      AffineMulCoset.ofLeftCoset (Multiplicative.ofAdd a) k6 = c135 := by
    ext x
    obtain ⟨m, rfl⟩ : ∃ m : ZMod 6, Multiplicative.ofAdd m = x := ⟨Multiplicative.toAdd x, rfl⟩
    rw [hmem_c m]
    simp only [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff, SetLike.mem_coe, hk6]
    rw [← ofAdd_neg, ← ofAdd_add]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rcases ha with rfl | rfl | rfl <;> revert m <;> decide
  have hs_sup (a b : ZMod 6) (ha : a = 1 ∨ a = 3 ∨ a = 5) (hb : b = 1 ∨ b = 3 ∨ b = 5)
      (hab : a ≠ b) : singletonCoset (Multiplicative.ofAdd a) ⊔
        singletonCoset (Multiplicative.ofAdd b) = c135 := by
    rw [singletonCoset_def, singletonCoset_def, ofLeftCoset_sup_ofLeftCoset,
      sup_bot_eq, sup_bot_eq]
    have hcl : Subgroup.closure ({(Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b} :
        Set (Multiplicative (ZMod 6))) = k6 := by
      have hd : -a + b = 2 ∨ -a + b = 4 := by
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact absurd rfl hab | decide
      have hdiff : (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b =
          Multiplicative.ofAdd (-a + b) := by
        rw [← ofAdd_neg, ← ofAdd_add]
      refine le_antisymm ((Subgroup.closure_le k6).mpr (Set.singleton_subset_iff.mpr ?_))
        (Subgroup.zpowers_le.mpr ?_)
      · rw [hdiff, SetLike.mem_coe, hk6]
        rcases hd with h | h <;> simp [h]
      · rcases hd with h | h
        · have h2 : (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b =
              Multiplicative.ofAdd (2 : ZMod 6) := by rw [hdiff, h]
          rw [← h2]; exact Subgroup.subset_closure rfl
        · have h4 : (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b =
              Multiplicative.ofAdd (4 : ZMod 6) := by rw [hdiff, h]
          have h24 : Multiplicative.ofAdd (2 : ZMod 6) =
              (Multiplicative.ofAdd (4 : ZMod 6))⁻¹ := by
            rw [← ofAdd_neg]; congr 1
          rw [h24, ← h4]
          exact Subgroup.inv_mem _ (Subgroup.subset_closure rfl)
    rw [hcl]
    exact hc_eq a ha
  have hs_inf (a b : ZMod 6) (hab : a ≠ b) :
      singletonCoset (Multiplicative.ofAdd a) ⊓ singletonCoset (Multiplicative.ofAdd b) = ⊥ := by
    ext x
    simp only [AffineMulCoset.mem_inf, mem_singletonCoset, AffineMulCoset.notMem_bot, iff_false]
    rintro ⟨rfl, h2⟩
    exact hab (congrArg Multiplicative.toAdd h2)
  have hs1c : s1 ≤ c135 := hs_le 1 (Or.inl rfl)
  have hs3c : s3 ≤ c135 := hs_le 3 (Or.inr (Or.inl rfl))
  have hs5c : s5 ≤ c135 := hs_le 5 (Or.inr (Or.inr rfl))
  let L : Sublattice (AffineMulCoset (Multiplicative (ZMod 6))) :=
    { carrier := {C | C = ⊥ ∨ C = s1 ∨ C = s3 ∨ C = s5 ∨ C = c135}
      supClosed' := by
        have hs13 : s1 ⊔ s3 = c135 := hs_sup 1 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide)
        have hs15 : s1 ⊔ s5 = c135 := hs_sup 1 5 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide)
        have hs35 : s3 ⊔ s5 = c135 :=
          hs_sup 3 5 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide)
        rintro _ (rfl | rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq, bot_sup_eq, sup_bot_eq, sup_idem, true_or, or_true]
        all_goals
          first
          | exact Or.inr (Or.inr (Or.inr (Or.inr hs13)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (sup_comm s3 s1 ▸ hs13))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr hs15)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (sup_comm s5 s1 ▸ hs15))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr hs35)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (sup_comm s5 s3 ▸ hs35))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (sup_of_le_right hs1c))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (sup_of_le_left hs1c))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (sup_of_le_right hs3c))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (sup_of_le_left hs3c))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (sup_of_le_right hs5c))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (sup_of_le_left hs5c))))
      infClosed' := by
        have hi13 : s1 ⊓ s3 = ⊥ := hs_inf 1 3 (by decide)
        have hi15 : s1 ⊓ s5 = ⊥ := hs_inf 1 5 (by decide)
        have hi35 : s3 ⊓ s5 = ⊥ := hs_inf 3 5 (by decide)
        rintro _ (rfl | rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq, bot_inf_eq, inf_bot_eq, inf_idem, true_or, or_true]
        all_goals
          first
          | exact Or.inl hi13
          | exact Or.inl (inf_comm s3 s1 ▸ hi13)
          | exact Or.inl hi15
          | exact Or.inl (inf_comm s5 s1 ▸ hi15)
          | exact Or.inl hi35
          | exact Or.inl (inf_comm s5 s3 ▸ hi35)
          | exact Or.inr (Or.inl (inf_of_le_left hs1c))
          | exact Or.inr (Or.inl (inf_of_le_right hs1c))
          | exact Or.inr (Or.inr (Or.inl (inf_of_le_left hs3c)))
          | exact Or.inr (Or.inr (Or.inl (inf_of_le_right hs3c)))
          | exact Or.inr (Or.inr (Or.inr (Or.inl (inf_of_le_left hs5c))))
          | exact Or.inr (Or.inr (Or.inr (Or.inl (inf_of_le_right hs5c)))) }
  have hsingle_mem (g : Multiplicative (ZMod 6)) (hg : singletonCoset g ∈ L) :
      ∃ k : ZMod 6, g = .ofAdd k ∧ (k = 1 ∨ k = 3 ∨ k = 5) := by
    obtain ⟨k, rfl⟩ : ∃ k : ZMod 6, Multiplicative.ofAdd k = g := ⟨Multiplicative.toAdd g, rfl⟩
    refine ⟨k, rfl, ?_⟩
    rcases hg with h | h | h | h | h
    · exact absurd (h ▸ mem_singletonCoset.mpr rfl) (AffineMulCoset.notMem_bot _)
    · exact Or.inl (congrArg Multiplicative.toAdd (singletonCoset_inj.mp h))
    · exact Or.inr (Or.inl (congrArg Multiplicative.toAdd (singletonCoset_inj.mp h)))
    · exact Or.inr (Or.inr (congrArg Multiplicative.toAdd (singletonCoset_inj.mp h)))
    · have h1 : Multiplicative.ofAdd (1 : ZMod 6) ∈ singletonCoset (Multiplicative.ofAdd k) :=
        h.symm ▸ (hmem_c 1).mpr (Or.inl rfl)
      have h3 : Multiplicative.ofAdd (3 : ZMod 6) ∈ singletonCoset (Multiplicative.ofAdd k) :=
        h.symm ▸ (hmem_c 3).mpr (Or.inr (Or.inl rfl))
      rw [mem_singletonCoset] at h1 h3
      exact absurd (congrArg Multiplicative.toAdd (h1.trans h3.symm)) (by decide)
  have hcos_eq (g : Multiplicative (ZMod 6)) (hg : singletonCoset g ∈ L) :
      g • (k6 : Set (Multiplicative (ZMod 6))) =
        Multiplicative.ofAdd (1 : ZMod 6) • (k6 : Set (Multiplicative (ZMod 6))) := by
    obtain ⟨k, hgk, hk⟩ := hsingle_mem g hg
    rw [hgk]
    simpa only [c135, ← AffineMulCoset.coe_ofLeftCoset] using
      congrArg (SetLike.coe : AffineMulCoset (Multiplicative (ZMod 6)) →
        Set (Multiplicative (ZMod 6))) (hc_eq k hk)
  refine ⟨L, k6, ?_, ?_, ?_, Or.inr (Or.inl rfl), ?_, ?_⟩
  · refine
      { bot_mem := Or.inl rfl
        normal := inferInstance
        smul_mem := by
          have hmul (d a : ZMod 6) :
              Multiplicative.ofAdd d * Multiplicative.ofAdd a = .ofAdd (d + a) := by
            rw [← ofAdd_add]
          rintro h hh _ (rfl | rfl | rfl | rfl | rfl)
          · rw [cosetSMul_bot]; exact Or.inl rfl
          · rcases hk6.mp hh with rfl | rfl | rfl
            · exact Or.inr (Or.inl (by simp [s1]))
            · exact Or.inr (Or.inr (Or.inl (by
                rw [cosetSMul_singletonCoset, hmul]
                exact congrArg (singletonCoset ∘ Multiplicative.ofAdd) (by decide))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by
                rw [cosetSMul_singletonCoset, hmul]
                exact congrArg (singletonCoset ∘ Multiplicative.ofAdd) (by decide)))))
          · rcases hk6.mp hh with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl (by simp [s3])))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by
                rw [cosetSMul_singletonCoset, hmul]
                exact congrArg (singletonCoset ∘ Multiplicative.ofAdd) (by decide)))))
            · exact Or.inr (Or.inl (by
                rw [cosetSMul_singletonCoset, hmul]
                exact congrArg (singletonCoset ∘ Multiplicative.ofAdd) (by decide)))
          · rcases hk6.mp hh with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [s5]))))
            · exact Or.inr (Or.inl (by
                rw [cosetSMul_singletonCoset, hmul]
                exact congrArg (singletonCoset ∘ Multiplicative.ofAdd) (by decide)))
            · exact Or.inr (Or.inr (Or.inl (by
                rw [cosetSMul_singletonCoset, hmul]
                exact congrArg (singletonCoset ∘ Multiplicative.ofAdd) (by decide))))
          · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
            rcases hk6.mp hh with rfl | rfl | rfl
            · simp [c135]
            · rw [cosetSMul_ofLeftCoset, hmul]
              exact hc_eq (2 + 1) (Or.inr (Or.inl (by decide)))
            · rw [cosetSMul_ofLeftCoset, hmul]
              exact hc_eq (4 + 1) (Or.inr (Or.inr (by decide)))
        supIrred_subset := by
          rintro C (rfl | rfl | rfl | rfl | rfl) hJ
          · let _ : Nonempty L := ⟨⟨⊥, Or.inl rfl⟩⟩
            exact absurd (sublattice_bot_eq_of_mem L (Or.inl rfl)).symm hJ.ne_bot
          · exact (isAtom_singletonCoset _).supIrred
          · exact (isAtom_singletonCoset _).supIrred
          · exact (isAtom_singletonCoset _).supIrred
          · have hsup : (⟨s1, Or.inr (Or.inl rfl)⟩ : L) ⊔ ⟨s3, Or.inr (Or.inr (Or.inl rfl))⟩ =
                ⟨c135, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ :=
              Subtype.ext (hs_sup 1 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide))
            rcases hJ.2 hsup with h | h
            · have h3 : Multiplicative.ofAdd (3 : ZMod 6) ∈ s1 := by
                have := congrArg (fun X : L ↦ Multiplicative.ofAdd (3 : ZMod 6) ∈ X.1) h
                exact this.mpr ((hmem_c 3).mpr (Or.inr (Or.inl rfl)))
              exact absurd (congrArg Multiplicative.toAdd (mem_singletonCoset.mp h3)) (by decide)
            · have h1 : Multiplicative.ofAdd (1 : ZMod 6) ∈ s3 := by
                have := congrArg (fun X : L ↦ Multiplicative.ofAdd (1 : ZMod 6) ∈ X.1) h
                exact this.mpr ((hmem_c 1).mpr (Or.inl rfl))
              exact absurd (congrArg Multiplicative.toAdd (mem_singletonCoset.mp h1)) (by decide)
        at_most_two_cosets := fun g₁ g₂ _ hg₁ hg₂ _ ↦
          Or.inl ((hcos_eq g₁ hg₁).trans (hcos_eq g₂ hg₂).symm) }
  · intro hbot
    have h2 : Multiplicative.ofAdd (2 : ZMod 6) ∈ (⊥ : Subgroup (Multiplicative (ZMod 6))) :=
      hbot ▸ Subgroup.mem_zpowers _
    exact absurd (congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp h2)) (by decide)
  · intro htop
    have h1 : Multiplicative.ofAdd (1 : ZMod 6) ∈ k6 := htop ▸ Subgroup.mem_top _
    rw [hk6] at h1
    rcases h1 with h1 | h1 | h1 <;> exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  · intro g hg
    exact (hcos_eq g hg) ▸ mem_own_leftCoset k6.toSubmonoid g
  · rintro (h | h | h | h | h)
    · exact bot_ne_top h.symm
    · have h0 : Multiplicative.ofAdd (0 : ZMod 6) ∈ s1 := h ▸ AffineMulCoset.mem_top _
      exact absurd (congrArg Multiplicative.toAdd (mem_singletonCoset.mp h0)) (by decide)
    · have h0 : Multiplicative.ofAdd (0 : ZMod 6) ∈ s3 := h ▸ AffineMulCoset.mem_top _
      exact absurd (congrArg Multiplicative.toAdd (mem_singletonCoset.mp h0)) (by decide)
    · have h0 : Multiplicative.ofAdd (0 : ZMod 6) ∈ s5 := h ▸ AffineMulCoset.mem_top _
      exact absurd (congrArg Multiplicative.toAdd (mem_singletonCoset.mp h0)) (by decide)
    · have h0 : Multiplicative.ofAdd (0 : ZMod 6) ∈ c135 := h ▸ AffineMulCoset.mem_top _
      rcases (hmem_c 0).mp h0 with h0' | h0' | h0' <;> exact absurd h0' (by decide)

/-- `Π_4` cannot be embedded into `𝒞(G)` as a good sublattice whose atoms lie in a single coset
of the acting normal subgroup `H ⊴ G` (Section 7, `paper.tex:380`). -/
theorem not_orderIso_finpartition_four_goodSublattice_singleCoset
    (G : Type*) [Group G] [Fintype G]
    (L : Sublattice (AffineMulCoset G)) (H : Subgroup G)
    (hL : IsGoodSublatticeWith L H) (x : G) (hx : singletonCoset x ∈ L)
    (hsingle : ∀ g : G, singletonCoset g ∈ L → g ∈ x • (H : Set G)) :
    IsEmpty (Finpartition (Finset.univ : Finset (Fin 4)) ≃o L) := by
  let _ : Fintype H := Fintype.ofFinite H
  exact ⟨fun e ↦ (not_orderIso_finpartition_four_cosetLattice H).false
    (e.trans (goodSublattice_singleCoset_orderIso hL hx hsingle))⟩

/-- **Open Question (`paper.tex:380`)**: can `Π_4` be embedded as a good sublattice of `𝒞(G)` for
some finite group `G` and a normal subgroup `H ⊴ G` of order `3`, with join-irreducibles lying in
two distinct cosets of `H`? -/
@[expose]
def CosetEmbeddingPi4TwoCosetQuestion : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G)
    (L : Sublattice (AffineMulCoset G)) (H : Subgroup G),
    IsGoodSublatticeWith L H ∧ Nat.card H = 3 ∧
      (∃ g₁ g₂ : G, singletonCoset g₁ ∈ L ∧ singletonCoset g₂ ∈ L ∧
        g₁ • (H : Set G) ≠ g₂ • (H : Set G)) ∧
      Nonempty (Finpartition (Finset.univ : Finset (Fin 4)) ≃o L)

/-- Definitional unfolding of `CosetEmbeddingPi4TwoCosetQuestion`. -/
theorem cosetEmbeddingPi4TwoCosetQuestion_def :
    CosetEmbeddingPi4TwoCosetQuestion =
      (∃ (G : Type) (_ : Group G) (_ : Fintype G)
        (L : Sublattice (AffineMulCoset G)) (H : Subgroup G),
        IsGoodSublatticeWith L H ∧ Nat.card H = 3 ∧
          (∃ g₁ g₂ : G, singletonCoset g₁ ∈ L ∧ singletonCoset g₂ ∈ L ∧
            g₁ • (H : Set G) ≠ g₂ • (H : Set G)) ∧
          Nonempty (Finpartition (Finset.univ : Finset (Fin 4)) ≃o L)) := rfl

/-- **Open Question 2** (Section 7, `paper.tex:384`, sentence 1): does there exist a finite
atomistic lattice that is weakly coset-like without being strongly coset-like? -/
@[expose]
def WeaklyNotStronglyAtomisticQuestion : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L) (_ : Fintype L)
    (_ : LocallyFiniteOrder L) (_ : DecidableEq L),
    IsAtomistic L ∧ WeaklyCosetLike L ∧ ¬ StronglyCosetLike L

/-- Definitional unfolding of `WeaklyNotStronglyAtomisticQuestion`. -/
theorem weaklyNotStronglyAtomisticQuestion_def :
    WeaklyNotStronglyAtomisticQuestion =
      (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L) (_ : Fintype L)
        (_ : LocallyFiniteOrder L) (_ : DecidableEq L),
        IsAtomistic L ∧ WeaklyCosetLike L ∧ ¬ StronglyCosetLike L) := rfl

/-- Second part of **Open Question 2** (Section 7, `paper.tex:384`, sentence 2): is the
$d$-divisible partition lattice `DivisiblePartition d n` weakly coset-like for all `d ≥ 2` and
`n ≥ 1`? -/
@[expose]
def DivisiblePartitionWeaklyCosetLikeQuestion : Prop :=
  ∀ d n : ℕ, 2 ≤ d → 1 ≤ n → WeaklyCosetLike (DivisiblePartition d n)

/-- Definitional unfolding of `DivisiblePartitionWeaklyCosetLikeQuestion`. -/
theorem divisiblePartitionWeaklyCosetLikeQuestion_def :
    DivisiblePartitionWeaklyCosetLikeQuestion =
      (∀ d n : ℕ, 2 ≤ d → 1 ≤ n → WeaklyCosetLike (DivisiblePartition d n)) := rfl

end SingleCosetAndOpenQuestions

end

end Papers.arxiv_2112_13766
