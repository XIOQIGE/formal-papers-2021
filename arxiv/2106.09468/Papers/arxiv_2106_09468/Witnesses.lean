module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Tommaso Traetta,
   "Vertex-regular $1$-factorizations in infinite graphs", arXiv:2106.09468 (v1),
   https://arxiv.org/abs/2106.09468. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09468.Subfactorizations
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Concrete Intended-Domain Witnesses and Non-Vacuity Checks

This module instantiates the main theorems of Costa and Traetta (`arXiv:2106.09468v1`) on
concrete infinite non-abelian and uncountable groups to verify joint non-vacuity of all hypotheses
and definitions:

1. **Infinite dihedral group `DihedralGroup 0` (`D_∞`)**: a non-abelian infinite group generated
   by involutions whose rotation subgroup `dihedralRotSubgroup` (`Subgroup.zpowers (r 1)`) has
   cardinality `ℵ₀` and index `2`, while `(involutionSet (DihedralGroup 0) ∪ dihedralRotSubgroup)ᶜ`
   is empty (exercising the `0`-branch of Theorem 3.1 and the `#H = #G` coset-involution
   regime of Theorem 4.2).
2. **Vertex-regular `1`-factorization of `K_2[ℵ₀]` under `DihedralGroup 0`**: concrete witness for
   Theorem 1.1, extended via Theorem 5.2 to `K_{ℵ₀}[ℵ₀]`.
3. **Uncountable free abelian witness**: for `κ = Cardinal.continuum.{0}`, concrete instantiation
   extending a countable `D_∞`-regular `1`-factorization of `K_{ℵ₀}` to a regular
   `1`-factorization of `K_{2^{ℵ₀}}`.

## Main declarations

* `dihedralRotSubgroup`: rotation subgroup `Subgroup.zpowers (DihedralGroup.r 1)` in
  `DihedralGroup 0`.
* `card_dihedralRotSubgroup`, `index_dihedralRotSubgroup`,
  `sdiff_involutionSet_dihedralRotSubgroup_eq_empty`: concrete cardinalities and involution cover
  on `DihedralGroup 0`.
* `exists_dihedral_regular_oneFactorization_K2_aleph0`: `DihedralGroup 0`-regular `1`-factorization
  of `K_2[ℵ₀]`.
* `exists_subfactorization_K2_aleph0_to_Kaleph0_aleph0`: concrete extension from `K_2[ℵ₀]` to
  `K_{ℵ₀}[ℵ₀]`.
* `exists_subfactorization_Kaleph0_to_Kcontinuum`: concrete extension from `K_{ℵ₀}` (under
  `DihedralGroup 0`) to `K_{2^{ℵ₀}}`.

## Source correspondence

Instantiates Theorems 1.1, 3.1, 4.2, and 5.2 and Corollaries 4.3 and 5.3 of `main.tex`
(`arXiv:2106.09468v1`) on explicit infinite groups.
-/

public section

namespace Papers.arxiv_2106_09468

open SimpleGraph
open scoped Cardinal

/-- The infinite cyclic rotation subgroup `⟨r 1⟩ ≤ DihedralGroup 0`. -/
def dihedralRotSubgroup : Subgroup (DihedralGroup 0) :=
  Subgroup.zpowers (DihedralGroup.r 1)

/-- An element of `DihedralGroup 0` belongs to `dihedralRotSubgroup` if and only if it is a
rotation `DihedralGroup.r k`. -/
@[simp]
theorem mem_dihedralRotSubgroup_iff {g : DihedralGroup 0} :
    g ∈ dihedralRotSubgroup ↔ ∃ k : ℤ, DihedralGroup.r k = g := by
  rw [dihedralRotSubgroup, Subgroup.mem_zpowers_iff]
  refine exists_congr fun k ↦ ?_
  rw [DihedralGroup.r_one_zpow]

/-- `DihedralGroup 0` is non-abelian (`r 1 * sr 0 ≠ sr 0 * r 1`). -/
theorem dihedralGroupZero_noncomm :
    ∃ a b : DihedralGroup 0, a * b ≠ b * a := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_⟩
  intro h
  simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h
  injection h with hval
  change (-1 : ℤ) = 1 at hval
  omega

/-- Every reflection `DihedralGroup.sr k` in `DihedralGroup 0` is an involution. -/
theorem sr_mem_involutionSet (k : ZMod 0) :
    DihedralGroup.sr k ∈ involutionSet (DihedralGroup 0) := by
  rw [involutionSet_def, Set.mem_ofPred_eq, DihedralGroup.orderOf_sr]

/-- In `DihedralGroup 0`, every element outside `dihedralRotSubgroup` is an involution; hence
`(involutionSet (DihedralGroup 0) ∪ dihedralRotSubgroup)ᶜ = ∅`. -/
theorem sdiff_involutionSet_dihedralRotSubgroup_eq_empty :
    ((involutionSet (DihedralGroup 0) ∪ (dihedralRotSubgroup : Set (DihedralGroup 0)))ᶜ :
      Set (DihedralGroup 0)) = ∅ := by
  ext g
  simp only [Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe, Set.mem_empty_iff_false,
    iff_false, not_not]
  rcases g with k | k
  · exact Or.inr (mem_dihedralRotSubgroup_iff.mpr ⟨k, rfl⟩)
  · exact Or.inl (sr_mem_involutionSet k)

/-- Non-zero rotation `r 1` in `DihedralGroup 0` is not an involution, so
`#(involutionSet (DihedralGroup 0) ∪ {1})ᶜ = ℵ₀`. -/
theorem card_nonInvolutions_dihedralGroupZero :
    #((involutionSet (DihedralGroup 0) ∪ {(1 : DihedralGroup 0)})ᶜ :
      Set (DihedralGroup 0)) = Cardinal.aleph0 := by
  have hne : ((involutionSet (DihedralGroup 0) ∪ {(1 : DihedralGroup 0)})ᶜ).Nonempty := by
    refine ⟨DihedralGroup.r 1, ?_⟩
    rintro (hinv | h1)
    · rw [involutionSet_def, Set.mem_ofPred_eq, DihedralGroup.orderOf_r_one] at hinv
      omega
    · rw [Set.mem_singleton_iff, DihedralGroup.one_def] at h1
      injection h1 with h0
      change (1 : ℤ) = 0 at h0
      omega
  have hG : #(DihedralGroup 0) = Cardinal.aleph0 := by
    have heq : #(DihedralGroup 0) = #(ZMod 0 ⊕ ZMod 0) :=
      Cardinal.mk_congr DihedralGroup.equivSum
    have hz : #(ZMod 0) = Cardinal.aleph0 := Cardinal.mk_int
    rw [heq, Cardinal.mk_sum, hz, Cardinal.lift_id, Cardinal.add_eq_self (le_refl _)]
  rw [card_sdiff_involutionSet_singleton_one hne, hG]

/-- `dihedralRotSubgroup` has cardinality `ℵ₀`. -/
theorem card_dihedralRotSubgroup : #dihedralRotSubgroup = Cardinal.aleph0 := by
  let e : ℤ ≃ dihedralRotSubgroup :=
    { toFun := fun k ↦ ⟨DihedralGroup.r k, mem_dihedralRotSubgroup_iff.mpr ⟨k, rfl⟩⟩
      invFun := fun ⟨g, hg⟩ ↦
        match g, hg with
        | DihedralGroup.r k, _ => k
        | DihedralGroup.sr k, hg => False.elim <| by
            obtain ⟨m, hm⟩ := mem_dihedralRotSubgroup_iff.mp hg
            nomatch hm
      left_inv := fun k ↦ rfl
      right_inv := fun ⟨g, hg⟩ ↦ by
        rcases g with k | k
        · rfl
        · exfalso
          obtain ⟨m, hm⟩ := mem_dihedralRotSubgroup_iff.mp hg
          nomatch hm }
  exact (Cardinal.mk_congr e.symm).trans Cardinal.mk_int

/-- `dihedralRotSubgroup` has index `2` in `DihedralGroup 0`. -/
theorem index_dihedralRotSubgroup :
    #(DihedralGroup 0 ⧸ dihedralRotSubgroup) = (2 : Cardinal.{0}) := by
  let qMap : DihedralGroup 0 ⧸ dihedralRotSubgroup → Bool :=
    Quotient.lift (fun g ↦ match g with
      | DihedralGroup.r _ => false
      | DihedralGroup.sr _ => true) fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ dihedralRotSubgroup := QuotientGroup.leftRel_apply.mp hab
        obtain ⟨k, hk⟩ := mem_dihedralRotSubgroup_iff.mp hmem
        rcases a with i | i <;> rcases b with j | j
        · rfl
        · simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_sr] at hk
          nomatch hk
        · simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r] at hk
          nomatch hk
        · rfl
  have hbij : Function.Bijective qMap := by
    refine ⟨fun q₁ q₂ heq ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q₂
      apply QuotientGroup.eq.mpr
      rcases a with i | i <;> rcases c with j | j
      · exact mem_dihedralRotSubgroup_iff.mpr ⟨-i + j, by simp; rfl⟩
      · cases heq
      · cases heq
      · exact mem_dihedralRotSubgroup_iff.mpr ⟨j - i, by simp; rfl⟩
    · cases b
      · exact ⟨QuotientGroup.mk (s := dihedralRotSubgroup) (DihedralGroup.r 0), rfl⟩
      · exact ⟨QuotientGroup.mk (s := dihedralRotSubgroup) (DihedralGroup.sr 0), rfl⟩
  calc
    #(DihedralGroup 0 ⧸ dihedralRotSubgroup) = #Bool :=
      Cardinal.mk_congr (Equiv.ofBijective qMap hbij)
    _ = 2 := by simp

/-- The complete bipartite graph `K_2[ℵ₀]` admits a vertex-regular `1`-factorization under the
infinite non-abelian group `DihedralGroup 0`. -/
theorem exists_dihedral_regular_oneFactorization_K2_aleph0 :
    ∃ (ι : Type) (F : ι → SimpleGraph ((2 : Cardinal.{0}).out × Cardinal.aleph0.out)),
      (completeEquipartiteGraphCard 2 Cardinal.aleph0).IsKFactorization 1 F ∧
      IsVertexRegularFamily (DihedralGroup 0) F :=
  (exists_vertexRegular_oneFactorization_completeEquipartite_iff
    (G := DihedralGroup 0) 2 Cardinal.aleph0).mpr
    ⟨dihedralRotSubgroup, card_dihedralRotSubgroup, index_dihedralRotSubgroup⟩

/-- The `DihedralGroup 0`-regular `1`-factorization of `K_2[ℵ₀]` embeds as a subfactorization
into a vertex-regular `1`-factorization of `K_{ℵ₀}[ℵ₀]`. -/
theorem exists_subfactorization_K2_aleph0_to_Kaleph0_aleph0 :
    ∃ (ι' : Type) (F' : ι' → SimpleGraph ((2 : Cardinal.{0}).out × Cardinal.aleph0.out))
      (G : Type) (_ : Group G) (ι : Type)
      (F : ι → SimpleGraph.{0} (Cardinal.aleph0.out × Cardinal.aleph0.out))
      (e : completeEquipartiteGraphCard 2 Cardinal.aleph0 ↪g
        completeEquipartiteGraphCard Cardinal.aleph0 Cardinal.aleph0),
      (completeEquipartiteGraphCard 2 Cardinal.aleph0).IsKFactorization 1 F' ∧
      IsVertexRegularFamily (DihedralGroup 0) F' ∧
      (completeEquipartiteGraphCard Cardinal.aleph0 Cardinal.aleph0).IsKFactorization 1 F ∧
      IsVertexRegularFamily G F ∧
      IsSubfactorization F' F e := by
  obtain ⟨ι', F', hF', hreg'⟩ := exists_dihedral_regular_oneFactorization_K2_aleph0
  have hinf : Cardinal.aleph0 ≤ Cardinal.aleph0 * Cardinal.aleph0 := by
    rw [Cardinal.mul_eq_self (le_refl _)]
  have hm : CardinalDivides 2 Cardinal.aleph0 :=
    Or.inl ⟨le_refl _, (by norm_num : (2 : Cardinal.{0}) < Cardinal.aleph0).le⟩
  have hn : CardinalDivides Cardinal.aleph0 Cardinal.aleph0 :=
    Or.inl ⟨le_refl _, le_refl _⟩
  obtain ⟨G, instG, ι, F, e, hF, hreg, hsub⟩ :=
    exists_vertexRegular_subfactorization_completeEquipartite.{0, 0} hF' hreg' hinf hm hn
  exact ⟨ι', F', G, instG, ι, F, e, hF', hreg', hF, hreg, hsub⟩

/-- A `DihedralGroup 0`-regular `1`-factorization of `K_{ℵ₀}` extends to a vertex-regular
`1`-factorization of the continuum complete graph `K_{2^{ℵ₀}}`. -/
theorem exists_subfactorization_Kaleph0_to_Kcontinuum :
    ∃ (ι' : Type) (F' : ι' → SimpleGraph.{0} Cardinal.aleph0.out)
      (G : Type) (_ : Group G) (ι : Type)
      (F : ι → SimpleGraph.{0} (Cardinal.continuum.{0}).out)
      (e : (⊤ : SimpleGraph Cardinal.aleph0.out) ↪g
        (⊤ : SimpleGraph (Cardinal.continuum.{0}).out)),
      (⊤ : SimpleGraph Cardinal.aleph0.out).IsKFactorization 1 F' ∧
      IsVertexRegularFamily (DihedralGroup 0) F' ∧
      (⊤ : SimpleGraph (Cardinal.continuum.{0}).out).IsKFactorization 1 F ∧
      IsVertexRegularFamily G F ∧
      IsSubfactorization F' F e := by
  obtain ⟨ι₀, F₀, hF₀, hreg₀⟩ :=
    exists_vertexRegular_oneFactorization_completeGraph (G := DihedralGroup 0)
  have hcard : #(DihedralGroup 0) = Cardinal.aleph0 := by
    have heq : #(DihedralGroup 0) = #(ZMod 0 ⊕ ZMod 0) :=
      Cardinal.mk_congr DihedralGroup.equivSum
    have hz : #(ZMod 0) = Cardinal.aleph0 := Cardinal.mk_int
    rw [heq, Cardinal.mk_sum, hz, Cardinal.lift_id, Cardinal.add_eq_self (le_refl _)]
  have hequiv : Nonempty (DihedralGroup 0 ≃ Cardinal.aleph0.out) := by
    rw [← Cardinal.eq, hcard, Cardinal.mk_out]
  obtain ⟨φ⟩ := hequiv
  let isoTop : (⊤ : SimpleGraph (DihedralGroup 0)) ≃g (⊤ : SimpleGraph Cardinal.aleph0.out) :=
    Iso.completeGraph φ
  let F' : ι₀ → SimpleGraph Cardinal.aleph0.out := fun i ↦ (F₀ i).map isoTop.toEquiv.toEmbedding
  have hF' : (⊤ : SimpleGraph Cardinal.aleph0.out).IsKFactorization 1 F' := hF₀.congr isoTop
  have hreg' : IsVertexRegularFamily (DihedralGroup 0) F' := hreg₀.congr_equiv isoTop.toEquiv
  have hcont_inf : Cardinal.aleph0 ≤ Cardinal.continuum.{0} := Cardinal.aleph0_le_continuum
  have hdiv : CardinalDivides Cardinal.aleph0 Cardinal.continuum.{0} :=
    Or.inl ⟨hcont_inf, hcont_inf⟩
  obtain ⟨G, instG, ι, F, e, hF, hreg, hsub⟩ :=
    (exists_vertexRegular_subfactorization_completeGraph_iff.{0, 0} hF' hreg' hcont_inf).mpr hdiv
  exact ⟨ι₀, F', G, instG, ι, F, e, hF', hreg', hF, hreg, hsub⟩

end Papers.arxiv_2106_09468
