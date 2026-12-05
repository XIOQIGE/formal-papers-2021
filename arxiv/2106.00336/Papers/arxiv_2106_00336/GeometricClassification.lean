module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_00336.ClassificationA
public import Papers.arxiv_2106_00336.GeometricInvariants
public import Papers.arxiv_2106_00336.NovikovReduction

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Main Theorem B: Geometric Classification of 4D Nilpotent Left-Symmetric Algebras

Formalization of Section 2.3 (**Theorem B**) and the abstract non-rigidity corollary of
Adashev–Kaygorodov–Khudoyberdiyev–Sattarov (`arXiv:2106.00336`, `main.tex:1201-1343`):

1. Exact decomposition of the variety `nilpotentLeftSymmVariety ℂ 4` as the union of the three
   Zariski orbit closures `Cl(L^4_{12}) ∪ Cl(L^4_{21}) ∪ Cl(L^4_{23})`.
2. Identification of the exact set of irreducible components
   `irreducibleComponentsIn (nilpotentLeftSymmVariety ℂ 4) = {Cl(L^4_{12}), Cl(L^4_{21}),
   Cl(L^4_{23})}` (with three pairwise distinct components).
3. Exact Krull dimension `topologicalKrullDim (nilpotentLeftSymmVariety ℂ 4) = 15`.
4. Non-existence of rigid 4-dimensional complex nilpotent left-symmetric algebras (`∀ c,
   ¬ IsRigidIn (nilpotentLeftSymmVariety ℂ 4) c`).
5. Bundled **Main Theorem B** (`theoremB_geometric_classification`).

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety

public section

private lemma orbitUnion_subset_nilpotentLeftSymmVariety {α : Type*} {μ : α → AlgStruct ℂ 4}
    {I : Set α} (hmem : ∀ a ∈ I, μ a ∈ nilpotentLeftSymmVariety ℂ 4) :
    orbitUnion μ I ⊆ nilpotentLeftSymmVariety ℂ 4 := by
  intro d hd
  rcases mem_orbitUnion_iff.mp hd with ⟨a, ha, g, rfl⟩
  exact (isInvariant_nilpotentLeftSymmVariety g (μ a)).mpr (hmem a ha)

/-- Exact union decomposition of the 4-dimensional complex nilpotent left-symmetric variety:
`nilpotentLeftSymmVariety ℂ 4 = Cl(L^4_{12}) ∪ Cl(L^4_{21}) ∪ Cl(L^4_{23})`. -/
theorem nilpotentLeftSymmVariety_eq_union_closures :
    nilpotentLeftSymmVariety ℂ 4 =
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) ∪
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) ∪
      MvPolynomial.zariskiClosure ℂ
        (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) := by
  refine Set.Subset.antisymm (fun c hc ↦ ?_) ?_
  · rcases theoremA_algebraic_classification hc with hnov | hnon
    · rcases nilpotentNovikovVariety_subset_closure hnov with h20 | h22
      · exact Or.inl (Or.inl (zariskiClosure_orbitUnion_N4_20_subset_L4_12 h20))
      · exact Or.inr (zariskiClosure_orbitUnion_N4_22_subset_L4_23 h22)
    · refine nonNovikovModels_subset_closure ?_
      rcases hnon with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        repeat (first | exact Or.inl h | refine Or.inr ?_)
  · refine Set.union_subset (Set.union_subset ?_ ?_) ?_ <;>
      refine isZariskiClosed_nilpotentLeftSymmVariety.closure_le_iff.mpr
        (orbitUnion_subset_nilpotentLeftSymmVariety fun a _ ↦ ?_)
    · exact L4_12_mem_nilpotentLeftSymmVariety a
    · exact L4_21_mem_nilpotentLeftSymmVariety a
    · exact L4_23_mem_nilpotentLeftSymmVariety a.1 a.2

/-- Exact irreducible-component decomposition of `nilpotentLeftSymmVariety ℂ 4`
(`main.tex:1202-1207`): its irreducible components are precisely the three closures `Cl(L^4_{12})`,
`Cl(L^4_{21})`, and `Cl(L^4_{23})`. -/
theorem irreducibleComponentsIn_nilpotentLeftSymmVariety :
    irreducibleComponentsIn (nilpotentLeftSymmVariety ℂ 4) =
      { MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ),
        MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ),
        MvPolynomial.zariskiClosure ℂ
          (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) } := by
  let Z12 := MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ)
  let Z21 := MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ)
  let Z23 := MvPolynomial.zariskiClosure ℂ
    (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ)
  symm
  refine eq_irreducibleComponentsIn_of_finite_cover ?_ ?_ ?_ ?_ ?_
  · exact ((Set.finite_singleton Z23).insert Z21).insert Z12
  · rintro Z (rfl | rfl | rfl) <;>
      exact (MvPolynomial.zariskiClosure ℂ).isClosed_closure _
  · rintro Z (rfl | rfl | rfl)
    · exact isIrreducible_zariskiClosure_L4_12
    · exact isIrreducible_zariskiClosure_L4_21
    · exact isIrreducible_zariskiClosure_L4_23
  · rw [nilpotentLeftSymmVariety_eq_union_closures]
    simp only [Set.sUnion_insert, Set.sUnion_singleton]
    exact Set.union_left_comm Z12 Z21 Z23 ▸ (Set.union_assoc Z12 Z21 Z23).symm
  · rintro Z₁ (rfl | rfl | rfl) Z₂ (rfl | rfl | rfl) hsub
    · rfl
    · exact False.elim (not_zariskiClosure_L4_12_subset_L4_21 hsub)
    · exact False.elim (not_zariskiClosure_L4_12_subset_L4_23 hsub)
    · exact False.elim (not_zariskiClosure_L4_21_subset_L4_12 hsub)
    · rfl
    · exact False.elim (not_zariskiClosure_L4_21_subset_L4_23 hsub)
    · exact False.elim (not_zariskiClosure_L4_23_subset_L4_12 hsub)
    · exact False.elim (not_zariskiClosure_L4_23_subset_L4_21 hsub)
    · rfl

/-- Exact Krull dimension `dim nilpotentLeftSymmVariety ℂ 4 = 15` (`main.tex:1202-1203`). -/
theorem topologicalKrullDim_nilpotentLeftSymmVariety :
    let _ := zariskiTopology ℂ 4
    topologicalKrullDim (nilpotentLeftSymmVariety ℂ 4) = 15 := by
  dsimp only
  let _ := zariskiTopology ℂ 4
  rw [topologicalKrullDim_eq_iSup_irreducibleComponentsIn]
  refine le_antisymm (iSup_le fun W ↦ ?_) ?_
  · obtain ⟨W, hW⟩ := W
    rw [irreducibleComponentsIn_nilpotentLeftSymmVariety] at hW
    rcases hW with rfl | rfl | rfl
    · exact topologicalKrullDim_zariskiClosure_L4_12_eq_fifteen.le
    · exact topologicalKrullDim_zariskiClosure_L4_21_eq_fifteen.le
    · exact topologicalKrullDim_zariskiClosure_L4_23_eq_fifteen.le
  · have hmem : MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) ∈
        irreducibleComponentsIn (nilpotentLeftSymmVariety ℂ 4) := by
      rw [irreducibleComponentsIn_nilpotentLeftSymmVariety]
      exact Set.mem_insert _ _
    rw [← topologicalKrullDim_zariskiClosure_L4_12_eq_fifteen]
    exact le_iSup (fun W : irreducibleComponentsIn (nilpotentLeftSymmVariety ℂ 4) ↦
      topologicalKrullDim W.1) ⟨_, hmem⟩

private lemma not_isRigidIn_of_eq_zariskiClosure_orbitUnion {α : Type*}
    {μ : α → AlgStruct ℂ 4} {I : Set α} {c : AlgStruct ℂ 4}
    (hrig : IsRigidIn (nilpotentLeftSymmVariety ℂ 4) c)
    (heq : MvPolynomial.zariskiClosure ℂ (orbit c) =
      MvPolynomial.zariskiClosure ℂ (orbitUnion μ I))
    (hmem : ∀ a ∈ I, μ a ∈ nilpotentLeftSymmVariety ℂ 4)
    (hder : ∀ a ∈ I, 2 ≤ Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (μ a).Alg))
    (hdim : let _ := zariskiTopology ℂ 4
      topologicalKrullDim (MvPolynomial.zariskiClosure ℂ (orbitUnion μ I)) = 15) :
    False := by
  let _ := zariskiTopology ℂ 4
  rcases isRigidIn_def.mp hrig with ⟨_, U, hU, hVU⟩
  have hc_cl : c ∈ @closure (AlgStruct ℂ 4) (zariskiTopology ℂ 4) (orbitUnion μ I) := by
    rw [closure_zariskiTopology_eq, ← heq]
    exact (MvPolynomial.zariskiClosure ℂ).le_closure _ (self_mem_orbit c)
  have hc_U : c ∈ U := (hVU.symm ▸ self_mem_orbit c).2
  obtain ⟨d, hd_U, hd_orb⟩ := (mem_closure_iff.mp hc_cl) U hU hc_U
  rcases mem_orbitUnion_iff.mp hd_orb with ⟨a, haI, g, rfl⟩
  have hd_var : conjAction g (μ a) ∈ nilpotentLeftSymmVariety ℂ 4 :=
    (isInvariant_nilpotentLeftSymmVariety g (μ a)).mpr (hmem a haI)
  have hd_orbc : conjAction g (μ a) ∈ orbit c := hVU ▸ ⟨hd_var, hd_U⟩
  obtain ⟨h, hh⟩ := mem_orbit_iff.mp hd_orbc
  have hiso : Isomorphic c (μ a) :=
    ⟨g⁻¹ * h, by dsimp only; rw [conjAction_mul, hh, conjAction_inv_conjAction]⟩
  have hder_c : 2 ≤ Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ c.Alg) := by
    rw [finrank_derivationLieAlgebra_eq_of_isomorphic hiso]
    exact hder a haI
  have hdim_c := topologicalKrullDim_zariskiClosure_orbit c
  dsimp only at hdim hdim_c
  rw [heq, hdim] at hdim_c
  have hle_nat : 4 ^ 2 - Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ c.Alg) ≤ 14 := by omega
  have hle : (15 : WithBot ℕ∞) ≤ (14 : WithBot ℕ∞) := by
    rw [hdim_c]
    exact_mod_cast hle_nat
  have hlt_nat : 15 ≤ 14 := by exact_mod_cast hle
  omega

/-- There are no rigid 4-dimensional complex nilpotent left-symmetric algebras (`main.tex`,
Abstract). -/
theorem not_isRigidIn_nilpotentLeftSymmVariety (c : AlgStruct ℂ 4) :
    ¬ IsRigidIn (nilpotentLeftSymmVariety ℂ 4) c := by
  intro hrig
  have hcomp := hrig.zariskiClosure_orbit_mem_irreducibleComponentsIn
    isZariskiClosed_nilpotentLeftSymmVariety
    fun g x hx ↦ (isInvariant_nilpotentLeftSymmVariety g x).mpr hx
  rw [irreducibleComponentsIn_nilpotentLeftSymmVariety] at hcomp
  rcases hcomp with h12 | h21 | h23
  · rw [← zariskiClosure_orbitUnion_L4_12_ne_zero] at h12
    exact not_isRigidIn_of_eq_zariskiClosure_orbitUnion hrig h12
      (fun lam _ ↦ L4_12_mem_nilpotentLeftSymmVariety lam)
      (fun _ hlam ↦ (finrank_derivationLieAlgebra_L4_12 hlam).ge)
      (by rw [zariskiClosure_orbitUnion_L4_12_ne_zero]
          exact topologicalKrullDim_zariskiClosure_L4_12_eq_fifteen)
  · exact not_isRigidIn_of_eq_zariskiClosure_orbitUnion hrig h21
      (fun alpha _ ↦ L4_21_mem_nilpotentLeftSymmVariety alpha)
      (fun alpha _ ↦ (finrank_derivationLieAlgebra_L4_21 alpha).ge)
      topologicalKrullDim_zariskiClosure_L4_21_eq_fifteen
  · exact not_isRigidIn_of_eq_zariskiClosure_orbitUnion hrig h23
      (fun p _ ↦ L4_23_mem_nilpotentLeftSymmVariety p.1 p.2)
      (fun p _ ↦ le_trans (by omega) (three_le_finrank_derivationLieAlgebra_L4_23 p.1 p.2))
      topologicalKrullDim_zariskiClosure_L4_23_eq_fifteen

/-- **Main Theorem B (Geometric Classification of 4D Complex Nilpotent LSAs, `main.tex:1201-1207`
and Abstract)**: the variety `nilpotentLeftSymmVariety ℂ 4` has Krull dimension `15`, decomposes
into exactly three distinct irreducible components `Cl(L^4_{12})`, `Cl(L^4_{21})`, and
`Cl(L^4_{23})`, and admits no rigid algebras. -/
theorem theoremB_geometric_classification :
    let _ := zariskiTopology ℂ 4
    let Z12 := MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ)
    let Z21 := MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ)
    let Z23 := MvPolynomial.zariskiClosure ℂ
      (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ)
    topologicalKrullDim (nilpotentLeftSymmVariety ℂ 4) = 15 ∧
      irreducibleComponentsIn (nilpotentLeftSymmVariety ℂ 4) = {Z12, Z21, Z23} ∧
      Z12 ≠ Z21 ∧ Z12 ≠ Z23 ∧ Z21 ≠ Z23 ∧
      (∀ c : AlgStruct ℂ 4, ¬ IsRigidIn (nilpotentLeftSymmVariety ℂ 4) c) :=
  ⟨topologicalKrullDim_nilpotentLeftSymmVariety,
   irreducibleComponentsIn_nilpotentLeftSymmVariety,
   fun h ↦ not_zariskiClosure_L4_12_subset_L4_21 (le_of_eq h),
   fun h ↦ not_zariskiClosure_L4_12_subset_L4_23 (le_of_eq h),
   fun h ↦ not_zariskiClosure_L4_21_subset_L4_23 (le_of_eq h),
   not_isRigidIn_nilpotentLeftSymmVariety⟩

end

end Papers.arxiv_2106_00336
