module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristiano Bocci and Enrico Carlini, "Hadamard products of hypersurfaces", arXiv:2109.09548 (v2),
https://arxiv.org/abs/2109.09548 (DOI: 10.1016/j.jpaa.2022.107078). Original paper copyright (c)
2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.Variety.ProjectiveZariski

import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.AffineJoin
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Basic Definitions for Hadamard Products of Projective Varieties

This module formalizes the coordinate strata `Δ_i`, pointwise Hadamard products `p ⋆ q`,
Hadamard products of projective varieties `V ⋆ W`, and Hadamard powers `V^{⋆ r}` over fields `K`,
together with their Zariski closure, associativity, commutativity, union distributivity,
irreducibility, emptiness/nonemptiness, and projective Krull dimension bounds.

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09548`:

* **Coordinate hyperplanes and strata**: `coordHyperplane`, `coordHyperplaneUnion`,
  `coordStratum`, `mem_coordStratum_iff_card_ne_zero_le`,
  `mem_coordStratum_iff_le_card_eq_zero`, `coordStratum_zero_eq_range_single`,
  `coordStratum_sub_one_eq_coordHyperplaneUnion`, `coordStratum_mono`,
  `coordStratum_strictMono`, `coordStratum_self`, `isClosed_projZariski_coordStratum`.
* **Pointwise and variety Hadamard products**: `HadamardDefined`, `hadamardPt`, `hadamardOne`,
  `hadamardPtPow`, `hadamardProd`, `ptHadamardProd`, `affineCone_hadamardProd`,
  `hadamardProd_comm`, `hadamardProd_assoc`, `hadamardProd_union_left`,
  `hadamardProd_union_right`, `isClosed_projZariski_hadamardProd`.
* **Hadamard powers and dimension/irreducibility properties**: `hadamardPow`, `hadamardPow_add`,
  `hadamardPow_mul`, `hadamardPow_nonempty`, `isPreirreducible_projZariski_hadamardProd`,
  `isIrreducible_projZariski_hadamardProd`, `isIrreducible_projZariski_hadamardPow`,
  `projDim_hadamardProd_le`, `projDim_hadamardPow_le`, `exists_nonempty_hadamardProd_eq_empty`.

## Source correspondence

Corresponds to `main.tex`, Section `\label{basic}` (lines 132–171):
* Coordinate hyperplanes `H_i` and strata `Δ_i` (Definition 2.1, eq. `\eqref{inclusiondelta}`):
  `coordHyperplane`, `coordHyperplaneUnion`, `coordStratum`,
  `coordStratum_zero_eq_range_single`, `coordStratum_sub_one_eq_coordHyperplaneUnion`,
  `coordStratum_mono`, `coordStratum_strictMono`, `coordStratum_self`.
* Pointwise and variety Hadamard products (Definition 2.2):
  `HadamardDefined`, `hadamardPt`, `hadamardProd`, `ptHadamardProd`.
* Hadamard powers (Definition 2.3):
  `hadamardOne`, `hadamardPow`, `hadamardPow_one`, `hadamardPow_add`.
* Section 2 remarks on dimension, emptiness, and irreducibility (lines 165–168):
  `projDim_hadamardProd_le`, `exists_nonempty_hadamardProd_eq_empty`, `projDim_hadamardPow_le`,
  `hadamardPow_nonempty`, `isPreirreducible_projZariski_hadamardProd`,
  `isIrreducible_projZariski_hadamardProd`.
-/

@[expose] public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2109_09548

open Projectivization

/-! ### Part 1: Coordinate hyperplanes and coordinate strata `Δ_i` -/

section CoordinateStrata

variable {K : Type*} [Field K] {n : ℕ}

/-- The `i`-th coordinate hyperplane `H_i = Z(x_i) ⊆ ℙ K (Fin (n + 1) → K)`. -/
noncomputable def coordHyperplane (i : Fin (n + 1)) : Set (ℙ K (Fin (n + 1) → K)) :=
  (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K).hypersurfaceLocus

/-- Definitional unfolding of `Papers.arxiv_2109_09548.coordHyperplane`. -/
theorem coordHyperplane_def (i : Fin (n + 1)) :
    coordHyperplane (K := K) i =
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K).hypersurfaceLocus := rfl

/-- A projective point lies in `coordHyperplane i` iff its `i`-th representative coordinate is
zero. -/
@[simp, grind =]
theorem mem_coordHyperplane_iff {i : Fin (n + 1)} {p : ℙ K (Fin (n + 1) → K)} :
    p ∈ coordHyperplane i ↔ p.rep i = 0 := by
  rw [coordHyperplane_def, MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep
    (MvPolynomial.isHomogeneous_X K i)]
  simp

/-- Membership of `[v]` in `coordHyperplane i` is equivalent to `v i = 0`. -/
theorem mk_mem_coordHyperplane_iff (i : Fin (n + 1)) {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    mk K v hv ∈ coordHyperplane i ↔ v i = 0 := by
  rw [coordHyperplane_def, MvPolynomial.mk_mem_hypersurfaceLocus_iff
    (MvPolynomial.isHomogeneous_X K i)]
  simp

/-- Every coordinate hyperplane is closed in the projective Zariski topology. -/
theorem isClosed_projZariski_coordHyperplane (i : Fin (n + 1)) :
    @IsClosed (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1)))
      (coordHyperplane i) := by
  rw [coordHyperplane_def]
  exact isClosed_projZariski_hypersurfaceLocus _

/-- Every coordinate hyperplane is an irreducible projective hypersurface. -/
theorem isIrreducibleHypersurface_coordHyperplane (i : Fin (n + 1)) :
    IsIrreducibleHypersurface (coordHyperplane (K := K) i) :=
  ⟨1, MvPolynomial.X i, le_rfl, MvPolynomial.isHomogeneous_X K i,
    MvPolynomial.prime_X.irreducible, rfl⟩

/-- Over an infinite field `K`, the projective vanishing ideal of `coordHyperplane i` is generated
by `MvPolynomial.X i`. -/
theorem projVanishingIdeal_coordHyperplane [Infinite K] (i : Fin (n + 1)) :
    projVanishingIdeal K (coordHyperplane i) = Ideal.span {MvPolynomial.X i} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [mem_projVanishingIdeal_iff] at hf
    let g : MvPolynomial (Fin n) K := MvPolynomial.aeval (i.insertNth 0 MvPolynomial.X) f
    have hsub : f - MvPolynomial.rename i.succAbove g ∈ Ideal.span {MvPolynomial.X i} := by
      clear hf; dsimp only [g]
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        have hadd : p + q - MvPolynomial.rename i.succAbove
            (MvPolynomial.aeval (i.insertNth 0 MvPolynomial.X) (p + q)) =
            (p - MvPolynomial.rename i.succAbove
              (MvPolynomial.aeval (i.insertNth 0 MvPolynomial.X) p)) +
            (q - MvPolynomial.rename i.succAbove
              (MvPolynomial.aeval (i.insertNth 0 MvPolynomial.X) q)) := by
          simp only [map_add]; ring
        exact hadd ▸ Ideal.add_mem _ hp hq
      | mul_X p k hp =>
        refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
        · simp only [map_mul, MvPolynomial.aeval_X, Fin.insertNth_apply_same, mul_zero,
            map_zero, sub_zero]
          exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
        · have hterm : p * MvPolynomial.X (i.succAbove j) - MvPolynomial.rename i.succAbove
              (MvPolynomial.aeval (i.insertNth 0 MvPolynomial.X)
                (p * MvPolynomial.X (i.succAbove j))) =
              (p - MvPolynomial.rename i.succAbove
                (MvPolynomial.aeval (i.insertNth 0 MvPolynomial.X) p)) *
                MvPolynomial.X (i.succAbove j) := by
            simp only [map_mul, MvPolynomial.aeval_X, Fin.insertNth_apply_succAbove,
              MvPolynomial.rename_X]
            ring
          exact hterm ▸ Ideal.mul_mem_right _ _ hp
    have hg0 : g = 0 := by
      refine MvPolynomial.funext fun w ↦ ?_
      have hw_mem : i.insertNth (α := fun _ ↦ K) 0 w ∈
          affineCone (coordHyperplane (K := K) i) := by
        by_cases hw0 : i.insertNth (α := fun _ ↦ K) 0 w = 0
        · exact hw0 ▸ zero_mem_affineCone _
        · rw [mem_affineCone_iff_mk_mem hw0, mk_mem_coordHyperplane_iff]; simp
      have hcomp := AlgHom.congr_fun
        (MvPolynomial.comp_aeval (i.insertNth (0 : MvPolynomial (Fin n) K) MvPolynomial.X)
          (MvPolynomial.aeval w)) f
      have hfun : (fun k ↦ MvPolynomial.aeval w
          (i.insertNth (α := fun _ ↦ MvPolynomial (Fin n) K) 0 MvPolynomial.X k)) =
          i.insertNth (α := fun _ ↦ K) 0 w := by
        ext k; refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp
      rw [AlgHom.comp_apply, hfun, MvPolynomial.aeval_eq_eval] at hcomp
      have heval : MvPolynomial.eval w g =
          MvPolynomial.eval (i.insertNth (α := fun _ ↦ K) 0 w) f := by
        simpa [g, MvPolynomial.aeval_eq_eval] using hcomp
      rw [heval, hf _ hw_mem, map_zero]
    rwa [hg0, map_zero, sub_zero] at hsub
  · rw [Ideal.span_singleton_le_iff_mem, mem_projVanishingIdeal_iff]
    intro v hv; rw [MvPolynomial.eval_X]
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (mk_mem_coordHyperplane_iff i hv0).mp ((mem_affineCone_iff_mk_mem hv0).mp hv)

/-- Over an infinite field `K` with `1 ≤ n`, every coordinate hyperplane is projective
Zariski-irreducible. -/
theorem isIrreducible_projZariski_coordHyperplane [Infinite K] (hn : 1 ≤ n) (i : Fin (n + 1)) :
    @IsIrreducible (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1)))
      (coordHyperplane i) := by
  have hne : (coordHyperplane (K := K) i).Nonempty := by
    have : Nontrivial (Fin (n + 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
    obtain ⟨j, hji⟩ := exists_ne i
    exact ⟨mk K (Pi.single j 1) (by simp),
      (mk_mem_coordHyperplane_iff i _).mpr (by simp [hji.symm])⟩
  rw [isIrreducible_projZariski_iff_isPrime_projVanishingIdeal hne,
    projVanishingIdeal_coordHyperplane]
  exact Ideal.isPrime_span_singleton_of_prime MvPolynomial.prime_X

/-- The union `⋃ i, H_i` of all coordinate hyperplanes in `ℙ K (Fin (n + 1) → K)`. -/
noncomputable def coordHyperplaneUnion : Set (ℙ K (Fin (n + 1) → K)) :=
  ⋃ i : Fin (n + 1), coordHyperplane i

/-- Definitional unfolding of `Papers.arxiv_2109_09548.coordHyperplaneUnion`. -/
theorem coordHyperplaneUnion_def :
    (coordHyperplaneUnion : Set (ℙ K (Fin (n + 1) → K))) =
      ⋃ i : Fin (n + 1), coordHyperplane i := rfl

/-- A projective point lies in `coordHyperplaneUnion` iff some coordinate of `p.rep` vanishes. -/
@[simp, grind =]
theorem mem_coordHyperplaneUnion_iff {p : ℙ K (Fin (n + 1) → K)} :
    p ∈ coordHyperplaneUnion ↔ ∃ i : Fin (n + 1), p.rep i = 0 := by
  simp [coordHyperplaneUnion_def]

/-- Membership of `[v]` in `coordHyperplaneUnion` is equivalent to `∃ i, v i = 0`. -/
theorem mk_mem_coordHyperplaneUnion_iff {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    mk K v hv ∈ coordHyperplaneUnion ↔ ∃ i : Fin (n + 1), v i = 0 := by
  simp only [coordHyperplaneUnion_def, Set.mem_iUnion, mk_mem_coordHyperplane_iff]

/-- A point avoids `coordHyperplaneUnion` iff all coordinates of `p.rep` are nonzero. -/
theorem notMem_coordHyperplaneUnion_iff {p : ℙ K (Fin (n + 1) → K)} :
    p ∉ coordHyperplaneUnion ↔ ∀ i : Fin (n + 1), p.rep i ≠ 0 := by
  simp

/-- `[v]` avoids `coordHyperplaneUnion` iff all coordinates of `v` are nonzero. -/
theorem mk_notMem_coordHyperplaneUnion_iff {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    mk K v hv ∉ coordHyperplaneUnion ↔ ∀ i : Fin (n + 1), v i ≠ 0 := by
  rw [mk_mem_coordHyperplaneUnion_iff]; push Not; rfl

/-- The union of coordinate hyperplanes is closed in the projective Zariski topology. -/
theorem isClosed_projZariski_coordHyperplaneUnion :
    @IsClosed (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1)))
      coordHyperplaneUnion := by
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  have huniv : (⋃ i : Fin (n + 1), coordHyperplane (K := K) i) =
      ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), coordHyperplane (K := K) i := by simp
  rw [coordHyperplaneUnion_def, huniv]
  exact isClosed_biUnion_finset fun i _ ↦ isClosed_projZariski_coordHyperplane i

/-- The `i`-th coordinate stratum `Δ_i` in `ℙ K (Fin (n + 1) → K)`, defined as the union of
all intersections of `n - i` coordinate hyperplanes. -/
noncomputable def coordStratum (i : ℕ) : Set (ℙ K (Fin (n + 1) → K)) :=
  ⋃ (S : Finset (Fin (n + 1))) (_ : S.card = n - i), ⋂ j ∈ S, coordHyperplane j

/-- Definitional unfolding of `Papers.arxiv_2109_09548.coordStratum`. -/
theorem coordStratum_def (i : ℕ) :
    (coordStratum (K := K) (n := n) i) =
      ⋃ (S : Finset (Fin (n + 1))) (_ : S.card = n - i), ⋂ j ∈ S, coordHyperplane j := rfl

/-- Elements of `Δ_i` are precisely the points having at least `n - i` zero coordinates. -/
theorem mem_coordStratum_iff_le_card_eq_zero [DecidableEq K] {i : ℕ}
    {p : ℙ K (Fin (n + 1) → K)} :
    p ∈ coordStratum i ↔ n - i ≤ (Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j = 0).card := by
  rw [coordStratum_def]
  simp only [Set.mem_iUnion, Set.mem_iInter, mem_coordHyperplane_iff]
  constructor
  · rintro ⟨S, hS, hp⟩
    rw [← hS]
    exact Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp j hj⟩
  · intro hle
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨S, hScard, fun j hj ↦ (Finset.mem_filter.mp (hSsub hj)).2⟩

/-- Elements of `Δ_i` are precisely the points having at most `i + 1` nonzero coordinates. -/
theorem mem_coordStratum_iff_card_ne_zero_le [DecidableEq K] {i : ℕ}
    {p : ℙ K (Fin (n + 1) → K)} :
    p ∈ coordStratum i ↔ (Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j ≠ 0).card ≤ i + 1 := by
  rw [mem_coordStratum_iff_le_card_eq_zero]
  have hpart : (Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j = 0).card +
      (Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j ≠ 0).card = n + 1 := by
    simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun j ↦ p.rep j = 0)
  omega

/-- Decidable-free version of `mem_coordStratum_iff_le_card_eq_zero` using `Set.ncard`. -/
theorem mem_coordStratum_iff_le_ncard_eq_zero {i : ℕ} {p : ℙ K (Fin (n + 1) → K)} :
    p ∈ coordStratum i ↔ n - i ≤ {j : Fin (n + 1) | p.rep j = 0}.ncard := by
  classical
  rw [mem_coordStratum_iff_le_card_eq_zero, ← Set.ncard_coe_finset,
    show (↑(Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j = 0) : Set (Fin (n + 1))) =
      {j : Fin (n + 1) | p.rep j = 0} by ext; simp]

/-- Decidable-free version of `mem_coordStratum_iff_card_ne_zero_le` using `Set.ncard`. -/
theorem mem_coordStratum_iff_ncard_ne_zero_le {i : ℕ} {p : ℙ K (Fin (n + 1) → K)} :
    p ∈ coordStratum i ↔ {j : Fin (n + 1) | p.rep j ≠ 0}.ncard ≤ i + 1 := by
  classical
  rw [mem_coordStratum_iff_card_ne_zero_le, ← Set.ncard_coe_finset,
    show (↑(Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j ≠ 0) : Set (Fin (n + 1))) =
      {j : Fin (n + 1) | p.rep j ≠ 0} by ext; simp]

/-- `Δ_0` is the set of the `n + 1` coordinate points `[1 : 0 : … : 0], …, [0 : … : 0 : 1]`. -/
theorem coordStratum_zero_eq_range_single :
    (coordStratum (K := K) (n := n) 0) =
      Set.range fun j : Fin (n + 1) ↦ Projectivization.mk K (Pi.single j 1) (by simp) := by
  classical
  ext p
  rw [mem_coordStratum_iff_card_ne_zero_le, zero_add]
  constructor
  · intro hle
    let nz := Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j ≠ 0
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp p.rep_ne_zero
    have hpos : 0 < nz.card :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (le_antisymm hle hpos)
    refine ⟨j, ?_⟩
    conv_rhs => rw [← p.mk_rep]
    rw [mk_eq_mk_iff']
    have hj_nz : p.rep j ≠ 0 := by
      have hmem : j ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j ≠ 0 := by
        rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j ≠ 0) = {j} from hj]
        exact Finset.mem_singleton_self j
      exact (Finset.mem_filter.mp hmem).2
    refine ⟨(p.rep j)⁻¹, funext fun k ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj; simp [inv_mul_cancel₀ hj_nz]
    · have hnot : k ∉ Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j ≠ 0 := by
        rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦ p.rep j ≠ 0) = {j} from hj,
          Finset.mem_singleton]
        exact hkj
      have hrep0 : p.rep k = 0 := by simpa using hnot
      simp [Pi.single_eq_of_ne hkj, hrep0]
  · rintro ⟨j, rfl⟩
    have hsub : (Finset.univ.filter fun k : Fin (n + 1) ↦
        (mk K (Pi.single j (1 : K) : Fin (n + 1) → K) (by simp)).rep k ≠ 0) ⊆ {j} := by
      intro k hk; rw [Finset.mem_singleton]; by_contra hkj
      have h0 : (mk K (Pi.single j (1 : K) : Fin (n + 1) → K) (by simp)).rep k = 0 := by
        rw [← mem_coordHyperplane_iff, mk_mem_coordHyperplane_iff]
        simp [hkj]
      exact (Finset.mem_filter.mp hk).2 h0
    exact (Finset.card_le_card hsub).trans (by simp)

/-- For `1 ≤ n`, `Δ_{n - 1}` is the union of the coordinate hyperplanes. -/
theorem coordStratum_sub_one_eq_coordHyperplaneUnion (hn : 1 ≤ n) :
    (coordStratum (K := K) (n := n) (n - 1)) = coordHyperplaneUnion := by
  ext p
  rw [coordStratum_def, coordHyperplaneUnion_def]
  have hsub : n - (n - 1) = 1 := by omega
  simp only [hsub, Set.mem_iUnion, Set.mem_iInter, mem_coordHyperplane_iff]
  constructor
  · rintro ⟨S, hS, hp⟩
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS
    exact ⟨j, hp j (Finset.mem_singleton_self j)⟩
  · rintro ⟨j, hj⟩
    exact ⟨{j}, Finset.card_singleton j, fun k hk ↦ (Finset.mem_singleton.mp hk) ▸ hj⟩

/-- For `1 ≤ n`, a point avoids `Δ_{n - 1}` iff all coordinates of `p.rep` are nonzero. -/
theorem notMem_coordStratum_sub_one_iff (hn : 1 ≤ n) {p : ℙ K (Fin (n + 1) → K)} :
    p ∉ coordStratum (K := K) (n := n) (n - 1) ↔ ∀ i : Fin (n + 1), p.rep i ≠ 0 := by
  rw [coordStratum_sub_one_eq_coordHyperplaneUnion hn, notMem_coordHyperplaneUnion_iff]

/-- The coordinate strata form an increasing chain `Δ_i ⊆ Δ_j` for `i ≤ j`. -/
theorem coordStratum_mono {i j : ℕ} (hij : i ≤ j) :
    (coordStratum (K := K) (n := n) i) ⊆ coordStratum j := by
  classical
  intro p hp
  rw [mem_coordStratum_iff_card_ne_zero_le] at hp ⊢
  omega

/-- For `i < j ≤ n`, the inclusion `Δ_i ⊂ Δ_j` is strict. -/
theorem coordStratum_strictMono {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    (coordStratum (K := K) (n := n) i) ⊂ coordStratum j := by
  classical
  refine ssubset_iff_subset_ne.mpr ⟨coordStratum_mono hij.le, fun heq ↦ ?_⟩
  let v : Fin (n + 1) → K := fun k ↦ if k.val ≤ j then (1 : K) else (0 : K)
  have hv : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by
    have h0' := congrFun h0 (0 : Fin (n + 1))
    simp [v] at h0')
  let p := mk K v hv
  have hcard : (Finset.univ.filter fun k : Fin (n + 1) ↦ p.rep k ≠ 0).card = j + 1 := by
    have hfilt : (Finset.univ.filter fun k : Fin (n + 1) ↦ p.rep k ≠ 0) =
        Finset.univ.filter fun k : Fin (n + 1) ↦ k.val ≤ j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ← mem_coordHyperplane_iff,
        p, mk_mem_coordHyperplane_iff]
      simp [v]
    rw [hfilt]
    have hbij : (Finset.univ.filter fun k : Fin (n + 1) ↦ k.val ≤ j).card =
        (Finset.range (j + 1)).card := by
      refine Finset.card_nbij' (fun k ↦ k.val)
        (fun m ↦ if hm : m < n + 1 then (⟨m, hm⟩ : Fin (n + 1)) else 0) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [Nat.lt_succ_of_le hk]
      · intro m hm; simp only [Finset.mem_coe, Finset.mem_range] at hm
        have hmn : m < n + 1 := by omega
        simp [hmn, Nat.le_of_lt_succ hm]
      · intro k _; simp [k.isLt]
      · intro m hm; simp only [Finset.mem_coe, Finset.mem_range] at hm
        have hmn : m < n + 1 := by omega
        simp [hmn]
    rwa [Finset.card_range] at hbij
  have hpj : p ∈ coordStratum j := by rw [mem_coordStratum_iff_card_ne_zero_le, hcard]
  have hpi : p ∈ coordStratum i := heq ▸ hpj
  rw [mem_coordStratum_iff_card_ne_zero_le, hcard] at hpi
  omega

/-- The top coordinate stratum `Δ_n` is the entire projective space `ℙ K (Fin (n + 1) → K)`. -/
@[simp]
theorem coordStratum_self :
    (coordStratum (K := K) (n := n) n) = Set.univ := by
  classical
  ext p; rw [mem_coordStratum_iff_le_card_eq_zero, Nat.sub_self]; simp

/-- Every coordinate stratum `Δ_i` is closed in the projective Zariski topology. -/
theorem isClosed_projZariski_coordStratum (i : ℕ) :
    @IsClosed (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1)))
      (coordStratum i) := by
  classical
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  have heq : (coordStratum (K := K) (n := n) i) =
      ⋃ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (n - i),
        ⋂ j ∈ S, coordHyperplane j := by
    ext p; simp [coordStratum_def, Finset.mem_powersetCard]
  rw [heq]
  exact isClosed_biUnion_finset fun S _ ↦ isClosed_biInter fun j _ ↦
    isClosed_projZariski_coordHyperplane j

end CoordinateStrata

/-! ### Part 2: Pointwise Hadamard product and variety Hadamard product `V ⋆ W` -/

section HadamardPoints

variable {K ι : Type*} [Field K]

/-- Two projective points `p, q ∈ ℙ K (ι → K)` have a defined Hadamard product if the
coordinatewise product `p.rep * q.rep` is nonzero. -/
def HadamardDefined (p q : ℙ K (ι → K)) : Prop :=
  p.rep * q.rep ≠ 0

/-- Definitional unfolding of `Papers.arxiv_2109_09548.HadamardDefined`. -/
theorem hadamardDefined_def (p q : ℙ K (ι → K)) :
    HadamardDefined p q = (p.rep * q.rep ≠ 0) := rfl

/-- Characterization of `HadamardDefined` in terms of an index where both coordinates are
nonzero. -/
theorem hadamardDefined_iff {p q : ℙ K (ι → K)} :
    HadamardDefined p q ↔ ∃ i : ι, p.rep i * q.rep i ≠ 0 := by
  rw [hadamardDefined_def, Function.ne_iff]; rfl

/-- Representative-independent characterization of `HadamardDefined` on `mk K a ha` and
`mk K b hb`. -/
@[simp]
theorem mk_hadamardDefined_mk_iff {a b : ι → K} (ha : a ≠ 0) (hb : b ≠ 0) :
    HadamardDefined (mk K a ha) (mk K b hb) ↔ a * b ≠ 0 := by
  obtain ⟨c₁, hc₁⟩ := exists_smul_eq_mk_rep K a ha
  obtain ⟨c₂, hc₂⟩ := exists_smul_eq_mk_rep K b hb
  rw [hadamardDefined_def, ← hc₁, ← hc₂]
  have hsmul : (c₁ • a) * (c₂ • b) = ((c₁ * c₂ : Kˣ) : K) • (a * b) := by
    ext i; simp [Units.smul_def]; ring
  rw [hsmul, smul_ne_zero_iff]
  simp [Units.ne_zero]

/-- Coordinatewise index form of `mk_hadamardDefined_mk_iff`. -/
theorem mk_hadamardDefined_mk_iff_exists {a b : ι → K} (ha : a ≠ 0) (hb : b ≠ 0) :
    HadamardDefined (mk K a ha) (mk K b hb) ↔ ∃ i : ι, a i * b i ≠ 0 := by
  rw [mk_hadamardDefined_mk_iff, Function.ne_iff]; rfl

/-- Symmetry of `HadamardDefined`. -/
theorem HadamardDefined.symm {p q : ℙ K (ι → K)} (h : HadamardDefined p q) :
    HadamardDefined q p := by
  rwa [hadamardDefined_def, mul_comm]

/-- If every coordinate of `p.rep` is nonzero, then `HadamardDefined p q` holds for every `q`. -/
theorem hadamardDefined_of_forall_ne_zero_left {p : ℙ K (ι → K)}
    (hp : ∀ i, p.rep i ≠ 0) (q : ℙ K (ι → K)) : HadamardDefined p q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp q.rep_ne_zero
  exact hadamardDefined_iff.mpr ⟨i, mul_ne_zero (hp i) hi⟩

/-- If every coordinate of `q.rep` is nonzero, then `HadamardDefined p q` holds for every `p`. -/
theorem hadamardDefined_of_forall_ne_zero_right (p : ℙ K (ι → K)) {q : ℙ K (ι → K)}
    (hq : ∀ i, q.rep i ≠ 0) : HadamardDefined p q :=
  (hadamardDefined_of_forall_ne_zero_left hq p).symm

/-- The pointwise Hadamard product `p ⋆ q = [a₀ b₀ : … : aₙ bₙ]` of two projective points whose
Hadamard product is defined. -/
noncomputable def hadamardPt (p q : ℙ K (ι → K)) (h : HadamardDefined p q) : ℙ K (ι → K) :=
  mk K (p.rep * q.rep) h

/-- Definitional unfolding of `Papers.arxiv_2109_09548.hadamardPt`. -/
theorem hadamardPt_def (p q : ℙ K (ι → K)) (h : HadamardDefined p q) :
    hadamardPt p q h = mk K (p.rep * q.rep) h := rfl

/-- Computation of `hadamardPt` in homogeneous coordinates. -/
theorem hadamardPt_mk {a b : ι → K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : HadamardDefined (mk K a ha) (mk K b hb)) (hab : a * b ≠ 0) :
    hadamardPt (mk K a ha) (mk K b hb) h = mk K (a * b) hab := by
  obtain ⟨c₁, hc₁⟩ := exists_smul_eq_mk_rep K a ha
  obtain ⟨c₂, hc₂⟩ := exists_smul_eq_mk_rep K b hb
  have h' : (mk K a ha).rep * (mk K b hb).rep ≠ 0 := h
  change mk K ((mk K a ha).rep * (mk K b hb).rep) h' = mk K (a * b) hab
  rw [mk_eq_mk_iff']
  refine ⟨(c₁ * c₂ : K), ?_⟩
  rw [← hc₁, ← hc₂]
  ext i; simp [Units.smul_def]; ring

/-- Commutativity of the pointwise Hadamard product. -/
theorem hadamardPt_comm (p q : ℙ K (ι → K)) (h : HadamardDefined p q) :
    hadamardPt p q h = hadamardPt q p h.symm := by
  have h1 : p.rep * q.rep ≠ 0 := h
  have h2 : q.rep * p.rep ≠ 0 := h.symm
  change mk K (p.rep * q.rep) h1 = mk K (q.rep * p.rep) h2
  congr 1; exact mul_comm p.rep q.rep

/-- Associativity of the pointwise Hadamard product when triple products are nonzero. -/
theorem hadamardPt_assoc {p q r : ℙ K (ι → K)} (hpq : HadamardDefined p q)
    (hqr : HadamardDefined q r) (hpqr : p.rep * q.rep * r.rep ≠ 0) :
    hadamardPt (hadamardPt p q hpq) r
        (by
          obtain ⟨c₁, hc₁⟩ := exists_smul_eq_mk_rep K (p.rep * q.rep) hpq
          rw [hadamardDefined_def, hadamardPt_def, ← hc₁]
          have hsm : (c₁ • (p.rep * q.rep)) * r.rep = (c₁ : K) • (p.rep * q.rep * r.rep) := by
            ext i; simp [Units.smul_def]; ring
          rw [hsm]
          exact smul_ne_zero c₁.ne_zero hpqr) =
      hadamardPt p (hadamardPt q r hqr)
        (by
          obtain ⟨c₂, hc₂⟩ := exists_smul_eq_mk_rep K (q.rep * r.rep) hqr
          rw [hadamardDefined_def, hadamardPt_def, ← hc₂]
          have hsm : p.rep * (c₂ • (q.rep * r.rep)) = (c₂ : K) • (p.rep * q.rep * r.rep) := by
            ext i; simp [Units.smul_def]; ring
          rw [hsm]
          exact smul_ne_zero c₂.ne_zero hpqr) := by
  obtain ⟨c₁, hc₁⟩ := exists_smul_eq_mk_rep K (p.rep * q.rep) hpq
  obtain ⟨c₂, hc₂⟩ := exists_smul_eq_mk_rep K (q.rep * r.rep) hqr
  rw [← hadamardPt_def] at hc₁ hc₂
  have hL : (hadamardPt p q hpq).rep * r.rep ≠ 0 := by
    rw [← hc₁]
    have hsm : (c₁ • (p.rep * q.rep)) * r.rep = (c₁ : K) • (p.rep * q.rep * r.rep) := by
      ext i; simp [Units.smul_def]; ring
    rw [hsm]; exact smul_ne_zero c₁.ne_zero hpqr
  have hR : p.rep * (hadamardPt q r hqr).rep ≠ 0 := by
    rw [← hc₂]
    have hsm : p.rep * (c₂ • (q.rep * r.rep)) = (c₂ : K) • (p.rep * q.rep * r.rep) := by
      ext i; simp [Units.smul_def]; ring
    rw [hsm]; exact smul_ne_zero c₂.ne_zero hpqr
  change mk K ((hadamardPt p q hpq).rep * r.rep) hL =
    mk K (p.rep * (hadamardPt q r hqr).rep) hR
  rw [mk_eq_mk_iff']
  refine ⟨(c₁ * c₂⁻¹ : K), ?_⟩
  rw [← hc₁, ← hc₂]
  ext i
  simp [Units.smul_def]
  field_simp [c₂.ne_zero]

/-- The Hadamard identity point `[1 : … : 1] ∈ ℙ K (ι → K)` when `ι` is nonempty. -/
noncomputable def hadamardOne [Nonempty ι] : ℙ K (ι → K) :=
  mk K (1 : ι → K) one_ne_zero

/-- Definitional unfolding of `Papers.arxiv_2109_09548.hadamardOne`. -/
theorem hadamardOne_def [Nonempty ι] :
    (hadamardOne : ℙ K (ι → K)) = mk K (1 : ι → K) one_ne_zero := rfl

/-- The Hadamard product of any point with `hadamardOne` on the right is defined. -/
theorem hadamardDefined_hadamardOne_right [Nonempty ι] (p : ℙ K (ι → K)) :
    HadamardDefined p hadamardOne := by
  rw [← p.mk_rep, hadamardOne_def, mk_hadamardDefined_mk_iff, mul_one]
  exact p.rep_ne_zero

/-- The Hadamard product of `hadamardOne` on the left with any point is defined. -/
theorem hadamardDefined_hadamardOne_left [Nonempty ι] (p : ℙ K (ι → K)) :
    HadamardDefined hadamardOne p :=
  (hadamardDefined_hadamardOne_right p).symm

/-- Multiplying any point by `hadamardOne` on the right fixes the point. -/
@[simp]
theorem hadamardPt_hadamardOne_right [Nonempty ι] (p : ℙ K (ι → K)) :
    hadamardPt p hadamardOne (hadamardDefined_hadamardOne_right p) = p := by
  have h1 : hadamardPt (mk K p.rep p.rep_ne_zero) (mk K (1 : ι → K) one_ne_zero)
      ((mk_hadamardDefined_mk_iff p.rep_ne_zero one_ne_zero).mpr (by simp [p.rep_ne_zero])) =
      mk K (p.rep * 1) (by simp [p.rep_ne_zero]) :=
    hadamardPt_mk p.rep_ne_zero one_ne_zero _ (by simp [p.rep_ne_zero])
  simpa only [mk_rep, hadamardOne_def, mul_one] using h1

/-- Multiplying any point by `hadamardOne` on the left fixes the point. -/
@[simp]
theorem hadamardPt_hadamardOne_left [Nonempty ι] (p : ℙ K (ι → K)) :
    hadamardPt hadamardOne p (hadamardDefined_hadamardOne_left p) = p := by
  rw [hadamardPt_comm, hadamardPt_hadamardOne_right]

/-- The `r`-th pointwise Hadamard power `[p₀ʳ : … : pₙʳ]` of a projective point `p`, equal to
`hadamardOne` for `r = 0` and `p` for `r = 1`. -/
noncomputable def hadamardPtPow (p : ℙ K (ι → K)) (r : ℕ) : ℙ K (ι → K) :=
  mk K (p.rep ^ r) fun h ↦ p.rep_ne_zero (funext fun i ↦ eq_zero_of_pow_eq_zero (congrFun h i))

/-- Definitional unfolding of `Papers.arxiv_2109_09548.hadamardPtPow`. -/
theorem hadamardPtPow_def (p : ℙ K (ι → K)) (r : ℕ) (h : p.rep ^ r ≠ 0) :
    hadamardPtPow p r = mk K (p.rep ^ r) h := rfl

/-- The `0`-th pointwise Hadamard power of any point is `hadamardOne`. -/
@[simp]
theorem hadamardPtPow_zero [Nonempty ι] (p : ℙ K (ι → K)) :
    hadamardPtPow p 0 = hadamardOne := by
  simp [hadamardPtPow, hadamardOne_def]

/-- The `1`-st pointwise Hadamard power of any point is the point itself. -/
@[simp]
theorem hadamardPtPow_one (p : ℙ K (ι → K)) :
    hadamardPtPow p 1 = p := by
  simp [hadamardPtPow]

/-- Computation of `hadamardPtPow` in homogeneous coordinates. -/
theorem hadamardPtPow_mk {v : ι → K} (hv : v ≠ 0) (r : ℕ) (hvr : v ^ r ≠ 0) :
    hadamardPtPow (mk K v hv) r = mk K (v ^ r) hvr := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K v hv
  have h1 : (mk K v hv).rep ^ r ≠ 0 :=
    fun h ↦ (mk K v hv).rep_ne_zero (funext fun i ↦ eq_zero_of_pow_eq_zero (congrFun h i))
  change mk K ((mk K v hv).rep ^ r) h1 = mk K (v ^ r) hvr
  rw [mk_eq_mk_iff']
  refine ⟨((c : K) ^ r), ?_⟩
  rw [← hc]
  ext i; simp [Units.smul_def, mul_pow]

/-- Recurrence `p^{r + 1} = p ⋆ p^r` for pointwise Hadamard powers. -/
theorem hadamardPtPow_succ (p : ℙ K (ι → K)) (r : ℕ) :
    ∃ h : HadamardDefined p (hadamardPtPow p r),
      hadamardPtPow p (r + 1) = hadamardPt p (hadamardPtPow p r) h := by
  have hpr : p.rep ^ r ≠ 0 :=
    fun h ↦ p.rep_ne_zero (funext fun i ↦ eq_zero_of_pow_eq_zero (congrFun h i))
  have hpr1 : p.rep * p.rep ^ r ≠ 0 := by
    rw [← pow_succ']
    exact fun h ↦ p.rep_ne_zero (funext fun i ↦ eq_zero_of_pow_eq_zero (congrFun h i))
  have hdef : HadamardDefined p (hadamardPtPow p r) := by
    have : HadamardDefined (mk K p.rep p.rep_ne_zero) (mk K (p.rep ^ r) hpr) :=
      (mk_hadamardDefined_mk_iff p.rep_ne_zero hpr).mpr hpr1
    simpa only [p.mk_rep, hadamardPtPow_def p r hpr] using this
  refine ⟨hdef, ?_⟩
  have hmk := hadamardPt_mk p.rep_ne_zero hpr
    ((mk_hadamardDefined_mk_iff p.rep_ne_zero hpr).mpr hpr1) hpr1
  have hmk' : hadamardPt p (hadamardPtPow p r) hdef = mk K (p.rep ^ (r + 1)) (by
      simpa [← pow_succ'] using hpr1) := by
    simpa only [p.mk_rep, hadamardPtPow_def p r hpr, ← pow_succ'] using hmk
  rw [hmk', hadamardPtPow_def]

end HadamardPoints

section HadamardProduct

variable {K ι : Type*} [Field K]

/-- The Hadamard product `V ⋆ W` of two projective subsets `V, W ⊆ ℙ K (ι → K)`, defined as
the projective Zariski closure of `{p ⋆ q | p ∈ V, q ∈ W, HadamardDefined p q}`. -/
def hadamardProd (V W : Set (ℙ K (ι → K))) : Set (ℙ K (ι → K)) :=
  projZariskiClosure {r | ∃ p ∈ V, ∃ q ∈ W, ∃ h : HadamardDefined p q, r = hadamardPt p q h}

/-- Definitional unfolding of `Papers.arxiv_2109_09548.hadamardProd`. -/
theorem hadamardProd_def (V W : Set (ℙ K (ι → K))) :
    hadamardProd V W =
      projZariskiClosure
        {r | ∃ p ∈ V, ∃ q ∈ W, ∃ h : HadamardDefined p q, r = hadamardPt p q h} :=
  rfl

/-- Any defined pointwise Hadamard product `p ⋆ q` with `p ∈ V, q ∈ W` belongs to `V ⋆ W`. -/
theorem hadamardPt_mem_hadamardProd {V W : Set (ℙ K (ι → K))} {p q : ℙ K (ι → K)}
    (hp : p ∈ V) (hq : q ∈ W) (h : HadamardDefined p q) :
    hadamardPt p q h ∈ hadamardProd V W :=
  subset_projZariskiClosure _ ⟨p, hp, q, hq, h, rfl⟩

private lemma affineCone_hadamardLocus (V W : Set (ℙ K (ι → K))) :
    affineCone {r | ∃ p ∈ V, ∃ q ∈ W, ∃ h : HadamardDefined p q, r = hadamardPt p q h} =
      Set.image2 (· * ·) (affineCone V) (affineCone W) := by
  ext z
  constructor
  · rw [mem_affineCone_iff]
    rintro (rfl | ⟨hz, p, hp, q, hq, hdef, hmk⟩)
    · exact ⟨0, zero_mem_affineCone V, 0, zero_mem_affineCone W, zero_mul 0⟩
    · have heq : mk K z hz = mk K (p.rep * q.rep) hdef := hmk.trans (hadamardPt_def p q hdef)
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp heq
      refine ⟨c • p.rep, smul_mem_affineCone c (rep_mem_affineCone_iff.mpr hp),
        q.rep, rep_mem_affineCone_iff.mpr hq, ?_⟩
      ext i; have hci := congrFun hc i
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hci ⊢; rw [← hci]; ring
  · rintro ⟨v, hv, w, hw, rfl⟩
    by_cases hvw : v * w = 0
    · change (v * w) ∈ affineCone _
      rw [hvw]; exact zero_mem_affineCone _
    · have hv0 : v ≠ 0 := fun h0 ↦ hvw (by simp [h0])
      have hw0 : w ≠ 0 := fun h0 ↦ hvw (by simp [h0])
      have hdef : HadamardDefined (mk K v hv0) (mk K w hw0) :=
        (mk_hadamardDefined_mk_iff hv0 hw0).mpr hvw
      refine (mem_affineCone_iff_mk_mem hvw).mpr ?_
      exact ⟨mk K v hv0, (mem_affineCone_iff_mk_mem hv0).mp hv,
        mk K w hw0, (mem_affineCone_iff_mk_mem hw0).mp hw, hdef,
        (hadamardPt_mk hv0 hw0 hdef hvw).symm⟩

/-- The affine cone over `V ⋆ W` is the affine Zariski closure of the coordinatewise product of
the affine cones over `V` and `W`. -/
theorem affineCone_hadamardProd (V W : Set (ℙ K (ι → K))) :
    affineCone (hadamardProd V W) =
      MvPolynomial.zariskiClosure K (Set.image2 (· * ·) (affineCone V) (affineCone W)) := by
  rw [hadamardProd_def, affineCone_projZariskiClosure, affineCone_hadamardLocus]

private lemma zariskiClosure_image2_mul_zariskiClosure_left (A B : Set (ι → K)) :
    MvPolynomial.zariskiClosure K (Set.image2 (· * ·) (MvPolynomial.zariskiClosure K A) B) =
      MvPolynomial.zariskiClosure K (Set.image2 (· * ·) A B) := by
  refine subset_antisymm ((MvPolynomial.zariskiClosure K).closure_min ?_
    ((MvPolynomial.zariskiClosure K).isClosed_closure _))
    ((MvPolynomial.zariskiClosure K).monotone
      (Set.image2_subset ((MvPolynomial.zariskiClosure K).le_closure A) Subset.rfl))
  rintro _ ⟨a, ha, b, hb, rfl⟩
  let P : ι → MvPolynomial ι K := fun i ↦ MvPolynomial.C (b i) * MvPolynomial.X i
  have himg := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image (k := K)
    P A ⟨a, ha, rfl⟩
  have hfn : (fun x : ι → K ↦ fun i : ι ↦ MvPolynomial.aeval x (P i)) = (· * b) := by
    ext x i; simp [P, mul_comm]
  rw [hfn] at himg
  refine (MvPolynomial.zariskiClosure K).monotone ?_ himg
  rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, b, hb, rfl⟩

private lemma zariskiClosure_image2_mul_zariskiClosure_right (A B : Set (ι → K)) :
    MvPolynomial.zariskiClosure K (Set.image2 (· * ·) A (MvPolynomial.zariskiClosure K B)) =
      MvPolynomial.zariskiClosure K (Set.image2 (· * ·) A B) := by
  rw [Set.image2_comm mul_comm, zariskiClosure_image2_mul_zariskiClosure_left,
    Set.image2_comm mul_comm]

/-- Every Hadamard product `V ⋆ W` is closed in `projZariskiTopology K ι`. -/
theorem isClosed_projZariski_hadamardProd (V W : Set (ℙ K (ι → K))) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) (hadamardProd V W) :=
  isClosed_projZariski_projZariskiClosure _

/-- Taking the projective Zariski closure of `V ⋆ W` is a no-op. -/
@[simp]
theorem projZariskiClosure_hadamardProd (V W : Set (ℙ K (ι → K))) :
    projZariskiClosure (hadamardProd V W) = hadamardProd V W :=
  projZariskiClosure_idem _

/-- Commutativity of the Hadamard product of projective sets. -/
theorem hadamardProd_comm (V W : Set (ℙ K (ι → K))) :
    hadamardProd V W = hadamardProd W V :=
  affineCone_injective <| by
    rw [affineCone_hadamardProd, affineCone_hadamardProd, Set.image2_comm mul_comm]

/-- Associativity of the Hadamard product of projective sets. -/
theorem hadamardProd_assoc (U V W : Set (ℙ K (ι → K))) :
    hadamardProd (hadamardProd U V) W = hadamardProd U (hadamardProd V W) :=
  affineCone_injective <| by
    rw [affineCone_hadamardProd, affineCone_hadamardProd, affineCone_hadamardProd,
      affineCone_hadamardProd, zariskiClosure_image2_mul_zariskiClosure_left,
      zariskiClosure_image2_mul_zariskiClosure_right]
    congr 1; exact Set.image2_assoc mul_assoc

/-- Taking the projective Zariski closure of the left factor does not change `V ⋆ W`. -/
@[simp]
theorem hadamardProd_projZariskiClosure_left (V W : Set (ℙ K (ι → K))) :
    hadamardProd (projZariskiClosure V) W = hadamardProd V W :=
  affineCone_injective <| by
    rw [affineCone_hadamardProd, affineCone_projZariskiClosure,
      zariskiClosure_image2_mul_zariskiClosure_left, ← affineCone_hadamardProd]

/-- Taking the projective Zariski closure of the right factor does not change `V ⋆ W`. -/
@[simp]
theorem hadamardProd_projZariskiClosure_right (V W : Set (ℙ K (ι → K))) :
    hadamardProd V (projZariskiClosure W) = hadamardProd V W := by
  rw [hadamardProd_comm, hadamardProd_projZariskiClosure_left, hadamardProd_comm]

/-- Monotonicity of the Hadamard product in both arguments. -/
theorem hadamardProd_mono {V V' W W' : Set (ℙ K (ι → K))} (hV : V ⊆ V') (hW : W ⊆ W') :
    hadamardProd V W ⊆ hadamardProd V' W' := by
  intro r hr
  have hr' : r.rep ∈ affineCone (hadamardProd V W) := rep_mem_affineCone_iff.mpr hr
  rw [← rep_mem_affineCone_iff, affineCone_hadamardProd]
  rw [affineCone_hadamardProd] at hr'
  exact (MvPolynomial.zariskiClosure K).monotone
    (Set.image2_subset (affineCone_mono hV) (affineCone_mono hW)) hr'

/-- The Hadamard product with `∅` on the left is empty. -/
@[simp]
theorem hadamardProd_empty_left (W : Set (ℙ K (ι → K))) :
    hadamardProd (∅ : Set (ℙ K (ι → K))) W = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  have h1 : (∅ : Set (ℙ K (ι → K))) =
      {r | ∃ p ∈ (∅ : Set (ℙ K (ι → K))), ∃ q ∈ W,
        ∃ h : HadamardDefined p q, r = hadamardPt p q h} := by ext; simp
  rw [hadamardProd_def, ← h1, projZariskiClosure_empty] at hx
  exact hx

/-- The Hadamard product with `∅` on the right is empty. -/
@[simp]
theorem hadamardProd_empty_right (V : Set (ℙ K (ι → K))) :
    hadamardProd V (∅ : Set (ℙ K (ι → K))) = ∅ := by
  rw [hadamardProd_comm, hadamardProd_empty_left]

private lemma affineCone_union_eq (X Y : Set (ℙ K (ι → K))) :
    affineCone (X ∪ Y) = affineCone X ∪ affineCone Y := by
  ext v; by_cases hv : v = 0 <;> simp [hv, mem_affineCone_iff_mk_mem]

/-- Distributivity of `hadamardProd` over binary union on the left. -/
theorem hadamardProd_union_left (V₁ V₂ W : Set (ℙ K (ι → K))) :
    hadamardProd (V₁ ∪ V₂) W = hadamardProd V₁ W ∪ hadamardProd V₂ W :=
  affineCone_injective <| by
    rw [affineCone_hadamardProd, affineCone_union_eq, Set.image2_union_left,
      MvPolynomial.zariskiClosure_union, affineCone_union_eq,
      ← affineCone_hadamardProd, ← affineCone_hadamardProd]

/-- Distributivity of `hadamardProd` over binary union on the right. -/
theorem hadamardProd_union_right (V W₁ W₂ : Set (ℙ K (ι → K))) :
    hadamardProd V (W₁ ∪ W₂) = hadamardProd V W₁ ∪ hadamardProd V W₂ := by
  rw [hadamardProd_comm, hadamardProd_union_left, hadamardProd_comm W₁ V, hadamardProd_comm W₂ V]

/-- Distributivity of `hadamardProd` over finite `Finset` unions on the left. -/
theorem hadamardProd_biUnion_finset_left {α : Type*} (s : Finset α)
    (V : α → Set (ℙ K (ι → K))) (W : Set (ℙ K (ι → K))) :
    hadamardProd (⋃ a ∈ s, V a) W = ⋃ a ∈ s, hadamardProd (V a) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, hadamardProd_union_left, ih]

/-- Distributivity of `hadamardProd` over finite `Finset` unions on the right. -/
theorem hadamardProd_biUnion_finset_right {α : Type*} (s : Finset α)
    (V : Set (ℙ K (ι → K))) (W : α → Set (ℙ K (ι → K))) :
    hadamardProd V (⋃ a ∈ s, W a) = ⋃ a ∈ s, hadamardProd V (W a) := by
  simp_rw [hadamardProd_comm V, hadamardProd_biUnion_finset_left]

/-- Multiplying by `{hadamardOne}` on the right takes the projective Zariski closure. -/
@[simp]
theorem hadamardProd_singleton_hadamardOne_right [Nonempty ι] (V : Set (ℙ K (ι → K))) :
    hadamardProd V {hadamardOne} = projZariskiClosure V := by
  rw [hadamardProd_def]
  congr 1; ext r; constructor
  · rintro ⟨p, hp, q, hq, hdef, rfl⟩
    rw [Set.mem_singleton_iff] at hq; subst hq; simpa using hp
  · intro hr
    exact ⟨r, hr, hadamardOne, rfl, hadamardDefined_hadamardOne_right r,
      (hadamardPt_hadamardOne_right r).symm⟩

/-- Multiplying by `{hadamardOne}` on the left takes the projective Zariski closure. -/
@[simp]
theorem hadamardProd_singleton_hadamardOne_left [Nonempty ι] (V : Set (ℙ K (ι → K))) :
    hadamardProd {hadamardOne} V = projZariskiClosure V := by
  rw [hadamardProd_comm, hadamardProd_singleton_hadamardOne_right]

/-- The Hadamard product `P ⋆ V` of a single point `P` and a variety `V`. -/
def ptHadamardProd (p : ℙ K (ι → K)) (V : Set (ℙ K (ι → K))) : Set (ℙ K (ι → K)) :=
  hadamardProd {p} V

/-- Definitional unfolding of `Papers.arxiv_2109_09548.ptHadamardProd`. -/
theorem ptHadamardProd_def (p : ℙ K (ι → K)) (V : Set (ℙ K (ι → K))) :
    ptHadamardProd p V = hadamardProd {p} V := rfl

/-- The point-variety Hadamard product with `∅` is empty. -/
@[simp]
theorem ptHadamardProd_empty (p : ℙ K (ι → K)) :
    ptHadamardProd p (∅ : Set (ℙ K (ι → K))) = ∅ :=
  hadamardProd_empty_right {p}

/-- `ptHadamardProd` is invariant under projective Zariski closure of `V`. -/
@[simp]
theorem ptHadamardProd_projZariskiClosure (p : ℙ K (ι → K)) (V : Set (ℙ K (ι → K))) :
    ptHadamardProd p (projZariskiClosure V) = ptHadamardProd p V :=
  hadamardProd_projZariskiClosure_right {p} V

/-- `ptHadamardProd p V` is closed in the projective Zariski topology. -/
theorem isClosed_projZariski_ptHadamardProd (p : ℙ K (ι → K)) (V : Set (ℙ K (ι → K))) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) (ptHadamardProd p V) :=
  isClosed_projZariski_hadamardProd {p} V

/-- Distributivity of `ptHadamardProd` over binary union. -/
theorem ptHadamardProd_union (p : ℙ K (ι → K)) (V W : Set (ℙ K (ι → K))) :
    ptHadamardProd p (V ∪ W) = ptHadamardProd p V ∪ ptHadamardProd p W :=
  hadamardProd_union_right {p} V W

/-- Monotonicity of `ptHadamardProd p` in `V`. -/
theorem ptHadamardProd_mono (p : ℙ K (ι → K)) {V W : Set (ℙ K (ι → K))} (hVW : V ⊆ W) :
    ptHadamardProd p V ⊆ ptHadamardProd p W :=
  hadamardProd_mono Subset.rfl hVW

/-- `ptHadamardProd hadamardOne V = projZariskiClosure V`. -/
@[simp]
theorem ptHadamardProd_hadamardOne [Nonempty ι] (V : Set (ℙ K (ι → K))) :
    ptHadamardProd (hadamardOne : ℙ K (ι → K)) V = projZariskiClosure V :=
  hadamardProd_singleton_hadamardOne_left V

end HadamardProduct

/-! ### Part 3: Hadamard powers, irreducibility, emptiness, and dimension bounds -/

section HadamardPowers

variable {K ι : Type*} [Field K]

/-- The `r`-th Hadamard power `V^{⋆ r}` of a projective subset `V ⊆ ℙ K (ι → K)`, defined
recursively by `V^{⋆ 0} = {[1 : … : 1]}` and `V^{⋆ (r + 1)} = V ⋆ V^{⋆ r}`. -/
noncomputable def hadamardPow [Nonempty ι] (V : Set (ℙ K (ι → K))) :
    ℕ → Set (ℙ K (ι → K))
  | 0 => {hadamardOne}
  | r + 1 => hadamardProd V (hadamardPow V r)

/-- The `0`-th Hadamard power of `V` is `{hadamardOne}`. -/
@[simp]
theorem hadamardPow_zero [Nonempty ι] (V : Set (ℙ K (ι → K))) :
    hadamardPow V 0 = {hadamardOne} := rfl

/-- The `(r + 1)`-st Hadamard power of `V` is `V ⋆ V^{⋆ r}`. -/
theorem hadamardPow_succ [Nonempty ι] (V : Set (ℙ K (ι → K))) (r : ℕ) :
    hadamardPow V (r + 1) = hadamardProd V (hadamardPow V r) := rfl

/-- The `1`-st Hadamard power of `V` is `projZariskiClosure V`. -/
@[simp]
theorem hadamardPow_one [Nonempty ι] (V : Set (ℙ K (ι → K))) :
    hadamardPow V 1 = projZariskiClosure V :=
  hadamardProd_singleton_hadamardOne_right V

/-- For a Zariski-closed subset `V`, `hadamardPow V 1 = V`. -/
theorem hadamardPow_one_of_isClosed [Nonempty ι] {V : Set (ℙ K (ι → K))}
    (hV : @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) V) :
    hadamardPow V 1 = V := by
  rw [hadamardPow_one, isClosed_projZariski_iff.mp hV]

/-- The `2`-nd Hadamard power `V^{⋆ 2}` equals `V ⋆ V`. -/
@[simp]
theorem hadamardPow_two [Nonempty ι] (V : Set (ℙ K (ι → K))) :
    hadamardPow V 2 = hadamardProd V V := by
  rw [hadamardPow_succ, hadamardPow_one, hadamardProd_projZariskiClosure_right]

/-- Every Hadamard power `V^{⋆ r}` is closed in `projZariskiTopology K ι`. -/
theorem isClosed_projZariski_hadamardPow [Nonempty ι] (V : Set (ℙ K (ι → K))) (r : ℕ) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) (hadamardPow V r) := by
  cases r with
  | zero => exact isClosed_projZariski_singleton hadamardOne
  | succ r => exact isClosed_projZariski_hadamardProd V (hadamardPow V r)

/-- Additive law `V^{⋆ (r + s)} = V^{⋆ r} ⋆ V^{⋆ s}` for Hadamard powers. -/
theorem hadamardPow_add [Nonempty ι] (V : Set (ℙ K (ι → K))) (r s : ℕ) :
    hadamardPow V (r + s) = hadamardProd (hadamardPow V r) (hadamardPow V s) := by
  induction r with
  | zero =>
    rw [zero_add, hadamardPow_zero, hadamardProd_singleton_hadamardOne_left,
      isClosed_projZariski_iff.mp (isClosed_projZariski_hadamardPow V s)]
  | succ r ih =>
    rw [Nat.succ_add, hadamardPow_succ, ih, hadamardPow_succ, hadamardProd_assoc]

/-- Multiplicative law `(V^{⋆ r})^{⋆ s} = V^{⋆ (r * s)}` for Hadamard powers. -/
theorem hadamardPow_mul [Nonempty ι] (V : Set (ℙ K (ι → K))) (r s : ℕ) :
    hadamardPow (hadamardPow V r) s = hadamardPow V (r * s) := by
  induction s with
  | zero => simp
  | succ s ih => rw [hadamardPow_succ, ih, Nat.mul_succ, add_comm, hadamardPow_add]

/-- Monotonicity of `hadamardPow` in `V`. -/
theorem hadamardPow_mono [Nonempty ι] {V W : Set (ℙ K (ι → K))} (hVW : V ⊆ W) (r : ℕ) :
    hadamardPow V r ⊆ hadamardPow W r := by
  induction r with
  | zero => simp
  | succ r ih => exact hadamardProd_mono hVW ih

/-- For `1 ≤ r`, the `r`-th Hadamard power of `∅` is `∅`. -/
theorem hadamardPow_empty_of_ne_zero [Nonempty ι] {r : ℕ} (hr : r ≠ 0) :
    hadamardPow (∅ : Set (ℙ K (ι → K))) r = ∅ := by
  cases r with
  | zero => exact (hr rfl).elim
  | succ r => exact hadamardProd_empty_left _

/-- If `p ∈ V`, then `hadamardPtPow p r ∈ hadamardPow V r` for every `r`. -/
theorem hadamardPtPow_mem_hadamardPow [Nonempty ι] {V : Set (ℙ K (ι → K))} {p : ℙ K (ι → K)}
    (hp : p ∈ V) (r : ℕ) : hadamardPtPow p r ∈ hadamardPow V r := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hdef, heq⟩ := hadamardPtPow_succ p r
    rw [heq, hadamardPow_succ]
    exact hadamardPt_mem_hadamardProd hp ih hdef

/-- If `V` is nonempty, then `hadamardPow V r` is nonempty for every `r`. -/
theorem hadamardPow_nonempty [Nonempty ι] {V : Set (ℙ K (ι → K))} (hV : V.Nonempty) (r : ℕ) :
    (hadamardPow V r).Nonempty := by
  obtain ⟨p, hp⟩ := hV
  exact ⟨hadamardPtPow p r, hadamardPtPow_mem_hadamardPow hp r⟩

private lemma zeroLocus_rescale_mem_iff {Z : Set (ℙ K (ι → K))}
    (hZ : @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) Z)
    (p q : ℙ K (ι → K)) :
    q ∈ zeroLocus (fun f : MvPolynomial.vanishingIdeal K (affineCone Z) ↦
        MvPolynomial.rescale p.rep f.1) ↔
      ∀ h : HadamardDefined p q, hadamardPt p q h ∈ Z := by
  have hZcone : MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K (affineCone Z)) =
      affineCone Z := by
    rw [← MvPolynomial.zariskiClosure_apply, ← affineCone_projZariskiClosure,
      isClosed_projZariski_iff.mp hZ]
  constructor
  · intro hq hdef
    rw [hadamardPt_def, ← mem_affineCone_iff_mk_mem hdef, ← hZcone, MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have hrep : q.rep ∈ q.submodule := by
      rw [Projectivization.submodule_eq]
      exact Submodule.mem_span_singleton_self q.rep
    have hev := mem_zeroLocus_iff.mp hq ⟨f, hf⟩ q.rep hrep
    change MvPolynomial.eval q.rep (MvPolynomial.rescale p.rep f) = 0 at hev
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_rescale] at hev
    have hmul : (fun i ↦ p.rep i • q.rep i) = p.rep * q.rep := rfl
    rwa [hmul] at hev
  · rw [mem_zeroLocus_iff]
    intro hq ⟨f, hf⟩ v hv
    rw [Projectivization.submodule_eq] at hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_rescale]
    have hmul : (fun i ↦ p.rep i • (c • q.rep) i) = c • (p.rep * q.rep) := by
      ext i; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
    rw [hmul]
    have hcone : c • (p.rep * q.rep) ∈ affineCone Z := by
      by_cases hdef : HadamardDefined p q
      · have hq' := hq hdef
        rw [hadamardPt_def] at hq'
        exact smul_mem_affineCone c ((mem_affineCone_iff_mk_mem hdef).mpr hq')
      · rw [hadamardDefined_def, not_ne_iff] at hdef
        rw [hdef, smul_zero]; exact zero_mem_affineCone Z
    rw [← hZcone, MvPolynomial.mem_zeroLocus_iff] at hcone
    exact hcone f hf

/-- If `V` and `W` are projective Zariski-preirreducible, then `V ⋆ W` is projective
Zariski-preirreducible. -/
theorem isPreirreducible_projZariski_hadamardProd {V W : Set (ℙ K (ι → K))}
    (hV : @IsPreirreducible (ℙ K (ι → K)) (projZariskiTopology K ι) V)
    (hW : @IsPreirreducible (ℙ K (ι → K)) (projZariskiTopology K ι) W) :
    @IsPreirreducible (ℙ K (ι → K)) (projZariskiTopology K ι) (hadamardProd V W) := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro Z₁ Z₂ hZ₁ hZ₂ hsub
  let F (Z : Set (ℙ K (ι → K))) (p : ℙ K (ι → K)) : Set (ℙ K (ι → K)) :=
    zeroLocus fun f : MvPolynomial.vanishingIdeal K (affineCone Z) ↦
      MvPolynomial.rescale p.rep f.1
  have hW_split (p : ℙ K (ι → K)) (hp : p ∈ V) : W ⊆ F Z₁ p ∨ W ⊆ F Z₂ p := by
    refine (isPreirreducible_iff_isClosed_union_isClosed.mp hW) (F Z₁ p) (F Z₂ p)
      (isClosed_projZariski_zeroLocus _) (isClosed_projZariski_zeroLocus _) fun q hq ↦ ?_
    by_cases hdef : HadamardDefined p q
    · rcases hsub (hadamardPt_mem_hadamardProd hp hq hdef) with h1 | h2
      · exact Or.inl ((zeroLocus_rescale_mem_iff hZ₁ p q).mpr fun _ ↦ h1)
      · exact Or.inr ((zeroLocus_rescale_mem_iff hZ₂ p q).mpr fun _ ↦ h2)
    · exact Or.inl ((zeroLocus_rescale_mem_iff hZ₁ p q).mpr fun h' ↦ (hdef h').elim)
  let E (Z : Set (ℙ K (ι → K))) : Set (ℙ K (ι → K)) := ⋂ q ∈ W, F Z q
  have hE_closed (Z : Set (ℙ K (ι → K))) : IsClosed (E Z) :=
    isClosed_biInter fun q _ ↦ isClosed_projZariski_zeroLocus _
  have hV_split : V ⊆ E Z₁ ∨ V ⊆ E Z₂ := by
    refine (isPreirreducible_iff_isClosed_union_isClosed.mp hV) (E Z₁) (E Z₂)
      (hE_closed Z₁) (hE_closed Z₂) fun p hp ↦ ?_
    rcases hW_split p hp with hW1 | hW2
    · refine Or.inl (Set.mem_iInter₂.mpr fun q hq ↦ (zeroLocus_rescale_mem_iff hZ₁ q p).mpr ?_)
      intro hdef; rw [hadamardPt_comm]
      exact (zeroLocus_rescale_mem_iff hZ₁ p q).mp (hW1 hq) hdef.symm
    · refine Or.inr (Set.mem_iInter₂.mpr fun q hq ↦ (zeroLocus_rescale_mem_iff hZ₂ q p).mpr ?_)
      intro hdef; rw [hadamardPt_comm]
      exact (zeroLocus_rescale_mem_iff hZ₂ p q).mp (hW2 hq) hdef.symm
  have hcl (Z : Set (ℙ K (ι → K))) (hZc : IsClosed Z) (hE : V ⊆ E Z) : hadamardProd V W ⊆ Z := by
    rw [hadamardProd_def, ← closure_projZariski_eq_projZariskiClosure]
    refine closure_minimal ?_ hZc
    rintro _ ⟨p, hp, q, hq, hdef, rfl⟩; rw [hadamardPt_comm]
    exact (zeroLocus_rescale_mem_iff hZc q p).mp (Set.mem_iInter₂.mp (hE hp) q hq) hdef.symm
  exact hV_split.elim (fun h1 ↦ Or.inl (hcl Z₁ hZ₁ h1)) (fun h2 ↦ Or.inr (hcl Z₂ hZ₂ h2))

/-- If `V` and `W` are projective Zariski-irreducible and `V ⋆ W` is nonempty, then `V ⋆ W` is
projective Zariski-irreducible. -/
theorem isIrreducible_projZariski_hadamardProd {V W : Set (ℙ K (ι → K))}
    (hV : @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) V)
    (hW : @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) W)
    (hVW : (hadamardProd V W).Nonempty) :
    @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) (hadamardProd V W) := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  exact ⟨hVW, isPreirreducible_projZariski_hadamardProd hV.isPreirreducible hW.isPreirreducible⟩

/-- Preirreducibility passes to all Hadamard powers `V^{⋆ r}`. -/
theorem isPreirreducible_projZariski_hadamardPow [Nonempty ι] {V : Set (ℙ K (ι → K))}
    (hV : @IsPreirreducible (ℙ K (ι → K)) (projZariskiTopology K ι) V) (r : ℕ) :
    @IsPreirreducible (ℙ K (ι → K)) (projZariskiTopology K ι) (hadamardPow V r) := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  induction r with
  | zero => exact isPreirreducible_singleton
  | succ r ih => exact isPreirreducible_projZariski_hadamardProd hV ih

/-- Every Hadamard power `V^{⋆ r}` of a projective Zariski-irreducible set is irreducible. -/
theorem isIrreducible_projZariski_hadamardPow [Nonempty ι] {V : Set (ℙ K (ι → K))}
    (hV : @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) V) (r : ℕ) :
    @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) (hadamardPow V r) := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  exact ⟨hadamardPow_nonempty hV.nonempty r,
    isPreirreducible_projZariski_hadamardPow hV.isPreirreducible r⟩

/-! ### Dimension bounds and non-empty disjoint witness -/

private lemma homogeneousComponent_mem_vanishingIdeal_slice [Infinite K]
    (V : Set (ℙ K (ι → K))) (i : ι) {f : MvPolynomial ι K}
    (hf : f ∈ MvPolynomial.vanishingIdeal K {v : ι → K | v ∈ affineCone V ∧ v i ≠ 0}) (m : ℕ) :
    MvPolynomial.homogeneousComponent m f ∈
      MvPolynomial.vanishingIdeal K {v : ι → K | v ∈ affineCone V ∧ v i = 1} := by
  classical
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro u hu
  rw [MvPolynomial.aeval_eq_eval]
  let P : Polynomial K := ∑ k ∈ Finset.range (f.totalDegree + 1),
    Polynomial.monomial k (MvPolynomial.eval u (MvPolynomial.homogeneousComponent k f))
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
    (Set.finite_singleton (0 : K)).infinite_compl.mono fun t ht ↦ by
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot]
      have hPe : P.eval t = MvPolynomial.eval (t • u) f := by
        conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
        rw [map_sum, show P.eval t = Polynomial.evalRingHom t P from rfl, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
          (MvPolynomial.homogeneousComponent_isHomogeneous k f).eval_smul, mul_comm]
      rw [hPe]
      exact MvPolynomial.mem_vanishingIdeal_iff.mp hf (t • u)
        ⟨smul_mem_affineCone t hu.1, by simp [hu.2, Set.mem_compl_singleton_iff.mp ht]⟩
  by_cases hm : m ≤ f.totalDegree
  · have hcoeff : P.coeff m = MvPolynomial.eval u (MvPolynomial.homogeneousComponent m f) := by
      rw [show P.coeff m = Polynomial.lcoeff K m P from rfl, map_sum, Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
  · rw [MvPolynomial.homogeneousComponent_eq_zero m f (Nat.lt_of_not_ge hm), map_zero]

private lemma exists_ltSeries_polynomial_of_le_ringKrullDim {B : Type*}
    [CommRing B] [Nontrivial B] {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ ringKrullDim B) :
    ∃ Q : LTSeries (PrimeSpectrum (Polynomial B)),
      d + 1 ≤ Q.length ∧ ∀ j, Polynomial.X ∉ (Q j).asIdeal := by
  obtain ⟨l, hl⟩ : ∃ l : LTSeries (PrimeSpectrum B), d ≤ l.length := by
    by_contra hlt; push Not at hlt
    cases hd0 : d with
    | zero =>
      obtain ⟨m, hm⟩ := Ideal.exists_maximal B
      exact absurd (by simp [hd0] :
        d ≤ (⟨0, fun _ ↦ ⟨m, hm.isPrime⟩, Fin.elim0⟩ : LTSeries (PrimeSpectrum B)).length)
        (not_le_of_gt (hlt _))
    | succ d' =>
      have hsup : ringKrullDim B ≤ (d' : WithBot ℕ∞) := iSup_le fun l ↦ by
        exact_mod_cast Nat.le_of_lt_succ (hd0 ▸ hlt l)
      exact absurd (hd.trans hsup) (by rw [hd0]; norm_cast; omega)
  let Qraw (j : Fin (l.length + 1)) : PrimeSpectrum (Polynomial B) :=
    ⟨RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (l j).asIdeal)), by
      have : (l j).asIdeal.IsPrime := (l j).isPrime; exact RingHom.ker_isPrime _⟩
  let Qtop : PrimeSpectrum (Polynomial B) :=
    ⟨RingHom.ker ((Ideal.Quotient.mk (l (Fin.last l.length)).asIdeal).comp
      (Polynomial.evalRingHom (1 : B))), by
      have : (l (Fin.last l.length)).asIdeal.IsPrime := (l (Fin.last l.length)).isPrime
      exact RingHom.ker_isPrime _⟩
  let Q : Fin (l.length + 2) → PrimeSpectrum (Polynomial B) := Fin.lastCases Qtop Qraw
  have hQ_step (a : Fin (l.length + 1)) : Q a.castSucc < Q a.succ := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) a
    · have heq1 : Q (Fin.last l.length).castSucc = Qraw (Fin.last l.length) := by simp [Q]
      have heq2 : Q (Fin.last l.length).succ = Qtop := by simp [Q]
      rw [heq1, heq2]
      refine lt_of_le_of_ne (fun f hf ↦ ?_) (fun heq ↦ ?_)
      · rw [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
          Polynomial.coe_evalRingHom, Ideal.Quotient.eq_zero_iff_mem]
        rw [RingHom.mem_ker, Polynomial.coe_mapRingHom] at hf
        rw [Polynomial.eval_eq_sum_range]
        exact (l (Fin.last l.length)).asIdeal.sum_mem fun k _ ↦ by
          have hk := congrArg (fun p : Polynomial (B ⧸ (l (Fin.last l.length)).asIdeal) ↦
            p.coeff k) hf
          simpa [Ideal.Quotient.eq_zero_iff_mem] using hk
      · have hmem : Polynomial.X - 1 ∈ Qtop.asIdeal := by simp [Qtop]
        rw [← heq, RingHom.mem_ker, Polynomial.coe_mapRingHom] at hmem
        have hc := congrArg (fun p : Polynomial (B ⧸ (l (Fin.last l.length)).asIdeal) ↦
          p.coeff 1) hmem
        rw [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_X_one,
          Polynomial.coeff_one, ite_eq_right (by decide), sub_zero, map_one,
          Polynomial.coeff_zero] at hc
        exact one_ne_zero hc
    · have heq1 : Q j.castSucc.castSucc = Qraw j.castSucc := by simp [Q]
      have hidx : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      have heq2 : Q j.castSucc.succ = Qraw j.succ := by
        dsimp only [Q]; rw [hidx, Fin.lastCases_castSucc]
      rw [heq1, heq2]
      have hlt : l j.castSucc < l j.succ := l.step j
      refine lt_of_le_of_ne (fun f hf ↦ ?_) (fun heq ↦ ?_)
      · rw [RingHom.mem_ker, Polynomial.coe_mapRingHom] at hf ⊢
        ext k
        have hk := congrArg (fun p : Polynomial (B ⧸ (l j.castSucc).asIdeal) ↦ p.coeff k) hf
        rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at hk
        rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact hlt.le hk
      · obtain ⟨b, hb1, hb0⟩ := Set.exists_of_ssubset hlt
        have hmem : Polynomial.C b ∈ (Qraw j.succ).asIdeal := by
          rw [RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_C,
            Ideal.Quotient.eq_zero_iff_mem.mpr hb1, map_zero]
        rw [← heq, RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_C] at hmem
        have hc := congrArg (fun p : Polynomial (B ⧸ (l j.castSucc).asIdeal) ↦ p.coeff 0) hmem
        simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero,
          Ideal.Quotient.eq_zero_iff_mem] at hc
        exact hb0 hc
  let Qser : LTSeries (PrimeSpectrum (Polynomial B)) := ⟨l.length + 1, Q, hQ_step⟩
  refine ⟨Qser, Nat.add_le_add_right hl 1, fun j ↦ ?_⟩
  have hle : Q j ≤ Qtop := by simpa [Qser, Q] using Qser.monotone (Fin.le_last j)
  intro hmem; have htop := hle hmem
  simp only [Qtop, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one] at htop
  have : (l (Fin.last l.length)).asIdeal.IsPrime := (l (Fin.last l.length)).isPrime
  exact one_ne_zero htop

private lemma aeval_C_mul_X_monomial_and_coeff (I : Ideal (MvPolynomial ι K)) :
    let Φ : MvPolynomial ι K →ₐ[K] Polynomial (MvPolynomial ι K ⧸ I) :=
      MvPolynomial.aeval fun k ↦
        Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X k)) * Polynomial.X
    (∀ (s : ι →₀ ℕ) (c : K), Φ (MvPolynomial.monomial s c) =
      Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.monomial s c)) * Polynomial.X ^ s.degree) ∧
    (∀ (f : MvPolynomial ι K) (m : ℕ),
      (Φ f).coeff m = Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent m f)) := by
  classical
  intro Φ
  have hΦ_mon (s : ι →₀ ℕ) (c : K) :
      Φ (MvPolynomial.monomial s c) =
        Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.monomial s c)) *
          Polynomial.X ^ s.degree := by
    have hC_eq : Φ (MvPolynomial.C c) = Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.C c)) := by
      rw [MvPolynomial.algHom_C,
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K ⧸ I)
          (Polynomial (MvPolynomial ι K ⧸ I))]; rfl
    have hpow_eq : Φ (s.prod fun k e ↦ MvPolynomial.X k ^ e) =
        Polynomial.C (Ideal.Quotient.mk I (s.prod fun k e ↦ MvPolynomial.X k ^ e)) *
          Polynomial.X ^ s.degree := by
      rw [Finsupp.prod, Finsupp.degree_apply]
      have hfin : ∀ t : Finset ι,
          Φ (∏ k ∈ t, MvPolynomial.X k ^ s k) =
            Polynomial.C (Ideal.Quotient.mk I (∏ k ∈ t, MvPolynomial.X k ^ s k)) *
              Polynomial.X ^ (∑ k ∈ t, s k) := by
        intro t; induction t using Finset.induction_on with
        | empty => simp
        | insert a u hau ih =>
          rw [Finset.prod_insert hau, Finset.sum_insert hau, map_mul, map_pow, ih]
          have hXa : Φ (MvPolynomial.X a) ^ s a =
              Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X a ^ s a)) *
                Polynomial.X ^ s a := by
            rw [show Φ (MvPolynomial.X a) =
              Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X a)) * Polynomial.X from
              MvPolynomial.aeval_X _ a, (Polynomial.commute_X _).symm.mul_pow (s a),
              ← Polynomial.C_pow, ← map_pow]
          rw [hXa, mul_assoc, ← mul_assoc (Polynomial.X ^ s a),
            ((Polynomial.commute_X _).pow_left (s a)).eq, mul_assoc, ← pow_add, ← mul_assoc,
            ← Polynomial.C_mul, ← map_mul]
      exact hfin s.support
    rw [MvPolynomial.monomial_eq, map_mul, hC_eq, hpow_eq, ← mul_assoc, ← map_mul, ← map_mul]
  refine ⟨hΦ_mon, fun f m ↦ ?_⟩
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [hΦ_mon, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hms
    · rw [hms, MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.isHomogeneous_monomial c rfl), ite_eq_left rfl]
    · have h0 : MvPolynomial.homogeneousComponent m (MvPolynomial.monomial s c) = 0 := by
        ext d; rw [MvPolynomial.coeff_homogeneousComponent]
        change (if d.degree = m then (MvPolynomial.monomial s c).coeff d else 0) = 0
        split_ifs with hd
        · rw [MvPolynomial.coeff_monomial]
          exact ite_eq_right fun hds ↦ hms (hd.symm.trans (congrArg Finsupp.degree hds.symm))
        · rfl
      rw [h0, map_zero]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]

private lemma affineDim_slice_add_one_le [Infinite K] [Finite ι] (V : Set (ℙ K (ι → K)))
    (i : ι) (hS : ({v : ι → K | v ∈ affineCone V ∧ v i = 1}).Nonempty) :
    MvPolynomial.affineDim {v : ι → K | v ∈ affineCone V ∧ v i = 1} + 1 ≤
      affineConeDim K V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let Si : Set (ι → K) := {v : ι → K | v ∈ affineCone V ∧ v i = 1}
  let Vi : Set (ι → K) := {v : ι → K | v ∈ affineCone V ∧ v i ≠ 0}
  obtain ⟨u₀, hu₀⟩ := hS
  have hVi_ne : Vi.Nonempty := ⟨u₀, hu₀.1, by simp [hu₀.2]⟩
  let I := MvPolynomial.vanishingIdeal K Si
  let J := MvPolynomial.vanishingIdeal K Vi
  let B := MvPolynomial ι K ⧸ I
  let D := MvPolynomial ι K ⧸ J
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ by
    simpa using MvPolynomial.mem_vanishingIdeal_iff.mp
      (h.symm ▸ Submodule.mem_top : (1 : _) ∈ I) u₀ hu₀
  let Φ : MvPolynomial ι K →ₐ[K] Polynomial B :=
    MvPolynomial.aeval fun k ↦ Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X k)) * Polynomial.X
  obtain ⟨hΦ_mon, hΦ_coeff⟩ := aeval_C_mul_X_monomial_and_coeff I
  have hker : J ≤ RingHom.ker Φ.toRingHom := fun f hf ↦ by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ext m
    rw [Polynomial.coeff_zero, hΦ_coeff, Ideal.Quotient.eq_zero_iff_mem]
    exact homogeneousComponent_mem_vanishingIdeal_slice V i hf m
  let φ : D →ₐ[K] Polynomial B := Ideal.Quotient.liftₐ J Φ hker
  have hXi_eq : Ideal.Quotient.mk I (MvPolynomial.X i) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      MvPolynomial.mem_vanishingIdeal_iff]; intro u hu; simp [hu.2]
  have hφ_Xi : φ (Ideal.Quotient.mk J (MvPolynomial.X i)) = Polynomial.X := by
    change Φ (MvPolynomial.X i) = Polynomial.X; simp [Φ, hXi_eq]
  have hrange : ∀ g : Polynomial B, ∃ N : ℕ, Polynomial.X ^ N * g ∈ Set.range φ := by
    have hC (b : B) : ∃ N : ℕ, Polynomial.X ^ N * Polynomial.C b ∈ Set.range φ := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨p.totalDegree, ?_⟩
      have hsum : Polynomial.C (Ideal.Quotient.mk I p) = ∑ s ∈ p.support,
          Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.monomial s (p.coeff s))) := by
        conv_lhs => rw [p.as_sum, map_sum, map_sum]
      rw [hsum, Finset.mul_sum]
      refine Submodule.sum_mem (φ.range.toSubmodule) fun s hs ↦ ?_
      have hle : s.degree ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
      have hmon : φ (Ideal.Quotient.mk J (MvPolynomial.monomial s (p.coeff s))) =
          Polynomial.X ^ s.degree *
            Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.monomial s (p.coeff s))) :=
        (hΦ_mon s (p.coeff s)).trans ((Polynomial.commute_X _).symm.pow_right s.degree).eq
      refine ⟨Ideal.Quotient.mk J (MvPolynomial.X i) ^ (p.totalDegree - s.degree) *
          Ideal.Quotient.mk J (MvPolynomial.monomial s (p.coeff s)), ?_⟩
      rw [map_mul]
      change φ (Ideal.Quotient.mk J (MvPolynomial.X i) ^ (p.totalDegree - s.degree)) *
          φ (Ideal.Quotient.mk J (MvPolynomial.monomial s (p.coeff s))) = _
      rw [map_pow, hφ_Xi, hmon, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    intro g
    choose N hN using fun m : ℕ ↦ hC (g.coeff m)
    let M : ℕ := g.support.sup N
    refine ⟨M, ?_⟩
    rw [show Polynomial.X ^ M * g = Polynomial.X ^ M *
      ∑ m ∈ g.support, Polynomial.C (g.coeff m) * Polynomial.X ^ m from
      congrArg (Polynomial.X ^ M * ·) g.as_sum_support_C_mul_X_pow, Finset.mul_sum]
    refine Submodule.sum_mem (φ.range.toSubmodule) fun m hm ↦ ?_
    obtain ⟨d₁, hd₁⟩ := hN m
    have hle : N m ≤ M := Finset.le_sup hm
    refine ⟨d₁ * Ideal.Quotient.mk J (MvPolynomial.X i) ^ (M - N m + m), ?_⟩
    rw [map_mul]
    change φ d₁ * φ (Ideal.Quotient.mk J (MvPolynomial.X i) ^ (M - N m + m)) = _
    rw [map_pow, hφ_Xi, hd₁]
    calc Polynomial.X ^ N m * Polynomial.C (g.coeff m) * Polynomial.X ^ (M - N m + m)
        = Polynomial.X ^ N m * (Polynomial.C (g.coeff m) * Polynomial.X ^ (M - N m)) *
            Polynomial.X ^ m := by rw [pow_add]; simp only [mul_assoc]
      _ = Polynomial.X ^ N m * Polynomial.X ^ (M - N m) *
            (Polynomial.C (g.coeff m) * Polynomial.X ^ m) := by
          rw [((Polynomial.commute_X (Polynomial.C (g.coeff m))).symm.pow_right (M - N m)).eq]
          simp only [mul_assoc]
      _ = Polynomial.X ^ M * (Polynomial.C (g.coeff m) * Polynomial.X ^ m) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
  let d := MvPolynomial.affineDim Si
  obtain ⟨Qser, hQ_len, hX_notMem⟩ := exists_ltSeries_polynomial_of_le_ringKrullDim (B := B)
    (d := d) (MvPolynomial.ringKrullDim_quotient_vanishingIdeal_eq_affineDim ⟨u₀, hu₀⟩).symm.le
  let l' : LTSeries (PrimeSpectrum D) :=
    ⟨Qser.length, fun j ↦ ⟨(Qser j).asIdeal.comap φ.toRingHom, inferInstance⟩, fun j ↦ by
      have hlt : Qser j.castSucc < Qser j.succ := Qser.step j
      refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) (fun heq ↦ ?_)
      obtain ⟨g, hg2, hg1⟩ := Set.exists_of_ssubset hlt
      obtain ⟨N, d₀, hd₀⟩ := hrange g
      have hd_mem2 : φ d₀ ∈ (Qser j.succ).asIdeal := by
        rw [hd₀]; exact (Qser j.succ).asIdeal.mul_mem_left _ hg2
      have hd_mem1 : φ d₀ ∈ (Qser j.castSucc).asIdeal := (Ideal.ext_iff.mp heq d₀).mpr hd_mem2
      rw [hd₀] at hd_mem1
      rcases (Qser j.castSucc).isPrime.mem_or_mem hd_mem1 with hXN | hg
      · exact hX_notMem j.castSucc ((Qser j.castSucc).isPrime.mem_of_pow_mem N hXN)
      · exact hg1 hg⟩
  have hdimD : (d + 1 : WithBot ℕ∞) ≤ ringKrullDim D :=
    (show (d + 1 : WithBot ℕ∞) ≤ (l'.length : WithBot ℕ∞) by exact_mod_cast hQ_len).trans
      (Order.LTSeries.length_le_krullDim l')
  rw [MvPolynomial.ringKrullDim_quotient_vanishingIdeal_eq_affineDim hVi_ne] at hdimD
  have hle_V : MvPolynomial.affineDim Vi ≤ affineConeDim K V := by
    have hmon := MvPolynomial.affineDim_mono (K := K) (S := Vi) (T := affineCone V) fun _ h ↦ h.1
    simpa only [MvPolynomial.affineDim_def, affineConeDim_def] using hmon
  exact (show d + 1 ≤ MvPolynomial.affineDim Vi by exact_mod_cast hdimD).trans hle_V

/-- **Dimension bound for the Hadamard product**: over an infinite field `K` and finitely many
coordinates, `dim (V ⋆ W) ≤ dim V + dim W`. -/
theorem projDim_hadamardProd_le [Infinite K] [Finite ι] (V W : Set (ℙ K (ι → K))) :
    projDim K (hadamardProd V W) ≤ projDim K V + projDim K W := by
  classical
  by_cases hne : (hadamardProd V W).Nonempty
  · have hV : V.Nonempty := by
      by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0
      rw [h0, hadamardProd_empty_left] at hne; exact hne.ne_empty rfl
    have hW : W.Nonempty := by
      by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0
      rw [h0, hadamardProd_empty_right] at hne; exact hne.ne_empty rfl
    have : Fintype ι := Fintype.ofFinite ι
    let S (i : ι) : Set (ι → K) := {v : ι → K | v ∈ affineCone V ∧ v i = 1}
    have hcov : Set.image2 (· * ·) (affineCone V) (affineCone W) ⊆
        {0} ∪ ⋃ i : ι, Set.image2 (· * ·) (S i) (affineCone W) := by
      rintro _ ⟨v, hv, w, hw, rfl⟩
      by_cases hvw : v * w = 0
      · exact Or.inl hvw
      · have hv0 : v ≠ 0 := fun h0 ↦ hvw (by simp [h0])
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
        have hi' : v i ≠ 0 := hi
        refine Or.inr (Set.mem_iUnion.mpr ⟨i, (v i)⁻¹ • v,
          ⟨smul_mem_affineCone _ hv, by simp [hi']⟩, v i • w, smul_mem_affineCone _ hw, ?_⟩)
        ext k; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        calc (v i)⁻¹ * v k * (v i * w k) = (v i)⁻¹ * v i * (v k * w k) := by ring
          _ = v k * w k := by rw [inv_mul_cancel₀ hi', one_mul]
    have hterm (i : ι) :
        MvPolynomial.affineDim (Set.image2 (· * ·) (S i) (affineCone W)) ≤
          projDim K V + affineConeDim K W := by
      let P : ι → MvPolynomial (ι ⊕ ι) K :=
        fun k ↦ MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k)
      let Pr : Set (ι ⊕ ι → K) := {z | (z ∘ Sum.inl) ∈ S i ∧ (z ∘ Sum.inr) ∈ affineCone W}
      have himg : (fun z k ↦ MvPolynomial.eval z (P k)) '' Pr =
          Set.image2 (· * ·) (S i) (affineCone W) := by
        ext y; constructor
        · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
          exact ⟨z ∘ Sum.inl, hz1, z ∘ Sum.inr, hz2, by ext k; simp [P]⟩
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact ⟨Sum.elim a b, ⟨by simpa [Pr, Function.comp_def] using ha,
            by simpa [Pr, Function.comp_def] using hb⟩, by ext k; simp [P]⟩
      rw [← himg]
      have h1 := (MvPolynomial.affineDim_image_poly_le P Pr).trans
        (MvPolynomial.affineDim_prod_le _ _)
      have hS_le : MvPolynomial.affineDim (S i) ≤ projDim K V := by
        by_cases hSi : (S i).Nonempty
        · have hle := affineDim_slice_add_one_le V i hSi
          have hadd := projDim_add_one_eq_affineConeDim hV
          change MvPolynomial.affineDim (S i) + 1 ≤ affineConeDim K V at hle
          omega
        · rw [Set.not_nonempty_iff_eq_empty.mp hSi, MvPolynomial.affineDim_empty]
          exact Nat.zero_le _
      have hW_eq : MvPolynomial.affineDim (affineCone W) = affineConeDim K W := by
        rw [MvPolynomial.affineDim_def, affineConeDim_def]
      omega
    have hsup : ∀ s : Finset ι,
        MvPolynomial.affineDim (⋃ i ∈ s, Set.image2 (· * ·) (S i) (affineCone W)) ≤
          projDim K V + affineConeDim K W := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t _ ih =>
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, MvPolynomial.affineDim_union]
        exact max_le (hterm a) ih
    have huniv : (⋃ i : ι, Set.image2 (· * ·) (S i) (affineCone W)) =
        ⋃ i ∈ (Finset.univ : Finset ι), Set.image2 (· * ·) (S i) (affineCone W) := by simp
    have hdim_cone : affineConeDim K (hadamardProd V W) ≤ projDim K V + affineConeDim K W := by
      have heq : affineConeDim K (hadamardProd V W) =
          MvPolynomial.affineDim (Set.image2 (· * ·) (affineCone V) (affineCone W)) := by
        rw [affineConeDim_def, affineCone_hadamardProd, ← MvPolynomial.affineDim_def,
          MvPolynomial.affineDim_zariskiClosure]
      rw [heq]
      refine (MvPolynomial.affineDim_mono hcov).trans ?_
      rw [MvPolynomial.affineDim_union, MvPolynomial.affineDim_singleton, huniv]
      exact max_le (Nat.zero_le _) (hsup Finset.univ)
    rw [← projDim_add_one_eq_affineConeDim hW] at hdim_cone
    rw [projDim_def]
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, projDim_empty]; exact Nat.zero_le _

/-- **Dimension bound for Hadamard powers**: over an infinite field `K` and finitely many
coordinates, `dim (V^{⋆ r}) ≤ r * dim V`. -/
theorem projDim_hadamardPow_le [Infinite K] [Finite ι] [Nonempty ι]
    (V : Set (ℙ K (ι → K))) (r : ℕ) :
    projDim K (hadamardPow V r) ≤ r * projDim K V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  induction r with
  | zero =>
    rw [hadamardPow_zero, zero_mul, projDim_def]
    have hcone : affineCone ({(hadamardOne : ℙ K (ι → K))} : Set (ℙ K (ι → K))) =
        (Submodule.span K {(hadamardOne : ℙ K (ι → K)).rep} : Set (ι → K)) := by
      ext v; by_cases hv : v = 0
      · simp [hv]
      · rw [mem_affineCone_iff_mk_mem hv, Set.mem_singleton_iff,
          ← (hadamardOne : ℙ K (ι → K)).mk_rep, mk_eq_mk_iff_mem_span hv
            (hadamardOne : ℙ K (ι → K)).rep_ne_zero]
        simp
    have heq : affineConeDim K ({(hadamardOne : ℙ K (ι → K))} : Set (ℙ K (ι → K))) =
        MvPolynomial.affineDim
          (affineCone ({(hadamardOne : ℙ K (ι → K))} : Set (ℙ K (ι → K)))) := by
      rw [affineConeDim_def, MvPolynomial.affineDim_def]
    rw [heq, hcone, MvPolynomial.affineDim_submodule,
      finrank_span_singleton (hadamardOne : ℙ K (ι → K)).rep_ne_zero]
    simp
  | succ r ih =>
    rw [hadamardPow_succ, Nat.succ_mul, add_comm]
    exact (projDim_hadamardProd_le V (hadamardPow V r)).trans (Nat.add_le_add_left ih _)

end HadamardPowers

/-- For `1 ≤ n`, there exist nonempty Zariski-closed varieties `V, W ⊆ ℙ K (Fin (n + 1) → K)`
whose Hadamard product `V ⋆ W` is empty. -/
theorem exists_nonempty_hadamardProd_eq_empty (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    ∃ V W : Set (ℙ K (Fin (n + 1) → K)),
      @IsClosed (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) V ∧
      @IsClosed (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) W ∧
      V.Nonempty ∧ W.Nonempty ∧ hadamardProd V W = ∅ := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let p0 : ℙ K (Fin (n + 1) → K) := mk K (Pi.single i0 1) (by simp)
  let p1 : ℙ K (Fin (n + 1) → K) := mk K (Pi.single i1 1) (by simp)
  refine ⟨{p0}, {p1}, isClosed_projZariski_singleton p0, isClosed_projZariski_singleton p1,
    Set.singleton_nonempty p0, Set.singleton_nonempty p1, ?_⟩
  have hlocus : {r | ∃ p ∈ ({p0} : Set (ℙ K (Fin (n + 1) → K))),
      ∃ q ∈ ({p1} : Set (ℙ K (Fin (n + 1) → K))),
      ∃ h : HadamardDefined p q, r = hadamardPt p q h} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro r ⟨p, hp, q, hq, hdef, _⟩
    rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq
    rw [mk_hadamardDefined_mk_iff] at hdef
    apply hdef; ext j
    by_cases hj : j = i0
    · subst hj; simp [Pi.single_eq_of_ne hne]
    · simp [Pi.single_eq_of_ne hj]
  rw [hadamardProd_def, hlocus, projZariskiClosure_empty]

end Papers.arxiv_2109_09548

