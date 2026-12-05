module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristiano Bocci and Enrico Carlini, "Hadamard products of hypersurfaces", arXiv:2109.09548 (v2),
https://arxiv.org/abs/2109.09548 (DOI: 10.1016/j.jpaa.2022.107078). Original paper copyright (c)
2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_09548.Preliminaries

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.UFD

/-!
# Hadamard Products of Hypersurfaces

This module formalizes iterated Hadamard products of projective varieties, Hadamard products
involving coordinate hyperplanes, binomial projective hypersurfaces and their coordinate-stratum
slices, and the characterization of pairs of irreducible projective hypersurfaces outside the
coordinate hyperplane union whose Hadamard product remains a projective hypersurface.

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09548`:

* **Iterated Hadamard products and coordinate hyperplanes**: `hadamardProdFamily`,
  `hadamardProdFamily_zero`, `hadamardProdFamily_succ`,
  `isClosed_projZariski_hadamardProdFamily`, `hadamardProd_coordHyperplane`,
  `hadamardProdFamily_coordHyperplane`, `hadamardProdFamily_coordHyperplane_eq_zeroLocus`,
  `hadamardProd_coordHyperplane_of_not_subset`,
  `hadamardProd_coordHyperplane_of_isIrreducibleHypersurface`,
  `counterexample_casibuffi_reducible_hypersurface_complex`.
* **Binomial hypersurfaces and coordinate-stratum intersections**: `IsBinomialHypersurface`,
  `isBinomialHypersurface_def`, `isBinomialHypersurface_iff`,
  `IsBinomialHypersurface.isIrreducibleHypersurface`,
  `IsBinomialHypersurface.not_subset_coordHyperplaneUnion`,
  `IsBinomialHypersurface.exists_monic_eq`, `coprime_of_irreducible_monomial_sub_monomial`,
  `IsBinomialHypersurface.exists_coprime_eq`,
  `disjoint_binomial_hypersurfaceLocus_coordStratum_diff`,
  `biInter_coordHyperplane_subset_binomial_hypersurfaceLocus`,
  `biInter_coordHyperplane_subset_coordStratum_sub_two`,
  `ptHadamardProd_subset_biInter_coordHyperplane`, `ptHadamardProd_binomial_subset_self`,
  `ptHadamardProd_binomial_eq_of_zero_coords_eq`,
  `ptHadamardProd_binomial_ssubset_of_ssubset_zero_coords`,
  `ptHadamardProd_binomial_eq_iff_of_mem`.
* **Necessary and sufficient conditions for hypersurface Hadamard products**:
  `ptHadamardProd_hypersurfaceLocus_eq`, `hadamardProd_binomial_hypersurfaceLocus`,
  `isBinomialHypersurface_hadamardProd`, `hadamardPow_binomial_hypersurfaceLocus`,
  `hadamardProd_binomial_hyperplane`,
  `exists_binomial_of_isProjectiveHypersurface_hadamardProd`,
  `isBinomialHypersurface_of_isProjectiveHypersurface_hadamardProd`,
  `exists_binomial_of_isProjectiveHypersurface_hadamardProd_coordStratum`.

## Source correspondence

Corresponds to `main.tex`, Section `\label{prodhyper}`
(lines 298–458):
* Lemma 4.1 (`\label{casibuffi}`, lines 306–320): `hadamardProdFamily`,
  `hadamardProd_coordHyperplane`, `hadamardProdFamily_coordHyperplane`,
  `hadamardProdFamily_coordHyperplane_eq_zeroLocus`,
  `hadamardProd_coordHyperplane_of_not_subset`,
  `hadamardProd_coordHyperplane_of_isIrreducibleHypersurface`,
  `counterexample_casibuffi_reducible_hypersurface_complex`.
* Definition 4.2 (lines 324–329): `IsBinomialHypersurface`,
  `IsBinomialHypersurface.exists_monic_eq`,
  `IsBinomialHypersurface.not_subset_coordHyperplaneUnion`.
* Remark 4.3 (lines 331–333): `coprime_of_irreducible_monomial_sub_monomial`,
  `IsBinomialHypersurface.exists_coprime_eq`.
* Remark 4.4 (`\label{puntidelta}`, lines 337–356):
  `disjoint_binomial_hypersurfaceLocus_coordStratum_diff`,
  `biInter_coordHyperplane_subset_binomial_hypersurfaceLocus`,
  `biInter_coordHyperplane_subset_coordStratum_sub_two`,
  `ptHadamardProd_subset_biInter_coordHyperplane`,
  `ptHadamardProd_binomial_subset_self`,
  `ptHadamardProd_binomial_eq_of_zero_coords_eq`,
  `ptHadamardProd_binomial_ssubset_of_ssubset_zero_coords`,
  `ptHadamardProd_binomial_eq_iff_of_mem`.
* Proposition 4.5 (`\label{2bin}`, lines 359–383): `hadamardProd_binomial_hypersurfaceLocus`,
  `isBinomialHypersurface_hadamardProd`, `hadamardPow_binomial_hypersurfaceLocus`.
* Remark 4.6 (lines 386–393): `hadamardProd_binomial_hyperplane`.
* Proposition 4.7 (`\label{getbin}`, lines 398–457):
  `exists_binomial_of_isProjectiveHypersurface_hadamardProd`,
  `isBinomialHypersurface_of_isProjectiveHypersurface_hadamardProd`,
  `exists_binomial_of_isProjectiveHypersurface_hadamardProd_coordStratum`.

## Formalization notes

* **Statement discrepancy in Lemma 4.1(ii) (`\label{casibuffi}`, line 309)**: The prose states
  `$H_i \star C = H_i$ for any hypersurface $C$ different from a coordinate hyperplane`, without
  requiring `$C$` to be irreducible or not contained in `$\Delta_{n - 1} = \bigcup_j H_j$`. Its
  proof uses `since $C$ is not contained in a coordinate hyperplane` to conclude the existence of a
  point `$Q \in C$` outside `$\bigcup_j H_j$`, which holds when `$C$` is irreducible (formalized in
  `hadamardProd_coordHyperplane_of_isIrreducibleHypersurface`) or when
  `$C \not\subseteq \bigcup_j H_j$` (`hadamardProd_coordHyperplane_of_not_subset`), but fails for
  reducible coordinate-hyperplane unions: on `$\mathbb{P}^2$`, the reducible quadric
  `$C = Z(x_1 x_2)$` satisfies `$C \neq H_j$` and `$C \not\subseteq H_j$` for every
  `$j \in \{0, 1, 2\}$`, yet `$H_0 \star C = (H_0 \cap H_1) \cup (H_0 \cap H_2) \subsetneq H_0$`
  since `$[0 : 1 : 1] \in H_0$` lies outside `$H_0 \star C$`
  (`counterexample_casibuffi_reducible_hypersurface_complex`).
-/

@[expose] public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2109_09548

open Projectivization

/-! ### Part 1: Iterated Hadamard products and coordinate hyperplanes -/

section IteratedHadamard

variable {K ι : Type*} [Field K]

private lemma hadamardPt_eq_mk_rep (p q : ℙ K (ι → K)) (h : HadamardDefined p q) :
    hadamardPt p q h = mk K (p.rep * q.rep) (hadamardDefined_def p q ▸ h) := by
  rw [hadamardPt_def]

private lemma hadamardProd_subset_of_isClosed {V W Z : Set (ℙ K (ι → K))}
    (hZ : @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) Z)
    (hsub : ∀ p ∈ V, ∀ q ∈ W, ∀ h : HadamardDefined p q, hadamardPt p q h ∈ Z) :
    hadamardProd V W ⊆ Z := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  rw [hadamardProd_def, ← closure_projZariski_eq_projZariskiClosure]
  exact closure_minimal (by rintro _ ⟨p, hp, q, hq, h, rfl⟩; exact hsub p hp q hq h) hZ

/-- The iterated Hadamard product `V₀ ⋆ V₁ ⋆ ⋯ ⋆ Vₜ` of a nonempty finite family
`V : Fin (t + 1) → Set (ℙ K (ι → K))`, with base case `projZariskiClosure (V 0)`. -/
noncomputable def hadamardProdFamily :
    {t : ℕ} → (Fin (t + 1) → Set (ℙ K (ι → K))) → Set (ℙ K (ι → K))
  | 0, V => projZariskiClosure (V 0)
  | _ + 1, V => hadamardProd (V 0) (hadamardProdFamily (V ∘ Fin.succ))

/-- Base case of `Papers.arxiv_2109_09548.hadamardProdFamily` on a single set (`t = 0`). -/
@[simp] theorem hadamardProdFamily_zero (V : Fin 1 → Set (ℙ K (ι → K))) :
    hadamardProdFamily V = projZariskiClosure (V 0) := rfl

/-- Recursive step of `Papers.arxiv_2109_09548.hadamardProdFamily` on `t + 2` sets. -/
@[simp] theorem hadamardProdFamily_succ {t : ℕ} (V : Fin (t + 2) → Set (ℙ K (ι → K))) :
    hadamardProdFamily V = hadamardProd (V 0) (hadamardProdFamily (V ∘ Fin.succ)) := rfl

/-- Every iterated Hadamard product `hadamardProdFamily V` is closed in `projZariskiTopology K ι`.
-/
theorem isClosed_projZariski_hadamardProdFamily {t : ℕ}
    (V : Fin (t + 1) → Set (ℙ K (ι → K))) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) (hadamardProdFamily V) := by
  cases t with
  | zero => exact isClosed_projZariski_projZariskiClosure (V 0)
  | succ _ => exact isClosed_projZariski_hadamardProd (V 0) _

end IteratedHadamard

section CoordinateHyperplaneProducts

variable {K : Type*} [Field K] {n : ℕ}

private lemma hadamardProd_subset_coordHyperplane_left {i : Fin (n + 1)}
    {V W : Set (ℙ K (Fin (n + 1) → K))} (hV : V ⊆ coordHyperplane i) :
    hadamardProd V W ⊆ coordHyperplane i :=
  hadamardProd_subset_of_isClosed (isClosed_projZariski_coordHyperplane i) fun p hp _ _ _ ↦ by
    rw [hadamardPt_eq_mk_rep, mk_mem_coordHyperplane_iff]; simp [mem_coordHyperplane_iff.mp (hV hp)]

private lemma hadamardProd_subset_coordHyperplane_right {i : Fin (n + 1)}
    {V W : Set (ℙ K (Fin (n + 1) → K))} (hW : W ⊆ coordHyperplane i) :
    hadamardProd V W ⊆ coordHyperplane i := by
  rw [hadamardProd_comm]; exact hadamardProd_subset_coordHyperplane_left hW

private lemma inter_subset_hadamardProd_coordHyperplane_left (i : Fin (n + 1))
    (Z : Set (ℙ K (Fin (n + 1) → K))) :
    coordHyperplane i ∩ Z ⊆ hadamardProd (coordHyperplane i) Z := by
  rintro r ⟨hri, hrZ⟩
  have hri0 : r.rep i = 0 := mem_coordHyperplane_iff.mp hri
  obtain ⟨k, hk⟩ := Function.ne_iff.mp r.rep_ne_zero
  let w : Fin (n + 1) → K := fun m ↦ if m = i then 0 else 1
  have hw : w ≠ 0 := Function.ne_iff.mpr ⟨k, by simp [w, show k ≠ i from fun h ↦ hk (h ▸ hri0)]⟩
  have hp : mk K w hw ∈ coordHyperplane i := (mk_mem_coordHyperplane_iff i hw).mpr (by simp [w])
  have hmul : w * r.rep = r.rep := by
    ext m; by_cases hm : m = i <;> simp [w, hm, hri0]
  have hwr : w * r.rep ≠ 0 := hmul.symm ▸ r.rep_ne_zero
  have hdef : HadamardDefined (mk K w hw) (mk K r.rep r.rep_ne_zero) :=
    (mk_hadamardDefined_mk_iff hw r.rep_ne_zero).mpr hwr
  have hpt : hadamardPt (mk K w hw) (mk K r.rep r.rep_ne_zero) hdef = r := by
    rw [hadamardPt_mk hw r.rep_ne_zero hdef hwr]
    exact ((mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simp [hmul]⟩).trans r.mk_rep
  exact hpt ▸ hadamardPt_mem_hadamardProd hp (by rwa [r.mk_rep]) hdef

/-- The Hadamard product of two coordinate hyperplanes `H_i` and `H_j` is `H_i ∩ H_j`. -/
theorem hadamardProd_coordHyperplane (i j : Fin (n + 1)) :
    hadamardProd (coordHyperplane (K := K) i) (coordHyperplane j) =
      coordHyperplane i ∩ coordHyperplane j :=
  subset_antisymm
    (subset_inter (hadamardProd_subset_coordHyperplane_left Subset.rfl)
      (hadamardProd_subset_coordHyperplane_right Subset.rfl))
    (inter_subset_hadamardProd_coordHyperplane_left i (coordHyperplane j))

/-- The iterated Hadamard product `H_{idx 0} ⋆ ⋯ ⋆ H_{idx t}` of coordinate hyperplanes equals
the intersection `⋂ j, H_{idx j}`. -/
theorem hadamardProdFamily_coordHyperplane {t : ℕ} (idx : Fin (t + 1) → Fin (n + 1)) :
    hadamardProdFamily (fun j ↦ coordHyperplane (K := K) (idx j)) =
      ⋂ j, coordHyperplane (idx j) := by
  induction t with
  | zero =>
    rw [hadamardProdFamily_zero,
      isClosed_projZariski_iff.mp (isClosed_projZariski_coordHyperplane (idx 0))]
    ext p; simp [Fin.forall_fin_one]
  | succ t ih =>
    rw [hadamardProdFamily_succ, show ((fun j ↦ coordHyperplane (K := K) (idx j)) ∘ Fin.succ) =
        fun j : Fin (t + 1) ↦ coordHyperplane (K := K) (idx j.succ) from rfl, ih]
    have hsplit : (⋂ j : Fin (t + 2), coordHyperplane (K := K) (idx j)) =
        coordHyperplane (idx 0) ∩ ⋂ j : Fin (t + 1), coordHyperplane (idx j.succ) := by
      ext p; simp [Fin.forall_fin_succ]
    rw [hsplit]
    refine subset_antisymm
      (subset_inter (hadamardProd_subset_coordHyperplane_left Subset.rfl)
        (subset_iInter fun j ↦ hadamardProd_subset_coordHyperplane_right (iInter_subset _ j)))
      (inter_subset_hadamardProd_coordHyperplane_left (idx 0) _)

/-- The iterated Hadamard product `H_{idx 0} ⋆ ⋯ ⋆ H_{idx t}` of coordinate hyperplanes equals
the projective linear zero locus `Z(x_{idx 0}, …, x_{idx t})`. -/
theorem hadamardProdFamily_coordHyperplane_eq_zeroLocus {t : ℕ}
    (idx : Fin (t + 1) → Fin (n + 1)) :
    hadamardProdFamily (fun j ↦ coordHyperplane (K := K) (idx j)) =
      zeroLocus (fun j ↦ (MvPolynomial.X (idx j) : MvPolynomial (Fin (n + 1)) K)) := by
  rw [hadamardProdFamily_coordHyperplane]
  ext p
  rw [mem_zeroLocus_iff_eval_rep (fun j ↦ MvPolynomial.isHomogeneous_X K (idx j)) p]
  simp

private lemma divPt_mem_coordHyperplane_iff {R Q : ℙ K (Fin (n + 1) → K)}
    (hQ : Q ∉ coordHyperplaneUnion) (i : Fin (n + 1)) :
    divPt R Q hQ ∈ coordHyperplane i ↔ R ∈ coordHyperplane i := by
  have hinv_ne : (invPt Q hQ).rep i ≠ 0 :=
    notMem_coordHyperplaneUnion_iff.mp (invPt_notMem_coordHyperplaneUnion Q hQ) i
  rw [divPt_def, hadamardPt_eq_mk_rep, mk_mem_coordHyperplane_iff, mem_coordHyperplane_iff]
  simp [hinv_ne]

/-- For any projective subset `C ⊆ ℙ K (Fin (n + 1) → K)` not contained in `coordHyperplaneUnion`,
`H_i ⋆ C = H_i` for every coordinate hyperplane `H_i`. -/
theorem hadamardProd_coordHyperplane_of_not_subset (i : Fin (n + 1))
    {C : Set (ℙ K (Fin (n + 1) → K))} (hC : ¬ C ⊆ coordHyperplaneUnion) :
    hadamardProd (coordHyperplane i) C = coordHyperplane i := by
  refine subset_antisymm (hadamardProd_subset_coordHyperplane_left Subset.rfl) fun R hR ↦ ?_
  obtain ⟨Q, hQC, hQ⟩ := Set.not_subset.mp hC
  rw [← hadamardPt_divPt_right R Q hQ]
  exact hadamardPt_mem_hadamardProd ((divPt_mem_coordHyperplane_iff hQ i).mpr hR) hQC
    (hadamardDefined_of_notMem_coordHyperplaneUnion_right _ hQ)

private lemma coordHyperplane_zero_eq_empty (i : Fin 1) :
    coordHyperplane (K := K) i = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨k, hk⟩ := Function.ne_iff.mp p.rep_ne_zero
  exact hk ((Fin.ext (by omega) : k = i) ▸ mem_coordHyperplane_iff.mp hp)

private lemma coordHyperplane_ne_univ (i : Fin (n + 1)) :
    coordHyperplane (K := K) i ≠ Set.univ := fun huniv ↦ by
  have hmem : (hadamardOne : ℙ K (Fin (n + 1) → K)) ∈ coordHyperplane i := huniv ▸ Set.mem_univ _
  rw [hadamardOne_def, mk_mem_coordHyperplane_iff] at hmem
  exact one_ne_zero hmem

/-- Over an algebraically closed field `K`, if `C ⊆ ℙ K (Fin (n + 1) → K)` is an irreducible
projective hypersurface distinct from every coordinate hyperplane `H_j`, then `H_i ⋆ C = H_i`. -/
theorem hadamardProd_coordHyperplane_of_isIrreducibleHypersurface [IsAlgClosed K]
    (i : Fin (n + 1)) {C : Set (ℙ K (Fin (n + 1) → K))}
    (hC : IsIrreducibleHypersurface C) (hne : ∀ j : Fin (n + 1), C ≠ coordHyperplane j) :
    hadamardProd (coordHyperplane i) C = coordHyperplane i := by
  cases n with
  | zero => rw [coordHyperplane_zero_eq_empty i, hadamardProd_empty_left]
  | succ m =>
    have : Nontrivial (Fin (m + 2)) := ⟨0, 1, by simp⟩
    refine hadamardProd_coordHyperplane_of_not_subset i fun hsub ↦ ?_
    have huniv : (coordHyperplaneUnion : Set (ℙ K (Fin (m + 2) → K))) =
        ⋃ j ∈ (Finset.univ : Finset (Fin (m + 2))), coordHyperplane j := by
      simp [coordHyperplaneUnion_def]
    obtain ⟨j, -, hCj⟩ := exists_subset_of_isIrreducible_projZariski_subset_biUnion
      hC.isIrreducible_projZariski (fun j _ ↦ isClosed_projZariski_coordHyperplane j)
      (huniv ▸ hsub)
    exact hne j (eq_of_isIrreducibleHypersurface_subset_of_isIrreducible hC
      (isClosed_projZariski_coordHyperplane j)
      (isIrreducibleHypersurface_coordHyperplane j).isIrreducible_projZariski
      hCj (coordHyperplane_ne_univ j)).symm

end CoordinateHyperplaneProducts

/-- Reducible hypersurface counterexample in `ℙ ℂ (Fin 3 → ℂ)`: the reducible quadric
`C = Z(x₁ x₂)` is a projective hypersurface neither equal to nor contained in any coordinate
hyperplane `H_j`, yet `H₀ ⋆ C ≠ H₀` because `[0 : 1 : 1] ∈ H₀ \ (H₀ ⋆ C)`. -/
theorem counterexample_casibuffi_reducible_hypersurface_complex :
    let C : Set (ℙ ℂ (Fin 3 → ℂ)) :=
      (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ).hypersurfaceLocus
    IsProjectiveHypersurface C ∧
      (∀ j : Fin 3, C ≠ coordHyperplane j) ∧
      (∀ j : Fin 3, ¬ C ⊆ coordHyperplane j) ∧
      hadamardProd (coordHyperplane 0) C ≠ coordHyperplane 0 := by
  let f : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1 * MvPolynomial.X 2
  have hf_hom : f.IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).mul (MvPolynomial.isHomogeneous_X ℂ 2)
  have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero (α := ℂ) <| by
    simpa [f] using congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (1 : ℂ))) h0
  have hnot_sub : ∀ j : Fin 3, ¬ f.hypersurfaceLocus ⊆ coordHyperplane j := fun j hsub ↦ by
    have hpt (k : Fin 3) (hk : (Pi.single k (1 : ℂ) : Fin 3 → ℂ) 1 *
        (Pi.single k (1 : ℂ) : Fin 3 → ℂ) 2 = 0) :
        mk ℂ (Pi.single k (1 : ℂ)) (by simp) ∈ f.hypersurfaceLocus := by
      rw [MvPolynomial.mk_mem_hypersurfaceLocus_iff hf_hom]; simpa [f] using hk
    fin_cases j
    · have hm := hsub (hpt 0 (by simp)); rw [mk_mem_coordHyperplane_iff] at hm; simp at hm
    · have hm := hsub (hpt 1 (by simp)); rw [mk_mem_coordHyperplane_iff] at hm; simp at hm
    · have hm := hsub (hpt 2 (by simp)); rw [mk_mem_coordHyperplane_iff] at hm; simp at hm
  refine ⟨⟨2, f, by omega, hf_ne, hf_hom, rfl⟩, fun j heq ↦ hnot_sub j heq.subset,
    hnot_sub, fun hprod_eq ↦ ?_⟩
  have hprod_sub : hadamardProd (coordHyperplane 0) f.hypersurfaceLocus ⊆ f.hypersurfaceLocus :=
    hadamardProd_subset_of_isClosed (isClosed_projZariski_hypersurfaceLocus f) fun p _ q hq _ ↦ by
      have hq0 : q.rep 1 * q.rep 2 = 0 := by
        simpa [f] using (MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hf_hom q).mp hq
      rw [hadamardPt_eq_mk_rep, MvPolynomial.mk_mem_hypersurfaceLocus_iff hf_hom]
      simp only [f, map_mul, MvPolynomial.eval_X, Pi.mul_apply]
      linear_combination p.rep 1 * p.rep 2 * hq0
  let v : Fin 3 → ℂ := fun k ↦ if k = 0 then 0 else 1
  have hv : v ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [v]⟩
  have hv_C : mk ℂ v hv ∈ f.hypersurfaceLocus :=
    hprod_sub (hprod_eq.symm ▸ (mk_mem_coordHyperplane_iff 0 hv).mpr (by simp [v]))
  rw [MvPolynomial.mk_mem_hypersurfaceLocus_iff hf_hom] at hv_C
  simp [f, v] at hv_C

/-! ### Part 2: Binomial projective hypersurfaces and coordinate-stratum intersections -/

section BinomialHypersurfaces

variable {K : Type*} [Field K] {n : ℕ}

private lemma isHomogeneous_binomial {σ : Type*} {d : ℕ} {I₁ I₂ : σ →₀ ℕ} (α₁ α₂ : K)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d) :
    (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).IsHomogeneous d :=
  (MvPolynomial.isHomogeneous_monomial α₁ hdeg₁).sub (MvPolynomial.isHomogeneous_monomial α₂ hdeg₂)

/-- A subset `C ⊆ ℙ K (Fin (n + 1) → K)` is a *binomial hypersurface* if it is the hypersurface
locus of an irreducible homogeneous binomial `α₁ X^{I₁} - α₂ X^{I₂}` of positive degree `d ≥ 1`
with distinct exponent tuples `I₁ ≠ I₂` and nonzero coefficients `α₁, α₂ ≠ 0`. -/
def IsBinomialHypersurface (C : Set (ℙ K (Fin (n + 1) → K))) : Prop :=
  ∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (α₁ α₂ : K),
    1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      Irreducible (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂) ∧
      C = (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus

/-- Definitional unfolding of `Papers.arxiv_2109_09548.IsBinomialHypersurface`. -/
theorem isBinomialHypersurface_def (C : Set (ℙ K (Fin (n + 1) → K))) :
    IsBinomialHypersurface C =
      (∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (α₁ α₂ : K),
        1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
          Irreducible (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂) ∧
          C = (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus) := rfl

/-- Characterization of `Papers.arxiv_2109_09548.IsBinomialHypersurface`. -/
@[simp, grind =]
theorem isBinomialHypersurface_iff {C : Set (ℙ K (Fin (n + 1) → K))} :
    IsBinomialHypersurface C ↔
      ∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (α₁ α₂ : K),
        1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
          Irreducible (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂) ∧
          C = (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus :=
  Iff.rfl

/-- Every binomial hypersurface is an irreducible projective hypersurface. -/
theorem IsBinomialHypersurface.isIrreducibleHypersurface {C : Set (ℙ K (Fin (n + 1) → K))}
    (hC : IsBinomialHypersurface C) : IsIrreducibleHypersurface C := by
  obtain ⟨d, I₁, I₂, α₁, α₂, hd, hdeg₁, hdeg₂, -, -, -, hirr, rfl⟩ := hC
  exact ⟨d, _, hd, isHomogeneous_binomial α₁ α₂ hdeg₁ hdeg₂, hirr, rfl⟩

private lemma degree_fin_one_eq_apply_zero (I : Fin 1 →₀ ℕ) : I.degree = I 0 := by
  rw [Finsupp.degree_apply]
  by_cases h0 : I 0 = 0
  · have hemp : I.support = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦
      Finsupp.mem_support_iff.mp hi ((Fin.ext (by omega) : i = 0) ▸ h0)
    simp [hemp, h0]
  · have hsupp : I.support = {0} := Finset.Subset.antisymm
      (fun i _ ↦ Finset.mem_singleton.mpr (Fin.ext (by omega)))
      (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr h0))
    simp [hsupp]

/-- Any ambient projective space `ℙ K (Fin (n + 1) → K)` admitting a binomial hypersurface has
`1 ≤ n` (since `Fin 1 →₀ ℕ` has at most one monomial of any given degree). -/
theorem IsBinomialHypersurface.one_le {C : Set (ℙ K (Fin (n + 1) → K))}
    (hC : IsBinomialHypersurface C) : 1 ≤ n := by
  obtain ⟨d, I₁, I₂, -, -, -, hdeg₁, hdeg₂, hI, -⟩ := hC
  cases n with
  | zero =>
    refine (hI (Finsupp.ext fun i ↦ ?_)).elim
    rw [show i = 0 from Fin.ext (by omega), ← degree_fin_one_eq_apply_zero I₁,
      ← degree_fin_one_eq_apply_zero I₂, hdeg₁, hdeg₂]
  | succ _ => omega

/-- Dividing `α₁ X^{I₁} - α₂ X^{I₂}` by `α₁ ≠ 0` preserves its projective hypersurface locus. -/
theorem hypersurfaceLocus_monomial_sub_eq_monic {I₁ I₂ : Fin (n + 1) →₀ ℕ} {α₁ α₂ : K}
    (hα₁ : α₁ ≠ 0) :
    (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus =
      (MvPolynomial.monomial I₁ 1 - MvPolynomial.monomial I₂ (α₂ / α₁)).hypersurfaceLocus := by
  have hfac : MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂ =
      MvPolynomial.C α₁ * (MvPolynomial.monomial I₁ 1 - MvPolynomial.monomial I₂ (α₂ / α₁)) := by
    rw [mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
      mul_div_cancel₀ _ hα₁]
  rw [hfac]; ext p; simp [MvPolynomial.mem_hypersurfaceLocus_iff, hα₁]

/-- Every binomial hypersurface admits a monic binomial equation `X^{I₁} - α X^{I₂} = 0` with
`α ≠ 0` and `X^{I₁} - α X^{I₂}` irreducible. -/
theorem IsBinomialHypersurface.exists_monic_eq {C : Set (ℙ K (Fin (n + 1) → K))}
    (hC : IsBinomialHypersurface C) :
    ∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (α : K),
      1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧ α ≠ 0 ∧
        Irreducible (MvPolynomial.monomial I₁ 1 - MvPolynomial.monomial I₂ α) ∧
        C = (MvPolynomial.monomial I₁ 1 - MvPolynomial.monomial I₂ α).hypersurfaceLocus := by
  obtain ⟨d, I₁, I₂, α₁, α₂, hd, hdeg₁, hdeg₂, hI, hα₁, hα₂, hirr, rfl⟩ := hC
  let u : (MvPolynomial (Fin (n + 1)) K)ˣ :=
    Units.mkOfMulEqOne (MvPolynomial.C α₁) (MvPolynomial.C α₁⁻¹)
      (by rw [← map_mul, mul_inv_cancel₀ hα₁, map_one])
  have hassoc : Associated
      (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂)
      (MvPolynomial.monomial I₁ 1 - MvPolynomial.monomial I₂ (α₂ / α₁)) := by
    refine ⟨u⁻¹, ?_⟩
    rw [Units.mul_inv_eq_iff_eq_mul]
    change _ = _ * MvPolynomial.C α₁
    rw [mul_comm, mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
      mul_div_cancel₀ _ hα₁]
  exact ⟨d, I₁, I₂, α₂ / α₁, hd, hdeg₁, hdeg₂, hI, div_ne_zero hα₂ hα₁,
    hassoc.irreducible hirr, hypersurfaceLocus_monomial_sub_eq_monic hα₁⟩

/-- Over an algebraically closed field `K`, no binomial hypersurface equals `H_j`. -/
theorem IsBinomialHypersurface.ne_coordHyperplane [IsAlgClosed K]
    {C : Set (ℙ K (Fin (n + 1) → K))} (hC : IsBinomialHypersurface C) (j : Fin (n + 1)) :
    C ≠ coordHyperplane j := by
  obtain ⟨d, I₁, I₂, α₁, α₂, hd, hdeg₁, hdeg₂, hI, hα₁, hα₂, hirr, rfl⟩ := hC
  intro heq; rw [coordHyperplane_def] at heq
  obtain ⟨c, hc, hceq⟩ := (hypersurfaceLocus_eq_iff_exists_C_mul hd le_rfl
    (isHomogeneous_binomial α₁ α₂ hdeg₁ hdeg₂) (MvPolynomial.isHomogeneous_X K j) hirr
    MvPolynomial.prime_X.irreducible).mp heq
  have h1 : (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) K).coeff I₁ ≠ 0 := by
    rw [hceq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, ite_eq_left rfl, ite_eq_right hI.symm, sub_zero]
    exact mul_ne_zero hc hα₁
  have h2 : (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) K).coeff I₂ ≠ 0 := by
    rw [hceq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, ite_eq_right hI, ite_eq_left rfl, zero_sub, mul_neg]
    exact neg_ne_zero.mpr (mul_ne_zero hc hα₂)
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at h1 h2
  have hI₁ : I₁ = Finsupp.single j 1 := by by_contra h; exact h1 (ite_eq_right (Ne.symm h))
  have hI₂ : I₂ = Finsupp.single j 1 := by by_contra h; exact h2 (ite_eq_right (Ne.symm h))
  exact hI (hI₁.trans hI₂.symm)

/-- Over an algebraically closed field `K`, no binomial hypersurface is contained in
`coordHyperplaneUnion`. -/
theorem IsBinomialHypersurface.not_subset_coordHyperplaneUnion [IsAlgClosed K]
    {C : Set (ℙ K (Fin (n + 1) → K))} (hC : IsBinomialHypersurface C) :
    ¬ C ⊆ coordHyperplaneUnion := by
  have hn : 1 ≤ n := hC.one_le
  have : Nontrivial (Fin (n + 1)) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  intro hsub
  have huniv : (coordHyperplaneUnion : Set (ℙ K (Fin (n + 1) → K))) =
      ⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), coordHyperplane j := by
    simp [coordHyperplaneUnion_def]
  obtain ⟨j, -, hCj⟩ := exists_subset_of_isIrreducible_projZariski_subset_biUnion
    hC.isIrreducibleHypersurface.isIrreducible_projZariski
    (fun j _ ↦ isClosed_projZariski_coordHyperplane j) (huniv ▸ hsub)
  exact hC.ne_coordHyperplane j (eq_of_isIrreducibleHypersurface_subset_of_isIrreducible
    hC.isIrreducibleHypersurface (isClosed_projZariski_coordHyperplane j)
    (isIrreducibleHypersurface_coordHyperplane j).isIrreducible_projZariski
    hCj (coordHyperplane_ne_univ j)).symm

end BinomialHypersurfaces

section BinomialCoprimalityAndStrata

private lemma exists_mem_finset_dvd_of_prime {R α : Type*} [CommSemiring R] {p : R}
    (hp : Prime p) {s : Finset α} {f : α → R} (hdvd : p ∣ ∏ a ∈ s, f a) :
    ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact (hp.not_isUnit (isUnit_of_dvd_one hdvd)).elim
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    exact (hp.dvd_or_dvd hdvd).elim (fun hpa ↦ ⟨a, Finset.mem_insert_self a t, hpa⟩)
      fun hpt ↦ let ⟨b, hbt, hpb⟩ := ih hpt; ⟨b, Finset.mem_insert_of_mem hbt, hpb⟩

private lemma isRelPrime_monomial_of_disjoint_support {K σ : Type*} [Field K]
    {I₁ I₂ : σ →₀ ℕ} (hdisj : Disjoint I₁.support I₂.support) :
    IsRelPrime (MvPolynomial.monomial I₁ (1 : K)) (MvPolynomial.monomial I₂ (1 : K)) := by
  classical
  intro z hz₁ hz₂
  by_contra hz_nu
  have hm₁_ne : (MvPolynomial.monomial I₁ (1 : K)) ≠ 0 := by simp
  have hz0 : z ≠ 0 := fun h0 ↦ hm₁_ne (zero_dvd_iff.mp (h0 ▸ hz₁))
  obtain ⟨p, hp_irr, hpz⟩ := WfDvdMonoid.exists_irreducible_factor hz_nu hz0
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hdvd_supp {I : σ →₀ ℕ} (hd : p ∣ MvPolynomial.monomial I (1 : K)) :
      ∃ i ∈ I.support, p ∣ MvPolynomial.X i := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod] at hd
    obtain ⟨i, hi, hpi⟩ := exists_mem_finset_dvd_of_prime hp hd
    exact ⟨i, hi, hp.dvd_of_dvd_pow hpi⟩
  obtain ⟨i, hi₁, q, hq⟩ := hdvd_supp (hpz.trans hz₁)
  obtain ⟨j, hj₂, hpj⟩ := hdvd_supp (hpz.trans hz₂)
  obtain ⟨u, rfl⟩ := (MvPolynomial.prime_X.irreducible.isUnit_or_isUnit hq).resolve_left
    hp_irr.not_isUnit
  have hXi_dvd_p : MvPolynomial.X i ∣ p := ⟨(u⁻¹ : (MvPolynomial σ K)ˣ).val, by
    rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
  obtain ⟨r, hr⟩ := hXi_dvd_p.trans hpj
  have hij : i = j := by
    by_contra hne
    have hev := congrArg (MvPolynomial.eval (Pi.single j (1 : K))) hr
    simp [Pi.single_eq_of_ne hne] at hev
  exact Finset.disjoint_left.mp hdisj hi₁ (hij ▸ hj₂)

/-- Over an algebraically closed field `K`, irreducibility of a homogeneous binomial
`α₁ X^{I₁} - α₂ X^{I₂}` of positive degree forces `I₁` and `I₂` to have disjoint supports,
coprime monomials `X^{I₁}` and `X^{I₂}`, and overall exponent greatest common divisor `1`. -/
theorem coprime_of_irreducible_monomial_sub_monomial {K σ : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} {I₁ I₂ : σ →₀ ℕ} {α₁ α₂ : K}
    (hd : 1 ≤ d) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hI : I₁ ≠ I₂) (hα₁ : α₁ ≠ 0)
    (hirr : Irreducible (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂)) :
    Disjoint I₁.support I₂.support ∧
      IsRelPrime (MvPolynomial.monomial I₁ (1 : K)) (MvPolynomial.monomial I₂ (1 : K)) ∧
      Nat.gcd (I₁.support.gcd I₁) (I₂.support.gcd I₂) = 1 := by
  obtain ⟨hdisj, hgcd⟩ :=
    MvPolynomial.disjoint_and_gcd_eq_one_of_irreducible_monomial_sub_monomial
      hα₁ hI hdeg₁ hdeg₂ hd hirr
  exact ⟨hdisj, isRelPrime_monomial_of_disjoint_support hdisj, hgcd⟩

/-- Over an algebraically closed field `K`, every binomial hypersurface admits a defining binomial
witness whose monomials have disjoint supports, are relatively prime in `K[x₀, …, xₙ]`, and have
overall exponent gcd `1`. -/
theorem IsBinomialHypersurface.exists_coprime_eq {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {C : Set (ℙ K (Fin (n + 1) → K))} (hC : IsBinomialHypersurface C) :
    ∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (α₁ α₂ : K),
      1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
        Disjoint I₁.support I₂.support ∧
        IsRelPrime (MvPolynomial.monomial I₁ (1 : K)) (MvPolynomial.monomial I₂ (1 : K)) ∧
        Nat.gcd (I₁.support.gcd I₁) (I₂.support.gcd I₂) = 1 ∧
        Irreducible (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂) ∧
        C = (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus := by
  obtain ⟨d, I₁, I₂, α₁, α₂, hd, hdeg₁, hdeg₂, hI, hα₁, hα₂, hirr, rfl⟩ := hC
  obtain ⟨hdisj, hrel, hgcd⟩ :=
    coprime_of_irreducible_monomial_sub_monomial hd hdeg₁ hdeg₂ hI hα₁ hirr
  exact ⟨d, I₁, I₂, α₁, α₂, hd, hdeg₁, hdeg₂, hI, hα₁, hα₂, hdisj, hrel, hgcd, hirr, rfl⟩

variable {K : Type*} [Field K] {n : ℕ}

/-- If a homogeneous binomial `α₁ X^{I₁} - α₂ X^{I₂}` with disjoint supports and `α₁, α₂ ≠ 0`
involves every variable (`∀ i, (I₁ + I₂) i ≠ 0`) and `2 ≤ n`, then its hypersurface locus contains
no point of `Δ_{n - 1} \ Δ_{n - 2}` (points with exactly one zero coordinate). -/
theorem disjoint_binomial_hypersurfaceLocus_coordStratum_diff {d : ℕ}
    {I₁ I₂ : Fin (n + 1) →₀ ℕ} {α₁ α₂ : K}
    (hn : 2 ≤ n) (hdisj : Disjoint I₁.support I₂.support)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hfull : ∀ i : Fin (n + 1), (I₁ + I₂) i ≠ 0) :
    Disjoint
      (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus
      (coordStratum (n - 1) \ coordStratum (n - 2)) := by
  classical
  refine Set.disjoint_left.mpr fun P hPC ⟨hP1, hP2⟩ ↦ ?_
  rw [mem_coordStratum_iff_le_card_eq_zero] at hP1 hP2
  let Z : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ P.rep j = 0
  have hcard : Z.card = 1 := by
    change n - (n - 1) ≤ Z.card at hP1; change ¬ n - (n - 2) ≤ Z.card at hP2; omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  have hk0 : P.rep k = 0 :=
    (Finset.mem_filter.mp (by rw [hk]; exact Finset.mem_singleton_self k : k ∈ Z)).2
  have hne0 (j : Fin (n + 1)) (hjk : j ≠ k) : P.rep j ≠ 0 := fun hj0 ↦ by
    have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
    rw [hk, Finset.mem_singleton] at hjZ; exact hjk hjZ
  have hev := (MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep
    (isHomogeneous_binomial α₁ α₂ hdeg₁ hdeg₂) P).mp hPC
  rw [map_sub, sub_eq_zero, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial] at hev
  have hk_mem : k ∈ I₁.support ∨ k ∈ I₂.support := by
    have hsum := hfull k; rw [Finsupp.add_apply] at hsum
    by_contra hnot; rw [not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hnot
    exact hsum (by omega)
  rcases hk_mem with hk₁ | hk₂
  · have h0 : α₁ * (I₁.prod fun i e ↦ P.rep i ^ e) = 0 := by
      rw [Finsupp.prod, Finset.prod_eq_zero hk₁
        (by rw [hk0, zero_pow (Finsupp.mem_support_iff.mp hk₁)]), mul_zero]
    refine mul_ne_zero hα₂ ?_ (hev.symm.trans h0)
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _
      (hne0 j fun hjk ↦ Finset.disjoint_left.mp hdisj hk₁ (hjk ▸ hj))
  · have h0 : α₂ * (I₂.prod fun i e ↦ P.rep i ^ e) = 0 := by
      rw [Finsupp.prod, Finset.prod_eq_zero hk₂
        (by rw [hk0, zero_pow (Finsupp.mem_support_iff.mp hk₂)]), mul_zero]
    refine mul_ne_zero hα₁ ?_ (hev.trans h0)
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _
      (hne0 j fun hjk ↦ Finset.disjoint_left.mp hdisj (hjk ▸ hj) hk₂)

/-- For any nonempty subsets `S₁ ⊆ I₁.support` and `S₂ ⊆ I₂.support`, the coordinate subspace
`W = ⋂ i ∈ S₁ ∪ S₂, H_i` is contained in `Z(α₁ X^{I₁} - α₂ X^{I₂})`. -/
theorem biInter_coordHyperplane_subset_binomial_hypersurfaceLocus {d : ℕ}
    {I₁ I₂ : Fin (n + 1) →₀ ℕ} {S₁ S₂ : Finset (Fin (n + 1))} (α₁ α₂ : K)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hS₁ : S₁.Nonempty) (hS₁_sub : S₁ ⊆ I₁.support)
    (hS₂ : S₂.Nonempty) (hS₂_sub : S₂ ⊆ I₂.support) :
    (⋂ i ∈ S₁ ∪ S₂, coordHyperplane (K := K) i) ⊆
      (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus := by
  classical
  intro P hP
  rw [MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_binomial α₁ α₂ hdeg₁ hdeg₂),
    map_sub, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  obtain ⟨i₁, hi₁⟩ := hS₁
  obtain ⟨i₂, hi₂⟩ := hS₂
  have hP₁ : P.rep i₁ = 0 :=
    mem_coordHyperplane_iff.mp (Set.mem_iInter₂.mp hP i₁ (Finset.mem_union_left S₂ hi₁))
  have hP₂ : P.rep i₂ = 0 :=
    mem_coordHyperplane_iff.mp (Set.mem_iInter₂.mp hP i₂ (Finset.mem_union_right S₁ hi₂))
  have hm₁ : (I₁.prod fun i e ↦ P.rep i ^ e) = 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_eq_zero (hS₁_sub hi₁)
      (by rw [hP₁, zero_pow (Finsupp.mem_support_iff.mp (hS₁_sub hi₁))])
  have hm₂ : (I₂.prod fun i e ↦ P.rep i ^ e) = 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_eq_zero (hS₂_sub hi₂)
      (by rw [hP₂, zero_pow (Finsupp.mem_support_iff.mp (hS₂_sub hi₂))])
  simp [hm₁, hm₂]

/-- When `2 ≤ n` and `S₁, S₂` are disjoint nonempty coordinate sets, the linear subspace
`W = ⋂ i ∈ S₁ ∪ S₂, H_i` lies in `Δ_{n - 2}`. -/
theorem biInter_coordHyperplane_subset_coordStratum_sub_two
    {S₁ S₂ : Finset (Fin (n + 1))} (hn : 2 ≤ n) (hdisj : Disjoint S₁ S₂)
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    (⋂ i ∈ S₁ ∪ S₂, coordHyperplane (K := K) i) ⊆ coordStratum (n - 2) := by
  classical
  intro P hP; rw [mem_coordStratum_iff_le_card_eq_zero]
  have hcard : 2 ≤ (S₁ ∪ S₂).card := by
    rw [Finset.card_union_of_disjoint hdisj]; have := hS₁.card_pos; have := hS₂.card_pos; omega
  have hsub : S₁ ∪ S₂ ⊆ Finset.univ.filter fun j : Fin (n + 1) ↦ P.rep j = 0 := fun j hj ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, mem_coordHyperplane_iff.mp (Set.mem_iInter₂.mp hP j hj)⟩
  exact (by omega : n - (n - 2) ≤ 2).trans (hcard.trans (Finset.card_le_card hsub))

/-- If `P ∈ ⋂ i ∈ S, H_i`, then `P ⋆ V ⊆ ⋂ i ∈ S, H_i` for every projective subset `V`. -/
theorem ptHadamardProd_subset_biInter_coordHyperplane (S : Finset (Fin (n + 1)))
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∈ ⋂ i ∈ S, coordHyperplane i)
    (V : Set (ℙ K (Fin (n + 1) → K))) :
    ptHadamardProd P V ⊆ ⋂ i ∈ S, coordHyperplane i := by
  rw [ptHadamardProd_def]
  exact subset_iInter₂ fun i hi ↦ hadamardProd_subset_coordHyperplane_left
    (Set.singleton_subset_iff.mpr (Set.mem_iInter₂.mp hP i hi))

/-- For nonempty `S₁ ⊆ I₁.support` and `S₂ ⊆ I₂.support`, if `P ∈ ⋂ i ∈ S₁ ∪ S₂, H_i`, then
`P ⋆ C ⊆ C` for `C = Z(α₁ X^{I₁} - α₂ X^{I₂})`. -/
theorem ptHadamardProd_binomial_subset_self {d : ℕ} {I₁ I₂ : Fin (n + 1) →₀ ℕ}
    {S₁ S₂ : Finset (Fin (n + 1))} (α₁ α₂ : K)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hS₁ : S₁.Nonempty) (hS₁_sub : S₁ ⊆ I₁.support)
    (hS₂ : S₂.Nonempty) (hS₂_sub : S₂ ⊆ I₂.support)
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∈ ⋂ i ∈ S₁ ∪ S₂, coordHyperplane i) :
    ptHadamardProd P
        (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus ⊆
      (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus :=
  (ptHadamardProd_subset_biInter_coordHyperplane (S₁ ∪ S₂) hP _).trans
    (biInter_coordHyperplane_subset_binomial_hypersurfaceLocus α₁ α₂ hdeg₁ hdeg₂
      hS₁ hS₁_sub hS₂ hS₂_sub)

/-- For nonempty `S₁ ⊆ I₁.support` and `S₂ ⊆ I₂.support`, if the zero coordinates of `P` are
precisely `S₁ ∪ S₂`, then `P ⋆ C = ⋂ i ∈ S₁ ∪ S₂, H_i` for `C = Z(α₁ X^{I₁} - α₂ X^{I₂})`. -/
theorem ptHadamardProd_binomial_eq_of_zero_coords_eq {d : ℕ} {I₁ I₂ : Fin (n + 1) →₀ ℕ}
    {S₁ S₂ : Finset (Fin (n + 1))} (α₁ α₂ : K)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hS₁ : S₁.Nonempty) (hS₁_sub : S₁ ⊆ I₁.support)
    (hS₂ : S₂.Nonempty) (hS₂_sub : S₂ ⊆ I₂.support)
    {P : ℙ K (Fin (n + 1) → K)} (hP : {i : Fin (n + 1) | P.rep i = 0} = ↑(S₁ ∪ S₂)) :
    ptHadamardProd P
        (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus =
      ⋂ i ∈ S₁ ∪ S₂, coordHyperplane i := by
  classical
  have hPW : P ∈ ⋂ i ∈ S₁ ∪ S₂, coordHyperplane i :=
    Set.mem_iInter₂.mpr fun i hi ↦ mem_coordHyperplane_iff.mpr
      (show i ∈ {j : Fin (n + 1) | P.rep j = 0} from hP.symm ▸ Finset.mem_coe.mpr hi)
  refine subset_antisymm (ptHadamardProd_subset_biInter_coordHyperplane (S₁ ∪ S₂) hPW _)
    fun R hR ↦ ?_
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp R.rep_ne_zero
  have hk₀_not : k₀ ∉ S₁ ∪ S₂ := fun hk ↦
    hk₀ (mem_coordHyperplane_iff.mp (Set.mem_iInter₂.mp hR k₀ hk))
  have hP_nz (j : Fin (n + 1)) (hj : j ∉ S₁ ∪ S₂) : P.rep j ≠ 0 := fun hj0 ↦
    hj (Finset.mem_coe.mp (hP ▸ hj0))
  let q : Fin (n + 1) → K := fun j ↦ if j ∈ S₁ ∪ S₂ then 0 else R.rep j / P.rep j
  have hq : q ≠ 0 := Function.ne_iff.mpr ⟨k₀, by
    change (if k₀ ∈ S₁ ∪ S₂ then 0 else R.rep k₀ / P.rep k₀) ≠ 0
    rw [ite_eq_right hk₀_not]; exact div_ne_zero hk₀ (hP_nz k₀ hk₀_not)⟩
  have hqC : mk K q hq ∈
      (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus :=
    biInter_coordHyperplane_subset_binomial_hypersurfaceLocus α₁ α₂ hdeg₁ hdeg₂
      hS₁ hS₁_sub hS₂ hS₂_sub
      (Set.mem_iInter₂.mpr fun i hi ↦ (mk_mem_coordHyperplane_iff i hq).mpr (ite_eq_left hi))
  have hmul : P.rep * q = R.rep := by
    ext j; change P.rep j * (if j ∈ S₁ ∪ S₂ then 0 else R.rep j / P.rep j) = R.rep j
    by_cases hj : j ∈ S₁ ∪ S₂
    · rw [ite_eq_left hj, mul_zero, mem_coordHyperplane_iff.mp (Set.mem_iInter₂.mp hR j hj)]
    · rw [ite_eq_right hj, mul_div_cancel₀ _ (hP_nz j hj)]
  have hPq : P.rep * q ≠ 0 := hmul.symm ▸ R.rep_ne_zero
  have hdef : HadamardDefined (mk K P.rep P.rep_ne_zero) (mk K q hq) :=
    (mk_hadamardDefined_mk_iff P.rep_ne_zero hq).mpr hPq
  have hpt : hadamardPt (mk K P.rep P.rep_ne_zero) (mk K q hq) hdef = R := by
    rw [hadamardPt_mk P.rep_ne_zero hq hdef hPq]
    exact ((mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simp [hmul]⟩).trans R.mk_rep
  rw [ptHadamardProd_def, ← hpt]
  exact hadamardPt_mem_hadamardProd (by simp) hqC hdef

/-- If `P` has at least one zero coordinate strictly outside `S₁ ∪ S₂`, then `P ⋆ V` is strictly
contained in `W = ⋂ i ∈ S₁ ∪ S₂, H_i` for every projective subset `V`. -/
theorem ptHadamardProd_binomial_ssubset_of_ssubset_zero_coords
    {S₁ S₂ : Finset (Fin (n + 1))} {P : ℙ K (Fin (n + 1) → K)}
    (hP : (↑(S₁ ∪ S₂) : Set (Fin (n + 1))) ⊂ {i : Fin (n + 1) | P.rep i = 0})
    (V : Set (ℙ K (Fin (n + 1) → K))) :
    ptHadamardProd P V ⊂ ⋂ i ∈ S₁ ∪ S₂, coordHyperplane i := by
  classical
  have hPW : P ∈ ⋂ i ∈ S₁ ∪ S₂, coordHyperplane i :=
    Set.mem_iInter₂.mpr fun i hi ↦ mem_coordHyperplane_iff.mpr (hP.subset (Finset.mem_coe.mpr hi))
  refine ssubset_iff_subset_ne.mpr
    ⟨ptHadamardProd_subset_biInter_coordHyperplane (S₁ ∪ S₂) hPW V, fun heq ↦ ?_⟩
  obtain ⟨k, hk0, hk_not⟩ := Set.exists_of_ssubset hP
  have hk_not' : k ∉ S₁ ∪ S₂ := Finset.mem_coe.not.mp hk_not
  let v : Fin (n + 1) → K := fun j ↦ if j ∈ S₁ ∪ S₂ then 0 else 1
  have hv : v ≠ 0 := Function.ne_iff.mpr ⟨k, by
    change (if k ∈ S₁ ∪ S₂ then (0 : K) else 1) ≠ 0
    rw [ite_eq_right hk_not']; exact one_ne_zero⟩
  have hR_prod : mk K v hv ∈ ptHadamardProd P V := heq.symm ▸
    Set.mem_iInter₂.mpr fun i hi ↦ (mk_mem_coordHyperplane_iff i hv).mpr (ite_eq_left hi)
  have hsub_k : ptHadamardProd P V ⊆ coordHyperplane k := by
    rw [ptHadamardProd_def]
    exact hadamardProd_subset_coordHyperplane_left
      (Set.singleton_subset_iff.mpr (mem_coordHyperplane_iff.mpr hk0))
  have hvk0 : v k = 0 := (mk_mem_coordHyperplane_iff k hv).mp (hsub_k hR_prod)
  change (if k ∈ S₁ ∪ S₂ then (0 : K) else 1) = 0 at hvk0
  rw [ite_eq_right hk_not'] at hvk0; exact one_ne_zero hvk0

/-- For `P ∈ W = ⋂ i ∈ S₁ ∪ S₂, H_i` with nonempty `S₁ ⊆ I₁.support` and `S₂ ⊆ I₂.support`,
`P ⋆ C = W` holds if and only if the zero coordinates of `P` are exactly `S₁ ∪ S₂`. -/
theorem ptHadamardProd_binomial_eq_iff_of_mem {d : ℕ} {I₁ I₂ : Fin (n + 1) →₀ ℕ}
    {S₁ S₂ : Finset (Fin (n + 1))} (α₁ α₂ : K)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hS₁ : S₁.Nonempty) (hS₁_sub : S₁ ⊆ I₁.support)
    (hS₂ : S₂.Nonempty) (hS₂_sub : S₂ ⊆ I₂.support)
    {P : ℙ K (Fin (n + 1) → K)} (hPW : P ∈ ⋂ i ∈ S₁ ∪ S₂, coordHyperplane i) :
    ptHadamardProd P
        (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus =
        (⋂ i ∈ S₁ ∪ S₂, coordHyperplane i) ↔
      {i : Fin (n + 1) | P.rep i = 0} = ↑(S₁ ∪ S₂) := by
  refine ⟨fun heq ↦ ?_,
    ptHadamardProd_binomial_eq_of_zero_coords_eq α₁ α₂ hdeg₁ hdeg₂ hS₁ hS₁_sub hS₂ hS₂_sub⟩
  have hsub : (↑(S₁ ∪ S₂) : Set (Fin (n + 1))) ⊆ {i : Fin (n + 1) | P.rep i = 0} :=
    fun i hi ↦ mem_coordHyperplane_iff.mp (Set.mem_iInter₂.mp hPW i (Finset.mem_coe.mp hi))
  by_contra hne
  exact (ptHadamardProd_binomial_ssubset_of_ssubset_zero_coords
    (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩) _).ne heq

end BinomialCoprimalityAndStrata

/-! ### Part 3: Hadamard products of binomial hypersurfaces and converse characterization -/

section BinomialProducts

variable {K : Type*} [Field K] {n : ℕ}

/-- For `P ∉ coordHyperplaneUnion` and any polynomial `f ∈ K[x₀, …, xₙ]`, the point–variety
Hadamard product `P ⋆ Z(f)` equals `Z(f^{⋆ P})`. -/
theorem ptHadamardProd_hypersurfaceLocus_eq {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (f : MvPolynomial (Fin (n + 1)) K) :
    ptHadamardProd P f.hypersurfaceLocus = (hadamardTransform P f).hypersurfaceLocus := by
  ext R
  rw [mem_ptHadamardProd_iff_of_isClosed hP (isClosed_projZariski_hypersurfaceLocus f),
    ← mem_hypersurfaceLocus_hadamardTransform_iff hP (divPt R P hP) f,
    hadamardPt_divPt_left R P hP]

private lemma eval_mul_monomial {σ : Type*} (v w : σ → K) (I : σ →₀ ℕ) (a b : K) :
    MvPolynomial.eval (v * w) (MvPolynomial.monomial I (a * b)) =
      MvPolynomial.eval v (MvPolynomial.monomial I a) *
        MvPolynomial.eval w (MvPolynomial.monomial I b) := by
  simp only [MvPolynomial.eval_monomial, Pi.mul_apply, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]; ring

/-- Over an algebraically closed field `K`, the Hadamard product of two homogeneous binomial
hypersurface loci `Z(α₁ X^{I₁} - α₂ X^{I₂})` and `Z(β₁ X^{I₁} - β₂ X^{I₂})` of positive degree
`d ≥ 1` with disjoint supports and `α₁, α₂ ≠ 0` is `Z((α₁ β₁) X^{I₁} - (α₂ β₂) X^{I₂})`. -/
theorem hadamardProd_binomial_hypersurfaceLocus [IsAlgClosed K] {d : ℕ}
    {I₁ I₂ : Fin (n + 1) →₀ ℕ} {α₁ α₂ : K} (β₁ β₂ : K)
    (hd : 1 ≤ d) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hdisj : Disjoint I₁.support I₂.support) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    hadamardProd
      (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus
      (MvPolynomial.monomial I₁ β₁ - MvPolynomial.monomial I₂ β₂).hypersurfaceLocus =
      (MvPolynomial.monomial I₁ (α₁ * β₁) -
        MvPolynomial.monomial I₂ (α₂ * β₂)).hypersurfaceLocus := by
  classical
  have hhom (a₁ a₂ : K) := isHomogeneous_binomial a₁ a₂ hdeg₁ hdeg₂
  refine subset_antisymm ?_ ?_
  · refine hadamardProd_subset_of_isClosed (isClosed_projZariski_hypersurfaceLocus _)
      fun P hP Q hQ _ ↦ ?_
    have hP_eq : MvPolynomial.eval P.rep (MvPolynomial.monomial I₁ α₁) =
        MvPolynomial.eval P.rep (MvPolynomial.monomial I₂ α₂) := by
      simpa [sub_eq_zero] using
        (MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep (hhom α₁ α₂) P).mp hP
    have hQ_eq : MvPolynomial.eval Q.rep (MvPolynomial.monomial I₁ β₁) =
        MvPolynomial.eval Q.rep (MvPolynomial.monomial I₂ β₂) := by
      simpa [sub_eq_zero] using
        (MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep (hhom β₁ β₂) Q).mp hQ
    rw [hadamardPt_eq_mk_rep, MvPolynomial.mk_mem_hypersurfaceLocus_iff (hhom (α₁ * β₁) (α₂ * β₂)),
      map_sub, eval_mul_monomial, eval_mul_monomial, hP_eq, hQ_eq, sub_self]
  · have hI₁_ne : I₁ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg₁; omega
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hI₁_ne
    have hi₀_pos : 0 < I₁ i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (α₂ / α₁) hi₀_pos
    have hc_ne : c ≠ 0 := fun hc0 ↦ div_ne_zero hα₂ hα₁ (by rw [← hc, hc0, zero_pow hi₀_pos.ne'])
    let p : Fin (n + 1) → K := fun k ↦ if k = i₀ then c else 1
    have hp_nz (k : Fin (n + 1)) : p k ≠ 0 := by by_cases hk : k = i₀ <;> simp [p, hk, hc_ne]
    have hp : p ≠ 0 := Function.ne_iff.mpr ⟨0, hp_nz 0⟩
    have hev_p₁ : MvPolynomial.eval p (MvPolynomial.monomial I₁ α₁) = α₂ := by
      rw [MvPolynomial.eval_monomial, Finsupp.prod, ← Finset.mul_prod_erase I₁.support _ hi₀,
        Finset.prod_eq_one fun k hk ↦ by simp [p, Finset.ne_of_mem_erase hk], mul_one]
      simp [p, hc, mul_div_cancel₀ _ hα₁]
    have hev_p₂ : MvPolynomial.eval p (MvPolynomial.monomial I₂ α₂) = α₂ := by
      rw [MvPolynomial.eval_monomial, Finsupp.prod, Finset.prod_eq_one fun k hk ↦ by
        simp [p, show k ≠ i₀ from fun heq ↦ Finset.disjoint_left.mp hdisj hi₀ (heq ▸ hk)], mul_one]
    have hP_mem : mk K p hp ∈
        (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus := by
      rw [MvPolynomial.mk_mem_hypersurfaceLocus_iff (hhom α₁ α₂), map_sub, hev_p₁, hev_p₂, sub_self]
    intro R hR
    have hR_eq : MvPolynomial.eval R.rep (MvPolynomial.monomial I₁ (α₁ * β₁)) =
        MvPolynomial.eval R.rep (MvPolynomial.monomial I₂ (α₂ * β₂)) := by
      simpa [sub_eq_zero] using
        (MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep (hhom (α₁ * β₁) (α₂ * β₂)) R).mp hR
    let q : Fin (n + 1) → K := R.rep * p⁻¹
    have hmul : p * q = R.rep := by
      ext k; change p k * (R.rep k * (p k)⁻¹) = R.rep k
      rw [mul_comm (R.rep k), ← mul_assoc, mul_inv_cancel₀ (hp_nz k), one_mul]
    have hq : q ≠ 0 := fun h0 ↦ R.rep_ne_zero (by simp [← hmul, h0])
    have hq_mem : mk K q hq ∈
        (MvPolynomial.monomial I₁ β₁ - MvPolynomial.monomial I₂ β₂).hypersurfaceLocus := by
      rw [MvPolynomial.mk_mem_hypersurfaceLocus_iff (hhom β₁ β₂), map_sub, sub_eq_zero]
      refine mul_left_cancel₀ hα₂ ?_
      calc α₂ * MvPolynomial.eval q (MvPolynomial.monomial I₁ β₁)
          = MvPolynomial.eval (p * q) (MvPolynomial.monomial I₁ (α₁ * β₁)) := by
              rw [← hev_p₁, eval_mul_monomial]
        _ = MvPolynomial.eval (p * q) (MvPolynomial.monomial I₂ (α₂ * β₂)) := by rw [hmul, hR_eq]
        _ = α₂ * MvPolynomial.eval q (MvPolynomial.monomial I₂ β₂) := by
              rw [eval_mul_monomial, hev_p₂]
    have hdef : HadamardDefined (mk K p hp) (mk K q hq) :=
      (mk_hadamardDefined_mk_iff hp hq).mpr (hmul.symm ▸ R.rep_ne_zero)
    have hpt : hadamardPt (mk K p hp) (mk K q hq) hdef = R := by
      rw [hadamardPt_mk hp hq hdef (hmul.symm ▸ R.rep_ne_zero)]
      exact ((mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simp [hmul]⟩).trans R.mk_rep
    exact hpt ▸ hadamardPt_mem_hadamardProd hP_mem hq_mem hdef

/-- Over an algebraically closed field `K`, if `C = Z(α₁ X^{I₁} - α₂ X^{I₂})` and
`D = Z(β₁ X^{I₁} - β₂ X^{I₂})` are binomial hypersurfaces sharing the same exponent tuples
`I₁, I₂`, then `C ⋆ D` is the binomial hypersurface `Z((α₁ β₁) X^{I₁} - (α₂ β₂) X^{I₂})`. -/
theorem isBinomialHypersurface_hadamardProd [IsAlgClosed K] {d : ℕ}
    {I₁ I₂ : Fin (n + 1) →₀ ℕ} {α₁ α₂ β₁ β₂ : K}
    {C D : Set (ℙ K (Fin (n + 1) → K))}
    (hd : 1 ≤ d) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d) (hI : I₁ ≠ I₂)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hirrC : Irreducible (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂))
    (hC : C = (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus)
    (hD : D = (MvPolynomial.monomial I₁ β₁ - MvPolynomial.monomial I₂ β₂).hypersurfaceLocus) :
    hadamardProd C D =
        (MvPolynomial.monomial I₁ (α₁ * β₁) -
          MvPolynomial.monomial I₂ (α₂ * β₂)).hypersurfaceLocus ∧
      IsBinomialHypersurface (hadamardProd C D) := by
  obtain ⟨hdisj, hgcd⟩ :=
    MvPolynomial.disjoint_and_gcd_eq_one_of_irreducible_monomial_sub_monomial
      hα₁ hI hdeg₁ hdeg₂ hd hirrC
  have heq : hadamardProd C D =
      (MvPolynomial.monomial I₁ (α₁ * β₁) -
        MvPolynomial.monomial I₂ (α₂ * β₂)).hypersurfaceLocus := by
    rw [hC, hD]; exact hadamardProd_binomial_hypersurfaceLocus β₁ β₂ hd hdeg₁ hdeg₂ hdisj hα₁ hα₂
  exact ⟨heq, d, I₁, I₂, α₁ * β₁, α₂ * β₂, hd, hdeg₁, hdeg₂, hI,
    mul_ne_zero hα₁ hβ₁, mul_ne_zero hα₂ hβ₂,
    MvPolynomial.irreducible_monomial_sub_monomial
      (mul_ne_zero hα₁ hβ₁) (mul_ne_zero hα₂ hβ₂) hI hdeg₁ hdeg₂ hd hdisj hgcd,
    heq⟩

/-- Over an algebraically closed field `K`, for any `1 ≤ r`, the `r`-th Hadamard power of
`Z(α₁ X^{I₁} - α₂ X^{I₂})` (`1 ≤ d`, `I₁.degree = I₂.degree = d`, disjoint supports, `α₁, α₂ ≠ 0`)
equals `Z(α₁ʳ X^{I₁} - α₂ʳ X^{I₂})`. -/
theorem hadamardPow_binomial_hypersurfaceLocus [IsAlgClosed K] {d r : ℕ}
    {I₁ I₂ : Fin (n + 1) →₀ ℕ} {α₁ α₂ : K}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hdisj : Disjoint I₁.support I₂.support) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    hadamardPow
      (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus r =
      (MvPolynomial.monomial I₁ (α₁ ^ r) -
        MvPolynomial.monomial I₂ (α₂ ^ r)).hypersurfaceLocus := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero => simp [projZariskiClosure_hypersurfaceLocus]
  | succ m ih =>
    rw [hadamardPow_succ, ih le_add_self,
      hadamardProd_binomial_hypersurfaceLocus (α₁ ^ (m + 1)) (α₂ ^ (m + 1))
        hd hdeg₁ hdeg₂ hdisj hα₁ hα₂, ← pow_succ', ← pow_succ']

/-- Over an algebraically closed field `K`, the Hadamard product of two binomial hyperplanes
`Z(aᵢ xᵢ + aⱼ xⱼ)` and `Z(bᵢ xᵢ + bⱼ xⱼ)` (`i ≠ j`, `aᵢ, aⱼ, bᵢ, bⱼ ≠ 0`) is the hyperplane
`Z((aᵢ bᵢ) xᵢ - (aⱼ bⱼ) xⱼ)`. -/
theorem hadamardProd_binomial_hyperplane [IsAlgClosed K] {i j : Fin (n + 1)} (hij : i ≠ j)
    {aᵢ aⱼ bᵢ bⱼ : K} (haᵢ : aᵢ ≠ 0) (haⱼ : aⱼ ≠ 0) (hbᵢ : bᵢ ≠ 0) (hbⱼ : bⱼ ≠ 0) :
    hadamardProd
      (MvPolynomial.C aᵢ * MvPolynomial.X i +
        MvPolynomial.C aⱼ * MvPolynomial.X j).hypersurfaceLocus
      (MvPolynomial.C bᵢ * MvPolynomial.X i +
        MvPolynomial.C bⱼ * MvPolynomial.X j).hypersurfaceLocus =
      (MvPolynomial.C (aᵢ * bᵢ) * MvPolynomial.X i -
        MvPolynomial.C (aⱼ * bⱼ) * MvPolynomial.X j).hypersurfaceLocus := by
  let I₁ : Fin (n + 1) →₀ ℕ := Finsupp.single i 1
  let I₂ : Fin (n + 1) →₀ ℕ := Finsupp.single j 1
  have hI : I₁ ≠ I₂ := fun h ↦ by
    simpa [I₁, I₂, Finsupp.single_apply, hij] using congrArg (fun x : Fin (n + 1) →₀ ℕ ↦ x i) h
  have hirr : Irreducible (MvPolynomial.monomial I₁ aᵢ - MvPolynomial.monomial I₂ (-aⱼ)) :=
    MvPolynomial.irreducible_monomial_sub_monomial haᵢ (neg_ne_zero.mpr haⱼ) hI
      (by simp [I₁]) (by simp [I₂]) le_rfl (by simp [I₁, I₂, hij]) (by simp [I₁, I₂])
  have hlin_add (c₁ c₂ : K) :
      MvPolynomial.C c₁ * MvPolynomial.X i + MvPolynomial.C c₂ * MvPolynomial.X j =
        MvPolynomial.monomial I₁ c₁ - MvPolynomial.monomial I₂ (-c₂) := by
    dsimp only [I₁, I₂]
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
      mul_one, mul_one, map_neg, sub_neg_eq_add]
  have hlin_sub :
      MvPolynomial.C (aᵢ * bᵢ) * MvPolynomial.X i -
        MvPolynomial.C (aⱼ * bⱼ) * MvPolynomial.X j =
        MvPolynomial.monomial I₁ (aᵢ * bᵢ) - MvPolynomial.monomial I₂ ((-aⱼ) * (-bⱼ)) := by
    dsimp only [I₁, I₂]
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
      mul_one, mul_one, neg_mul_neg]
  rw [hlin_sub]
  exact (isBinomialHypersurface_hadamardProd le_rfl (by simp [I₁]) (by simp [I₂]) hI
    haᵢ (neg_ne_zero.mpr haⱼ) hbᵢ (neg_ne_zero.mpr hbⱼ) hirr
    (congrArg MvPolynomial.hypersurfaceLocus (hlin_add aᵢ aⱼ))
    (congrArg MvPolynomial.hypersurfaceLocus (hlin_add bᵢ bⱼ))).1

end BinomialProducts

section ConverseCharacterization

private lemma irreducible_of_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) {x : R} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu ↦ hx.not_isUnit (by simpa using hu.map e.symm), fun a b hab ↦ ?_⟩
  have hmul : x = e.symm a * e.symm b := by simpa [map_mul] using congrArg e.symm hab
  exact (hx.isUnit_or_isUnit hmul).imp (fun ha ↦ by simpa using ha.map e)
    (fun hb ↦ by simpa using hb.map e)

private lemma degree_eq_of_isHomogeneous {K σ : Type*} [CommSemiring K] {d : ℕ}
    {f : MvPolynomial σ K} (hf : f.IsHomogeneous d) {I : σ →₀ ℕ} (hI : I ∈ f.support) :
    I.degree = d := by
  simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using
    hf (MvPolynomial.mem_support_iff.mp hI)

private lemma support_hadamardTransform_eq {K : Type*} [Field K] {n : ℕ}
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion)
    (f : MvPolynomial (Fin (n + 1)) K) :
    (hadamardTransform P f).support = f.support := by
  ext I
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_hadamardTransform]
  refine mul_ne_zero_iff_left ?_
  rw [Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (inv_ne_zero (normCoord_ne_zero hP i))

private lemma one_le_of_isProjectiveHypersurface_nonempty {K : Type*} [Field K] {n : ℕ}
    {C : Set (ℙ K (Fin (n + 1) → K))} (hC : IsProjectiveHypersurface C) (hne : C.Nonempty) :
    1 ≤ n := by
  obtain ⟨d, f, hd, hf0, hf_hom, rfl⟩ := hC
  obtain ⟨P, hP⟩ := hne
  cases n with
  | zero =>
    have hsupp_eq : ∀ I ∈ f.support, I = Finsupp.single 0 d := fun I hI ↦ by
      ext i
      rw [show i = 0 from Fin.ext (by omega), Finsupp.single_eq_same,
        ← degree_fin_one_eq_apply_zero I]
      exact degree_eq_of_isHomogeneous hf_hom hI
    obtain ⟨I₀, hI₀⟩ := MvPolynomial.support_nonempty.mpr hf0
    have hfeq : f = MvPolynomial.monomial (Finsupp.single 0 d) (f.coeff (Finsupp.single 0 d)) := by
      conv_lhs => rw [f.as_sum]
      have hsub : f.support = {Finsupp.single 0 d} :=
        Finset.Subset.antisymm (fun I hI ↦ Finset.mem_singleton.mpr (hsupp_eq I hI))
          (Finset.singleton_subset_iff.mpr (hsupp_eq I₀ hI₀ ▸ hI₀))
      rw [hsub, Finset.sum_singleton]
    have hc0 : f.coeff (Finsupp.single 0 d) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp (hsupp_eq I₀ hI₀ ▸ hI₀)
    have hev := (MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hf_hom P).mp hP
    rw [hfeq, MvPolynomial.eval_monomial, Finsupp.prod,
      Finsupp.support_single 0 (by omega : d ≠ 0), Finset.prod_singleton,
      Finsupp.single_eq_same] at hev
    obtain ⟨k, hk⟩ := Function.ne_iff.mp P.rep_ne_zero
    exact (mul_ne_zero hc0 (pow_ne_zero d ((Fin.ext (by omega) : k = 0) ▸ hk)) hev).elim
  | succ _ => omega

private lemma exists_C_mul_of_ptHadamardProd_subset {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {dg dh : ℕ} {g h : MvPolynomial (Fin (n + 1)) K}
    {P : ℙ K (Fin (n + 1) → K)} {E : Set (ℙ K (Fin (n + 1) → K))}
    (hdg : 1 ≤ dg) (hdh : 1 ≤ dh) (hg_hom : g.IsHomogeneous dg) (hh_hom : h.IsHomogeneous dh)
    (hg_irr : Irreducible g) (hh_irr : Irreducible h) (hE_eq : E = h.hypersurfaceLocus)
    (hE_closed : @IsClosed (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) E)
    (hE_irr : @IsIrreducible (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) E)
    (hE_ne_univ : E ≠ Set.univ) (hP_not : P ∉ coordHyperplaneUnion)
    (hsub : ptHadamardProd P g.hypersurfaceLocus ⊆ E) :
    ∃ μ : K, μ ≠ 0 ∧ hadamardTransform P g = MvPolynomial.C μ * h := by
  have htr_irr : Irreducible (hadamardTransform P g) := by
    rw [← hadamardTransformEquiv_apply P hP_not g]
    exact irreducible_of_ringEquiv (hadamardTransformEquiv P hP_not).toRingEquiv hg_irr
  have hPD_hyp : IsIrreducibleHypersurface (ptHadamardProd P g.hypersurfaceLocus) :=
    ⟨dg, hadamardTransform P g, hdg, isHomogeneous_hadamardTransform hg_hom, htr_irr,
      ptHadamardProd_hypersurfaceLocus_eq hP_not g⟩
  have hE_eq_PD : E = ptHadamardProd P g.hypersurfaceLocus :=
    eq_of_isIrreducibleHypersurface_subset_of_isIrreducible hPD_hyp hE_closed hE_irr hsub
      hE_ne_univ
  rw [hE_eq, ptHadamardProd_hypersurfaceLocus_eq hP_not g] at hE_eq_PD
  exact (hypersurfaceLocus_eq_iff_exists_C_mul hdh hdg hh_hom
    (isHomogeneous_hadamardTransform hg_hom) hh_irr htr_irr).mp hE_eq_PD

private lemma support_eq_pair_of_forall_hadamardTransform {K : Type*} [Field K] [IsAlgClosed K]
    {n df : ℕ} [Nontrivial (Fin (n + 1))] {f g h : MvPolynomial (Fin (n + 1)) K}
    {I₁ I₂ : Fin (n + 1) →₀ ℕ} (hdf : 1 ≤ df) (hf_hom : f.IsHomogeneous df)
    (hf_irr : Irreducible f) (hC_not : ¬ f.hypersurfaceLocus ⊆ coordHyperplaneUnion)
    (hI₁f : I₁ ∈ f.support) (hI₂f : I₂ ∈ f.support) (hI : I₁ ≠ I₂)
    (hI₁h : I₁ ∈ h.support) (hI₂g : I₂ ∈ g.support)
    (hPD : ∀ P ∈ f.hypersurfaceLocus, P ∉ coordHyperplaneUnion →
      ∃ μ : K, μ ≠ 0 ∧ hadamardTransform P g = MvPolynomial.C μ * h) :
    f.support = {I₁, I₂} := by
  classical
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  have hdeg₁ : I₁.degree = df := degree_eq_of_isHomogeneous hf_hom hI₁f
  have hdeg₂ : I₂.degree = df := degree_eq_of_isHomogeneous hf_hom hI₂f
  let B : MvPolynomial (Fin (n + 1)) K :=
    MvPolynomial.monomial I₁ (h.coeff I₁ * g.coeff I₂) -
      MvPolynomial.monomial I₂ (h.coeff I₂ * g.coeff I₁)
  have hB_hom : B.IsHomogeneous df := isHomogeneous_binomial _ _ hdeg₁ hdeg₂
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    have hc : B.coeff I₁ = 0 := by rw [h0]; simp
    simp only [B, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ↓reduceIte,
      ite_eq_right hI.symm, sub_zero] at hc
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hI₁h)
      (MvPolynomial.mem_support_iff.mp hI₂g) hc
  have hC_sub_union : f.hypersurfaceLocus ⊆ B.hypersurfaceLocus ∪ coordHyperplaneUnion :=
    fun P hPC ↦ by
      by_cases hP_in : P ∈ coordHyperplaneUnion
      · exact Or.inr hP_in
      · refine Or.inl ?_
        obtain ⟨μ, -, hPg⟩ := hPD P hPC hP_in
        have hrel (I : Fin (n + 1) →₀ ℕ) :
            g.coeff I = μ * h.coeff I * (I.prod fun k e ↦ normCoord P k ^ e) := by
          have hev_nz : MvPolynomial.eval (normCoord P) (MvPolynomial.monomial I 1) ≠ 0 := by
            rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
            exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (normCoord_ne_zero hP_in k)
          have hc := congrArg (fun p : MvPolynomial (Fin (n + 1)) K ↦ p.coeff I) hPg
          rw [coeff_hadamardTransform_div, MvPolynomial.coeff_C_mul] at hc
          simpa [MvPolynomial.eval_monomial] using (div_eq_iff hev_nz).mp hc
        rw [← mk_normCoord hP_in, MvPolynomial.mk_mem_hypersurfaceLocus_iff hB_hom]
        simp only [B, map_sub, MvPolynomial.eval_monomial, hrel I₁, hrel I₂]; ring
  have hC_sub_B : f.hypersurfaceLocus ⊆ B.hypersurfaceLocus :=
    ((isPreirreducible_iff_isClosed_union_isClosed.mp
      (isIrreducible_projZariski_hypersurfaceLocus hdf hf_hom hf_irr).isPreirreducible)
      B.hypersurfaceLocus coordHyperplaneUnion
      (isClosed_projZariski_hypersurfaceLocus B) isClosed_projZariski_coordHyperplaneUnion
      hC_sub_union).resolve_right hC_not
  obtain ⟨q, hBq⟩ := (hypersurfaceLocus_subset_iff_dvd hdf hf_hom hf_irr hdf hB_hom).mp hC_sub_B
  have hq0 : q ≠ 0 := fun h0 ↦ hB_ne (by simp [hBq, h0])
  have hq_deg : q.totalDegree = 0 := by
    have htd := congrArg MvPolynomial.totalDegree hBq
    rw [hB_hom.totalDegree hB_ne, MvPolynomial.totalDegree_mul_of_isDomain hf_irr.ne_zero hq0,
      hf_hom.totalDegree hf_irr.ne_zero] at htd; omega
  let c₀ : K := q.coeff 0
  have hq_C : q = MvPolynomial.C c₀ := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq_deg
  have hqc_ne : c₀ ≠ 0 := fun hc0 ↦ hq0 (by rw [hq_C, hc0, map_zero])
  have hBq' : B = MvPolynomial.C c₀ * f := by rw [hBq, hq_C, mul_comm]
  refine Finset.Subset.antisymm (fun I hI ↦ ?_) (fun I hI ↦ ?_)
  · have hIB : B.coeff I ≠ 0 := by
      rw [hBq', MvPolynomial.coeff_C_mul]
      exact mul_ne_zero hqc_ne (MvPolynomial.mem_support_iff.mp hI)
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hIB (by simp [B, MvPolynomial.coeff_monomial, Ne.symm hnot.1, Ne.symm hnot.2])
  · rcases Finset.mem_insert.mp hI with rfl | hI'
    · exact hI₁f
    · exact Finset.mem_singleton.mp hI' ▸ hI₂f

/-- **Converse characterization of hypersurface Hadamard products.** Over an algebraically closed
field `K`, if `C, D ⊆ ℙ K (Fin (n + 1) → K)` are irreducible projective hypersurfaces not
contained in `coordHyperplaneUnion` whose Hadamard product `C ⋆ D` is a projective hypersurface,
then `C` and `D` are binomial hypersurfaces sharing a common pair of distinct positive-degree
exponent tuples `I₁, I₂`, and `C ⋆ D = Z((α₁ β₁) X^{I₁} - (α₂ β₂) X^{I₂})`. -/
theorem exists_binomial_of_isProjectiveHypersurface_hadamardProd
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {C D : Set (ℙ K (Fin (n + 1) → K))}
    (hC : IsIrreducibleHypersurface C) (hD : IsIrreducibleHypersurface D)
    (hC_not : ¬ C ⊆ coordHyperplaneUnion) (hD_not : ¬ D ⊆ coordHyperplaneUnion)
    (hCD : IsProjectiveHypersurface (hadamardProd C D)) :
    ∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (α₁ α₂ β₁ β₂ : K),
      1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧
        α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ β₁ ≠ 0 ∧ β₂ ≠ 0 ∧
        Irreducible (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂) ∧
        Irreducible (MvPolynomial.monomial I₁ β₁ - MvPolynomial.monomial I₂ β₂) ∧
        C = (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus ∧
        D = (MvPolynomial.monomial I₁ β₁ - MvPolynomial.monomial I₂ β₂).hypersurfaceLocus ∧
        hadamardProd C D =
          (MvPolynomial.monomial I₁ (α₁ * β₁) -
            MvPolynomial.monomial I₂ (α₂ * β₂)).hypersurfaceLocus := by
  classical
  obtain ⟨P₀, hP₀C, hP₀_not⟩ := Set.not_subset.mp hC_not
  obtain ⟨Q₀, hQ₀D, hQ₀_not⟩ := Set.not_subset.mp hD_not
  have hn : 1 ≤ n := one_le_of_isProjectiveHypersurface_nonempty
    hC.isProjectiveHypersurface ⟨P₀, hP₀C⟩
  have : Nontrivial (Fin (n + 1)) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  let E := hadamardProd C D
  have hE_ne : E.Nonempty := ⟨hadamardPt P₀ Q₀
    (hadamardDefined_of_notMem_coordHyperplaneUnion_left hP₀_not Q₀),
    hadamardPt_mem_hadamardProd hP₀C hQ₀D _⟩
  have hE_irr_top :
      @IsIrreducible (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) E :=
    isIrreducible_projZariski_hadamardProd hC.isIrreducible_projZariski
      hD.isIrreducible_projZariski hE_ne
  obtain ⟨df, f, hdf, hf_hom, hf_irr, hC_eq⟩ := hC
  obtain ⟨dg, g, hdg, hg_hom, hg_irr, hD_eq⟩ := hD
  obtain ⟨dh, h, hdh, hh_hom, hh_irr, hE_eq⟩ :=
    isIrreducibleHypersurface_of_isProjectiveHypersurface_of_isIrreducible hCD hE_irr_top
  have hE_ne_univ : E ≠ Set.univ := fun huniv ↦ hh_irr.ne_zero <| Ideal.span_singleton_eq_bot.mp <|
    by
      have hu : hadamardProd C D = Set.univ := huniv
      rw [← projVanishingIdeal_hypersurfaceLocus_eq_span hdh hh_hom hh_irr, ← hE_eq, hu,
        projVanishingIdeal_univ]
  have hPD_eq_E : ∀ P ∈ f.hypersurfaceLocus, P ∉ coordHyperplaneUnion →
      ∃ μ : K, μ ≠ 0 ∧ hadamardTransform P g = MvPolynomial.C μ * h := fun P hPC hP_not ↦
    exists_C_mul_of_ptHadamardProd_subset hdg hdh hg_hom hh_hom hg_irr hh_irr hE_eq
      (isClosed_projZariski_hadamardProd C D) hE_irr_top hE_ne_univ hP_not
      (by
        rw [← hD_eq, ptHadamardProd_def]
        exact hadamardProd_mono (Set.singleton_subset_iff.mpr (hC_eq.symm ▸ hPC)) Subset.rfl)
  obtain ⟨μ₀, hμ₀, hP₀g⟩ := hPD_eq_E P₀ (hC_eq ▸ hP₀C) hP₀_not
  obtain ⟨ν₀, hν₀, hQ₀f⟩ := exists_C_mul_of_ptHadamardProd_subset hdf hdh hf_hom hh_hom hf_irr
    hh_irr hE_eq (isClosed_projZariski_hadamardProd C D) hE_irr_top hE_ne_univ hQ₀_not
    (by rw [← hC_eq, ptHadamardProd_def, hadamardProd_comm]
        exact hadamardProd_mono Subset.rfl (Set.singleton_subset_iff.mpr hQ₀D))
  have hsupp_C_mul {p q : MvPolynomial (Fin (n + 1)) K} {c : K} (hc : c ≠ 0)
      (hpq : p = MvPolynomial.C c * q) : p.support = q.support := by
    ext I
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, hpq,
      MvPolynomial.coeff_C_mul, mul_ne_zero_iff_left hc]
  have hg_supp : g.support = h.support :=
    (support_hadamardTransform_eq hP₀_not g).symm.trans (hsupp_C_mul hμ₀ hP₀g)
  have hf_supp : f.support = h.support :=
    (support_hadamardTransform_eq hQ₀_not f).symm.trans (hsupp_C_mul hν₀ hQ₀f)
  have hcard_ge : 2 ≤ f.support.card := by
    by_contra hlt
    have hpos : 1 ≤ f.support.card :=
      Finset.one_le_card.mpr (MvPolynomial.support_nonempty.mpr hf_irr.ne_zero)
    obtain ⟨I₀, hI₀⟩ := Finset.card_eq_one.mp (by omega : f.support.card = 1)
    have hfeq : f = MvPolynomial.monomial I₀ (f.coeff I₀) := by
      conv_lhs => rw [f.as_sum, hI₀, Finset.sum_singleton]
    have hc0 : f.coeff I₀ ≠ 0 :=
      MvPolynomial.mem_support_iff.mp (hI₀ ▸ Finset.mem_singleton_self I₀)
    have hev := (MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hf_hom P₀).mp (hC_eq ▸ hP₀C)
    rw [hfeq, MvPolynomial.eval_monomial, Finsupp.prod] at hev
    exact mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun k _ ↦
      pow_ne_zero _ (notMem_coordHyperplaneUnion_iff.mp hP₀_not k)) hev
  obtain ⟨I₁, I₂, hI₁f, hI₂f, hI⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < f.support.card)
  have hI₁h : I₁ ∈ h.support := hf_supp ▸ hI₁f
  have hI₁g : I₁ ∈ g.support := hg_supp.symm ▸ hI₁h
  have hI₂g : I₂ ∈ g.support := hg_supp.symm ▸ (hf_supp ▸ hI₂f)
  have hf_supp_pair : f.support = {I₁, I₂} :=
    support_eq_pair_of_forall_hadamardTransform hdf hf_hom hf_irr (hC_eq ▸ hC_not)
      hI₁f hI₂f hI hI₁h hI₂g hPD_eq_E
  have hg_supp_pair : g.support = {I₁, I₂} := hg_supp.trans (hf_supp.symm.trans hf_supp_pair)
  have hbin_eq (p : MvPolynomial (Fin (n + 1)) K) (hp : p.support = {I₁, I₂}) :
      p = MvPolynomial.monomial I₁ (p.coeff I₁) - MvPolynomial.monomial I₂ (-p.coeff I₂) := by
    conv_lhs => rw [p.as_sum, hp, Finset.sum_pair hI]
    rw [map_neg, sub_neg_eq_add]
  have hf_bin := hbin_eq f hf_supp_pair
  have hg_bin := hbin_eq g hg_supp_pair
  have hdeg₁ : I₁.degree = df := degree_eq_of_isHomogeneous hf_hom hI₁f
  have hdeg₂ : I₂.degree = df := degree_eq_of_isHomogeneous hf_hom hI₂f
  have hα₁ : f.coeff I₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hI₁f
  have hα₂ : -f.coeff I₂ ≠ 0 := neg_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hI₂f)
  have hβ₁ : g.coeff I₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hI₁g
  have hβ₂ : -g.coeff I₂ ≠ 0 := neg_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hI₂g)
  have hirr_f : Irreducible
      (MvPolynomial.monomial I₁ (f.coeff I₁) - MvPolynomial.monomial I₂ (-f.coeff I₂)) :=
    hf_bin ▸ hf_irr
  have hC_bin := hC_eq.trans (congrArg MvPolynomial.hypersurfaceLocus hf_bin)
  have hD_bin := hD_eq.trans (congrArg MvPolynomial.hypersurfaceLocus hg_bin)
  exact ⟨df, I₁, I₂, f.coeff I₁, -f.coeff I₂, g.coeff I₁, -g.coeff I₂,
    hdf, hdeg₁, hdeg₂, hI, hα₁, hα₂, hβ₁, hβ₂, hirr_f, hg_bin ▸ hg_irr, hC_bin, hD_bin,
    (isBinomialHypersurface_hadamardProd hdf hdeg₁ hdeg₂ hI hα₁ hα₂ hβ₁ hβ₂ hirr_f hC_bin hD_bin).1⟩

/-- Over an algebraically closed field `K`, if `C, D ⊆ ℙ K (Fin (n + 1) → K)` are irreducible
projective hypersurfaces not contained in `coordHyperplaneUnion` whose Hadamard product `C ⋆ D` is
a projective hypersurface, then `C`, `D`, and `C ⋆ D` are all binomial hypersurfaces. -/
theorem isBinomialHypersurface_of_isProjectiveHypersurface_hadamardProd
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {C D : Set (ℙ K (Fin (n + 1) → K))}
    (hC : IsIrreducibleHypersurface C) (hD : IsIrreducibleHypersurface D)
    (hC_not : ¬ C ⊆ coordHyperplaneUnion) (hD_not : ¬ D ⊆ coordHyperplaneUnion)
    (hCD : IsProjectiveHypersurface (hadamardProd C D)) :
    IsBinomialHypersurface C ∧ IsBinomialHypersurface D ∧
      IsBinomialHypersurface (hadamardProd C D) := by
  obtain ⟨d, I₁, I₂, α₁, α₂, β₁, β₂, hd, hdeg₁, hdeg₂, hI, hα₁, hα₂, hβ₁, hβ₂,
    hirrC, hirrD, hC_eq, hD_eq, -⟩ :=
    exists_binomial_of_isProjectiveHypersurface_hadamardProd hC hD hC_not hD_not hCD
  exact ⟨⟨d, I₁, I₂, α₁, α₂, hd, hdeg₁, hdeg₂, hI, hα₁, hα₂, hirrC, hC_eq⟩,
    ⟨d, I₁, I₂, β₁, β₂, hd, hdeg₁, hdeg₂, hI, hβ₁, hβ₂, hirrD, hD_eq⟩,
    (isBinomialHypersurface_hadamardProd hd hdeg₁ hdeg₂ hI hα₁ hα₂ hβ₁ hβ₂ hirrC hC_eq hD_eq).2⟩

/-- Coordinate-stratum form of `exists_binomial_of_isProjectiveHypersurface_hadamardProd`: for
`1 ≤ n` over an algebraically closed field `K`, if `C, D` are irreducible projective hypersurfaces
not contained in `Δ_{n - 1}` and `C ⋆ D` is a projective hypersurface, then `C` and `D` are
binomial hypersurfaces sharing the same exponent tuples and
`C ⋆ D = Z((α₁ β₁) X^{I₁} - (α₂ β₂) X^{I₂})`. -/
theorem exists_binomial_of_isProjectiveHypersurface_hadamardProd_coordStratum
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 1 ≤ n)
    {C D : Set (ℙ K (Fin (n + 1) → K))}
    (hC : IsIrreducibleHypersurface C) (hD : IsIrreducibleHypersurface D)
    (hC_not : ¬ C ⊆ coordStratum (n - 1)) (hD_not : ¬ D ⊆ coordStratum (n - 1))
    (hCD : IsProjectiveHypersurface (hadamardProd C D)) :
    ∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (α₁ α₂ β₁ β₂ : K),
      1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧
        α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ β₁ ≠ 0 ∧ β₂ ≠ 0 ∧
        Irreducible (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂) ∧
        Irreducible (MvPolynomial.monomial I₁ β₁ - MvPolynomial.monomial I₂ β₂) ∧
        C = (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus ∧
        D = (MvPolynomial.monomial I₁ β₁ - MvPolynomial.monomial I₂ β₂).hypersurfaceLocus ∧
        hadamardProd C D =
          (MvPolynomial.monomial I₁ (α₁ * β₁) -
            MvPolynomial.monomial I₂ (α₂ * β₂)).hypersurfaceLocus := by
  rw [coordStratum_sub_one_eq_coordHyperplaneUnion hn] at hC_not hD_not
  exact exists_binomial_of_isProjectiveHypersurface_hadamardProd hC hD hC_not hD_not hCD

end ConverseCharacterization

end Papers.arxiv_2109_09548
