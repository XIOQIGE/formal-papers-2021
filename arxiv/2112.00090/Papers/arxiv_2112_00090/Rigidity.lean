module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Máté Matolcsi, Mihály Weiner, "A rigidity
   property of complete systems of mutually unbiased bases", arXiv:2112.00090 (v1),
   https://arxiv.org/abs/2112.00090, DOI: https://doi.org/10.1142/S1230161221500128. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00090.GramAndGraph
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Rigidity of Complete Systems of Mutually Unbiased Bases

Formalizes the main rigidity theorem of Matolcsi and Weiner (`arXiv:2112.00090v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main declarations

- `Papers.arxiv_2112_00090.adjMatrix_orthogonalityGraph_eq`: the adjacency matrix identity
  `A = (d - 1) I - d K̃` relating `orthogonalityGraph b` and `hsGramMatrix b`.
- `Papers.arxiv_2112_00090.trace_adjMatrix_cube_eq`: exact trace formula
  `Tr(A^3) = n (d - 1) (d - 2)` counting ordered triangles in `orthogonalityGraph b`.
- `Papers.arxiv_2112_00090.isRegularOfDegree_orthogonalityGraph`: `(d - 1)`-regularity of
  `orthogonalityGraph b`.
- `Papers.arxiv_2112_00090.orthogonalityGraphIsoDisjointCompleteUnion`: graph isomorphism between
  `orthogonalityGraph b` and `SimpleGraph.disjointUnion` of `d + 1` copies of
  `SimpleGraph.completeGraph (Fin d)`.
- `Papers.arxiv_2112_00090.exists_completeMUB_of_ortho_or_unbiased_sq`,
  `Papers.arxiv_2112_00090.exists_completeMUB_of_ortho_or_unbiased`,
  `Papers.arxiv_2112_00090.exists_completeMUB_orthonormalBasis_sq`,
  `Papers.arxiv_2112_00090.exists_completeMUB_orthonormalBasis`: main rigidity theorems showing
  that `n = d(d + 1)` unit vectors in `ℂ^d` whose distinct pairs are orthogonal or unbiased can be
  partitioned into `d + 1` mutually unbiased orthonormal bases.

## Source correspondence

- `main.tex` (`arXiv:2112.00090v1`):
  - Section 2 (definition of `A := (d - 1)I - d K̃`): `adjMatrix_orthogonalityGraph_eq`.
  - Section 2: `isRegularOfDegree_orthogonalityGraph`, `trace_adjMatrix_cube_eq`,
    `orthogonalityGraphIsoDisjointCompleteUnion`, `exists_completeMUB_of_ortho_or_unbiased_sq`,
    `exists_completeMUB_of_ortho_or_unbiased`, `exists_completeMUB_orthonormalBasis_sq`,
    `exists_completeMUB_orthonormalBasis`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2112_00090

private lemma disjointUnion_completeGraph_adj (m d : ℕ) (x y : Σ _ : Fin m, Fin d) :
    (SimpleGraph.disjointUnion (fun _ : Fin m ↦ SimpleGraph.completeGraph (Fin d))).Adj x y ↔
      x.1 = y.1 ∧ x.2 ≠ y.2 := by
  rw [SimpleGraph.disjointUnion_adj]
  constructor
  · rintro ⟨h, hadj⟩
    cases x with
    | mk i u =>
      cases y with
      | mk j v =>
        dsimp at h hadj ⊢
        subst h
        exact ⟨rfl, hadj⟩
  · rintro ⟨h, hne⟩
    cases x with
    | mk i u =>
      cases y with
      | mk j v =>
        dsimp at h hne ⊢
        subst h
        exact ⟨rfl, hne⟩

/-- For `0 < d` and unit vectors `b : Fin n → ℂ^d` whose distinct-index inner-product squared
moduli lie in `{0, 1 / d}`, the adjacency matrix of `orthogonalityGraph b` satisfies
`A = (d - 1) I - d K̃`. -/
theorem adjMatrix_orthogonalityGraph_eq {d n : ℕ} (hd : 0 < d)
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹)
    [DecidableRel (orthogonalityGraph b).Adj] :
    (orthogonalityGraph b).adjMatrix ℂ =
      ((d : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (d : ℂ) • hsGramMatrix b := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext j k
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hsGramMatrix_apply_of_unit hd b hb]
  rw [SimpleGraph.adjMatrix_apply]
  by_cases hjk : j = k
  · subst hjk
    simp [hb j]
    field_simp
    ring
  · by_cases hadj : (orthogonalityGraph b).Adj j k
    · have h0 : inner ℂ (b j) (b k) = 0 := (orthogonalityGraph_adj b j k).mp hadj |>.2
      simp only [hadj, ↓reduceIte, hjk, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_sub, Complex.ofReal_neg, Complex.ofReal_inv,
        Complex.ofReal_natCast]
      field_simp
      ring
    · have hne0 : inner ℂ (b j) (b k) ≠ 0 :=
        fun hz ↦ hadj ((orthogonalityGraph_adj b j k).mpr ⟨hjk, hz⟩)
      rcases hpair j k hjk with h0 | hinv
      · exfalso
        exact hne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      · simp [hjk, hinv, hne0]

private lemma adjMatrix_sq_of_proj {n : ℕ} (d : ℕ) (P A : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * P = P)
    (hA : A = ((d : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (d : ℂ) • P) :
    A * A = ((d : ℂ) - 2) • A + ((d : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [hA]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hP]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- For `0 < d`, `n = d(d + 1)`, and unit vectors `b : Fin n → ℂ^d` whose distinct pairs are
orthogonal or unbiased, the trace of the cubed adjacency matrix of `orthogonalityGraph b` is
`n * (d - 1) * (d - 2)`. -/
theorem trace_adjMatrix_cube_eq {d n : ℕ} (hd : 0 < d) (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹)
    [DecidableRel (orthogonalityGraph b).Adj] :
    Matrix.trace ((orthogonalityGraph b).adjMatrix ℕ ^ 3) = n * (d - 1) * (d - 2) := by
  obtain ⟨_, hproj, _⟩ :=
    orthogonalityEdgeCount_eq_and_hsGramMatrix_proj_of_sq hd hn b hb hpair
  let P := hsGramMatrix b
  let A := (orthogonalityGraph b).adjMatrix ℂ
  have hA : A = ((d : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (d : ℂ) • P :=
    adjMatrix_orthogonalityGraph_eq hd b hb hpair
  have hA2 : A * A = ((d : ℂ) - 2) • A + ((d : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
    adjMatrix_sq_of_proj d P A hproj.isIdempotentElem.eq hA
  have hA3 : A ^ 3 = ((d : ℂ) - 2) • (A * A) + ((d : ℂ) - 1) • A := by
    calc
      A ^ 3 = (A * A) * A := pow_three' A
      _ = (((d : ℂ) - 2) • A + ((d : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ)) * A := by
          rw [hA2]
      _ = ((d : ℂ) - 2) • (A * A) + ((d : ℂ) - 1) • A := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  have htrA : Matrix.trace A = 0 := SimpleGraph.trace_adjMatrix ℂ (orthogonalityGraph b)
  have htrA2 : Matrix.trace (A * A) = ((d : ℂ) - 1) * (n : ℂ) := by
    rw [hA2, Matrix.trace_add, Matrix.trace_smul, htrA, smul_zero, zero_add,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have htrA3C : Matrix.trace (A ^ 3) = (n : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) - 2) := by
    rw [hA3, Matrix.trace_add, Matrix.trace_smul, htrA2, Matrix.trace_smul, htrA, smul_zero,
      add_zero, smul_eq_mul]
    ring
  have hmap : (orthogonalityGraph b).adjMatrix ℂ =
      ((orthogonalityGraph b).adjMatrix ℕ).map Nat.cast := by
    ext j k
    simp only [SimpleGraph.adjMatrix_apply, Matrix.map_apply]
    split_ifs <;> simp
  have htr_cast : ((Matrix.trace ((orthogonalityGraph b).adjMatrix ℕ ^ 3) : ℕ) : ℂ) =
      Matrix.trace (A ^ 3) := by
    change ((Matrix.trace ((orthogonalityGraph b).adjMatrix ℕ ^ 3) : ℕ) : ℂ) =
      Matrix.trace ((orthogonalityGraph b).adjMatrix ℂ ^ 3)
    rw [hmap]
    simp only [Matrix.trace, Matrix.diag, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [pow_three', Matrix.mul_apply]
  rw [htrA3C] at htr_cast
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · obtain rfl : d = 1 := hd1.symm
    simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, Nat.cast_eq_zero] at htr_cast
    rw [htr_cast]
    simp
  · have hcast_rhs :
        (n : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) - 2) = (((n * (d - 1) * (d - 2) : ℕ) : ℂ)) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d)]
      ring
    rw [hcast_rhs] at htr_cast
    exact Nat.cast_injective htr_cast

/-- For `0 < d`, `n = d(d + 1)`, and unit vectors `b : Fin n → ℂ^d` whose distinct pairs are
orthogonal or unbiased, `orthogonalityGraph b` is `(d - 1)`-regular. -/
theorem isRegularOfDegree_orthogonalityGraph {d n : ℕ} (hd : 0 < d) (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹)
    [DecidableRel (orthogonalityGraph b).Adj] :
    (orthogonalityGraph b).IsRegularOfDegree (d - 1) := by
  obtain ⟨hedge, hproj, _⟩ :=
    orthogonalityEdgeCount_eq_and_hsGramMatrix_proj_of_sq hd hn b hb hpair
  let P := hsGramMatrix b
  let A := (orthogonalityGraph b).adjMatrix ℂ
  have hA : A = ((d : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (d : ℂ) • P :=
    adjMatrix_orthogonalityGraph_eq hd b hb hpair
  let ones : Fin n → ℂ := fun _ ↦ 1
  let u : Fin n → ℂ := P *ᵥ ones
  have hdeg_eq : ∀ j : Fin n, ((orthogonalityGraph b).degree j : ℂ) =
      (d : ℂ) - 1 - (d : ℂ) * u j := by
    intro j
    have h1 : (A *ᵥ ones) j = ((orthogonalityGraph b).degree j : ℂ) := by
      change ((orthogonalityGraph b).adjMatrix ℂ *ᵥ Function.const _ (1 : ℂ)) j =
        ((orthogonalityGraph b).degree j : ℂ)
      rw [SimpleGraph.adjMatrix_mulVec_const_apply, mul_one]
    have h2 : (A *ᵥ ones) j = (d : ℂ) - 1 - (d : ℂ) * u j := by
      rw [hA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp [ones, u, smul_eq_mul]
    exact h1.symm.trans h2
  have hsum_degN : ∑ j : Fin n, (orthogonalityGraph b).degree j = n * (d - 1) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← orthogonalityEdgeCount_eq_card_edgeFinset b,
      hedge, Nat.choose_two_right]
    have heven : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
    calc
      2 * ((d + 1) * (d * (d - 1) / 2))
        = (d + 1) * (2 * (d * (d - 1) / 2)) := by ring
      _ = (d + 1) * (d * (d - 1)) := by rw [Nat.mul_div_cancel' heven]
      _ = n * (d - 1) := by rw [hn]; ring
  have hsum_degC : ∑ j : Fin n, ((orthogonalityGraph b).degree j : ℂ) =
      (n : ℂ) * ((d : ℂ) - 1) := by
    have hcast : ((∑ j : Fin n, (orthogonalityGraph b).degree j : ℕ) : ℂ) =
        (((n * (d - 1) : ℕ) : ℂ)) :=
      congr_arg Nat.cast hsum_degN
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt hd)] at hcast
    exact hcast
  have hsum_u : ∑ j : Fin n, u j = 0 := by
    have hsum1 : ∑ j : Fin n, ((orthogonalityGraph b).degree j : ℂ) =
        (n : ℂ) * ((d : ℂ) - 1) - (d : ℂ) * ∑ j : Fin n, u j := by
      simp_rw [hdeg_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hsum_degC] at hsum1
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hmul0 : (d : ℂ) * ∑ j : Fin n, u j = 0 := by
      calc
        (d : ℂ) * ∑ j : Fin n, u j
          = (n : ℂ) * ((d : ℂ) - 1) -
              ((n : ℂ) * ((d : ℂ) - 1) - (d : ℂ) * ∑ j : Fin n, u j) := by ring
        _ = 0 := sub_eq_zero.mpr hsum1
    exact (mul_eq_zero.mp hmul0).resolve_left hd0
  have hquad : ∑ j : Fin n, ((‖u j‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have hterm : ∀ j : Fin n, ((‖u j‖ ^ 2 : ℝ) : ℂ) = star (u j) * u j := by
      intro j
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    change star u ⬝ᵥ u = 0
    have hstar_ones : star ones = ones := by
      ext j
      simp [ones]
    have hP_herm : Pᴴ = P := Matrix.isHermitian_iff_isSelfAdjoint.mpr hproj.isSelfAdjoint
    have hP_idem : P * P = P := hproj.isIdempotentElem.eq
    calc
      star u ⬝ᵥ u
        = star (P *ᵥ ones) ⬝ᵥ (P *ᵥ ones) := rfl
      _ = (star ones ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ ones) := by rw [Matrix.star_mulVec]
      _ = (ones ᵥ* P) ⬝ᵥ (P *ᵥ ones) := by rw [hstar_ones, hP_herm]
      _ = ones ⬝ᵥ (P *ᵥ (P *ᵥ ones)) := (Matrix.dotProduct_mulVec ones P (P *ᵥ ones)).symm
      _ = ones ⬝ᵥ ((P * P) *ᵥ ones) := by rw [Matrix.mulVec_mulVec]
      _ = ones ⬝ᵥ u := by rw [hP_idem]
      _ = ∑ j : Fin n, u j := by simp [dotProduct, ones]
      _ = 0 := hsum_u
  have hquadR : ∑ j : Fin n, ‖u j‖ ^ 2 = 0 := by
    have hre := congr_arg Complex.re hquad
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using hre
  have hu0 : ∀ j : Fin n, u j = 0 := by
    intro j
    have hj : ‖u j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (‖u k‖)).mp hquadR j
        (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  intro j
  have hdegC := hdeg_eq j
  rw [hu0 j, mul_zero, sub_zero] at hdegC
  have hcast : (((orthogonalityGraph b).degree j : ℕ) : ℂ) = (((d - 1 : ℕ) : ℂ)) := by
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt hd)]
    exact hdegC
  exact Nat.cast_injective hcast

private lemma adj_trans_of_ortho_or_unbiased {d n : ℕ} (hd : 0 < d) (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹)
    {i j k : Fin n} (hij : (orthogonalityGraph b).Adj i j)
    (hjk : (orthogonalityGraph b).Adj j k) (hik : i ≠ k) :
    (orthogonalityGraph b).Adj i k := by
  classical
  set G := orthogonalityGraph b
  have hreg : G.IsRegularOfDegree (d - 1) :=
    isRegularOfDegree_orthogonalityGraph hd hn b hb hpair
  have htr : Matrix.trace (G.adjMatrix ℕ ^ 3) = n * (d - 1) * (d - 2) :=
    trace_adjMatrix_cube_eq hd hn b hb hpair
  let diagEmb : Fin n ↪ Fin n × Fin n := ⟨fun u ↦ (u, u), fun u₁ u₂ h ↦ (Prod.ext_iff.mp h).1⟩
  let T : Fin n → Finset (Fin n × Fin n) := fun v ↦
    (G.neighborFinset v ×ˢ G.neighborFinset v).filter fun p ↦ G.Adj p.1 p.2
  let D : Fin n → Finset (Fin n × Fin n) := fun v ↦ (G.neighborFinset v).map diagEmb
  have hT_sub : ∀ v : Fin n, T v ⊆ G.neighborFinset v ×ˢ G.neighborFinset v :=
    fun v ↦ Finset.filter_subset _ _
  have hD_sub : ∀ v : Fin n, D v ⊆ G.neighborFinset v ×ˢ G.neighborFinset v := by
    intro v p hp
    rcases Finset.mem_map.mp hp with ⟨u, hu, rfl⟩
    exact Finset.mem_product.mpr ⟨hu, hu⟩
  have hdisj : ∀ v : Fin n, Disjoint (T v) (D v) := by
    intro v
    rw [Finset.disjoint_left]
    intro p hpT hpD
    have hadj_p : G.Adj p.1 p.2 := (Finset.mem_filter.mp hpT).2
    rcases Finset.mem_map.mp hpD with ⟨u, _, rfl⟩
    exact G.loopless.irrefl u hadj_p
  have hle : ∀ v ∈ (Finset.univ : Finset (Fin n)), #(T v) + (d - 1) ≤ (d - 1) * (d - 1) := by
    intro v _
    have hcard_union : #(T v ∪ D v) ≤ #(G.neighborFinset v ×ˢ G.neighborFinset v) :=
      Finset.card_le_card (Finset.union_subset (hT_sub v) (hD_sub v))
    rw [Finset.card_union_of_disjoint (hdisj v), Finset.card_map, Finset.card_product,
      G.card_neighborFinset_eq_degree, hreg v] at hcard_union
    exact hcard_union
  have hT_eq : ∀ v : Fin n, #(T v) = (G.adjMatrix ℕ ^ 3) v v := by
    intro v
    have hpow : (G.adjMatrix ℕ ^ 3) v v =
        ((G.adjMatrix ℕ * G.adjMatrix ℕ) * G.adjMatrix ℕ) v v := by
      rw [pow_three']
    rw [hpow, SimpleGraph.mul_adjMatrix_apply]
    have hrow : ∀ w : Fin n, (G.adjMatrix ℕ * G.adjMatrix ℕ) v w =
        ∑ u ∈ G.neighborFinset v, if G.Adj u w then 1 else 0 := by
      intro w
      rw [SimpleGraph.adjMatrix_mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [SimpleGraph.adjMatrix_apply]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    have hprod : ∑ u ∈ G.neighborFinset v, ∑ w ∈ G.neighborFinset v, (if G.Adj u w then 1 else 0) =
        ∑ p ∈ G.neighborFinset v ×ˢ G.neighborFinset v, (if G.Adj p.1 p.2 then 1 else 0) :=
      (Finset.sum_product (G.neighborFinset v) (G.neighborFinset v)
        (fun p : Fin n × Fin n ↦ if G.Adj p.1 p.2 then 1 else 0)).symm
    rw [hprod, ← Finset.card_filter]
  have harith : (d - 1) * (d - 2) + (d - 1) = (d - 1) * (d - 1) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
    · obtain rfl : d = 1 := hd1.symm
      simp
    · have hd2_le : 2 ≤ d := hd2
      zify [Nat.succ_le_of_lt hd, hd2_le]
      ring
  have hsum_eq : ∑ v ∈ (Finset.univ : Finset (Fin n)), (#(T v) + (d - 1)) =
      ∑ _v ∈ (Finset.univ : Finset (Fin n)), (d - 1) * (d - 1) := by
    rw [Finset.sum_add_distrib]
    have hsumT : ∑ v ∈ (Finset.univ : Finset (Fin n)), #(T v) = n * (d - 1) * (d - 2) := by
      calc
        ∑ v ∈ (Finset.univ : Finset (Fin n)), #(T v)
          = Matrix.trace (G.adjMatrix ℕ ^ 3) := by
              simp only [Matrix.trace, Matrix.diag]
              exact Finset.sum_congr rfl fun v _ ↦ hT_eq v
        _ = n * (d - 1) * (d - 2) := htr
    rw [hsumT]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc
      n * (d - 1) * (d - 2) + n * (d - 1)
        = n * ((d - 1) * (d - 2) + (d - 1)) := by ring
      _ = n * ((d - 1) * (d - 1)) := by rw [harith]
  have hsat := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq j (Finset.mem_univ j)
  have hunion_eq : T j ∪ D j = G.neighborFinset j ×ˢ G.neighborFinset j := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset (hT_sub j) (hD_sub j)) ?_
    rw [Finset.card_union_of_disjoint (hdisj j), Finset.card_map, Finset.card_product,
      G.card_neighborFinset_eq_degree, hreg j]
    omega
  have hi_mem : i ∈ G.neighborFinset j := (G.mem_neighborFinset j i).mpr hij.symm
  have hk_mem : k ∈ G.neighborFinset j := (G.mem_neighborFinset j k).mpr hjk
  have hik_mem : (i, k) ∈ T j ∪ D j := by
    rw [hunion_eq]
    exact Finset.mem_product.mpr ⟨hi_mem, hk_mem⟩
  rcases Finset.mem_union.mp hik_mem with hikT | hikD
  · exact (Finset.mem_filter.mp hikT).2
  · exfalso
    rcases Finset.mem_map.mp hikD with ⟨u, _, hu⟩
    have h1 : u = i := (Prod.ext_iff.mp hu).1
    have h2 : u = k := (Prod.ext_iff.mp hu).2
    exact hik (h1.symm.trans h2)

/-- **Graph structure theorem**: for `n = d(d + 1)` unit vectors in `ℂ^d` whose distinct pairs are
orthogonal or unbiased, `orthogonalityGraph b` is isomorphic to `SimpleGraph.disjointUnion` of
`d + 1` complete graphs on `Fin d`. -/
noncomputable def orthogonalityGraphIsoDisjointCompleteUnion {d n : ℕ} (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹) :
    orthogonalityGraph b ≃g
      SimpleGraph.disjointUnion (fun _ : Fin (d + 1) ↦ SimpleGraph.completeGraph (Fin d)) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) (Σ _ : Fin (0 + 1), Fin 0), fun {u} ↦ Fin.elim0 u⟩
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    set G := orthogonalityGraph b
    have hreg : G.IsRegularOfDegree (d - 1) :=
      isRegularOfDegree_orthogonalityGraph hd hn b hb hpair
    let r : Fin n → Fin n → Prop := fun j k ↦ j = k ∨ G.Adj j k
    have hr_equiv : Equivalence r :=
      { refl := fun j ↦ Or.inl rfl
        symm := fun {j k} h ↦ by
          rcases h with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr hadj.symm
        trans := fun {i j k} hij hjk ↦ by
          rcases hij with rfl | hij'
          · exact hjk
          · rcases hjk with rfl | hjk'
            · exact Or.inr hij'
            · by_cases hik : i = k
              · exact Or.inl hik
              · exact Or.inr (adj_trans_of_ortho_or_unbiased hd hn b hb hpair hij' hjk' hik) }
    let s : Setoid (Fin n) := ⟨r, hr_equiv⟩
    let Q := Quotient s
    have hfiber_card : ∀ c : Q, Fintype.card { j : Fin n // Quotient.mk s j = c } = d := by
      intro c
      obtain ⟨v, rfl⟩ := Quotient.mk_surjective c
      have heq : { j : Fin n // Quotient.mk s j = Quotient.mk s v } ≃
          (insert v (G.neighborFinset v) : Finset (Fin n)) :=
        { toFun := fun ⟨j, hj⟩ ↦ ⟨j, by
            have hrjv : r v j := Quotient.exact hj.symm
            rcases hrjv with rfl | hadj
            · exact Finset.mem_insert_self v _
            · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v j).mpr hadj)⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨j, by
            rcases Finset.mem_insert.mp hj with rfl | hadj
            · rfl
            · exact Quotient.sound (Or.inr ((G.mem_neighborFinset v j).mp hadj).symm)⟩
          left_inv := fun ⟨j, hj⟩ ↦ rfl
          right_inv := fun ⟨j, hj⟩ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_coe,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        G.card_neighborFinset_eq_degree, hreg v]
      omega
    have hQ_card : Fintype.card Q = d + 1 := by
      have htot : Fintype.card (Fin n) =
          Fintype.card (Σ c : Q, { j : Fin n // Quotient.mk s j = c }) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm
      rw [Fintype.card_sigma, Fintype.card_fin] at htot
      simp_rw [hfiber_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
      have hmul : Fintype.card Q * d = (d + 1) * d := by
        rw [← htot, hn, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hd hmul
    let eQ : Q ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hQ_card
    let eFib : ∀ a : Fin (d + 1), { j : Fin n // eQ (Quotient.mk s j) = a } ≃ Fin d := by
      intro a
      have hcard : Fintype.card { j : Fin n // eQ (Quotient.mk s j) = a } = d := by
        have heq : { j : Fin n // eQ (Quotient.mk s j) = a } ≃
            { j : Fin n // Quotient.mk s j = eQ.symm a } :=
          { toFun := fun ⟨j, hj⟩ ↦ ⟨j, eQ.eq_symm_apply.mpr hj⟩
            invFun := fun ⟨j, hj⟩ ↦ ⟨j, (eQ.symm_apply_eq.mp hj.symm).symm⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [Fintype.card_congr heq]
        exact hfiber_card (eQ.symm a)
      exact Fintype.equivFinOfCardEq hcard
    let σ : Fin n ≃ Σ _ : Fin (d + 1), Fin d :=
      (Equiv.sigmaFiberEquiv (fun j : Fin n ↦ eQ (Quotient.mk s j))).symm.trans
        (Equiv.sigmaCongrRight eFib)
    have hσ_fst : ∀ j : Fin n, (σ j).1 = eQ (Quotient.mk s j) := fun j ↦ rfl
    refine ⟨σ, fun {j k} ↦ ?_⟩
    rw [disjointUnion_completeGraph_adj, hσ_fst, hσ_fst]
    constructor
    · rintro ⟨h1, h2⟩
      have hjk : j ≠ k := by
        rintro rfl
        exact h2 rfl
      have hrjk : r j k := Quotient.exact (eQ.injective h1)
      rcases hrjk with rfl | hadj
      · exact False.elim (hjk rfl)
      · exact hadj
    · intro hadj
      have hq : Quotient.mk s j = Quotient.mk s k := Quotient.sound (Or.inr hadj)
      refine ⟨congr_arg eQ hq, fun h2 ↦ hadj.ne ?_⟩
      exact σ.injective (Sigma.ext (congr_arg eQ hq) (by simpa using h2))

/-- **Main rigidity theorem** (squared inner-product form): if `n = d(d + 1)` unit vectors
`b_1, ..., b_n ∈ ℂ^d` satisfy `|⟪b_j, b_k⟫|^2 ∈ {0, 1 / d}` for all `j ≠ k`, then they can be
partitioned into `d + 1` mutually unbiased orthonormal bases of `ℂ^d`. -/
theorem exists_completeMUB_of_ortho_or_unbiased_sq {d n : ℕ} (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹) :
    ∃ σ : Fin n ≃ Fin (d + 1) × Fin d,
      IsCompleteMUB (fun a k ↦ b (σ.symm (a, k))) := by
  let iso := orthogonalityGraphIsoDisjointCompleteUnion hn b hb hpair
  let σ : Fin n ≃ Fin (d + 1) × Fin d :=
    iso.toEquiv.trans (Equiv.sigmaEquivProd (Fin (d + 1)) (Fin d))
  have hσ_symm : ∀ (a : Fin (d + 1)) (k : Fin d), σ.symm (a, k) = iso.symm ⟨a, k⟩ :=
    fun _ _ ↦ rfl
  refine ⟨σ, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [isCompleteMUB_iff]
    refine ⟨fun a ↦ ⟨fun k ↦ Fin.elim0 k, fun k₁ ↦ Fin.elim0 k₁⟩,
      fun a₁ a₂ _ k₁ ↦ Fin.elim0 k₁⟩
  · rw [isCompleteMUB_iff_sq hd]
    refine ⟨fun a ↦ ⟨fun k ↦ hb (σ.symm (a, k)), fun k₁ k₂ hk ↦ ?_⟩,
      fun a₁ a₂ ha k₁ k₂ ↦ ?_⟩
    · have hadjK :
          (SimpleGraph.disjointUnion
            (fun _ : Fin (d + 1) ↦ SimpleGraph.completeGraph (Fin d))).Adj
            ⟨a, k₁⟩ ⟨a, k₂⟩ :=
        (disjointUnion_completeGraph_adj (d + 1) d ⟨a, k₁⟩ ⟨a, k₂⟩).mpr ⟨rfl, hk⟩
      have hadjG : (orthogonalityGraph b).Adj (σ.symm (a, k₁)) (σ.symm (a, k₂)) := by
        rw [hσ_symm, hσ_symm]
        exact iso.symm.map_rel_iff.mpr hadjK
      exact (orthogonalityGraph_adj b _ _).mp hadjG |>.2
    · have hne_prod : (a₁, k₁) ≠ (a₂, k₂) := by
        intro h
        exact ha (congr_arg Prod.fst h)
      have hne_idx : σ.symm (a₁, k₁) ≠ σ.symm (a₂, k₂) :=
        fun h ↦ hne_prod (σ.symm.injective h)
      have hnot_adjK :
          ¬ (SimpleGraph.disjointUnion
              (fun _ : Fin (d + 1) ↦ SimpleGraph.completeGraph (Fin d))).Adj
              ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ := by
        rw [disjointUnion_completeGraph_adj]
        exact fun h ↦ ha h.1
      have hnot_adjG : ¬ (orthogonalityGraph b).Adj (σ.symm (a₁, k₁)) (σ.symm (a₂, k₂)) := by
        rw [hσ_symm, hσ_symm]
        exact fun h ↦ hnot_adjK (iso.symm.map_rel_iff.mp h)
      have hinner_ne0 : inner ℂ (b (σ.symm (a₁, k₁))) (b (σ.symm (a₂, k₂))) ≠ 0 :=
        fun hz ↦ hnot_adjG ((orthogonalityGraph_adj b _ _).mpr ⟨hne_idx, hz⟩)
      rcases hpair _ _ hne_idx with h0 | hinv
      · exfalso
        exact hinner_ne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      · exact hinv

/-- **Main rigidity theorem** (`main`): if `n = d(d + 1)` unit vectors `b_1, ..., b_n ∈ ℂ^d`
satisfy `|⟪b_j, b_k⟫| ∈ {0, 1 / √d}` for all `j ≠ k`, then they can be partitioned into
`d + 1` mutually unbiased orthonormal bases of `ℂ^d`. -/
theorem exists_completeMUB_of_ortho_or_unbiased {d n : ℕ} (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ = 0 ∨ ‖inner ℂ (b j) (b k)‖ = 1 / Real.sqrt d) :
    ∃ σ : Fin n ≃ Fin (d + 1) × Fin d,
      IsCompleteMUB (fun a k ↦ b (σ.symm (a, k))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · subst hn
    refine exists_completeMUB_of_ortho_or_unbiased_sq rfl b hb fun j ↦ Fin.elim0 j
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    refine exists_completeMUB_of_ortho_or_unbiased_sq hn b hb fun j k hjk ↦ ?_
    rcases hpair j k hjk with h0 | hunb
    · left; simp [h0]
    · right; rw [hunb, one_div, inv_pow, Real.sq_sqrt hd_pos.le]

/-- **Main rigidity theorem** (`OrthonormalBasis` squared-modulus form): if `n = d(d + 1)` unit
vectors `b_1, ..., b_n ∈ ℂ^d` satisfy `|⟪b_j, b_k⟫|^2 ∈ {0, 1 / d}` for all `j ≠ k`, then there
exist `d + 1` orthonormal bases of `ℂ^d` that partition `b` and are pairwise unbiased. -/
theorem exists_completeMUB_orthonormalBasis_sq {d n : ℕ} (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹) :
    ∃ (σ : Fin n ≃ Fin (d + 1) × Fin d)
      (E : Fin (d + 1) → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))),
      (∀ a k, E a k = b (σ.symm (a, k))) ∧
      Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin d, ‖inner ℂ (E a₁ j) (E a₂ k)‖ = 1 / Real.sqrt d) := by
  obtain ⟨σ, hMUB⟩ := exists_completeMUB_of_ortho_or_unbiased_sq hn b hb hpair
  obtain ⟨horth, hunb⟩ := (isCompleteMUB_iff _).mp hMUB
  refine ⟨σ, fun a ↦ toOrthonormalBasis (fun k ↦ b (σ.symm (a, k))) (horth a),
    fun a k ↦ toOrthonormalBasis_apply _ (horth a) k, fun a₁ a₂ ha j k ↦ ?_⟩
  rw [toOrthonormalBasis_apply _ (horth a₁) j, toOrthonormalBasis_apply _ (horth a₂) k]
  exact hunb ha j k

/-- **Main rigidity theorem** (`OrthonormalBasis` form): if `n = d(d + 1)` unit vectors
`b_1, ..., b_n ∈ ℂ^d` satisfy `|⟪b_j, b_k⟫| ∈ {0, 1 / √d}` for all `j ≠ k`, then there exist
`d + 1` orthonormal bases of `ℂ^d` that partition `b` and are pairwise unbiased. -/
theorem exists_completeMUB_orthonormalBasis {d n : ℕ} (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ = 0 ∨ ‖inner ℂ (b j) (b k)‖ = 1 / Real.sqrt d) :
    ∃ (σ : Fin n ≃ Fin (d + 1) × Fin d)
      (E : Fin (d + 1) → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))),
      (∀ a k, E a k = b (σ.symm (a, k))) ∧
      Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin d, ‖inner ℂ (E a₁ j) (E a₂ k)‖ = 1 / Real.sqrt d) := by
  obtain ⟨σ, hMUB⟩ := exists_completeMUB_of_ortho_or_unbiased hn b hb hpair
  obtain ⟨horth, hunb⟩ := (isCompleteMUB_iff _).mp hMUB
  refine ⟨σ, fun a ↦ toOrthonormalBasis (fun k ↦ b (σ.symm (a, k))) (horth a),
    fun a k ↦ toOrthonormalBasis_apply _ (horth a) k, fun a₁ a₂ ha j k ↦ ?_⟩
  rw [toOrthonormalBasis_apply _ (horth a₁) j, toOrthonormalBasis_apply _ (horth a₂) k]
  exact hunb ha j k

end Papers.arxiv_2112_00090
