module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, R. Raveendra Prathap, T.
   Tamizh Chelvam, "Subgroup sum graphs of finite abelian groups", arXiv:2111.05748,
   https://arxiv.org/abs/2111.05748, DOI: https://doi.org/10.1007/s00373-022-02515-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_2111_05748.Structure

import PaperLib.Combinatorics.WeightedSpectrum.Multipartite

/-!
# Spectra, Distance-Regularity, and Turán Extremality of Subgroup Sum Graphs (Section 6)

Formalizes Section 6 of `arXiv:2111.05748` (lines 294–334): adjacency characteristic polynomials
and eigenvalue multiplicities of $\Gamma^+_{G,H}$ and $\Gamma_{G,H}$ via component decompositions,
`crownGraph k` spectrum ($1 \le k$) and distance-regularity ($3 \le k$, plus `ZMod 6` witness at
$k = 2$), Turán maximality of $K_{2d+b} \setminus M_{2d}$, equitable partition, $2 \times 2$
quotient matrix, orthogonal eigenspaces, smallest eigenvalue $-2$, and $\Gamma_{G,H}$ charpoly.

Main declarations: `charpoly_adjMatrix_sum`, `charpoly_adjMatrix_sigmaGraph`,
`charpoly_adjMatrix_extendedSubgroupSumGraph`, `charpoly_adjMatrix_crownGraph`,
`isDistanceRegular_crownGraph`, `exists_type1Pair_crownGraph_two_not_isDistanceRegular`,
`completeJoin_cocktailPartyGraph_top_iso_turanGraph`,
`isTuranMaximal_completeJoin_cocktailPartyGraph_top`, `isTuranMaximal_type3ComponentGraph`,
`isEquitablePartition_completeJoin_cocktailPartyGraph_top`,
`charpoly_adjMatrix_completeJoin_cocktailPartyGraph_top`,
`isLeast_neg_two_roots_completeJoin_cocktailPartyGraph_top`,
`count_neg_two_roots_completeJoin_cocktailPartyGraph_top`,
`charpoly_adjMatrix_cocktailPartyGraph`, `charpoly_adjMatrix_type3ComponentGraph`,
`charpoly_adjMatrix_subgroupSumGraph`.

Source erratum (line 309): $K_{k,k} \setminus M$ (`crownGraph k`) is distance-regular iff $3 \le k$;
at $k = 2$ (realized by $G = \mathbb{Z}/6\mathbb{Z}$, $H = \{0, 3\}$), `crownGraph 2` is $2 K_2$,
which is disconnected. The eigenvalue formula holds for all $1 \le k$.
-/

public section

namespace Papers.arxiv_2111_05748

open SimpleGraph Polynomial Matrix
open scoped Polynomial

/-! ### 1. Characteristic polynomials of disjoint unions -/

section DisjointUnionCharpoly

/-- The adjacency characteristic polynomial of a binary disjoint union `G₁ ⊕g G₂` is the product
of the characteristic polynomials of `G₁` and `G₂`. -/
theorem charpoly_adjMatrix_sum {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    (R : Type*) [CommRing R] :
    ((G₁ ⊕g G₂).adjMatrix R).charpoly =
      (G₁.adjMatrix R).charpoly * (G₂.adjMatrix R).charpoly := by
  have hmat : (G₁ ⊕g G₂).adjMatrix R =
      Matrix.fromBlocks (G₁.adjMatrix R) 0 0 (G₂.adjMatrix R) := by
    ext (u | u) (v | v)
    · by_cases h : G₁.Adj u v <;> simp [adjMatrix_apply, h]
    · simp [adjMatrix_apply]
    · simp [adjMatrix_apply]
    · by_cases h : G₂.Adj u v <;> simp [adjMatrix_apply, h]
  rw [hmat, Matrix.charpoly_fromBlocks_zero₁₂]

/-- The adjacency characteristic polynomial of an indexed disjoint union `sigmaGraph F` is the
product of the characteristic polynomials of its components `F i`. -/
theorem charpoly_adjMatrix_sigmaGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (F : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (F i).Adj]
    [DecidableRel (sigmaGraph F).Adj] (R : Type*) [CommRing R] :
    ((sigmaGraph F).adjMatrix R).charpoly = ∏ i : ι, ((F i).adjMatrix R).charpoly := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b : (Σ i, W i) → Fin (Fintype.card ι) := fun x ↦ e x.1
  let M : Matrix (Σ i, W i) (Σ i, W i) R := (sigmaGraph F).adjMatrix R
  have hb : M.BlockTriangular b := fun x y hlt ↦ by
    have hfst : x.1 ≠ y.1 := fun h ↦ by have : b y = b x := congrArg e h.symm; omega
    simp [M, adjMatrix_apply, sigmaGraph_adj_of_fst_ne F hfst]
  have hdet : M.charpoly = ∏ k : Fin (Fintype.card ι), (M.charmatrix.toSquareBlock b k).det :=
    (hb.charmatrix).det_fintype
  have hprod : M.charpoly = ∏ k : Fin (Fintype.card ι), (M.toSquareBlock b k).charpoly := by
    rw [hdet]; exact Finset.prod_congr rfl fun k _ ↦ by rw [← Matrix.charmatrix_toSquareBlock]; rfl
  rw [hprod]
  refine (Fintype.prod_equiv e.symm _ _ fun k ↦ ?_).trans rfl
  let i := e.symm k
  let σ : {x : Σ j, W j // b x = k} ≃ W i :=
    { toFun := fun x ↦ (show x.1.1 = i from e.injective (x.2.trans (e.apply_symm_apply k).symm)) ▸
        x.1.2
      invFun := fun w ↦ ⟨⟨i, w⟩, e.apply_symm_apply k⟩
      left_inv := fun ⟨⟨j, w⟩, hj⟩ ↦ by
        have hji : j = i := e.injective (hj.trans (e.apply_symm_apply k).symm); subst hji; rfl
      right_inv := fun _ ↦ rfl }
  have hblk : (M.toSquareBlock b k).reindex σ σ = (F i).adjMatrix R := by
    ext u v; change M ⟨i, u⟩ ⟨i, v⟩ = (F i).adjMatrix R u v
    simp only [M, adjMatrix_apply, sigmaGraph_adj_mk_mk]
  rw [← Matrix.charpoly_reindex σ (M.toSquareBlock b k), hblk]

end DisjointUnionCharpoly

/-! ### 2. Component and Global Spectra of $\Gamma^+_{G,H}$ -/

section ExtendedSpectrum

private lemma roots_X_add_C_pow (c : ℝ) (n : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ n).roots = Multiset.replicate n (-c) := by
  rw [show Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c) by
      rw [map_neg, sub_neg_eq_add],
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma roots_X_sub_C_pow (c : ℝ) (n : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ n).roots = Multiset.replicate n c := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma cast_sub_one {k : ℕ} (hk : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
  rw [Nat.cast_sub hk, Nat.cast_one]

/-- The real adjacency characteristic polynomial of the complete graph $K_k$ (`1 ≤ k`) is
`(X - C (k - 1)) * (X + 1) ^ (k - 1)`. -/
theorem charpoly_adjMatrix_top_fin {k : ℕ} (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin k)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((k : ℝ) - 1)) * (Polynomial.X + 1) ^ (k - 1) := by
  rw [← (⊤ : SimpleGraph (Fin k)).weightedAdjMatrix_adjWeight_eq_adjMatrix,
    charpoly_weightedAdjMatrix_top hk adjWeight, adjWeight_def]; simp [cast_sub_one hk]

/-- The eigenvalues of $K_k$ (`1 ≤ k`) are `k - 1` (multiplicity `1`) and `-1` (multiplicity
`k - 1`). -/
theorem roots_charpoly_adjMatrix_top_fin {k : ℕ} (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin k)).adjMatrix ℝ).charpoly.roots =
      {(k : ℝ) - 1} + Multiset.replicate (k - 1) (-1) := by
  rw [charpoly_adjMatrix_top_fin hk,
    show (Polynomial.X + (1 : ℝ[X])) = Polynomial.X + Polynomial.C (1 : ℝ) by simp,
    Polynomial.roots_mul (mul_ne_zero
      (Polynomial.X_sub_C_ne_zero _) ((Polynomial.monic_X_add_C (1 : ℝ)).pow _).ne_zero),
    Polynomial.roots_X_sub_C, roots_X_add_C_pow]

private def completeBipartiteIsoMultipartite (k : ℕ) :
    completeBipartiteGraph (Fin k) (Fin k) ≃g completeMultipartiteGraphFin ![k, k] where
  toFun | .inl i => ⟨0, i⟩ | .inr j => ⟨1, j⟩
  invFun p := if h : p.1 = 0 then .inl (p.2.cast (by simp [h]))
    else .inr (p.2.cast (by
      have h1 : p.1 = 1 := by obtain ⟨i, _⟩ := p; fin_cases i <;> simp_all
      simp [h1]))
  left_inv := by rintro (i | j) <;> simp
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  map_rel_iff' := by rintro (i | i) (j | j) <;> simp

/-- The real adjacency characteristic polynomial of the complete bipartite graph $K_{k,k}$
(`1 ≤ k`) is `(X - C k) * (X + C k) * X ^ (2 * k - 2)`. -/
theorem charpoly_adjMatrix_completeBipartiteGraph_fin {k : ℕ} (hk : 1 ≤ k)
    [DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj] :
    ((completeBipartiteGraph (Fin k) (Fin k)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (k : ℝ)) * (Polynomial.X + Polynomial.C (k : ℝ)) *
        Polynomial.X ^ (2 * k - 2) := by
  classical
  rw [(completeBipartiteIsoMultipartite k).charpoly_adjMatrix_eq ℝ,
    ← (completeMultipartiteGraphFin ![k, k]).weightedAdjMatrix_adjWeight_eq_adjMatrix,
    charpoly_weightedAdjMatrix_completeBipartiteFin hk hk adjWeight (fun _ _ ↦ rfl), adjWeight_def,
    Real.sqrt_mul_self (Nat.cast_nonneg k), mul_one, show k + k - 2 = 2 * k - 2 by omega]

/-- The eigenvalues of $K_{k,k}$ (`1 ≤ k`) are `k` and `-k` (each with multiplicity `1`) and `0`
(with multiplicity `2 * k - 2`). -/
theorem roots_charpoly_adjMatrix_completeBipartiteGraph_fin {k : ℕ} (hk : 1 ≤ k)
    [DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj] :
    ((completeBipartiteGraph (Fin k) (Fin k)).adjMatrix ℝ).charpoly.roots =
      {(k : ℝ), -(k : ℝ)} + Multiset.replicate (2 * k - 2) 0 := by
  rw [charpoly_adjMatrix_completeBipartiteGraph_fin hk]
  have h1 : Polynomial.X - Polynomial.C (k : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : Polynomial.X + Polynomial.C (k : ℝ) ≠ 0 := (Polynomial.monic_X_add_C _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) (Polynomial.monic_X_pow _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_add_C, Polynomial.roots_X_pow, Multiset.nsmul_singleton]; rfl

/-- **Section 6 ($\Gamma^+_{G,H}$ spectrum)**: For any finite abelian group $G$ and subgroup
$H \le G$ with $|H| = k$, the real adjacency characteristic polynomial of $\Gamma^+_{G,H}$ is
`((X - C k) * (X + C k) * X ^ (2 * k - 2)) ^ (m₁ / 2) *
((X - C (k - 1)) * (X + 1) ^ (k - 1)) ^ s(G / H)`. -/
theorem charpoly_adjMatrix_extendedSubgroupSumGraph {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (H : AddSubgroup G) [DecidableRel (extendedSubgroupSumGraph G H).Adj] :
    ((extendedSubgroupSumGraph G H).adjMatrix ℝ).charpoly =
      ((Polynomial.X - Polynomial.C (Nat.card H : ℝ)) *
          (Polynomial.X + Polynomial.C (Nat.card H : ℝ)) *
          Polynomial.X ^ (2 * Nat.card H - 2)) ^ (type1CosetCount H / 2) *
        ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X + 1) ^ (Nat.card H - 1)) ^ twoTorsionCard (G ⧸ H) := by
  classical
  have hk : 1 ≤ Nat.card H := Nat.card_pos
  rw [← (extendedSubgroupSumGraphFinIso H).charpoly_adjMatrix_eq ℝ, charpoly_adjMatrix_sum,
    charpoly_adjMatrix_sigmaGraph, charpoly_adjMatrix_sigmaGraph, Finset.prod_const,
    Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    charpoly_adjMatrix_completeBipartiteGraph_fin hk, charpoly_adjMatrix_top_fin hk]

end ExtendedSpectrum

/-! ### 3. Crown Graphs $K_{k,k} \setminus M$: Spectrum and Distance-Regularity -/

section CrownGraph

/-- The real adjacency characteristic polynomial of the crown graph `crownGraph k` (`1 ≤ k`) is
`(X - C (k - 1)) * (X + C (k - 1)) * (X - 1) ^ (k - 1) * (X + 1) ^ (k - 1)`. -/
theorem charpoly_adjMatrix_crownGraph {k : ℕ} (hk : 1 ≤ k) :
    ((crownGraph k).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((k : ℝ) - 1)) *
        (Polynomial.X + Polynomial.C ((k : ℝ) - 1)) *
        (Polynomial.X - 1) ^ (k - 1) * (Polynomial.X + 1) ^ (k - 1) := by
  rw [← (crownGraph k).weightedAdjMatrix_adjWeight_eq_adjMatrix,
    charpoly_weightedAdjMatrix_crownGraph hk adjWeight, adjWeight_def, cast_sub_one hk]
  simp only [mul_one, Polynomial.C_1]; ring

/-- The eigenvalues of `crownGraph k` (`1 ≤ k`) are `k - 1` and `-(k - 1)` (each with
multiplicity `1`), and `1` and `-1` (each with multiplicity `k - 1`). -/
theorem roots_charpoly_adjMatrix_crownGraph {k : ℕ} (hk : 1 ≤ k) :
    ((crownGraph k).adjMatrix ℝ).charpoly.roots =
      {(k : ℝ) - 1, -((k : ℝ) - 1)} +
        Multiset.replicate (k - 1) 1 + Multiset.replicate (k - 1) (-1) := by
  rw [charpoly_adjMatrix_crownGraph hk]
  have h1 : Polynomial.X - Polynomial.C ((k : ℝ) - 1) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : Polynomial.X + Polynomial.C ((k : ℝ) - 1) ≠ 0 := (Polynomial.monic_X_add_C _).ne_zero
  have h3 : (Polynomial.X - (1 : ℝ[X])) ^ (k - 1) ≠ 0 :=
    ((Polynomial.monic_X_sub_C (1 : ℝ)).pow _).ne_zero
  have h4 : (Polynomial.X + (1 : ℝ[X])) ^ (k - 1) ≠ 0 :=
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C,
    show (Polynomial.X - (1 : ℝ[X])) = Polynomial.X - Polynomial.C (1 : ℝ) by simp,
    show (Polynomial.X + (1 : ℝ[X])) = Polynomial.X + Polynomial.C (1 : ℝ) by simp,
    roots_X_sub_C_pow, roots_X_add_C_pow]; rfl

/-- The intersection array $\{k - 1, k - 2, 1; 1, k - 2, k - 1\}$ of `crownGraph k` (`3 ≤ k`). -/
def crownGraphArray (k : ℕ) : IntersectionArray 3 where
  b i := if i.val = 0 then k - 1 else if i.val = 1 then k - 2 else 1
  c i := if i.val = 0 then 1 else if i.val = 1 then k - 2 else k - 1

/-- Definitional unfolding of `crownGraphArray`. -/
theorem crownGraphArray_def (k : ℕ) :
    crownGraphArray k =
      { b := fun i ↦ if i.val = 0 then k - 1 else if i.val = 1 then k - 2 else 1
        c := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then k - 2 else k - 1 } := by rfl

@[simp]
theorem crownGraphArray_b (k : ℕ) (i : Fin 3) :
    (crownGraphArray k).b i =
      if i.val = 0 then k - 1 else if i.val = 1 then k - 2 else 1 := by rfl

@[simp]
theorem crownGraphArray_c (k : ℕ) (i : Fin 3) :
    (crownGraphArray k).c i =
      if i.val = 0 then 1 else if i.val = 1 then k - 2 else k - 1 := by rfl

private lemma fin_two_ne_iff {a b : Fin 2} : a ≠ b ↔ a = 1 - b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin_two_ne_self_sub (a : Fin 2) : a ≠ 1 - a := by
  fin_cases a <;> decide

/-- `crownGraph 2` is disconnected ($2 K_2$), because `(0, 0)` and `(0, 1)` are not reachable
from each other. -/
theorem not_connected_crownGraph_two : ¬ (crownGraph 2).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2))
  have hinv : ∀ {u v : Fin 2 × Fin 2}, (crownGraph 2).Walk u v → (u.1 = u.2 ↔ v.1 = v.2) := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons x y _ hxy _ ih =>
      have h1 : x.1 = x.2 ↔ y.1 = y.2 := by
        rw [crownGraph_adj] at hxy
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> simp at hxy ⊢
      exact h1.trans ih
  exact absurd ((hinv w).mp rfl) (by decide)

/-- `crownGraph 2` is not distance-regular for any parameters, since it is disconnected. -/
theorem not_isDistanceRegular_crownGraph_two (val ρ : ℕ) (arr : IntersectionArray ρ) :
    ¬ (crownGraph 2).IsDistanceRegular val ρ arr :=
  fun h ↦ not_connected_crownGraph_two h.connected

private lemma exists_fin_ne_two {k : ℕ} (hk : 3 ≤ k) (a b : Fin k) :
    ∃ m : Fin k, m ≠ a ∧ m ≠ b := by
  have hlt : ({a, b} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_two hk
  obtain ⟨m, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hm
  exact ⟨m, hm⟩

private lemma crownGraph_walk_len_two_fst {k : ℕ} {u v : Fin 2 × Fin k}
    (w : (crownGraph k).Walk u v) (hlen : w.length = 2) : u.1 = v.1 := by
  cases w with
  | nil => simp at hlen
  | @cons _ _ _ hux hxv =>
    cases hxv with
    | nil => simp at hlen
    | @cons _ _ _ hxy hyv =>
      cases hyv with
      | nil =>
        rw [crownGraph_adj] at hux hxy
        exact (fin_two_ne_iff.mp hux.1).trans (fin_two_ne_iff.mp hxy.1.symm).symm
      | cons _ _ => simp at hlen

/-- Exact extended distance in `crownGraph k` for `3 ≤ k`. -/
theorem edist_crownGraph {k : ℕ} (hk : 3 ≤ k) (u v : Fin 2 × Fin k) :
    (crownGraph k).edist u v =
      if u = v then 0 else if u.1 ≠ v.1 ∧ u.2 ≠ v.2 then 1
      else if u.1 = v.1 ∧ u.2 ≠ v.2 then 2 else 3 := by
  split_ifs with huv hadj h2
  · subst huv; simp
  · exact edist_eq_one_iff_adj.mpr (crownGraph_adj.mpr hadj)
  · obtain ⟨m, hm1, hm2⟩ := exists_fin_ne_two hk u.2 v.2
    have hux : (crownGraph k).Adj u (1 - u.1, m) :=
      crownGraph_adj.mpr ⟨fin_two_ne_self_sub u.1, hm1.symm⟩
    have hxv : (crownGraph k).Adj (1 - u.1, m) v :=
      crownGraph_adj.mpr ⟨by rw [← h2.1]; exact (fin_two_ne_self_sub u.1).symm, hm2⟩
    have hle : (crownGraph k).edist u v ≤ 2 := by
      exact_mod_cast (Walk.cons hux (Walk.cons hxv Walk.nil)).edist_le
    refine le_antisymm hle (show (1 : ℕ∞) + 1 ≤ _ from Order.add_one_le_of_lt ?_)
    by_contra! hle1
    rcases edist_le_one_iff_adj_or_eq.mp hle1 with h | h <;>
      [exact hadj (crownGraph_adj.mp h); exact huv h]
  · have h3 : u.1 ≠ v.1 ∧ u.2 = v.2 := by
      by_contra! hc
      rcases eq_or_ne u.1 v.1 with h1 | h1 <;> rcases eq_or_ne u.2 v.2 with h2' | h2'
      · exact huv (Prod.ext h1 h2')
      · exact h2 ⟨h1, h2'⟩
      · exact absurd h2' (hc h1)
      · exact hadj ⟨h1, h2'⟩
    obtain ⟨l, hl, _⟩ := exists_fin_ne_two hk u.2 u.2
    obtain ⟨m, hm, hml⟩ := exists_fin_ne_two hk u.2 l
    have h1 : (crownGraph k).Adj u (1 - u.1, l) :=
      crownGraph_adj.mpr ⟨fin_two_ne_self_sub u.1, hl.symm⟩
    have h12 : (crownGraph k).Adj (1 - u.1, l) (u.1, m) :=
      crownGraph_adj.mpr ⟨(fin_two_ne_self_sub u.1).symm, hml.symm⟩
    have h2v : (crownGraph k).Adj (u.1, m) v := crownGraph_adj.mpr ⟨h3.1, h3.2 ▸ hm⟩
    have hle3 : (crownGraph k).edist u v ≤ 3 := by
      exact_mod_cast (Walk.cons h1 (Walk.cons h12 (Walk.cons h2v Walk.nil))).edist_le
    refine le_antisymm hle3 ?_
    by_contra! hlt
    obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
    have hlt' : w.length < 3 := by exact_mod_cast hw ▸ hlt
    have hgt : 1 < w.length := by
      by_contra! h1'
      have hed1 : (crownGraph k).edist u v ≤ 1 := hw ▸ (by exact_mod_cast h1')
      rcases edist_le_one_iff_adj_or_eq.mp hed1 with ha | he <;>
        [exact hadj (crownGraph_adj.mp ha); exact huv he]
    exact h3.1 (crownGraph_walk_len_two_fst w (by omega))

/-- `crownGraph k` is connected if and only if `3 ≤ k`. -/
theorem connected_crownGraph_iff {k : ℕ} : (crownGraph k).Connected ↔ 3 ≤ k := by
  constructor
  · intro hconn; by_contra! hlt; interval_cases k
    · exact IsEmpty.false ((hconn.nonempty).some)
    · have h00 : (crownGraph 1).Reachable (0, 0) (1, 0) := hconn (0, 0) (1, 0)
      rw [(crownGraph_eq_bot_iff 1).mpr le_rfl] at h00
      exact absurd (congrArg Prod.fst (reachable_bot.mp h00)) (by decide)
    · exact not_connected_crownGraph_two hconn
  · intro hk
    have hne : Nonempty (Fin 2 × Fin k) := ⟨(0, ⟨0, by omega⟩)⟩
    refine ⟨fun u v ↦ ?_⟩
    rw [← edist_ne_top_iff_reachable, edist_crownGraph hk]; split_ifs <;> decide

/-- For `3 ≤ k`, the diameter of `crownGraph k` is `3`. -/
theorem diam_crownGraph {k : ℕ} (hk : 3 ≤ k) : (crownGraph k).diam = 3 := by
  have hed : (crownGraph k).ediam = 3 := by
    refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · rw [edist_crownGraph hk]; split_ifs <;> decide
    · let u : Fin 2 × Fin k := (0, ⟨0, by omega⟩)
      let v : Fin 2 × Fin k := (1, ⟨0, by omega⟩)
      have h3 : (crownGraph k).edist u v = 3 := by
        rw [edist_crownGraph hk]; simp [u, v, Prod.ext_iff]
      exact h3 ▸ edist_le_ediam
  rw [diam, hed, ENat.toNat_ofNat]

private lemma dist_crownGraph_eq_one_iff {k : ℕ} (u v : Fin 2 × Fin k) :
    (crownGraph k).dist u v = 1 ↔ u.1 ≠ v.1 ∧ u.2 ≠ v.2 :=
  dist_eq_one_iff_adj.trans crownGraph_adj

private lemma dist_crownGraph_eq_two_iff {k : ℕ} (hk : 3 ≤ k) (u v : Fin 2 × Fin k) :
    (crownGraph k).dist u v = 2 ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := by
  rw [← Nat.cast_inj (R := ℕ∞), ((connected_crownGraph_iff.mpr hk) u v).coe_dist_eq_edist,
    edist_crownGraph hk]
  split_ifs <;> simp_all

private lemma dist_crownGraph_eq_three_iff {k : ℕ} (hk : 3 ≤ k) (u v : Fin 2 × Fin k) :
    (crownGraph k).dist u v = 3 ↔ u.1 ≠ v.1 ∧ u.2 = v.2 := by
  rw [← Nat.cast_inj (R := ℕ∞), ((connected_crownGraph_iff.mpr hk) u v).coe_dist_eq_edist,
    edist_crownGraph hk]
  split_ifs with h0 h1 h2
  · exact ⟨by simp, fun ⟨h1', _⟩ ↦ absurd (congrArg Prod.fst h0) h1'⟩
  · exact ⟨by simp, fun ⟨_, h2'⟩ ↦ absurd h2' h1.2⟩
  · exact ⟨by simp, fun ⟨h1', _⟩ ↦ absurd h2.1 h1'⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    by_contra! hc
    rcases eq_or_ne u.1 v.1 with h1' | h1' <;> rcases eq_or_ne u.2 v.2 with h2' | h2'
    · exact h0 (Prod.ext h1' h2')
    · exact h2 ⟨h1', h2'⟩
    · exact absurd h2' (hc h1')
    · exact h1 ⟨h1', h2'⟩

private lemma card_univ_erase_pair {k : ℕ} (a b : Fin k) (hab : a ≠ b) :
    (Finset.univ.filter fun m : Fin k ↦ m ≠ a ∧ m ≠ b).card = k - 2 := by
  rw [show (Finset.univ.filter fun m : Fin k ↦ m ≠ a ∧ m ≠ b) = (Finset.univ.erase a).erase b by
      ext m; simp [and_comm],
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_univ_ne {k : ℕ} (a : Fin k) :
    (Finset.univ.filter fun m : Fin k ↦ m ≠ a).card = k - 1 := by
  rw [show (Finset.univ.filter fun m : Fin k ↦ m ≠ a) = Finset.univ.erase a by ext m; simp,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

private lemma crownGraph_neighborSphereCount_eq {k : ℕ} (hk : 3 ≤ k)
    (u v : Fin 2 × Fin k) (j : ℕ) :
    (crownGraph k).neighborSphereCount u v j =
      (Finset.univ.filter fun w : Fin 2 × Fin k ↦
        (crownGraph k).Adj v w ∧ (crownGraph k).dist u w = j).card := by
  rw [neighborSphereCount_eq_card_neighborSphereFinset]; congr 1; ext w
  rw [(connected_crownGraph_iff.mpr hk).mem_neighborSphereFinset_iff, Finset.mem_filter,
    eq_true (Finset.mem_univ w), true_and]

private lemma card_filter_prod_fst_of_iff {k : ℕ} (P : Fin 2 × Fin k → Prop) [DecidablePred P]
    (b₀ : Fin 2) (Q : Fin k → Prop) [DecidablePred Q] (h : ∀ w, P w ↔ w.1 = b₀ ∧ Q w.2) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card :=
  Finset.card_bij (fun w _ ↦ w.2)
    (fun w hw ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((h w).mp (Finset.mem_filter.mp hw).2).2⟩)
    (fun _ hw₁ _ hw₂ heq ↦ Prod.ext
      (((h _).mp (Finset.mem_filter.mp hw₁).2).1.trans
        ((h _).mp (Finset.mem_filter.mp hw₂).2).1.symm) heq)
    (fun m hm ↦ ⟨(b₀, m), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (h _).mpr ⟨rfl, (Finset.mem_filter.mp hm).2⟩⟩, rfl⟩)

/-- **Section 6 (line 309)**: For `3 ≤ k`, the crown graph `crownGraph k` is distance-regular of
valency `k - 1` and diameter `3`, with intersection array `{k - 1, k - 2, 1; 1, k - 2, k - 1}`. -/
theorem isDistanceRegular_crownGraph {k : ℕ} (hk : 3 ≤ k) :
    (crownGraph k).IsDistanceRegular (k - 1) 3 (crownGraphArray k) := by
  have hconn := connected_crownGraph_iff.mpr hk
  refine ⟨hconn, fun v ↦ by rw [ncard_neighborSet, degree_crownGraph], diam_crownGraph hk, ?_, ?_⟩
  · intro u v i huv; rw [crownGraph_neighborSphereCount_eq hk]; fin_cases i <;> dsimp
    · obtain ⟨h1, h2⟩ := (dist_crownGraph_eq_one_iff u v).mp huv
      rw [show (Finset.univ.filter fun w : Fin 2 × Fin k ↦
          (crownGraph k).Adj v w ∧ (crownGraph k).dist u w = 0) = {u} by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            hconn.dist_eq_zero_iff]
          exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ crownGraph_adj.mpr ⟨h1.symm, h2.symm⟩, h.symm⟩⟩,
        Finset.card_singleton, crownGraphArray_c]; rfl
    · obtain ⟨h1, h2⟩ := (dist_crownGraph_eq_two_iff hk u v).mp huv
      rw [card_filter_prod_fst_of_iff _ (1 - u.1) (fun m ↦ m ≠ u.2 ∧ m ≠ v.2) (fun w ↦ by
          simp only [crownGraph_adj, dist_crownGraph_eq_one_iff]
          exact ⟨fun ⟨⟨_, hw2⟩, hu1, hu2⟩ ↦ ⟨fin_two_ne_iff.mp hu1.symm, hu2.symm, hw2.symm⟩,
            fun ⟨hw1, hwu, hwv⟩ ↦ ⟨⟨h1 ▸ hw1 ▸ fin_two_ne_self_sub u.1, hwv.symm⟩,
              ⟨hw1 ▸ fin_two_ne_self_sub u.1, hwu.symm⟩⟩⟩),
        card_univ_erase_pair u.2 v.2 h2, crownGraphArray_c]; simp
    · obtain ⟨h1, h2⟩ := (dist_crownGraph_eq_three_iff hk u v).mp huv
      rw [card_filter_prod_fst_of_iff _ u.1 (fun m ↦ m ≠ u.2) (fun w ↦ by
          simp only [crownGraph_adj, dist_crownGraph_eq_two_iff hk]
          exact ⟨fun ⟨_, hu1, hu2⟩ ↦ ⟨hu1.symm, hu2.symm⟩,
            fun ⟨hw1, hwu⟩ ↦ ⟨⟨hw1 ▸ h1.symm, h2 ▸ hwu.symm⟩, ⟨hw1.symm, hwu.symm⟩⟩⟩),
        card_univ_ne u.2, crownGraphArray_c]; simp
  · intro u v i huv; rw [crownGraph_neighborSphereCount_eq hk]; fin_cases i <;> dsimp
    · obtain rfl : u = v := hconn.dist_eq_zero_iff.mp huv
      rw [show (Finset.univ.filter fun w : Fin 2 × Fin k ↦
          (crownGraph k).Adj u w ∧ (crownGraph k).dist u w = 1) =
          (crownGraph k).neighborFinset u by ext w; simp [mem_neighborFinset, dist_eq_one_iff_adj],
        card_neighborFinset_eq_degree, degree_crownGraph, crownGraphArray_b]; simp
    · obtain ⟨h1, h2⟩ := (dist_crownGraph_eq_one_iff u v).mp huv
      rw [card_filter_prod_fst_of_iff _ u.1 (fun m ↦ m ≠ u.2 ∧ m ≠ v.2) (fun w ↦ by
          simp only [crownGraph_adj, dist_crownGraph_eq_two_iff hk]
          exact ⟨fun ⟨⟨_, hw2⟩, hu1, hu2⟩ ↦ ⟨hu1.symm, hu2.symm, hw2.symm⟩,
            fun ⟨hw1, hwu, hwv⟩ ↦ ⟨⟨hw1 ▸ h1.symm, hwv.symm⟩, ⟨hw1.symm, hwu.symm⟩⟩⟩),
        card_univ_erase_pair u.2 v.2 h2, crownGraphArray_b]; simp
    · obtain ⟨h1, h2⟩ := (dist_crownGraph_eq_two_iff hk u v).mp huv
      rw [show (Finset.univ.filter fun w : Fin 2 × Fin k ↦
          (crownGraph k).Adj v w ∧ (crownGraph k).dist u w = 3) = {(1 - u.1, u.2)} by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            crownGraph_adj, dist_crownGraph_eq_three_iff hk]
          exact ⟨fun ⟨_, hu1, hu2⟩ ↦ Prod.ext (fin_two_ne_iff.mp hu1.symm) hu2.symm,
            fun hw ↦ hw ▸ ⟨⟨h1 ▸ fin_two_ne_self_sub u.1, h2.symm⟩,
              ⟨fin_two_ne_self_sub u.1, rfl⟩⟩⟩,
        Finset.card_singleton, crownGraphArray_b]; simp

/-- **Erratum witness on `ZMod 6` for Section 6 (line 309)**: For $G = \mathbb{Z}/6\mathbb{Z}$
and $H = \langle 3 \rangle = \{0, 3\}$, we have $1 < |H| = 2 < 6 = |G|$ and there exists a
Type 1 coset pair whose induced component in $\Gamma_{G,H}$ is isomorphic to `crownGraph 2`,
which is disconnected and hence not distance-regular. -/
theorem exists_type1Pair_crownGraph_two_not_isDistanceRegular :
    let H : AddSubgroup (ZMod 6) := AddSubgroup.zmultiples (3 : ZMod 6)
    1 < Nat.card H ∧ Nat.card H < Nat.card (ZMod 6) ∧
      ∃ p : Type1CosetPair H,
        Nonempty (crownGraph 2 ≃g (subgroupSumGraph (ZMod 6) H).induce
          {x : ZMod 6 | (x : ZMod 6 ⧸ H) = type1PairCoset H p ∨
            (x : ZMod 6 ⧸ H) = -type1PairCoset H p}) ∧
        ¬ (crownGraph 2).Connected ∧
        ∀ val ρ arr, ¬ (crownGraph 2).IsDistanceRegular val ρ arr := by
  intro H
  have hH_mem : ∀ x : ZMod 6, x ∈ H ↔ x = 0 ∨ x = 3 := fun x ↦ by
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [← hk, show k = (k / 2) * 2 + k % 2 by omega, add_zsmul, mul_zsmul,
        show (2 : ℤ) • (3 : ZMod 6) = 0 by decide, smul_zero, zero_add]
      rcases Int.emod_two_eq_zero_or_one k with h0 | h0 <;> rw [h0] <;> decide
    · rcases hx with rfl | rfl <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
  let eH : Bool ≃ H :=
    { toFun := fun b ↦ if b then ⟨3, (hH_mem 3).mpr (.inr rfl)⟩ else ⟨0, (hH_mem 0).mpr (.inl rfl)⟩
      invFun := fun x ↦ decide (x.1 = 3)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by rcases (hH_mem x).mp hx with rfl | rfl <;> rfl }
  have hcardH : Nat.card H = 2 := by
    rw [← Nat.card_congr eH, Nat.card_eq_fintype_card, Fintype.card_bool]
  have h1 : IsType1Coset H ((1 : ZMod 6) : ZMod 6 ⧸ H) := by
    rw [isType1Coset_mk_iff, hH_mem]; decide
  obtain ⟨⟨p, _⟩, _⟩ := (type1CosetPairBoolEquiv H).surjective ⟨((1 : ZMod 6) : ZMod 6 ⧸ H), h1⟩
  have hcardG : Nat.card (ZMod 6) = 6 := by simp
  have hiso := subgroupType1PairIso H p; rw [hcardH] at hiso
  exact ⟨by omega, by omega, p, ⟨hiso⟩, not_connected_crownGraph_two,
    not_isDistanceRegular_crownGraph_two⟩

end CrownGraph

/-! ### 4. Turán Extremality of $K_{2d+b} \setminus M_{2d}$ (Lines 316–320) -/

section TuranProperty

/-- Explicit graph isomorphism between `(cocktailPartyGraph d).completeJoin
(⊤ : SimpleGraph (Fin b))` (i.e. $K_{2d + b} \setminus M_{2d}$) and
`turanGraph (2 * d + b) (d + b)`. -/
def completeJoin_cocktailPartyGraph_top_iso_turanGraph (d b : ℕ) :
    (cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b)) ≃g
      turanGraph (2 * d + b) (d + b) where
  toFun
    | .inl (j, false) => ⟨j.val, by omega⟩
    | .inr k => ⟨d + k.val, by omega⟩
    | .inl (j, true) => ⟨d + b + j.val, by omega⟩
  invFun x :=
    if h1 : x.val < d then .inl (⟨x.val, h1⟩, false)
    else if h2 : x.val < d + b then .inr ⟨x.val - d, by omega⟩
    else .inl (⟨x.val - (d + b), by omega⟩, true)
  left_inv := by
    rintro (⟨j, _ | _⟩ | k)
    · simp [j.isLt]
    · simp [show ¬ (d + b + j.val < d) by omega, show ¬ (d + b + j.val < d + b) by omega]
    · simp [show ¬ (d + k.val < d) by omega, show d + k.val < d + b by omega]
  right_inv x := by
    ext; dsimp only; split_ifs <;> dsimp only <;> omega
  map_rel_iff' := by
    have hm1 : ∀ j : Fin d, j.val % (d + b) = j.val := fun j ↦ Nat.mod_eq_of_lt (by omega)
    have hm2 : ∀ j : Fin d, (d + b + j.val) % (d + b) = j.val := fun j ↦ by
      rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
    have hm3 : ∀ k : Fin b, (d + k.val) % (d + b) = d + k.val := fun k ↦ Nat.mod_eq_of_lt (by omega)
    rintro (⟨i, bi⟩ | i) (⟨j, bj⟩ | j)
    · cases bi <;> cases bj <;> simp [turanGraph_adj, hm1, hm2, Fin.ext_iff]
    · cases bi <;> simp [turanGraph_adj, hm1, hm2, hm3] <;> omega
    · cases bj <;> simp [turanGraph_adj, hm1, hm2, hm3] <;> omega
    · simp [turanGraph_adj, hm3, Fin.ext_iff]

/-- Whenever `0 < d + b`, $K_{2d+b} \setminus M_{2d}$ contains no clique of order `d + b + 1`. -/
theorem cliqueFree_completeJoin_cocktailPartyGraph_top {d b : ℕ} (hdb : 0 < d + b) :
    ((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).CliqueFree (d + b + 1) :=
  (turanGraph_cliqueFree hdb).comap
    (completeJoin_cocktailPartyGraph_top_iso_turanGraph d b).isContained

/-- **Section 6 (lines 318–320)**: Whenever `0 < d + b`, $K_{2d+b} \setminus M_{2d}$ is
`(d + b)`-Turán-maximal: it maximizes the number of edges among all `(d + b + 1)`-clique-free
graphs on the same vertex set. -/
theorem isTuranMaximal_completeJoin_cocktailPartyGraph_top {d b : ℕ} (hdb : 0 < d + b) :
    ((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).IsTuranMaximal (d + b) :=
  isTuranMaximal_of_iso (completeJoin_cocktailPartyGraph_top_iso_turanGraph d b) hdb

/-- Any `(d + b + 1)`-clique-free graph on `(Fin d × Bool) ⊕ Fin b` (`0 < d + b`) has at most
as many edges as $K_{2d+b} \setminus M_{2d}$. -/
theorem card_edgeFinset_le_completeJoin_cocktailPartyGraph_top {d b : ℕ} (hdb : 0 < d + b)
    (G : SimpleGraph ((Fin d × Bool) ⊕ Fin b)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree (d + b + 1)) :
    G.edgeFinset.card ≤
      ((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).edgeFinset.card :=
  (isTuranMaximal_completeJoin_cocktailPartyGraph_top hdb).2 hcf

private def type3ComponentGraphIsoCompleteJoin (k s : ℕ) :
    type3ComponentGraph k s ≃g
      (cocktailPartyGraph ((k - s) / 2)).completeJoin (⊤ : SimpleGraph (Fin s)) :=
  ⟨Equiv.refl _, by rw [type3ComponentGraph_def]; exact Iff.rfl⟩

private def turanGraphCastIso {n m r : ℕ} (h : n = m) : turanGraph n r ≃g turanGraph m r :=
  ⟨finCongr h, by subst h; simp⟩

/-- Each Type 3 component graph `type3ComponentGraph k s` (`s ≤ k`, `2 ∣ k - s`) is isomorphic to
`turanGraph k ((k - s) / 2 + s)`. -/
def type3ComponentGraph_iso_turanGraph {k s : ℕ} (hsk : s ≤ k) (hdvd : 2 ∣ k - s) :
    type3ComponentGraph k s ≃g turanGraph k ((k - s) / 2 + s) :=
  (type3ComponentGraphIsoCompleteJoin k s).trans
    ((completeJoin_cocktailPartyGraph_top_iso_turanGraph ((k - s) / 2) s).trans
      (turanGraphCastIso (by have := Nat.mul_div_cancel' hdvd; omega)))

/-- Whenever `0 < k`, `s ≤ k`, and `2 ∣ k - s`, `type3ComponentGraph k s` is
`((k - s) / 2 + s)`-Turán-maximal. -/
theorem isTuranMaximal_type3ComponentGraph {k s : ℕ} (hk : 0 < k) (hsk : s ≤ k)
    (hdvd : 2 ∣ k - s) [DecidableRel (type3ComponentGraph k s).Adj] :
    (type3ComponentGraph k s).IsTuranMaximal ((k - s) / 2 + s) :=
  isTuranMaximal_of_iso (type3ComponentGraph_iso_turanGraph hsk hdvd)
    (by have := Nat.mul_div_cancel' hdvd; omega)

end TuranProperty

/-! ### 5. Equitable Partition, Eigenspaces, and Spectrum of $K_{2d+b} \setminus M_{2d}$ -/

section PartialMatchingSpectrum

/-- The $2 \times 2$ equitable quotient matrix $\begin{pmatrix} a - 2 & b \\ a & b - 1
\end{pmatrix}$ for $K_{a+b} \setminus M_a$ partitioned into $a$ covered and $b$ uncovered
vertices. -/
def type3QuotientMatrix (a b : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (a : ℝ) - 2 else (b : ℝ))
    else (if j = 0 then (a : ℝ) else (b : ℝ) - 1)

/-- Definitional unfolding of `type3QuotientMatrix`. -/
theorem type3QuotientMatrix_def (a b : ℕ) :
    type3QuotientMatrix a b =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (a : ℝ) - 2 else (b : ℝ))
        else (if j = 0 then (a : ℝ) else (b : ℝ) - 1) := by rfl

@[simp]
theorem type3QuotientMatrix_apply (a b : ℕ) (i j : Fin 2) :
    type3QuotientMatrix a b i j =
      if i = 0 then (if j = 0 then (a : ℝ) - 2 else (b : ℝ))
      else (if j = 0 then (a : ℝ) else (b : ℝ) - 1) := by rfl

/-- The quadratic factor $X^2 - (a + b - 3) X - (a + 2b - 2)$ of `type3QuotientMatrix a b`. -/
noncomputable def type3Quadratic (a b : ℕ) : ℝ[X] :=
  Polynomial.X ^ 2 - Polynomial.C ((a : ℝ) + (b : ℝ) - 3) * Polynomial.X -
    Polynomial.C ((a : ℝ) + 2 * (b : ℝ) - 2)

/-- Definitional unfolding of `type3Quadratic`. -/
theorem type3Quadratic_def (a b : ℕ) :
    type3Quadratic a b =
      Polynomial.X ^ 2 - Polynomial.C ((a : ℝ) + (b : ℝ) - 3) * Polynomial.X -
        Polynomial.C ((a : ℝ) + 2 * (b : ℝ) - 2) := by rfl

/-- The characteristic polynomial of `type3QuotientMatrix a b` equals `type3Quadratic a b`. -/
theorem charpoly_type3QuotientMatrix (a b : ℕ) :
    (type3QuotientMatrix a b).charpoly = type3Quadratic a b := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, type3Quadratic_def]
  simp only [type3QuotientMatrix_apply, ↓reduceIte, h10]
  rw [show ((a : ℝ) - 2) * ((b : ℝ) - 1) - (b : ℝ) * (a : ℝ) = -((a : ℝ) + 2 * (b : ℝ) - 2) by ring,
    map_neg, show (a : ℝ) - 2 + ((b : ℝ) - 1) = (a : ℝ) + (b : ℝ) - 3 by ring]
  ring

/-- **Section 6 (line 325)**: For `1 ≤ a` and `1 ≤ b`, `type3Quadratic a b` has two distinct real
roots `r₁ < -1` and `0 < r₂`, with `-2 < r₁` whenever `2 ≤ a`. -/
theorem exists_distinct_roots_type3Quadratic {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ r₁ r₂ : ℝ, r₁ < -1 ∧ 0 < r₂ ∧ r₁ ≠ r₂ ∧ (2 ≤ a → -2 < r₁) ∧
      type3Quadratic a b = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ∧
      (type3Quadratic a b).roots = {r₁, r₂} := by
  let B : ℝ := (a : ℝ) + (b : ℝ) - 3; let C₀ : ℝ := (a : ℝ) + 2 * (b : ℝ) - 2
  let Δ : ℝ := B ^ 2 + 4 * C₀
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hΔ_pos : 0 < Δ := by
    rw [show Δ = ((a : ℝ) + (b : ℝ) - 1) ^ 2 + 4 * (b : ℝ) by dsimp [Δ, B, C₀]; ring]; positivity
  let r₁ := (B - Real.sqrt Δ) / 2; let r₂ := (B + Real.sqrt Δ) / 2
  have hsum : r₁ + r₂ = B := by dsimp [r₁, r₂]; ring
  have hprod : r₁ * r₂ = -C₀ := by dsimp [r₁, r₂]; nlinarith [Real.sq_sqrt hΔ_pos.le]
  have hfac : type3Quadratic a b =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    rw [type3Quadratic_def, show (a : ℝ) + (b : ℝ) - 3 = r₁ + r₂ by linarith [hsum],
      show (a : ℝ) + 2 * (b : ℝ) - 2 = -(r₁ * r₂) by linarith [hprod], map_add, map_neg, map_mul]
    ring
  have hneg1 : (-1 - r₁) * (-1 - r₂) = -(b : ℝ) := by dsimp [B, C₀] at hsum hprod; linarith
  have hr_lt : r₁ < r₂ := by have := Real.sqrt_pos.mpr hΔ_pos; dsimp [r₁, r₂]; linarith
  have hr1_lt : r₁ < -1 := by by_contra! h; nlinarith
  have hr2_gt : -1 < r₂ := by by_contra! h; nlinarith
  have hr2_pos : 0 < r₂ := by by_contra! h; dsimp [C₀] at hprod; nlinarith
  refine ⟨r₁, r₂, hr1_lt, hr2_pos, hr_lt.ne, fun ha2 ↦ ?_, hfac, ?_⟩
  · have ha2' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have hval : (-2 - r₁) * (-2 - r₂) = (a : ℝ) := by dsimp [B, C₀] at hsum hprod; linarith
    by_contra! h; nlinarith
  · rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁)
      (Polynomial.X_sub_C_ne_zero r₂)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma sum_ite_ne_mul {α : Type*} [Fintype α] [DecidableEq α] (i : α) (f : α → ℝ) :
    (∑ j : α, (if i ≠ j then (1 : ℝ) else 0) * f j) = (∑ j : α, f j) - f i := by
  have hcongr : ∑ j ∈ Finset.univ.erase i, (if i ≠ j then (1 : ℝ) else 0) * f j =
      ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (if i ≠ j then (1 : ℝ) else 0) * f j)
      (Finset.mem_univ i), show (if i ≠ i then (1 : ℝ) else 0) = 0 by simp, zero_mul, zero_add,
    hcongr, eq_sub_iff_add_eq, add_comm]
  exact Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)

private lemma adjMatrix_mulVec_completeJoin_cocktailPartyGraph_top (d b : ℕ)
    (v : (Fin d × Bool) ⊕ Fin b → ℝ) :
    (∀ i : Fin d, ∀ bi : Bool,
      (((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ *ᵥ v)
        (.inl (i, bi)) =
      (∑ j : Fin d, (v (.inl (j, true)) + v (.inl (j, false)))) -
        (v (.inl (i, true)) + v (.inl (i, false))) + ∑ k : Fin b, v (.inr k)) ∧
    (∀ k : Fin b,
      (((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ *ᵥ v)
        (.inr k) =
      (∑ j : Fin d, (v (.inl (j, true)) + v (.inl (j, false)))) +
        (∑ l : Fin b, v (.inr l)) - v (.inr k)) := by
  refine ⟨fun i bi ↦ ?_, fun k ↦ ?_⟩
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [adjMatrix_apply, completeJoin_adj_inl, cocktailPartyGraph_adj,
      completeJoin_adj_inl_inr, ↓reduceIte, one_mul, Fintype.sum_bool, ← mul_add]
    rw [sum_ite_ne_mul i (fun j ↦ v (.inl (j, true)) + v (.inl (j, false)))]
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [adjMatrix_apply, completeJoin_adj_inr_inl, ↓reduceIte, one_mul,
      completeJoin_adj_inr, top_adj, Fintype.sum_bool]
    rw [sum_ite_ne_mul k (fun l ↦ v (.inr l)), add_sub_assoc]

/-- Equitable partition of `(Fin d × Bool) ⊕ Fin b` into matching-covered vertices (`0`) and
uncovered vertices (`1`). -/
def type3Partition (d b : ℕ) : (Fin d × Bool) ⊕ Fin b → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- **Section 6 (lines 332–333)**: For `1 ≤ d` and `1 ≤ b`, `type3Partition d b` is an equitable
partition of `((cocktailPartyGraph d).completeJoin ⊤).adjMatrix ℝ` with quotient matrix
`type3QuotientMatrix (2 * d) b`. -/
theorem isEquitablePartition_completeJoin_cocktailPartyGraph_top {d b : ℕ}
    (_hd : 1 ≤ d) (_hb : 1 ≤ b) :
    Matrix.IsEquitablePartition (type3Partition d b) (type3QuotientMatrix (2 * d) b)
      (((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ) := by
  have hsum_d : ∀ i : Fin d, (∑ j : Fin d, if i ≠ j then (1 : ℝ) else 0) = (d : ℝ) - 1 := fun i ↦ by
    simpa [Finset.sum_const, nsmul_eq_mul] using sum_ite_ne_mul i (fun _ ↦ (1 : ℝ))
  have hsum_b : ∀ k : Fin b, (∑ l : Fin b, if k ≠ l then (1 : ℝ) else 0) = (b : ℝ) - 1 := fun k ↦ by
    simpa [Finset.sum_const, nsmul_eq_mul] using sum_ite_ne_mul k (fun _ ↦ (1 : ℝ))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  intro u c; rw [Finset.sum_filter, Fintype.sum_sum_type]
  rcases u with ⟨i, bi⟩ | k <;> fin_cases c <;> dsimp
  · simp only [type3Partition, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, h10, Finset.sum_const_zero,
      add_zero, type3QuotientMatrix_apply, completeJoin_adj_inl, cocktailPartyGraph_adj,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, hsum_d i]
    push_cast; ring
  · simp [type3Partition, type3QuotientMatrix_apply]
  · simp [type3Partition, type3QuotientMatrix_apply, h10]; ring
  · simp only [type3Partition, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, h10, h10.symm,
      Finset.sum_const_zero, zero_add, type3QuotientMatrix_apply, completeJoin_adj_inr, top_adj,
      hsum_b k]

/-- Indicator vector `(1^a, 0^b)` supported on the matching-covered vertices. -/
def type3TopVecA (d b : ℕ) : ((Fin d × Bool) ⊕ Fin b) → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

/-- Indicator vector `(0^a, 1^b)` supported on the uncovered vertices. -/
def type3TopVecB (d b : ℕ) : ((Fin d × Bool) ⊕ Fin b) → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- The $2$-dimensional invariant subspace spanned by `(1^a, 0^b)` and `(0^a, 1^b)`. -/
def type3InvariantSubspace (d b : ℕ) : Submodule ℝ (((Fin d × Bool) ⊕ Fin b) → ℝ) :=
  Submodule.span ℝ {type3TopVecA d b, type3TopVecB d b}

/-- The orthogonal complement of `type3InvariantSubspace d b`, consisting of vectors summing to `0`
on both the covered part and the uncovered part. -/
def type3OrthogonalSubspace (d b : ℕ) : Submodule ℝ (((Fin d × Bool) ⊕ Fin b) → ℝ) where
  carrier := {v | (∑ x : Fin d × Bool, v (.inl x)) = 0 ∧ (∑ k : Fin b, v (.inr k)) = 0}
  add_mem' hx hy := ⟨by simp [Finset.sum_add_distrib, hx.1, hy.1],
    by simp [Finset.sum_add_distrib, hx.2, hy.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c x hx := ⟨by simp [← Finset.mul_sum, hx.1], by simp [← Finset.mul_sum, hx.2]⟩

/-- Pair-difference `0`-eigenspace of $K_{2d+b} \setminus M_{2d}$ (dimension `d`). -/
def type3ZeroEigenSubspace (d b : ℕ) : Submodule ℝ (((Fin d × Bool) ⊕ Fin b) → ℝ) where
  carrier := {v | (∀ i : Fin d, v (.inl (i, true)) + v (.inl (i, false)) = 0) ∧
    (∀ k : Fin b, v (.inr k) = 0)}
  add_mem' hx hy := ⟨fun i ↦ by simp only [Pi.add_apply]; linarith [hx.1 i, hy.1 i],
    fun k ↦ by simp [hx.2 k, hy.2 k]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ rfl⟩
  smul_mem' c x hx := ⟨fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hx.1 i,
    fun k ↦ by simp [hx.2 k]⟩

/-- Pair-symmetric zero-sum `(-2)`-eigenspace of $K_{2d+b} \setminus M_{2d}$ (dim `d - 1`). -/
def type3NegTwoEigenSubspace (d b : ℕ) : Submodule ℝ (((Fin d × Bool) ⊕ Fin b) → ℝ) where
  carrier := {v | (∀ i : Fin d, v (.inl (i, true)) = v (.inl (i, false))) ∧
    (∑ i : Fin d, v (.inl (i, true)) = 0) ∧ (∀ k : Fin b, v (.inr k) = 0)}
  add_mem' hx hy := ⟨fun i ↦ by simp [hx.1 i, hy.1 i],
    by simp [Finset.sum_add_distrib, hx.2.1, hy.2.1], fun k ↦ by simp [hx.2.2 k, hy.2.2 k]⟩
  zero_mem' := ⟨fun _ ↦ rfl, by simp, fun _ ↦ rfl⟩
  smul_mem' c x hx := ⟨fun i ↦ by simp [hx.1 i], by simp [← Finset.mul_sum, hx.2.1],
    fun k ↦ by simp [hx.2.2 k]⟩

/-- Uncovered-part zero-sum `(-1)`-eigenspace of $K_{2d+b} \setminus M_{2d}$ (dim `b - 1`). -/
def type3NegOneEigenSubspace (d b : ℕ) : Submodule ℝ (((Fin d × Bool) ⊕ Fin b) → ℝ) where
  carrier := {v | (∀ x : Fin d × Bool, v (.inl x) = 0) ∧ (∑ k : Fin b, v (.inr k) = 0)}
  add_mem' hx hy := ⟨fun x ↦ by simp [hx.1 x, hy.1 x], by simp [Finset.sum_add_distrib, hx.2, hy.2]⟩
  zero_mem' := ⟨fun _ ↦ rfl, by simp⟩
  smul_mem' c x hx := ⟨fun y ↦ by simp [hx.1 y], by simp [← Finset.mul_sum, hx.2]⟩

private lemma mem_type3InvariantSubspace_iff_span {d b : ℕ}
    (v : ((Fin d × Bool) ⊕ Fin b) → ℝ) :
    v ∈ type3InvariantSubspace d b ↔
      ∃ c₀ c₁ : ℝ, v = c₀ • type3TopVecA d b + c₁ • type3TopVecB d b := by
  rw [type3InvariantSubspace, Submodule.mem_span_pair]; simp only [eq_comm]

/-- A vector lies in `type3OrthogonalSubspace d b` iff it is orthogonal to every vector in
`type3InvariantSubspace d b`. -/
theorem mem_type3OrthogonalSubspace_iff_dotProduct {d b : ℕ}
    (v : ((Fin d × Bool) ⊕ Fin b) → ℝ) :
    v ∈ type3OrthogonalSubspace d b ↔ ∀ w ∈ type3InvariantSubspace d b, w ⬝ᵥ v = 0 := by
  constructor
  · rintro ⟨hv1, hv2⟩ w hw
    obtain ⟨c₀, c₁, rfl⟩ := (mem_type3InvariantSubspace_iff_span w).mp hw
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, type3TopVecA, type3TopVecB,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero, add_zero, zero_add,
      ← Finset.mul_sum, hv1, hv2, mul_zero]
  · intro h
    have ha := h (type3TopVecA d b) (Submodule.subset_span (Set.mem_insert _ _))
    have hb := h (type3TopVecB d b) (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    simp only [dotProduct, type3TopVecA, type3TopVecB, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, one_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at ha hb
    exact ⟨ha, hb⟩

/-- Pairwise orthogonality among `type3ZeroEigenSubspace`, `type3NegTwoEigenSubspace`, and
`type3NegOneEigenSubspace`, and inclusion of all three in `type3OrthogonalSubspace`. -/
theorem dotProduct_type3Subspaces_zero {d b : ℕ} :
    (∀ v ∈ type3ZeroEigenSubspace d b, v ∈ type3OrthogonalSubspace d b) ∧
    (∀ v ∈ type3NegTwoEigenSubspace d b, v ∈ type3OrthogonalSubspace d b) ∧
    (∀ v ∈ type3NegOneEigenSubspace d b, v ∈ type3OrthogonalSubspace d b) ∧
    (∀ v ∈ type3ZeroEigenSubspace d b, ∀ w ∈ type3NegTwoEigenSubspace d b, v ⬝ᵥ w = 0) ∧
    (∀ v ∈ type3ZeroEigenSubspace d b, ∀ w ∈ type3NegOneEigenSubspace d b, v ⬝ᵥ w = 0) ∧
    (∀ v ∈ type3NegTwoEigenSubspace d b, ∀ w ∈ type3NegOneEigenSubspace d b, v ⬝ᵥ w = 0) := by
  refine ⟨fun v hv ↦ ⟨?_, by simp [hv.2]⟩, fun v hv ↦ ⟨?_, by simp [hv.2.2]⟩,
    fun v hv ↦ ⟨by simp [hv.1], hv.2⟩, fun v hv w hw ↦ ?_, fun v hv w hw ↦ ?_,
    fun v hv w hw ↦ ?_⟩
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ ↦ by simpa [Fintype.sum_bool] using hv.1 i
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, ← hv.1, ← two_mul, ← Finset.mul_sum, hv.2.1, mul_zero]
  · simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [← hw.1 i, ← add_mul, hv.1 i, zero_mul],
      Finset.sum_eq_zero fun k _ ↦ by simp [hv.2 k], add_zero]
  · simp [dotProduct, Fintype.sum_sum_type, hw.1, hv.2]
  · simp [dotProduct, Fintype.sum_sum_type, hw.1, hv.2.2]

/-- Every vector in `type3ZeroEigenSubspace d b` is a `0`-eigenvector of
`(cocktailPartyGraph d).completeJoin ⊤`. -/
theorem adjMatrix_mulVec_of_mem_type3ZeroEigenSubspace {d b : ℕ}
    {v : ((Fin d × Bool) ⊕ Fin b) → ℝ} (hv : v ∈ type3ZeroEigenSubspace d b) :
    ((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ *ᵥ v =
      (0 : ℝ) • v := by
  have hact := adjMatrix_mulVec_completeJoin_cocktailPartyGraph_top d b v
  have hS : ∑ j : Fin d, (v (.inl (j, true)) + v (.inl (j, false))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hv.1 j
  have hB : ∑ k : Fin b, v (.inr k) = 0 := Finset.sum_eq_zero fun k _ ↦ hv.2 k
  ext (⟨i, bi⟩ | k)
  · rw [hact.1 i bi, hS, hB, hv.1 i]; simp
  · rw [hact.2 k, hS, hB]; simp [hv.2 k]

/-- Every vector in `type3NegTwoEigenSubspace d b` is a `(-2)`-eigenvector of
`(cocktailPartyGraph d).completeJoin ⊤`. -/
theorem adjMatrix_mulVec_of_mem_type3NegTwoEigenSubspace {d b : ℕ}
    {v : ((Fin d × Bool) ⊕ Fin b) → ℝ} (hv : v ∈ type3NegTwoEigenSubspace d b) :
    ((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ *ᵥ v =
      (-2 : ℝ) • v := by
  have hact := adjMatrix_mulVec_completeJoin_cocktailPartyGraph_top d b v
  have hS : ∑ j : Fin d, (v (.inl (j, true)) + v (.inl (j, false))) = 0 := by
    simp_rw [← hv.1, ← two_mul, ← Finset.mul_sum, hv.2.1, mul_zero]
  have hB : ∑ k : Fin b, v (.inr k) = 0 := Finset.sum_eq_zero fun k _ ↦ hv.2.2 k
  ext (⟨i, bi⟩ | k)
  · rw [hact.1 i bi, hS, hB, Pi.smul_apply, smul_eq_mul]; cases bi <;> linarith [hv.1 i]
  · rw [hact.2 k, hS, hB]; simp [hv.2.2 k]

/-- Every vector in `type3NegOneEigenSubspace d b` is a `(-1)`-eigenvector of
`(cocktailPartyGraph d).completeJoin ⊤`. -/
theorem adjMatrix_mulVec_of_mem_type3NegOneEigenSubspace {d b : ℕ}
    {v : ((Fin d × Bool) ⊕ Fin b) → ℝ} (hv : v ∈ type3NegOneEigenSubspace d b) :
    ((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ *ᵥ v =
      (-1 : ℝ) • v := by
  have hact := adjMatrix_mulVec_completeJoin_cocktailPartyGraph_top d b v
  have hS : ∑ j : Fin d, (v (.inl (j, true)) + v (.inl (j, false))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hv.1]
  ext (⟨i, bi⟩ | k)
  · rw [hact.1 i bi, hS, hv.2]; simp [hv.1]
  · rw [hact.2 k, hS, hv.2]; simp

private lemma sum_fin_eq_zero_add_succ {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, hn⟩ + ∑ k : Fin (n - 1), f ⟨k.1 + 1, by omega⟩ := by
  rw [← (finCongr (Nat.sub_add_cancel hn)).sum_comp, Fin.sum_univ_succ]; congr 1

private def zeroSumVec {n : ℕ} (hn : 1 ≤ n) (g : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if _ : i.1 = 0 then -(∑ k : Fin (n - 1), g k) else g ⟨i.1 - 1, by have := i.2; omega⟩

private lemma sum_zeroSumVec {n : ℕ} (hn : 1 ≤ n) (g : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, zeroSumVec hn g i = 0 := by
  rw [sum_fin_eq_zero_add_succ hn]; simp [zeroSumVec]

private lemma zeroSumVec_succ {n : ℕ} (hn : 1 ≤ n) (g : Fin (n - 1) → ℝ) (k : Fin (n - 1))
    (hk : k.1 + 1 < n) : zeroSumVec hn g ⟨k.1 + 1, hk⟩ = g k := by simp [zeroSumVec]

private lemma zeroSumVec_add {n : ℕ} (hn : 1 ≤ n) (g₁ g₂ : Fin (n - 1) → ℝ) (i : Fin n) :
    zeroSumVec hn (g₁ + g₂) i = zeroSumVec hn g₁ i + zeroSumVec hn g₂ i := by
  by_cases h : i.1 = 0
  · simp only [zeroSumVec, h, ↓reduceDIte, Pi.add_apply, Finset.sum_add_distrib]; ring
  · simp [zeroSumVec, h]

private lemma zeroSumVec_smul {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (g : Fin (n - 1) → ℝ) (i : Fin n) :
    zeroSumVec hn (c • g) i = c * zeroSumVec hn g i := by
  by_cases h : i.1 = 0 <;> simp [zeroSumVec, h, Finset.mul_sum]

private lemma zeroSumVec_eq_self {n : ℕ} (hn : 1 ≤ n) {f : Fin n → ℝ}
    (hsum : ∑ i : Fin n, f i = 0) (i : Fin n) :
    zeroSumVec hn (fun k ↦ f ⟨k.1 + 1, by omega⟩) i = f i := by
  by_cases h : i.1 = 0
  · have hs := hsum; rw [sum_fin_eq_zero_add_succ hn] at hs
    simp only [zeroSumVec, h, ↓reduceDIte]; rw [show i = ⟨0, hn⟩ from Fin.ext h]; linarith
  · simp only [zeroSumVec, h, ↓reduceDIte]
    congr 1; exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h))

private def type3InvariantEquiv {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] type3InvariantSubspace d b where
  toFun c := ⟨c 0 • type3TopVecA d b + c 1 • type3TopVecB d b,
    (mem_type3InvariantSubspace_iff_span _).mpr ⟨c 0, c 1, rfl⟩⟩
  invFun v := ![v.1 (.inl (⟨0, hd⟩, true)), v.1 (.inr ⟨0, hb⟩)]
  map_add' _ _ := Subtype.ext (funext fun x ↦ by rcases x with u | k <;> (simp; ring))
  map_smul' _ _ := Subtype.ext (funext fun x ↦ by rcases x with u | k <;> (simp; ring))
  left_inv c := by ext i; fin_cases i <;> simp [type3TopVecA, type3TopVecB]
  right_inv v := by
    obtain ⟨c₀, c₁, hc⟩ := (mem_type3InvariantSubspace_iff_span v.1).mp v.2
    apply Subtype.ext; ext (u | k) <;> simp [hc, type3TopVecA, type3TopVecB]

private lemma type3InvariantEquiv_apply {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) (c : Fin 2 → ℝ) :
    (type3InvariantEquiv hd hb c).1 = c 0 • type3TopVecA d b + c 1 • type3TopVecB d b := rfl

private lemma type3InvariantEquiv_symm_apply {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b)
    (v : type3InvariantSubspace d b) :
    (type3InvariantEquiv hd hb).symm v = ![v.1 (.inl (⟨0, hd⟩, true)), v.1 (.inr ⟨0, hb⟩)] := rfl

/-- Dimension of `type3InvariantSubspace d b` (`1 ≤ d`, `1 ≤ b`) is `2`. -/
theorem finrank_type3InvariantSubspace {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) :
    Module.finrank ℝ (type3InvariantSubspace d b) = 2 := by
  rw [← (type3InvariantEquiv hd hb).finrank_eq, Module.finrank_fin_fun]

/-- Dimension of `type3ZeroEigenSubspace d b` is `d`. -/
theorem finrank_type3ZeroEigenSubspace (d b : ℕ) :
    Module.finrank ℝ (type3ZeroEigenSubspace d b) = d := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] type3ZeroEigenSubspace d b :=
    { toFun := fun f ↦ ⟨Sum.elim (fun p ↦ if p.2 then f p.1 else -f p.1) (fun _ ↦ 0),
        ⟨fun i ↦ by simp, fun _ ↦ rfl⟩⟩
      invFun := fun v i ↦ v.1 (.inl (i, true))
      map_add' := fun _ _ ↦ Subtype.ext (funext fun x ↦ by
        rcases x with ⟨i, _ | _⟩ | k <;> simp [Pi.add_apply]; ring)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun x ↦ by rcases x with ⟨i, _ | _⟩ | k <;> simp)
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun v ↦ Subtype.ext (funext fun x ↦ by
        rcases x with ⟨i, _ | _⟩ | k <;> [(simp; linarith [v.2.1 i]); simp; simp [v.2.2 k]]) }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Dimension of `type3NegTwoEigenSubspace d b` (`1 ≤ d`) is `d - 1`. -/
theorem finrank_type3NegTwoEigenSubspace {d : ℕ} (hd : 1 ≤ d) (b : ℕ) :
    Module.finrank ℝ (type3NegTwoEigenSubspace d b) = d - 1 := by
  let e : (Fin (d - 1) → ℝ) ≃ₗ[ℝ] type3NegTwoEigenSubspace d b :=
    { toFun := fun g ↦ ⟨Sum.elim (fun p ↦ zeroSumVec hd g p.1) (fun _ ↦ 0),
        ⟨fun _ ↦ rfl, sum_zeroSumVec hd g, fun _ ↦ rfl⟩⟩
      invFun := fun v k ↦ v.1 (.inl (⟨k.1 + 1, by omega⟩, true))
      map_add' := fun _ _ ↦ Subtype.ext (funext fun x ↦ by rcases x with ⟨i, _⟩ | k <;>
        simp [zeroSumVec_add])
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun x ↦ by rcases x with ⟨i, _⟩ | k <;>
        simp [zeroSumVec_smul])
      left_inv := fun _ ↦ funext fun _ ↦ by simp [zeroSumVec_succ]
      right_inv := fun v ↦ Subtype.ext (funext fun x ↦ by
        rcases x with ⟨i, bi⟩ | k
        · have hv := zeroSumVec_eq_self hd v.2.2.1 i
          cases bi <;> [simpa [v.2.1 i] using hv; simpa using hv]
        · simp [v.2.2.2 k]) }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Dimension of `type3NegOneEigenSubspace d b` (`1 ≤ b`) is `b - 1`. -/
theorem finrank_type3NegOneEigenSubspace (d : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    Module.finrank ℝ (type3NegOneEigenSubspace d b) = b - 1 := by
  let e : (Fin (b - 1) → ℝ) ≃ₗ[ℝ] type3NegOneEigenSubspace d b :=
    { toFun := fun h ↦ ⟨Sum.elim (fun _ ↦ 0) (fun k ↦ zeroSumVec hb h k),
        ⟨fun _ ↦ rfl, sum_zeroSumVec hb h⟩⟩
      invFun := fun v k ↦ v.1 (.inr ⟨k.1 + 1, by omega⟩)
      map_add' := fun _ _ ↦ Subtype.ext (funext fun x ↦ by rcases x with p | k <;>
        simp [zeroSumVec_add])
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun x ↦ by rcases x with p | k <;>
        simp [zeroSumVec_smul])
      left_inv := fun _ ↦ funext fun _ ↦ by simp [zeroSumVec_succ]
      right_inv := fun v ↦ Subtype.ext (funext fun x ↦ by
        rcases x with p | k <;> [simp [v.2.1 p]; simpa using zeroSumVec_eq_self hb v.2.2 k]) }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private noncomputable def type3OrthogonalEquiv {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) :
    ((Fin d → ℝ) × (Fin (d - 1) → ℝ) × (Fin (b - 1) → ℝ)) ≃ₗ[ℝ]
      type3OrthogonalSubspace d b where
  toFun := fun (f, g, h) ↦
    ⟨Sum.elim (fun p ↦ if p.2 then zeroSumVec hd g p.1 + f p.1 else zeroSumVec hd g p.1 - f p.1)
      (fun k ↦ zeroSumVec hb h k), by
      refine ⟨?_, by simp [sum_zeroSumVec]⟩
      rw [Fintype.sum_prod_type]; simp_rw [Sum.elim_inl, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, add_add_sub_cancel, ← two_mul,
        ← Finset.mul_sum, sum_zeroSumVec, mul_zero]⟩
  invFun v :=
    (fun i ↦ (v.1 (.inl (i, true)) - v.1 (.inl (i, false))) / 2,
     fun k ↦ (v.1 (.inl (⟨k.1 + 1, by omega⟩, true)) +
       v.1 (.inl (⟨k.1 + 1, by omega⟩, false))) / 2,
     fun k ↦ v.1 (.inr ⟨k.1 + 1, by omega⟩))
  map_add' _ _ := Subtype.ext (funext fun x ↦ by
    rcases x with ⟨i, _ | _⟩ | k <;> simp [zeroSumVec_add] <;> ring)
  map_smul' _ _ := Subtype.ext (funext fun x ↦ by
    rcases x with ⟨i, _ | _⟩ | k <;> simp [zeroSumVec_smul] <;> ring)
  left_inv := fun (_, _, _) ↦ by ext i <;> simp [zeroSumVec_succ]
  right_inv v := by
    have hs : ∑ j : Fin d, (v.1 (.inl (j, true)) + v.1 (.inl (j, false))) / 2 = 0 := by
      have hv1 := v.2.1; rw [Fintype.sum_prod_type] at hv1; simp_rw [Fintype.sum_bool] at hv1
      rw [← Finset.sum_div, hv1, zero_div]
    apply Subtype.ext; ext (⟨i, bi⟩ | k)
    · have hz := zeroSumVec_eq_self hd hs i
      cases bi <;> [simp only [Sum.elim_inl, Bool.false_eq_true, ↓reduceIte];
        simp only [Sum.elim_inl, ↓reduceIte]] <;> rw [hz] <;> ring
    · simpa using zeroSumVec_eq_self hb v.2.2 k

private lemma type3OrthogonalEquiv_apply {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b)
    (x : (Fin d → ℝ) × (Fin (d - 1) → ℝ) × (Fin (b - 1) → ℝ)) :
    (type3OrthogonalEquiv hd hb x).1 =
      Sum.elim (fun p ↦ if p.2 then zeroSumVec hd x.2.1 p.1 + x.1 p.1
        else zeroSumVec hd x.2.1 p.1 - x.1 p.1) (fun k ↦ zeroSumVec hb x.2.2 k) := rfl

private lemma type3OrthogonalEquiv_symm_apply {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b)
    (v : type3OrthogonalSubspace d b) :
    (type3OrthogonalEquiv hd hb).symm v =
      (fun i ↦ (v.1 (.inl (i, true)) - v.1 (.inl (i, false))) / 2,
       fun k ↦ (v.1 (.inl (⟨k.1 + 1, by omega⟩, true)) +
         v.1 (.inl (⟨k.1 + 1, by omega⟩, false))) / 2,
       fun k ↦ v.1 (.inr ⟨k.1 + 1, by omega⟩)) := rfl

private lemma sum_inl_topVec (d b : ℕ) (c₀ c₁ : ℝ) :
    ∑ x : Fin d × Bool, (c₀ • type3TopVecA d b + c₁ • type3TopVecB d b) (.inl x) =
      (2 * (d : ℝ)) * c₀ := by
  simp only [type3TopVecA, type3TopVecB, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl,
    mul_one, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma sum_inr_topVec (d b : ℕ) (c₀ c₁ : ℝ) :
    ∑ k : Fin b, (c₀ • type3TopVecA d b + c₁ • type3TopVecB d b) (.inr k) = (b : ℝ) * c₁ := by
  simp [type3TopVecA, type3TopVecB]

private lemma isCompl_type3Subspaces {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) :
    IsCompl (type3InvariantSubspace d b) (type3OrthogonalSubspace d b) := by
  have hd_ne : (2 * (d : ℝ)) ≠ 0 := by positivity
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  constructor
  · rw [Submodule.disjoint_def]; intro v hv1 hv2
    obtain ⟨c₀, c₁, rfl⟩ := (mem_type3InvariantSubspace_iff_span v).mp hv1
    have hc0 : (2 * (d : ℝ)) * c₀ = 0 := (sum_inl_topVec d b c₀ c₁).symm.trans hv2.1
    have hc1 : (b : ℝ) * c₁ = 0 := (sum_inr_topVec d b c₀ c₁).symm.trans hv2.2
    simp [(mul_eq_zero.mp hc0).resolve_left hd_ne, (mul_eq_zero.mp hc1).resolve_left hb_ne]
  · rw [codisjoint_iff, eq_top_iff]; intro v _
    let c₀ := (∑ x : Fin d × Bool, v (.inl x)) / (2 * (d : ℝ))
    let c₁ := (∑ k : Fin b, v (.inr k)) / (b : ℝ)
    let y := c₀ • type3TopVecA d b + c₁ • type3TopVecB d b
    have hy : y ∈ type3InvariantSubspace d b :=
      (mem_type3InvariantSubspace_iff_span y).mpr ⟨c₀, c₁, rfl⟩
    have hz : v - y ∈ type3OrthogonalSubspace d b := ⟨by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, y, sum_inl_topVec, c₀]
      rw [mul_div_cancel₀ _ hd_ne, sub_self], by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, y, sum_inr_topVec, c₁]
      rw [mul_div_cancel₀ _ hb_ne, sub_self]⟩
    rw [show v = y + (v - y) by simp]; exact Submodule.add_mem_sup hy hz

/-- **Section 6 (lines 322–334)**: For `1 ≤ d` and `1 ≤ b`, the real adjacency characteristic
polynomial of `(cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))`
($K_{2d+b} \setminus M_{2d}$) is
`type3Quadratic (2 * d) b * X ^ d * (X + 2) ^ (d - 1) * (X + 1) ^ (b - 1)`. -/
theorem charpoly_adjMatrix_completeJoin_cocktailPartyGraph_top {d b : ℕ}
    (hd : 1 ≤ d) (hb : 1 ≤ b) :
    (((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ).charpoly =
      type3Quadratic (2 * d) b * Polynomial.X ^ d * (Polynomial.X + 2) ^ (d - 1) *
        (Polynomial.X + 1) ^ (b - 1) := by
  let A := ((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hSInv : ∀ v ∈ type3InvariantSubspace d b, A.mulVecLin v ∈ type3InvariantSubspace d b := by
    intro v hv; obtain ⟨c₀, c₁, rfl⟩ := (mem_type3InvariantSubspace_iff_span v).mp hv
    have hact := adjMatrix_mulVec_completeJoin_cocktailPartyGraph_top d b
      (c₀ • type3TopVecA d b + c₁ • type3TopVecB d b)
    refine (mem_type3InvariantSubspace_iff_span _).mpr
      ⟨(2 * (d : ℝ) - 2) * c₀ + (b : ℝ) * c₁, 2 * (d : ℝ) * c₀ + ((b : ℝ) - 1) * c₁, ?_⟩
    ext (⟨i, bi⟩ | k)
    · rw [mulVecLin_apply, hact.1 i bi]; simp [type3TopVecA, type3TopVecB]; ring
    · rw [mulVecLin_apply, hact.2 k]; simp [type3TopVecA, type3TopVecB]; ring
  have hTInv : ∀ v ∈ type3OrthogonalSubspace d b, A.mulVecLin v ∈ type3OrthogonalSubspace d b := by
    intro v ⟨hv1, hv2⟩
    have hact := adjMatrix_mulVec_completeJoin_cocktailPartyGraph_top d b v
    have hvA : ∑ j : Fin d, (v (.inl (j, true)) + v (.inl (j, false))) = 0 := by
      simpa [Fintype.sum_prod_type, Fintype.sum_bool] using hv1
    refine ⟨?_, ?_⟩
    · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool, mulVecLin_apply]
      simp only [A, hact.1, hvA, hv2, zero_sub, add_zero]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, hvA, neg_zero, add_zero]
    · simp_rw [mulVecLin_apply]
      simp only [A, hact.2, hvA, zero_add, hv2, zero_sub, Finset.sum_neg_distrib, neg_zero]
  have hfactor : A.charpoly =
      (A.mulVecLin.restrict hSInv).charpoly * (A.mulVecLin.restrict hTInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin A]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant A.mulVecLin
      (isCompl_type3Subspaces hd hb) hSInv hTInv
  have hS : (A.mulVecLin.restrict hSInv).charpoly = type3Quadratic (2 * d) b := by
    have hconj : (type3InvariantEquiv hd hb).conj (type3QuotientMatrix (2 * d) b).mulVecLin =
        A.mulVecLin.restrict hSInv := by
      apply LinearMap.ext; intro v; apply Subtype.ext
      obtain ⟨c₀, c₁, hc⟩ := (mem_type3InvariantSubspace_iff_span v.1).mp v.2
      have hact := adjMatrix_mulVec_completeJoin_cocktailPartyGraph_top d b v.1
      have hc0 : v.1 (.inl (⟨0, hd⟩, true)) = c₀ := by simp [hc, type3TopVecA, type3TopVecB]
      have hc1 : v.1 (.inr ⟨0, hb⟩) = c₁ := by simp [hc, type3TopVecA, type3TopVecB]
      ext (⟨i, bi⟩ | k) <;>
        (rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
           LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearMap.restrict_apply]; dsimp only
         rw [mulVecLin_apply, mulVecLin_apply]; first | rw [hact.1] | rw [hact.2]
         simp only [type3InvariantEquiv_apply, type3InvariantEquiv_symm_apply, Matrix.mulVec,
           dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1, hc,
           Pi.add_apply, Pi.smul_apply, smul_eq_mul, type3TopVecA, type3TopVecB, Sum.elim_inl,
           Sum.elim_inr, mul_one, mul_zero, add_zero, zero_add, Finset.sum_const, Finset.card_univ,
           Fintype.card_fin, nsmul_eq_mul, type3QuotientMatrix_apply, ↓reduceIte, h10, Nat.cast_mul,
           Nat.cast_ofNat]; ring)
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin,
      charpoly_type3QuotientMatrix]
  let f0 : Module.End ℝ (Fin d → ℝ) := 0
  let f2 : Module.End ℝ (Fin (d - 1) → ℝ) := (-2 : ℝ) • (1 : Module.End ℝ (Fin (d - 1) → ℝ))
  let f1 : Module.End ℝ (Fin (b - 1) → ℝ) := (-1 : ℝ) • (1 : Module.End ℝ (Fin (b - 1) → ℝ))
  have hT : (A.mulVecLin.restrict hTInv).charpoly =
      Polynomial.X ^ d * (Polynomial.X + 2) ^ (d - 1) * (Polynomial.X + 1) ^ (b - 1) := by
    have hconj : (type3OrthogonalEquiv hd hb).conj (f0.prodMap (f2.prodMap f1)) =
        A.mulVecLin.restrict hTInv := by
      apply LinearMap.ext; intro v; apply Subtype.ext
      have hact := adjMatrix_mulVec_completeJoin_cocktailPartyGraph_top d b v.1
      have hvA : ∑ j : Fin d, (v.1 (.inl (j, true)) + v.1 (.inl (j, false))) = 0 := by
        simpa [Fintype.sum_prod_type, Fintype.sum_bool] using v.2.1
      have hvB : ∑ k : Fin b, v.1 (.inr k) = 0 := v.2.2
      have hs : ∑ j : Fin d, (v.1 (.inl (j, true)) + v.1 (.inl (j, false))) / 2 = 0 := by
        rw [← Finset.sum_div, hvA, zero_div]
      ext (⟨i, bi⟩ | k)
      · cases bi <;>
        · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearMap.restrict_apply, mulVecLin_apply, A, hact.1, hvA, hvB, zero_sub, add_zero,
            f0, f2, f1, LinearMap.prodMap_apply, LinearMap.zero_apply, LinearMap.smul_apply,
            one_apply_eq_self, type3OrthogonalEquiv_apply, type3OrthogonalEquiv_symm_apply,
            Sum.elim_inl, Pi.zero_apply, Bool.false_eq_true, ↓reduceIte]
          rw [zeroSumVec_smul, zeroSumVec_eq_self hd hs i]; ring
      · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.restrict_apply, mulVecLin_apply, A, hact.2, hvA, zero_add, hvB, zero_sub,
          f0, f2, f1, LinearMap.prodMap_apply, LinearMap.smul_apply, one_apply_eq_self,
          type3OrthogonalEquiv_apply, type3OrthogonalEquiv_symm_apply, Sum.elim_inr]
        rw [zeroSumVec_smul, zeroSumVec_eq_self hb hvB k]; ring
    rw [← hconj, LinearMap.charpoly_eq_of_conj, LinearMap.charpoly_prodMap,
      LinearMap.charpoly_prodMap]
    simp only [f0, f2, f1, LinearMap.charpoly_zero, LinearMap.charpoly_smul_one,
      Module.finrank_fin_fun, map_neg, sub_neg_eq_add,
      show Polynomial.C (2 : ℝ) = (2 : ℝ[X]) by norm_cast, Polynomial.C_1, mul_assoc]
  rw [hfactor, hS, hT]; ring

/-- Root-multiset characterization of `(cocktailPartyGraph d).completeJoin ⊤` (`1 ≤ d`, `1 ≤ b`). -/
theorem roots_charpoly_adjMatrix_completeJoin_cocktailPartyGraph_top {d b : ℕ}
    (hd : 1 ≤ d) (hb : 1 ≤ b) :
    ∃ r₁ r₂ : ℝ, r₁ < -1 ∧ 0 < r₂ ∧ r₁ ≠ r₂ ∧ -2 < r₁ ∧
      type3Quadratic (2 * d) b =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ∧
      (((cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ).charpoly.roots =
        {r₁, r₂} + Multiset.replicate d 0 + Multiset.replicate (d - 1) (-2) +
          Multiset.replicate (b - 1) (-1) := by
  obtain ⟨r₁, r₂, hr1, hr2, hne, hneg2, hfac, hroots⟩ :=
    exists_distinct_roots_type3Quadratic (a := 2 * d) (by omega) hb
  refine ⟨r₁, r₂, hr1, hr2, hne, hneg2 (by omega), hfac, ?_⟩
  rw [charpoly_adjMatrix_completeJoin_cocktailPartyGraph_top hd hb,
    show (Polynomial.X + (2 : ℝ[X])) = Polynomial.X + Polynomial.C (2 : ℝ) by norm_cast,
    show (Polynomial.X + (1 : ℝ[X])) = Polynomial.X + Polynomial.C (1 : ℝ) by norm_cast]
  have hq : type3Quadratic (2 * d) b ≠ 0 :=
    hfac ▸ mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)
  have hx : (Polynomial.X : ℝ[X]) ^ d ≠ 0 := (Polynomial.monic_X_pow d).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hq hx)
      ((Polynomial.monic_X_add_C (2 : ℝ)).pow _).ne_zero)
      ((Polynomial.monic_X_add_C (1 : ℝ)).pow _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hq hx)
      ((Polynomial.monic_X_add_C (2 : ℝ)).pow _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero hq hx), hroots, Polynomial.roots_X_pow,
    Multiset.nsmul_singleton, roots_X_add_C_pow, roots_X_add_C_pow]

private def boolEquivFinTwoLocal : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def cocktailPartyGraphIsoCompleteEquipartite (d : ℕ) :
    cocktailPartyGraph d ≃g completeEquipartiteGraph d 2 where
  toEquiv := (Equiv.refl (Fin d)).prodCongr boolEquivFinTwoLocal
  map_rel_iff' := by simp

/-- Real adjacency characteristic polynomial of `cocktailPartyGraph d` (`1 ≤ d`). -/
theorem charpoly_adjMatrix_cocktailPartyGraph {d : ℕ} (hd : 1 ≤ d) :
    ((cocktailPartyGraph d).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * ((d : ℝ) - 1))) *
        Polynomial.X ^ d * (Polynomial.X + 2) ^ (d - 1) := by
  rw [(cocktailPartyGraphIsoCompleteEquipartite d).charpoly_adjMatrix_eq ℝ,
    ← (completeEquipartiteGraph d 2).weightedAdjMatrix_adjWeight_eq_adjMatrix,
    charpoly_weightedAdjMatrix_completeEquipartiteGraph hd (by decide) adjWeight,
    adjWeight_def, cast_sub_one hd, show d * 2 - d = d by omega]
  simp only [Nat.cast_ofNat, mul_one, mul_comm ((d : ℝ) - 1) 2,
    show Polynomial.C (2 : ℝ) = (2 : ℝ[X]) by norm_cast]; ring

/-- Eigenvalues of `cocktailPartyGraph d` (`1 ≤ d`). -/
theorem roots_charpoly_adjMatrix_cocktailPartyGraph {d : ℕ} (hd : 1 ≤ d) :
    ((cocktailPartyGraph d).adjMatrix ℝ).charpoly.roots =
      {2 * ((d : ℝ) - 1)} + Multiset.replicate d 0 + Multiset.replicate (d - 1) (-2) := by
  rw [charpoly_adjMatrix_cocktailPartyGraph hd,
    show (Polynomial.X + (2 : ℝ[X])) = Polynomial.X + Polynomial.C (2 : ℝ) by norm_cast]
  have h1 : Polynomial.X - Polynomial.C (2 * ((d : ℝ) - 1)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X : ℝ[X]) ^ d ≠ 0 := (Polynomial.monic_X_pow d).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2)
      ((Polynomial.monic_X_add_C (2 : ℝ)).pow _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_pow, Multiset.nsmul_singleton, roots_X_add_C_pow]

private def completeJoin_cocktailPartyGraph_top_zero_iso (d : ℕ) :
    (cocktailPartyGraph d).completeJoin (⊤ : SimpleGraph (Fin 0)) ≃g cocktailPartyGraph d where
  toEquiv := Equiv.sumEmpty (Fin d × Bool) (Fin 0)
  map_rel_iff' := by
    rintro (u | k) (v | l) <;> [simp; exact Fin.elim0 l; exact Fin.elim0 k; exact Fin.elim0 k]

/-- **Section 6 (lines 320–322)**: Whenever `2 ≤ d` (`a = 2 * d > 2`), `-2` is the smallest
eigenvalue of $K_{2d+b} \setminus M_{2d}$. -/
theorem isLeast_neg_two_roots_completeJoin_cocktailPartyGraph_top {d b : ℕ} (hd : 2 ≤ d) :
    IsLeast {θ : ℝ | θ ∈ (((cocktailPartyGraph d).completeJoin
      (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ).charpoly.roots} (-2) := by
  by_cases hb : b = 0
  · subst hb; rw [(completeJoin_cocktailPartyGraph_top_zero_iso d).charpoly_adjMatrix_eq ℝ,
      roots_charpoly_adjMatrix_cocktailPartyGraph (by omega)]
    refine ⟨?_, fun θ hθ ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, Multiset.mem_add, Multiset.mem_replicate]
      right; exact ⟨by omega, trivial⟩
    · simp only [Set.mem_ofPred_eq, Multiset.mem_add, Multiset.mem_singleton,
        Multiset.mem_replicate] at hθ
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rcases hθ with (rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> linarith
  · obtain ⟨r₁, r₂, _, hr2, _, hneg2, _, hroots⟩ :=
      roots_charpoly_adjMatrix_completeJoin_cocktailPartyGraph_top (d := d) (b := b)
        (by omega) (Nat.pos_of_ne_zero hb)
    rw [hroots]; refine ⟨?_, fun θ hθ ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, Multiset.mem_add, Multiset.mem_replicate]
      left; right; exact ⟨by omega, trivial⟩
    · simp only [Set.mem_ofPred_eq, Multiset.mem_add, Multiset.mem_replicate] at hθ
      rcases hθ with (((h | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> try linarith
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
      rcases h with rfl | rfl <;> linarith

/-- **Section 6 (lines 320–322)**: Whenever `2 ≤ d`, `-2` has multiplicity `d - 1 = a / 2 - 1`
in $K_{2d+b} \setminus M_{2d}$. -/
theorem count_neg_two_roots_completeJoin_cocktailPartyGraph_top {d b : ℕ} (hd : 2 ≤ d) :
    (((cocktailPartyGraph d).completeJoin
      (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ).charpoly.roots.count (-2) = d - 1 := by
  by_cases hb : b = 0
  · subst hb; rw [(completeJoin_cocktailPartyGraph_top_zero_iso d).charpoly_adjMatrix_eq ℝ,
      roots_charpoly_adjMatrix_cocktailPartyGraph (by omega)]
    have hd2 : 2 * ((d : ℝ) - 1) ≠ -2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    simp [Multiset.count_add, Multiset.count_replicate, hd2.symm]
  · obtain ⟨_, r₂, _, _, _, hneg2, _, hroots⟩ :=
      roots_charpoly_adjMatrix_completeJoin_cocktailPartyGraph_top (d := d) (b := b)
        (by omega) (Nat.pos_of_ne_zero hb)
    rw [hroots]
    simp [Multiset.count_add, Multiset.count_replicate, hneg2.ne, show (-2 : ℝ) ≠ r₂ by linarith]

/-- Sharpness witness for `a = 2` (`d = 1`): `-2` is not an eigenvalue of
$K_{2+b} \setminus M_2$. -/
theorem notMem_neg_two_roots_completeJoin_cocktailPartyGraph_top_of_one (b : ℕ) :
    (-2 : ℝ) ∉ (((cocktailPartyGraph 1).completeJoin
      (⊤ : SimpleGraph (Fin b))).adjMatrix ℝ).charpoly.roots := by
  by_cases hb : b = 0
  · subst hb; rw [(completeJoin_cocktailPartyGraph_top_zero_iso 1).charpoly_adjMatrix_eq ℝ,
      roots_charpoly_adjMatrix_cocktailPartyGraph le_rfl]; simp
  · obtain ⟨_, r₂, _, _, _, hneg2, _, hroots⟩ :=
      roots_charpoly_adjMatrix_completeJoin_cocktailPartyGraph_top (d := 1) (b := b)
        le_rfl (Nat.pos_of_ne_zero hb)
    rw [hroots]; simp only [Nat.sub_self, Multiset.replicate_zero, add_zero, Multiset.mem_add,
      Multiset.mem_replicate, not_or]
    refine ⟨⟨?_, fun ⟨_, h⟩ ↦ by norm_num at h⟩, fun ⟨_, h⟩ ↦ by norm_num at h⟩
    simp [hneg2.ne, show (-2 : ℝ) ≠ r₂ by linarith]

/-- Characteristic polynomial of a Type 3 component `type3ComponentGraph k s` when `1 ≤ s < k` and
`2 ∣ k - s`. -/
theorem charpoly_adjMatrix_type3ComponentGraph {k s : ℕ} (hs : 1 ≤ s) (hsk : s < k)
    (hdvd : 2 ∣ k - s) [DecidableRel (type3ComponentGraph k s).Adj] :
    ((type3ComponentGraph k s).adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 3) * Polynomial.X -
        Polynomial.C ((k : ℝ) + (s : ℝ) - 2)) *
        Polynomial.X ^ ((k - s) / 2) * (Polynomial.X + 2) ^ ((k - s) / 2 - 1) *
        (Polynomial.X + 1) ^ (s - 1) := by
  have hd : 1 ≤ (k - s) / 2 := by have := Nat.mul_div_cancel' hdvd; omega
  rw [(type3ComponentGraphIsoCompleteJoin k s).charpoly_adjMatrix_eq ℝ,
    charpoly_adjMatrix_completeJoin_cocktailPartyGraph_top hd hs, type3Quadratic_def]
  have hcast : ((2 * ((k - s) / 2) : ℕ) : ℝ) = (k : ℝ) - (s : ℝ) := by
    rw [Nat.mul_div_cancel' hdvd, Nat.cast_sub hsk.le]
  rw [hcast, show (k : ℝ) - (s : ℝ) + (s : ℝ) - 3 = (k : ℝ) - 3 by ring,
    show (k : ℝ) - (s : ℝ) + 2 * (s : ℝ) - 2 = (k : ℝ) + (s : ℝ) - 2 by ring]

private def type3ComponentGraphSelfIsoTop (k : ℕ) :
    type3ComponentGraph k k ≃g (⊤ : SimpleGraph (Fin k)) where
  toEquiv :=
    { toFun := fun | .inl u => Fin.elim0 (by simpa [Nat.sub_self] using u.1) | .inr v => v
      invFun := .inr
      left_inv := by
        rintro (⟨u, _⟩ | v) <;> [exact Fin.elim0 (by simpa [Nat.sub_self] using u); rfl]
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro (⟨u, _⟩ | u) (⟨v, _⟩ | v) <;>
      [exact Fin.elim0 (by simpa [Nat.sub_self] using u);
       exact Fin.elim0 (by simpa [Nat.sub_self] using u);
       exact Fin.elim0 (by simpa [Nat.sub_self] using v); simp]

/-- Characteristic polynomial of `type3ComponentGraph k k` (`1 ≤ k`), which reduces to $K_k$. -/
theorem charpoly_adjMatrix_type3ComponentGraph_self {k : ℕ} (hk : 1 ≤ k)
    [DecidableRel (type3ComponentGraph k k).Adj] :
    ((type3ComponentGraph k k).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((k : ℝ) - 1)) * (Polynomial.X + 1) ^ (k - 1) := by
  rw [(type3ComponentGraphSelfIsoTop k).charpoly_adjMatrix_eq ℝ, charpoly_adjMatrix_top_fin hk]

end PartialMatchingSpectrum

/-! ### 6. Global Characteristic Polynomial of $\Gamma_{G,H}$ -/

section GlobalSubgroupSpectrum

private lemma charpoly_type2_component_pow {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) :
    ((cocktailPartyGraph (Nat.card H / 2)).adjMatrix ℝ).charpoly ^ type2CosetCount H =
      ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 2)) *
        Polynomial.X ^ (Nat.card H / 2) * (Polynomial.X + 2) ^ (Nat.card H / 2 - 1)) ^
        type2CosetCount H := by
  by_cases hm2 : type2CosetCount H = 0
  · simp [hm2]
  · have hdvd := two_dvd_card_of_pos_type2CosetCount H (Nat.pos_of_ne_zero hm2)
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hd : 1 ≤ Nat.card H / 2 := by have := Nat.mul_div_cancel' hdvd; omega
    have hcast : 2 * (((Nat.card H / 2 : ℕ) : ℝ) - 1) = (Nat.card H : ℝ) - 2 := by
      have : (2 : ℝ) * (Nat.card H / 2 : ℕ) = Nat.card H := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      linarith
    rw [charpoly_adjMatrix_cocktailPartyGraph hd, hcast]

private lemma charpoly_sigmaGraph_const {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel (sigmaGraph fun _ : Fin n ↦ G).Adj] :
    ((sigmaGraph fun _ : Fin n ↦ G).adjMatrix ℝ).charpoly = (G.adjMatrix ℝ).charpoly ^ n := by
  rw [charpoly_adjMatrix_sigmaGraph, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma charpoly_subgroupModel_common {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (H : AddSubgroup G) [DecidableRel (subgroupSumGraph G H).Adj]
    [DecidableRel (type3ComponentGraph (Nat.card H) (twoTorsionCard H)).Adj] :
    ((subgroupSumGraph G H).adjMatrix ℝ).charpoly =
      ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X + Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X - 1) ^ (Nat.card H - 1) * (Polynomial.X + 1) ^ (Nat.card H - 1)) ^
          (type1CosetCount H / 2) *
        ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 2)) *
          Polynomial.X ^ (Nat.card H / 2) * (Polynomial.X + 2) ^ (Nat.card H / 2 - 1)) ^
          type2CosetCount H *
        ((type3ComponentGraph (Nat.card H) (twoTorsionCard H)).adjMatrix ℝ).charpoly ^
          type3CosetCount H := by
  classical
  have hk : 1 ≤ Nat.card H := Nat.card_pos
  let G₁ := sigmaGraph fun _ : Fin (type1CosetCount H / 2) ↦ crownGraph (Nat.card H)
  let G₂ := sigmaGraph fun _ : Fin (type2CosetCount H) ↦ cocktailPartyGraph (Nat.card H / 2)
  let G₃ := sigmaGraph fun _ : Fin (type3CosetCount H) ↦
    type3ComponentGraph (Nat.card H) (twoTorsionCard H)
  rw [← (subgroupSumGraphFinIso H).charpoly_adjMatrix_eq ℝ]
  trans ((G₁ ⊕g G₂).adjMatrix ℝ).charpoly * (G₃.adjMatrix ℝ).charpoly
  · convert charpoly_adjMatrix_sum (G₁ ⊕g G₂) G₃ ℝ
  trans ((G₁.adjMatrix ℝ).charpoly * (G₂.adjMatrix ℝ).charpoly) * (G₃.adjMatrix ℝ).charpoly
  · congr 1; convert charpoly_adjMatrix_sum G₁ G₂ ℝ
  dsimp only [G₁, G₂, G₃]
  rw [charpoly_sigmaGraph_const, charpoly_sigmaGraph_const, charpoly_sigmaGraph_const,
    charpoly_adjMatrix_crownGraph hk, charpoly_type2_component_pow H]

/-- **Section 6 ($\Gamma_{G,H}$ spectrum when $s(H) < |H|$)**: Full real adjacency characteristic
polynomial of $\Gamma_{G,H}$ decomposed into Type 1 crown components, Type 2 cocktail party
components, and Type 3 partial-matching components. -/
theorem charpoly_adjMatrix_subgroupSumGraph_of_twoTorsionCard_lt {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (H : AddSubgroup G)
    [DecidableRel (subgroupSumGraph G H).Adj] (hlt : twoTorsionCard H < Nat.card H) :
    ((subgroupSumGraph G H).adjMatrix ℝ).charpoly =
      ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X + Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X - 1) ^ (Nat.card H - 1) * (Polynomial.X + 1) ^ (Nat.card H - 1)) ^
          (type1CosetCount H / 2) *
        ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 2)) *
          Polynomial.X ^ (Nat.card H / 2) * (Polynomial.X + 2) ^ (Nat.card H / 2 - 1)) ^
          type2CosetCount H *
        ((Polynomial.X ^ 2 - Polynomial.C ((Nat.card H : ℝ) - 3) * Polynomial.X -
          Polynomial.C ((Nat.card H : ℝ) + (twoTorsionCard H : ℝ) - 2)) *
          Polynomial.X ^ ((Nat.card H - twoTorsionCard H) / 2) *
          (Polynomial.X + 2) ^ ((Nat.card H - twoTorsionCard H) / 2 - 1) *
          (Polynomial.X + 1) ^ (twoTorsionCard H - 1)) ^ type3CosetCount H := by
  classical
  have hs : 1 ≤ twoTorsionCard H := by rw [twoTorsionCard_def]; exact Nat.card_pos
  rw [charpoly_subgroupModel_common H,
    charpoly_adjMatrix_type3ComponentGraph hs hlt (two_dvd_card_sub_twoTorsionCard H)]

/-- **Section 6 ($\Gamma_{G,H}$ spectrum when $s(H) = |H|$)**: Full real adjacency characteristic
polynomial of $\Gamma_{G,H}$ when $H$ is an elementary abelian $2$-group ($K_k$ Type 3
components). -/
theorem charpoly_adjMatrix_subgroupSumGraph_of_twoTorsionCard_eq {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (H : AddSubgroup G)
    [DecidableRel (subgroupSumGraph G H).Adj] (heq : twoTorsionCard H = Nat.card H) :
    ((subgroupSumGraph G H).adjMatrix ℝ).charpoly =
      ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X + Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X - 1) ^ (Nat.card H - 1) * (Polynomial.X + 1) ^ (Nat.card H - 1)) ^
          (type1CosetCount H / 2) *
        ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 2)) *
          Polynomial.X ^ (Nat.card H / 2) * (Polynomial.X + 2) ^ (Nat.card H / 2 - 1)) ^
          type2CosetCount H *
        ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X + 1) ^ (Nat.card H - 1)) ^ type3CosetCount H := by
  classical
  rw [charpoly_subgroupModel_common H, heq,
    charpoly_adjMatrix_type3ComponentGraph_self Nat.card_pos]

/-- **Section 6 (Global spectrum of $\Gamma_{G,H}$)**: Full characteristic polynomial of
`subgroupSumGraph G H` covering both $s(H) < |H|$ and $s(H) = |H|$. -/
theorem charpoly_adjMatrix_subgroupSumGraph {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (H : AddSubgroup G) [DecidableRel (subgroupSumGraph G H).Adj] :
    ((subgroupSumGraph G H).adjMatrix ℝ).charpoly =
      ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X + Polynomial.C ((Nat.card H : ℝ) - 1)) *
          (Polynomial.X - 1) ^ (Nat.card H - 1) * (Polynomial.X + 1) ^ (Nat.card H - 1)) ^
          (type1CosetCount H / 2) *
        ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 2)) *
          Polynomial.X ^ (Nat.card H / 2) * (Polynomial.X + 2) ^ (Nat.card H / 2 - 1)) ^
          type2CosetCount H *
        (if twoTorsionCard H < Nat.card H then
          ((Polynomial.X ^ 2 - Polynomial.C ((Nat.card H : ℝ) - 3) * Polynomial.X -
            Polynomial.C ((Nat.card H : ℝ) + (twoTorsionCard H : ℝ) - 2)) *
            Polynomial.X ^ ((Nat.card H - twoTorsionCard H) / 2) *
            (Polynomial.X + 2) ^ ((Nat.card H - twoTorsionCard H) / 2 - 1) *
            (Polynomial.X + 1) ^ (twoTorsionCard H - 1)) ^ type3CosetCount H
        else
          ((Polynomial.X - Polynomial.C ((Nat.card H : ℝ) - 1)) *
            (Polynomial.X + 1) ^ (Nat.card H - 1)) ^ type3CosetCount H) := by
  by_cases hlt : twoTorsionCard H < Nat.card H
  · simp only [hlt, ↓reduceIte]
    exact charpoly_adjMatrix_subgroupSumGraph_of_twoTorsionCard_lt H hlt
  · simp only [hlt, ↓reduceIte]
    exact charpoly_adjMatrix_subgroupSumGraph_of_twoTorsionCard_eq H
      (le_antisymm (twoTorsionCard_le_card H) (not_lt.mp hlt))

end GlobalSubgroupSpectrum

end Papers.arxiv_2111_05748
