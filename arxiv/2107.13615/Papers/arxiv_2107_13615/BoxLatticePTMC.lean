module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import Papers.arxiv_2107_13615.LatticePTMC

import Mathlib.Data.ZMod.Defs

/-!
# Box Lattice $n$-PTMCs in $\Lambda_n$ (Theorem `t2`)

Formalization of the lattice $n$-PTMC$[H]$ construction on arbitrary $n$-boxes $H = \prod_i P_i$
from Subsection 2 (`Theorem t2`) of Dejter, Fuentes, and Araujo / Martinez (`arXiv:2107.13615`,
`dm051022.tex`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13615.t2_box`, `Papers.arxiv_2107_13615.t2_of_isRBox`,
  `Papers.arxiv_2107_13615.t2`
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

section BoxLatticeConstruction

private def boxPeriod {n : ℕ} (a b : Fin n → ℤ) (i : Fin n) : ℕ := (b i - a i + 3).natAbs

private lemma boxPeriod_intCast {n : ℕ} {a b : Fin n → ℤ} (hab : ∀ i, a i ≤ b i)
    (i : Fin n) : (boxPeriod a b i : ℤ) = b i - a i + 3 := by
  have := hab i; dsimp only [boxPeriod]; omega

private def boxShift {n : ℕ} (a b k : Fin n → ℤ) (i : Fin n) : ℤ := k i * (boxPeriod a b i : ℤ)

private def boxPiece {n : ℕ} (a b k : Fin n → ℤ) : Set (Fin n → ℤ) :=
  (· + boxShift a b k) '' Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

private lemma mem_boxPiece_iff {n : ℕ} {a b k v : Fin n → ℤ} :
    v ∈ boxPiece a b k ↔ ∀ i, a i + boxShift a b k i ≤ v i ∧ v i ≤ b i + boxShift a b k i := by
  constructor
  · rintro ⟨h, hh, rfl⟩ i; have := hh i (Set.mem_univ i)
    simp only [Pi.add_apply, Set.mem_Icc] at this ⊢; omega
  · intro hv; refine ⟨v - boxShift a b k, fun i _ ↦ ?_, sub_add_cancel v _⟩
    have := hv i; simp only [Pi.sub_apply, Set.mem_Icc]; omega

private abbrev boxLatticeSet {n : ℕ} (a b : Fin n → ℤ) : Set (Fin n → ℤ) := ⋃ k, boxPiece a b k

private def boxLatticeSubgroup {n : ℕ} (a b : Fin n → ℤ) : AddSubgroup (Fin n → ℤ) where
  carrier := { z | ∀ i : Fin n, (boxPeriod a b i : ℤ) ∣ z i }
  zero_mem' _ := dvd_zero _; add_mem' hz₁ hz₂ i := dvd_add (hz₁ i) (hz₂ i)
  neg_mem' hz i := dvd_neg.mpr (hz i)

private lemma boxLatticeSubgroup_finiteIndex {n : ℕ} {a b : Fin n → ℤ}
    (hab : ∀ i, a i ≤ b i) : (boxLatticeSubgroup a b).FiniteIndex := by
  have : ∀ i : Fin n, NeZero (boxPeriod a b i) := fun i ↦
    ⟨by have := boxPeriod_intCast hab i; have := hab i; omega⟩
  let φ : (Fin n → ℤ) →+ (∀ i : Fin n, ZMod (boxPeriod a b i)) :=
    { toFun := fun z i ↦ (z i : ZMod (boxPeriod a b i))
      map_zero' := funext fun _ ↦ by simp
      map_add' := fun x y ↦ funext fun _ ↦ by simp }
  have hker : φ.ker = boxLatticeSubgroup a b := by
    ext z; simp only [AddMonoidHom.mem_ker, funext_iff, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact forall_congr' fun i ↦ ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  rw [← hker]; infer_instance

private lemma boxIsoPiBoxProdPath {n : ℕ} (a b : Fin n → ℤ) (hab : ∀ i, a i ≤ b i) :
    Nonempty ((SimpleGraph.intLatticeGraph n).induce
        (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) ≃g
      SimpleGraph.piBoxProd fun i ↦ SimpleGraph.pathGraph ((b i - a i).toNat + 1)) := by
  refine ⟨{
    toFun := fun ⟨v, hv⟩ i ↦ ⟨(v i - a i).toNat, by
      have := hv i (Set.mem_univ i); simp only [Set.mem_Icc] at this; omega⟩
    invFun := fun x ↦ ⟨fun i ↦ a i + (x i).1, fun i _ ↦ by
      have := (x i).isLt; have := hab i; simp only [Set.mem_Icc]; omega⟩
    left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
      have := hv i (Set.mem_univ i); simp only [Set.mem_Icc] at this
      change a i + ↑(v i - a i).toNat = v i; omega
    right_inv := fun x ↦ funext fun i ↦ Fin.ext (by
      change (a i + ↑(x i).1 - a i).toNat = (x i).1; omega)
    map_rel_iff' := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      simp only [Equiv.coe_fn_mk, SimpleGraph.piBoxProd_adj, SimpleGraph.pathGraph_adj,
        SimpleGraph.induce_adj, SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
      have hu' : ∀ i, a i ≤ u i ∧ u i ≤ b i := fun i ↦ hu i (Set.mem_univ i)
      have hv' : ∀ i, a i ≤ v i ∧ v i ≤ b i := fun i ↦ hv i (Set.mem_univ i)
      constructor
      · rintro ⟨i, hi, heq⟩; refine ⟨i, fun j hj ↦ ?_, ?_⟩
        · have hjEq := congrArg Fin.val (heq j hj)
          change (u j - a j).toNat = (v j - a j).toNat at hjEq
          have := (hu' j).1; have := (hv' j).1; omega
        · have := (hu' i).1; have := (hv' i).1; change _ + 1 = _ ∨ _ + 1 = _ at hi
          rw [← Int.natCast_natAbs]; omega
      · rintro ⟨i, heq, habs⟩; refine ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
        · have := (hu' i).1; have := (hv' i).1
          rw [← Int.natCast_natAbs] at habs; change _ = _ ∨ _ = _; omega
        · change (u j - a j).toNat = (v j - a j).toNat; rw [heq j hj] }⟩

private lemma boxPiece_connected {n : ℕ} {a b : Fin n → ℤ} (hab : ∀ i, a i ≤ b i)
    (k : Fin n → ℤ) : ((SimpleGraph.intLatticeGraph n).induce (boxPiece a b k)).Connected := by
  obtain ⟨e⟩ := boxIsoPiBoxProdPath a b hab
  have hprod : (SimpleGraph.piBoxProd fun i : Fin n ↦
      SimpleGraph.pathGraph ((b i - a i).toNat + 1)).Connected :=
    SimpleGraph.Connected.piBoxProd fun _ ↦ SimpleGraph.connected_pathGraph_add_one _
  have htr : (SimpleGraph.intLatticeGraph n).induce
      (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) ≃g
      (SimpleGraph.intLatticeGraph n).induce (boxPiece a b k) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v + boxShift a b k, ⟨v, hv, rfl⟩⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v - boxShift a b k, by obtain ⟨w, hw, rfl⟩ := hv; simpa using hw⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (add_sub_cancel_right v _)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (sub_add_cancel v _)
      map_rel_iff' := by
        rintro ⟨u, _⟩ ⟨v, _⟩
        rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj,
          SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
          SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one]
        exact Iff.of_eq (congrArg (· = 1) (Combinatorics.Grid.intL1Dist_add_right u v _)) }
  exact htr.connected_iff.mp (e.symm.connected_iff.mp hprod)

private lemma boxPiece_nonempty {n : ℕ} {a b : Fin n → ℤ} (hab : ∀ i, a i ≤ b i)
    (k : Fin n → ℤ) : (boxPiece a b k).Nonempty :=
  ⟨fun i ↦ a i + boxShift a b k i, mem_boxPiece_iff.mpr fun i ↦ ⟨le_rfl, by simp [hab i]⟩⟩

private lemma boxPiece_dist_ge_three {n : ℕ} {a b : Fin n → ℤ} (hab : ∀ i, a i ≤ b i)
    ⦃k₁ k₂ : Fin n → ℤ⦄ (hne : k₁ ≠ k₂) (u : Fin n → ℤ) (hu : u ∈ boxPiece a b k₁)
    (v : Fin n → ℤ) (hv : v ∈ boxPiece a b k₂) : 3 ≤ Combinatorics.Grid.intL1Dist u v := by
  rw [mem_boxPiece_iff] at hu hv; obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hpi := boxPeriod_intCast hab i; have hui := hu i; have hvi := hv i
  have h3 : 3 ≤ (u i - v i).natAbs := by
    dsimp only [boxShift] at hui hvi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have : k₁ i + 1 ≤ k₂ i := by omega
      have : 3 ≤ v i - u i := by nlinarith
      omega
    · have : k₂ i + 1 ≤ k₁ i := by omega
      have : 3 ≤ u i - v i := by nlinarith
      omega
  rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
  exact h3.trans (Finset.single_le_sum (f := fun j : Fin n ↦ (u j - v j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma mem_truncSphere_boxPiece_iff {n : ℕ} {a b : Fin n → ℤ} (hab : ∀ i, a i ≤ b i)
    (k u : Fin n → ℤ) : u ∈ truncSphere (boxPiece a b k) n ↔
      ∀ i : Fin n, a i - 1 + boxShift a b k i ≤ u i ∧ u i ≤ b i + 1 + boxShift a b k i := by
  rw [mem_truncSphere]; constructor
  · rintro ⟨h, hh, hd⟩ i
    have := (Combinatorics.Grid.intLInfDist_le_iff.mp
      ((truncDist_le_iff_of_le le_rfl u h).mp hd).1) i
    have := mem_boxPiece_iff.mp hh i; omega
  · intro hu
    let h := fun i ↦ min (max (u i) (a i + boxShift a b k i)) (b i + boxShift a b k i)
    have hh : h ∈ boxPiece a b k := mem_boxPiece_iff.mpr fun i ↦ by
      have := hab i; dsimp only [h]; omega
    have hinf : Combinatorics.Grid.intLInfDist u h ≤ 1 :=
      Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ by
        have := hu i; have := hab i; dsimp only [h]; omega
    exact ⟨h, hh, (truncDist_le_iff_of_le le_rfl u h).mpr ⟨hinf,
      (Combinatorics.Grid.intL1Dist_le_mul_intLInfDist u h).trans
        (by simpa using Nat.mul_le_mul_left n hinf)⟩⟩

private lemma existsUnique_boxSphere_index {n : ℕ} {a b : Fin n → ℤ} (hab : ∀ i, a i ≤ b i)
    (u : Fin n → ℤ) : ∃! k : Fin n → ℤ, u ∈ truncSphere (boxPiece a b k) n := by
  let k₀ : Fin n → ℤ := fun i ↦ (u i - (a i - 1)) / (boxPeriod a b i : ℤ)
  have hk₀_mem : u ∈ truncSphere (boxPiece a b k₀) n := by
    rw [mem_truncSphere_boxPiece_iff hab]; intro i
    have hp := boxPeriod_intCast hab i
    have hbp : (0 : ℤ) < (boxPeriod a b i : ℤ) := by have := hab i; omega
    have hmod := Int.mul_ediv_add_emod (u i - (a i - 1)) (boxPeriod a b i : ℤ)
    have hnn := Int.emod_nonneg (u i - (a i - 1)) hbp.ne'
    have hlt := Int.emod_lt_of_pos (u i - (a i - 1)) hbp
    rw [show (boxPeriod a b i : ℤ) * ((u i - (a i - 1)) / (boxPeriod a b i : ℤ)) =
        boxShift a b k₀ i from by dsimp only [k₀, boxShift]; ring] at hmod
    have := hab i; exact ⟨by linarith, by linarith⟩
  refine ⟨k₀, hk₀_mem, fun k hk ↦ funext fun i ↦ ?_⟩
  have hk₀i := (mem_truncSphere_boxPiece_iff hab k₀ u).mp hk₀_mem i
  have hki := (mem_truncSphere_boxPiece_iff hab k u).mp hk i
  have hp := boxPeriod_intCast hab i; dsimp only [boxShift] at hk₀i hki
  have hbp : (0 : ℤ) ≤ (boxPeriod a b i : ℤ) := by have := hab i; omega
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := mul_le_mul_of_nonneg_right (by omega : k i + 1 ≤ k₀ i) hbp; nlinarith
  · have := mul_le_mul_of_nonneg_right (by omega : k₀ i + 1 ≤ k i) hbp; nlinarith

private lemma isTPTMC_boxLatticeSet {n : ℕ} (hn : 0 < n) {a b : Fin n → ℤ}
    (hab : ∀ i, a i ≤ b i) : IsTPTMC n n (boxLatticeSet a b) := by
  refine ⟨hn, fun u ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨k, hku, -⟩ := existsUnique_boxSphere_index hab u
    have hu_box := (mem_truncSphere_boxPiece_iff hab k u).mp hku
    let s := fun i ↦ min (max (u i) (a i + boxShift a b k i)) (b i + boxShift a b k i)
    have hsP : s ∈ boxPiece a b k := mem_boxPiece_iff.mpr fun i ↦ by
      have := hab i; dsimp only [s]; omega
    have hinf_s : Combinatorics.Grid.intLInfDist u s ≤ 1 :=
      Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ by
        have := hu_box i; have := hab i; dsimp only [s]; omega
    have hds_le_n : truncDist u s ≤ n := (truncDist_le_iff_of_le le_rfl u s).mpr ⟨hinf_s,
      (Combinatorics.Grid.intL1Dist_le_mul_intLInfDist u s).trans
        (by simpa using Nat.mul_le_mul_left n hinf_s)⟩
    have hclosest : ∀ s' ∈ boxLatticeSet a b, truncDist u s ≤ truncDist u s' ∧
        (truncDist u s' ≤ truncDist u s → s' = s) := fun s' hs'S ↦ by
      obtain ⟨k', hs'P⟩ := Set.mem_iUnion.mp hs'S
      by_cases hk : k' = k
      · subst hk; by_cases hinf' : Combinatorics.Grid.intLInfDist u s' ≤ 1
        · exact boxClosest_le (fun i ↦ by have := hab i; omega) (fun i ↦ by have := hu_box i; omega)
            (mem_boxPiece_iff.mp hs'P) hinf'
        · rw [truncDist_def u s', ite_eq_right_iff.mpr fun h ↦ absurd h hinf']
          exact ⟨hds_le_n.trans (Nat.le_succ n), fun hge ↦ False.elim (by omega)⟩
      · have hinf_gt : ¬ Combinatorics.Grid.intLInfDist u s' ≤ 1 := fun hinf' ↦ by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
          have h1 := (Combinatorics.Grid.intLInfDist_le_iff.mp hinf') i
          have h1z : -1 ≤ u i - s' i ∧ u i - s' i ≤ 1 := by omega
          have hui := hu_box i; have hs'i := mem_boxPiece_iff.mp hs'P i
          have hp := boxPeriod_intCast hab i; dsimp only [boxShift] at hui hs'i
          have hbp : (0 : ℤ) ≤ (boxPeriod a b i : ℤ) := by have := hab i; omega
          rcases lt_or_gt_of_ne hi with hlt | hgt
          · have := mul_le_mul_of_nonneg_right (by omega : k' i + 1 ≤ k i) hbp; linarith
          · have := mul_le_mul_of_nonneg_right (by omega : k i + 1 ≤ k' i) hbp; linarith
        rw [truncDist_def u s', ite_eq_right_iff.mpr fun h ↦ absurd h hinf_gt]
        exact ⟨hds_le_n.trans (Nat.le_succ n), fun hge ↦ False.elim (by omega)⟩
    exact ⟨s, ⟨Set.mem_iUnion.mpr ⟨k, hsP⟩, fun s' hs' ↦ (hclosest s' hs').1⟩,
      fun s' ⟨hs'S, hs'min⟩ ↦ (hclosest s' hs'S).2 (hs'min s (Set.mem_iUnion.mpr ⟨k, hsP⟩))⟩
  · obtain ⟨k, hku, hkuniq⟩ := existsUnique_boxSphere_index hab u
    let C := pieceComp (boxLatticeSet a b) (boxPiece a b) rfl (boxPiece_nonempty hab)
    have hcomp := fun j ↦ inducedCompVerts_pieceComp (S := boxLatticeSet a b) rfl
      (boxPiece_connected hab) (boxPiece_nonempty hab) (boxPiece_dist_ge_three hab) j
    refine ⟨C k, ?_, fun C' hC' ↦ ?_⟩
    · change u ∈ truncSphere (inducedCompVerts (boxLatticeSet a b) (C k)) n; rwa [hcomp k]
    · obtain ⟨k', rfl⟩ := pieceComp_surjective (S := boxLatticeSet a b) rfl (boxPiece_connected hab)
        (boxPiece_nonempty hab) (boxPiece_dist_ge_three hab) C'
      change u ∈ truncSphere (inducedCompVerts (boxLatticeSet a b) (C k')) n at hC'
      rw [hcomp k'] at hC'; rw [hkuniq k' hC']

/-- General $n$-box lattice construction: for $n > 0$ and any nonempty finite box
$H = \prod_i [a_i, b_i]$ with $a_i \le b_i$, setting $p_i = (b_i - a_i) + 3$ and
$S = \bigcup_{k \in \mathbb{Z}^n} (H + (k_i p_i)_i)$ yields a `p`-periodic lattice $n$-PTMC$[H]$
with minimum $\ell_1$-distance $3$ between distinct components of $[S]$. -/
theorem t2_box {n : ℕ} (hn : 0 < n) (a b : Fin n → ℤ) (hab : ∀ i, a i ≤ b i) :
    let H : Set (Fin n → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)
    let p : Fin n → ℕ := fun i ↦ (b i - a i + 3).natAbs
    let S : Set (Fin n → ℤ) := ⋃ k : Fin n → ℤ, (· + fun i ↦ k i * (p i : ℤ)) '' H
    IsLatticeTPTMC n n H S ∧ IsPeriodic n p S ∧
    (∀ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      C₁ ≠ C₂ → ∀ u ∈ inducedCompVerts S C₁, ∀ v ∈ inducedCompVerts S C₂,
      3 ≤ Combinatorics.Grid.intL1Dist u v) ∧
    (∃ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∃ u ∈ inducedCompVerts S C₁, ∃ v ∈ inducedCompVerts S C₂,
      C₁ ≠ C₂ ∧ Combinatorics.Grid.intL1Dist u v = 3) := by
  let H : Set (Fin n → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)
  let p : Fin n → ℕ := boxPeriod a b; let S : Set (Fin n → ℤ) := boxLatticeSet a b
  have hHfin : H.Finite :=
    (show H = (Fintype.piFinset fun i : Fin n ↦ Finset.Icc (a i) (b i) : Set (Fin n → ℤ)) from by
      ext v; simp only [H, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, Finset.mem_coe,
        Fintype.mem_piFinset, Finset.mem_Icc]) ▸ Finset.finite_toSet _
  let C := pieceComp S (boxPiece a b) rfl (boxPiece_nonempty hab)
  have hcomp : ∀ k, inducedCompVerts S (C k) = boxPiece a b k :=
    inducedCompVerts_pieceComp rfl (boxPiece_connected hab) (boxPiece_nonempty hab)
      (boxPiece_dist_ge_three hab)
  have hsurj := pieceComp_surjective (S := S) rfl (boxPiece_connected hab) (boxPiece_nonempty hab)
    (boxPiece_dist_ge_three hab)
  have h0 : inducedCompVerts S (C 0) = H := by
    rw [hcomp 0]; ext v; rw [mem_boxPiece_iff]
    simp only [H, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, boxShift, Pi.zero_apply,
      zero_mul, add_zero]
  have hlat : IsLatticeTPTMC n n H S := by
    refine ⟨isTPTMC_boxLatticeSet hn hab, hHfin, fun D ↦ ?_, boxLatticeSubgroup a b, C 0,
      boxLatticeSubgroup_finiteIndex hab, fun D ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := hsurj D; exact ⟨boxShift a b k, hcomp k⟩
    · obtain ⟨k, rfl⟩ := hsurj D
      exact ⟨boxShift a b k, fun i ↦ ⟨k i, by simp [boxShift, mul_comm]⟩,
        by rw [hcomp k, h0]; rfl⟩
    · choose k hk using hz; refine ⟨C k, ?_⟩
      rw [hcomp k, h0, show z = boxShift a b k from funext fun i ↦ by rw [hk i, mul_comm]; rfl]; rfl
  have hper : IsPeriodic n p S := by
    refine ⟨fun i ↦ by dsimp only [p]; have := boxPeriod_intCast hab i; have := hab i; omega,
      fun v hv i ↦ ?_⟩
    obtain ⟨k, hvP⟩ := Set.mem_iUnion.mp hv; rw [mem_boxPiece_iff] at hvP
    refine ⟨Set.mem_iUnion.mpr ⟨Function.update k i (k i + 1), mem_boxPiece_iff.mpr fun j ↦ ?_⟩,
      Set.mem_iUnion.mpr ⟨Function.update k i (k i - 1), mem_boxPiece_iff.mpr fun j ↦ ?_⟩⟩
    · by_cases hj : j = i
      · subst hj; have := hvP j; dsimp only [p, boxShift] at *
        have : (k j + 1) * (boxPeriod a b j : ℤ) =
            k j * (boxPeriod a b j : ℤ) + (boxPeriod a b j : ℤ) := by ring
        simp only [Function.update_self, Pi.add_apply,
          Combinatorics.Grid.intAxisPoint_apply_self]; omega
      · simpa [boxShift, hj] using hvP j
    · by_cases hj : j = i
      · subst hj; have := hvP j; dsimp only [p, boxShift] at *
        have : (k j - 1) * (boxPeriod a b j : ℤ) =
            k j * (boxPeriod a b j : ℤ) - (boxPeriod a b j : ℤ) := by ring
        simp only [Function.update_self, Pi.sub_apply,
          Combinatorics.Grid.intAxisPoint_apply_self]; omega
      · simpa [boxShift, hj] using hvP j
  have hdist_ge : ∀ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      C₁ ≠ C₂ → ∀ u ∈ inducedCompVerts S C₁, ∀ v ∈ inducedCompVerts S C₂,
      3 ≤ Combinatorics.Grid.intL1Dist u v := fun C₁ C₂ hne u hu v hv ↦ by
    obtain ⟨k₁, rfl⟩ := hsurj C₁; obtain ⟨k₂, rfl⟩ := hsurj C₂
    rw [hcomp] at hu hv; exact boxPiece_dist_ge_three hab (fun hEq ↦ hne (congrArg C hEq)) _ hu _ hv
  have hdist_witness : ∃ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∃ u ∈ inducedCompVerts S C₁, ∃ v ∈ inducedCompVerts S C₂,
      C₁ ≠ C₂ ∧ Combinatorics.Grid.intL1Dist u v = 3 := by
    let i₀ : Fin n := ⟨0, hn⟩; let k₁ : Fin n → ℤ := 0
    let k₂ := Combinatorics.Grid.intAxisPoint n i₀ 1
    have hnek : k₁ ≠ k₂ := fun hEq ↦ by have := congr_fun hEq i₀; simp [k₁, k₂] at this
    let u := b; let v := Function.update b i₀ (a i₀ + (p i₀ : ℤ))
    have hu : u ∈ inducedCompVerts S (C k₁) := by
      rw [hcomp, mem_boxPiece_iff]; intro i; simp [u, k₁, boxShift, hab i]
    have hv : v ∈ inducedCompVerts S (C k₂) := by
      rw [hcomp, mem_boxPiece_iff]; intro i; by_cases hi : i = i₀
      · subst i; simp [v, k₂, boxShift, p, hab i₀]
      · simp [v, k₂, boxShift, hi, hab i]
    refine ⟨C k₁, C k₂, u, hu, v, hv, fun hEq ↦ hnek (pieceComp_injective (S := S) rfl
      (boxPiece_connected hab) (boxPiece_nonempty hab) (boxPiece_dist_ge_three hab) hEq), ?_⟩
    rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Finset.sum_eq_single i₀]
    · have hp0 := boxPeriod_intCast hab i₀
      rw [show (u - v) i₀ = -3 from by dsimp only [u, v, p]; simp [hp0]; ring]; rfl
    · intro j _ hj; simp [u, v, hj]
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  exact ⟨hlat, hper, hdist_ge, hdist_witness⟩

/-- Existence of a lattice $n$-PTMC$[H]$ with minimum inter-component $\ell_1$-distance $3$ for any
$n$-box `H` (`IsRBox n n H`) when $0 < n$. -/
theorem t2_of_isRBox {n : ℕ} (hn : 0 < n) {H : Set (Fin n → ℤ)} (hH : IsRBox n n H) :
    ∃ S : Set (Fin n → ℤ), IsLatticeTPTMC n n H S ∧
      (∀ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        C₁ ≠ C₂ → ∀ u ∈ inducedCompVerts S C₁, ∀ v ∈ inducedCompVerts S C₂,
        3 ≤ Combinatorics.Grid.intL1Dist u v) ∧
      (∃ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        ∃ u ∈ inducedCompVerts S C₁, ∃ v ∈ inducedCompVerts S C₂,
        C₁ ≠ C₂ ∧ Combinatorics.Grid.intL1Dist u v = 3) := by
  rcases hH with ⟨a, b, hab, -, rfl⟩
  obtain ⟨hlat, -, hge, hwit⟩ := t2_box hn a b hab; exact ⟨_, hlat, hge, hwit⟩

/-- Parametrized box lattice $n$-PTMC existence (by path lengths $c_i - 2$ for $c_i \ge 2$,
covering $Q_0^2$ at $c_i = 2$ and strict $n$-boxes at $c_i \ge 3$): for $n > 0$ and
$H = \prod_i [1, c_i - 1]$, there exists a $(1 + c_i)$-periodic lattice $n$-PTMC$[H]$ in
$\Lambda_n$ with minimum $\ell_1$-distance $3$ between distinct components. -/
theorem t2 {n : ℕ} (hn : 0 < n) (c : Fin n → ℕ) (hc : ∀ i, 2 ≤ c i) :
    let H : Set (Fin n → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (1 : ℤ) ((c i : ℤ) - 1)
    let p : Fin n → ℕ := fun i ↦ 1 + c i
    Nonempty ((SimpleGraph.intLatticeGraph n).induce H ≃g
      SimpleGraph.piBoxProd (fun i ↦ SimpleGraph.pathGraph (c i - 1))) ∧
    ((∀ i, 3 ≤ c i) → IsRBox n n H) ∧ ∃ S : Set (Fin n → ℤ),
      IsLatticeTPTMC n n H S ∧ IsPeriodic n p S ∧
      (∀ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        C₁ ≠ C₂ → ∀ u ∈ inducedCompVerts S C₁, ∀ v ∈ inducedCompVerts S C₂,
        3 ≤ Combinatorics.Grid.intL1Dist u v) ∧
      (∃ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        ∃ u ∈ inducedCompVerts S C₁, ∃ v ∈ inducedCompVerts S C₂,
        C₁ ≠ C₂ ∧ Combinatorics.Grid.intL1Dist u v = 3) := by
  let H : Set (Fin n → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (1 : ℤ) ((c i : ℤ) - 1)
  have hab : ∀ i : Fin n, (1 : ℤ) ≤ (c i : ℤ) - 1 := fun i ↦ by have := hc i; omega
  obtain ⟨e⟩ := boxIsoPiBoxProdPath (fun _ ↦ 1) (fun i ↦ (c i : ℤ) - 1) hab
  have hlen : ∀ i : Fin n, ((c i : ℤ) - 1 - 1).toNat + 1 = c i - 1 := fun i ↦ by
    have := hc i; omega
  let e_path : (SimpleGraph.piBoxProd fun i ↦
        SimpleGraph.pathGraph (((c i : ℤ) - 1 - 1).toNat + 1)) ≃g
      SimpleGraph.piBoxProd (fun i ↦ SimpleGraph.pathGraph (c i - 1)) :=
    { toFun := fun x i ↦ ⟨(x i).1, by rw [← hlen i]; exact (x i).isLt⟩
      invFun := fun x i ↦ ⟨(x i).1, by rw [hlen i]; exact (x i).isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y; simp only [Equiv.coe_fn_mk, SimpleGraph.piBoxProd_adj,
          SimpleGraph.pathGraph_adj, Fin.ext_iff] }
  have hrbox : (∀ i, 3 ≤ c i) → IsRBox n n H := fun h3 ↦ by
    refine ⟨fun _ ↦ 1, fun i ↦ (c i : ℤ) - 1, hab, ?_, rfl⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ (1 : ℤ) < (c i : ℤ) - 1) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := h3 i; omega
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hlat, hper, hge, hwit⟩ := t2_box hn (fun _ ↦ 1) (fun i ↦ (c i : ℤ) - 1) hab
  have hp_eq : (fun i : Fin n ↦ (((c i : ℤ) - 1) - 1 + 3).natAbs) = fun i ↦ 1 + c i := by
    ext i; have := hc i; omega
  have hS_eq : (⋃ k : Fin n → ℤ,
        (· + fun i ↦ k i * ((((c i : ℤ) - 1) - 1 + 3).natAbs : ℤ)) '' H) =
      ⋃ k : Fin n → ℤ, (· + fun i ↦ k i * ((1 + c i : ℕ) : ℤ)) '' H :=
    Set.iUnion_congr fun k ↦ congrArg (· '' H) (funext fun x ↦ congrArg (x + ·)
      (funext fun i ↦ by rw [congr_fun hp_eq i]))
  rw [hS_eq] at hlat hper hge hwit
  exact ⟨⟨e.trans e_path⟩, hrbox, _, hlat, hp_eq ▸ hper, hge, hwit⟩

end BoxLatticeConstruction

end Papers.arxiv_2107_13615
