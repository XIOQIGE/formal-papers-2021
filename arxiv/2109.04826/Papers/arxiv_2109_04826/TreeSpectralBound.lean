module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Einollahzadeh, M. A. Nematollahi, "An
   improved lower bound for the Seidel energy of tree graphs", arXiv:2109.04826,
   https://arxiv.org/abs/2109.04826. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04826.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Spectral Lower Bounds for Bipartite Graphs, Paths, and Trees

This module proves spectral lower bounds on Seidel energy for bipartite graphs, small path graphs,
and finite trees under standard Lean axioms, supporting the main Seidel energy lower bound of
M. Einollahzadeh and M. A. Nematollahi, *"An improved lower bound for the Seidel energy of tree
graphs"* (`arXiv:2109.04826v1`).

## Main declarations

- `seidelEnergy_ge_of_isBipartite`: Weyl–bipartite lower bound
  `2 n - 4 + 2 B(G) ≤ G.seidelEnergy` for every bipartite graph of order `n ≥ 2`.
- `seidelEnergy_pathGraph_five_ge`, `seidelEnergy_pathGraph_six_ge`: base-case lower bounds
  `8 ≤ (pathGraph 5).seidelEnergy` and `10 ≤ (pathGraph 6).seidelEnergy`.
- `bipartiteExcess_ge_of_disjoint_stars`, `bipartiteExcess_ge_of_double_star`: Courant–Fischer
  Rayleigh bounds on `bipartiteExcess G` from induced disjoint star forests and symmetric double
  stars.
- `tree_bipartiteExcess_bound`, `seidelEnergy_ge_tree_spectral`: rooted depth-mod-3 decomposition
  yielding `n - D(T) ≤ 2 (1 + B(T)) ^ 2` and `2 n - 6 + √(2 (n - D(T))) ≤ T.seidelEnergy` for
  every tree of order `n ≥ 2`.

## Source correspondence

Corresponds to Section 2 of
`An_improved_lower_bound_for_the_Seidel_energy_of_tree_graphs.tex`
(`arXiv:2109.04826v1`):
- Base-case path bounds (Theorem 7 ``, line 282): `seidelEnergy_pathGraph_five_ge`,
  `seidelEnergy_pathGraph_six_ge`.
- Unconditional tree spectral branch (Theorem 7 ``, lines 277–298):
  `seidelEnergy_ge_of_isBipartite`, `bipartiteExcess_ge_of_disjoint_stars`,
  `bipartiteExcess_ge_of_double_star`, `tree_bipartiteExcess_bound`,
  `seidelEnergy_ge_tree_spectral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_04826

open SimpleGraph
open scoped Matrix

/-! ### 1. Weyl--Bipartite Seidel Energy Lower Bound and Path Graph Bounds -/

private lemma max_one_sub_add_max_one_add (x : ℝ) :
    max 0 (1 - 2 * x) + max 0 (1 + 2 * x) = 2 + max 0 (2 * x - 1) + max 0 (-2 * x - 1) := by
  rcases le_or_gt x (-1 / 2) with hx1 | hx1
  · rw [max_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rcases le_or_gt x (1 / 2) with hx2 | hx2
    · rw [max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]; ring

private lemma le_bipartiteExcess_of_le_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {j : Fin (Fintype.card V)} (hj : (j : ℕ) ≠ 0)
    {c : ℝ} (hc : c ≤ G.adjEigenvalues j) : 2 * c - 1 ≤ bipartiteExcess G := by
  rw [bipartiteExcess_def]; let f : Fin (Fintype.card V) → ℝ :=
    fun i ↦ if (i : ℕ) = 0 then 0 else max 0 (2 * G.adjEigenvalues i - 1)
  have hle : f j ≤ ∑ i, f i := Finset.single_le_sum (f := f) (fun i _ ↦ by
    dsimp [f]; split_ifs <;> [exact le_rfl; exact le_max_left 0 _]) (Finset.mem_univ j)
  rw [show f j = max 0 (2 * G.adjEigenvalues j - 1) by simp [f, hj]] at hle
  exact (le_trans (by linarith) (le_max_right 0 _)).trans hle

/-- For every bipartite finite simple graph `G` on at least two vertices, the Seidel energy
satisfies `2 |V| - 4 + 2 B(G) ≤ E_S(G)`, where `B(G)` is `bipartiteExcess G`. -/
theorem seidelEnergy_ge_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hB : G.IsBipartite) (hn : 2 ≤ Fintype.card V) :
    2 * (Fintype.card V : ℝ) - 4 + 2 * bipartiteExcess G ≤ G.seidelEnergy := by
  set n := Fintype.card V; let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  let M : Finset (Fin n) := (Finset.univ.erase i₀).erase i₁
  have hM_mem (j : Fin n) : j ∈ M ↔ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n - 2 := by
    simp only [M, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, i₀, i₁]; omega
  have hM_card : M.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  let φ : Fin n → Fin n := fun j ↦ ⟨min ((j : ℕ) + 1) (n - 1), by omega⟩
  have hφ_val {j} (hj : j ∈ M) : (φ j : ℕ) = j + 1 := by have := (hM_mem j).mp hj; dsimp [φ]; omega
  have hφ_inj : Set.InjOn φ M := fun a ha b hb hab ↦ by
    have hv := congrArg Fin.val hab; rw [hφ_val ha, hφ_val hb] at hv; exact Fin.ext (by omega)
  have hweyl_sum : ∑ j ∈ M, max 0 (1 - 2 * G.adjEigenvalues j) ≤
      ∑ k : Fin n, max 0 (-G.seidelEigenvalues k) := calc
    ∑ j ∈ M, max 0 (1 - 2 * G.adjEigenvalues j)
      ≤ ∑ j ∈ M, max 0 (-G.seidelEigenvalues (φ j)) := Finset.sum_le_sum fun j hj ↦ by
        have hw := G.seidelEigenvalues_le_neg_one_sub_two_mul_adjEigenvalues
          (show (j : ℕ) + 1 ≤ (φ j : ℕ) by rw [hφ_val hj])
        rw [hB.adjEigenvalues_rev j] at hw; exact max_le_max_left 0 (by linarith)
    _ = ∑ k ∈ M.image φ, max 0 (-G.seidelEigenvalues k) :=
        (Finset.sum_image (f := fun k ↦ max 0 (-G.seidelEigenvalues k)) hφ_inj).symm
    _ ≤ ∑ k : Fin n, max 0 (-G.seidelEigenvalues k) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_left 0 _
  have hrev_mem {j : Fin n} (hj : j ∈ M) : j.rev ∈ M :=
    (by have := (hM_mem j).mp hj; rw [hM_mem, Fin.val_rev]; omega)
  have hrev_sum (f : Fin n → ℝ) : ∑ j ∈ M, f j.rev = ∑ j ∈ M, f j :=
    Finset.sum_bij (fun j _ ↦ j.rev) (fun _ hj ↦ hrev_mem hj) (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun b hb ↦ ⟨b.rev, hrev_mem hb, Fin.rev_rev b⟩) (fun _ _ ↦ rfl)
  have hpair_sum : 2 * ∑ j ∈ M, max 0 (1 - 2 * G.adjEigenvalues j) =
      2 * (M.card : ℝ) + 2 * ∑ j ∈ M, max 0 (2 * G.adjEigenvalues j - 1) := by
    have hsym (a b : ℝ) : ∑ j ∈ M, max 0 (a + b * G.adjEigenvalues j) =
        ∑ j ∈ M, max 0 (a - b * G.adjEigenvalues j) := by
      rw [← hrev_sum (fun j ↦ max 0 (a - b * G.adjEigenvalues j))]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hB.adjEigenvalues_rev j]; ring_nf
    have h3 : ∑ j ∈ M, max 0 (1 - 2 * G.adjEigenvalues j) +
        ∑ j ∈ M, max 0 (1 + 2 * G.adjEigenvalues j) =
          (M.card : ℝ) * 2 + ∑ j ∈ M, max 0 (2 * G.adjEigenvalues j - 1) +
            ∑ j ∈ M, max 0 (-2 * G.adjEigenvalues j - 1) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [max_one_sub_add_max_one_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2' : ∑ j ∈ M, max 0 (-2 * G.adjEigenvalues j - 1) =
        ∑ j ∈ M, max 0 (2 * G.adjEigenvalues j - 1) := by
      simpa only [show ∀ x : ℝ, -1 + -2 * x = -2 * x - 1 from fun _ ↦ by ring,
        show ∀ x : ℝ, -1 - -2 * x = 2 * x - 1 from fun _ ↦ by ring] using hsym (-1) (-2)
    linarith [hsym 1 2]
  have hB_eq : bipartiteExcess G = ∑ j ∈ M, max 0 (2 * G.adjEigenvalues j - 1) := by
    rw [bipartiteExcess_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      show (if (i₀ : ℕ) = 0 then (0 : ℝ) else max 0 (2 * G.adjEigenvalues i₀ - 1)) = 0 by simp [i₀],
      zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
    have hi₁_nonpos : G.adjEigenvalues i₁ ≤ 0 := by
      have hsymm := hB.adjEigenvalues_rev i₀; rw [show i₀.rev = i₁ by ext; simp [i₀, i₁]] at hsymm
      linarith [G.adjEigenvalues_antitone (show i₀ ≤ i₁ by
        rw [Fin.le_iff_val_le_val]; dsimp [i₀, i₁]; omega)]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [i₁]; omega),
      max_eq_left (by linarith), zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have := (hM_mem j).mp hj; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hcard_cast : ((M.card : ℕ) : ℝ) = (n : ℝ) - 2 := (by rw [hM_card, Nat.cast_sub hn]; norm_num)
  rw [G.seidelEnergy_eq_two_mul_sum_neg_part, hB_eq]; linarith

/-- The `5`-vertex path graph `pathGraph 5` has Seidel energy at least `8`. -/
theorem seidelEnergy_pathGraph_five_ge : (8 : ℝ) ≤ (pathGraph 5).seidelEnergy := by
  have hse := seidelEnergy_ge_of_isBipartite _ (isTree_pathGraph_add_one 4).isBipartite (by simp)
  let j₁ : Fin (Fintype.card (Fin 5)) := Fin.cast (Fintype.card_fin 5).symm ⟨1, by decide⟩
  have heig : (1 : ℝ) ≤ (pathGraph 5).adjEigenvalues j₁ := by
    rw [adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 5 ⟨1, by decide⟩, pathAdjEigenvalue_apply]
    dsimp; push_cast
    rw [show (1 + 1) * Real.pi / (5 + 1) = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num
  have hB := le_bipartiteExcess_of_le_adjEigenvalues (pathGraph 5) (j := j₁) (by decide) heig
  rw [Fintype.card_fin] at hse; push_cast at hse; linarith

/-- The `6`-vertex path graph `pathGraph 6` has Seidel energy at least `10`. -/
theorem seidelEnergy_pathGraph_six_ge : (10 : ℝ) ≤ (pathGraph 6).seidelEnergy := by
  have hse := seidelEnergy_ge_of_isBipartite _ (isTree_pathGraph_add_one 5).isBipartite (by simp)
  let j₁ : Fin (Fintype.card (Fin 6)) := Fin.cast (Fintype.card_fin 6).symm ⟨1, by decide⟩
  have heig : (1 : ℝ) ≤ (pathGraph 6).adjEigenvalues j₁ := by
    rw [adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 6 ⟨1, by decide⟩, pathAdjEigenvalue_apply]
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (x := (((1 : ℕ) : ℝ) + 1) * Real.pi / (6 + 1))
      (y := Real.pi / 3) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at hcos; dsimp; linarith
  have hB := le_bipartiteExcess_of_le_adjEigenvalues (pathGraph 6) (j := j₁) (by decide) heig
  rw [Fintype.card_fin] at hse; push_cast at hse; linarith

/-! ### 2. Rayleigh Spectral Bounds for Induced Star Forests and Double Stars -/

private lemma four_mul_sum_le_sq_one_add {q : ℕ} (a : Fin q → ℝ) (ha : ∀ i, 1 ≤ a i) :
    4 * ∑ i : Fin q, a i ≤ (1 + ∑ i : Fin q, (2 * Real.sqrt (a i) - 1)) ^ 2 := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    set S := ∑ i : Fin m, a i.castSucc; set T := ∑ i : Fin m, (2 * Real.sqrt (a i.castSucc) - 1)
    set s := Real.sqrt (a (Fin.last m)); have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (ha (Fin.last m))
    have hih : 4 * S ≤ (1 + T) ^ 2 := ih (fun i ↦ a i.castSucc) (fun i ↦ ha i.castSucc)
    have hs2 : s ^ 2 = a (Fin.last m) := Real.sq_sqrt (by linarith [ha (Fin.last m)])
    rcases eq_or_ne m 0 with rfl | hm
    · rw [show S = 0 by simp [S], show T = 0 by simp [T]]; nlinarith
    · let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      let g : Fin m → ℝ := fun j ↦ 2 * Real.sqrt (a j.castSucc) - 1
      have h1 (j : Fin m) : 1 ≤ g j := by
        have := Real.one_le_sqrt.mpr (ha j.castSucc); dsimp [g]; linarith
      have hT1 : 1 ≤ T := (h1 i0).trans (Finset.single_le_sum (f := g)
        (fun j _ ↦ by linarith [h1 j]) (Finset.mem_univ i0))
      nlinarith

/-- **Disjoint induced star-forest spectral bound.** Given `p` pairwise vertex-disjoint induced
stars `(center i, leaves i)` in `G` with no cross-edges and nonincreasing leaf counts `≥ 1`,
`bipartiteExcess G` bounds `∑_{k ≥ 1} (2 √a_k - 1)`, `4 ∑_{k ≥ 1} a_k` by `(1 + B) ^ 2`, `p - 1`. -/
theorem bipartiteExcess_ge_of_disjoint_stars {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ} (center : Fin p → V)
    (leaves : Fin p → Finset V) (hpos : ∀ i, 1 ≤ (leaves i).card)
    (hanti : Antitone (fun i ↦ (leaves i).card)) (hmem : ∀ i, center i ∉ leaves i)
    (hadj : ∀ i, ∀ x ∈ leaves i, G.Adj (center i) x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (insert (center i) (leaves i)) (insert (center j) (leaves j)))
    (hnoedge : ∀ i j, i ≠ j → ∀ x ∈ insert (center i) (leaves i),
      ∀ y ∈ insert (center j) (leaves j), ¬ G.Adj x y)
    (hno_leaf_edge : ∀ i, ∀ x ∈ leaves i, ∀ y ∈ leaves i, ¬ G.Adj x y) :
    (∑ k : Fin p, if (k : ℕ) = 0 then 0 else 2 * Real.sqrt ((leaves k).card : ℝ) - 1) ≤
        bipartiteExcess G ∧
      4 * (∑ k : Fin p, if (k : ℕ) = 0 then 0 else ((leaves k).card : ℝ)) ≤
        (1 + bipartiteExcess G) ^ 2 ∧ ((p - 1 : ℕ) : ℝ) ≤ bipartiteExcess G := by
  have hcinj : Function.Injective center := fun i j hij ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj i j hne)
      (Finset.mem_insert_self _ _) (hij ▸ Finset.mem_insert_self _ _)
  have hp_le : p ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective center hcinj
  let S : Fin p → Finset V := fun i ↦ insert (center i) (leaves i)
  let w : Fin p → V → ℝ := fun i v ↦
    if v = center i then Real.sqrt ((leaves i).card : ℝ) else if v ∈ leaves i then 1 else 0
  have hw_supp {i : Fin p} {v : V} (hv : v ∉ S i) : w i v = 0 := by
    simp [w, show v ≠ center i from fun h ↦ hv (h ▸ Finset.mem_insert_self _ _),
      show v ∉ leaves i from fun h ↦ hv (Finset.mem_insert_of_mem h)]
  have hsumS (i : Fin p) (f : V → ℝ) (hf : ∀ v, v ∉ S i → f v = 0) :
      ∑ v : V, f v = f (center i) + ∑ x ∈ leaves i, f x := by
    rw [← Finset.sum_subset (Finset.subset_univ (S i)) fun v _ hv ↦ hf v hv,
      Finset.sum_insert (hmem i)]
  have hw_ne (i : Fin p) : w i ≠ 0 := fun h0 ↦ by
    have hc := congrFun h0 (center i); simp only [w, ↓reduceIte, Pi.zero_apply] at hc
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hpos i)).ne' hc
  have hw_orth {i j : Fin p} (hij : i ≠ j) : w i ⬝ᵥ w j = 0 := Finset.sum_eq_zero fun v _ ↦ by
    by_cases hvi : v ∈ S i <;> [rw [hw_supp (Finset.disjoint_left.mp (hdisj i j hij) hvi),
      mul_zero]; rw [hw_supp hvi, zero_mul]]
  have hw_Aorth {i j : Fin p} (hij : i ≠ j) : w i ⬝ᵥ (G.adjMatrix ℝ *ᵥ w j) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      by_cases hxi : x ∈ S i
      · rw [show (G.adjMatrix ℝ *ᵥ w j) x = 0 from Finset.sum_eq_zero fun y _ ↦ by
          by_cases hyj : y ∈ S j <;> [simp [adjMatrix_apply, hnoedge i j hij x hxi y hyj];
            rw [hw_supp hyj, mul_zero]], mul_zero]
      · rw [hw_supp hxi, zero_mul]
  have hw_quad (i : Fin p) :
      w i ⬝ᵥ (G.adjMatrix ℝ *ᵥ w i) = Real.sqrt ((leaves i).card : ℝ) * (w i ⬝ᵥ w i) := by
    have honS {x : V} (hx : x ∈ S i) :
        (G.adjMatrix ℝ *ᵥ w i) x = Real.sqrt ((leaves i).card : ℝ) * w i x := by
      rw [Matrix.mulVec, dotProduct, hsumS i _ fun y hy ↦ by rw [hw_supp hy, mul_zero]]
      rcases Finset.mem_insert.mp hx with rfl | hxl
      · rw [show G.adjMatrix ℝ (center i) (center i) * w i (center i) = 0 by simp [adjMatrix_apply],
          zero_add, Finset.sum_congr rfl fun y hy ↦ show G.adjMatrix ℝ (center i) y * w i y = 1 by
            simp [adjMatrix_apply, hadj i y hy, w,
              show y ≠ center i from fun h ↦ hmem i (h ▸ hy), hy],
          Finset.sum_const, nsmul_eq_mul, mul_one]
        simp only [w, ↓reduceIte]; exact (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      · rw [Finset.sum_eq_zero fun y hy ↦ show G.adjMatrix ℝ x y * w i y = 0 by
          simp [adjMatrix_apply, hno_leaf_edge i x hxl y hy], add_zero]
        simp [adjMatrix_apply, (hadj i x hxl).symm, w,
          show x ≠ center i from fun h ↦ hmem i (h ▸ hxl), hxl]
    rw [dotProduct, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x ∈ S i <;> [rw [honS hx]; rw [hw_supp hx]] <;> ring
  have heig (k) : Real.sqrt ((leaves k).card : ℝ) ≤ G.adjEigenvalues (Fin.castLE hp_le k) := by
    let v : Fin ((k : ℕ) + 1) → V → ℝ := fun j ↦ w ⟨j.val, by omega⟩
    refine G.le_adjEigenvalues_of_orthogonal_rayleigh v (fun j ↦ hw_ne ⟨j.val, by omega⟩)
      (fun _ _ hne ↦ hw_orth fun h ↦ hne (Fin.ext ((Fin.mk.injEq ..).mp h)))
      (fun _ _ hne ↦ hw_Aorth fun h ↦ hne (Fin.ext ((Fin.mk.injEq ..).mp h)))
      (fun j ↦ ?_) (Fin.castLE hp_le k) (Nat.lt_succ_self (k : ℕ))
    dsimp [v]; rw [hw_quad]
    have hj_le : (⟨j.val, by omega⟩ : Fin p) ≤ k :=
      Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp j.isLt)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hanti hj_le))
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hsum_le : (∑ k : Fin p, if (k : ℕ) = 0 then 0 else
      2 * Real.sqrt ((leaves k).card : ℝ) - 1) ≤ bipartiteExcess G := by
    rw [bipartiteExcess_def]
    let emb : Fin p ↪ Fin (Fintype.card V) := ⟨Fin.castLE hp_le, Fin.castLE_injective hp_le⟩
    let g (i : Fin _) := if (i : ℕ) = 0 then 0 else max 0 (2 * G.adjEigenvalues i - 1)
    calc
      (∑ k : Fin p, if (k : ℕ) = 0 then 0 else 2 * Real.sqrt ((leaves k).card : ℝ) - 1)
        ≤ ∑ k : Fin p, g (emb k) := Finset.sum_le_sum fun k _ ↦ by
          dsimp [g, emb]; split_ifs <;> [exact le_rfl; exact (by linarith [heig k] :
            _ ≤ 2 * G.adjEigenvalues (Fin.castLE hp_le k) - 1).trans (le_max_right 0 _)]
      _ = ∑ i ∈ Finset.univ.map emb, g i := (Finset.sum_map Finset.univ emb g).symm
      _ ≤ ∑ i : Fin (Fintype.card V), g i := Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
          dsimp [g]; split_ifs <;> [exact le_rfl; exact le_max_left 0 _]
  refine ⟨hsum_le, ?_⟩; rcases p with _ | q
  · exact ⟨by simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]; positivity,
      by simpa using bipartiteExcess_nonneg G⟩
  · rw [Fin.sum_univ_succ] at hsum_le ⊢
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, zero_add] at hsum_le ⊢
    have hterm_ge1 (i : Fin q) : 1 ≤ 2 * Real.sqrt ((leaves i.succ).card : ℝ) - 1 := by
      have := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (hpos i.succ)); linarith
    have hq : (q : ℝ) ≤ ∑ i : Fin q, (2 * Real.sqrt ((leaves i.succ).card : ℝ) - 1) := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_ge1 i
    have hnn : 0 ≤ ∑ i : Fin q, (2 * Real.sqrt ((leaves i.succ).card : ℝ) - 1) :=
      Finset.sum_nonneg fun i _ ↦ by linarith [hterm_ge1 i]
    have h4 := four_mul_sum_le_sq_one_add (fun i : Fin q ↦ ((leaves i.succ).card : ℝ))
      fun i ↦ Nat.one_le_cast.mpr (hpos i.succ)
    exact ⟨h4.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2),
      by simpa using hq.trans hsum_le⟩
private lemma two_le_bipartiteExcess_of_three_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u₀ v₀ u₁ v₁ u₂ v₂ : V)
    (h0 : G.Adj u₀ v₀) (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂)
    (hd01 : Disjoint ({u₀, v₀} : Finset V) {u₁, v₁})
    (hd02 : Disjoint ({u₀, v₀} : Finset V) {u₂, v₂})
    (hd12 : Disjoint ({u₁, v₁} : Finset V) {u₂, v₂})
    (hn01 : ∀ x ∈ ({u₀, v₀} : Finset V), ∀ y ∈ ({u₁, v₁} : Finset V), ¬ G.Adj x y)
    (hn02 : ∀ x ∈ ({u₀, v₀} : Finset V), ∀ y ∈ ({u₂, v₂} : Finset V), ¬ G.Adj x y)
    (hn12 : ∀ x ∈ ({u₁, v₁} : Finset V), ∀ y ∈ ({u₂, v₂} : Finset V), ¬ G.Adj x y) :
    (2 : ℝ) ≤ bipartiteExcess G := by
  let u : Fin 3 → V := ![u₀, u₁, u₂]; let v : Fin 3 → V := ![v₀, v₁, v₂]
  have hadj (i : Fin 3) : G.Adj (u i) (v i) := by fin_cases i <;> assumption
  obtain ⟨_, _, hge⟩ := bipartiteExcess_ge_of_disjoint_stars G u (fun i ↦ {v i})
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun i ↦ Finset.notMem_singleton.mpr (G.ne_of_adj (hadj i)))
    (fun i x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hadj i)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; exact hd01; exact hd02; exact hd01.symm; exact absurd rfl hij;
         exact hd12; exact hd02.symm; exact hd12.symm; exact absurd rfl hij])
    (fun i j hij x hx y hy ↦ by
      fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; exact hn01 x hx y hy; exact hn02 x hx y hy;
         exact fun h ↦ hn01 y hy x hx h.symm; exact absurd rfl hij; exact hn12 x hx y hy;
         exact fun h ↦ hn02 y hy x hx h.symm; exact fun h ↦ hn12 y hy x hx h.symm;
         exact absurd rfl hij])
    (fun _ x hx y hy h ↦ by
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at h; exact G.ne_of_adj h rfl)
  simpa using hge

/-- **Induced symmetric double-star `S(b, b)` spectral bound.** If `G` contains adjacent centers
`u₁, u₂` attached to disjoint leaf sets `L₁, L₂` of size `b ≥ 1` with no other induced edges on
`{u₁, u₂} ∪ L₁ ∪ L₂`, then `√(4 b + 1) - 2 ≤ bipartiteExcess G` and `4 b + 1 ≤ (2 + B) ^ 2`. -/
theorem bipartiteExcess_ge_of_double_star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ} (hb : 1 ≤ b) {u₁ u₂ : V} (hu : G.Adj u₁ u₂)
    {L₁ L₂ : Finset V} (hL₁ : L₁.card = b) (hL₂ : L₂.card = b)
    (huL₁ : Disjoint ({u₁, u₂} : Finset V) L₁) (huL₂ : Disjoint ({u₁, u₂} : Finset V) L₂)
    (hL₁₂ : Disjoint L₁ L₂) (hadj₁ : ∀ x ∈ L₁, G.Adj u₁ x) (hadj₂ : ∀ y ∈ L₂, G.Adj u₂ y)
    (hnoL₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, ¬ G.Adj x y) (hnoL₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, ¬ G.Adj x y)
    (hnoL₁₂ : ∀ x ∈ L₁, ∀ y ∈ L₂, ¬ G.Adj x y)
    (hnou₁L₂ : ∀ y ∈ L₂, ¬ G.Adj u₁ y) (hnou₂L₁ : ∀ x ∈ L₁, ¬ G.Adj u₂ x) :
    Real.sqrt (4 * (b : ℝ) + 1) - 2 ≤ bipartiteExcess G ∧
      4 * (b : ℝ) + 1 ≤ (2 + bipartiteExcess G) ^ 2 := by
  have hu₁₂ : u₁ ≠ u₂ := G.ne_of_adj hu; let U : Finset V := ({u₁, u₂} ∪ L₁) ∪ L₂
  have hdisj_uL₁₂ : Disjoint ({u₁, u₂} ∪ L₁) L₂ := Finset.disjoint_union_left.mpr ⟨huL₂, hL₁₂⟩
  have hcardV : 1 < Fintype.card V := by
    have hU : U.card = 2 + b + b := by
      rw [Finset.card_union_of_disjoint hdisj_uL₁₂, Finset.card_union_of_disjoint huL₁,
        Finset.card_pair hu₁₂, hL₁, hL₂]
    have := Finset.card_le_univ U; omega
  have hsum (h : V → ℝ) (hh : ∀ z, z ∉ U → h z = 0) :
      ∑ z : V, h z = h u₁ + h u₂ + (∑ x ∈ L₁, h x) + (∑ y ∈ L₂, h y) := by
    rw [← Finset.sum_subset (Finset.subset_univ U) fun z _ hz ↦ hh z hz,
      Finset.sum_union hdisj_uL₁₂, Finset.sum_union huL₁, Finset.sum_pair hu₁₂]
  let vec : ℝ → ℝ → V → ℝ := fun sgn c z ↦ if z = u₁ then c else if z = u₂ then sgn * c
    else if z ∈ L₁ then 1 else if z ∈ L₂ then sgn else 0
  have hvec_supp (sgn c : ℝ) {z : V} (hz : z ∉ U) : vec sgn c z = 0 := by
    simp [vec, show z ≠ u₁ from fun h ↦ hz (by simp [U, h]),
      show z ≠ u₂ from fun h ↦ hz (by simp [U, h]),
      show z ∉ L₁ from fun h ↦ hz (by simp [U, h]), show z ∉ L₂ from fun h ↦ hz (by simp [U, h])]
  have hvec_L₁ (sgn c : ℝ) {x : V} (hx : x ∈ L₁) : vec sgn c x = 1 := by
    simp [vec, show x ≠ u₁ from fun h ↦ Finset.disjoint_left.mp huL₁ (by simp) (h ▸ hx),
      show x ≠ u₂ from fun h ↦ Finset.disjoint_left.mp huL₁ (by simp) (h ▸ hx), hx]
  have hvec_L₂ (sgn c : ℝ) {y : V} (hy : y ∈ L₂) : vec sgn c y = sgn := by
    simp [vec, show y ≠ u₁ from fun h ↦ Finset.disjoint_left.mp huL₂ (by simp) (h ▸ hy),
      show y ≠ u₂ from fun h ↦ Finset.disjoint_left.mp huL₂ (by simp) (h ▸ hy),
      Finset.disjoint_right.mp hL₁₂ hy, hy]
  have hdot_Avec {sgn c : ℝ} (hsgn : sgn ^ 2 = 1) (hc : c ^ 2 = sgn * c + (b : ℝ))
      {g : V → ℝ} (hg : ∀ z, z ∉ U → g z = 0) :
      g ⬝ᵥ (G.adjMatrix ℝ *ᵥ vec sgn c) = c * (g ⬝ᵥ vec sgn c) := by
    have hexp (z : V) : (G.adjMatrix ℝ *ᵥ vec sgn c) z =
        G.adjMatrix ℝ z u₁ * vec sgn c u₁ + G.adjMatrix ℝ z u₂ * vec sgn c u₂ +
          (∑ x ∈ L₁, G.adjMatrix ℝ z x * vec sgn c x) +
          (∑ y ∈ L₂, G.adjMatrix ℝ z y * vec sgn c y) := by
      rw [Matrix.mulVec, dotProduct]; exact hsum _ fun w hw ↦ by rw [hvec_supp sgn c hw, mul_zero]
    have hzL₁ {z} (h : ∀ x ∈ L₁, ¬ G.Adj z x) : ∑ x ∈ L₁, G.adjMatrix ℝ z x * vec sgn c x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [adjMatrix_apply, h x hx]
    have hzL₂ {z} (h : ∀ y ∈ L₂, ¬ G.Adj z y) : ∑ y ∈ L₂, G.adjMatrix ℝ z y * vec sgn c y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [adjMatrix_apply, h y hy]
    have honU {z : V} (hz : z ∈ U) : (G.adjMatrix ℝ *ᵥ vec sgn c) z = c * vec sgn c z := by
      simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ((hz1 | hz2) | hz1) | hz2
      · rw [hz1, hexp u₁, hzL₂ hnou₁L₂, Finset.sum_congr rfl fun x hx ↦ show
            G.adjMatrix ℝ u₁ x * vec sgn c x = 1 by
              simp [adjMatrix_apply, hadj₁ x hx, hvec_L₁ sgn c hx],
          Finset.sum_const, hL₁, nsmul_eq_mul]
        simp [adjMatrix_apply, hu, vec, hu₁₂.symm]; nlinarith [hc]
      · rw [hz2, hexp u₂, hzL₁ hnou₂L₁, Finset.sum_congr rfl fun y hy ↦ show
            G.adjMatrix ℝ u₂ y * vec sgn c y = sgn by
              simp [adjMatrix_apply, hadj₂ y hy, hvec_L₂ sgn c hy],
          Finset.sum_const, hL₂, nsmul_eq_mul]
        simp only [adjMatrix_apply, hu.symm, ↓reduceIte, SimpleGraph.irrefl, zero_mul, add_zero,
          one_mul, vec, hu₁₂.symm]
        rw [show c * (sgn * c) = sgn * c ^ 2 by ring, hc,
          show sgn * (sgn * c + (b : ℝ)) = sgn ^ 2 * c + (b : ℝ) * sgn by ring, hsgn, one_mul]
      · rw [hexp z, hzL₁ (hnoL₁ z hz1), hzL₂ (hnoL₁₂ z hz1), hvec_L₁ sgn c hz1]
        simp [adjMatrix_apply, (hadj₁ z hz1).symm,
          show ¬ G.Adj z u₂ from fun h ↦ hnou₂L₁ z hz1 h.symm, vec]
      · rw [hexp z, hzL₁ fun x hx h ↦ hnoL₁₂ x hx z hz2 h.symm, hzL₂ (hnoL₂ z hz2),
          hvec_L₂ sgn c hz2]
        simp [adjMatrix_apply, (hadj₂ z hz2).symm,
          show ¬ G.Adj z u₁ from fun h ↦ hnou₁L₂ z hz2 h.symm, vec, hu₁₂.symm]; ring
    rw [dotProduct, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by
      by_cases hz : z ∈ U <;> [rw [honU hz]; rw [hg z hz]] <;> ring
  set s := Real.sqrt (4 * (b : ℝ) + 1); have hb_real : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hs_sq : s ^ 2 = 4 * (b : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs_gt_two : 2 < s := (by have := Real.sqrt_nonneg (4 * (b : ℝ) + 1); nlinarith)
  let cpos : ℝ := (1 + s) / 2; let cneg : ℝ := (s - 1) / 2
  have hc_le : cneg ≤ cpos := (by dsimp [cpos, cneg]; linarith)
  have hcpos_sq : cpos ^ 2 = 1 * cpos + (b : ℝ) := (by dsimp [cpos]; nlinarith [hs_sq])
  have hcneg_sq : cneg ^ 2 = (-1) * cneg + (b : ℝ) := (by dsimp [cneg]; nlinarith [hs_sq])
  have horth01 : vec 1 cpos ⬝ᵥ vec (-1) cneg = 0 := by
    rw [dotProduct, hsum _ fun z hz ↦ by rw [hvec_supp 1 cpos hz, zero_mul],
      Finset.sum_congr rfl fun x hx ↦ show vec 1 cpos x * vec (-1) cneg x = 1 by
        rw [hvec_L₁ 1 cpos hx, hvec_L₁ (-1) cneg hx, mul_one],
      Finset.sum_congr rfl fun y hy ↦ show vec 1 cpos y * vec (-1) cneg y = -1 by
        rw [hvec_L₂ 1 cpos hy, hvec_L₂ (-1) cneg hy, one_mul],
      Finset.sum_const, Finset.sum_const, hL₁, hL₂, nsmul_eq_mul, nsmul_eq_mul]
    simp only [vec, ↓reduceIte, hu₁₂.symm]; ring
  have hv_ne (s' : ℝ) {c} (hc : 0 < c) : vec s' c ≠ 0 := fun h ↦
    hc.ne' (by simpa [vec] using congrFun h u₁)
  have heig1 : cneg ≤ G.adjEigenvalues ⟨1, hcardV⟩ :=
    G.le_adjEigenvalues_of_orthogonal_rayleigh ![vec 1 cpos, vec (-1) cneg]
      (fun i ↦ by fin_cases i <;> exact hv_ne _ (by dsimp [cpos, cneg]; linarith))
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp <;> [exact absurd rfl hij; exact horth01;
          (rw [dotProduct_comm]; exact horth01); exact absurd rfl hij])
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp <;> [exact absurd rfl hij;
          rw [hdot_Avec (by norm_num) hcneg_sq (fun _ ↦ hvec_supp 1 cpos), horth01, mul_zero];
          rw [hdot_Avec (by norm_num) hcpos_sq (fun _ ↦ hvec_supp (-1) cneg), dotProduct_comm,
            horth01, mul_zero]; exact absurd rfl hij])
      (fun i ↦ by
        fin_cases i <;> dsimp <;>
          [(rw [hdot_Avec (by norm_num) hcpos_sq fun _ ↦ hvec_supp 1 cpos]
            exact mul_le_mul_of_nonneg_right hc_le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _));
           rw [hdot_Avec (by norm_num) hcneg_sq fun _ ↦ hvec_supp (-1) cneg]])
      ⟨1, hcardV⟩ Nat.one_lt_two
  have hB1 : s - 2 ≤ bipartiteExcess G := by
    have h := le_bipartiteExcess_of_le_adjEigenvalues G (j := ⟨1, hcardV⟩) one_ne_zero heig1
    dsimp [cneg] at h; linarith
  exact ⟨hB1, by have := Real.sqrt_nonneg (4 * (b : ℝ) + 1); nlinarith [hs_sq, hB1]⟩
private lemma finset_stars_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {u₀ : V} (hu₀ : u₀ ∈ S)
    (leaves_fn : V → Finset V) (hmax : ∀ u ∈ S, (leaves_fn u).card ≤ (leaves_fn u₀).card)
    (hpos : ∀ u ∈ S, 1 ≤ (leaves_fn u).card) (hmem : ∀ u ∈ S, u ∉ leaves_fn u)
    (hadj : ∀ u ∈ S, ∀ x ∈ leaves_fn u, G.Adj u x)
    (hdisj : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → Disjoint (insert u (leaves_fn u)) (insert w (leaves_fn w)))
    (hnoedge : ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
      ∀ x ∈ insert u (leaves_fn u), ∀ y ∈ insert w (leaves_fn w), ¬ G.Adj x y)
    (hno_leaf : ∀ u ∈ S, ∀ x ∈ leaves_fn u, ∀ y ∈ leaves_fn u, ¬ G.Adj x y) :
    4 * (∑ u ∈ S.erase u₀, ((leaves_fn u).card : ℝ)) ≤ (1 + bipartiteExcess G) ^ 2 ∧
      ((S.card - 1 : ℕ) : ℝ) ≤ bipartiteExcess G ∧
      (bipartiteExcess G < 1 → ∑ u ∈ S.erase u₀, (leaves_fn u).card = 0) := by
  classical
  let p := Fintype.card S; have hp : p = S.card := Fintype.card_coe S
  let e₀ : Fin p ≃ S := (Fintype.equivFin S).symm
  let e : Fin p ≃ S := (Tuple.sortDesc (fun i : Fin p ↦ (leaves_fn (e₀ i).1).card)).trans e₀
  let center : Fin p → V := fun i ↦ (e i).1
  have hanti : Antitone fun i ↦ (leaves_fn (center i)).card :=
    Tuple.antitone_sortDesc (fun i : Fin p ↦ (leaves_fn (e₀ i).1).card)
  obtain ⟨_, h4, hcard⟩ := bipartiteExcess_ge_of_disjoint_stars G center
    (fun i ↦ leaves_fn (center i)) (fun i ↦ hpos _ (e i).2) hanti (fun i ↦ hmem _ (e i).2)
    (fun i x hx ↦ hadj _ (e i).2 x hx)
    (fun i j hij ↦ hdisj _ (e i).2 _ (e j).2 fun h ↦ hij (e.injective (Subtype.ext h)))
    (fun i j hij ↦ hnoedge _ (e i).2 _ (e j).2 fun h ↦ hij (e.injective (Subtype.ext h)))
    (fun i x hx y hy ↦ hno_leaf _ (e i).2 x hx y hy)
  let i₀ : Fin p := ⟨0, by rw [hp]; exact Finset.card_pos.mpr ⟨u₀, hu₀⟩⟩
  have hc0 : (leaves_fn (center i₀)).card = (leaves_fn u₀).card := by
    refine le_antisymm (hmax _ (e i₀).2) ?_
    have h := hanti (Fin.le_iff_val_le_val.mpr (Nat.zero_le _) : i₀ ≤ e.symm ⟨u₀, hu₀⟩)
    dsimp only [center] at h; rw [e.apply_symm_apply] at h; exact h
  let g : V → ℝ := fun u ↦ ((leaves_fn u).card : ℝ)
  have hsplit_fin : ∑ k : Fin p, g (center k) =
      g (center i₀) + ∑ k : Fin p, if (k : ℕ) = 0 then 0 else g (center k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), show (if (i₀ : ℕ) = 0 then 0
      else g (center i₀)) = 0 by simp [i₀], zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_right_iff.mpr fun h ↦
      absurd h fun h' ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h')).symm
  have hsplit_S : ∑ k : Fin p, g (center k) = g u₀ + ∑ u ∈ S.erase u₀, g u := by
    rw [(Fintype.sum_equiv e _ (fun x : S ↦ g x.1) fun _ ↦ rfl).trans (Finset.sum_coe_sort S g),
      ← Finset.add_sum_erase _ _ hu₀]
  have hsum_eq : (∑ k : Fin p, if (k : ℕ) = 0 then 0 else g (center k)) = ∑ u ∈ S.erase u₀, g u :=
    by have : g (center i₀) = g u₀ := (by dsimp [g]; exact_mod_cast hc0); linarith
  dsimp only [g] at hsum_eq; rw [hsum_eq] at h4; rw [hp] at hcard; refine ⟨h4, hcard, fun hB1 ↦ ?_⟩
  have hq0 : (S.erase u₀).card = 0 := by
    rw [Finset.card_erase_of_mem hu₀]
    have : S.card - 1 < 1 := (by exact_mod_cast hcard.trans_lt hB1); omega
  rw [Finset.card_eq_zero.mp hq0, Finset.sum_empty]

/-! ### 3. Rooted Depth-Mod-3 Tree Decomposition and Unconditional Tree Spectral Bound -/

private lemma existsUnique_tree_parent {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (r v : V) (hv : v ≠ r) : ∃! u : V, T.Adj u v ∧ T.dist r u + 1 = T.dist r v := by
  obtain ⟨q, _, hqlen⟩ := hT.connected.exists_path_of_dist v r
  have hexists : ∃ u : V, T.Adj u v ∧ T.dist r u + 1 = T.dist r v := by
    cases q with
    | nil => exact absurd rfl hv
    | @cons _ u _ hadj tail =>
      have hdv : T.dist r v = tail.length + 1 := by rw [dist_comm, ← hqlen, Walk.length_cons]
      have hdu_le : T.dist r u ≤ tail.length := dist_comm (G := T) ▸ dist_le tail
      exact ⟨u, hadj.symm, by have := hT.dist_eq_dist_add_one_of_adj r hadj.symm; omega⟩
  obtain ⟨u₀, hu₀⟩ := hexists; refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  have hpath (w : V) (hw : T.Adj w v ∧ T.dist r w + 1 = T.dist r v) :
      ∃ p : T.Walk v r, p.IsPath ∧ p.snd = w := by
    obtain ⟨pw, hpw, hpwlen⟩ := hT.connected.exists_path_of_dist w r
    have hv_not : v ∉ pw.support := fun hv_mem ↦ by
      obtain ⟨s₀, s₁, hs⟩ := Walk.mem_support_iff_exists_append.mp hv_mem
      have : s₀.length + s₁.length = T.dist r w := by
        rw [← Walk.length_append, ← hs, hpwlen, dist_comm]
      have : T.dist r v ≤ s₁.length := dist_comm (G := T) ▸ dist_le s₁; omega
    exact ⟨Walk.cons hw.1.symm pw, (Walk.cons_isPath_iff _ _).mpr ⟨hpw, hv_not⟩, by simp⟩
  obtain ⟨p₁, hp₁, hs₁⟩ := hpath u hu; obtain ⟨p₂, hp₂, hs₂⟩ := hpath u₀ hu₀
  rw [← hs₁, ← hs₂, (hT.existsUnique_path v r).unique hp₁ hp₂]
private lemma tree_excess_arith_bound {D n c₀ e₀ e₁' d₁ e₂' f₁ : ℕ} {B : ℝ}
    (hB_nn : 0 ≤ B) (hn_le : n ≤ D + (1 + c₀ + e₀ + e₁' + d₁ + e₂' + f₁))
    (h4e₀ : 4 * (e₀ : ℝ) ≤ (1 + B) ^ 2) (he₀_lt1 : B < 1 → e₀ = 0)
    (h4e₁' : 4 * (e₁' : ℝ) ≤ (1 + B) ^ 2) (hc₀_B : (c₀ : ℝ) ≤ B + 1) (he₁'_lt1 : B < 1 → e₁' = 0)
    (h4d₁ : 4 * (d₁ : ℝ) + 1 ≤ (2 + B) ^ 2) (hd₁_small : B < Real.sqrt 5 - 2 → c₀ = 0 ∧ d₁ = 0)
    (h4e₂' : 4 * (e₂' : ℝ) ≤ (1 + B) ^ 2) (he₂'_lt1 : B < 1 → e₂' = 0)
    (h4f₁ : 4 * (f₁ : ℝ) ≤ (1 + B) ^ 2) (hf₁_lt1 : B < 1 → f₁ = 0)
    (htight : ¬ (1 ≤ B ∧ B < 8 / 5 ∧ c₀ = 2 ∧ e₀ = 1 ∧ e₁' = 1 ∧ d₁ = 2 ∧ e₂' = 1 ∧ f₁ = 1)) :
    (n : ℝ) - (D : ℝ) ≤ 2 * (1 + B) ^ 2 := by
  have hnat_le {k m : ℕ} (hk : (k : ℝ) < (m + 1 : ℕ)) : k ≤ m :=
    Nat.lt_succ_iff.mp (by exact_mod_cast hk)
  have hn' : (n : ℝ) ≤ (D : ℝ) + (1 + (c₀ : ℝ) + (e₀ : ℝ) + (e₁' : ℝ) + (d₁ : ℝ) +
      (e₂' : ℝ) + (f₁ : ℝ)) := by exact_mod_cast hn_le
  have hn_real : (n : ℝ) - (D : ℝ) ≤
      1 + (c₀ : ℝ) + (e₀ : ℝ) + (e₁' : ℝ) + (d₁ : ℝ) + (e₂' : ℝ) + (f₁ : ℝ) := by linarith
  by_cases hB_large : 7 / 3 ≤ B ^ 2
  · linarith [show (1 + B) ^ 2 = 1 + 2 * B + B ^ 2 by ring,
      show (2 + B) ^ 2 = 4 + 4 * B + B ^ 2 by ring]
  · push Not at hB_large; by_cases hB_one : B < 1
    · have he₀0 := he₀_lt1 hB_one; have he₁'0 := he₁'_lt1 hB_one
      have he₂'0 := he₂'_lt1 hB_one; have hf₁0 := hf₁_lt1 hB_one
      by_cases hB_small : B < Real.sqrt 5 - 2
      · obtain ⟨hc₀0, hd₁0⟩ := hd₁_small hB_small
        simp only [hc₀0, he₀0, he₁'0, hd₁0, he₂'0, hf₁0, Nat.cast_zero, add_zero] at hn_real
        linarith [hn_real, pow_le_pow_left₀ zero_le_one (by linarith : (1 : ℝ) ≤ 1 + B) 2]
      · push Not at hB_small
        have hc₀1 : (c₀ : ℝ) ≤ 1 := (by exact_mod_cast hnat_le (m := 1) (by push_cast; linarith))
        have hd₁1 : (d₁ : ℝ) ≤ 1 := by exact_mod_cast hnat_le (m := 1) (by push_cast; nlinarith)
        simp only [he₀0, he₁'0, he₂'0, hf₁0, Nat.cast_zero, add_zero] at hn_real
        have hs5_le : Real.sqrt 5 ≤ 9 / 4 := (by rw [Real.sqrt_le_iff]; norm_num)
        have hs5_gt : 2 < Real.sqrt 5 := (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
        have hsq_le := pow_le_pow_left₀ (by linarith) (by linarith : Real.sqrt 5 - 1 ≤ 1 + B) 2
        linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),
          show (Real.sqrt 5 - 1) ^ 2 = (Real.sqrt 5) ^ 2 - 2 * Real.sqrt 5 + 1 by ring]
    · push Not at hB_one; have hB_lt : B < 8 / 5 := by nlinarith [hB_large, hB_nn]
      have hle1 {k : ℕ} (hk : 4 * (k : ℝ) ≤ (1 + B) ^ 2) : k ≤ 1 :=
        hnat_le (k := k) (m := 1) (by push_cast; nlinarith [hk, hB_lt, hB_nn])
      have hc₀2 := hnat_le (k := c₀) (m := 2) (by push_cast; linarith [hc₀_B, hB_lt])
      have hd₁2 := hnat_le (k := d₁) (m := 2) (by push_cast; nlinarith [h4d₁, hB_lt, hB_nn])
      have := hle1 h4e₀; have := hle1 h4e₁'; have := hle1 h4e₂'; have := hle1 h4f₁
      by_cases hsum8 : 1 + c₀ + e₀ + e₁' + d₁ + e₂' + f₁ ≤ 8
      · have hcast : (n : ℝ) ≤ (D : ℝ) + 8 :=
          (by exact_mod_cast hn_le.trans (Nat.add_le_add_left hsum8 D))
        linarith [hcast, pow_le_pow_left₀ (by norm_num) (by linarith [hB_one] : (2 : ℝ) ≤ 1 + B) 2]
      · exact False.elim (htight
          ⟨hB_one, hB_lt, by omega, by omega, by omega, by omega, by omega, by omega⟩)

/-- **Rooted depth-mod-3 spectral excess bound for trees.** Every finite tree `T` on at least two
vertices satisfies `|V| - maxAdjLeaves T ≤ 2 (1 + bipartiteExcess T) ^ 2`. -/
theorem tree_bipartiteExcess_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - (maxAdjLeaves T : ℝ) ≤ 2 * (1 + bipartiteExcess T) ^ 2 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r, hr_deg⟩ := T.exists_maximal_degree_vertex; set Δ := T.degree r
  have hΔ_max (u : V) : T.degree u ≤ Δ := hr_deg ▸ T.degree_le_maxDegree u
  have hΔ_pos : 1 ≤ Δ := by
    rw [← hr_deg, ← hT.minDegree_eq_one_of_nontrivial]; exact T.minDegree_le_maxDegree
  let dep : V → ℕ := fun v ↦ T.dist r v; have hdep_r : dep r = 0 := dist_self
  have hdep_eq_zero (v : V) : dep v = 0 ↔ v = r := hT.connected.dist_eq_zero_iff.trans eq_comm
  have hdep_adj {x y : V} (hxy : T.Adj x y) : dep x = dep y + 1 ∨ dep y = dep x + 1 :=
    hT.dist_eq_dist_add_one_of_adj r hxy
  have hdep_ne_adj {x y : V} (hxy : T.Adj x y) : dep x ≠ dep y := hT.dist_ne_of_adj r hxy
  let ch : V → Finset V := fun u ↦ (T.neighborFinset u).filter fun v ↦ dep v = dep u + 1
  have hmem_ch {u v} : v ∈ ch u ↔ T.Adj u v ∧ dep v = dep u + 1 := by simp [ch, mem_neighborFinset]
  have hch_r : ch r = T.neighborFinset r := Finset.ext fun v ↦ by
    simp [ch, dep, mem_neighborFinset, dist_eq_one_iff_adj]
  have hk_r : (ch r).card = Δ := (by rw [hch_r, card_neighborFinset_eq_degree])
  let par (v) := if hv : v = r then r else Classical.choose (existsUnique_tree_parent T hT r v hv)
  have hpar_spec {v : V} (hv : v ≠ r) : T.Adj (par v) v ∧ dep (par v) + 1 = dep v := by
    simpa only [par, hv, ↓reduceDIte] using
      (Classical.choose_spec (existsUnique_tree_parent T hT r v hv)).1
  have hch_iff_par {u v : V} (hv : v ≠ r) : v ∈ ch u ↔ u = par v := by
    rw [hmem_ch]; refine ⟨fun ⟨hadj, hd⟩ ↦ ?_,
      fun h ↦ h ▸ ⟨(hpar_spec hv).1, (hpar_spec hv).2.symm⟩⟩
    simpa only [par, hv, ↓reduceDIte] using
      (Classical.choose_spec (existsUnique_tree_parent T hT r v hv)).2 u ⟨hadj, hd.symm⟩
  have hpar_of_adj {u v : V} (huv : T.Adj u v) (hd : dep v = dep u + 1) : u = par v :=
    (hch_iff_par (by rw [Ne, ← hdep_eq_zero]; omega)).mp (hmem_ch.mpr ⟨huv, hd⟩)
  have hk_deg {u : V} (hu : u ≠ r) : (ch u).card + 1 = T.degree u := by
    have hch_eq : ch u = (T.neighborFinset u).erase (par u) := Finset.ext fun w ↦ by
      simp only [hmem_ch, Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨huw, hdw⟩ ↦ ⟨fun h ↦ by subst h; have := (hpar_spec hu).2; omega, huw⟩,
        fun ⟨hwne, huw⟩ ↦ ⟨huw, ?_⟩⟩
      rcases hdep_adj huw with h1 | h2 <;> [exact absurd (hpar_of_adj huw.symm h1) hwne; exact h2]
    rw [hch_eq, Finset.card_erase_add_one ((T.mem_neighborFinset _ _).mpr (hpar_spec hu).1.symm),
      card_neighborFinset_eq_degree]
  have hk_le {u : V} (hu : u ≠ r) : (ch u).card ≤ Δ - 1 :=
    (by have := hk_deg hu; have := hΔ_max u; omega)
  have hk0 {u} (hu : u ≠ r) : (ch u).card = 0 ↔ T.degree u = 1 := by have := hk_deg hu; omega
  let Lr : Finset V := (ch r).filter fun v ↦ (ch v).card = 0
  let Nr : Finset V := (ch r).filter fun v ↦ 1 ≤ (ch v).card; let c₀ : ℕ := Nr.card
  have hLr_le_D : Lr.card ≤ maxAdjLeaves T := by
    have hLr_eq : Lr = (T.neighborFinset r).filter fun v ↦ T.degree v = 1 := by
      rw [show Lr = (ch r).filter fun v ↦ (ch v).card = 0 from rfl, hch_r]
      exact Finset.filter_congr fun v hv ↦ hk0 (T.ne_of_adj ((mem_neighborFinset ..).mp hv)).symm
    simpa only [adjLeafCount_def, ← hLr_eq] using adjLeafCount_le_maxAdjLeaves T r
  have hΔ_split : Lr.card + c₀ = Δ := by
    rw [show c₀ = Nr.card from rfl, show Nr = (ch r).filter fun v ↦ ¬ (ch v).card = 0 from
      Finset.filter_congr fun _ _ ↦ by omega, Finset.card_filter_add_card_filter_not, hk_r]
  let W : Finset V := (Finset.univ.erase r).filter fun u ↦ 1 ≤ (ch u).card
  let U₀ := W.filter fun u ↦ dep u % 3 = 0; let U₁ := W.filter fun u ↦ dep u % 3 = 1
  let U₂ := W.filter fun u ↦ dep u % 3 = 2; let e₀ := ∑ u ∈ U₀, (ch u).card
  let e₁ := ∑ u ∈ U₁, (ch u).card; let e₂ := ∑ u ∈ U₂, (ch u).card
  have hNr_sub_U₁ : Nr ⊆ U₁ := fun v hv ↦ by
    simp only [Nr, U₁, W, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, hmem_ch,
      hdep_r, zero_add, and_true] at hv ⊢
    exact ⟨⟨(T.ne_of_adj hv.1.1).symm, hv.2⟩, by omega⟩
  have hc₀_le_U₁ : c₀ ≤ U₁.card := Finset.card_le_card hNr_sub_U₁
  have hcard_le : Fintype.card V ≤ 1 + Lr.card + c₀ + e₀ + e₁ + e₂ := by
    let C := ({r} ∪ ch r) ∪ ((U₀.biUnion ch ∪ U₁.biUnion ch) ∪ U₂.biUnion ch)
    have huniv : (Finset.univ : Finset V) ⊆ C := fun v _ ↦ by
      simp only [C, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
      by_cases hvr : v = r
      · exact Or.inl (Or.inl hvr)
      · have hv_ch : v ∈ ch (par v) := (hch_iff_par hvr).mpr rfl; by_cases hpr : par v = r
        · exact Or.inl (Or.inr (hpr ▸ hv_ch))
        · have hpW : par v ∈ W := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hpr, Finset.mem_univ _⟩, Finset.card_pos.mpr ⟨v, hv_ch⟩⟩
          rcases (by omega : dep (par v) % 3 = 0 ∨ dep (par v) % 3 = 1 ∨ dep (par v) % 3 = 2) with
            h0 | h1 | h2
          · exact Or.inr (Or.inl (Or.inl ⟨par v, Finset.mem_filter.mpr ⟨hpW, h0⟩, hv_ch⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨par v, Finset.mem_filter.mpr ⟨hpW, h1⟩, hv_ch⟩))
          · exact Or.inr (Or.inr ⟨par v, Finset.mem_filter.mpr ⟨hpW, h2⟩, hv_ch⟩)
    have hc1 := (Finset.card_le_card huniv).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le {r} (ch r)
    have hc3 := (Finset.card_union_le (U₀.biUnion ch ∪ U₁.biUnion ch) (U₂.biUnion ch)).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hb : (U₀.biUnion ch).card ≤ e₀ ∧ (U₁.biUnion ch).card ≤ e₁ ∧ (U₂.biUnion ch).card ≤ e₂ :=
      ⟨Finset.card_biUnion_le, Finset.card_biUnion_le, Finset.card_biUnion_le⟩
    rw [Finset.card_univ] at hc1; rw [Finset.card_singleton, hk_r] at hc2; omega
  have hch_not_mem (u : V) : u ∉ ch u := (by rw [hmem_ch]; rintro ⟨_, h⟩; omega)
  have hch_no_leaf (u : V) : ∀ x ∈ ch u, ∀ y ∈ ch u, ¬ T.Adj x y := fun x hx y hy hxy ↦
    hdep_ne_adj hxy ((hmem_ch.mp hx).2.trans (hmem_ch.mp hy).2.symm)
  have hmod3_disj {u w : V} (huw : u ≠ w) (hmod : dep u % 3 = dep w % 3) :
      Disjoint (insert u (ch u)) (insert w (ch w)) := Finset.disjoint_left.mpr fun z hzu hzw ↦ by
    simp only [Finset.mem_insert, hmem_ch] at hzu hzw
    rcases hzu with rfl | ⟨hadju, hdu⟩ <;> rcases hzw with rfl | ⟨hadjw, hdw⟩ <;>
      [exact huw rfl; omega; omega;
       exact huw ((hpar_of_adj hadju hdu).trans (hpar_of_adj hadjw hdw).symm)]
  have hmod3_noedge {u w : V} (huw : u ≠ w) (hmod : dep u % 3 = dep w % 3) :
      ∀ x ∈ insert u (ch u), ∀ y ∈ insert w (ch w), ¬ T.Adj x y := fun x hx y hy hxy ↦ by
    simp only [Finset.mem_insert, hmem_ch] at hx hy; have hdxy := hdep_adj hxy
    rcases hx with rfl | ⟨hadju, hdu⟩ <;> rcases hy with rfl | ⟨hadjw, hdw⟩
    · omega
    · rcases hdxy with h1 | h2 <;>
        [omega; exact huw ((hpar_of_adj hxy h2).trans (hpar_of_adj hadjw hdw).symm)]
    · rcases hdxy with h1 | h2 <;>
        [exact huw ((hpar_of_adj hadju hdu).trans (hpar_of_adj hxy.symm h1).symm); omega]
    · omega
  set B := bipartiteExcess T; have hB_nn : 0 ≤ B := bipartiteExcess_nonneg T
  have hr_not_U₀ : r ∉ U₀ := (by simp [U₀, W])
  have hU₀_bounds : 4 * (e₀ : ℝ) ≤ (1 + B) ^ 2 ∧ (B < 1 → e₀ = 0) := by
    let S0 := insert r U₀; have hm (z) (hz : z ∈ S0) : dep z % 3 = 0 := by
      rcases Finset.mem_insert.mp hz with rfl | hz' <;>
        [simp [hdep_r]; exact (Finset.mem_filter.mp hz').2]
    obtain ⟨h4, _, hlt⟩ := finset_stars_bound T S0 (Finset.mem_insert_self r U₀) ch
      (fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu' <;> [exact le_rfl;
          (rw [hk_r]; exact (hk_le (Finset.mem_erase.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp hu').1).1).1).trans (Nat.sub_le Δ 1))])
      (fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          [(rw [hk_r]; exact hΔ_pos); exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu').1).2])
      (fun u _ ↦ hch_not_mem u) (fun _ _ _ hx ↦ (hmem_ch.mp hx).1)
      (fun _ hu _ hw hne ↦ hmod3_disj hne ((hm _ hu).trans (hm _ hw).symm))
      (fun _ hu _ hw hne ↦ hmod3_noedge hne ((hm _ hu).trans (hm _ hw).symm))
      (fun u _ ↦ hch_no_leaf u)
    rw [Finset.erase_insert hr_not_U₀] at h4 hlt; rw [← Nat.cast_sum] at h4; exact ⟨h4, hlt⟩
  have hstar_ge2 {w : V} (hw_dep : 2 ≤ dep w) (hw_pos : 1 ≤ (ch w).card) :
      4 * ((ch w).card : ℝ) ≤ (1 + B) ^ 2 ∧ 1 ≤ B := by
    have hwr : w ≠ r := (by rw [Ne, ← hdep_eq_zero]; omega); let A := (ch r).erase (par w)
    have hkw_le : (ch w).card ≤ A.card := (hk_le hwr).trans (by
      dsimp only [A]; by_cases hp : par w ∈ ch r <;>
        [rw [Finset.card_erase_of_mem hp, hk_r]; (rw [Finset.erase_eq_of_notMem hp, hk_r]; omega)])
    have hle_r {x : V} (hx : x ∈ insert r A) : dep x ≤ 1 := by
      rcases Finset.mem_insert.mp hx with rfl | hx' <;> [simp [hdep_r];
        (have := (hmem_ch.mp (Finset.mem_of_mem_erase hx')).2; omega)]
    have hge_w {y : V} (hy : y ∈ insert w (ch w)) : 2 ≤ dep y := by
      rcases Finset.mem_insert.mp hy with rfl | hy' <;>
        [exact hw_dep; (have := (hmem_ch.mp hy').2; omega)]
    have hdisj_rw : Disjoint (insert r A) (insert w (ch w)) :=
      Finset.disjoint_left.mpr fun _ hzr hzw ↦ by have := hle_r hzr; have := hge_w hzw; omega
    have hno_rw : ∀ x ∈ insert r A, ∀ y ∈ insert w (ch w), ¬ T.Adj x y := fun x hxr y hyw hxy ↦ by
      rcases Finset.mem_insert.mp hyw with hy_eq | hyw'
      · rw [hy_eq] at hxy; rcases Finset.mem_insert.mp hxr with rfl | hxr'
        · have : dep w = 1 := dist_eq_one_iff_adj.mpr hxy; omega
        · obtain ⟨hne_pw, hx_chr⟩ := Finset.mem_erase.mp hxr'
          have hdx : dep x = 1 := by have := (hmem_ch.mp hx_chr).2; omega
          rcases hdep_adj hxy with h1 | h2 <;> [omega; exact hne_pw (hpar_of_adj hxy h2)]
      · have := hle_r hxr; have := (hmem_ch.mp hyw').2; have := hdep_adj hxy; omega
    let leaves2 : Fin 2 → Finset V := ![A, ch w]
    obtain ⟨_, h4, h1⟩ := bipartiteExcess_ge_of_disjoint_stars T ![r, w] leaves2
      (fun i ↦ by fin_cases i <;> dsimp [leaves2] <;> omega)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [leaves2] <;>
          [exact le_rfl; exact hkw_le; exact absurd hij (by decide); exact le_rfl])
      (fun i ↦ by
        fin_cases i <;> dsimp [leaves2] <;>
          [exact fun h ↦ hch_not_mem r (Finset.mem_of_mem_erase h); exact hch_not_mem w])
      (fun i x hx ↦ by
        fin_cases i <;> dsimp [leaves2] at hx ⊢ <;>
          [exact (hmem_ch.mp (Finset.mem_of_mem_erase hx)).1; exact (hmem_ch.mp hx).1])
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          [exact absurd rfl hij; exact hdisj_rw; exact hdisj_rw.symm; exact absurd rfl hij])
      (fun i j hij x hx y hy ↦ by
        fin_cases i <;> fin_cases j <;> [exact absurd rfl hij; exact hno_rw x hx y hy;
          exact fun h ↦ hno_rw y hy x hx h.symm; exact absurd rfl hij])
      (fun i x hx y hy ↦ by
        fin_cases i <;> dsimp [leaves2] at hx hy <;>
          [exact hch_no_leaf r x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy);
           exact hch_no_leaf w x hx y hy])
    rw [Fin.sum_univ_two] at h4; simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      zero_add, leaves2, Matrix.cons_val_one, Matrix.cons_val_zero] at h4
    exact ⟨h4, by simpa using h1⟩
  have hclass_split (U : Finset V) (hUW : U ⊆ W)
      (hmod : ∀ u ∈ U, ∀ w ∈ U, dep u % 3 = dep w % 3) :
      let m := U.sup fun u ↦ (ch u).card; let s := ∑ u ∈ U, (ch u).card
      m ≤ s ∧ 4 * ((s - m : ℕ) : ℝ) ≤ (1 + B) ^ 2 ∧ (B < 1 → s - m = 0) ∧
        (U.Nonempty → ((U.card - 1 : ℕ) : ℝ) ≤ B ∧ ∃ u ∈ U, (ch u).card = m) := by
    intro m s; by_cases hne : U.Nonempty
    · obtain ⟨u₀, hu₀, hku₀⟩ := Finset.exists_mem_eq_sup U hne (fun w ↦ (ch w).card)
      have hm_eq : (ch u₀).card = m := hku₀.symm; have hm_le_s : m ≤ s := hm_eq ▸
        Finset.single_le_sum (f := fun w ↦ (ch w).card) (fun _ _ ↦ Nat.zero_le _) hu₀
      obtain ⟨h4, hcard, hlt⟩ := finset_stars_bound T U hu₀ ch
        (fun u hu ↦ hm_eq ▸ Finset.le_sup (f := fun w ↦ (ch w).card) hu)
        (fun u hu ↦ (Finset.mem_filter.mp (hUW hu)).2)
        (fun u _ ↦ hch_not_mem u) (fun _ _ _ hx ↦ (hmem_ch.mp hx).1)
        (fun _ hu _ hw hne' ↦ hmod3_disj hne' (hmod _ hu _ hw))
        (fun _ hu _ hw hne' ↦ hmod3_noedge hne' (hmod _ hu _ hw)) (fun u _ ↦ hch_no_leaf u)
      have herase : ∑ u ∈ U.erase u₀, (ch u).card = s - m := by
        have hadd := Finset.add_sum_erase U (fun u ↦ (ch u).card) hu₀
        rw [hm_eq] at hadd; dsimp [s]; omega
      rw [← Nat.cast_sum, herase] at h4; rw [herase] at hlt
      exact ⟨hm_le_s, h4, hlt, fun _ ↦ ⟨hcard, u₀, hu₀, hm_eq⟩⟩
    · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hm0 : m = 0 := (by simp [m, hU0]); have hs0 : s = 0 := (by simp [s, hU0])
      exact ⟨by omega, by rw [hs0, hm0, Nat.sub_zero, Nat.cast_zero, mul_zero]; positivity,
        fun _ ↦ by omega, fun h ↦ absurd h hne⟩
  let d₁ : ℕ := U₁.sup fun u ↦ (ch u).card; let e₁' : ℕ := e₁ - d₁
  obtain ⟨hd₁_le_e₁, h4e₁', he₁'_lt1, hU₁_ne_info⟩ := hclass_split U₁ (Finset.filter_subset _ W)
    (fun _ hu _ hw ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hw).2.symm)
  change d₁ ≤ e₁ at hd₁_le_e₁; change 4 * (e₁' : ℝ) ≤ _ at h4e₁'; change _ → e₁' = 0 at he₁'_lt1
  have hU₁_bounds : (c₀ : ℝ) ≤ B + 1 ∧ 4 * (d₁ : ℝ) + 1 ≤ (2 + B) ^ 2 ∧
      (U₁.Nonempty → Real.sqrt 5 - 2 ≤ B) := by
    by_cases hne : U₁.Nonempty
    · obtain ⟨hcard, u₁, hu₁, hd₁_u⟩ := hU₁_ne_info hne
      change (ch u₁).card = d₁ at hd₁_u; have hu₁_W := (Finset.mem_filter.mp hu₁).1
      have hu₁_ne : u₁ ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hu₁_W).1).1
      have hd₁_pos : 1 ≤ d₁ := hd₁_u ▸ (Finset.mem_filter.mp hu₁_W).2
      have hc₀_bound : (c₀ : ℝ) ≤ B + 1 := by
        have := Finset.card_pos.mpr hne
        linarith [show (c₀ : ℝ) ≤ ((U₁.card - 1 : ℕ) : ℝ) + 1 by
          exact_mod_cast (show c₀ ≤ U₁.card - 1 + 1 by omega)]
      have hmod_u : dep u₁ % 3 = 1 := (Finset.mem_filter.mp hu₁).2
      by_cases hdep4 : 4 ≤ dep u₁
      · obtain ⟨h4d, h1B⟩ := hstar_ge2 (by omega : 2 ≤ dep u₁) (hd₁_u ▸ hd₁_pos)
        rw [hd₁_u] at h4d; have hsq5 : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
        exact ⟨hc₀_bound, by linarith [show (2 + B) ^ 2 = (1 + B) ^ 2 + 2 * B + 3 by ring],
          fun _ ↦ by linarith⟩
      · have hdep1 : dep u₁ = 1 := by omega
        have hadj_ru : T.Adj r u₁ := dist_eq_one_iff_adj.mp hdep1
        obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq
          (show d₁ ≤ ((ch r).erase u₁).card by
            rw [Finset.card_erase_of_mem (hmem_ch.mpr ⟨hadj_ru, by omega⟩), hk_r, ← hd₁_u]
            exact hk_le hu₁_ne)
        have hA_dep {a : V} (ha : a ∈ A) : T.Adj r a ∧ dep a = 1 ∧ a ≠ u₁ := by
          obtain ⟨hne_u, ha_ch⟩ := Finset.mem_erase.mp (hA_sub ha)
          obtain ⟨hra, hda⟩ := hmem_ch.mp ha_ch; exact ⟨hra, by omega, hne_u⟩
        have hchu_dep {b : V} (hb : b ∈ ch u₁) : T.Adj u₁ b ∧ dep b = 2 ∧ par b = u₁ := by
          obtain ⟨hub, hdb⟩ := hmem_ch.mp hb
          exact ⟨hub, by omega, (hpar_of_adj hub (by omega)).symm⟩
        obtain ⟨hsqrtB, h4B⟩ := bipartiteExcess_ge_of_double_star T hd₁_pos hadj_ru hA_card hd₁_u
          (Finset.disjoint_left.mpr fun z hzu hzA ↦ by
            obtain ⟨_, hda, hne_u⟩ := hA_dep hzA
            rcases Finset.mem_insert.mp hzu with rfl | hzu' <;>
              [omega; exact hne_u (Finset.mem_singleton.mp hzu')])
          (Finset.disjoint_left.mpr fun z hzu hzb ↦ by
            obtain ⟨_, hdb, _⟩ := hchu_dep hzb
            rcases Finset.mem_insert.mp hzu with rfl | hzu' <;>
              [omega; (rw [Finset.mem_singleton.mp hzu'] at hdb; omega)])
          (Finset.disjoint_left.mpr fun _ hzA hzb ↦ by
            have := (hA_dep hzA).2.1; have := (hchu_dep hzb).2.1; omega)
          (fun _ ha ↦ (hA_dep ha).1) (fun _ hb ↦ (hchu_dep hb).1)
          (fun _ ha₁ _ ha₂ h ↦ hdep_ne_adj h ((hA_dep ha₁).2.1.trans (hA_dep ha₂).2.1.symm))
          (fun _ hb₁ _ hb₂ h ↦ hdep_ne_adj h ((hchu_dep hb₁).2.1.trans (hchu_dep hb₂).2.1.symm))
          (fun _ ha _ hb hab ↦ by
            obtain ⟨_, hda, hne_u⟩ := hA_dep ha; obtain ⟨_, hdb, hpar_b⟩ := hchu_dep hb
            exact hne_u ((hpar_of_adj hab (by omega)).trans hpar_b))
          (fun b hb hrb ↦ by
            have : dep b = 1 := dist_eq_one_iff_adj.mpr hrb; have := (hchu_dep hb).2.1; omega)
          (fun _ ha hua ↦ hdep_ne_adj hua (hdep1.trans (hA_dep ha).2.1.symm))
        have hsqrt5 : Real.sqrt 5 ≤ Real.sqrt (4 * (d₁ : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ d₁ from Nat.one_le_cast.mpr hd₁_pos])
        exact ⟨hc₀_bound, h4B, fun _ ↦ by linarith⟩
    · have hU₁_empty : U₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hd₁0 : d₁ = 0 := (by simp [d₁, hU₁_empty])
      have hc₀0 : c₀ = 0 := by have := hc₀_le_U₁; rw [hU₁_empty, Finset.card_empty] at this; omega
      have hsq2 : (2 : ℝ) ^ 2 ≤ (2 + B) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      exact ⟨by rw [hc₀0]; push_cast; linarith, by rw [hd₁0]; push_cast; linarith [hsq2],
        fun h ↦ absurd h hne⟩
  let f₁ : ℕ := U₂.sup fun u ↦ (ch u).card; let e₂' : ℕ := e₂ - f₁
  obtain ⟨hf₁_le_e₂, h4e₂', he₂'_lt1, hU₂_ne_info⟩ := hclass_split U₂ (Finset.filter_subset _ W)
    (fun _ hu _ hw ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hw).2.symm)
  change f₁ ≤ e₂ at hf₁_le_e₂; change 4 * (e₂' : ℝ) ≤ _ at h4e₂'; change _ → e₂' = 0 at he₂'_lt1
  have hf₁_bounds : 4 * (f₁ : ℝ) ≤ (1 + B) ^ 2 ∧ (B < 1 → f₁ = 0) := by
    by_cases hne : U₂.Nonempty
    · obtain ⟨_, v₁, hv₁, hf₁_v⟩ := hU₂_ne_info hne; change (ch v₁).card = f₁ at hf₁_v
      obtain ⟨h4f, h1B⟩ := hstar_ge2 (by have := (Finset.mem_filter.mp hv₁).2; omega)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
      rw [hf₁_v] at h4f; exact ⟨h4f, fun hB1 ↦ absurd h1B (not_le_of_gt hB1)⟩
    · have hf₁0 : f₁ = 0 := by simp [f₁, Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨by rw [hf₁0, Nat.cast_zero, mul_zero]; positivity, fun _ ↦ hf₁0⟩
  obtain ⟨hc₀_B, h4d₁, hU₁_sqrt5⟩ := hU₁_bounds
  refine tree_excess_arith_bound hB_nn
    (by have := Nat.sub_add_cancel hd₁_le_e₁; have := Nat.sub_add_cancel hf₁_le_e₂; omega)
    hU₀_bounds.1 hU₀_bounds.2 h4e₁' hc₀_B he₁'_lt1 h4d₁
    (fun hB_small ↦ by
      have hU₁_empty : U₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
        not_le_of_gt hB_small (hU₁_sqrt5 hne)
      have hc₀0 : c₀ = 0 := by have := hc₀_le_U₁; rw [hU₁_empty, Finset.card_empty] at this; omega
      exact ⟨hc₀0, by simp [d₁, hU₁_empty]⟩)
    h4e₂' he₂'_lt1 hf₁_bounds.1 hf₁_bounds.2 ?_
  rintro ⟨_, hB_lt, hc₀_eq, he₀_eq, _, hd₁_eq, he₂'_eq, hf₁_eq⟩
  have hW_child {w} (hw : w ∈ W) : w ≠ r ∧ ∃ c, T.Adj w c ∧ dep c = dep w + 1 ∧ par c = w := by
    obtain ⟨hwr, hwk⟩ := Finset.mem_filter.mp hw; obtain ⟨c, hc⟩ := Finset.card_pos.mp hwk
    exact ⟨(Finset.mem_erase.mp hwr).1, c, (hmem_ch.mp hc).1, (hmem_ch.mp hc).2,
      (hpar_of_adj (hmem_ch.mp hc).1 (hmem_ch.mp hc).2).symm⟩
  obtain ⟨hU₁_card_B, u_max, hu_max, hku_max⟩ := hU₁_ne_info (Finset.card_pos.mp (by omega))
  change (ch u_max).card = d₁ at hku_max
  have hU₁_card2 : U₁.card ≤ 2 := by
    have : U₁.card - 1 < 2 := (by exact_mod_cast hU₁_card_B.trans_lt (by linarith : B < 2)); omega
  have hU₁_eq_Nr : U₁ = Nr := (Finset.eq_of_subset_of_card_le hNr_sub_U₁ (by omega)).symm
  have hU₁_dep1 {w : V} (hwmod : dep w % 3 = 1) (hwk : 1 ≤ (ch w).card) : dep w = 1 := by
    have hwU₁ : w ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨by rw [Ne, ← hdep_eq_zero]; omega, Finset.mem_univ w⟩, hwk⟩, hwmod⟩
    rw [hU₁_eq_Nr] at hwU₁; have := (hmem_ch.mp (Finset.mem_filter.mp hwU₁).1).2; omega
  have hΔ_ge3 : 3 ≤ Δ := (by have := hk_le (hW_child (Finset.mem_filter.mp hu_max).1).1; omega)
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (show 0 < Lr.card by omega)
  have hℓ_adj_r : T.Adj r ℓ := (hmem_ch.mp (Finset.mem_filter.mp hℓ).1).1
  have hℓ_dep : dep ℓ = 1 := by have := (hmem_ch.mp (Finset.mem_filter.mp hℓ).1).2; omega
  have hℓ_only_r {w : V} (hℓw : T.Adj ℓ w) : w = r := by
    obtain ⟨u, _, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp
      ((hk0 (T.ne_of_adj hℓ_adj_r).symm).mp (Finset.mem_filter.mp hℓ).2)
    exact (hu_uniq w hℓw).trans (hu_uniq r hℓ_adj_r.symm).symm
  obtain ⟨x, hxU₀⟩ : U₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ by
    dsimp [e₀] at he₀_eq; rw [hempty, Finset.sum_empty] at he₀_eq; omega
  obtain ⟨hxr, y, hxy_adj, hy_dep, hy_par⟩ := hW_child (Finset.mem_filter.mp hxU₀).1
  have hx_mod : dep x % 3 = 0 := (Finset.mem_filter.mp hxU₀).2
  have hx_dep3 : 3 ≤ dep x := (by have := (hdep_eq_zero x).not.mpr hxr; omega)
  let q₁ := par x; have hq₁_spec : T.Adj q₁ x ∧ dep q₁ + 1 = dep x := hpar_spec hxr
  have hq₁_U₂ : q₁ ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by rw [Ne, ← hdep_eq_zero]; omega, Finset.mem_univ q₁⟩,
    Finset.card_pos.mpr ⟨x, (hch_iff_par hxr).mpr rfl⟩⟩, by omega⟩
  obtain ⟨q₂, hq₂_U₂, hq₂_ne_q₁⟩ : ∃ q₂ ∈ U₂, q₂ ≠ q₁ := by
    by_contra hall; push Not at hall
    have hle1 : e₂ ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq ↦ Finset.mem_singleton.mpr (hall q hq)) fun _ _ _ ↦ Nat.zero_le _).trans
        (by rw [Finset.sum_singleton]; exact (Finset.le_sup (f := _) hq₁_U₂).trans hf₁_eq.le)
    have := Nat.sub_add_cancel hf₁_le_e₂; omega
  obtain ⟨_, z, hq₂z_adj, hz_dep, hz_par⟩ := hW_child (Finset.mem_filter.mp hq₂_U₂).1
  have hq₂_mod : dep q₂ % 3 = 2 := (Finset.mem_filter.mp hq₂_U₂).2
  have hz_ne_x : z ≠ x := fun hzx ↦ hq₂_ne_q₁ (hz_par.symm.trans (hzx ▸ rfl))
  have hr_disj {a b : V} (ha : 2 ≤ dep a) (hb : 2 ≤ dep b) :
      Disjoint ({r, ℓ} : Finset V) {a, b} := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    have hd1 : dep w ≤ 1 := by rcases hw1 with hw1 | hw1 <;> rw [hw1] <;> omega
    have hd2 : 2 ≤ dep w := (by rcases hw2 with hw2 | hw2 <;> rw [hw2] <;> omega); omega
  have hr_noedge {a b : V} (ha : 2 ≤ dep a) (hb : 2 ≤ dep b) :
      ∀ u ∈ ({r, ℓ} : Finset V), ∀ v ∈ ({a, b} : Finset V), ¬ T.Adj u v := by
    intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have hv2 : 2 ≤ dep v := by rcases hv with hv | hv <;> rw [hv] <;> omega
    rcases hu with hu | hu <;> rw [hu] at huv <;>
      [(have : dep v = 1 := dist_eq_one_iff_adj.mpr huv; omega);
       (have hvr := hℓ_only_r huv; rw [hvr, hdep_r] at hv2; omega)]
  have h2B := two_le_bipartiteExcess_of_three_edges T r ℓ q₂ z x y hℓ_adj_r hq₂z_adj hxy_adj
    (hr_disj (by omega) (by omega)) (hr_disj (by omega) (by omega))
    (Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h2 | h2 <;>
        [skip; skip; exact hz_ne_x h2; skip] <;> (have := congrArg dep h2; omega))
    (hr_noedge (by omega) (by omega)) (hr_noedge (by omega) (by omega))
    (fun u hu v hv huv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv
      · rcases hdep_adj huv with h1 | h2 <;> [omega; exact hq₂_ne_q₁ (hpar_of_adj huv h2)]
      · rcases hdep_adj huv with h1 | h2 <;>
          [(have := hU₁_dep1 (by omega) (Finset.card_pos.mpr ⟨q₂, hmem_ch.mpr ⟨huv.symm, h1⟩⟩)
            omega); omega]
      · have := hdep_adj huv; omega
      · rcases hdep_adj huv with h1 | h2 <;>
          [omega; exact hz_ne_x ((hpar_of_adj huv h2).trans hy_par)])
  linarith

/-- **Unconditional spectral lower bound on the Seidel energy of a tree.** For every finite tree `T`
on at least two vertices, `2 |V| - 6 + √(2 (|V| - maxAdjLeaves T)) ≤ T.seidelEnergy`. -/
theorem seidelEnergy_ge_tree_spectral {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    2 * (Fintype.card V : ℝ) - 6 +
        Real.sqrt (2 * ((Fintype.card V : ℝ) - (maxAdjLeaves T : ℝ))) ≤ T.seidelEnergy := by
  have hse := seidelEnergy_ge_of_isBipartite T hT.isBipartite hn
  have htb := tree_bipartiteExcess_bound T hT hn; have hB_nn := bipartiteExcess_nonneg T
  have hsq : 2 * ((Fintype.card V : ℝ) - (maxAdjLeaves T : ℝ)) ≤
      (2 * (1 + bipartiteExcess T)) ^ 2 := by
    linarith [show (2 * (1 + bipartiteExcess T)) ^ 2 = 4 * (1 + bipartiteExcess T) ^ 2 by ring]
  linarith [(Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))]

end Papers.arxiv_2109_04826
