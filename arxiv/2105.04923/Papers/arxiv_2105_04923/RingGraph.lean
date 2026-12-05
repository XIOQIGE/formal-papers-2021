module

/- Source paper attribution (adapted work):
   Adapted from: Lyle Muller, Ján Mináč, Tung T. Nguyen, "An algebraic approach to the Kuramoto
   model", arXiv:2105.04923 (2021-05-11; Phys. Rev. E 104, L022201, Aug. 2021),
   https://arxiv.org/abs/2105.04923, DOI: 10.1103/PhysRevE.104.L022201. Copyright © 2021
   Lyle Muller, Ján Mináč, Tung T. Nguyen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/;
   https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors or publisher is implied.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Undirected Ring Graph, Complete Graph, and CDT Spectral Solution

This module formalizes the undirected ring graph $\mathfrak{G}_{RG}(N, k)$ on $N$ nodes with
periodic boundary conditions and $k$ neighbors in each direction, its identification with the
cycle graph $C_N$ at $k = 1$ and the complete graph $K_N$ at $k \ge \lfloor N / 2 \rfloor$, its
symmetric circulant adjacency matrix, and the exact Circulant Diagonalization Theorem (CDT)
eigenspectrum and matrix exponential propagator.

## Main declarations

1. **Undirected ring graph**:
   - `Papers.arxiv_2105_04923.ringGraph`:
     `SimpleGraph.circulantGraph {d : Fin N | 1 ≤ d.val ∧ d.val ≤ k}`.
   - `Papers.arxiv_2105_04923.ringGraph_def`,
     `Papers.arxiv_2105_04923.instDecidableRelAdjRingGraph`,
     `Papers.arxiv_2105_04923.ringGraph_adj_iff`,
     `Papers.arxiv_2105_04923.ringGraph_adj_iff_or`.
   - `Papers.arxiv_2105_04923.ringGraph_zero`,
     `Papers.arxiv_2105_04923.ringGraph_one_eq_cycleGraph`,
     `Papers.arxiv_2105_04923.ringGraph_eq_top_of_half_le`,
     `Papers.arxiv_2105_04923.ringGraph_half`,
     `Papers.arxiv_2105_04923.ringGraph_three_one`,
     `Papers.arxiv_2105_04923.ringGraph_twoHundred_hundred`.
2. **Circulant adjacency matrix and regularity**:
   - `Papers.arxiv_2105_04923.ringGraphRow`, `Papers.arxiv_2105_04923.ringGraphRow_def`,
     `Papers.arxiv_2105_04923.ringGraphRow_zero`,
     `Papers.arxiv_2105_04923.ringGraphRow_neg`,
     `Papers.arxiv_2105_04923.ringGraphRow_of_half_le`.
   - `Papers.arxiv_2105_04923.ringGraph_adjMatrix_eq_rowCirculant`,
     `Papers.arxiv_2105_04923.ringGraph_adjMatrix_complex_eq_rowCirculant`,
     `Papers.arxiv_2105_04923.ringGraph_adjMatrix_eq_circulant`,
     `Papers.arxiv_2105_04923.ringGraph_adjMatrix_complex_eq_circulant`.
   - `Papers.arxiv_2105_04923.isRegularOfDegree_ringGraph`.
3. **Exact CDT spectrum and matrix exponential**:
   - `Papers.arxiv_2105_04923.ringGraphEigenvalue`,
     `Papers.arxiv_2105_04923.ringGraphEigenvalue_def`,
     `Papers.arxiv_2105_04923.dftCirculantEigenvalue_ringGraphRow`,
     `Papers.arxiv_2105_04923.ringGraphEigenvalue_eq_two_mul_sum_cos`,
     `Papers.arxiv_2105_04923.ringGraphEigenvalue_zero_of_lt`,
     `Papers.arxiv_2105_04923.ringGraphEigenvalue_of_half_le`.
   - `Papers.arxiv_2105_04923.ringGraph_adjMatrix_eq_dftMatrix_mul_diagonal`,
     `Papers.arxiv_2105_04923.exp_smul_ringGraph_adjMatrix`,
     `Papers.arxiv_2105_04923.exp_smul_ringGraph_adjMatrix_mulVec`,
     `Papers.arxiv_2105_04923.exp_smul_ringGraph_adjMatrix_apply`.
4. **Closed-form complete-graph propagator and `K_3` witness**:
   - `Papers.arxiv_2105_04923.exp_smul_completeGraph_adjMatrix_mulVec`,
     `Papers.arxiv_2105_04923.exp_smul_ringGraph_adjMatrix_mulVec_of_half_le`,
     `Papers.arxiv_2105_04923.ringGraph_three_one_witness`.

## Source correspondence

- `ko1.tex` (arXiv:2105.04923):
  - Ring graph $\mathfrak{G}_{RG}$ and $k = \lfloor N/2 \rfloor$ identification with $K_N$:
    `Papers.arxiv_2105_04923.ringGraph`,
    `Papers.arxiv_2105_04923.ringGraph_eq_top_of_half_le`,
    `Papers.arxiv_2105_04923.ringGraph_three_one`,
    `Papers.arxiv_2105_04923.ringGraph_twoHundred_hundred`.
  - Circulant adjacency matrix and CDT eigenspectrum (`` and the DFT/eigenvalue
    relations): `Papers.arxiv_2105_04923.ringGraph_adjMatrix_eq_rowCirculant`,
    `Papers.arxiv_2105_04923.ringGraphEigenvalue`,
    `Papers.arxiv_2105_04923.ringGraph_adjMatrix_eq_dftMatrix_mul_diagonal`,
    `Papers.arxiv_2105_04923.exp_smul_ringGraph_adjMatrix`,
    `Papers.arxiv_2105_04923.exp_smul_ringGraph_adjMatrix_mulVec`,
    `Papers.arxiv_2105_04923.exp_smul_ringGraph_adjMatrix_apply`.
  - $N = 3, k = 1$ ($K_3$) analytical solution:
    `Papers.arxiv_2105_04923.exp_smul_completeGraph_adjMatrix_mulVec`,
    `Papers.arxiv_2105_04923.ringGraph_three_one_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_04923

open scoped BigOperators Matrix

/-! ### Undirected ring graph -/

section RingGraph

/-- The undirected ring graph $\mathfrak{G}_{RG}(N, k)$ on `Fin N`, connecting distinct vertices
whose cyclic distance $\min((u - v)\bmod N, (v - u)\bmod N)$ lies between `1` and `k`. -/
def ringGraph (N k : ℕ) [NeZero N] : SimpleGraph (Fin N) :=
  SimpleGraph.circulantGraph {d : Fin N | 1 ≤ d.val ∧ d.val ≤ k}

/-- Definitional unfolding of `ringGraph`. -/
theorem ringGraph_def (N k : ℕ) [NeZero N] :
    ringGraph N k = SimpleGraph.circulantGraph {d : Fin N | 1 ≤ d.val ∧ d.val ≤ k} := rfl

/-- Decidable adjacency relation on `ringGraph N k`. -/
instance instDecidableRelAdjRingGraph (N k : ℕ) [NeZero N] :
    DecidableRel (ringGraph N k).Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.circulantGraph {d : Fin N | 1 ≤ d.val ∧ d.val ≤ k}).Adj)

/-- Adjacency in `ringGraph N k` expressed via directional cyclic jumps. -/
theorem ringGraph_adj_iff_or {N k : ℕ} [NeZero N] (u v : Fin N) :
    (ringGraph N k).Adj u v ↔
      (1 ≤ (u - v).val ∧ (u - v).val ≤ k) ∨ (1 ≤ (v - u).val ∧ (v - u).val ≤ k) := by
  rw [ringGraph_def, SimpleGraph.circulantGraph_adj]
  constructor
  · exact fun ⟨_, h⟩ ↦ h
  · intro h
    refine ⟨?_, h⟩
    intro huv
    subst huv
    simp at h

/-- Adjacency in `ringGraph N k` expressed via the cyclic metric `min (u - v).val (v - u).val`. -/
@[simp, grind =]
theorem ringGraph_adj_iff {N k : ℕ} [NeZero N] (u v : Fin N) :
    (ringGraph N k).Adj u v ↔ u ≠ v ∧ min (u - v).val (v - u).val ≤ k := by
  rw [ringGraph_adj_iff_or, min_le_iff]
  constructor
  · intro h
    have hne : u ≠ v := by
      intro huv
      subst huv
      simp at h
    refine ⟨hne, ?_⟩
    rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro ⟨hne, h | h⟩
    · have hpos : 1 ≤ (u - v).val := Nat.pos_of_ne_zero fun h0 ↦
        hne (sub_eq_zero.mp (Fin.ext (by simpa using h0)))
      exact Or.inl ⟨hpos, h⟩
    · have hpos : 1 ≤ (v - u).val := Nat.pos_of_ne_zero fun h0 ↦
        hne (sub_eq_zero.mp (Fin.ext (by simpa using h0))).symm
      exact Or.inr ⟨hpos, h⟩

/-- The ring graph with `k = 0` has no edges. -/
@[simp, grind =]
theorem ringGraph_zero (N : ℕ) [NeZero N] : ringGraph N 0 = ⊥ := by
  ext u v
  simp only [ringGraph_adj_iff_or, SimpleGraph.bot_adj, iff_false]
  omega

/-- The `k = 1` ring graph on `N` vertices coincides with `SimpleGraph.cycleGraph N`. -/
theorem ringGraph_one_eq_cycleGraph (N : ℕ) [NeZero N] :
    ringGraph N 1 = SimpleGraph.cycleGraph N := by
  ext u v
  rw [ringGraph_adj_iff_or, SimpleGraph.cycleGraph_adj']
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (h | h)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

private lemma fin_neg_val_eq_sub {N : ℕ} {d : Fin N} (hd : d.val ≠ 0) :
    (-d : Fin N).val = N - d.val := by
  have hpos : 0 < d.val := Nat.pos_of_ne_zero hd
  rw [Fin.val_neg' d, Nat.mod_eq_of_lt (by omega)]

/-- When `N / 2 ≤ k`, every pair of distinct vertices in `Fin N` is adjacent in `ringGraph N k`,
so `ringGraph N k = ⊤`. -/
theorem ringGraph_eq_top_of_half_le {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k) :
    ringGraph N k = ⊤ := by
  ext u v
  rw [ringGraph_adj_iff, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro huv
  have hne : (u - v).val ≠ 0 := fun h0 ↦ huv (sub_eq_zero.mp (Fin.ext (by simpa using h0)))
  have hvu : (v - u).val = N - (u - v).val := by
    rw [← neg_sub u v]
    exact fin_neg_val_eq_sub hne
  have hlt : (u - v).val < N := (u - v).isLt
  have hmin : min (u - v).val (v - u).val ≤ N / 2 := by
    rw [hvu, min_le_iff]
    omega
  exact hmin.trans hk

/-- For `k = N / 2`, `ringGraph N (N / 2)` is the complete graph `⊤`. -/
@[simp]
theorem ringGraph_half (N : ℕ) [NeZero N] : ringGraph N (N / 2) = ⊤ :=
  ringGraph_eq_top_of_half_le le_rfl

/-- Concrete witness: the ring graph with `N = 3, k = 1` is the complete graph `K_3`. -/
theorem ringGraph_three_one : ringGraph 3 1 = ⊤ :=
  ringGraph_eq_top_of_half_le (by omega)

/-- Concrete witness: the ring graph with `N = 200, k = 100` is the complete graph `K_200`. -/
theorem ringGraph_twoHundred_hundred : ringGraph 200 100 = ⊤ :=
  ringGraph_eq_top_of_half_le (by omega)

end RingGraph

/-! ### Circulant adjacency matrix and regularity -/

section CirculantAdjacency

/-- First row of the circulant adjacency matrix of `ringGraph N k`. -/
def ringGraphRow (N k : ℕ) : Fin N → ℝ :=
  fun j ↦ if (1 ≤ j.val ∧ j.val ≤ k) ∨ (1 ≤ j.val ∧ N - j.val ≤ k) then 1 else 0

/-- Definitional unfolding of `ringGraphRow`. -/
theorem ringGraphRow_def (N k : ℕ) :
    ringGraphRow N k =
      fun j ↦ if (1 ≤ j.val ∧ j.val ≤ k) ∨ (1 ≤ j.val ∧ N - j.val ≤ k) then 1 else 0 :=
  rfl

/-- The diagonal entry `j = 0` of `ringGraphRow N k` vanishes. -/
@[simp, grind =]
theorem ringGraphRow_zero (N k : ℕ) [NeZero N] : ringGraphRow N k 0 = 0 := by
  simp [ringGraphRow_def]

/-- `ringGraphRow N k` is even under cyclic negation `j ↦ -j`. -/
@[simp, grind =]
theorem ringGraphRow_neg (N k : ℕ) (j : Fin N) :
    ringGraphRow N k (-j) = ringGraphRow N k j := by
  rw [ringGraphRow_def]
  dsimp only
  by_cases hj : j.val = 0
  · have hneg0 : (-j : Fin N).val = 0 := by
      have hlt : 0 < N := j.pos
      rw [Fin.val_neg' j, hj, Nat.sub_zero, Nat.mod_self]
    simp [hj, hneg0]
  · have hpos : 1 ≤ j.val := Nat.pos_of_ne_zero hj
    have hlt : j.val < N := j.isLt
    have hneg : (-j).val = N - j.val := fin_neg_val_eq_sub hj
    have hcond :
        ((1 ≤ (-j).val ∧ (-j).val ≤ k) ∨ (1 ≤ (-j).val ∧ N - (-j).val ≤ k)) ↔
          ((1 ≤ j.val ∧ j.val ≤ k) ∨ (1 ≤ j.val ∧ N - j.val ≤ k)) := by
      rw [hneg]
      omega
    simp only [hcond]

/-- When `N / 2 ≤ k`, `ringGraphRow N k` is `0` at `0` and `1` elsewhere. -/
theorem ringGraphRow_of_half_le {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k) (j : Fin N) :
    ringGraphRow N k j = if j = 0 then 0 else 1 := by
  rw [ringGraphRow_def]
  dsimp only
  by_cases hj : j = 0
  · subst hj
    simp
  · have hpos : 1 ≤ j.val := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext (by simpa using h0))
    have hlt : j.val < N := j.isLt
    have hcond : (1 ≤ j.val ∧ j.val ≤ k) ∨ (1 ≤ j.val ∧ N - j.val ≤ k) := by omega
    split_ifs
    rfl

private lemma ringGraph_adj_iff_row_cond {N k : ℕ} [NeZero N] (i j : Fin N) :
    (ringGraph N k).Adj i j ↔
      (1 ≤ (j - i).val ∧ (j - i).val ≤ k) ∨ (1 ≤ (j - i).val ∧ N - (j - i).val ≤ k) := by
  rw [ringGraph_adj_iff_or]
  by_cases hij : (j - i).val = 0
  · have hij0 : j - i = 0 := Fin.ext (by simpa using hij)
    have hji : i - j = 0 := by rw [← neg_sub j i, hij0, neg_zero]
    simp [hij0, hji]
  · have hpos : 1 ≤ (j - i).val := Nat.pos_of_ne_zero hij
    have hlt : (j - i).val < N := (j - i).isLt
    have hsub : (i - j).val = N - (j - i).val := by
      rw [← neg_sub j i]
      exact fin_neg_val_eq_sub hij
    rw [hsub]
    omega

/-- The real adjacency matrix of `ringGraph N k` is the row-circulant matrix generated by
`ringGraphRow N k`. -/
theorem ringGraph_adjMatrix_eq_rowCirculant (N k : ℕ) [NeZero N] :
    (ringGraph N k).adjMatrix ℝ = Matrix.rowCirculant (ringGraphRow N k) := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, Matrix.rowCirculant_apply, ringGraphRow_def,
    ringGraph_adj_iff_row_cond i j]

/-- The complex adjacency matrix of `ringGraph N k` is the row-circulant matrix generated by
`Complex.ofReal ∘ ringGraphRow N k`. -/
theorem ringGraph_adjMatrix_complex_eq_rowCirculant (N k : ℕ) [NeZero N] :
    (ringGraph N k).adjMatrix ℂ = Matrix.rowCirculant (Complex.ofReal ∘ ringGraphRow N k) := by
  have hmap : ((ringGraph N k).adjMatrix ℝ).map Complex.ofReal = (ringGraph N k).adjMatrix ℂ := by
    ext i j
    simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [← hmap, ringGraph_adjMatrix_eq_rowCirculant, Matrix.map_rowCirculant]
  rfl

/-- The real adjacency matrix of `ringGraph N k` is the column-circulant matrix generated by
`ringGraphRow N k`. -/
theorem ringGraph_adjMatrix_eq_circulant (N k : ℕ) [NeZero N] :
    (ringGraph N k).adjMatrix ℝ = Matrix.circulant (ringGraphRow N k) := by
  rw [ringGraph_adjMatrix_eq_rowCirculant, Matrix.rowCirculant_eq_circulant_neg]
  congr 1
  ext j
  exact ringGraphRow_neg N k j

/-- The complex adjacency matrix of `ringGraph N k` is the column-circulant matrix generated by
`Complex.ofReal ∘ ringGraphRow N k`. -/
theorem ringGraph_adjMatrix_complex_eq_circulant (N k : ℕ) [NeZero N] :
    (ringGraph N k).adjMatrix ℂ = Matrix.circulant (Complex.ofReal ∘ ringGraphRow N k) := by
  rw [ringGraph_adjMatrix_complex_eq_rowCirculant, Matrix.rowCirculant_eq_circulant_neg]
  congr 1
  ext j
  simp [ringGraphRow_neg N k j]

private lemma ringGraphRow_sum_filter_finset {N k : ℕ} (hk : 2 * k < N) :
    let posFin : ℕ → Fin N := fun m ↦ ⟨m % N, Nat.mod_lt m (by omega)⟩
    let S₁ : Finset (Fin N) := (Finset.Icc 1 k).image posFin
    let S₂ : Finset (Fin N) := (Finset.Icc 1 k).image (fun m ↦ -posFin m)
    Disjoint S₁ S₂ ∧
      S₁.card = k ∧
      S₂.card = k ∧
      (∀ d : Fin N, d ∈ S₁ ∪ S₂ ↔
        (1 ≤ d.val ∧ d.val ≤ k) ∨ (1 ≤ d.val ∧ N - d.val ≤ k)) := by
  intro posFin S₁ S₂
  have hNpos : 0 < N := by omega
  have hpos_inj : Set.InjOn posFin (Finset.Icc 1 k : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have ha_lt : a < N := by omega
    have hb_lt : b < N := by omega
    have hval := congrArg Fin.val hab
    simpa [posFin, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] using hval
  have hneg_inj : Set.InjOn (fun m ↦ -posFin m) (Finset.Icc 1 k : Set ℕ) := by
    intro a ha b hb hab
    exact hpos_inj ha hb (neg_inj.mp hab)
  have hS₁_card : S₁.card = k := by
    rw [Finset.card_image_of_injOn hpos_inj, Nat.card_Icc]
    omega
  have hS₂_card : S₂.card = k := by
    rw [Finset.card_image_of_injOn hneg_inj, Nat.card_Icc]
    omega
  have hpos_val : ∀ m ∈ Finset.Icc 1 k, (posFin m).val = m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact Nat.mod_eq_of_lt (by omega)
  have hneg_val : ∀ m ∈ Finset.Icc 1 k, (-posFin m).val = N - m := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hne : (posFin m).val ≠ 0 := by
      rw [hpos_val m hm]
      omega
    rw [fin_neg_val_eq_sub hne, hpos_val m hm]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [Finset.mem_image] at hd₁ hd₂
    rcases hd₁ with ⟨a, ha, rfl⟩
    rcases hd₂ with ⟨b, hb, hab⟩
    have hval := congrArg Fin.val hab
    rw [hpos_val a ha, hneg_val b hb] at hval
    rw [Finset.mem_Icc] at ha hb
    omega
  refine ⟨hdisj, hS₁_card, hS₂_card, fun d ↦ ?_⟩
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · rw [Finset.mem_Icc] at hm
      exact Or.inl ⟨by rw [hpos_val m (Finset.mem_Icc.mpr hm)]; exact hm.1,
        by rw [hpos_val m (Finset.mem_Icc.mpr hm)]; exact hm.2⟩
    · have hmv := hneg_val m hm
      rw [Finset.mem_Icc] at hm
      exact Or.inr ⟨by rw [hmv]; omega, by rw [hmv]; omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨d.val, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
      apply Fin.ext
      exact hpos_val d.val (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    · refine Or.inr ⟨N - d.val, Finset.mem_Icc.mpr ⟨by omega, h2⟩, ?_⟩
      apply Fin.ext
      rw [hneg_val (N - d.val) (Finset.mem_Icc.mpr ⟨by omega, h2⟩)]
      omega

/-- When `2 * k < N`, the ring graph `ringGraph N k` is `(2 * k)`-regular. -/
theorem isRegularOfDegree_ringGraph {N k : ℕ} [NeZero N] (hk : 2 * k < N) :
    (ringGraph N k).IsRegularOfDegree (2 * k) := by
  intro v
  obtain ⟨hdisj, hS₁_card, hS₂_card, hmem⟩ := ringGraphRow_sum_filter_finset (N := N) (k := k) hk
  set posFin : ℕ → Fin N := fun m ↦ ⟨m % N, Nat.mod_lt m (by omega)⟩
  set S₁ : Finset (Fin N) := (Finset.Icc 1 k).image posFin
  set S₂ : Finset (Fin N) := (Finset.Icc 1 k).image (fun m ↦ -posFin m)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : ((ringGraph N k).neighborFinset v).card = (S₁ ∪ S₂).card := by
    refine Finset.card_bij (fun w _ ↦ w - v) (fun w hw ↦ ?_) (fun a _ b _ hab ↦ ?_)
      (fun d hd ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset, ringGraph_adj_iff_row_cond] at hw
      exact (hmem (w - v)).mpr hw
    · exact sub_left_inj.mp hab
    · refine ⟨d + v, ?_, add_sub_cancel_right d v⟩
      rw [SimpleGraph.mem_neighborFinset, ringGraph_adj_iff_row_cond, add_sub_cancel_right]
      exact (hmem d).mp hd
  rw [heq, Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card, two_mul]

end CirculantAdjacency

/-! ### Exact CDT spectrum and matrix exponential -/

section RingSpectrum

/-- The `r`-th real cosine eigenvalue of `ringGraph N k` given by the Circulant Diagonalization
Theorem. -/
noncomputable def ringGraphEigenvalue (N k : ℕ) (r : Fin N) : ℝ :=
  ∑ j : Fin N, ringGraphRow N k j * Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ))

/-- Definitional unfolding of `ringGraphEigenvalue`. -/
theorem ringGraphEigenvalue_def (N k : ℕ) (r : Fin N) :
    ringGraphEigenvalue N k r =
      ∑ j : Fin N, ringGraphRow N k j * Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ)) :=
  rfl

/-- The complex Fourier eigenvalue `Matrix.dftCirculantEigenvalue` of `ringGraphRow N k` equals
the cast of `ringGraphEigenvalue N k r`. -/
theorem dftCirculantEigenvalue_ringGraphRow (N k : ℕ) (r : Fin N) :
    Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ ringGraphRow N k) r =
      (ringGraphEigenvalue N k r : ℂ) := by
  rw [Matrix.dftCirculantEigenvalue_eq_sum_cos_of_symm (ringGraphRow_neg N k),
    ringGraphEigenvalue_def]

private lemma cos_two_pi_mul_sub_nat {N : ℕ} (hN : 0 < N) (r : Fin N) (m : ℕ) (hm : m < N) :
    Real.cos (2 * Real.pi * (r : ℝ) * ((N - m : ℕ) : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ) / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Nat.cast_sub hm.le]
  have harg : 2 * Real.pi * (r : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) =
      -((2 * Real.pi * (r : ℝ) * (m : ℝ) / (N : ℝ)) - ((r : ℕ) : ℝ) * (2 * Real.pi)) := by
    field_simp [hNne]
    ring
  rw [harg, Real.cos_neg, Real.cos_sub_nat_mul_two_pi]

/-- When `2 * k < N`, `ringGraphEigenvalue N k r` reduces to the symmetric cosine sum
`∑ m ∈ Finset.Icc 1 k, 2 * Real.cos (2 * π * r * m / N)`. -/
theorem ringGraphEigenvalue_eq_two_mul_sum_cos {N k : ℕ} (hk : 2 * k < N) (r : Fin N) :
    ringGraphEigenvalue N k r =
      ∑ m ∈ Finset.Icc 1 k, 2 * Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ) / (N : ℝ)) := by
  obtain ⟨hdisj, _, _, hmem⟩ := ringGraphRow_sum_filter_finset (N := N) (k := k) hk
  set posFin : ℕ → Fin N := fun m ↦ ⟨m % N, Nat.mod_lt m (by omega)⟩
  set S₁ : Finset (Fin N) := (Finset.Icc 1 k).image posFin
  set S₂ : Finset (Fin N) := (Finset.Icc 1 k).image (fun m ↦ -posFin m)
  set g : Fin N → ℝ := fun j ↦ Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ))
  have hpos_inj : Set.InjOn posFin (Finset.Icc 1 k : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have hval := congrArg Fin.val hab
    simpa [posFin, Nat.mod_eq_of_lt (by omega : a < N),
      Nat.mod_eq_of_lt (by omega : b < N)] using hval
  have hneg_inj : Set.InjOn (fun m ↦ -posFin m) (Finset.Icc 1 k : Set ℕ) := by
    intro a ha b hb hab
    exact hpos_inj ha hb (neg_inj.mp hab)
  have hpos_val : ∀ m ∈ Finset.Icc 1 k, (posFin m).val = m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact Nat.mod_eq_of_lt (by omega)
  have hneg_val : ∀ m ∈ Finset.Icc 1 k, (-posFin m).val = N - m := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hne : (posFin m).val ≠ 0 := by
      rw [hpos_val m hm]
      omega
    rw [fin_neg_val_eq_sub hne, hpos_val m hm]
  rw [ringGraphEigenvalue_def]
  have hterm : ∀ j : Fin N,
      ringGraphRow N k j * g j = if j ∈ S₁ ∪ S₂ then g j else 0 := by
    intro j
    rw [ringGraphRow_def]
    dsimp only
    by_cases hj : j ∈ S₁ ∪ S₂
    · have hcond := (hmem j).mp hj
      split_ifs
      exact one_mul _
    · have hnot : ¬ ((1 ≤ j.val ∧ j.val ≤ k) ∨ (1 ≤ j.val ∧ N - j.val ≤ k)) :=
        fun h ↦ hj ((hmem j).mpr h)
      split_ifs
      exact zero_mul _
  calc ∑ j : Fin N, ringGraphRow N k j * g j
      = ∑ j : Fin N, if j ∈ S₁ ∪ S₂ then g j else 0 :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ∑ j ∈ S₁ ∪ S₂, g j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    _ = (∑ j ∈ S₁, g j) + (∑ j ∈ S₂, g j) := Finset.sum_union hdisj
    _ = (∑ m ∈ Finset.Icc 1 k, g (posFin m)) +
          (∑ m ∈ Finset.Icc 1 k, g (-posFin m)) := by
        rw [Finset.sum_image (fun a ha b hb hab ↦ hpos_inj ha hb hab),
          Finset.sum_image (fun a ha b hb hab ↦ hneg_inj ha hb hab)]
    _ = ∑ m ∈ Finset.Icc 1 k, (g (posFin m) + g (-posFin m)) :=
        Finset.sum_add_distrib.symm
    _ = ∑ m ∈ Finset.Icc 1 k, 2 * Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmv : ((posFin m : Fin N) : ℝ) = (m : ℝ) := by
          exact_mod_cast hpos_val m hm
        have hnmv : (((-posFin m : Fin N) : Fin N) : ℝ) = ((N - m : ℕ) : ℝ) := by
          exact_mod_cast hneg_val m hm
        have hm_lt : m < N := by
          rw [Finset.mem_Icc] at hm
          omega
        dsimp only [g]
        rw [hmv, hnmv, cos_two_pi_mul_sub_nat (by omega) r m hm_lt, ← two_mul]

/-- When `2 * k < N`, the `r = 0` eigenvalue of `ringGraph N k` equals the degree `2 * k`. -/
theorem ringGraphEigenvalue_zero_of_lt {N k : ℕ} [NeZero N] (hk : 2 * k < N) :
    ringGraphEigenvalue N k 0 = 2 * (k : ℝ) := by
  rw [ringGraphEigenvalue_eq_two_mul_sum_cos hk 0]
  simp [Nat.card_Icc, mul_comm]

/-- When `N / 2 ≤ k`, `ringGraphEigenvalue N k` matches the complete-graph spectrum
`N - 1` at `r = 0` and `-1` for `r ≠ 0`. -/
theorem ringGraphEigenvalue_of_half_le {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k) (r : Fin N) :
    ringGraphEigenvalue N k r = if r = 0 then (N : ℝ) - 1 else -1 := by
  apply Complex.ofReal_injective
  rw [← dftCirculantEigenvalue_ringGraphRow]
  have hvec : Complex.ofReal ∘ ringGraphRow N k =
      fun j : Fin N ↦ if j = 0 then (0 : ℂ) else 1 := by
    ext j
    by_cases hj : j = 0 <;> simp [hj, ringGraphRow_of_half_le hk j]
  rw [hvec, Matrix.dftCirculantEigenvalue_const_one_off_diag]
  split_ifs <;> simp

/-- **Unitary CDT diagonalization of `ringGraph N k`**:
`(ringGraph N k).adjMatrix ℂ =
  Matrix.dftMatrix N * Matrix.diagonal (fun r ↦ (ringGraphEigenvalue N k r : ℂ)) *
    (Matrix.dftMatrix N)ᴴ`. -/
theorem ringGraph_adjMatrix_eq_dftMatrix_mul_diagonal (N k : ℕ) [NeZero N] :
    (ringGraph N k).adjMatrix ℂ =
      Matrix.dftMatrix N * Matrix.diagonal (fun r ↦ (ringGraphEigenvalue N k r : ℂ)) *
        (Matrix.dftMatrix N)ᴴ := by
  rw [ringGraph_adjMatrix_complex_eq_rowCirculant, Matrix.rowCirculant_eq_dftMatrix_mul_diagonal]
  rw [show Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ ringGraphRow N k) =
      fun r ↦ (ringGraphEigenvalue N k r : ℂ) from funext (dftCirculantEigenvalue_ringGraphRow N k)]

/-- **Spectral diagonalization of the matrix exponential on `ringGraph N k`**:
`NormedSpace.exp (z • (ringGraph N k).adjMatrix ℂ)` equals
`dftMatrix N * diagonal (fun r ↦ exp (z * ringGraphEigenvalue N k r)) * (dftMatrix N)ᴴ`. -/
theorem exp_smul_ringGraph_adjMatrix {N k : ℕ} [NeZero N] (z : ℂ) :
    NormedSpace.exp (z • (ringGraph N k).adjMatrix ℂ) =
      Matrix.dftMatrix N *
        Matrix.diagonal (fun r ↦ Complex.exp (z * (ringGraphEigenvalue N k r : ℂ))) *
        (Matrix.dftMatrix N)ᴴ := by
  rw [ringGraph_adjMatrix_complex_eq_rowCirculant, Matrix.exp_smul_rowCirculant]
  simp_rw [dftCirculantEigenvalue_ringGraphRow]

/-- **DFT vector propagator on `ringGraph N k`**:
`NormedSpace.exp (z • (ringGraph N k).adjMatrix ℂ) *ᵥ x₀` acts via DFT, diagonal exponential
multiplication, and inverse DFT. -/
theorem exp_smul_ringGraph_adjMatrix_mulVec {N k : ℕ} [NeZero N] (z : ℂ) (x₀ : Fin N → ℂ) :
    NormedSpace.exp (z • (ringGraph N k).adjMatrix ℂ) *ᵥ x₀ =
      Matrix.dftMatrix N *ᵥ
        (Matrix.diagonal (fun r ↦ Complex.exp (z * (ringGraphEigenvalue N k r : ℂ))) *ᵥ
          ((Matrix.dftMatrix N)ᴴ *ᵥ x₀)) := by
  rw [ringGraph_adjMatrix_complex_eq_rowCirculant, Matrix.exp_smul_rowCirculant_mulVec]
  simp_rw [dftCirculantEigenvalue_ringGraphRow]

/-- **Entrywise inverse-DFT formula on `ringGraph N k`** for the matrix exponential
`NormedSpace.exp (z • (ringGraph N k).adjMatrix ℂ)`. -/
theorem exp_smul_ringGraph_adjMatrix_apply {N k : ℕ} [NeZero N] (z : ℂ) (a b : Fin N) :
    (NormedSpace.exp (z • (ringGraph N k).adjMatrix ℂ)) a b =
      (N : ℂ)⁻¹ * ∑ r : Fin N, Complex.exp (z * (ringGraphEigenvalue N k r : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((b : ℂ) - (a : ℂ)) / (N : ℂ)) := by
  rw [ringGraph_adjMatrix_complex_eq_rowCirculant, Matrix.exp_smul_rowCirculant_apply]
  simp_rw [dftCirculantEigenvalue_ringGraphRow]

end RingSpectrum

/-! ### Closed-form complete-graph propagator and `K_3` witness -/

section CompleteGraphPropagator

private lemma completeGraph_adjMatrix_eq_rowCirculant (N : ℕ) [NeZero N] :
    (⊤ : SimpleGraph (Fin N)).adjMatrix ℂ =
      Matrix.rowCirculant (fun j : Fin N ↦ if j = 0 then (0 : ℂ) else 1) := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, Matrix.rowCirculant_apply, SimpleGraph.top_adj]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    simp [hij, hji]

/-- **Closed-form complete-graph `K_N` propagator**: for `N ≠ 0`, `z : ℂ`, and initial vector
`x₀ : Fin N → ℂ`, letting `mean₀ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j`, the matrix exponential
propagator decomposes into the consensus mode `exp (z * (N - 1)) * mean₀` and the transverse
decaying mode `exp (-z) * (x₀ i - mean₀)`. -/
theorem exp_smul_completeGraph_adjMatrix_mulVec {N : ℕ} [NeZero N] (z : ℂ) (x₀ : Fin N → ℂ)
    (i : Fin N) :
    let mean₀ : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j
    (NormedSpace.exp (z • (⊤ : SimpleGraph (Fin N)).adjMatrix ℂ) *ᵥ x₀) i =
      Complex.exp (z * ((N : ℂ) - 1)) * mean₀ + Complex.exp (-z) * (x₀ i - mean₀) := by
  intro mean₀
  let c : Fin N → ℂ := fun j ↦ if j = 0 then 0 else 1
  let a : ℂ := Complex.exp (z * ((N : ℂ) - 1)) - Complex.exp (-z)
  have hdiag_split :
      (fun r : Fin N ↦ Complex.exp (z * Matrix.dftCirculantEigenvalue c r)) =
        (fun _ : Fin N ↦ Complex.exp (-z)) + Pi.single 0 a := by
    ext r
    rw [Pi.add_apply, Matrix.dftCirculantEigenvalue_const_one_off_diag]
    by_cases hr : r = 0
    · subst hr
      simp [a]
    · simp [hr]
  have hdiag_const :
      Matrix.dftMatrix N * Matrix.diagonal (fun _ : Fin N ↦ Complex.exp (-z)) *
          (Matrix.dftMatrix N)ᴴ =
        Complex.exp (-z) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have hD : Matrix.diagonal (fun _ : Fin N ↦ Complex.exp (-z)) =
        Complex.exp (-z) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext u v
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.dftMatrix_mul_conjTranspose_self N]
  have hdiag_single :
      Matrix.dftMatrix N * Matrix.diagonal (Pi.single 0 a) * (Matrix.dftMatrix N)ᴴ =
        Matrix.of (fun _ _ : Fin N ↦ (N : ℂ)⁻¹ * a) := by
    ext u v
    rw [Matrix.dftMatrix_mul_diagonal_mul_conjTranspose_apply, Finset.sum_eq_single 0]
    · simp
    · intro r _ hr
      simp [Pi.single_eq_of_ne hr]
    · exact fun hm ↦ absurd (Finset.mem_univ 0) hm
  have hD_add :
      Matrix.diagonal ((fun _ : Fin N ↦ Complex.exp (-z)) + Pi.single 0 a) =
        Matrix.diagonal (fun _ : Fin N ↦ Complex.exp (-z)) + Matrix.diagonal (Pi.single 0 a) := by
    ext u v
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  have hexp :
      NormedSpace.exp (z • (⊤ : SimpleGraph (Fin N)).adjMatrix ℂ) =
        Complex.exp (-z) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          Matrix.of (fun _ _ : Fin N ↦ (N : ℂ)⁻¹ * a) := by
    rw [completeGraph_adjMatrix_eq_rowCirculant, Matrix.exp_smul_rowCirculant, hdiag_split,
      hD_add, Matrix.mul_add, Matrix.add_mul, hdiag_const, hdiag_single]
  rw [hexp, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
    Matrix.one_mulVec, smul_eq_mul]
  have hmean_term :
      (Matrix.of (fun _ _ : Fin N ↦ (N : ℂ)⁻¹ * a) *ᵥ x₀) i = a * mean₀ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mean₀]
    rw [← Finset.mul_sum]
    ring
  rw [hmean_term]
  dsimp only [a]
  ring

/-- Closed-form propagator on `ringGraph N k` whenever `N / 2 ≤ k` (complete-graph regime). -/
theorem exp_smul_ringGraph_adjMatrix_mulVec_of_half_le {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k)
    (z : ℂ) (x₀ : Fin N → ℂ) (i : Fin N) :
    let mean₀ : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, x₀ j
    (NormedSpace.exp (z • (ringGraph N k).adjMatrix ℂ) *ᵥ x₀) i =
      Complex.exp (z * ((N : ℂ) - 1)) * mean₀ + Complex.exp (-z) * (x₀ i - mean₀) := by
  have hadj : (ringGraph N k).adjMatrix ℂ = (⊤ : SimpleGraph (Fin N)).adjMatrix ℂ := by
    ext u v
    simp only [SimpleGraph.adjMatrix_apply, ringGraph_eq_top_of_half_le hk]
  rw [hadj]
  exact exp_smul_completeGraph_adjMatrix_mulVec z x₀ i

/-- **Explicit `N = 3, k = 1` (`K_3`) witness**: verifies `ringGraph 3 1 = ⊤`, the exact
eigenvalues `(2, -1, -1)`, the unitary CDT factorization of `(ringGraph 3 1).adjMatrix ℂ`, and the
closed-form `K_3` exponential propagator on an arbitrary vector `x₀ : Fin 3 → ℂ`. -/
theorem ringGraph_three_one_witness (z : ℂ) (x₀ : Fin 3 → ℂ) :
    let mean₀ : ℂ := (3 : ℂ)⁻¹ * (x₀ 0 + x₀ 1 + x₀ 2)
    ringGraph 3 1 = ⊤ ∧
    ringGraphEigenvalue 3 1 0 = 2 ∧
    ringGraphEigenvalue 3 1 1 = -1 ∧
    ringGraphEigenvalue 3 1 2 = -1 ∧
    (ringGraph 3 1).adjMatrix ℂ =
      Matrix.dftMatrix 3 * Matrix.diagonal ![2, -1, -1] * (Matrix.dftMatrix 3)ᴴ ∧
    ∀ i : Fin 3,
      (NormedSpace.exp (z • (ringGraph 3 1).adjMatrix ℂ) *ᵥ x₀) i =
        Complex.exp (2 * z) * mean₀ + Complex.exp (-z) * (x₀ i - mean₀) := by
  intro mean₀
  have htop : ringGraph 3 1 = ⊤ := ringGraph_three_one
  have h0 : ringGraphEigenvalue 3 1 0 = 2 := by
    rw [ringGraphEigenvalue_of_half_le (by omega)]
    norm_num
  have h1 : ringGraphEigenvalue 3 1 1 = -1 := by
    rw [ringGraphEigenvalue_of_half_le (by omega)]
    simp
  have h2 : ringGraphEigenvalue 3 1 2 = -1 := by
    rw [ringGraphEigenvalue_of_half_le (by omega)]
    simp
  have hdiag_vec :
      (fun r : Fin 3 ↦ (ringGraphEigenvalue 3 1 r : ℂ)) = ![2, -1, -1] := by
    ext r
    fin_cases r <;> simp [h0, h1, h2]
  have hdiag :
      (ringGraph 3 1).adjMatrix ℂ =
        Matrix.dftMatrix 3 * Matrix.diagonal ![2, -1, -1] * (Matrix.dftMatrix 3)ᴴ := by
    rw [← hdiag_vec]
    exact ringGraph_adjMatrix_eq_dftMatrix_mul_diagonal 3 1
  have hexp : ∀ i : Fin 3,
      (NormedSpace.exp (z • (ringGraph 3 1).adjMatrix ℂ) *ᵥ x₀) i =
        Complex.exp (2 * z) * mean₀ + Complex.exp (-z) * (x₀ i - mean₀) := by
    intro i
    have hfull := exp_smul_ringGraph_adjMatrix_mulVec_of_half_le (N := 3) (k := 1) (by omega) z x₀ i
    dsimp only at hfull
    have hmean : (3 : ℂ)⁻¹ * ∑ j : Fin 3, x₀ j = mean₀ := by
      simp [mean₀, Fin.sum_univ_three, add_assoc]
    have h2z : z * ((3 : ℂ) - 1) = 2 * z := by ring
    simpa [hmean, h2z] using hfull
  exact ⟨htop, h0, h1, h2, hdiag, hexp⟩

end CompleteGraphPropagator

end Papers.arxiv_2105_04923
