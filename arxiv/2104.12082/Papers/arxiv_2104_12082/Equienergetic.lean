module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar TK, Chithra AV, "Orderenergetic,
   hypoenergetic and equienergetic graphs resulting from some graph operations",
   arXiv:2104.12082, https://arxiv.org/abs/2104.12082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12082.KroneckerAndJoin

/-!
# Constructions of Equienergetic, Equiorderenergetic, and Equihypoenergetic Graphs

Formalization of Section 5 of Jahfar T K and Chithra A V (`arXiv:2104.12082`): non-cospectral
equienergetic pairs `(D_m(D(G)), D_{2m}(G))` and `(D^m(G), D_{2^m}(G))`, energy and integrality
invariance of the `m`-duplicate graph `D^m(G)`, and equiorderenergetic and equihypoenergetic pairs
`(spl_2(G), D_3(G))`.

Because `PaperLib.Combinatorics.SpectralGraph.VertexEnergy` (defining `multiSplittingGraph`
and `shadowGraph`) imports `ProductMatrix` while `GeneralizedCospectral` (defining
`SimpleGraph.AreCospectral`) imports `BridgeSpectrum` — and both upstream modules declare
`SimpleGraph.adjMatrix_sum` — non-cospectrality is expressed directly as inequality of real
adjacency characteristic polynomials `(G.adjMatrix ℝ).charpoly ≠ (H.adjMatrix ℝ).charpoly`.

## Main declarations

- **Non-cospectrality criterion**: `charpoly_ne_of_exists_root_gt_max_abs_root`,
  `exists_pos_root_charpoly_of_ne_bot`.
- **Duplicate and shadow equienergetic pairs**:
  `charpoly_shadowGraph_bipartiteDoubleCover_ne_shadowGraph_two_mul`,
  `areEquienergetic_shadowGraph_bipartiteDoubleCover_shadowGraph_two_mul`.
- **Iterated `m`-duplicate graph `D^m(G)`**: `energy_iterDuplicateGraph`,
  `charpoly_iterDuplicateGraph_ne_shadowGraph_two_pow`,
  `areEquienergetic_iterDuplicateGraph_shadowGraph_two_pow`, `isIntegral_iterDuplicateGraph_iff`.
- **Equiorderenergetic and equihypoenergetic pairs**:
  `charpoly_multiSplittingGraph_two_ne_shadowGraph_three`,
  `areEquiorderenergetic_multiSplittingGraph_two_shadowGraph_three`,
  `areEquihypoenergetic_multiSplittingGraph_two_shadowGraph_three`.

## Source correspondence

Corresponds to `order_and_hypo_modified.tex`, Section 5
(Equienergetic graphs):
- Proposition 5.1: `charpoly_shadowGraph_bipartiteDoubleCover_ne_shadowGraph_two_mul`,
  `areEquienergetic_shadowGraph_bipartiteDoubleCover_shadowGraph_two_mul`.
- Proposition 5.2: `energy_iterDuplicateGraph`.
- Proposition 5.3: `charpoly_iterDuplicateGraph_ne_shadowGraph_two_pow`,
  `areEquienergetic_iterDuplicateGraph_shadowGraph_two_pow`.
- Proposition 5.4: `isIntegral_iterDuplicateGraph_iff`.
- Proposition 5.5: `areEquiorderenergetic_multiSplittingGraph_two_shadowGraph_three`.
- Proposition 5.6: `areEquihypoenergetic_multiSplittingGraph_two_shadowGraph_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12082

open scoped Polynomial

/-! ### 1. Non-Cospectrality Criterion via Spectral Radius Separation -/

section SpectralRadiusSeparation

/-- If `H` has a real adjacency eigenvalue strictly exceeding the absolute value of every real
adjacency eigenvalue of `G`, then `(G.adjMatrix ℝ).charpoly ≠ (H.adjMatrix ℝ).charpoly`. -/
theorem charpoly_ne_of_exists_root_gt_max_abs_root {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hsep : ∃ μ ∈ (H.adjMatrix ℝ).charpoly.roots,
      ∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, |r| < μ) :
    (G.adjMatrix ℝ).charpoly ≠ (H.adjMatrix ℝ).charpoly := by
  intro hcos
  obtain ⟨μ, hμH, hbound⟩ := hsep
  rw [← hcos] at hμH
  have hlt := hbound μ hμH
  linarith [le_abs_self μ]

/-- Any non-edgeless finite simple graph `G ≠ ⊥` has a strictly positive real adjacency
eigenvalue `0 < ρ`. -/
theorem exists_pos_root_charpoly_of_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊥) :
    ∃ ρ ∈ (G.adjMatrix ℝ).charpoly.roots, 0 < ρ := by
  have he_pos : 0 < G.energy := by
    rw [lt_iff_le_and_ne]
    exact ⟨G.energy_nonneg, Ne.symm (mt G.energy_eq_zero_iff_eq_bot.mp hne)⟩
  rw [SimpleGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def] at he_pos
  have hex : ∃ r ∈ (G.adjMatrix ℝ).charpoly.roots, |r| ≠ 0 := by
    by_contra! hall
    have hzero : ((G.adjMatrix ℝ).charpoly.roots.map abs).sum = 0 :=
      Multiset.sum_eq_zero fun x hx ↦ by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact hall r hr
    linarith
  obtain ⟨r, hr, hr0⟩ := hex
  have hr_ne : r ≠ 0 := fun h ↦ hr0 (by simp [h])
  have hV : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (Subsingleton.elim _ _)
  refine ⟨G.adjEigenvalues ⟨0, Fintype.card_pos⟩, ?_, ?_⟩
  · rw [G.roots_charpoly_adjMatrix_real]
    exact Multiset.mem_map.mpr ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  · rw [← G.spectralRadius_eq_adjEigenvalues_zero]
    rw [G.roots_charpoly_adjMatrix_real] at hr
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hr
    exact lt_of_lt_of_le (abs_pos.mpr hr_ne) (G.abs_adjEigenvalues_le_spectralRadius i)

private lemma exists_pos_max_abs_root_charpoly_of_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊥) :
    ∃ ρ ∈ (G.adjMatrix ℝ).charpoly.roots,
      0 < ρ ∧ ∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, |r| ≤ ρ := by
  obtain ⟨r₀, hr₀, hr₀_pos⟩ := exists_pos_root_charpoly_of_ne_bot hne
  have hV : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (Subsingleton.elim _ _)
  refine ⟨G.spectralRadius, ?_, ?_, ?_⟩
  · rw [G.roots_charpoly_adjMatrix_real, G.spectralRadius_eq_adjEigenvalues_zero]
    exact Multiset.mem_map.mpr
      ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  · rw [G.roots_charpoly_adjMatrix_real] at hr₀
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hr₀
    exact lt_of_lt_of_le hr₀_pos ((le_abs_self _).trans (G.abs_adjEigenvalues_le_spectralRadius i))
  · intro r hr
    rw [G.roots_charpoly_adjMatrix_real] at hr
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hr
    exact G.abs_adjEigenvalues_le_spectralRadius i

private lemma mem_roots_bipartiteDoubleCover_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    r ∈ (G.bipartiteDoubleCover.adjMatrix ℝ).charpoly.roots ↔
      ∃ j : Fin (Fintype.card V), r = G.adjEigenvalues j ∨ r = -G.adjEigenvalues j := by
  have hXsub (x : ℝ) :
      Polynomial.X + Polynomial.C x = Polynomial.X - Polynomial.C (-x) := by
    rw [map_neg, sub_neg_eq_add]
  rw [charpoly_bipartiteDoubleCover,
    Polynomial.roots_mul (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rw [hXsub]; exact Polynomial.X_sub_C_ne_zero _)),
    Multiset.mem_add]
  constructor
  · rintro (h1 | h2)
    · rw [Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _),
        Multiset.mem_bind] at h1
      obtain ⟨j, -, hj⟩ := h1
      rw [Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hj
      exact ⟨j, Or.inl hj⟩
    · rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
          rw [hXsub]; exact Polynomial.X_sub_C_ne_zero _),
        Multiset.mem_bind] at h2
      obtain ⟨j, -, hj⟩ := h2
      rw [hXsub, Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hj
      exact ⟨j, Or.inr hj⟩
  · rintro ⟨j, hj | hj⟩
    · left
      rw [Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _),
        Multiset.mem_bind]
      refine ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), ?_⟩
      rw [Polynomial.roots_X_sub_C, Multiset.mem_singleton]
      exact hj
    · right
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
          rw [hXsub]; exact Polynomial.X_sub_C_ne_zero _),
        Multiset.mem_bind]
      refine ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), ?_⟩
      rw [hXsub, Polynomial.roots_X_sub_C, Multiset.mem_singleton]
      exact hj

end SpectralRadiusSeparation

/-! ### 2. Duplicate and Shadow Graph Equienergetic Pairs -/

section EquienergeticConstructions

private def iterDuplicateZeroIso {V : Type*} (G : SimpleGraph V) :
    iterDuplicateGraph G 0 ≃g G where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro u v
    exact (iterDuplicateGraph_zero_adj G u v).symm

private def iterDuplicateSuccIso {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    iterDuplicateGraph G (m + 1) ≃g (iterDuplicateGraph G m).bipartiteDoubleCover where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · change (iterDuplicateGraph G m).bipartiteDoubleCover.Adj (.inl u) (.inl v) ↔
        (iterDuplicateGraph G (m + 1)).Adj (.inl u) (.inl v)
      simp
    · change (iterDuplicateGraph G m).bipartiteDoubleCover.Adj (.inl u) (.inr v) ↔
        (iterDuplicateGraph G (m + 1)).Adj (.inl u) (.inr v)
      simp
    · change (iterDuplicateGraph G m).bipartiteDoubleCover.Adj (.inr u) (.inl v) ↔
        (iterDuplicateGraph G (m + 1)).Adj (.inr u) (.inl v)
      simp
    · change (iterDuplicateGraph G m).bipartiteDoubleCover.Adj (.inr u) (.inr v) ↔
        (iterDuplicateGraph G (m + 1)).Adj (.inr u) (.inr v)
      simp

private def shadowGraphCongr {V : Type*} (G : SimpleGraph V) {m n : ℕ} (h : m = n) :
    G.shadowGraph m ≃g G.shadowGraph n where
  toEquiv := (finCongr h).prodCongr (Equiv.refl V)
  map_rel_iff' := by
    intro ⟨i, u⟩ ⟨j, v⟩
    simp

private lemma mul_mem_roots_shadowGraph_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ (G.adjMatrix ℝ).charpoly.roots) :
    ((k + 1 : ℕ) : ℝ) * ρ ∈ ((G.shadowGraph (k + 1)).adjMatrix ℝ).charpoly.roots := by
  rw [charpoly_shadowGraph_succ G k,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)),
    Multiset.mem_add]
  right
  rw [Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  rw [G.roots_charpoly_adjMatrix_real] at hρ
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hρ
  refine Multiset.mem_bind.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), ?_⟩
  rw [Polynomial.roots_X_sub_C, Multiset.mem_singleton]

/-- For any non-edgeless graph `G ≠ ⊥` and `1 ≤ m`, `D_m(D(G))` and `D_{2m}(G)` are non-cospectral
(have distinct real adjacency characteristic polynomials). -/
theorem charpoly_shadowGraph_bipartiteDoubleCover_ne_shadowGraph_two_mul {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊥)
    {m : ℕ} (hm : 1 ≤ m) :
    ((G.bipartiteDoubleCover.shadowGraph m).adjMatrix ℝ).charpoly ≠
      ((G.shadowGraph (2 * m)).adjMatrix ℝ).charpoly := by
  obtain ⟨ρ, hρ_mem, hρ_pos, hρ_max⟩ := exists_pos_max_abs_root_charpoly_of_ne_bot hne
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h2m : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  apply charpoly_ne_of_exists_root_gt_max_abs_root
  refine ⟨((2 * (k + 1) : ℕ) : ℝ) * ρ, ?_, ?_⟩
  · rw [(shadowGraphCongr G h2m).charpoly_adjMatrix_eq ℝ,
      show ((2 * (k + 1) : ℕ) : ℝ) = (((2 * k + 1) + 1 : ℕ) : ℝ) by push_cast; ring]
    exact mul_mem_roots_shadowGraph_succ G (2 * k + 1) hρ_mem
  · intro r hr
    rw [charpoly_shadowGraph_succ,
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)),
      Multiset.mem_add] at hr
    rcases hr with hr0 | hr_prod
    · rw [Polynomial.roots_pow, Polynomial.roots_X, Multiset.mem_nsmul] at hr0
      obtain ⟨_, h0⟩ := hr0
      rw [Multiset.mem_singleton] at h0
      subst h0
      simp only [abs_zero]
      positivity
    · rw [Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _),
        Multiset.mem_bind] at hr_prod
      obtain ⟨i, -, hri⟩ := hr_prod
      rw [Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hri
      subst hri
      have hi_mem : G.bipartiteDoubleCover.adjEigenvalues i ∈
          (G.bipartiteDoubleCover.adjMatrix ℝ).charpoly.roots := by
        rw [G.bipartiteDoubleCover.roots_charpoly_adjMatrix_real]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
      rw [mem_roots_bipartiteDoubleCover_iff] at hi_mem
      obtain ⟨j, hj | hj⟩ := hi_mem
      · have habs_i : |G.bipartiteDoubleCover.adjEigenvalues i| ≤ ρ := by
          rw [hj]
          apply hρ_max
          rw [G.roots_charpoly_adjMatrix_real]
          exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hmul_le : ((k + 1 : ℕ) : ℝ) * |G.bipartiteDoubleCover.adjEigenvalues i| ≤
            ((k + 1 : ℕ) : ℝ) * ρ := mul_le_mul_of_nonneg_left habs_i hk1.le
        have hcast2 : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast2]
        nlinarith
      · have habs_i : |G.bipartiteDoubleCover.adjEigenvalues i| ≤ ρ := by
          rw [hj, abs_neg]
          apply hρ_max
          rw [G.roots_charpoly_adjMatrix_real]
          exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hmul_le : ((k + 1 : ℕ) : ℝ) * |G.bipartiteDoubleCover.adjEigenvalues i| ≤
            ((k + 1 : ℕ) : ℝ) * ρ := mul_le_mul_of_nonneg_left habs_i hk1.le
        have hcast2 : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast2]
        nlinarith

/-- For any non-edgeless graph `G ≠ ⊥` and `1 ≤ m`, the graphs `D_m(D(G))` and `D_{2m}(G)` are
equienergetic (and non-cospectral). -/
theorem areEquienergetic_shadowGraph_bipartiteDoubleCover_shadowGraph_two_mul {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊥)
    {m : ℕ} (hm : 1 ≤ m) :
    AreEquienergetic (G.bipartiteDoubleCover.shadowGraph m) (G.shadowGraph (2 * m)) := by
  rw [areEquienergetic_def]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
    ring
  · refine ⟨fun e ↦ ?_⟩
    exact charpoly_shadowGraph_bipartiteDoubleCover_ne_shadowGraph_two_mul
      hne hm (e.charpoly_adjMatrix_eq ℝ)
  · rw [energy_shadowGraph, energy_bipartiteDoubleCover, energy_shadowGraph]
    push_cast
    ring

/-- For any finite simple graph `G` and any `m : ℕ`, the `m`-duplicate graph `D^m(G)` satisfies
`ε(D^m(G)) = 2^m * ε(G)`. -/
theorem energy_iterDuplicateGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (iterDuplicateGraph G m).energy = (2 : ℝ) ^ m * G.energy := by
  induction m with
  | zero => simp [(iterDuplicateZeroIso G).energy_eq]
  | succ m ih =>
    rw [(iterDuplicateSuccIso G m).energy_eq, energy_bipartiteDoubleCover, ih, pow_succ']
    ring

private lemma abs_root_iterDuplicateGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ρ : ℝ}
    (hG : ∀ s ∈ (G.adjMatrix ℝ).charpoly.roots, |s| ≤ ρ) (m : ℕ) :
    ∀ r ∈ ((iterDuplicateGraph G m).adjMatrix ℝ).charpoly.roots, |r| ≤ ρ := by
  induction m with
  | zero =>
    intro r hr
    rw [(iterDuplicateZeroIso G).charpoly_adjMatrix_eq ℝ] at hr
    exact hG r hr
  | succ m ih =>
    intro r hr
    rw [(iterDuplicateSuccIso G m).charpoly_adjMatrix_eq ℝ,
      mem_roots_bipartiteDoubleCover_iff] at hr
    obtain ⟨j, hj | hj⟩ := hr
    · rw [hj]
      apply ih
      rw [(iterDuplicateGraph G m).roots_charpoly_adjMatrix_real]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩
    · rw [hj, abs_neg]
      apply ih
      rw [(iterDuplicateGraph G m).roots_charpoly_adjMatrix_real]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩

/-- For any non-edgeless graph `G ≠ ⊥` and `1 ≤ m`, `D^m(G)` and `D_{2^m}(G)` are non-cospectral
(have distinct real adjacency characteristic polynomials). -/
theorem charpoly_iterDuplicateGraph_ne_shadowGraph_two_pow {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊥)
    {m : ℕ} (hm : 1 ≤ m) :
    ((iterDuplicateGraph G m).adjMatrix ℝ).charpoly ≠
      ((G.shadowGraph (2 ^ m)).adjMatrix ℝ).charpoly := by
  obtain ⟨ρ, hρ_mem, hρ_pos, hρ_max⟩ := exists_pos_max_abs_root_charpoly_of_ne_bot hne
  have h2pow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ m = k + 1 := ⟨2 ^ m - 1, by omega⟩
  apply charpoly_ne_of_exists_root_gt_max_abs_root
  refine ⟨((2 ^ m : ℕ) : ℝ) * ρ, ?_, ?_⟩
  · rw [(shadowGraphCongr G hk).charpoly_adjMatrix_eq ℝ, hk]
    exact mul_mem_roots_shadowGraph_succ G k hρ_mem
  · intro r hr
    have hr_le : |r| ≤ ρ := abs_root_iterDuplicateGraph_le G hρ_max m r hr
    have h2m_gt_one : (1 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
      have : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm
      exact_mod_cast (show 1 < 2 ^ m by omega)
    nlinarith

/-- For any non-edgeless graph `G ≠ ⊥` and `1 ≤ m`, `D^m(G)` and `D_{2^m}(G)` are
equienergetic (and non-cospectral). -/
theorem areEquienergetic_iterDuplicateGraph_shadowGraph_two_pow {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊥)
    {m : ℕ} (hm : 1 ≤ m) :
    AreEquienergetic (iterDuplicateGraph G m) (G.shadowGraph (2 ^ m)) := by
  rw [areEquienergetic_def]
  refine ⟨?_, ?_, ?_⟩
  · simp only [card_iterDuplicateType, Fintype.card_prod, Fintype.card_fin]
  · refine ⟨fun e ↦ ?_⟩
    exact charpoly_iterDuplicateGraph_ne_shadowGraph_two_pow hne hm (e.charpoly_adjMatrix_eq ℝ)
  · rw [energy_iterDuplicateGraph, energy_shadowGraph, Nat.cast_pow, Nat.cast_ofNat]

/-- For any finite simple graph `G` and any `m : ℕ`, `G` is integral if and only if its
`m`-duplicate graph `D^m(G)` is integral. -/
theorem isIntegral_iterDuplicateGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    G.IsIntegral ↔ (iterDuplicateGraph G m).IsIntegral := by
  induction m with
  | zero => exact (iterDuplicateZeroIso G).isIntegral_iff.symm
  | succ m ih =>
    rw [ih, (iterDuplicateSuccIso G m).isIntegral_iff,
      SimpleGraph.isIntegral_iff, SimpleGraph.isIntegral_iff]
    set H := iterDuplicateGraph G m
    constructor
    · intro hH r hr
      rw [mem_roots_bipartiteDoubleCover_iff] at hr
      obtain ⟨j, hj | hj⟩ := hr
      · rw [hj]
        apply hH
        rw [H.roots_charpoly_adjMatrix_real]
        exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩
      · obtain ⟨k, hk⟩ := hH (H.adjEigenvalues j) (by
          rw [H.roots_charpoly_adjMatrix_real]
          exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩)
        exact ⟨-k, by push_cast; linarith⟩
    · intro hD r hr
      apply hD r
      rw [H.roots_charpoly_adjMatrix_real] at hr
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hr
      rw [mem_roots_bipartiteDoubleCover_iff]
      exact ⟨j, Or.inl rfl⟩

/-- For any non-edgeless graph `G ≠ ⊥`, the graphs `spl_2(G)` and `D_3(G)` are non-cospectral
(have distinct real adjacency characteristic polynomials). -/
theorem charpoly_multiSplittingGraph_two_ne_shadowGraph_three {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊥) :
    ((G.multiSplittingGraph 2).adjMatrix ℝ).charpoly ≠
      ((G.shadowGraph 3).adjMatrix ℝ).charpoly := by
  obtain ⟨ρ, hρ_mem, hρ_pos, hρ_max⟩ := exists_pos_max_abs_root_charpoly_of_ne_bot hne
  apply charpoly_ne_of_exists_root_gt_max_abs_root
  refine ⟨3 * ρ, ?_, ?_⟩
  · simpa [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] using
      mul_mem_roots_shadowGraph_succ G 2 hρ_mem
  · intro r hr
    rw [← Matrix.charpoly_reindex (splittingProdEquiv 2 V).symm,
      reindex_adjMatrix_multiSplittingGraph] at hr
    have hM_herm : (splittingFactorMatrix 2 ℝ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext x y
      rcases x with u | i <;> rcases y with v | j
      · obtain rfl : u = () := Subsingleton.elim _ _
        obtain rfl : v = () := Subsingleton.elim _ _
        simp [Matrix.transpose_apply]
      · obtain rfl : u = () := Subsingleton.elim _ _
        simp [Matrix.transpose_apply]
      · obtain rfl : v = () := Subsingleton.elim _ _
        simp [Matrix.transpose_apply]
      · simp [Matrix.transpose_apply]
    rw [roots_charpoly_kronecker_of_isHermitian hM_herm G.isHermitian_adjMatrix_real,
      Multiset.mem_map] at hr
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hr
    rw [Multiset.mem_product] at hab
    have ha_le : |a| ≤ 2 := by
      have hcp : (splittingFactorMatrix 2 ℝ).charpoly =
          Polynomial.X * (Polynomial.X - 2) * (Polynomial.X + 1) := by
        rw [charpoly_splittingFactorMatrix_succ 1]
        norm_num
        ring
      have ha_root := hab.1
      rw [hcp] at ha_root
      have hne0 : Polynomial.X * (Polynomial.X - 2) * (Polynomial.X + 1 : ℝ[X]) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
        · exact Polynomial.X_sub_C_ne_zero 2
        · have : Polynomial.X + (1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1) := by
            rw [map_neg, map_one, sub_neg_eq_add]
          rw [this]; exact Polynomial.X_sub_C_ne_zero (-1)
      have heval : (Polynomial.X * (Polynomial.X - 2) * (Polynomial.X + 1 : ℝ[X])).eval a = 0 :=
        (Polynomial.mem_roots hne0).mp ha_root
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_one, mul_eq_zero] at heval
      rcases heval with (rfl | h2) | hm1
      · norm_num
      · rw [sub_eq_zero.mp h2]; norm_num
      · rw [eq_neg_of_add_eq_zero_left hm1]; norm_num
    have hb_le : |b| ≤ ρ := hρ_max b hab.2
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]

/-- Let `G` be a nonempty orderenergetic graph. Then `spl_2(G)` and `D_3(G)` are
equiorderenergetic graphs. -/
theorem areEquiorderenergetic_multiSplittingGraph_two_shadowGraph_three {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOrderenergetic G) :
    AreEquiorderenergetic (G.multiSplittingGraph 2) (G.shadowGraph 3) := by
  have hne : G ≠ ⊥ := by
    intro hbot
    subst hbot
    rw [isOrderenergetic_def, SimpleGraph.energy_bot] at hG
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hspl : IsOrderenergetic (G.multiSplittingGraph 2) := by
    rw [isOrderenergetic_def, energy_multiSplittingGraph, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
    rw [isOrderenergetic_def] at hG
    have h9 : Real.sqrt (1 + 4 * ((2 : ℕ) : ℝ)) = 3 := by
      rw [show 1 + 4 * ((2 : ℕ) : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h9, hG]
    push_cast
    ring
  have hsh : IsOrderenergetic (G.shadowGraph 3) := by
    rw [isOrderenergetic_def, energy_shadowGraph, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [isOrderenergetic_def] at hG
    rw [hG]
  rw [areEquiorderenergetic_def, areEquienergetic_def]
  refine ⟨hspl, hsh, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  · refine ⟨fun e ↦ ?_⟩
    exact charpoly_multiSplittingGraph_two_ne_shadowGraph_three hne (e.charpoly_adjMatrix_eq ℝ)
  · rw [isOrderenergetic_def] at hspl hsh
    rw [hspl, hsh]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
    ring

/-- Let `G` be a non-edgeless hypoenergetic graph (`G ≠ ⊥`). Then `spl_2(G)` and `D_3(G)` are
equihypoenergetic graphs. -/
theorem areEquihypoenergetic_multiSplittingGraph_two_shadowGraph_three {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsHypoenergetic) (hne : G ≠ ⊥) :
    AreEquihypoenergetic (G.multiSplittingGraph 2) (G.shadowGraph 3) := by
  have hspl : (G.multiSplittingGraph 2).IsHypoenergetic := by
    rw [SimpleGraph.isHypoenergetic_def, energy_multiSplittingGraph, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
    rw [SimpleGraph.isHypoenergetic_def] at hG
    have h9 : Real.sqrt (1 + 4 * ((2 : ℕ) : ℝ)) = 3 := by
      rw [show 1 + 4 * ((2 : ℕ) : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h9]
    push_cast
    linarith
  have hsh : (G.shadowGraph 3).IsHypoenergetic := by
    rw [SimpleGraph.isHypoenergetic_def, energy_shadowGraph, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul]
    rw [SimpleGraph.isHypoenergetic_def] at hG
    push_cast
    linarith
  rw [areEquihypoenergetic_def, areEquienergetic_def]
  refine ⟨hspl, hsh, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  · refine ⟨fun e ↦ ?_⟩
    exact charpoly_multiSplittingGraph_two_ne_shadowGraph_three hne (e.charpoly_adjMatrix_eq ℝ)
  · rw [energy_multiSplittingGraph, energy_shadowGraph]
    have h9 : Real.sqrt (1 + 4 * ((2 : ℕ) : ℝ)) = 3 := by
      rw [show 1 + 4 * ((2 : ℕ) : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h9]
    push_cast
    ring

end EquienergeticConstructions

end Papers.arxiv_2104_12082
