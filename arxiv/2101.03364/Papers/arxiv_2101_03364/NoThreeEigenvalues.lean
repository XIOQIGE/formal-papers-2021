module

/- Source paper attribution (adapted work):
Authors: Santanu Mandal and Ranjit Mehatari
Title: "On the Seidel spectrum of threshold graphs"
Source: arXiv:2101.03364 (v1), https://arxiv.org/abs/2101.03364
Copyright (c) 2021 Santanu Mandal and Ranjit Mehatari (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors is implied. -/

public import Papers.arxiv_2101_03364.QuotientSpectrum

/-!
# Nonexistence of Threshold Graphs with Three Distinct Seidel Eigenvalues

Formalization of Theorem 4.2 of Santanu Mandal and Ranjit Mehatari,
*On the Seidel spectrum of threshold graphs* (`arXiv:2101.03364v1`): no finite threshold graph
(connected or disconnected) has exactly `3` distinct real Seidel eigenvalues.

## Main declarations

- `Papers.arxiv_2101_03364.theorem_4_2_no_three_distinct_eigenvalues`: unconditional
  nonexistence of three distinct real Seidel eigenvalues across all finite threshold graphs.
- `Papers.arxiv_2101_03364.theorem_4_2_disconnected_witness`: non-vacuity witness on the
  disconnected `3`-vertex threshold graph `creationThresholdGraph [false, false, false]`.

## Source correspondence

From `Seidel_Threshold_21_01_09_RM.tex`, Section 4 (lines 621–624):
`theorem_4_2_no_three_distinct_eigenvalues` formalizes Theorem 4.2 for all finite threshold
graphs (connected via `seidelQuotientMatrix`, and disconnected via `List.replicate n false`,
single-vertex Seidel switching, and `(2 * k + 1)`-block quotient spectrum analysis).
-/

public section

namespace Papers.arxiv_2101_03364

open SimpleGraph
open scoped Matrix Polynomial

section NoThreeDistinctEigenvalues

private lemma card_seidelDistinctEigenvalues_ne_three_of_connected {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    (seidelDistinctEigenvalues G).card ≠ 3 := by
  obtain ⟨k, hk, s, t, hs, ht, ⟨e⟩⟩ := exists_blockBinaryString_of_connected hcard hG hconn
  rw [seidelDistinctEigenvalues_eq_of_iso e]
  have hspec := seidelSpectrumMultiset_blockBinaryString hs ht
  have hQcard := card_toFinset_roots_seidelQuotientMatrix hs ht
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hspec
    have hQ2 : (seidelQuotientMatrix s t).charpoly.roots.toFinset.card = 2 := hQcard
    let R := (seidelQuotientMatrix s t).charpoly.roots.toFinset
    by_cases hboth : 1 < s 0 ∧ 1 < t 0
    · have hneg_not : (-1 : ℝ) ∉ R := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
        exact seidelQuotientMatrix_not_isRoot_neg_one_of_one_lt_last le_rfl hs ht hboth.2
      have hpos_not : (1 : ℝ) ∉ R := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
        exact seidelQuotientMatrix_not_isRoot_pos_one_of_one_lt_head le_rfl hs ht hboth.1
      have hset : seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t)) =
          insert 1 (insert (-1) R) := by
        rw [seidelDistinctEigenvalues_def, hspec, Multiset.toFinset_add, Multiset.toFinset_add,
          Multiset.toFinset_replicate, Multiset.toFinset_replicate,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          Finset.union_singleton, Finset.union_singleton]
      rw [hset, Finset.card_insert_of_notMem (by simp [hpos_not, show (1 : ℝ) ≠ -1 by norm_num]),
        Finset.card_insert_of_notMem hneg_not, hQ2]
      decide
    · have hs0 := hs 0; have ht0 := ht 0
      have hrep_sub : ∀ (n : ℕ) (x : ℝ), (n = 0 ∨ x ∈ R) →
          (Multiset.replicate n x).toFinset ⊆ R := fun n x hnx ↦ by
        rw [Multiset.toFinset_replicate]; split_ifs with hn0
        · exact Finset.empty_subset _
        · exact Finset.singleton_subset_iff.mpr (hnx.resolve_left hn0)
      have hsub1 : (Multiset.replicate (s 0 - 1) (-1 : ℝ)).toFinset ⊆ R := by
        refine hrep_sub _ _ (or_iff_not_imp_left.mpr fun hs1 ↦ ?_)
        have ht1 : t 0 = 1 := by by_contra h; exact hboth ⟨by omega, by omega⟩
        rw [Multiset.mem_toFinset, ← Multiset.count_pos,
          seidelQuotientMatrix_neg_one_simple_of_last_eq_one le_rfl hs ht ht1]; omega
      have hsub2 : (Multiset.replicate (t 0 - 1) (1 : ℝ)).toFinset ⊆ R := by
        refine hrep_sub _ _ (or_iff_not_imp_left.mpr fun ht1 ↦ ?_)
        have hs1 : s 0 = 1 := by by_contra h; exact hboth ⟨by omega, by omega⟩
        rw [Multiset.mem_toFinset, ← Multiset.count_pos,
          seidelQuotientMatrix_pos_one_simple_of_head_eq_one le_rfl hs ht hs1]; omega
      have hset : seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t)) =
        R := by
        rw [seidelDistinctEigenvalues_def, hspec, Multiset.toFinset_add, Multiset.toFinset_add,
          Finset.union_eq_left.mpr hsub1, Finset.union_eq_left.mpr hsub2]
      rw [hset, hQ2]; decide
  · have hsub : (seidelQuotientMatrix s t).charpoly.roots.toFinset ⊆
        seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t)) := fun x hx ↦ by
      rw [mem_seidelDistinctEigenvalues_iff, hspec, add_assoc, Multiset.mem_add]
      exact .inl (Multiset.mem_toFinset.mp hx)
    have hle : 2 * k ≤
        (seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t))).card :=
      hQcard ▸ Finset.card_le_card hsub
    omega

private lemma card_seidelDistinctEigenvalues_replicate_false {n : ℕ} (hn : 3 ≤ n) :
    (seidelDistinctEigenvalues (creationThresholdGraph (List.replicate n false))).card ≠ 3 := by
  have hadj : ∀ i j, ¬ (creationThresholdGraph (List.replicate n false)).Adj i j := fun i j ↦ by
    simp only [creationThresholdGraph_adj, not_and]; intro _ hget
    rw [List.getElem_replicate] at hget; exact Bool.false_ne_true hget
  have hseid : (creationThresholdGraph (List.replicate n false)).seidelMatrix ℝ =
      (1 : ℝ) • Matrix.onesSubOne (Fin (List.replicate n false).length) ℝ := by
    ext i j; simp only [seidelMatrix_apply, hadj, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      one_mul, Matrix.onesSubOne_apply]
  have hlen : (List.replicate n false).length = n := List.length_replicate
  have hcp : ((creationThresholdGraph (List.replicate n false)).seidelMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (((n - 1 : ℕ) : ℝ) * 1)) *
        (Polynomial.X + Polynomial.C (1 : ℝ)) ^ (n - 1) := by
    rw [hseid]
    have hre : Matrix.reindex (finCongr hlen) (finCongr hlen)
        ((1 : ℝ) • Matrix.onesSubOne (Fin (List.replicate n false).length) ℝ) =
        (1 : ℝ) • Matrix.onesSubOne (Fin n) ℝ := by
      ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
        smul_eq_mul, one_mul, Matrix.onesSubOne_apply]
      by_cases hij : i = j <;> simp [hij]
    rw [← Matrix.charpoly_reindex (finCongr hlen), hre]
    exact Matrix.charpoly_smul_onesSubOne (by omega) 1
  have hroots : seidelSpectrumMultiset (creationThresholdGraph (List.replicate n false)) =
      {(((n - 1 : ℕ) : ℝ))} + Multiset.replicate (n - 1) (-1) := by
    rw [seidelSpectrumMultiset_def, hcp, Polynomial.roots_mul (mul_ne_zero
        (Polynomial.X_sub_C_ne_zero _) ((Polynomial.monic_X_add_C (1 : ℝ)).pow (n - 1)).ne_zero),
      show (Polynomial.X + Polynomial.C (1 : ℝ)) = Polynomial.X - Polynomial.C (-1) by simp,
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton, mul_one]
  have hcard_le :
      (seidelDistinctEigenvalues (creationThresholdGraph (List.replicate n false))).card ≤ 2 := by
    rw [seidelDistinctEigenvalues_def, hroots, Multiset.toFinset_add]
    have h1 : ({(((n - 1 : ℕ) : ℝ))} : Multiset ℝ).toFinset.card ≤ 1 := by simp
    have h2 : (Multiset.replicate (n - 1) (-1 : ℝ)).toFinset.card ≤ 1 := by
      by_cases h0 : n - 1 = 0 <;> simp [h0]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  omega

private lemma seidelDistinctEigenvalues_append_false_one {b_conn : List Bool} :
    seidelDistinctEigenvalues (creationThresholdGraph (b_conn ++ [false])) =
      seidelDistinctEigenvalues (creationThresholdGraph (b_conn ++ [true])) := by
  let G := creationThresholdGraph (b_conn ++ [false])
  let H := creationThresholdGraph (b_conn ++ [true])
  let vLast : Fin (b_conn ++ [false]).length := ⟨b_conn.length, by simp⟩
  let U : Set (Fin (b_conn ++ [false]).length) := {vLast}
  have hlen : (b_conn ++ [false]).length = (b_conn ++ [true]).length := by simp
  have hlt_len (x : Fin (b_conn ++ [false]).length) (hx : x ≠ vLast) : x.1 < b_conn.length := by
    have h1 := x.isLt; simp only [List.length_append, List.length_singleton] at h1
    have h2 : x.1 ≠ b_conn.length := fun h ↦ hx (Fin.ext h); omega
  let e : G.seidelSwitch U ≃g H :=
    { toEquiv := finCongr hlen
      map_rel_iff' := fun {u v} ↦ by
        simp only [H, G, seidelSwitch_adj_iff, creationThresholdGraph_adj, ne_eq, finCongr_apply,
          Fin.ext_iff, Fin.val_cast]
        refine and_congr_right fun huv ↦ ?_
        by_cases hu : u = vLast
        · subst hu; have hv_lt := hlt_len v fun h ↦ huv (congrArg Fin.val h.symm)
          have hm1 : max vLast.1 v.1 = b_conn.length := max_eq_left (le_of_lt hv_lt)
          have hvU : v ∉ U := fun h ↦ huv (congrArg Fin.val (Set.mem_singleton_iff.mp h).symm)
          simp [U, hvU, hm1]
        · by_cases hv : v = vLast
          · subst hv; have hu_lt := hlt_len u fun h ↦ huv (congrArg Fin.val h)
            have hm1 : max u.1 vLast.1 = b_conn.length := max_eq_right (le_of_lt hu_lt)
            have huU : u ∉ U := fun h ↦ huv (congrArg Fin.val (Set.mem_singleton_iff.mp h))
            simp [U, huU, hm1]
          · have hmax : max u.1 v.1 < b_conn.length := max_lt (hlt_len u hu) (hlt_len v hv)
            rw [List.getElem_append_left hmax, List.getElem_append_left hmax]
            simp [U, hu, hv, huv] }
  let D : Matrix (Fin (b_conn ++ [false]).length) (Fin (b_conn ++ [false]).length) ℝ :=
    Matrix.diagonal fun x ↦ if x ∈ U then (1 : ℝ) else -1
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun x ↦ (if x ∈ U then (1 : ℝ) else -1) * (if x ∈ U then (1 : ℝ) else -1)) =
        fun _ ↦ (1 : ℝ) from funext fun x ↦ by split_ifs <;> norm_num, Matrix.diagonal_one]
  have hcp_sw : ((G.seidelSwitch U).seidelMatrix ℝ).charpoly = (G.seidelMatrix ℝ).charpoly := by
    rw [seidelMatrix_seidelSwitch, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDD,
      Matrix.one_mul]
  have hsw_spec :
      seidelDistinctEigenvalues (G.seidelSwitch U) = seidelDistinctEigenvalues G := by
    rw [seidelDistinctEigenvalues_def, seidelDistinctEigenvalues_def, seidelSpectrumMultiset_def,
      seidelSpectrumMultiset_def, hcp_sw]
  rw [← hsw_spec, seidelDistinctEigenvalues_eq_of_iso e]

private def parityBlockSeidelMatrix (N : ℕ) (p : Fin N → ℕ) :
    Matrix (Σ m : Fin N, Fin (p m)) (Σ m : Fin N, Fin (p m)) ℝ :=
  Matrix.shiftedBlockEquitableMatrix p (fun _ ↦ 0) (fun m ↦ if Even m.1 then 1 else -1)
    (Matrix.of fun m₁ m₂ ↦ if Even (max m₁.1 m₂.1) then 1 else -1)

private lemma parityBlockSeidelMatrix_apply (N : ℕ) (p : Fin N → ℕ)
    (u v : Σ m : Fin N, Fin (p m)) :
    parityBlockSeidelMatrix N p u v =
      if u = v then 0 else if Even (max u.1.1 v.1.1) then 1 else -1 := by
  rw [parityBlockSeidelMatrix, Matrix.shiftedBlockEquitableMatrix_apply]
  by_cases huv : u = v <;> [simp [huv]; by_cases hfst : u.1 = v.1 <;> simp [huv, hfst]]

private def parityQuotientMatrix (N : ℕ) (p : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.shiftedBlockEquitableQuotient p (fun _ ↦ 0) (fun m ↦ if Even m.1 then 1 else -1)
    (Matrix.of fun m₁ m₂ ↦ if Even (max m₁.1 m₂.1) then 1 else -1)

private lemma parityQuotientMatrix_apply (N : ℕ) (p : Fin N → ℕ) (m n : Fin N) :
    parityQuotientMatrix N p m n =
      if m = n then if Even m.1 then ((p m - 1 : ℕ) : ℝ) else -((p m - 1 : ℕ) : ℝ)
      else if Even (max m.1 n.1) then (p n : ℝ) else -(p n : ℝ) := by
  rw [parityQuotientMatrix, Matrix.shiftedBlockEquitableQuotient_apply]
  by_cases hmn : m = n
  · subst hmn; by_cases hm : Even m.1 <;> simp [hm]
  · by_cases hmax : Even (max m.1 n.1) <;> simp [hmn, hmax]

private lemma parityQuotientMatrix_apply_lt {N : ℕ} (p : Fin N → ℕ) {m n : Fin N} (hmn : m < n) :
    parityQuotientMatrix N p m n = if Even n.1 then (p n : ℝ) else -(p n : ℝ) := by
  rw [parityQuotientMatrix_apply]; simp [hmn.ne, max_eq_right (le_of_lt (Fin.lt_def.mp hmn))]

private lemma parityQuotientMatrix_apply_gt {N : ℕ} (p : Fin N → ℕ) {m n : Fin N} (hnm : n < m) :
    parityQuotientMatrix N p m n = if Even m.1 then (p n : ℝ) else -(p n : ℝ) := by
  rw [parityQuotientMatrix_apply]; simp [hnm.ne', max_eq_left (le_of_lt (Fin.lt_def.mp hnm))]

private lemma parityQuotientMatrix_apply_diag {N : ℕ} {p : Fin N → ℕ}
    (hp : ∀ j, 1 ≤ p j) (m : Fin N) :
    parityQuotientMatrix N p m m = if Even m.1 then (p m : ℝ) - 1 else 1 - (p m : ℝ) := by
  rw [parityQuotientMatrix_apply]; have hm := hp m
  by_cases hev : Even m.1 <;> simp [hev, Nat.cast_sub hm]

private lemma parityQuotientMatrix_count_roots_eq_finrank_ker {N : ℕ} {p : Fin N → ℕ}
    (hp : ∀ j, 1 ≤ p j) (lam : ℝ) :
    (parityQuotientMatrix N p).charpoly.roots.count lam =
      Module.finrank ℝ
        (LinearMap.ker ((parityQuotientMatrix N p).mulVecLin - lam • LinearMap.id)) := by
  classical
  let π : (Σ m : Fin N, Fin (p m)) → Fin N := Sigma.fst
  have hπ : Function.Surjective π := fun m ↦ ⟨⟨m, ⟨0, hp m⟩⟩, rfl⟩
  have heq : Matrix.IsEquitablePartition π (parityQuotientMatrix N p)
      (parityBlockSeidelMatrix N p) :=
    Matrix.isEquitablePartition_shiftedBlockEquitableMatrix p (fun _ ↦ (0 : ℝ))
      (fun m ↦ if Even m.1 then 1 else -1) _
  have hBs : (parityBlockSeidelMatrix N p).IsHermitian :=
    Matrix.isHermitian_shiftedBlockEquitableMatrix _ _ _ (by ext m₁ m₂; simp [max_comm])
  let Qsym := Matrix.symmetrizedEquitableQuotient π (parityQuotientMatrix N p)
  have hQsym : Qsym.IsHermitian := heq.isHermitian_symmetrizedEquitableQuotient hBs
  let c : Fin N → ℝ := fun m ↦
    Real.sqrt ((Finset.univ.filter fun j : Σ n : Fin N, Fin (p n) ↦ π j = m).card : ℝ)
  have hc_pos : ∀ m : Fin N, 0 < c m := fun m ↦ Real.sqrt_pos.mpr <| Nat.cast_pos.mpr <|
    Finset.card_pos.mpr ⟨⟨m, ⟨0, hp m⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hQsym_mulVec (x : Fin N → ℝ) (a : Fin N) :
      (Qsym *ᵥ fun m ↦ c m * x m) a = c a * (parityQuotientMatrix N p *ᵥ x) a := by
    simp only [Matrix.mulVec, dotProduct, Qsym, Matrix.symmetrizedEquitableQuotient_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change c a * parityQuotientMatrix N p a b / c b * (c b * x b) = _
    rw [← mul_assoc, div_mul_cancel₀ _ (hc_pos b).ne']; ring
  have hQ_mulVec (y : Fin N → ℝ) (a : Fin N) :
      (parityQuotientMatrix N p *ᵥ fun m ↦ (c m)⁻¹ * y m) a = (c a)⁻¹ * (Qsym *ᵥ y) a := by
    simp only [Matrix.mulVec, dotProduct, Qsym, Matrix.symmetrizedEquitableQuotient_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change parityQuotientMatrix N p a b * ((c b)⁻¹ * y b) =
      (c a)⁻¹ * (c a * parityQuotientMatrix N p a b / c b * y b)
    field_simp [(hc_pos a).ne', (hc_pos b).ne']
  let e : LinearMap.ker ((parityQuotientMatrix N p).mulVecLin - lam • LinearMap.id) ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin Qsym) lam :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 (fun m ↦ c m * x.1 m), by
        rw [Module.End.mem_eigenspace_iff]
        have hx : parityQuotientMatrix N p *ᵥ x.1 = lam • x.1 :=
          sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
        apply WithLp.ofLp_injective 2; ext a
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hQsym_mulVec, hx]; ring⟩
      invFun := fun w ↦ ⟨fun m ↦ (c m)⁻¹ * w.1.ofLp m, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Matrix.mulVecLin_apply, sub_eq_zero]
        have hwa := congrFun (congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2))
        ext a; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] at hwa
        simp [hQ_mulVec, hwa a]; ring⟩
      map_add' := fun _ _ ↦ by ext a; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext a; simp [mul_left_comm]
      left_inv := fun x ↦ by ext a; simp [(hc_pos a).ne']
      right_inv := fun w ↦ Subtype.ext <| WithLp.ofLp_injective 2 <|
        funext fun a ↦ by simp [(hc_pos a).ne'] }
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQsym
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin N)) lam
  rw [← Matrix.charpoly_symmetrizedEquitableQuotient hπ (parityQuotientMatrix N p),
    hQsym.roots_charpoly_eq_eigenvalues₀, Multiset.count_map, e.finrank_eq, ← hcard,
    Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card <| Multiset.filter_congr fun i _ ↦ by
    simp [Matrix.IsHermitian.eigenvalues₀, eq_comm]

private lemma parityQuotientMatrix_row_sub_add_two {N : ℕ} {p : Fin N → ℕ}
    {X : Fin N → ℝ} {lam : ℝ} (hX : parityQuotientMatrix N p *ᵥ X = lam • X)
    {m : ℕ} (hm : m + 2 < N) :
    let r₁ : Fin N := ⟨m, by omega⟩; let r₂ : Fin N := ⟨m + 1, by omega⟩
    let r₃ : Fin N := ⟨m + 2, hm⟩
    (parityQuotientMatrix N p r₁ r₁ - parityQuotientMatrix N p r₃ r₁) * X r₁ +
        (parityQuotientMatrix N p r₁ r₂ - parityQuotientMatrix N p r₃ r₂) * X r₂ +
        (parityQuotientMatrix N p r₁ r₃ - parityQuotientMatrix N p r₃ r₃) * X r₃ =
      lam * (X r₁ - X r₃) := by
  intro r₁ r₂ r₃
  have h12 : r₁ < r₂ := Nat.lt_succ_self m; have h23 : r₂ < r₃ := Nat.lt_succ_self (m + 1)
  have h13 : r₁ < r₃ := lt_trans h12 h23
  have hev : Even r₁.1 ↔ Even r₃.1 := by dsimp [r₁, r₃]; simp [Nat.even_add]
  have hdiff : ∑ n : Fin N,
      (parityQuotientMatrix N p r₁ n - parityQuotientMatrix N p r₃ n) * X n =
      lam * (X r₁ - X r₃) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    change (parityQuotientMatrix N p *ᵥ X) r₁ - (parityQuotientMatrix N p *ᵥ X) r₃ = _
    rw [congrFun hX r₁, congrFun hX r₃]; simp; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₃),
    ← Finset.add_sum_erase (Finset.univ.erase r₃) _
      (Finset.mem_erase.mpr ⟨h23.ne, Finset.mem_univ _⟩),
    ← Finset.add_sum_erase ((Finset.univ.erase r₃).erase r₂) _
      (Finset.mem_erase.mpr ⟨h12.ne, Finset.mem_erase.mpr ⟨h13.ne, Finset.mem_univ _⟩⟩)] at hdiff
  have hzero : ∑ n ∈ ((Finset.univ.erase r₃).erase r₂).erase r₁,
      (parityQuotientMatrix N p r₁ n - parityQuotientMatrix N p r₃ n) * X n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hv1 : n.1 ≠ m := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
      have hv2 : n.1 ≠ m + 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
      have hv3 : n.1 ≠ m + 2 := Fin.val_ne_of_ne
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).2).1
      rcases (by omega : n.1 < m ∨ m + 2 < n.1) with hlt1 | hgt3
      · rw [parityQuotientMatrix_apply_gt p (show n < r₁ from hlt1),
          parityQuotientMatrix_apply_gt p (lt_trans hlt1 h13)]
        by_cases hr1 : Even r₁.1 <;> [simp [hr1, hev.mp hr1]; simp [hr1, mt hev.mpr hr1]]
      · rw [parityQuotientMatrix_apply_lt p (lt_trans h13 (show r₃ < n from hgt3)),
          parityQuotientMatrix_apply_lt p (show r₃ < n from hgt3), sub_self, zero_mul]
  rw [hzero, add_zero] at hdiff; linarith

private lemma parityQuotientMatrix_row_even_sub_next_even {N : ℕ} {p : Fin N → ℕ}
    (hp : ∀ j, 1 ≤ p j) {X : Fin N → ℝ} {lam : ℝ}
    (hX : parityQuotientMatrix N p *ᵥ X = lam • X) {q : ℕ} (hq : 2 * q + 2 < N) :
    -X ⟨2 * q, by omega⟩ - 2 * (p ⟨2 * q + 1, by omega⟩ : ℝ) * X ⟨2 * q + 1, by omega⟩ +
        X ⟨2 * (q + 1), by omega⟩ =
      lam * (X ⟨2 * q, by omega⟩ - X ⟨2 * (q + 1), by omega⟩) := by
  have hrow := parityQuotientMatrix_row_sub_add_two hX (m := 2 * q) hq; dsimp only at hrow
  rw [parityQuotientMatrix_apply_diag hp, parityQuotientMatrix_apply_gt p (by simp),
    parityQuotientMatrix_apply_lt p (by simp), parityQuotientMatrix_apply_gt p (by simp),
    parityQuotientMatrix_apply_lt p (by simp), parityQuotientMatrix_apply_diag hp] at hrow
  simp only [show Even (⟨2 * q, by omega⟩ : Fin N).1 from ⟨q, by dsimp; omega⟩,
    Nat.not_even_two_mul_add_one q,
    show Even (⟨2 * q + 2, hq⟩ : Fin N).1 from ⟨q + 1, by dsimp; omega⟩, ↓reduceIte] at hrow
  rw [← (Fin.ext (by dsimp; omega) : (⟨2 * q + 2, hq⟩ : Fin N) = ⟨2 * (q + 1), by omega⟩)]
  linarith

private lemma parityQuotientMatrix_row_odd_sub_next_odd {N : ℕ} {p : Fin N → ℕ}
    (hp : ∀ j, 1 ≤ p j) {X : Fin N → ℝ} {lam : ℝ}
    (hX : parityQuotientMatrix N p *ᵥ X = lam • X) {q : ℕ} (hq : 2 * q + 3 < N) :
    X ⟨2 * q + 1, by omega⟩ + 2 * (p ⟨2 * (q + 1), by omega⟩ : ℝ) * X ⟨2 * (q + 1), by omega⟩ -
        X ⟨2 * (q + 1) + 1, by omega⟩ =
      lam * (X ⟨2 * q + 1, by omega⟩ - X ⟨2 * (q + 1) + 1, by omega⟩) := by
  have hrow := parityQuotientMatrix_row_sub_add_two hX (m := 2 * q + 1) hq; dsimp only at hrow
  have hr2 : (⟨2 * q + 1 + 1, by omega⟩ : Fin N) = ⟨2 * (q + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hr3 : (⟨2 * q + 1 + 2, hq⟩ : Fin N) = ⟨2 * (q + 1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hno3 : ¬ Even (2 * q + 1 + 2) := Nat.not_even_iff_odd.mpr ⟨q + 1, by omega⟩
  rw [parityQuotientMatrix_apply_diag hp, parityQuotientMatrix_apply_gt p (by simp),
    parityQuotientMatrix_apply_lt p (by simp), parityQuotientMatrix_apply_gt p (by simp),
    parityQuotientMatrix_apply_lt p (by simp), parityQuotientMatrix_apply_diag hp] at hrow
  simp only [Nat.not_even_two_mul_add_one q,
    show Even (⟨2 * q + 1 + 1, by omega⟩ : Fin N).1 from ⟨q + 1, by dsimp; omega⟩,
    hno3, ↓reduceIte] at hrow
  rw [← hr2, ← hr3]; linarith

private lemma parityQuotientMatrix_row_pair_sum {N : ℕ} {p : Fin N → ℕ}
    {X : Fin N → ℝ} {lam : ℝ} (hX : parityQuotientMatrix N p *ᵥ X = lam • X)
    {r₁ r₂ : Fin N} (h12 : r₁ < r₂) (c : ℝ) :
    (parityQuotientMatrix N p r₁ r₁ + c * parityQuotientMatrix N p r₂ r₁) * X r₁ +
        (parityQuotientMatrix N p r₁ r₂ + c * parityQuotientMatrix N p r₂ r₂) * X r₂ +
        ∑ n ∈ (Finset.univ.erase r₂).erase r₁,
          (parityQuotientMatrix N p r₁ n + c * parityQuotientMatrix N p r₂ n) * X n =
      lam * (X r₁ + c * X r₂) := by
  have hsum : ∑ n : Fin N,
      (parityQuotientMatrix N p r₁ n + c * parityQuotientMatrix N p r₂ n) * X n =
      lam * (X r₁ + c * X r₂) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (parityQuotientMatrix N p *ᵥ X) r₁ + c * (parityQuotientMatrix N p *ᵥ X) r₂ = _
    rw [congrFun hX r₁, congrFun hX r₂]; simp; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₂), ← Finset.add_sum_erase
    (Finset.univ.erase r₂) _ (Finset.mem_erase.mpr ⟨h12.ne, Finset.mem_univ _⟩)] at hsum
  linarith

private lemma parityQuotientMatrix_row_even_sub_odd_of_prefix_zero {N : ℕ} {p : Fin N → ℕ}
    (hp : ∀ j, 1 ≤ p j) {X : Fin N → ℝ} {lam : ℝ}
    (hX : parityQuotientMatrix N p *ᵥ X = lam • X) {q : ℕ} (hq : 2 * q + 1 < N)
    (hpre : ∀ n : Fin N, n.1 < 2 * q → X n = 0) :
    (2 * (p ⟨2 * q, by omega⟩ : ℝ) - 1) * X ⟨2 * q, by omega⟩ - X ⟨2 * q + 1, hq⟩ =
      lam * (X ⟨2 * q, by omega⟩ - X ⟨2 * q + 1, hq⟩) := by
  let r₁ : Fin N := ⟨2 * q, by omega⟩; let r₂ : Fin N := ⟨2 * q + 1, hq⟩
  have h12 : r₁ < r₂ := Nat.lt_succ_self (2 * q)
  have hno2 : ¬ Even r₂.1 := Nat.not_even_two_mul_add_one q
  have hpair := parityQuotientMatrix_row_pair_sum hX h12 (-1)
  have hzero : ∑ n ∈ (Finset.univ.erase r₂).erase r₁,
      (parityQuotientMatrix N p r₁ n + (-1) * parityQuotientMatrix N p r₂ n) * X n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hv1 : n.1 ≠ 2 * q := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
      have hv2 : n.1 ≠ 2 * q + 1 :=
        Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
      rcases (by omega : n.1 < 2 * q ∨ 2 * q + 1 < n.1) with hn_lt | h2n
      · rw [hpre n hn_lt, mul_zero]
      · rw [parityQuotientMatrix_apply_lt p (lt_trans h12 (show r₂ < n from h2n)),
          parityQuotientMatrix_apply_lt p (show r₂ < n from h2n)]; ring
  rw [hzero, add_zero, parityQuotientMatrix_apply_diag hp r₁,
    parityQuotientMatrix_apply_gt p h12, parityQuotientMatrix_apply_lt p h12,
    parityQuotientMatrix_apply_diag hp r₂] at hpair
  simp only [show Even r₁.1 from ⟨q, by dsimp [r₁]; omega⟩, hno2, ↓reduceIte] at hpair; linarith

private lemma parityQuotientMatrix_row_even_add_odd_of_suffix_zero {N : ℕ} {p : Fin N → ℕ}
    (hp : ∀ j, 1 ≤ p j) {X : Fin N → ℝ} {lam : ℝ}
    (hX : parityQuotientMatrix N p *ᵥ X = lam • X) {q : ℕ} (hq : 2 * q + 1 < N)
    (hpost : ∀ n : Fin N, 2 * q + 1 < n.1 → X n = 0) :
    -X ⟨2 * q, by omega⟩ + (1 - 2 * (p ⟨2 * q + 1, hq⟩ : ℝ)) * X ⟨2 * q + 1, hq⟩ =
      lam * (X ⟨2 * q, by omega⟩ + X ⟨2 * q + 1, hq⟩) := by
  let r₁ : Fin N := ⟨2 * q, by omega⟩; let r₂ : Fin N := ⟨2 * q + 1, hq⟩
  have h12 : r₁ < r₂ := Nat.lt_succ_self (2 * q)
  have he1 : Even r₁.1 := ⟨q, by dsimp [r₁]; omega⟩
  have hno2 : ¬ Even r₂.1 := Nat.not_even_two_mul_add_one q
  have hpair := parityQuotientMatrix_row_pair_sum hX h12 1
  have hzero : ∑ n ∈ (Finset.univ.erase r₂).erase r₁,
      (parityQuotientMatrix N p r₁ n + 1 * parityQuotientMatrix N p r₂ n) * X n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hv1 : n.1 ≠ 2 * q := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
      have hv2 : n.1 ≠ 2 * q + 1 :=
        Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
      rcases (by omega : n.1 < 2 * q ∨ 2 * q + 1 < n.1) with hn_lt | h2n
      · rw [parityQuotientMatrix_apply_gt p (show n < r₁ from hn_lt),
          parityQuotientMatrix_apply_gt p (lt_trans (show n < r₁ from hn_lt) h12)]
        simp [he1, hno2]
      · rw [hpost n h2n, mul_zero]
  rw [hzero, add_zero, parityQuotientMatrix_apply_diag hp r₁,
    parityQuotientMatrix_apply_gt p h12, parityQuotientMatrix_apply_lt p h12,
    parityQuotientMatrix_apply_diag hp r₂] at hpair
  simp only [he1, hno2, ↓reduceIte] at hpair; linarith

private lemma eq_zero_of_nat_mul_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (h : (n : ℝ) * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (by omega : n ≠ 0))

private lemma parityQuotientMatrix_odd_not_isRoot_neg_one {k : ℕ}
    {p : Fin (2 * k + 1) → ℕ} (hp : ∀ j, 1 ≤ p j) :
    ¬ (parityQuotientMatrix (2 * k + 1) p).charpoly.IsRoot (-1) := by
  rw [← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Multiset.count_pos,
    parityQuotientMatrix_count_roots_eq_finrank_ker hp]
  have hzero : ∀ X : Fin (2 * k + 1) → ℝ,
      parityQuotientMatrix (2 * k + 1) p *ᵥ X = (-1 : ℝ) • X → X = 0 := by
    intro X hX
    have hodd : ∀ q : ℕ, ∀ (hq : q < k), X ⟨2 * q + 1, by omega⟩ = 0 := fun q hq ↦ by
      have hrow := parityQuotientMatrix_row_even_sub_next_even hp hX (q := q) (by omega)
      exact eq_zero_of_nat_mul_eq_zero (hp _) (by linarith)
    have heven : ∀ q : ℕ, ∀ (hq : q < k), X ⟨2 * q, by omega⟩ = 0 := by
      intro q; induction q using Nat.strongRecOn with
      | ind q ih =>
        intro hq
        have hpre : ∀ n : Fin (2 * k + 1), n.1 < 2 * q → X n = 0 := fun n hn ↦ by
          have hn_lt := n.isLt
          rcases Nat.even_or_odd n.1 with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * r, by omega⟩) ▸ ih r (by omega) (by omega)
          · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * r + 1, by omega⟩) ▸ hodd r (by omega)
        have hrow := parityQuotientMatrix_row_even_sub_odd_of_prefix_zero hp hX
          (q := q) (by omega) hpre
        rw [hodd q hq] at hrow
        exact eq_zero_of_nat_mul_eq_zero (hp _) (by linarith)
    have hlt_zero : ∀ n : Fin (2 * k + 1), n.1 < 2 * k → X n = 0 := fun n hn ↦ by
      rcases Nat.even_or_odd n.1 with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * r, by omega⟩) ▸ heven r (by omega)
      · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * r + 1, by omega⟩) ▸ hodd r (by omega)
    let rLast : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
    have hlast : X rLast = 0 := by
      have hrow := congrFun hX rLast
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul] at hrow
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast)] at hrow
      have hsum0 : ∑ n ∈ Finset.univ.erase rLast,
          parityQuotientMatrix (2 * k + 1) p rLast n * X n = 0 := Finset.sum_eq_zero fun n hn ↦ by
        have hne : n.1 ≠ 2 * k := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
        rw [hlt_zero n (by have := n.isLt; omega), mul_zero]
      rw [hsum0, add_zero, parityQuotientMatrix_apply_diag hp rLast] at hrow
      simp only [show Even rLast.1 from ⟨k, by dsimp [rLast]; omega⟩, ↓reduceIte] at hrow
      exact eq_zero_of_nat_mul_eq_zero (hp rLast) (by linarith)
    ext n; rcases (by have := n.isLt; omega : n.1 < 2 * k ∨ n.1 = 2 * k) with hn | hn
    · exact hlt_zero n hn
    · exact (Fin.ext hn : n = rLast) ▸ hlast
  have hker : LinearMap.ker ((parityQuotientMatrix (2 * k + 1) p).mulVecLin -
      (-1 : ℝ) • LinearMap.id) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ hzero x (sub_eq_zero.mp (LinearMap.mem_ker.mp hx))
  rw [hker, finrank_bot]; omega

private lemma parityQuotientMatrix_odd_count_roots_pos_one_le_one {k : ℕ} (hk : 1 ≤ k)
    {p : Fin (2 * k + 1) → ℕ} (hp : ∀ j, 1 ≤ p j) (hm : 2 ≤ p ⟨2 * k, by omega⟩) :
    (parityQuotientMatrix (2 * k + 1) p).charpoly.roots.count 1 ≤ 1 := by
  rw [parityQuotientMatrix_count_roots_eq_finrank_ker hp]
  let eval1 : LinearMap.ker ((parityQuotientMatrix (2 * k + 1) p).mulVecLin -
      (1 : ℝ) • LinearMap.id) →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X.1 ⟨1, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective eval1 := by
    rw [injective_iff_map_eq_zero]; intro X hX1
    have hX := sub_eq_zero.mp (LinearMap.mem_ker.mp X.2)
    have hX1' : X.1 ⟨1, by omega⟩ = 0 := hX1
    have hge2_even : ∀ r : ℕ, 1 ≤ r → ∀ (hrk : r ≤ k), X.1 ⟨2 * r, by omega⟩ = 0 := by
      intro r hr1 hrk
      rcases lt_or_eq_of_le hrk with hlt | hrk_eq
      · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
        have hrow := parityQuotientMatrix_row_odd_sub_next_odd hp hX (q := q) (by omega)
        exact eq_zero_of_nat_mul_eq_zero (hp _) (by linarith)
      · subst hrk_eq
        let r₁ : Fin (2 * r + 1) := ⟨2 * r - 1, by omega⟩
        let r₂ : Fin (2 * r + 1) := ⟨2 * r, by omega⟩
        have h12 : r₁ < r₂ := by change r₁.1 < r₂.1; dsimp [r₁, r₂]; omega
        have hpair := parityQuotientMatrix_row_pair_sum hX h12 1
        have hr1_no : ¬ Even r₁.1 := Nat.not_even_iff_odd.mpr ⟨r - 1, by dsimp [r₁]; omega⟩
        have hr2_ev : Even r₂.1 := ⟨r, by dsimp [r₂]; omega⟩
        have hzero : ∑ n ∈ (Finset.univ.erase r₂).erase r₁,
            (parityQuotientMatrix (2 * r + 1) p r₁ n +
              1 * parityQuotientMatrix (2 * r + 1) p r₂ n) * X.1 n = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            have hv1 : n.1 ≠ 2 * r - 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
            have hv2 : n.1 ≠ 2 * r :=
              Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
            have hnr₁ : n < r₁ := by have := n.isLt; change n.1 < r₁.1; dsimp [r₁]; omega
            rw [parityQuotientMatrix_apply_gt p hnr₁,
              parityQuotientMatrix_apply_gt p (lt_trans hnr₁ h12)]; simp [hr1_no, hr2_ev]
        rw [hzero, add_zero, parityQuotientMatrix_apply_diag hp r₁,
          parityQuotientMatrix_apply_gt p h12, parityQuotientMatrix_apply_lt p h12,
          parityQuotientMatrix_apply_diag hp r₂] at hpair
        simp only [hr1_no, hr2_ev, ↓reduceIte] at hpair
        have h2m : (2 * (p r₂ : ℝ) - 2) ≠ 0 := by
          have hm' : (2 : ℝ) ≤ (p r₂ : ℝ) := by exact_mod_cast hm
          linarith
        exact (mul_eq_zero.mp (by linarith :
          (2 * (p r₂ : ℝ) - 2) * X.1 r₂ = 0)).resolve_left h2m
    have hodd_desc : ∀ d : ℕ, ∀ (hd : d < k - 1),
        X.1 ⟨2 * (k - 1 - d) + 1, by omega⟩ = 0 := by
      intro d; induction d using Nat.strongRecOn with
      | ind d ih =>
        intro hd; let q : ℕ := k - 1 - d
        have hpost : ∀ n : Fin (2 * k + 1), 2 * q + 1 < n.1 → X.1 n = 0 := fun n hn ↦ by
          have hn_lt := n.isLt
          rcases Nat.even_or_odd n.1 with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * r, by omega⟩) ▸
              hge2_even r (by omega) (by omega)
          · let d' : ℕ := k - 1 - r
            exact (Fin.ext (by dsimp [d']; omega) : n = ⟨2 * (k - 1 - d') + 1, by omega⟩) ▸
              ih d' (by dsimp [d', q]; omega) (by dsimp [d']; omega)
        have hrow := parityQuotientMatrix_row_even_add_odd_of_suffix_zero hp hX
          (q := q) (by omega) hpost
        rw [hge2_even q (by omega) (by omega)] at hrow
        exact eq_zero_of_nat_mul_eq_zero (hp _) (by linarith)
    have hge2 : ∀ n : Fin (2 * k + 1), 2 ≤ n.1 → X.1 n = 0 := fun n hn ↦ by
      have hn_lt := n.isLt
      rcases Nat.even_or_odd n.1 with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * r, by omega⟩) ▸
          hge2_even r (by omega) (by omega)
      · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * (k - 1 - (k - 1 - r)) + 1, by omega⟩) ▸
          hodd_desc (k - 1 - r) (by omega)
    have hX0 : X.1 ⟨0, by omega⟩ = 0 := by
      have hrow := parityQuotientMatrix_row_even_add_odd_of_suffix_zero hp hX
        (q := 0) (by omega) fun n hn ↦ hge2 n (by omega)
      rw [hX1'] at hrow; linarith
    ext n; rcases (by omega : n.1 = 0 ∨ n.1 = 1 ∨ 2 ≤ n.1) with hn | hn | hn
    · exact (Fin.ext hn : n = ⟨0, by omega⟩) ▸ hX0
    · exact (Fin.ext hn : n = ⟨1, by omega⟩) ▸ hX1'
    · exact hge2 n hn
  simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj

private lemma parityQuotientMatrix_odd_count_roots_le_one {k : ℕ} (hk : 1 ≤ k)
    {p : Fin (2 * k + 1) → ℕ} (hp : ∀ j, 1 ≤ p j) (hm : 2 ≤ p ⟨2 * k, by omega⟩) (lam : ℝ) :
    (parityQuotientMatrix (2 * k + 1) p).charpoly.roots.count lam ≤ 1 := by
  by_cases hneg : lam = -1
  · subst hneg; by_contra hgt
    have hpos : 0 < (parityQuotientMatrix (2 * k + 1) p).charpoly.roots.count (-1) := by omega
    rw [Multiset.count_pos, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] at hpos
    exact parityQuotientMatrix_odd_not_isRoot_neg_one hp hpos
  · by_cases hpos : lam = 1
    · subst hpos; exact parityQuotientMatrix_odd_count_roots_pos_one_le_one hk hp hm
    · rw [parityQuotientMatrix_count_roots_eq_finrank_ker hp]
      let eval0 : LinearMap.ker ((parityQuotientMatrix (2 * k + 1) p).mulVecLin -
          lam • LinearMap.id) →ₗ[ℝ] ℝ :=
        { toFun := fun X ↦ X.1 ⟨0, by omega⟩, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective eval0 := by
        rw [injective_iff_map_eq_zero]; intro X hX0
        have hX := sub_eq_zero.mp (LinearMap.mem_ker.mp X.2)
        have hcoord : ∀ r : ℕ, ∀ (hr : r < 2 * k + 1), X.1 ⟨r, hr⟩ = 0 := by
          intro r; induction r using Nat.strongRecOn with
          | ind r ih =>
            intro hr; rcases r with _ | r'
            · exact hX0
            · have hpre : ∀ n : Fin (2 * k + 1), n.1 < r' + 1 → X.1 n = 0 := fun n hn ↦
                (Fin.ext rfl : n = ⟨n.1, n.isLt⟩) ▸ ih n.1 hn n.isLt
              rcases Nat.even_or_odd (r' + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
              · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
                have hrow := parityQuotientMatrix_row_even_sub_next_even hp hX (q := q') (by omega)
                rw [hpre ⟨2 * q', by omega⟩ (by dsimp; omega),
                  hpre ⟨2 * q' + 1, by omega⟩ (by dsimp; omega)] at hrow
                exact (Fin.ext (by dsimp; omega) :
                  (⟨r' + 1, hr⟩ : Fin (2 * k + 1)) = ⟨2 * (q' + 1), by omega⟩) ▸
                  (mul_eq_zero.mp (by linarith :
                    (lam + 1) * X.1 ⟨2 * (q' + 1), by omega⟩ = 0)).resolve_left
                    (fun h ↦ hneg (by linarith))
              · have hrow := parityQuotientMatrix_row_even_sub_odd_of_prefix_zero hp hX
                  (q := q) (by omega) fun n hn ↦ hpre n (by omega)
                rw [hpre ⟨2 * q, by omega⟩ (by dsimp; omega)] at hrow
                exact (Fin.ext (by dsimp; omega) :
                  (⟨r' + 1, hr⟩ : Fin (2 * k + 1)) = ⟨2 * q + 1, by omega⟩) ▸
                  (mul_eq_zero.mp (by linarith :
                    (lam - 1) * X.1 ⟨2 * q + 1, by omega⟩ = 0)).resolve_left
                    (sub_ne_zero.mpr hpos)
        ext n; exact hcoord n.1 n.isLt
      simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj

private lemma sigma_fin_eq {α : Type*} {p : α → ℕ} {a b : α} (hab : a = b)
    {x : Fin (p a)} {y : Fin (p b)} (hxy : (x : ℕ) = (y : ℕ)) :
    (⟨a, x⟩ : Σ i, Fin (p i)) = ⟨b, y⟩ := by
  subst hab; congr 1; exact Fin.ext hxy

private lemma card_seidelDistinctEigenvalues_append_replicate_false {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {m : ℕ} (hm : 2 ≤ m) :
    4 ≤ (seidelDistinctEigenvalues
      (creationThresholdGraph (blockBinaryString s t ++ List.replicate m false))).card := by
  let b := blockBinaryString s t ++ List.replicate m false
  let p : Fin (2 * k + 1) → ℕ :=
    fun j ↦ if h : j.1 < 2 * k then blockPartSize s t ⟨j.1, h⟩ else m
  have hp_lt (j : Fin (2 * k)) : p j.castSucc = blockPartSize s t j := by simp [p, j.isLt]
  have hp_last : p ⟨2 * k, by omega⟩ = m := by simp [p]
  have hp_ge1 : ∀ j, 1 ≤ p j := fun j ↦ by
    by_cases hj : j.1 < 2 * k <;> simp only [p, hj, ↓reduceDIte]
    · exact one_le_blockPartSize hs ht _
    · omega
  let ePart : (Σ j : Fin (2 * k + 1), Fin (p j)) ≃
      (Σ j : Fin (2 * k), Fin (blockPartSize s t j)) ⊕ Fin m :=
    { toFun := fun u ↦ if h : u.1.1 < 2 * k then
          .inl ⟨⟨u.1.1, h⟩, u.2.cast (by simp [p, h])⟩
        else .inr (u.2.cast (by simp [p, h]))
      invFun := Sum.elim (fun u ↦ ⟨u.1.castSucc, u.2.cast (hp_lt u.1).symm⟩)
        (fun a ↦ ⟨⟨2 * k, by omega⟩, a.cast hp_last.symm⟩)
      left_inv := fun ⟨j, a⟩ ↦ by
        by_cases hj : j.1 < 2 * k
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]; exact sigma_fin_eq (Fin.ext rfl) rfl
        · have hj_eq : j.1 = 2 * k := by have := j.isLt; omega
          simp only [hj, ↓reduceDIte, Sum.elim_inr]; exact sigma_fin_eq (Fin.ext hj_eq.symm) rfl
      right_inv := by
        rintro (⟨⟨j, hj⟩, a⟩ | a)
        · simp only [Sum.elim_inl, Fin.val_castSucc, hj, ↓reduceDIte]; rfl
        · simp only [Sum.elim_inr, lt_self_iff_false, ↓reduceDIte, Sum.inr.injEq]
          exact Fin.ext rfl }
  have hlen : (blockBinaryString s t).length + m = b.length := by
    simp [b, List.length_append, List.length_replicate]
  let eBlk : (Σ j : Fin (2 * k + 1), Fin (p j)) ≃ Fin b.length :=
    ePart.trans ((Equiv.sumCongr (blockSigmaEquiv s t) (Equiv.refl (Fin m))).trans
      (finSumFinEquiv.trans (finCongr hlen)))
  have hle_fst {u v : Σ j : Fin (2 * k + 1), Fin (p j)} (h : eBlk u < eBlk v) : u.1 ≤ v.1 := by
    change (eBlk u : ℕ) < (eBlk v : ℕ) at h
    by_cases hu : u.1.1 < 2 * k <;> by_cases hv : v.1.1 < 2 * k
    · have h1 : (eBlk u : ℕ) =
          (blockSigmaEquiv s t ⟨⟨u.1.1, hu⟩, u.2.cast (by simp [p, hu])⟩ : ℕ) := by
        simp [eBlk, ePart, hu]
      have h2 : (eBlk v : ℕ) =
          (blockSigmaEquiv s t ⟨⟨v.1.1, hv⟩, v.2.cast (by simp [p, hv])⟩ : ℕ) := by
        simp [eBlk, ePart, hv]
      rw [h1, h2] at h
      rcases (blockSigmaEquiv_lt_iff s t _ _).mp (show blockSigmaEquiv s t _ <
          blockSigmaEquiv s t _ from h) with h1' | ⟨h1', _⟩
      · exact le_of_lt h1'
      · exact le_of_eq (Fin.ext (congrArg (fun x : Fin (2 * k) ↦ (x : ℕ)) h1'))
    · have := v.1.isLt; change u.1.1 ≤ v.1.1; omega
    · have h1 : (eBlk u : ℕ) = (blockBinaryString s t).length + u.2.1 := by
        simp [eBlk, ePart, hu]
      have h2 : (eBlk v : ℕ) =
          (blockSigmaEquiv s t ⟨⟨v.1.1, hv⟩, v.2.cast (by simp [p, hv])⟩ : ℕ) := by
        simp [eBlk, ePart, hv]
      have hlt2 : (eBlk v : ℕ) < (blockBinaryString s t).length := by rw [h2]; exact Fin.isLt _
      omega
    · have := u.1.isLt; have := v.1.isLt; change u.1.1 ≤ v.1.1; omega
  have hbit (u : Σ j : Fin (2 * k + 1), Fin (p j)) :
      b[(eBlk u).1]'(eBlk u).isLt = decide (Odd u.1.1) := by
    by_cases hu : u.1.1 < 2 * k
    · let u' : Σ j : Fin (2 * k), Fin (blockPartSize s t j) :=
        ⟨⟨u.1.1, hu⟩, u.2.cast (by simp [p, hu])⟩
      have hidx : (eBlk u).1 = (blockSigmaEquiv s t u').1 := by simp [eBlk, ePart, hu, u']
      have hget : b[(eBlk u).1]'(eBlk u).isLt =
          (blockBinaryString s t)[(blockSigmaEquiv s t u').1]'(blockSigmaEquiv s t u').isLt := by
        simp_rw [hidx]; exact List.getElem_append_left (blockSigmaEquiv s t u').isLt
      rw [hget, getElem_blockBinaryString_blockSigmaEquiv]
    · have hu_eq : u.1.1 = 2 * k := by have := u.1.isLt; omega
      have hidx : (eBlk u).1 = (blockBinaryString s t).length + u.2.1 := by
        simp [eBlk, ePart, hu]
      have h2 : u.2.1 < (List.replicate m false).length := by
        rw [List.length_replicate]; simpa [p, hu] using u.2.isLt
      have hget : b[(eBlk u).1]'(eBlk u).isLt = (List.replicate m false)[u.2.1]'h2 := by
        simp_rw [hidx, b]; rw [List.getElem_append_right (Nat.le_add_right _ _)]
        congr 1; omega
      rw [hget, List.getElem_replicate, hu_eq]; simp
  have hre : ((creationThresholdGraph b).seidelMatrix ℝ).submatrix eBlk eBlk =
      parityBlockSeidelMatrix (2 * k + 1) p := by
    ext u v; rw [Matrix.submatrix_apply, parityBlockSeidelMatrix_apply]
    rcases eq_or_ne u v with rfl | huv
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
      have hlt_sub : ∀ {a b' : Σ j : Fin (2 * k + 1), Fin (p j)}, eBlk a < eBlk b' →
          (creationThresholdGraph b).seidelMatrix ℝ (eBlk a) (eBlk b') =
            if Even (max a.1.1 b'.1.1) then 1 else -1 := fun {a b'} hab ↦ by
        rw [seidelMatrix_creationThresholdGraph_apply_lt _ _ hab,
          max_eq_right (show a.1.1 ≤ b'.1.1 from hle_fst hab),
          seidelCreationBeta_of_lt _ (eBlk b').isLt, hbit]
        by_cases hb' : Even b'.1.1
        · simp [hb', Nat.not_odd_iff_even.mpr hb']
        · simp [hb', Nat.not_even_iff_odd.mp hb']
      rcases lt_trichotomy (eBlk u) (eBlk v) with hlt | heq | hgt
      · exact hlt_sub hlt
      · exact absurd (eBlk.injective heq) huv
      · rw [((creationThresholdGraph b).isSymm_seidelMatrix ℝ).apply, hlt_sub hgt, max_comm]
  have hcp_eq : ((creationThresholdGraph b).seidelMatrix ℝ).charpoly =
      (parityBlockSeidelMatrix (2 * k + 1) p).charpoly := by
    rw [← Matrix.charpoly_reindex eBlk.symm, ← hre]; congr 1
  let Q := parityQuotientMatrix (2 * k + 1) p
  have hroots : seidelSpectrumMultiset (creationThresholdGraph b) =
      Q.charpoly.roots + ∑ j : Fin (2 * k + 1),
        Multiset.replicate (p j - 1) ((0 : ℝ) - if Even j.1 then 1 else -1) := by
    rw [seidelSpectrumMultiset_def, hcp_eq, parityBlockSeidelMatrix,
      Matrix.roots_charpoly_shiftedBlockEquitableMatrix p hp_ge1]; rfl
  have hQ_splits : Q.charpoly.Splits := by
    dsimp only [Q]; rw [parityQuotientMatrix]
    exact Matrix.splits_charpoly_shiftedBlockEquitableQuotient p hp_ge1 (fun _ ↦ 0)
      (fun m ↦ if Even m.1 then 1 else -1) (by ext m₁ m₂; simp [max_comm])
  have hQ_card : Q.charpoly.roots.toFinset.card = 2 * k + 1 := by
    rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.mpr
        (parityQuotientMatrix_odd_count_roots_le_one hk hp_ge1 (by omega))),
      ← hQ_splits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hneg_not_mem : (-1 : ℝ) ∉ Q.charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact parityQuotientMatrix_odd_not_isRoot_neg_one hp_ge1
  have hneg_mem : (-1 : ℝ) ∈ seidelDistinctEigenvalues (creationThresholdGraph b) := by
    rw [mem_seidelDistinctEigenvalues_iff, hroots, Multiset.mem_add]
    right; rw [Multiset.mem_sum]
    refine ⟨⟨2 * k, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [Multiset.mem_replicate]; refine ⟨by omega, by simp [show Even (2 * k) from ⟨k, by ring⟩]⟩
  have hsub : insert (-1 : ℝ) Q.charpoly.roots.toFinset ⊆
      seidelDistinctEigenvalues (creationThresholdGraph b) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxQ
    · exact hneg_mem
    · rw [mem_seidelDistinctEigenvalues_iff, hroots, Multiset.mem_add]
      exact .inl (Multiset.mem_toFinset.mp hxQ)
  have h4 : 2 * k + 2 ≤ (seidelDistinctEigenvalues (creationThresholdGraph b)).card := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hneg_not_mem, hQ_card] at hcard; exact hcard
  change 4 ≤ (seidelDistinctEigenvalues (creationThresholdGraph b)).card; omega

private lemma list_split_trailing_false :
    ∀ l : List Bool, (∃ (i : ℕ) (hi : i < l.length), l[i] = true) →
      ∃ (b_conn : List Bool) (m : ℕ), ∃ (_ : 0 < b_conn.length),
        b_conn[b_conn.length - 1] = true ∧ l = b_conn ++ List.replicate m false := by
  intro l; induction l using List.reverseRecOn with
  | nil => rintro ⟨i, hi, _⟩; simp at hi
  | append_singleton a x ih =>
    intro htrue; cases x
    · have ha : ∃ (i : ℕ) (hi : i < a.length), a[i] = true := by
        obtain ⟨i, hi, hget⟩ := htrue; rw [List.length_append, List.length_singleton] at hi
        rcases (by omega : i < a.length ∨ i = a.length) with hlt | heq
        · exact ⟨i, hlt, by rwa [← List.getElem_append_left hlt]⟩
        · subst heq; simp at hget
      obtain ⟨b_conn, m, hbpos, hblast, ha_eq⟩ := ih ha
      exact ⟨b_conn, m + 1, hbpos, hblast, by rw [ha_eq, List.append_assoc, ← List.replicate_succ']⟩
    · exact ⟨a ++ [true], 0, by simp, by rw [List.getElem_append_right (by simp)]; simp, by simp⟩

/-- **Unconditional nonexistence of three distinct Seidel eigenvalues**: no finite threshold graph
has exactly `3` distinct real Seidel eigenvalues. -/
theorem theorem_4_2_no_three_distinct_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsThresholdGraph) :
    (seidelDistinctEigenvalues G).card ≠ 3 := by
  obtain ⟨b, hb0, ⟨e⟩⟩ := isThresholdGraph_iff_exists_creationThresholdGraph.mp hG
  rw [seidelDistinctEigenvalues_eq_of_iso e]
  by_cases hlen2 : b.length ≤ 2
  · have hle : (seidelDistinctEigenvalues (creationThresholdGraph b)).card ≤ b.length := by
      rw [seidelDistinctEigenvalues_def]
      exact (Multiset.toFinset_card_le _).trans_eq
        (by rw [card_seidelSpectrumMultiset, Fintype.card_fin])
    omega
  · have hlen3 : 3 ≤ b.length := by omega
    by_cases htrue : ∃ (i : ℕ) (hi : i < b.length), b[i] = true
    · obtain ⟨b_conn, m, hbc_pos, hbc_last, rfl⟩ := list_split_trailing_false b htrue
      have hbc_0 : b_conn[0] = false := by
        have hget : (b_conn ++ List.replicate m false)[0]'(by simp; omega) = b_conn[0]'hbc_pos :=
          List.getElem_append_left hbc_pos
        rw [← hget]; exact hb0 (by simp; omega)
      have hbc_2 : 2 ≤ b_conn.length := by
        by_contra hlt; have h1 : b_conn.length = 1 := by omega
        have h01 : b_conn[0] = b_conn[b_conn.length - 1] := by congr 1; omega
        rw [hbc_0, hbc_last] at h01; exact Bool.false_ne_true h01
      have hconn_bc : (creationThresholdGraph b_conn).Connected :=
        (connected_creationThresholdGraph_iff hbc_pos).mpr (.inr hbc_last)
      obtain ⟨k, hk, s, t, hs, ht, ⟨ebc⟩⟩ := exists_blockBinaryString_of_connected
        (by simpa using hbc_2) (isThresholdGraph_creationThresholdGraph b_conn) hconn_bc
      have hbc_eq : b_conn = blockBinaryString s t :=
        (creationThresholdGraph_iso_iff (fun _ ↦ hbc_0)
          (blockBinaryString_getElem_zero hs)).mp ⟨ebc⟩
      subst hbc_eq
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
      · rw [List.replicate_zero, List.append_nil]
        exact card_seidelDistinctEigenvalues_ne_three_of_connected
          (by simpa using hbc_2) (isThresholdGraph_creationThresholdGraph _) hconn_bc
      · simp only [List.replicate_one]; rw [seidelDistinctEigenvalues_append_false_one]
        have hlen_t : 2 ≤ Fintype.card (Fin (blockBinaryString s t ++ [true]).length) := by
          rw [Fintype.card_fin, List.length_append, List.length_singleton]; omega
        have hlast_t : (blockBinaryString s t ++ [true])[
            (blockBinaryString s t ++ [true]).length - 1]'(by simp) = true := by
          simp [List.getElem_append_right]
        have hconn_t : (creationThresholdGraph (blockBinaryString s t ++ [true])).Connected :=
          (connected_creationThresholdGraph_iff (by simp)).mpr (.inr hlast_t)
        exact card_seidelDistinctEigenvalues_ne_three_of_connected hlen_t
          (isThresholdGraph_creationThresholdGraph _) hconn_t
      · have h4 := card_seidelDistinctEigenvalues_append_replicate_false hk hs ht hm2; omega
    · push Not at htrue
      have hrep : b = List.replicate b.length false := by
        apply List.ext_getElem (by simp)
        intro i hi1 _; rw [List.getElem_replicate]; exact Bool.eq_false_iff.mpr (htrue i hi1)
      rw [hrep]; exact card_seidelDistinctEigenvalues_replicate_false hlen3

/-- Non-vacuity witness for `Papers.arxiv_2101_03364.theorem_4_2_no_three_distinct_eigenvalues`:
`creationThresholdGraph [false, false, false]` is a disconnected threshold graph on `Fin 3` whose
distinct real Seidel eigenvalues do not have cardinality `3`. -/
theorem theorem_4_2_disconnected_witness :
    (creationThresholdGraph [false, false, false]).IsThresholdGraph ∧
      ¬ (creationThresholdGraph [false, false, false]).Connected ∧
      (seidelDistinctEigenvalues (creationThresholdGraph [false, false, false])).card ≠ 3 := by
  have hT : (creationThresholdGraph [false, false, false]).IsThresholdGraph :=
    isThresholdGraph_creationThresholdGraph [false, false, false]
  have hdisc : ¬ (creationThresholdGraph [false, false, false]).Connected := by
    rw [connected_creationThresholdGraph_iff (by simp)]; decide
  exact ⟨hT, hdisc, theorem_4_2_no_three_distinct_eigenvalues hT⟩

end NoThreeDistinctEigenvalues

end Papers.arxiv_2101_03364
