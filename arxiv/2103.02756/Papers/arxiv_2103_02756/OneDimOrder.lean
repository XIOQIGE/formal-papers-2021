module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Probability of Consensus of
   Hegselmann-Krause Dynamics", arXiv:2103.02756, https://arxiv.org/abs/2103.02756. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02756.Consensus

/-!
# One-Dimensional Order Preservation and Disconnected Preservation

Formalizes permutation equivariance, order preservation (`pL10`), and disconnected preservation
(`pL11`) for synchronous Hegselmann-Krause dynamics from Section 4 of Hsin-Lun Li,
"Probability of Consensus of Hegselmann-Krause Dynamics" (`arXiv:2103.02756`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2103_02756.hkStep_comp_perm`,
  `Papers.arxiv_2103_02756.connected_hkGraph_comp_perm`,
  `Papers.arxiv_2103_02756.isConsensus_comp_perm`: permutation equivariance / invariance.
- `Papers.arxiv_2103_02756.hkStep_le_hkStep_of_le`,
  `Papers.arxiv_2103_02756.monotone_hkStep_of_monotone`,
  `Papers.arxiv_2103_02756.orderStatistic_hkStep_eq` (`pL10`): one-dimensional order
  preservation and order-statistic commutation.
- `Papers.arxiv_2103_02756.connected_hkGraph_iff_succ_le_eps_of_monotone`,
  `Papers.arxiv_2103_02756.isEpsTrivial_iff_orderStatistic`: sorted profile characterizations.
- `Papers.arxiv_2103_02756.not_connected_hkStep_of_not_connected`,
  `Papers.arxiv_2103_02756.not_isConsensus_of_not_connected_oneDim`,
  `Papers.arxiv_2103_02756.isConsensus_iff_connected_of_le_four_oneDim` (`pL11` and `pT2`
  characterization for `1 ≤ n ≤ 4`).

## Source correspondence

- `main.tex`, Section 4 (`pL10`–`pL11`, L298–327) and `pT2`
  (`n ≤ 4` characterization, L90, L395).

## Formalization notes

None in `pL10`–`pL11`.
-/

public section

noncomputable section

open Finset Filter

namespace Papers.arxiv_2103_02756

section PermAndOrderPreservation

private theorem hkNeighbors_eq_empty_of_lt {E : Type*} [NormedAddCommGroup E] {n : ℕ} {ε : ℝ}
    (hε : ε < 0) (x : Fin n → E) (i : Fin n) : hkNeighbors ε x i = ∅ := by
  ext m
  simp only [mem_hkNeighbors_iff, Finset.notMem_empty, iff_false, not_le]
  exact hε.trans_le dist_nonneg

/-- Permutation equivariance of confidence neighborhoods. -/
theorem hkNeighbors_comp_perm {E : Type*} [NormedAddCommGroup E] {n : ℕ} (ε : ℝ)
    (x : Fin n → E) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    hkNeighbors ε (x ∘ σ) i = (hkNeighbors ε x (σ i)).map σ.symm.toEmbedding := by
  ext j
  simp only [mem_hkNeighbors_iff, Finset.mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
  exact ⟨fun hj ↦ ⟨σ j, hj, σ.symm_apply_apply j⟩,
    fun ⟨_, ha, h⟩ ↦ by rw [← h, Equiv.apply_symm_apply]; exact ha⟩

/-- Permutation equivariance of one synchronous Hegselmann-Krause step. -/
theorem hkStep_comp_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (ε : ℝ) (x : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    hkStep ε (x ∘ σ) = hkStep ε x ∘ σ := by
  funext i
  rw [hkStep_apply, Function.comp_apply, hkStep_apply, hkNeighbors_comp_perm, Finset.card_map,
    Finset.sum_map]
  simp

/-- Permutation equivariance of the interaction profile graph. -/
theorem hkGraph_comp_perm {E : Type*} [NormedAddCommGroup E] {n : ℕ} (ε : ℝ)
    (x : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    hkGraph ε (x ∘ σ) = SimpleGraph.comap σ (hkGraph ε x) := by
  ext i j
  simp [hkGraph_adj, σ.injective.ne_iff]

/-- Connectedness of `hkGraph` is invariant under agent permutations. -/
theorem connected_hkGraph_comp_perm {E : Type*} [NormedAddCommGroup E] {n : ℕ} (ε : ℝ)
    (x : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    (hkGraph ε (x ∘ σ)).Connected ↔ (hkGraph ε x).Connected :=
  SimpleGraph.Iso.connected_iff
    { toEquiv := σ, map_rel_iff' := fun {i j} ↦ by simp [hkGraph_adj, σ.injective.ne_iff] }

/-- Permutation equivariance of the synchronous trajectory. -/
theorem hkTrajectory_comp_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (ε : ℝ) (x₀ : Fin n → E) (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    hkTrajectory ε (x₀ ∘ σ) t = hkTrajectory ε x₀ t ∘ σ := by
  induction t with
  | zero => simp
  | succ t ih => rw [hkTrajectory_succ, hkTrajectory_succ, ih, hkStep_comp_perm]

/-- Permutation invariance of the profile diameter. -/
theorem hkDiameter_comp_perm {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (x : Fin n → E) (σ : Equiv.Perm (Fin n)) : hkDiameter (x ∘ σ) = hkDiameter x :=
  le_antisymm (hkDiameter_le (hkDiameter_nonneg x) fun i j ↦ dist_le_hkDiameter x (σ i) (σ j))
    (hkDiameter_le (hkDiameter_nonneg (x ∘ σ)) fun i j ↦ by
      simpa using dist_le_hkDiameter (x ∘ σ) (σ.symm i) (σ.symm j))

/-- Permutation invariance of consensus convergence. -/
theorem isConsensus_comp_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (ε : ℝ) (x₀ : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    IsConsensus ε (x₀ ∘ σ) ↔ IsConsensus ε x₀ := by
  simp only [isConsensus_iff, hkTrajectory_comp_perm, hkDiameter_comp_perm]

/-- Permutation invariance of `SatisfiesStar`. -/
theorem satisfiesStar_comp_perm {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    SatisfiesStar ε (x ∘ σ) ↔ SatisfiesStar ε x := by
  simp [satisfiesStar_iff]

/-- Permutation invariance of `SatisfiesStarStar`. -/
theorem satisfiesStarStar_comp_perm {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    SatisfiesStarStar ε (x ∘ σ) ↔ SatisfiesStarStar ε x := by
  simp [satisfiesStarStar_iff]

/-- Reflection and negation equivariance of `hkStep` in one dimension. -/
theorem hkStep_neg_rev {n : ℕ} (ε : ℝ) (y : Fin n → ℝ) (k : Fin n) :
    hkStep ε (fun j ↦ -y j.rev) k = -hkStep ε y k.rev := by
  have hnb : hkNeighbors ε (fun j ↦ -y j.rev) k =
      (hkNeighbors ε y k.rev).map Fin.revPerm.toEmbedding := by
    ext j
    simp only [mem_hkNeighbors_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hj ↦ ⟨j.rev, by simpa [Real.dist_eq, abs_sub_comm] using hj, Fin.rev_rev j⟩,
      fun ⟨_, ha, h⟩ ↦ by subst h; simpa [Real.dist_eq, abs_sub_comm] using ha⟩
  rw [hkStep_apply, hkStep_apply, hnb, Finset.card_map, Finset.sum_map]
  simp

/-- One-dimensional order preservation (`pL10`): `x i ≤ x j` implies
`hkStep ε x i ≤ hkStep ε x j`. -/
theorem hkStep_le_hkStep_of_le {n : ℕ} {ε : ℝ} {x : Fin n → ℝ} {i j : Fin n}
    (hle : x i ≤ x j) : hkStep ε x i ≤ hkStep ε x j := by
  classical
  by_cases hε : 0 ≤ ε
  · set Ni := hkNeighbors ε x i
    set Nj := hkNeighbors ε x j
    have hNi : (0 : ℝ) < Ni.card := Nat.cast_pos.mpr (card_hkNeighbors_pos hε x i)
    have hNj : (0 : ℝ) < Nj.card := Nat.cast_pos.mpr (card_hkNeighbors_pos hε x j)
    rw [hkStep_apply, hkStep_apply, smul_eq_mul, smul_eq_mul, inv_mul_eq_div, inv_mul_eq_div,
      div_le_div_iff₀ hNi hNj]
    have hdiff : (Ni.card : ℝ) * ∑ b ∈ Nj, x b - (Nj.card : ℝ) * ∑ a ∈ Ni, x a =
        ∑ a ∈ Ni, ∑ b ∈ Nj, (x b - x a) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h12 : (∀ a ∈ Ni \ Nj, ∀ b ∈ Nj, 0 ≤ x b - x a) ∧
        (∀ a ∈ Ni ∩ Nj, ∀ b ∈ Nj \ Ni, 0 ≤ x b - x a) := by
      refine ⟨fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
      · rw [Finset.mem_sdiff, mem_hkNeighbors_iff, mem_hkNeighbors_iff, Real.dist_eq, abs_le,
          Real.dist_eq, not_le, lt_abs] at ha
        rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le] at hb
        rcases ha.2 with _ | _ <;> linarith
      · rw [Finset.mem_inter, mem_hkNeighbors_iff, Real.dist_eq, abs_le] at ha
        rw [Finset.mem_sdiff, mem_hkNeighbors_iff, mem_hkNeighbors_iff, Real.dist_eq, abs_le,
          Real.dist_eq, not_le, lt_abs] at hb
        rcases hb.2 with _ | _ <;> linarith
    have hsplit : ∑ a ∈ Ni, ∑ b ∈ Nj, (x b - x a) =
        (∑ a ∈ Ni ∩ Nj, ∑ b ∈ Ni ∩ Nj, (x b - x a)) +
        (∑ a ∈ Ni ∩ Nj, ∑ b ∈ Nj \ Ni, (x b - x a)) +
        ∑ a ∈ Ni \ Nj, ∑ b ∈ Nj, (x b - x a) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Ni) (s₂ := Nj)), add_comm,
        show Ni \ (Ni ∩ Nj) = Ni \ Nj from by ext k; simp]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := Ni) (s₂ := Nj)), add_comm,
        show Nj \ (Ni ∩ Nj) = Nj \ Ni from by ext k; simp]
    have hdiag : ∑ a ∈ Ni ∩ Nj, ∑ b ∈ Ni ∩ Nj, (x b - x a) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := Ni ∩ Nj) (t := Ni ∩ Nj)]
      simp
    linarith [Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun b hb ↦ h12.1 a ha b hb,
      Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun b hb ↦ h12.2 a ha b hb]
  · simp [hkStep_apply, hkNeighbors_eq_empty_of_lt (lt_of_not_ge hε)]

/-- Synchronous updates preserve monotonicity of one-dimensional profiles. -/
theorem monotone_hkStep_of_monotone {n : ℕ} (ε : ℝ) {y : Fin n → ℝ} (hy : Monotone y) :
    Monotone (hkStep ε y) := fun _ _ hij ↦ hkStep_le_hkStep_of_le (hy hij)

/-- Sorting `x` also sorts `hkStep ε x`. -/
theorem monotone_hkStep_comp_sort {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    Monotone (hkStep ε x ∘ Tuple.sort x) :=
  fun _ _ hij ↦ hkStep_le_hkStep_of_le (Tuple.monotone_sort x hij)

/-- Order-statistic commutation with `hkStep`. -/
theorem orderStatistic_hkStep_eq {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (k : Fin n) :
    TauCeti.orderStatistic k (hkStep ε x) = hkStep ε x (Tuple.sort x k) := by
  rw [TauCeti.orderStatistic_def]
  exact congrFun
    (Tuple.unique_monotone (Tuple.monotone_sort (hkStep ε x)) (monotone_hkStep_comp_sort ε x)) k

/-- Order statistics of a monotone tuple are its direct coordinates. -/
theorem orderStatistic_eq_of_monotone {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) (k : Fin n) :
    TauCeti.orderStatistic k y = y k := by
  rw [TauCeti.orderStatistic_def, Tuple.sort_eq_refl_iff_monotone.mpr hy, Equiv.coe_refl, id_eq]

/-- For `1 ≤ n`, `IsEpsTrivial ε x` holds iff the spread between the extreme order statistics
is at most `ε`. -/
theorem isEpsTrivial_iff_orderStatistic {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {x : Fin n → ℝ} :
    IsEpsTrivial ε x ↔
      TauCeti.orderStatistic ⟨n - 1, by omega⟩ x -
        TauCeti.orderStatistic ⟨0, by omega⟩ x ≤ ε := by
  let y : Fin n → ℝ := x ∘ Tuple.sort x
  have hy : Monotone y := Tuple.monotone_sort x
  have host : ∀ k : Fin n, TauCeti.orderStatistic k x = y k := fun k ↦ by
    rw [← TauCeti.orderStatistic_comp_perm k x (Tuple.sort x)]
    exact orderStatistic_eq_of_monotone hy k
  rw [host, host, isEpsTrivial_iff]
  constructor
  · intro h
    have hd := h (Tuple.sort x ⟨n - 1, by omega⟩) (Tuple.sort x ⟨0, by omega⟩)
    rw [Real.dist_eq] at hd
    exact (le_abs_self _).trans hd
  · intro h i j
    have hi0 : y ⟨0, by omega⟩ ≤ x i := by
      simpa [y] using hy (show (⟨0, by omega⟩ : Fin n) ≤ (Tuple.sort x).symm i from
        Fin.le_def.mpr (Nat.zero_le _))
    have hin : x i ≤ y ⟨n - 1, by omega⟩ := by
      simpa [y] using hy (show (Tuple.sort x).symm i ≤ ⟨n - 1, by omega⟩ from
        Fin.le_def.mpr (by simp; omega))
    have hj0 : y ⟨0, by omega⟩ ≤ x j := by
      simpa [y] using hy (show (⟨0, by omega⟩ : Fin n) ≤ (Tuple.sort x).symm j from
        Fin.le_def.mpr (Nat.zero_le _))
    have hjn : x j ≤ y ⟨n - 1, by omega⟩ := by
      simpa [y] using hy (show (Tuple.sort x).symm j ≤ ⟨n - 1, by omega⟩ from
        Fin.le_def.mpr (by simp; omega))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

end PermAndOrderPreservation

section DisconnectedPreservation

private theorem walk_exit_finset {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {a b : V} (ha : a ∉ S) (hb : b ∈ S) (w : G.Walk a b) :
    ∃ u v, u ∉ S ∧ v ∈ S ∧ G.Adj u v := by
  induction w with
  | nil => exact False.elim (ha hb)
  | @cons x y _ hxy _ ih => by_cases hy : y ∈ S <;> [exact ⟨x, y, ha, hy, hxy⟩; exact ih hy hb]

/-- Monotone profile connectedness iff `0 < n` and every adjacent gap is at most `ε`. -/
theorem connected_hkGraph_iff_succ_le_eps_of_monotone {n : ℕ} {ε : ℝ} {y : Fin n → ℝ}
    (hy : Monotone y) :
    (hkGraph ε y).Connected ↔
      0 < n ∧ ∀ k : ℕ, (hk : k + 1 < n) → y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ ≤ ε := by
  constructor
  · intro hconn
    refine ⟨(hconn.nonempty).some.pos, fun k hk ↦ ?_⟩
    by_contra! hgt
    let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ k + 1 ≤ v.val)
    obtain ⟨w⟩ := hconn.preconnected ⟨k, by omega⟩ ⟨k + 1, hk⟩
    obtain ⟨u, v, huS, hvS, huv⟩ :=
      walk_exit_finset (by simp [S] : (⟨k, by omega⟩ : Fin n) ∉ S) (by simp [S]) w
    have := hy (Fin.mk_le_mk.mpr (by simpa [S] using huS) : u ≤ ⟨k, by omega⟩)
    have := hy (Fin.mk_le_mk.mpr (by simpa [S] using hvS) : ⟨k + 1, hk⟩ ≤ v)
    have hdist := ((hkGraph_adj ε y u v).mp huv).2
    rw [Real.dist_eq, abs_le] at hdist
    linarith
  · rintro ⟨hn, hgap⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hreach : ∀ m : ℕ, (hm : m < n) → (hkGraph ε y).Reachable ⟨0, hn⟩ ⟨m, hm⟩ := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ .refl _
      | succ m ih =>
        exact fun hm ↦ (ih (by omega)).trans (SimpleGraph.Adj.reachable (by
          rw [hkGraph_adj]
          refine ⟨by simp [Fin.ext_iff], ?_⟩
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hy (by simp)))]
          exact hgap m hm))
    exact (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)

private theorem gap_preserved_of_monotone {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {y : Fin n → ℝ}
    (hy : Monotone y) {k : ℕ} (hk : k + 1 < n) (hgap : ε < y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩) :
    y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ ≤
      hkStep ε y ⟨k + 1, hk⟩ - hkStep ε y ⟨k, by omega⟩ := by
  let i0 : Fin n := ⟨k, by omega⟩
  let i1 : Fin n := ⟨k + 1, hk⟩
  have hleft : hkStep ε y i0 ≤ y i0 := by
    rw [hkStep_apply, smul_eq_mul, inv_mul_eq_div,
      div_le_iff₀ (Nat.cast_pos.mpr (card_hkNeighbors_pos hε y i0)), mul_comm, ← nsmul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases le_or_gt j.val k with hj_le | hj_gt
    · exact hy (Fin.mk_le_mk.mpr hj_le)
    · have := hy (Fin.mk_le_mk.mpr hj_gt : i1 ≤ j)
      have hd := (mem_hkNeighbors_iff ε y i0 j).mp hj
      rw [Real.dist_eq, abs_le] at hd
      linarith
  have hright : y i1 ≤ hkStep ε y i1 := by
    rw [hkStep_apply, smul_eq_mul, inv_mul_eq_div,
      le_div_iff₀ (Nat.cast_pos.mpr (card_hkNeighbors_pos hε y i1)), mul_comm, ← nsmul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases le_or_gt (k + 1) j.val with hj_ge | hj_lt
    · exact hy (Fin.mk_le_mk.mpr hj_ge)
    · have := hy (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj_lt) : j ≤ i0)
      have hd := (mem_hkNeighbors_iff ε y i1 j).mp hj
      rw [Real.dist_eq, abs_le] at hd
      linarith
  linarith

/-- Disconnectedness of a one-dimensional profile is preserved by one synchronous HK step
(`pL11`). -/
theorem not_connected_hkStep_of_not_connected {n : ℕ} {ε : ℝ} {x : Fin n → ℝ}
    (hdisc : ¬ (hkGraph ε x).Connected) : ¬ (hkGraph ε (hkStep ε x)).Connected := by
  by_cases hn : n = 0
  · subst hn; exact fun hc ↦ hc.nonempty.elim fun i ↦ Fin.elim0 i
  have hy : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  have hy_disc : ¬ (hkGraph ε (x ∘ Tuple.sort x)).Connected := by rwa [connected_hkGraph_comp_perm]
  rw [connected_hkGraph_iff_succ_le_eps_of_monotone hy] at hy_disc
  push Not at hy_disc
  obtain ⟨k, hk, hgap⟩ := hy_disc (Nat.pos_of_ne_zero hn)
  have hy_step : ¬ (hkGraph ε (hkStep ε (x ∘ Tuple.sort x))).Connected := by
    rw [connected_hkGraph_iff_succ_le_eps_of_monotone (monotone_hkStep_of_monotone ε hy)]
    push Not
    refine fun _ ↦ ⟨k, hk, ?_⟩
    by_cases hε : 0 ≤ ε
    · exact hgap.trans_le (gap_preserved_of_monotone hε hy hk hgap)
    · simp [hkStep_apply, hkNeighbors_eq_empty_of_lt (lt_of_not_ge hε)]; linarith
  simpa only [hkStep_comp_perm, connected_hkGraph_comp_perm] using hy_step

/-- In one dimension (`0 < n`, `0 ≤ ε`), an initially disconnected profile never reaches
consensus. -/
theorem not_isConsensus_of_not_connected_oneDim {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    {x₀ : Fin n → ℝ} (hdisc : ¬ (hkGraph ε x₀).Connected) : ¬ IsConsensus ε x₀ := by
  let y₀ : Fin n → ℝ := x₀ ∘ Tuple.sort x₀
  have hy₀ : Monotone y₀ := Tuple.monotone_sort x₀
  have hy₀_disc : ¬ (hkGraph ε y₀).Connected := by rwa [connected_hkGraph_comp_perm]
  rw [connected_hkGraph_iff_succ_le_eps_of_monotone hy₀] at hy₀_disc
  push Not at hy₀_disc
  obtain ⟨k, hk, hgap⟩ := hy₀_disc hn
  let i0 : Fin n := ⟨k, by omega⟩
  let i1 : Fin n := ⟨k + 1, hk⟩
  have htraj : ∀ t : ℕ, Monotone (hkTrajectory ε y₀ t) ∧
      y₀ i1 - y₀ i0 ≤ hkTrajectory ε y₀ t i1 - hkTrajectory ε y₀ t i0 := fun t ↦ by
    induction t with
    | zero => simp [hy₀]
    | succ t ih =>
      rw [hkTrajectory_succ]
      exact ⟨monotone_hkStep_of_monotone ε ih.1,
        ih.2.trans (gap_preserved_of_monotone hε ih.1 hk (hgap.trans_le ih.2))⟩
  intro hcons
  rw [← isConsensus_comp_perm ε x₀ (Tuple.sort x₀), isConsensus_iff, Metric.tendsto_atTop] at hcons
  obtain ⟨N, hN⟩ := hcons (y₀ i1 - y₀ i0) (hε.trans_lt hgap)
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hkDiameter_nonneg _)] at hN'
  have h2 : hkTrajectory ε y₀ N i1 - hkTrajectory ε y₀ N i0 ≤
      dist (hkTrajectory ε y₀ N i1) (hkTrajectory ε y₀ N i0) := by
    rw [Real.dist_eq]; exact le_abs_self _
  linarith [(htraj N).2.trans (h2.trans (dist_le_hkDiameter _ i1 i0))]

/-- In one dimension (`1 ≤ n ≤ 4`, `0 ≤ ε`), consensus holds iff `hkGraph ε x₀` is
connected. -/
theorem isConsensus_iff_connected_of_le_four_oneDim {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    {ε : ℝ} (hε : 0 ≤ ε) (x₀ : Fin n → ℝ) :
    IsConsensus ε x₀ ↔ (hkGraph ε x₀).Connected :=
  ⟨fun hc ↦ by by_contra hd; exact not_isConsensus_of_not_connected_oneDim hn1 hε hd hc,
    isConsensus_of_connected_le_four hn4⟩

end DisconnectedPreservation

end Papers.arxiv_2103_02756
