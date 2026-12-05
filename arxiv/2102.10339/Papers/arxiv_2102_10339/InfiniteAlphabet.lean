module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "The Hilbert cube
   contains a minimal subshift of full mean dimension", arXiv:2102.10339,
   https://arxiv.org/abs/2102.10339. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10339.InfiniteConstruction

/-!
# Minimality and Infinite Mean Dimension on $(([0, 1]^\mathbb{N})^\mathbb{Z}, \sigma)$

This module completes the infinite-alphabet ($D = +\infty$) assertion of Lei Jin and Yixiao Qiao,
*The Hilbert cube contains a minimal subshift of full mean dimension*: the inductive block subshift
`(↥(natLimitShiftSet sched), natSubshiftHomeomorph sched)` constructed in
`Papers.«arxiv-2102.10339».InfiniteConstruction` is minimal, is a proper nontrivial subshift of
$([0, 1]^\mathbb{N})^\mathbb{Z}$, and has infinite Gromov mean dimension (`⊤`).

## Main declarations

- `Papers.«arxiv-2102.10339».exists_natHilbertCubeDist_zpow_lt`,
  `Papers.«arxiv-2102.10339».dense_orbit_natSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».addAction_isMinimal_natSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».isMinimalSubset_univ_natSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».dynamicalEmbedsIn_hilbertCubeShiftNat`: two-block alignment,
  minimality, and dynamical embeddability in $(([0, 1]^\mathbb{N})^\mathbb{Z}, \sigma)$.
- `Papers.«arxiv-2102.10339».natSpliceConfig`,
  `Papers.«arxiv-2102.10339».natSpliceMap`,
  `Papers.«arxiv-2102.10339».continuous_natSpliceMap`,
  `Papers.«arxiv-2102.10339».ofReal_mul_le_meanDim_natSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».meanDim_natSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».mulAction_meanDim_natSubshiftHomeomorph`: splicing map, finite-$D$
  projected cube lower bounds $\mathrm{mdim}(X, \sigma|_X) \ge \eta(0) \cdot D$ for all $D \in
  \mathbb{N}$, and infinite mean dimension (`⊤`).
- `Papers.«arxiv-2102.10339».instNontrivialNatLimitShiftSet`,
  `Papers.«arxiv-2102.10339».natLimitShiftSet_ne_univ`,
  `Papers.«arxiv-2102.10339».exists_minimal_meanDim_eq_top_embedsIn_hilbertCubeShiftNat`:
  intended-domain nontriviality, properness $X \subsetneq ([0, 1]^\mathbb{N})^\mathbb{Z}$, and the
  $D = +\infty$ main existence theorem.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`Remark`, lines 70–74): `meanDim_natSubshiftHomeomorph`,
  `mulAction_meanDim_natSubshiftHomeomorph`,
  `exists_minimal_meanDim_eq_top_embedsIn_hilbertCubeShiftNat`.
- Section 3.2 & 3.3 (`Minimality` and `Mean dimension`, lines 153–189, adapted to
  $[0, 1]^\mathbb{N}$): `exists_natHilbertCubeDist_zpow_lt`, `dense_orbit_natSubshiftHomeomorph`,
  `addAction_isMinimal_natSubshiftHomeomorph`, `isMinimalSubset_univ_natSubshiftHomeomorph`,
  `dynamicalEmbedsIn_hilbertCubeShiftNat`, `natSpliceMap`,
  `ofReal_mul_le_meanDim_natSubshiftHomeomorph`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10339

open Filter Set Topology
open scoped BigOperators ENNReal

noncomputable section

private lemma sum_range_one_div_two_pow_succ (R : ℕ) :
    (∑ r ∈ Finset.range R, (1 : ℝ) / (2 : ℝ) ^ (r + 1)) = 1 - 1 / (2 : ℝ) ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    have : (2 : ℝ) ^ R ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring

private lemma mul_add_mod_eq' {b : ℕ} (q : ℕ) (r : Fin b) : (b * q + r.val) % b = r.val := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

/-! ### Minimality and dynamical embeddability of `(↥(natLimitShiftSet sched), σ|_X)` -/

private lemma natAlphabetDist_le_of_subdiv (sched : EtaSchedule) {k : ℕ} (hk : 0 < k)
    (j : Fin (natBlockLen sched k))
    (hj : natBlockLen sched (k - 1) * natRepeatCount sched (k - 1) ≤ j.val)
    {u v : ℕ → unitInterval}
    (hu : ∀ r : ℕ, u r ∈ (natStepInterval sched k j r).carrier)
    (hv : ∀ r : ℕ, v r ∈ (natStepInterval sched k j r).carrier) :
    natAlphabetDist u v ≤ 2 / (2 : ℝ) ^ k := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one] at ht; subst ht
  have hq : natRepeatCount sched t ≤ j.val / natBlockLen sched t := by
    rw [Nat.le_div_iff_mul_le (natBlockLen_pos sched t), mul_comm]; exact hj
  have hprefix : ∀ r < t + 1, |(u r : ℝ) - (v r : ℝ)| ≤ 1 / (2 : ℝ) ^ (t + 1) := fun r hr ↦ by
    have hlen : (natStepInterval sched (t + 1) j r).len ≤ 1 / (2 : ℝ) ^ (t + 1) := by
      rw [natStepInterval_succ_of_le_div_of_lt sched t j hq hr, ClosedSubinterval.subdivide_len]
      exact div_le_div_of_nonneg_right (ClosedSubinterval.len_le_one _) (by positivity)
    exact (ClosedSubinterval.dist_le_len (hu r) (hv r)).trans hlen
  have hsum : (∑ r ∈ Finset.range (t + 1), |(u r : ℝ) - (v r : ℝ)| / (2 : ℝ) ^ (r + 1)) ≤
      (1 / (2 : ℝ) ^ (t + 1)) * (1 - 1 / (2 : ℝ) ^ (t + 1)) := by
    rw [← sum_range_one_div_two_pow_succ (t + 1), Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr ↦ by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hprefix r (Finset.mem_range.mp hr)) (by positivity)
  have : 0 < 1 / (2 : ℝ) ^ (t + 1) := by positivity
  nlinarith [natAlphabetDist_le_sum_range_add_tail u v (t + 1),
    show 1 / (2 : ℝ) ^ (t + 1) + 1 / (2 : ℝ) ^ (t + 1) = 2 / (2 : ℝ) ^ (t + 1) by ring]

private lemma natAlphabetDist_le_of_tail (sched : EtaSchedule) {k : ℕ} (hk : 0 < k)
    (j : Fin (natBlockLen sched k)) (hj : natBlockLen sched k - natBlockLen sched (k - 1) ≤ j.val)
    {u v : ℕ → unitInterval}
    (hu : ∀ r : ℕ, u r ∈ (natStepInterval sched k j r).carrier)
    (hv : ∀ r : ℕ, v r ∈ (natStepInterval sched k j r).carrier) :
    natAlphabetDist u v ≤ 2 / (2 : ℝ) ^ k := by
  refine natAlphabetDist_le_of_subdiv sched hk j (le_trans ?_ hj) hu hv
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one] at ht; subst ht
  simp only [Nat.add_sub_cancel, natBlockLen_succ]
  have hpow : 1 ≤ (2 ^ (t + 1)) ^ (natBlockLen sched t * (t + 1)) :=
    Nat.succ_le_of_lt (pow_pos (pow_pos zero_lt_two _) _)
  have hmul : natBlockLen sched t * natRepeatCount sched t + natBlockLen sched t ≤
      natBlockLen sched t *
        (natRepeatCount sched t + (2 ^ (t + 1)) ^ (natBlockLen sched t * (t + 1))) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hpow _)
  omega

private lemma exists_subdiv_subblock_of_mem_natBlockSet (sched : EtaSchedule) (t : ℕ)
    {u : Fin (natBlockLen sched t) → ℕ → unitInterval} (hu : u ∈ natBlockSet sched t) :
    ∃ idx : Fin ((2 ^ (t + 1)) ^ (natBlockLen sched t * (t + 1))),
      ∀ (i : Fin (natBlockLen sched t)) (r : ℕ),
        u i r ∈ (natStepInterval sched (t + 1)
          ⟨natBlockLen sched t * (natRepeatCount sched t + idx.val) + i.val,
            nat_subblock_index_lt sched t (Nat.add_lt_add_left idx.isLt _) i⟩ r).carrier := by
  have hcov : ∀ p : Fin (natBlockLen sched t) × Fin (t + 1), ∃ c : Fin (2 ^ (t + 1)),
      u p.1 p.2.val ∈ ((natStepInterval sched t p.1 p.2.val).subdivide (t + 1) c).carrier :=
    fun p ↦ mem_iUnion.mp <| by
      rw [ClosedSubinterval.iUnion_subdivide_carrier]; exact mem_natBlockSet_iff.mp hu p.1 p.2.val
  choose c hc using hcov
  let idx := (natSubdivEquiv (natBlockLen sched t) (t + 1)).symm c
  refine ⟨idx, fun i r ↦ ?_⟩
  let j : Fin (natBlockLen sched (t + 1)) :=
    ⟨natBlockLen sched t * (natRepeatCount sched t + idx.val) + i.val,
      nat_subblock_index_lt sched t (Nat.add_lt_add_left idx.isLt _) i⟩
  by_cases hr : r < t + 1
  · have hdiv : j.val / natBlockLen sched t = natRepeatCount sched t + idx.val := by
      change (natBlockLen sched t * (natRepeatCount sched t + idx.val) + i.val) /
        natBlockLen sched t = _
      rw [Nat.mul_add_div (natBlockLen_pos sched t), Nat.div_eq_of_lt i.isLt, add_zero]
    have hq : natRepeatCount sched t ≤ j.val / natBlockLen sched t := by omega
    have hrem : (⟨j.val % natBlockLen sched t, Nat.mod_lt j.val (natBlockLen_pos sched t)⟩ :
        Fin (natBlockLen sched t)) = i := by
      ext; exact mul_add_mod_eq' (natRepeatCount sched t + idx.val) i
    have hsub_idx : (⟨j.val / natBlockLen sched t - natRepeatCount sched t, by
        have := Nat.div_lt_of_lt_mul (j.isLt.trans_eq (natBlockLen_succ sched t)); omega⟩ :
        Fin ((2 ^ (t + 1)) ^ (natBlockLen sched t * (t + 1)))) = idx := by
      ext; dsimp only; omega
    rw [natStepInterval_succ_of_le_div_of_lt sched t j hq hr, hrem, hsub_idx,
      Equiv.apply_symm_apply]
    exact hc (i, ⟨r, hr⟩)
  · rw [natStepInterval_eq_unit_of_ge sched (t + 1) j (not_lt.mp hr),
      ClosedSubinterval.unit_carrier]; exact mem_univ _

/-- Two-block alignment theorem on $([0, 1]^\mathbb{N})^\mathbb{Z}$: for any
$x, y \in \mathrm{natLimitShiftSet}\ \mathrm{sched}$ and $\epsilon > 0$, there exists
$M \in \mathbb{Z}$ such that $d(\sigma^M(x), y) < \epsilon$. -/
theorem exists_natHilbertCubeDist_zpow_lt (sched : EtaSchedule) {x y : ℤ → ℕ → unitInterval}
    (hx : x ∈ natLimitShiftSet sched) (hy : y ∈ natLimitShiftSet sched) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℤ, natHilbertCubeDist ((hilbertCubeShiftNat ^ M) x) y < ε := by
  obtain ⟨L, _, hwin⟩ := exists_window_natHilbertCubeDist_lt hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 / ε)
  let N : ℕ := max N₀ (2 * L + 2)
  have hN_pos : 0 < N := by omega
  have hpow_N : 2 / (2 : ℝ) ^ N < ε / 4 := by
    have hlt : 8 / ε < (2 : ℝ) ^ N := by
      linarith [hN₀, show (N₀ : ℝ) ≤ (N : ℝ) by exact_mod_cast le_max_left _ _,
        show (N : ℝ) < (2 : ℝ) ^ N by exact_mod_cast Nat.lt_two_pow_self]
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hlt hε
    rw [div_mul_cancel₀ 8 hε.ne'] at hmul; linarith
  have hpow_N1 : 2 / (2 : ℝ) ^ (N + 1) < ε / 4 :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ N))).trans_lt hpow_N
  obtain ⟨p₁, _, hp₁⟩ := mem_natStepShiftSet_iff.mp (mem_natLimitShiftSet_iff.mp hx (N + 1))
  obtain ⟨q, _, hq⟩ := mem_natStepShiftSet_iff.mp (mem_natLimitShiftSet_iff.mp hy N)
  let bN := natBlockLen sched N
  let rN := natRepeatCount sched N
  have hbN_z : (0 : ℤ) < (bN : ℤ) := Nat.cast_pos.mpr (natBlockLen_pos sched N)
  let p : ℕ := p₁ % bN; let q₁ : ℕ := p₁ / bN
  have hp_div : (p₁ : ℤ) = (bN : ℤ) * (q₁ : ℤ) + (p : ℤ) := by
    exact_mod_cast (Nat.div_add_mod p₁ bN).symm
  have hp_N : (hilbertCubeShiftNat ^ (p : ℤ)) x ∈ natZeroAlignedSet sched N := by
    have hsub := zpow_mul_mem_natZeroAlignedSet
      (natZeroAlignedSet_succ_subset sched N hp₁) (-(q₁ : ℤ))
    rwa [← Homeomorph.mul_apply, ← zpow_add,
      show (bN : ℤ) * -(q₁ : ℤ) + (p₁ : ℤ) = (p : ℤ) by linarith] at hsub
  let m₀ : ℤ := ((L : ℤ) - (q : ℤ)) / (bN : ℤ); let a : ℤ := (q : ℤ) + (bN : ℤ) * m₀
  have ha_le_L : a ≤ (L : ℤ) := by
    linarith [Int.emod_nonneg ((L : ℤ) - (q : ℤ)) hbN_z.ne',
      Int.mul_ediv_add_emod ((L : ℤ) - (q : ℤ)) (bN : ℤ)]
  have hL_lt_a : (L : ℤ) < a + (bN : ℤ) := by
    linarith [Int.emod_lt_of_pos ((L : ℤ) - (q : ℤ)) hbN_z,
      Int.mul_ediv_add_emod ((L : ℤ) - (q : ℤ)) (bN : ℤ)]
  obtain ⟨idx, hidx_y⟩ := exists_subdiv_subblock_of_mem_natBlockSet sched N
    (mem_natZeroAlignedSet_iff.mp hq m₀)
  let m₁ : ℕ := rN + idx.val
  let M : ℤ := (bN : ℤ) * ((q₁ : ℤ) + (m₁ : ℤ) - m₀) + (p : ℤ) - (q : ℤ)
  refine ⟨M, hwin _ y fun n hn_lo hn_hi ↦ ?_⟩
  rw [hilbertCubeShiftNat_zpow_apply]
  by_cases hna : a ≤ n
  · let i : Fin bN := ⟨(n - a).toNat, by omega⟩
    have hi_coe : (i.val : ℤ) = n - a := Int.toNat_of_nonneg (sub_nonneg.mpr hna)
    have hn_eq : n = (bN : ℤ) * m₀ + (i.val : ℤ) + (q : ℤ) := by dsimp [a] at hi_coe; linarith
    let jSub : Fin (natBlockLen sched (N + 1)) :=
      ⟨bN * m₁ + i.val, nat_subblock_index_lt sched N (Nat.add_lt_add_left idx.isLt rN) i⟩
    have hshift_idx : n + M = (natBlockLen sched (N + 1) : ℤ) * 0 + (jSub.val : ℤ) + (p₁ : ℤ) := by
      have hj_coe : (jSub.val : ℤ) = (bN : ℤ) * (m₁ : ℤ) + (i.val : ℤ) := by
        exact_mod_cast (rfl : jSub.val = bN * m₁ + i.val)
      rw [hn_eq, hj_coe]; dsimp [M]; linarith
    have hjSub_sub : bN * rN ≤ jSub.val :=
      le_trans (Nat.mul_le_mul_left bN (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    refine (natAlphabetDist_le_of_subdiv sched (Nat.succ_pos N) jSub hjSub_sub (fun r ↦ ?_)
      (fun r ↦ ?_)).trans_lt hpow_N1
    · simpa only [hilbertCubeShiftNat_zpow_apply, hshift_idx] using
        mem_natZeroAlignedSet_iff.mp hp₁ 0 jSub r
    · simpa only [hilbertCubeShiftNat_zpow_apply, hn_eq] using hidx_y i r
  · push Not at hna
    have hbN1_ge : 2 * L + 1 ≤ natBlockLen sched (N - 1) :=
      le_trans (by omega : 2 * L + 1 ≤ N - 1) (le_natBlockLen sched (N - 1))
    have hbN_gt_2L : (2 * (L : ℤ)) < (bN : ℤ) := by
      have : natBlockLen sched (N - 1) < bN := by
        simpa [bN, Nat.sub_add_cancel hN_pos] using natBlockLen_lt_succ sched (N - 1)
      omega
    let i : Fin bN := ⟨(n - (a - (bN : ℤ))).toNat, by omega⟩
    have hi_coe : (i.val : ℤ) = n - (a - (bN : ℤ)) := Int.toNat_of_nonneg (by linarith)
    have hn_eq : n = (bN : ℤ) * (m₀ - 1) + (i.val : ℤ) + (q : ℤ) := by dsimp [a] at hi_coe; linarith
    let m₂ : ℤ := (q₁ : ℤ) + (m₁ : ℤ) - 1
    have hshift_idx : n + M = (bN : ℤ) * m₂ + (i.val : ℤ) + (p : ℤ) := by
      rw [hn_eq]; dsimp [M, m₂]; ring
    have hi_tail : bN - natBlockLen sched (N - 1) ≤ i.val := by
      have : (bN : ℤ) - 2 * (L : ℤ) ≤ (i.val : ℤ) := by linarith
      omega
    refine (natAlphabetDist_le_of_tail sched hN_pos i hi_tail (fun r ↦ ?_)
      (fun r ↦ ?_)).trans_lt hpow_N
    · simpa only [hilbertCubeShiftNat_zpow_apply, hshift_idx] using
        mem_natZeroAlignedSet_iff.mp hp_N m₂ i r
    · simpa only [hilbertCubeShiftNat_zpow_apply, hn_eq] using
        mem_natZeroAlignedSet_iff.mp hq (m₀ - 1) i r

/-- Minimality of `(↥(natLimitShiftSet sched), natSubshiftHomeomorph sched)`: every two-sided orbit
is dense. -/
theorem dense_orbit_natSubshiftHomeomorph (sched : EtaSchedule) (x : ↥(natLimitShiftSet sched)) :
    Dense (Set.range fun n : ℤ ↦ ((natSubshiftHomeomorph sched) ^ n) x) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨y, hyU⟩
  rcases isOpen_induced_iff.mp hU with ⟨V, hV_open, rfl⟩
  obtain ⟨ε, hε_pos, hball⟩ := (isOpen_iff_natHilbertCubeDist V).mp hV_open y.1 hyU
  obtain ⟨M, hM⟩ := exists_natHilbertCubeDist_zpow_lt sched x.2 y.2 hε_pos
  exact ⟨((natSubshiftHomeomorph sched) ^ M) x,
    by rw [mem_preimage, coe_natSubshiftHomeomorph_zpow]; exact hball _ hM, ⟨M, rfl⟩⟩

/-- `AddAction.IsMinimal` formulation for the $\mathbb{Z}$-flow of `natSubshiftHomeomorph sched`. -/
theorem addAction_isMinimal_natSubshiftHomeomorph (sched : EtaSchedule) :
    @AddAction.IsMinimal ℤ ↥(natLimitShiftSet sched) _ _
      (natSubshiftHomeomorph sched).flow.toAddAction :=
  let _ : AddAction ℤ ↥(natLimitShiftSet sched) := (natSubshiftHomeomorph sched).flow.toAddAction
  ⟨dense_orbit_natSubshiftHomeomorph sched⟩

/-- Forward-orbit minimality (`Dynamics.IsMinimalSubset`) of `natSubshiftHomeomorph sched` on
`Set.univ`. -/
theorem isMinimalSubset_univ_natSubshiftHomeomorph (sched : EtaSchedule) :
    Dynamics.IsMinimalSubset ⇑(natSubshiftHomeomorph sched)
      (Set.univ : Set ↥(natLimitShiftSet sched)) := by
  let T := natSubshiftHomeomorph sched
  obtain ⟨M, hM⟩ := Dynamics.exists_isMinimalSubset_univ (⇑T)
  have himg : ⇑T '' M = M := hM.image_eq_of_isCompact T.continuous hM.isClosed.isCompact
  have hsymm : MapsTo (⇑T.symm) M M := fun y hy ↦ by
    rw [← himg] at hy; rcases hy with ⟨x, hxM, rfl⟩; simpa using hxM
  have hzpow : ∀ n : ℤ, MapsTo ⇑(T ^ n) M M := fun n ↦ by
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, funext (Dynamics.homeomorph_zpow_natCast_eq_iterate T k)]
      exact hM.mapsTo.iterate k
    | negSucc k =>
      rw [show ⇑(T ^ Int.negSucc k) = (⇑T.symm)^[k + 1] from funext fun x ↦ by
        change ((T ^ (-((k + 1 : ℕ) : ℤ))) x) = (⇑T.symm)^[k + 1] x
        rw [← Dynamics.homeomorph_symm_zpow_apply, Dynamics.homeomorph_zpow_natCast_eq_iterate]]
      exact hsymm.iterate (k + 1)
  obtain ⟨x₀, hx₀⟩ := hM.nonempty
  have hM_univ : M = Set.univ := Subset.antisymm (subset_univ M)
    ((dense_orbit_natSubshiftHomeomorph sched x₀).closure_eq ▸
      closure_minimal (by rintro _ ⟨n, rfl⟩; exact hzpow n hx₀) hM.isClosed)
  rwa [← hM_univ]

/-- `(↥(natLimitShiftSet sched), natSubshiftHomeomorph sched)` embeds dynamically in
`(ℤ → ℕ → unitInterval, hilbertCubeShiftNat)`. -/
theorem dynamicalEmbedsIn_hilbertCubeShiftNat (sched : EtaSchedule) :
    Dynamics.DynamicalEmbedsIn ⇑(natSubshiftHomeomorph sched) ⇑hilbertCubeShiftNat :=
  Dynamics.dynamicalEmbedsIn_of_continuous_injective_equivariant
    continuous_subtype_val Subtype.val_injective fun _ ↦ rfl

/-! ### Splicing map, infinite mean dimension (`meanDim = ⊤`), and the $D = +\infty$ theorem -/

private lemma widimWith_le_of_imp_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} {ε δ : ℝ} {g : X → Y} (hg_cont : Continuous g)
    (himp : ∀ x x' : X, dY (g x) (g x') < δ → dX x x' < ε) :
    Dynamics.widimWith dX ε ≤ Dynamics.widimWith dY δ := by
  rw [Dynamics.widimWith_def, Dynamics.widimWith_def]
  exact sInf_le_sInf fun _ ⟨P, tP, cP, mP, neP, f, hf, hdim⟩ ↦
    ⟨P, tP, cP, mP, neP, f ∘ g, Dynamics.isEpsEmbeddingWith_iff.mpr
      ⟨hf.continuous.comp hg_cont, fun x x' h ↦ himp x x' (hf.lt_of_eq h)⟩, hdim⟩

/-- Underlying configuration of the splicing map $F_k(w) \in ([0, 1]^\mathbb{N})^\mathbb{Z}$. -/
def natSpliceConfig {sched : EtaSchedule} (z : ℤ → ℕ → unitInterval) (k : ℕ)
    (w : Fin (natBlockLen sched k) → ℕ → unitInterval) (n : ℤ) : ℕ → unitInterval :=
  if h : 0 ≤ n ∧ n < (natBlockLen sched k : ℤ) then w ⟨n.toNat, by omega⟩ else z n
/-- Definitional formula for `natSpliceConfig`. -/
theorem natSpliceConfig_def {sched : EtaSchedule} (z : ℤ → ℕ → unitInterval) (k : ℕ)
    (w : Fin (natBlockLen sched k) → ℕ → unitInterval) (n : ℤ) :
    natSpliceConfig z k w n =
      if h : 0 ≤ n ∧ n < (natBlockLen sched k : ℤ) then w ⟨n.toNat, by omega⟩ else z n := rfl
@[simp, grind =] theorem natSpliceConfig_of_lt {sched : EtaSchedule} (z : ℤ → ℕ → unitInterval)
    (k : ℕ) (w : Fin (natBlockLen sched k) → ℕ → unitInterval) (j : Fin (natBlockLen sched k)) :
    natSpliceConfig z k w (j.val : ℤ) = w j := by
  rw [natSpliceConfig_def, dite_eq_left ⟨Nat.cast_nonneg j.val, Nat.cast_lt.mpr j.isLt⟩]
  apply congrArg w; ext; simp

/-- Splicing a block $w \in B_k$ into $z \in \bigcap_t \mathrm{natZeroAlignedSet}_t$ stays in
$\bigcap_t \mathrm{natZeroAlignedSet}_t$. -/
lemma natSpliceConfig_mem_iInter_natZeroAlignedSet {sched : EtaSchedule}
    {z : ℤ → ℕ → unitInterval} (hz : z ∈ ⋂ t : ℕ, natZeroAlignedSet sched t) (k : ℕ)
    {w : Fin (natBlockLen sched k) → ℕ → unitInterval} (hw : w ∈ natBlockSet sched k) :
    natSpliceConfig z k w ∈ ⋂ t : ℕ, natZeroAlignedSet sched t := by
  have h_ge : ∀ t : ℕ, k ≤ t → natSpliceConfig z k w ∈ natZeroAlignedSet sched t := fun t hkt ↦ by
    have hzt := mem_natZeroAlignedSet_iff.mp (mem_iInter.mp hz t)
    rw [mem_natZeroAlignedSet_iff]; intro m j r; dsimp only
    have hb_le : natBlockLen sched k ≤ natBlockLen sched t := natBlockLen_mono sched hkt
    by_cases hm : m = 0
    · subst hm; simp only [mul_zero, zero_add]
      by_cases hj : j.val < natBlockLen sched k
      · rw [natSpliceConfig_of_lt z k w ⟨j.val, hj⟩]
        have hpref := natStepInterval_prefix_eq sched hkt hj r
        have hj_eq : (⟨j.val, lt_of_lt_of_le hj hb_le⟩ : Fin (natBlockLen sched t)) = j := rfl
        rw [hj_eq] at hpref; rw [hpref]; exact hw ⟨j.val, hj⟩ r
      · rw [natSpliceConfig_def, dite_eq_right (by omega)]; simpa using hzt 0 j r
    · have hcond : ¬ (0 ≤ (natBlockLen sched t : ℤ) * m + (j : ℤ) ∧
          (natBlockLen sched t : ℤ) * m + (j : ℤ) < (natBlockLen sched k : ℤ)) := by
        rintro ⟨h1, h2⟩; rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · have : (natBlockLen sched t : ℤ) * m ≤ -(natBlockLen sched t : ℤ) := by
            nlinarith [show m ≤ -1 by omega]
          linarith [Nat.cast_lt (α := ℤ).mpr j.isLt]
        · exact hm rfl
        · have : (natBlockLen sched t : ℤ) ≤ (natBlockLen sched t : ℤ) * m := by
            nlinarith [show 1 ≤ m by omega]
          linarith [Nat.cast_nonneg (α := ℤ) j.val, Nat.cast_le (α := ℤ).mpr hb_le]
      rw [natSpliceConfig_def, dite_eq_right hcond]; exact hzt m j r
  exact mem_iInter.mpr fun t ↦ (le_total k t).elim (h_ge t) fun htk ↦
    antitone_nat_of_succ_le (natZeroAlignedSet_succ_subset sched) htk (h_ge k le_rfl)

/-- Splicing map $F_k : B_k \to X$ on $([0, 1]^\mathbb{N})^\mathbb{Z}$. -/
def natSpliceMap {sched : EtaSchedule} {z : ℤ → ℕ → unitInterval}
    (hz : z ∈ ⋂ t : ℕ, natZeroAlignedSet sched t) (k : ℕ)
    (w : ↥(natBlockSet sched k)) : ↥(natLimitShiftSet sched) :=
  ⟨natSpliceConfig z k w.1, iInter_natZeroAlignedSet_subset_natLimitShiftSet sched
    (natSpliceConfig_mem_iInter_natZeroAlignedSet hz k w.2)⟩
@[simp, grind =] theorem coe_natSpliceMap {sched : EtaSchedule} {z : ℤ → ℕ → unitInterval}
    (hz : z ∈ ⋂ t : ℕ, natZeroAlignedSet sched t) (k : ℕ) (w : ↥(natBlockSet sched k)) :
    (natSpliceMap hz k w : ℤ → ℕ → unitInterval) = natSpliceConfig z k w.1 := rfl

/-- Continuity of `natSpliceMap`. -/
@[fun_prop] theorem continuous_natSpliceMap {sched : EtaSchedule} {z : ℤ → ℕ → unitInterval}
    (hz : z ∈ ⋂ t : ℕ, natZeroAlignedSet sched t) (k : ℕ) : Continuous (natSpliceMap hz k) := by
  refine Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _
  by_cases h : 0 ≤ n ∧ n < (natBlockLen sched k : ℤ)
  · let idx : Fin (natBlockLen sched k) := ⟨n.toNat, by omega⟩
    rw [show (fun w : ↥(natBlockSet sched k) ↦ natSpliceConfig z k w.1 n) = fun w ↦ w.1 idx by
      ext w r; rw [natSpliceConfig_def, dite_eq_left h]]
    exact (continuous_apply idx).comp continuous_subtype_val
  · rw [show (fun w : ↥(natBlockSet sched k) ↦ natSpliceConfig z k w.1 n) = fun _ ↦ z n by
      ext w r; rw [natSpliceConfig_def, dite_eq_right h]]
    exact continuous_const

/-- Coordinatewise Bowen distance lower bound for `natSpliceMap`. -/
theorem div_le_dynDist_natSpliceMap {sched : EtaSchedule} {z : ℤ → ℕ → unitInterval}
    (hz : z ∈ ⋂ t : ℕ, natZeroAlignedSet sched t) (k : ℕ)
    (w w' : ↥(natBlockSet sched k)) (j : Fin (natBlockLen sched k)) (r : ℕ) :
    |(w.1 j r : ℝ) - (w'.1 j r : ℝ)| / (2 : ℝ) ^ (r + 1) ≤
      Dynamics.dynDist ⇑(natSubshiftHomeomorph sched) (natSubshiftDist sched)
        (natBlockLen sched k) (natSpliceMap hz k w) (natSpliceMap hz k w') := by
  have h0 (u : ↥(natBlockSet sched k)) :
      ((hilbertCubeShiftNat ^ (j.val : ℤ)) (natSpliceMap hz k u).1) 0 = u.1 j := by
    rw [hilbertCubeShiftNat_zpow_apply, zero_add, coe_natSpliceMap, natSpliceConfig_of_lt]
  calc |(w.1 j r : ℝ) - (w'.1 j r : ℝ)| / (2 : ℝ) ^ (r + 1)
      ≤ natAlphabetDist (w.1 j) (w'.1 j) := div_le_natAlphabetDist _ _ r
    _ = natAlphabetDist (((hilbertCubeShiftNat ^ (j.val : ℤ)) (natSpliceMap hz k w).1) 0)
          (((hilbertCubeShiftNat ^ (j.val : ℤ)) (natSpliceMap hz k w').1) 0) := by rw [h0 w, h0 w']
    _ ≤ natHilbertCubeDist ((hilbertCubeShiftNat ^ (j.val : ℤ)) (natSpliceMap hz k w).1)
          ((hilbertCubeShiftNat ^ (j.val : ℤ)) (natSpliceMap hz k w').1) :=
        natAlphabetDist_zero_le_natHilbertCubeDist _ _
    _ = natSubshiftDist sched ((⇑(natSubshiftHomeomorph sched))^[j.val] (natSpliceMap hz k w))
          ((⇑(natSubshiftHomeomorph sched))^[j.val] (natSpliceMap hz k w')) :=
        (natSubshiftDist_iterate_natSubshiftHomeomorph sched j.val _ _).symm
    _ ≤ _ := Dynamics.le_dynDist_of_lt _ _ j.isLt _ _

private def natCubeToBlock (sched : EtaSchedule) (k D : ℕ)
    (u : Fin ((natUnitIndices sched k).card * D) → unitInterval) : ↥(natBlockSet sched k) :=
  ⟨fun j r ↦
    if hj : j ∈ natUnitIndices sched k then
      if hr : r < D then
        u (finProdFinEquiv ((natUnitIndices sched k).equivFin ⟨j, hj⟩, ⟨r, hr⟩))
      else (natStepInterval sched k j r).leftEndpoint
    else (natStepInterval sched k j r).leftEndpoint,
   fun j r ↦ by
    dsimp only; split_ifs with hj hr
    · rw [natStepInterval_eq_unit_of_mem_natUnitIndices hj r, ClosedSubinterval.unit_carrier]
      exact mem_univ _
    · exact (natStepInterval sched k j r).leftEndpoint_mem
    · exact (natStepInterval sched k j r).leftEndpoint_mem⟩

private lemma natCubeToBlock_apply_of_mem (sched : EtaSchedule) (k D : ℕ)
    (u : Fin ((natUnitIndices sched k).card * D) → unitInterval)
    {j : Fin (natBlockLen sched k)} (hj : j ∈ natUnitIndices sched k) {r : ℕ} (hr : r < D) :
    (natCubeToBlock sched k D u).1 j r =
      u (finProdFinEquiv ((natUnitIndices sched k).equivFin ⟨j, hj⟩, ⟨r, hr⟩)) := by
  change (if hj' : j ∈ natUnitIndices sched k then _ else _) = _
  rw [dite_eq_left hj, dite_eq_left hr]

private lemma continuous_natCubeToBlock (sched : EtaSchedule) (k D : ℕ) :
    Continuous (natCubeToBlock sched k D) := by
  refine Continuous.subtype_mk (continuous_pi fun j ↦ continuous_pi fun r ↦ ?_) _
  by_cases hj : j ∈ natUnitIndices sched k
  · by_cases hr : r < D
    · exact (continuous_apply _).congr fun u ↦ (natCubeToBlock_apply_of_mem sched k D u hj hr).symm
    · refine (continuous_const (y := (natStepInterval sched k j r).leftEndpoint)).congr fun u ↦ ?_
      change _ = if hj' : j ∈ natUnitIndices sched k then _ else _
      rw [dite_eq_left hj, dite_eq_right hr]
  · refine (continuous_const (y := (natStepInterval sched k j r).leftEndpoint)).congr fun u ↦ ?_
    change _ = if hj' : j ∈ natUnitIndices sched k then _ else _
    rw [dite_eq_right hj]

/-- Width-dimension lower bound at step $k$: for every $D \in \mathbb{N}$,
$\mathrm{widim}_{(1/2)/2^D}(X, d_{b_k}) \ge |\mathrm{natUnitIndices}\ k| \cdot D$. -/
theorem widimWith_dynDist_natSubshiftHomeomorph_ge (sched : EtaSchedule) (k D : ℕ) :
    (((natUnitIndices sched k).card * D : ℕ) : ℕ∞) ≤
      Dynamics.widimWith
        (Dynamics.dynDist ⇑(natSubshiftHomeomorph sched) (natSubshiftDist sched)
          (natBlockLen sched k))
        ((1 / 2 : ℝ) / (2 : ℝ) ^ D) := by
  obtain ⟨z, hz⟩ := exists_mem_iInter_natZeroAlignedSet sched
  let emb := natSpliceMap hz k ∘ natCubeToBlock sched k D
  have hemb_cont : Continuous emb :=
    (continuous_natSpliceMap hz k).comp (continuous_natCubeToBlock sched k D)
  rw [← Metric.widim_pi_Icc_const (δ := 1 / 2) (τ := 1) (by norm_num) (by norm_num)
    ((natUnitIndices sched k).card * D), Metric.widim_def]
  refine widimWith_le_of_imp_lt hemb_cont fun u u' hlt ↦
    (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr fun idx ↦ ?_
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective idx
  let jSub := (natUnitIndices sched k).equivFin.symm i
  have heval : ∀ v : Fin ((natUnitIndices sched k).card * D) → unitInterval,
      (natCubeToBlock sched k D v).1 jSub.1 c.val = v (finProdFinEquiv (i, c)) := fun v ↦ by
    rw [natCubeToBlock_apply_of_mem sched k D v jSub.2 c.isLt]
    have hj_eta : (⟨jSub.1, jSub.2⟩ : ↥(natUnitIndices sched k)) = jSub := rfl
    rw [hj_eta, Equiv.apply_symm_apply, Fin.eta]
  have hdiv_le := div_le_dynDist_natSpliceMap hz k (natCubeToBlock sched k D u)
    (natCubeToBlock sched k D u') jSub.1 c.val
  rw [heval u, heval u', ← Real.dist_eq, ← Subtype.dist_eq] at hdiv_le
  have hdiv_D : dist (u (finProdFinEquiv (i, c))) (u' (finProdFinEquiv (i, c))) / (2 : ℝ) ^ D ≤
      dist (u (finProdFinEquiv (i, c))) (u' (finProdFinEquiv (i, c))) / (2 : ℝ) ^ (c.val + 1) :=
    div_le_div_of_nonneg_left dist_nonneg (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt c.isLt))
  exact (div_lt_div_iff_of_pos_right (by positivity)).mp ((hdiv_D.trans hdiv_le).trans_lt hlt)

/-- For every $D \in \mathbb{N}$, the Gromov mean dimension of `natSubshiftHomeomorph sched` is at
least $\eta(0) \cdot D$. -/
theorem ofReal_mul_le_meanDim_natSubshiftHomeomorph (sched : EtaSchedule) (D : ℕ) :
    ENNReal.ofReal (sched.η₁ 0) * (D : ℝ≥0∞) ≤
      Dynamics.meanDim ⇑(natSubshiftHomeomorph sched) := by
  let ε : ℝ := (1 / 2 : ℝ) / (2 : ℝ) ^ D
  have hε : 0 < ε := by positivity
  refine le_trans ?_
    (Dynamics.le_meanDim_of_isCompatibleMetric (isCompatibleMetric_natSubshiftDist sched) hε)
  refine Dynamics.le_meanWidimWith_of_subseq (isCompatibleMetric_natSubshiftDist sched)
    (natSubshiftHomeomorph sched).continuous hε (tendsto_natBlockLen_atTop sched) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hb_pos : (0 : ℝ) < (natBlockLen sched k : ℝ) := Nat.cast_pos.mpr (natBlockLen_pos sched k)
  have hreal : sched.η₁ 0 * (D : ℝ) ≤
      (((natUnitIndices sched k).card * D : ℕ) : ℝ) / (natBlockLen sched k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      ((sched.η₁_lt_η₂ hk).le.trans (natUnitIndices_proportion_ge sched hk)) (Nat.cast_nonneg D)
    rwa [div_mul_eq_mul_div, ← Nat.cast_mul] at hmul
  calc ENNReal.ofReal (sched.η₁ 0) * (D : ℝ≥0∞)
      = ENNReal.ofReal (sched.η₁ 0 * (D : ℝ)) := by
        rw [ENNReal.ofReal_mul (sched.η₁_pos 0).le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal
          ((((natUnitIndices sched k).card * D : ℕ) : ℝ) / (natBlockLen sched k : ℝ)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ((((natUnitIndices sched k).card * D : ℕ) : ℕ∞).toENNReal) / (natBlockLen sched k : ℝ≥0∞) :=
        by rw [ENNReal.ofReal_div_of_pos hb_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          ENat.toENNReal_coe]
    _ ≤ _ := ENNReal.div_le_div_right
          (ENat.toENNReal_mono (widimWith_dynDist_natSubshiftHomeomorph_ge sched k D)) _

/-- The minimal subshift `(↥(natLimitShiftSet sched), natSubshiftHomeomorph sched)` has infinite
Gromov mean dimension (`⊤`). -/
@[simp] theorem meanDim_natSubshiftHomeomorph (sched : EtaSchedule) :
    Dynamics.meanDim ⇑(natSubshiftHomeomorph sched) = ⊤ := by
  by_contra hne
  let M : ℝ := (Dynamics.meanDim ⇑(natSubshiftHomeomorph sched)).toReal
  have hη : 0 < sched.η₁ 0 := sched.η₁_pos 0
  obtain ⟨D, hD⟩ := exists_nat_gt (M / sched.η₁ 0)
  have hM_lt : M < sched.η₁ 0 * (D : ℝ) := by linarith [(div_lt_iff₀ hη).mp hD]
  have hlt : Dynamics.meanDim ⇑(natSubshiftHomeomorph sched) <
      ENNReal.ofReal (sched.η₁ 0) * (D : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hη.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hM_lt)).mpr hM_lt
  exact hlt.not_ge (ofReal_mul_le_meanDim_natSubshiftHomeomorph sched D)

/-- Open-cover `MulAction.meanDim` formulation for
`(↥(natLimitShiftSet sched), natSubshiftHomeomorph sched)`. -/
theorem mulAction_meanDim_natSubshiftHomeomorph (sched : EtaSchedule) :
    @MulAction.meanDim (Multiplicative ℤ) ↥(natLimitShiftSet sched) _ _
      (Homeomorph.mulActionMultiplicativeInt (natSubshiftHomeomorph sched)) = ⊤ := by
  rw [← Dynamics.meanDim_homeomorph_eq_mulAction_meanDim (natSubshiftHomeomorph sched),
    meanDim_natSubshiftHomeomorph]

/-- Nontriviality of `↥(natLimitShiftSet sched)`. -/
instance instNontrivialNatLimitShiftSet (sched : EtaSchedule) :
    Nontrivial ↥(natLimitShiftSet sched) := by
  obtain ⟨z, hz⟩ := exists_mem_iInter_natZeroAlignedSet sched
  let w₀ : ↥(natBlockSet sched 0) := ⟨fun _ _ ↦ ⟨0, unitInterval.zero_mem⟩, fun _ _ ↦ by
    rw [natStepInterval_zero, ClosedSubinterval.unit_carrier]; exact mem_univ _⟩
  let w₁ : ↥(natBlockSet sched 0) := ⟨fun _ _ ↦ ⟨1, unitInterval.one_mem⟩, fun _ _ ↦ by
    rw [natStepInterval_zero, ClosedSubinterval.unit_carrier]; exact mem_univ _⟩
  refine ⟨natSpliceMap hz 0 w₀, natSpliceMap hz 0 w₁, fun heq ↦ ?_⟩
  have h0 : ((natSpliceMap hz 0 w₀).1 0 0 : ℝ) = ((natSpliceMap hz 0 w₁).1 0 0 : ℝ) :=
    congrArg (fun x : ↥(natLimitShiftSet sched) ↦ (x.1 0 0 : ℝ)) heq
  have hcond : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < (natBlockLen sched 0 : ℤ) := ⟨le_rfl, by simp⟩
  rw [coe_natSpliceMap, coe_natSpliceMap, natSpliceConfig_def, natSpliceConfig_def,
    dite_eq_left hcond, dite_eq_left hcond] at h0
  exact zero_ne_one h0

/-- The minimal subshift `natLimitShiftSet sched` is a proper subset of
$([0, 1]^\mathbb{N})^\mathbb{Z}$. -/
theorem natLimitShiftSet_ne_univ (sched : EtaSchedule) :
    natLimitShiftSet sched ≠ Set.univ := by
  intro huniv
  let c₀ : ℤ → ℕ → unitInterval := fun _ _ ↦ ⟨0, unitInterval.zero_mem⟩
  let c₁ : ℤ → ℕ → unitInterval := fun _ _ ↦ ⟨1, unitInterval.one_mem⟩
  let x₀ : ↥(natLimitShiftSet sched) := ⟨c₀, huniv ▸ mem_univ c₀⟩
  let x₁ : ↥(natLimitShiftSet sched) := ⟨c₁, huniv ▸ mem_univ c₁⟩
  have horb : (Set.range fun n : ℤ ↦ ((natSubshiftHomeomorph sched) ^ n) x₀) = {x₀} := by
    ext y; simp only [mem_range, mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨0, by simp [h]⟩⟩
    rintro ⟨n, rfl⟩; apply Subtype.ext; ext m r; simp [x₀, c₀]
  have hmem : x₁ ∈ closure ({x₀} : Set ↥(natLimitShiftSet sched)) := by
    rw [← horb, (dense_orbit_natSubshiftHomeomorph sched x₀).closure_eq]; exact mem_univ x₁
  rw [isClosed_singleton.closure_eq, mem_singleton_iff] at hmem
  exact one_ne_zero (congrArg (fun x : ↥(natLimitShiftSet sched) ↦ (x.1 0 0 : ℝ)) hmem)

/-- Existence of a minimal compact metrizable dynamical system of infinite Gromov mean dimension
that embeds dynamically in the two-sided full shift on $([0, 1]^\mathbb{N})^\mathbb{Z}$. -/
theorem exists_minimal_meanDim_eq_top_embedsIn_hilbertCubeShiftNat :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      (∀ x : X, Dense (Set.range fun n : ℤ ↦ (T ^ n) x)) ∧
      Dynamics.meanDim (⇑T) = ⊤ ∧
      Dynamics.DynamicalEmbedsIn (⇑T) ⇑hilbertCubeShiftNat :=
  ⟨↥(natLimitShiftSet defaultEtaSchedule), inferInstance, inferInstance, inferInstance,
    inferInstance, natSubshiftHomeomorph defaultEtaSchedule,
    dense_orbit_natSubshiftHomeomorph defaultEtaSchedule,
    meanDim_natSubshiftHomeomorph defaultEtaSchedule,
    dynamicalEmbedsIn_hilbertCubeShiftNat defaultEtaSchedule⟩

end

end Papers.arxiv_2102_10339
