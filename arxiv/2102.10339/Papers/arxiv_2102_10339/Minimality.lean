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

public import PaperLib.Dynamics.Topological.Embedding
public import Papers.arxiv_2102_10339.Construction

import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Two-Block Alignment and Minimality of the Hilbert Cube Subshift

This module formalizes Section 3.2 of Lei Jin and Yixiao Qiao,
*The Hilbert cube contains a minimal subshift of full mean dimension*, proving that the inductive
interval-block subshift $(X, \sigma)$ constructed in `Papers.«arxiv-2102.10339».Construction` is
minimal.

Because `blockLen sched hD k` is constructed with $b_k \equiv 1 \pmod{D}$ for an arbitrary positive
modulus $D > 0$, we establish the strengthened $D$-divisible orbit-density theorem: for every
$x, y \in X$ and $\epsilon > 0$, there exists $K \in \mathbb{Z}$ such that
$d(\sigma^{D K}(x), y) < \epsilon$. From this single alignment result we deduce:
1. Minimality of $(X, \sigma)$ (`dense_orbit_subshiftHomeomorph`, in particular for $D = 1$),
   both for two-sided $\mathbb{Z}$-orbits (`AddAction.IsMinimal` via `Homeomorph.flow`) and
   forward $\mathbb{N}$-orbits (`Dynamics.IsMinimalSubset`), together with its dynamical embedding
   in $([0, 1]^\mathbb{Z}, \sigma)$.
2. Minimality of $(X, \sigma^D)$ (`dense_orbit_subshiftHomeomorph_zpow_D`) and its topological
   conjugacy via `hilbertCubeBlockHomeomorph hD` onto a closed shift-invariant minimal subspace of
   $([0, 1]^D)^\mathbb{Z}$ (`limitBlockShiftSet`, `blockSubshiftHomeomorph`,
   `isTopologicalConjugacy_limitBlockConjugacy`, `dense_orbit_blockSubshiftHomeomorph`,
   `dynamicalEmbedsIn_hilbertCubeShiftFin`).

## Main declarations

- `Papers.«arxiv-2102.10339».stepInterval_zero_index_len`,
  `Papers.«arxiv-2102.10339».subdivIndices`, `Papers.«arxiv-2102.10339».subdivMaxLen`,
  `Papers.«arxiv-2102.10339».subdivMaxLen_eq`,
  `Papers.«arxiv-2102.10339».stepInterval_len_le_of_subdiv`,
  `Papers.«arxiv-2102.10339».stepInterval_len_le_of_tail`,
  `Papers.«arxiv-2102.10339».strictMono_blockLen`, `Papers.«arxiv-2102.10339».le_blockLen`:
  unit length of the initial interval, exact value $M_k = 1 / 2^k$ of the maximum subdivided
  interval length for $k \ge 1$, tail interval length bound, and linear growth $k \le b_k$.
- `Papers.«arxiv-2102.10339».exists_subdiv_subblock_of_mem_blockSet`,
  `Papers.«arxiv-2102.10339».iUnion_subdiv_subblocks_eq_blockSet`,
  `Papers.«arxiv-2102.10339».mod_phase_mem_blockSet`,
  `Papers.«arxiv-2102.10339».exists_hilbertCubeDist_zpow_mul_lt`,
  `Papers.«arxiv-2102.10339».exists_hilbertCubeDist_zpow_lt`: subdivision-cover, modular phase
  reduction, two-block alignment, and $D$-divisible orbit-density in `limitShiftSet`.
- `Papers.«arxiv-2102.10339».dense_orbit_subshiftHomeomorph_zpow_D`,
  `Papers.«arxiv-2102.10339».dense_orbit_subshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».addAction_isMinimal_subshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».isMinimalSubset_univ_subshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».dynamicalEmbedsIn_hilbertCubeShift`: minimality and Hilbert-cube
  dynamical embeddability of $(X, \sigma)$ and $(X, \sigma^D)$.
- `Papers.«arxiv-2102.10339».limitBlockShiftSet`,
  `Papers.«arxiv-2102.10339».limitBlockSubshift`,
  `Papers.«arxiv-2102.10339».blockSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».limitBlockConjugacy`,
  `Papers.«arxiv-2102.10339».isTopologicalConjugacy_limitBlockConjugacy`,
  `Papers.«arxiv-2102.10339».dense_orbit_blockSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».dynamicalEmbedsIn_hilbertCubeShiftFin`: closed shift-invariant
  minimal subspace of $([0, 1]^D)^\mathbb{Z}$ topologically conjugate to $(X, \sigma^D)$.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 70–76) and Section 2 (`Terminologies`, line 86):
  `limitBlockShiftSet`, `blockSubshiftHomeomorph`, `limitBlockConjugacy`,
  `isTopologicalConjugacy_limitBlockConjugacy`, `dense_orbit_blockSubshiftHomeomorph`,
  `dynamicalEmbedsIn_hilbertCubeShift`, `dynamicalEmbedsIn_hilbertCubeShiftFin`.
- Section 3.1 (`Construction of (X, σ)`, line 141):
  `exists_subdiv_subblock_of_mem_blockSet`, `iUnion_subdiv_subblocks_eq_blockSet`.
- Section 3.2 (`Minimality of (X, σ)`, lines 153–173): `subdivMaxLen`, `subdivMaxLen_eq`,
  `stepInterval_len_le_of_subdiv`, `stepInterval_len_le_of_tail`, `le_blockLen`,
  `exists_hilbertCubeDist_zpow_mul_lt`, `exists_hilbertCubeDist_zpow_lt`,
  `dense_orbit_subshiftHomeomorph`, `addAction_isMinimal_subshiftHomeomorph`,
  `isMinimalSubset_univ_subshiftHomeomorph`.

## Formalization notes

See `Papers.«arxiv-2102.10339».Defs` regarding the internal finite-window threshold $\epsilon / 4$
(`exists_window_hilbertCubeDist_lt`) used in place of $\epsilon / 2$ on lines 160–162; the
minimality statement and two-block alignment argument hold verbatim with $1 / 2^N < \epsilon / 4$.
-/

@[expose] public section

namespace Papers.arxiv_2102_10339

open Filter Set Topology

noncomputable section

/-! ### Subdivided interval diameter $M_k = 1 / 2^k$ and growth of $b_k$ -/

section SubdividedDiameter

/-- The initial interval $I_0^{(k)}$ of $B_k$ equals the full unit interval $[0, 1]$ for all $k$.
-/
theorem stepInterval_zero_index_eq_unit (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    stepInterval sched hD k ⟨0, blockLen_pos sched hD k⟩ = ClosedSubinterval.unit := by
  have hpref := stepInterval_prefix_eq sched hD (Nat.zero_le k) (blockLen_pos sched hD 0)
  have hj : (⟨0, lt_of_lt_of_le (blockLen_pos sched hD 0)
      (blockLen_mono sched hD (Nat.zero_le k))⟩ : Fin (blockLen sched hD k)) =
      ⟨0, blockLen_pos sched hD k⟩ := rfl
  rw [hj] at hpref
  rw [hpref, stepInterval_zero]

/-- The initial interval $I_0^{(k)}$ of $B_k$ has length $1$ for all $k \in \mathbb{N}$. -/
@[simp]
theorem stepInterval_zero_index_len (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    (stepInterval sched hD k ⟨0, blockLen_pos sched hD k⟩).len = 1 := by
  rw [stepInterval_zero_index_eq_unit, ClosedSubinterval.unit_len]

/-- Strict monotonicity of the block-length sequence $k \mapsto b_k$. -/
theorem strictMono_blockLen (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    StrictMono (blockLen sched hD) :=
  strictMono_nat_of_lt_succ (blockLen_lt_succ sched hD)

/-- Linear lower bound $k \le b_k$ on block lengths (`main.tex` line 170). -/
theorem le_blockLen (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    k ≤ blockLen sched hD k :=
  (strictMono_blockLen sched hD).id_le k

/-- Index set $\{j < b_k : b_{k-1} r_{k-1} \le j\}$ of subdivided intervals in $B_k$. -/
def subdivIndices (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    Finset (Fin (blockLen sched hD k)) :=
  Finset.univ.filter fun j : Fin (blockLen sched hD k) ↦
    blockLen sched hD (k - 1) * repeatCount sched hD (k - 1) ≤ j.val

/-- Definitional formula for `subdivIndices`. -/
theorem subdivIndices_def (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    subdivIndices sched hD k =
      Finset.univ.filter fun j : Fin (blockLen sched hD k) ↦
        blockLen sched hD (k - 1) * repeatCount sched hD (k - 1) ≤ j.val := rfl

@[simp, grind =]
theorem mem_subdivIndices_iff {sched : EtaSchedule} {D : ℕ} {hD : 0 < D} {k : ℕ}
    {j : Fin (blockLen sched hD k)} :
    j ∈ subdivIndices sched hD k ↔
      blockLen sched hD (k - 1) * repeatCount sched hD (k - 1) ≤ j.val :=
  Finset.mem_filter_univ j

/-- For every $k \ge 1$, the set `subdivIndices sched hD k` of subdivided interval indices is
nonempty. -/
theorem subdivIndices_nonempty (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) {k : ℕ}
    (hk : 0 < k) : (subdivIndices sched hD k).Nonempty := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hpow : 0 < (2 ^ (t + 1)) ^ blockLen sched hD t := pow_pos (pow_pos zero_lt_two _) _
  have hm : repeatCount sched hD t <
      repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t :=
    Nat.lt_add_of_pos_right hpow
  have hlt := subblock_index_lt sched hD t hm ⟨0, blockLen_pos sched hD t⟩
  simp only [add_zero] at hlt
  refine ⟨⟨blockLen sched hD t * repeatCount sched hD t, hlt⟩, ?_⟩
  rw [mem_subdivIndices_iff]
  simp

/-- Maximum length $M_k = \max \{|I_j^{(k)}| : b_{k-1} r_{k-1} \le j < b_k\}$ of the subdivided
intervals at step $k \ge 1$ (`main.tex` line 158). -/
def subdivMaxLen (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) {k : ℕ} (hk : 0 < k) : ℝ :=
  (subdivIndices sched hD k).sup' (subdivIndices_nonempty sched hD hk)
    fun j ↦ (stepInterval sched hD k j).len

/-- Definitional formula for `subdivMaxLen`. -/
theorem subdivMaxLen_def (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) {k : ℕ} (hk : 0 < k) :
    subdivMaxLen sched hD hk =
      (subdivIndices sched hD k).sup' (subdivIndices_nonempty sched hD hk)
        fun j ↦ (stepInterval sched hD k j).len := rfl

/-- Every subdivided interval $I_j^{(k)}$ ($k \ge 1$, $b_{k-1} r_{k-1} \le j$) has length at most
$1 / 2^k$. -/
theorem stepInterval_len_le_of_subdiv (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) {k : ℕ}
    (hk : 0 < k) (j : Fin (blockLen sched hD k))
    (hj : blockLen sched hD (k - 1) * repeatCount sched hD (k - 1) ≤ j.val) :
    (stepInterval sched hD k j).len ≤ (1 : ℝ) / (2 : ℝ) ^ k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hq : repeatCount sched hD t ≤ j.val / blockLen sched hD t := by
    rw [Nat.le_div_iff_mul_le (blockLen_pos sched hD t), mul_comm]
    exact hj
  rw [stepInterval_succ_of_le_div sched hD t j hq, ClosedSubinterval.subdivide_len]
  exact div_le_div_of_nonneg_right (ClosedSubinterval.len_le_one _) (by positivity)

/-- Exact formula $M_k = 1 / 2^k$ for all $k \ge 1$ (`main.tex` line 158). -/
theorem subdivMaxLen_eq (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) {k : ℕ} (hk : 0 < k) :
    subdivMaxLen sched hD hk = (1 : ℝ) / (2 : ℝ) ^ k := by
  rw [subdivMaxLen_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro j hj
    exact stepInterval_len_le_of_subdiv sched hD hk j (mem_subdivIndices_iff.mp hj)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hpow : 0 < (2 ^ (t + 1)) ^ blockLen sched hD t := pow_pos (pow_pos zero_lt_two _) _
    have hm : repeatCount sched hD t <
        repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t :=
      Nat.lt_add_of_pos_right hpow
    have hlt := subblock_index_lt sched hD t hm ⟨0, blockLen_pos sched hD t⟩
    simp only [add_zero] at hlt
    let j₀ : Fin (blockLen sched hD (t + 1)) :=
      ⟨blockLen sched hD t * repeatCount sched hD t, hlt⟩
    have hj₀_mem : j₀ ∈ subdivIndices sched hD (t + 1) := by
      rw [mem_subdivIndices_iff]
      simp [j₀]
    have hdiv : j₀.val / blockLen sched hD t = repeatCount sched hD t :=
      Nat.mul_div_right _ (blockLen_pos sched hD t)
    have hq : repeatCount sched hD t ≤ j₀.val / blockLen sched hD t := hdiv.ge
    have hrem : (⟨j₀.val % blockLen sched hD t, Nat.mod_lt j₀.val (blockLen_pos sched hD t)⟩ :
        Fin (blockLen sched hD t)) = ⟨0, blockLen_pos sched hD t⟩ := by
      ext
      exact Nat.mul_mod_right _ _
    have hj₀_len : (stepInterval sched hD (t + 1) j₀).len = (1 : ℝ) / (2 : ℝ) ^ (t + 1) := by
      rw [stepInterval_succ_of_le_div sched hD t j₀ hq, hrem,
        ClosedSubinterval.subdivide_len, stepInterval_zero_index_len]
    exact hj₀_len ▸ Finset.le_sup' (f := fun j ↦ (stepInterval sched hD (t + 1) j).len) hj₀_mem

/-- The subdivided interval diameter $M_{k+1} = 1 / 2^{k+1}$ converges to $0$ as $k \to +\infty$.
-/
theorem tendsto_subdivMaxLen_zero (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Tendsto (fun k : ℕ ↦ subdivMaxLen sched hD (Nat.succ_pos k)) atTop (𝓝 0) := by
  have heq : (fun k : ℕ ↦ subdivMaxLen sched hD (Nat.succ_pos k)) =
      fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 1) := by
    ext k
    rw [subdivMaxLen_eq, one_div_pow]
  rw [heq]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

/-- Tail-subdivision bound: for $k \ge 1$, every interval among the last $b_{k-1}$ positions of
$B_k$ ($b_k - b_{k-1} \le j$) has length at most $1 / 2^k$. -/
theorem stepInterval_len_le_of_tail (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) {k : ℕ}
    (hk : 0 < k) (j : Fin (blockLen sched hD k))
    (hj : blockLen sched hD k - blockLen sched hD (k - 1) ≤ j.val) :
    (stepInterval sched hD k j).len ≤ (1 : ℝ) / (2 : ℝ) ^ k := by
  refine stepInterval_len_le_of_subdiv sched hD hk j (le_trans ?_ hj)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_one, blockLen_succ]
  have hpow : 1 ≤ (2 ^ (t + 1)) ^ blockLen sched hD t :=
    Nat.succ_le_of_lt (pow_pos (pow_pos zero_lt_two _) _)
  have hmul : blockLen sched hD t * repeatCount sched hD t + blockLen sched hD t ≤
      blockLen sched hD t * (repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hpow _)
  omega

end SubdividedDiameter

/-! ### Section 3.2: Two-block alignment and $D$-divisible orbit density -/

section AlignmentAndMinimality

/-- Subdivision-cover property (`main.tex` line 141): every $u \in B_t$ belongs to one of the
$(2^{t+1})^{b_t}$ subdivided $b_t$-sub-blocks of $B_{t+1}$. -/
theorem exists_subdiv_subblock_of_mem_blockSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ)
    {u : Fin (blockLen sched hD t) → unitInterval} (hu : u ∈ blockSet sched hD t) :
    ∃ idx : Fin ((2 ^ (t + 1)) ^ blockLen sched hD t),
      ∀ i : Fin (blockLen sched hD t),
        u i ∈ (stepInterval sched hD (t + 1)
          ⟨blockLen sched hD t * (repeatCount sched hD t + idx.val) + i.val,
            subblock_index_lt sched hD t (Nat.add_lt_add_left idx.isLt _) i⟩).carrier := by
  have hcov : ∀ i : Fin (blockLen sched hD t),
      ∃ c : Fin (2 ^ (t + 1)), u i ∈ ((stepInterval sched hD t i).subdivide (t + 1) c).carrier := by
    intro i
    have hmem : u i ∈ ⋃ c : Fin (2 ^ (t + 1)),
        ((stepInterval sched hD t i).subdivide (t + 1) c).carrier := by
      rw [ClosedSubinterval.iUnion_subdivide_carrier]; exact mem_blockSet_iff.mp hu i
    exact mem_iUnion.mp hmem
  choose c hc using hcov
  let idx := (subdivEquiv (blockLen sched hD t) (t + 1)).symm c
  refine ⟨idx, fun i ↦ ?_⟩
  let j : Fin (blockLen sched hD (t + 1)) :=
    ⟨blockLen sched hD t * (repeatCount sched hD t + idx.val) + i.val,
      subblock_index_lt sched hD t (Nat.add_lt_add_left idx.isLt _) i⟩
  have hdiv : j.val / blockLen sched hD t = repeatCount sched hD t + idx.val := by
    change (blockLen sched hD t * (repeatCount sched hD t + idx.val) + i.val) /
      blockLen sched hD t = _
    rw [Nat.mul_add_div (blockLen_pos sched hD t), Nat.div_eq_of_lt i.isLt, add_zero]
  have hq : repeatCount sched hD t ≤ j.val / blockLen sched hD t := by omega
  have hrem : (⟨j.val % blockLen sched hD t, Nat.mod_lt j.val (blockLen_pos sched hD t)⟩ :
      Fin (blockLen sched hD t)) = i := by
    ext
    change (blockLen sched hD t * (repeatCount sched hD t + idx.val) + i.val) %
      blockLen sched hD t = i.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hj_lt : j.val < blockLen sched hD t *
      (repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t) := by
    rw [← blockLen_succ]; exact j.isLt
  have hsub_idx : (⟨j.val / blockLen sched hD t - repeatCount sched hD t,
      by have := Nat.div_lt_of_lt_mul hj_lt; omega⟩ :
      Fin ((2 ^ (t + 1)) ^ blockLen sched hD t)) = idx := by
    ext; dsimp only; omega
  have hstep := stepInterval_succ_of_le_div sched hD t j hq
  rw [hstep, hrem, hsub_idx, Equiv.apply_symm_apply]
  exact hc i

/-- Displayed subdivision-cover identity (`main.tex` line 141): the union of the
$(2^{t+1})^{b_t}$ subdivided $b_t$-sub-blocks of $B_{t+1}$ equals $B_t$. -/
theorem iUnion_subdiv_subblocks_eq_blockSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ) :
    (⋃ idx : Fin ((2 ^ (t + 1)) ^ blockLen sched hD t),
      {u : Fin (blockLen sched hD t) → unitInterval |
        ∀ i : Fin (blockLen sched hD t),
          u i ∈ (stepInterval sched hD (t + 1)
            ⟨blockLen sched hD t * (repeatCount sched hD t + idx.val) + i.val,
              subblock_index_lt sched hD t (Nat.add_lt_add_left idx.isLt _) i⟩).carrier}) =
      blockSet sched hD t := by
  refine Subset.antisymm (iUnion_subset fun idx u hu i ↦ ?_) fun u hu ↦
    mem_iUnion.mpr (exists_subdiv_subblock_of_mem_blockSet sched hD t hu)
  exact stepInterval_subblock_carrier_subset sched hD t (Nat.add_lt_add_left idx.isLt _) i (hu i)

/-- Phase-reduction lemma for $0$-indexed phases: if $p_1$ is a $0$-indexed $B_{t+1}$-phase of $x$,
then $p_1 \bmod b_t$ is a $0$-indexed $B_t$-phase of $x$. -/
theorem mod_phase_mem_blockSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ)
    {x : ℤ → unitInterval} {p₁ : ℕ}
    (hp₁ : ∀ k : ℤ,
      (fun j : Fin (blockLen sched hD (t + 1)) ↦
        x ((p₁ : ℤ) + (blockLen sched hD (t + 1) : ℤ) * k + (j : ℤ))) ∈
        blockSet sched hD (t + 1))
    (m : ℤ) :
    (fun i : Fin (blockLen sched hD t) ↦
      x (((p₁ % blockLen sched hD t : ℕ) : ℤ) + (blockLen sched hD t : ℤ) * m + (i : ℤ))) ∈
      blockSet sched hD t := by
  let q₁ : ℕ := p₁ / blockLen sched hD t
  have hp_div : p₁ = blockLen sched hD t * q₁ + p₁ % blockLen sched hD t :=
    (Nat.div_add_mod p₁ (blockLen sched hD t)).symm
  let z := (hilbertCubeShift ^ (p₁ : ℤ)) x
  have hz : z ∈ zeroAlignedSet sched hD (t + 1) := by
    rw [mem_zeroAlignedSet_iff]; intro k
    rw [mem_blockSet_iff]; intro j; simp only [z, hilbertCubeShift_zpow_apply]
    have heq : (blockLen sched hD (t + 1) : ℤ) * k + (j : ℤ) + (p₁ : ℤ) =
        (p₁ : ℤ) + (blockLen sched hD (t + 1) : ℤ) * k + (j : ℤ) := by ring
    rw [heq]; exact mem_blockSet_iff.mp (hp₁ k) j
  have hz_t := mem_zeroAlignedSet_iff.mp (zeroAlignedSet_succ_subset sched hD t hz)
  rw [mem_blockSet_iff]; intro i
  have hi := mem_blockSet_iff.mp (hz_t (m - (q₁ : ℤ))) i
  simp only [z, hilbertCubeShift_zpow_apply] at hi
  have heq : (((p₁ % blockLen sched hD t : ℕ) : ℤ) + (blockLen sched hD t : ℤ) * m + (i : ℤ)) =
      (blockLen sched hD t : ℤ) * (m - (q₁ : ℤ)) + (i : ℤ) + (p₁ : ℤ) := by
    have hp_cast : (p₁ : ℤ) =
        (blockLen sched hD t : ℤ) * (q₁ : ℤ) + ((p₁ % blockLen sched hD t : ℕ) : ℤ) := by
      exact_mod_cast hp_div
    linarith
  rwa [heq]

private lemma dvd_one_sub_blockLen (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    (D : ℤ) ∣ 1 - (blockLen sched hD k : ℤ) := by
  have hmod_nat : blockLen sched hD k % D = 1 % D := blockLen_mod_eq sched hD k
  have hmod_int : (blockLen sched hD k : ℤ) % (D : ℤ) = (1 : ℤ) % (D : ℤ) := by
    exact_mod_cast hmod_nat
  exact Int.ModEq.dvd hmod_int

/-- Strengthened Section 3.2 alignment theorem: for any $x, y \in X$ and $\epsilon > 0$, there
exists $K \in \mathbb{Z}$ such that $d(\sigma^{D K}(x), y) < \epsilon$. -/
theorem exists_hilbertCubeDist_zpow_mul_lt (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    {x y : ℤ → unitInterval} (hx : x ∈ limitShiftSet sched hD)
    (hy : y ∈ limitShiftSet sched hD) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℤ, hilbertCubeDist ((hilbertCubeShift ^ ((D : ℤ) * K)) x) y < ε := by
  obtain ⟨L, hL_pos, hwin⟩ := exists_window_hilbertCubeDist_lt hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / ε)
  let N : ℕ := max N₀ (2 * L + 2)
  have hN_pos : 0 < N := by omega
  have hN_gt : 2 * L + 1 < N := by omega
  have hpow_N : (1 : ℝ) / (2 : ℝ) ^ N < ε / 4 := by
    have h1 : (4 / ε : ℝ) < (N₀ : ℝ) := hN₀
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have h3 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hlt : 4 / ε < (2 : ℝ) ^ N := by linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [div_lt_iff₀ hpos]
    have hmul := mul_lt_mul_of_pos_right hlt hε
    rw [div_mul_cancel₀ 4 hε.ne'] at hmul
    linarith
  have hpow_N1 : (1 : ℝ) / (2 : ℝ) ^ (N + 1) < ε / 4 := by
    refine lt_of_le_of_lt ?_ hpow_N
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ N))
  have hx_N1 : x ∈ stepShiftSet sched hD (N + 1) := mem_limitShiftSet_iff.mp hx (N + 1)
  have hy_N : y ∈ stepShiftSet sched hD N := mem_limitShiftSet_iff.mp hy N
  obtain ⟨p₁, hp₁_lt, hp₁⟩ := mem_stepShiftSet_iff_zero_indexed.mp hx_N1
  obtain ⟨q, hq_lt, hq⟩ := mem_stepShiftSet_iff_zero_indexed.mp hy_N
  let bN := blockLen sched hD N
  let bN1 := blockLen sched hD (N + 1)
  let rN := repeatCount sched hD N
  let nSub := (2 ^ (N + 1)) ^ bN
  have hbN_pos : 0 < bN := blockLen_pos sched hD N
  have hbN_z : (0 : ℤ) < (bN : ℤ) := Nat.cast_pos.mpr hbN_pos
  let p : ℕ := p₁ % bN
  let q₁ : ℕ := p₁ / bN
  have hp_div : (p₁ : ℤ) = (bN : ℤ) * (q₁ : ℤ) + (p : ℤ) := by
    exact_mod_cast (Nat.div_add_mod p₁ bN).symm
  have hp_N : ∀ m : ℤ,
      (fun i : Fin bN ↦ x ((p : ℤ) + (bN : ℤ) * m + (i : ℤ))) ∈ blockSet sched hD N :=
    mod_phase_mem_blockSet sched hD N hp₁
  let m₀ : ℤ := ((L : ℤ) - (q : ℤ)) / (bN : ℤ)
  let a : ℤ := (q : ℤ) + (bN : ℤ) * m₀
  have ha_le_L : a ≤ (L : ℤ) := by
    have hrem := Int.emod_nonneg ((L : ℤ) - (q : ℤ)) hbN_z.ne'
    have hdiv := Int.mul_ediv_add_emod ((L : ℤ) - (q : ℤ)) (bN : ℤ)
    dsimp [a, m₀]
    linarith
  have hL_lt_a : (L : ℤ) < a + (bN : ℤ) := by
    have hrem := Int.emod_lt_of_pos ((L : ℤ) - (q : ℤ)) hbN_z
    have hdiv := Int.mul_ediv_add_emod ((L : ℤ) - (q : ℤ)) (bN : ℤ)
    dsimp [a, m₀]
    linarith
  obtain ⟨idx, hidx_y⟩ := exists_subdiv_subblock_of_mem_blockSet sched hD N (hq m₀)
  let m₁ : ℕ := rN + idx.val
  have hm₁_lt : m₁ < rN + nSub := Nat.add_lt_add_left idx.isLt rN
  let M₀ : ℤ := (bN : ℤ) * ((q₁ : ℤ) + (m₁ : ℤ) - m₀) + (p : ℤ) - (q : ℤ)
  have hall_k : ∀ k : ℤ, ∀ n : ℤ, -(L : ℤ) ≤ n → n ≤ (L : ℤ) →
      |(((hilbertCubeShift ^ (M₀ + (bN1 : ℤ) * k)) x) n : ℝ) - (y n : ℝ)| < ε / 4 := by
    intro k n hn_lo hn_hi
    rw [hilbertCubeShift_zpow_apply]
    by_cases hna : a ≤ n
    · have hi_nonneg : 0 ≤ n - a := sub_nonneg.mpr hna
      have hi_lt_z : n - a < (bN : ℤ) := by linarith
      let i : Fin bN := ⟨(n - a).toNat, by omega⟩
      have hi_coe : (i.val : ℤ) = n - a := Int.toNat_of_nonneg hi_nonneg
      have hn_eq : n = (q : ℤ) + (bN : ℤ) * m₀ + (i.val : ℤ) := by dsimp [a] at hi_coe; linarith
      let jSub : Fin bN1 := ⟨bN * m₁ + i.val, subblock_index_lt sched hD N hm₁_lt i⟩
      have hshift_idx : n + (M₀ + (bN1 : ℤ) * k) =
          (p₁ : ℤ) + (bN1 : ℤ) * k + (jSub.val : ℤ) := by
        have hj_coe : (jSub.val : ℤ) = (bN : ℤ) * (m₁ : ℤ) + (i.val : ℤ) := by
          exact_mod_cast (rfl : jSub.val = bN * m₁ + i.val)
        rw [hn_eq, hj_coe]
        dsimp [M₀]
        linarith
      have hx_mem : x (n + (M₀ + (bN1 : ℤ) * k)) ∈
          (stepInterval sched hD (N + 1) jSub).carrier := by
        rw [hshift_idx]
        exact mem_blockSet_iff.mp (hp₁ k) jSub
      have hy_mem : y n ∈ (stepInterval sched hD (N + 1) jSub).carrier := by
        rw [hn_eq]
        exact hidx_y i
      have hdist := ClosedSubinterval.dist_le_len hx_mem hy_mem
      have hjSub_sub : bN * rN ≤ jSub.val := by
        dsimp [jSub, m₁]
        have hmul : bN * rN ≤ bN * (rN + idx.val) := Nat.mul_le_mul_left bN (Nat.le_add_right _ _)
        omega
      have hlen_le : (stepInterval sched hD (N + 1) jSub).len ≤ (1 : ℝ) / (2 : ℝ) ^ (N + 1) :=
        stepInterval_len_le_of_subdiv sched hD (Nat.succ_pos N) jSub hjSub_sub
      exact (hdist.trans hlen_le).trans_lt hpow_N1
    · push Not at hna
      have hbN1_ge : 2 * L + 1 ≤ blockLen sched hD (N - 1) :=
        le_trans (by omega : 2 * L + 1 ≤ N - 1) (le_blockLen sched hD (N - 1))
      have hbN_gt_2L : (2 * (L : ℤ)) < (bN : ℤ) := by
        have hlt_b : blockLen sched hD (N - 1) < bN := by
          have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
          simpa [bN, hN_eq] using blockLen_lt_succ sched hD (N - 1)
        omega
      have hi_nonneg : 0 ≤ n - (a - (bN : ℤ)) := by linarith
      have hi_lt_z : n - (a - (bN : ℤ)) < (bN : ℤ) := by linarith
      let i : Fin bN := ⟨(n - (a - (bN : ℤ))).toNat, by omega⟩
      have hi_coe : (i.val : ℤ) = n - (a - (bN : ℤ)) := Int.toNat_of_nonneg hi_nonneg
      have hn_eq : n = (q : ℤ) + (bN : ℤ) * (m₀ - 1) + (i.val : ℤ) := by
        dsimp [a] at hi_coe
        linarith
      let m₂ : ℤ := (q₁ : ℤ) + (m₁ : ℤ) + ((rN + nSub : ℕ) : ℤ) * k - 1
      have hshift_idx : n + (M₀ + (bN1 : ℤ) * k) =
          (p : ℤ) + (bN : ℤ) * m₂ + (i.val : ℤ) := by
        have hbN1_eq : (bN1 : ℤ) = (bN : ℤ) * ((rN + nSub : ℕ) : ℤ) := by
          exact_mod_cast blockLen_succ sched hD N
        rw [hn_eq, hbN1_eq]
        dsimp [M₀, m₂]
        ring
      have hx_mem : x (n + (M₀ + (bN1 : ℤ) * k)) ∈ (stepInterval sched hD N i).carrier := by
        rw [hshift_idx]
        exact mem_blockSet_iff.mp (hp_N m₂) i
      have hy_mem : y n ∈ (stepInterval sched hD N i).carrier := by
        rw [hn_eq]
        exact mem_blockSet_iff.mp (hq (m₀ - 1)) i
      have hdist := ClosedSubinterval.dist_le_len hx_mem hy_mem
      have hi_tail : bN - blockLen sched hD (N - 1) ≤ i.val := by
        have h1 : (bN : ℤ) - 2 * (L : ℤ) ≤ (i.val : ℤ) := by linarith
        omega
      have hlen_le : (stepInterval sched hD N i).len ≤ (1 : ℝ) / (2 : ℝ) ^ N :=
        stepInterval_len_le_of_tail sched hD hN_pos i hi_tail
      exact (hdist.trans hlen_le).trans_lt hpow_N
  obtain ⟨c, hc⟩ := dvd_one_sub_blockLen sched hD (N + 1)
  refine ⟨c * M₀, ?_⟩
  have hDK : (D : ℤ) * (c * M₀) = M₀ + (bN1 : ℤ) * (-M₀) := by
    calc (D : ℤ) * (c * M₀)
        = ((D : ℤ) * c) * M₀ := (mul_assoc _ _ _).symm
      _ = (1 - (bN1 : ℤ)) * M₀ := by rw [← hc]
      _ = M₀ + (bN1 : ℤ) * (-M₀) := by ring
  rw [hDK]
  exact hwin _ y (hall_k (-M₀))

/-- Orbit-density corollary in `hilbertCubeDist`: for any $x, y \in X$ and $\epsilon > 0$, some
shift translate $\sigma^M(x)$ lies within distance $\epsilon$ of $y$. -/
theorem exists_hilbertCubeDist_zpow_lt (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    {x y : ℤ → unitInterval} (hx : x ∈ limitShiftSet sched hD)
    (hy : y ∈ limitShiftSet sched hD) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℤ, hilbertCubeDist ((hilbertCubeShift ^ M) x) y < ε := by
  obtain ⟨K, hK⟩ := exists_hilbertCubeDist_zpow_mul_lt sched hD hx hy hε
  exact ⟨(D : ℤ) * K, hK⟩

/-- Every $\sigma^D$-orbit in `↥(limitShiftSet sched hD)` is dense. -/
theorem dense_orbit_subshiftHomeomorph_zpow_D (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (x : ↥(limitShiftSet sched hD)) :
    Dense (Set.range fun k : ℤ ↦ (((subshiftHomeomorph sched hD) ^ (D : ℤ)) ^ k) x) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨y, hyU⟩
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV_open, rfl⟩
  obtain ⟨ε, hε_pos, hball⟩ := (isOpen_iff_hilbertCubeDist V).mp hV_open y.1 hyU
  obtain ⟨k, hk⟩ := exists_hilbertCubeDist_zpow_mul_lt sched hD x.2 y.2 hε_pos
  refine ⟨(((subshiftHomeomorph sched hD) ^ (D : ℤ)) ^ k) x, ?_, ⟨k, rfl⟩⟩
  rw [mem_preimage, ← zpow_mul, coe_subshiftHomeomorph_zpow]
  exact hball _ hk

/-- Minimality of $(X, \sigma|_X)$ (`main.tex` Section 3.2): for every $x \in X$, the two-sided
orbit $\{\sigma^n(x) : n \in \mathbb{Z}\}$ is dense in $X$. -/
theorem dense_orbit_subshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (x : ↥(limitShiftSet sched hD)) :
    Dense (Set.range fun n : ℤ ↦ ((subshiftHomeomorph sched hD) ^ n) x) := by
  refine (dense_orbit_subshiftHomeomorph_zpow_D sched hD x).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨(D : ℤ) * k, by dsimp; rw [← zpow_mul]⟩

/-- `AddAction.IsMinimal` formulation for the $\mathbb{Z}$-flow of `subshiftHomeomorph sched hD`.
-/
theorem addAction_isMinimal_subshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    @AddAction.IsMinimal ℤ ↥(limitShiftSet sched hD) _ _
      (subshiftHomeomorph sched hD).flow.toAddAction :=
  let _ : AddAction ℤ ↥(limitShiftSet sched hD) := (subshiftHomeomorph sched hD).flow.toAddAction
  ⟨dense_orbit_subshiftHomeomorph sched hD⟩

/-- `AddAction.IsMinimal` formulation for the $\mathbb{Z}$-flow of
`(subshiftHomeomorph sched hD) ^ (D : ℤ)`. -/
theorem addAction_isMinimal_subshiftHomeomorph_zpow_D (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    @AddAction.IsMinimal ℤ ↥(limitShiftSet sched hD) _ _
      ((subshiftHomeomorph sched hD) ^ (D : ℤ)).flow.toAddAction :=
  let _ : AddAction ℤ ↥(limitShiftSet sched hD) :=
    ((subshiftHomeomorph sched hD) ^ (D : ℤ)).flow.toAddAction
  ⟨dense_orbit_subshiftHomeomorph_zpow_D sched hD⟩

private lemma isMinimalSubset_univ_of_dense_zpow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] (T : X ≃ₜ X)
    (hdense : ∀ x : X, Dense (Set.range fun n : ℤ ↦ (T ^ n) x)) :
    Dynamics.IsMinimalSubset (⇑T) (Set.univ : Set X) := by
  obtain ⟨M, hM⟩ := Dynamics.exists_isMinimalSubset_univ (⇑T)
  have himg : ⇑T '' M = M := hM.image_eq_of_isCompact T.continuous hM.isClosed.isCompact
  have hsymm : MapsTo (⇑T.symm) M M := by
    intro y hy
    rw [← himg] at hy
    rcases hy with ⟨x, hxM, rfl⟩
    simpa using hxM
  have hzpow : ∀ n : ℤ, MapsTo ⇑(T ^ n) M M := by
    intro n
    cases n with
    | ofNat k =>
      have heq : ⇑(T ^ (k : ℤ)) = (⇑T)^[k] :=
        funext (Dynamics.homeomorph_zpow_natCast_eq_iterate T k)
      rw [Int.ofNat_eq_natCast, heq]
      exact hM.mapsTo.iterate k
    | negSucc k =>
      have heq : ⇑(T ^ Int.negSucc k) = (⇑T.symm)^[k + 1] := by
        ext x
        have hneg : Int.negSucc k = - ((k + 1 : ℕ) : ℤ) := rfl
        rw [hneg, ← Dynamics.homeomorph_symm_zpow_apply,
          Dynamics.homeomorph_zpow_natCast_eq_iterate]
      rw [heq]
      exact hsymm.iterate (k + 1)
  obtain ⟨x₀, hx₀⟩ := hM.nonempty
  have horb_sub : (Set.range fun n : ℤ ↦ (T ^ n) x₀) ⊆ M := by
    rintro _ ⟨n, rfl⟩
    exact hzpow n hx₀
  have hM_univ : M = Set.univ :=
    Subset.antisymm (subset_univ M) ((hdense x₀).closure_eq ▸ closure_minimal horb_sub hM.isClosed)
  rwa [← hM_univ]

/-- Forward-orbit minimality (`Dynamics.IsMinimalSubset`) of `subshiftHomeomorph sched hD` on
`Set.univ`. -/
theorem isMinimalSubset_univ_subshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Dynamics.IsMinimalSubset ⇑(subshiftHomeomorph sched hD)
      (Set.univ : Set ↥(limitShiftSet sched hD)) :=
  isMinimalSubset_univ_of_dense_zpow (subshiftHomeomorph sched hD)
    (dense_orbit_subshiftHomeomorph sched hD)

/-- Forward-orbit minimality (`Dynamics.IsMinimalSubset`) of
`(subshiftHomeomorph sched hD) ^ (D : ℤ)` on `Set.univ`. -/
theorem isMinimalSubset_univ_subshiftHomeomorph_zpow_D (sched : EtaSchedule) {D : ℕ}
    (hD : 0 < D) :
    Dynamics.IsMinimalSubset ⇑((subshiftHomeomorph sched hD) ^ (D : ℤ))
      (Set.univ : Set ↥(limitShiftSet sched hD)) :=
  isMinimalSubset_univ_of_dense_zpow ((subshiftHomeomorph sched hD) ^ (D : ℤ))
    (dense_orbit_subshiftHomeomorph_zpow_D sched hD)

/-- `(↥(limitShiftSet sched hD), subshiftHomeomorph sched hD)` embeds dynamically in the Hilbert
cube shift `(ℤ → unitInterval, hilbertCubeShift)`. -/
theorem dynamicalEmbedsIn_hilbertCubeShift (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Dynamics.DynamicalEmbedsIn ⇑(subshiftHomeomorph sched hD) ⇑hilbertCubeShift :=
  Dynamics.dynamicalEmbedsIn_of_continuous_injective_equivariant
    continuous_subtype_val Subtype.val_injective fun _ ↦ rfl

/-! ### Conjugacy of $(X, \sigma^D)$ onto a minimal subshift of $([0, 1]^D)^\mathbb{Z}$ -/

/-- Image $X^{(D)} \subseteq ([0, 1]^D)^\mathbb{Z}$ of `limitShiftSet sched hD` under the $D$-block
grouping homeomorphism `hilbertCubeBlockHomeomorph hD`. -/
def limitBlockShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Set (ℤ → Fin D → unitInterval) :=
  hilbertCubeBlockHomeomorph hD '' limitShiftSet sched hD

/-- Definitional formula for `limitBlockShiftSet`. -/
theorem limitBlockShiftSet_def (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    limitBlockShiftSet sched hD = hilbertCubeBlockHomeomorph hD '' limitShiftSet sched hD := rfl

@[simp, grind =]
theorem mem_limitBlockShiftSet_iff {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {y : ℤ → Fin D → unitInterval} :
    y ∈ limitBlockShiftSet sched hD ↔
      (hilbertCubeBlockHomeomorph hD).symm y ∈ limitShiftSet sched hD := by
  rw [limitBlockShiftSet_def]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
    fun hy ↦ ⟨_, hy, (hilbertCubeBlockHomeomorph hD).apply_symm_apply y⟩⟩

/-- Closedness of `limitBlockShiftSet sched hD` in `ℤ → Fin D → unitInterval`. -/
theorem isClosed_limitBlockShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    IsClosed (limitBlockShiftSet sched hD) := by
  rw [limitBlockShiftSet_def]
  exact (hilbertCubeBlockHomeomorph hD).isClosedMap _ (isClosed_limitShiftSet sched hD)

/-- Nonemptiness of `limitBlockShiftSet sched hD`. -/
theorem nonempty_limitBlockShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    (limitBlockShiftSet sched hD).Nonempty :=
  (nonempty_limitShiftSet sched hD).image _

/-- Two-sided invariance of `limitBlockShiftSet sched hD` under all integer powers of
`hilbertCubeShiftFin D`. -/
theorem mapsTo_zpow_limitBlockShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℤ) :
    MapsTo ⇑(hilbertCubeShiftFin D ^ k)
      (limitBlockShiftSet sched hD) (limitBlockShiftSet sched hD) := by
  rintro _ ⟨x, hx, rfl⟩
  have hsemi : Function.Semiconj ⇑(hilbertCubeBlockHomeomorph hD)
      ⇑((hilbertCubeShift ^ (D : ℤ)) ^ k) ⇑(hilbertCubeShiftFin D ^ k) :=
    Function.Semiconj.homeomorph_zpow_right (hilbertCubeBlockHomeomorph_conj hD) k
  rw [← hsemi.eq x, ← zpow_mul]
  exact ⟨(hilbertCubeShift ^ ((D : ℤ) * k)) x,
    mapsTo_zpow_limitShiftSet sched hD ((D : ℤ) * k) hx, rfl⟩

/-- Bundled `SymbolicDynamics.FullShift.Subshift (Fin D → unitInterval) ℤ` with carrier
`limitBlockShiftSet sched hD`. -/
def limitBlockSubshift (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    SymbolicDynamics.FullShift.Subshift (Fin D → unitInterval) ℤ where
  carrier := limitBlockShiftSet sched hD
  isClosed := isClosed_limitBlockShiftSet sched hD
  mapsTo k y hy :=
    hilbertCubeShiftFin_zpow_eq_shift k y ▸ mapsTo_zpow_limitBlockShiftSet sched hD k hy

@[simp] theorem coe_limitBlockSubshift (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    ((limitBlockSubshift sched hD : SymbolicDynamics.FullShift.Subshift (Fin D → unitInterval) ℤ) :
      Set (ℤ → Fin D → unitInterval)) = limitBlockShiftSet sched hD := rfl

/-- Compactness of `↥(limitBlockShiftSet sched hD)`. -/
instance instCompactSpaceLimitBlockShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    CompactSpace ↥(limitBlockShiftSet sched hD) :=
  isCompact_iff_compactSpace.mp (isClosed_limitBlockShiftSet sched hD).isCompact

/-- Nonemptiness of `↥(limitBlockShiftSet sched hD)`. -/
instance instNonemptyLimitBlockShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Nonempty ↥(limitBlockShiftSet sched hD) :=
  (nonempty_limitBlockShiftSet sched hD).to_subtype

/-- Restricted shift homeomorphism on `↥(limitBlockShiftSet sched hD)` inside
$([0, 1]^D)^\mathbb{Z}$. -/
def blockSubshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    ↥(limitBlockShiftSet sched hD) ≃ₜ ↥(limitBlockShiftSet sched hD) where
  toFun y := ⟨hilbertCubeShiftFin D y.1,
    by simpa using mapsTo_zpow_limitBlockShiftSet sched hD 1 y.2⟩
  invFun y := ⟨(hilbertCubeShiftFin D).symm y.1, by
    have heq : (hilbertCubeShiftFin D ^ (-1 : ℤ)) y.1 = (hilbertCubeShiftFin D).symm y.1 := by
      ext m; simp
    exact heq ▸ mapsTo_zpow_limitBlockShiftSet sched hD (-1) y.2⟩
  left_inv y := Subtype.ext ((hilbertCubeShiftFin D).symm_apply_apply y.1)
  right_inv y := Subtype.ext ((hilbertCubeShiftFin D).apply_symm_apply y.1)
  continuous_toFun :=
    ((hilbertCubeShiftFin D).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((hilbertCubeShiftFin D).symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_blockSubshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (y : ↥(limitBlockShiftSet sched hD)) :
    ((blockSubshiftHomeomorph sched hD y : ↥(limitBlockShiftSet sched hD)) :
      ℤ → Fin D → unitInterval) = hilbertCubeShiftFin D y.1 := rfl

@[simp, grind =]
theorem coe_blockSubshiftHomeomorph_zpow (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℤ)
    (y : ↥(limitBlockShiftSet sched hD)) :
    ((((blockSubshiftHomeomorph sched hD) ^ k) y : ↥(limitBlockShiftSet sched hD)) :
      ℤ → Fin D → unitInterval) = (hilbertCubeShiftFin D ^ k) y.1 :=
  (Function.Semiconj.homeomorph_zpow_right
    (u := (Subtype.val : ↥(limitBlockShiftSet sched hD) → ℤ → Fin D → unitInterval))
    (fun _ ↦ rfl) k).eq y

/-- Restricted $D$-block grouping homeomorphism between `↥(limitShiftSet sched hD)` and
`↥(limitBlockShiftSet sched hD)`. -/
def limitBlockConjugacy (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    ↥(limitShiftSet sched hD) ≃ₜ ↥(limitBlockShiftSet sched hD) :=
  (hilbertCubeBlockHomeomorph hD).image (limitShiftSet sched hD)

@[simp, grind =]
theorem coe_limitBlockConjugacy (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (x : ↥(limitShiftSet sched hD)) :
    ((limitBlockConjugacy sched hD x : ↥(limitBlockShiftSet sched hD)) :
      ℤ → Fin D → unitInterval) = hilbertCubeBlockHomeomorph hD x.1 := rfl

/-- `limitBlockConjugacy sched hD` topologically conjugates `(subshiftHomeomorph sched hD) ^ D` to
`blockSubshiftHomeomorph sched hD`. -/
theorem isTopologicalConjugacy_limitBlockConjugacy (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    (limitBlockConjugacy sched hD).IsTopologicalConjugacy
      ⇑((subshiftHomeomorph sched hD) ^ (D : ℤ)) ⇑(blockSubshiftHomeomorph sched hD) := by
  intro x
  apply Subtype.ext
  rw [coe_limitBlockConjugacy, coe_blockSubshiftHomeomorph, coe_limitBlockConjugacy,
    coe_subshiftHomeomorph_zpow, hilbertCubeBlockHomeomorph_conj]

/-- Minimality of `(↥(limitBlockShiftSet sched hD), blockSubshiftHomeomorph sched hD)`: every
two-sided orbit in $X^{(D)}$ is dense. -/
theorem dense_orbit_blockSubshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (y : ↥(limitBlockShiftSet sched hD)) :
    Dense (Set.range fun k : ℤ ↦ ((blockSubshiftHomeomorph sched hD) ^ k) y) := by
  let x := (limitBlockConjugacy sched hD).symm y
  have hy_eq : y = limitBlockConjugacy sched hD x :=
    ((limitBlockConjugacy sched hD).apply_symm_apply y).symm
  rw [hy_eq]
  have hconj : Function.Semiconj ⇑(limitBlockConjugacy sched hD)
      ⇑((subshiftHomeomorph sched hD) ^ (D : ℤ)) ⇑(blockSubshiftHomeomorph sched hD) :=
    isTopologicalConjugacy_limitBlockConjugacy sched hD
  have horb : (Set.range fun k : ℤ ↦
      ((blockSubshiftHomeomorph sched hD) ^ k) (limitBlockConjugacy sched hD x)) =
      ⇑(limitBlockConjugacy sched hD) ''
        Set.range fun k : ℤ ↦ (((subshiftHomeomorph sched hD) ^ (D : ℤ)) ^ k) x := by
    ext z
    simp only [mem_range, mem_image, exists_exists_eq_and]
    exact exists_congr fun k ↦ by rw [(Function.Semiconj.homeomorph_zpow_right hconj k).eq x]
  rw [horb]
  exact (limitBlockConjugacy sched hD).surjective.denseRange.dense_image
    (limitBlockConjugacy sched hD).continuous
    (dense_orbit_subshiftHomeomorph_zpow_D sched hD x)

/-- `AddAction.IsMinimal` formulation for `blockSubshiftHomeomorph sched hD`. -/
theorem addAction_isMinimal_blockSubshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    @AddAction.IsMinimal ℤ ↥(limitBlockShiftSet sched hD) _ _
      (blockSubshiftHomeomorph sched hD).flow.toAddAction :=
  let _ : AddAction ℤ ↥(limitBlockShiftSet sched hD) :=
    (blockSubshiftHomeomorph sched hD).flow.toAddAction
  ⟨dense_orbit_blockSubshiftHomeomorph sched hD⟩

/-- Forward-orbit minimality (`Dynamics.IsMinimalSubset`) of `blockSubshiftHomeomorph sched hD` on
`Set.univ`. -/
theorem isMinimalSubset_univ_blockSubshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Dynamics.IsMinimalSubset ⇑(blockSubshiftHomeomorph sched hD)
      (Set.univ : Set ↥(limitBlockShiftSet sched hD)) :=
  isMinimalSubset_univ_of_dense_zpow (blockSubshiftHomeomorph sched hD)
    (dense_orbit_blockSubshiftHomeomorph sched hD)

/-- `(↥(limitBlockShiftSet sched hD), blockSubshiftHomeomorph sched hD)` embeds dynamically in
$([0, 1]^D)^\mathbb{Z}$ under `hilbertCubeShiftFin D`. -/
theorem dynamicalEmbedsIn_blockSubshift_hilbertCubeShiftFin (sched : EtaSchedule) {D : ℕ}
    (hD : 0 < D) :
    Dynamics.DynamicalEmbedsIn ⇑(blockSubshiftHomeomorph sched hD) ⇑(hilbertCubeShiftFin D) :=
  Dynamics.dynamicalEmbedsIn_of_continuous_injective_equivariant
    continuous_subtype_val Subtype.val_injective fun _ ↦ rfl

/-- `(↥(limitShiftSet sched hD), (subshiftHomeomorph sched hD) ^ D)` embeds dynamically in
$([0, 1]^D)^\mathbb{Z}$ under `hilbertCubeShiftFin D`. -/
theorem dynamicalEmbedsIn_hilbertCubeShiftFin (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Dynamics.DynamicalEmbedsIn
      ⇑((subshiftHomeomorph sched hD) ^ (D : ℤ)) ⇑(hilbertCubeShiftFin D) := by
  have hconj : Dynamics.IsTopologicallyConjugate
      ⇑((subshiftHomeomorph sched hD) ^ (D : ℤ)) ⇑(blockSubshiftHomeomorph sched hD) :=
    ⟨limitBlockConjugacy sched hD, isTopologicalConjugacy_limitBlockConjugacy sched hD⟩
  exact hconj.dynamicalEmbedsIn.trans
    (dynamicalEmbedsIn_blockSubshift_hilbertCubeShiftFin sched hD)

end AlignmentAndMinimality

end

end Papers.arxiv_2102_10339
