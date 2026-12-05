module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Aidin Ferdowsi, Walid Saad,
   "Distributed Generative Adversarial Networks for mmWaveChannel Modeling in Wireless UAV
   Networks", arXiv:2102.10836 (v1), https://arxiv.org/abs/2102.10836. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10836.DistributedGAN
public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Probability.ProductMeasure

/-!
# Multi-Hop Digraph Mixture Propagation and Bernoulli Trial Coverage Process

This module provides the digraph propagation dynamics and genuine product-measure probability
foundation underlying Section III-B (Theorem 1, ``, Eq. (7)) of `arXiv:2102.10836v1`:

1. **Multi-hop digraph mixture propagation dynamics**:
   - `multiHopWeight`: the exact weight placed on UAV $u$'s original data distribution inside UAV
     $v$'s generator mixture after $t$ iterations of homogeneous local-and-in-neighbor averaging
     with sample sharing ratio $\eta$ and in-degree parameter $N$;
   - `multiHopWeight_eq_zero_of_lt_dist` and `exists_multiHopWeight_eq_zero_of_lt_diam`: zero
     sample mass crosses any directed pair $(u, v)$ in strictly fewer than `G.dist u v` iterations,
     so full propagation requires at least `G.diam` iterations;
   - `pow_le_multiHopWeight_dist`, `multiHopWeight_pos_iff_dist_le`, and
     `forall_multiHopWeight_pos_iff_diam_le`: sharp positivity characterization showing that every
     ordered pair $(u, v)$ receives positive sample mass at iteration $T$ if and only if
     $G.\mathrm{diam} \le T$;
   - `sum_multiHopWeight_eq_one`: column-stochasticity on $N$-in-regular digraphs;
   - `multiHopWeight_eq_pow_of_inDegree_eq_one`: exact shortest-path weight
     $(\eta / (1 + \eta))^{G.\mathrm{dist}\ u\ v}$ along $1$-in-regular strongly connected
     digraphs (such as directed rings), showing why the literal printed Eq. (7) denominator
     exponent $j - 1$ misses one factor of $1 + N\eta$.
2. **Genuine Bernoulli trial process on `MeasureTheory.Measure.infinitePi`**:
   - `bernoulliStepMeasure`: probability measure on `Bool` for a single Bernoulli coverage trial;
   - `bernoulliProcessMeasure`: infinite product probability measure `Measure.infinitePi` on the
     canonical sample space `ℕ → Bool` of independent iteration outcomes;
   - `coverageEvent` and `coverageEventProb`: the genuine measurable event
     $\{\omega \mid \exists i \in \{1, \dots, T\}, \omega(i) = \mathrm{true}\}$ and its real
     probability under `bernoulliProcessMeasure`;
   - `coverageEventProb_eq_one_sub_prod` and `coverageEventProb_eq_sum_firstSuccess`: rigorous
     derivation of both the complement-product formula $1 - \prod_{j=1}^T (1 - q_j)$ and the
     first-success sum $\sum_{i=1}^T \left(\prod_{j=1}^{i-1} (1 - q_j)\right) q_i$ directly from
     `Measure.infinitePi_pi`.

## Main declarations

- `Papers.arxiv_2102_10836.multiHopWeight`
- `Papers.arxiv_2102_10836.multiHopWeight_pos_iff_dist_le`
- `Papers.arxiv_2102_10836.forall_multiHopWeight_pos_iff_diam_le`
- `Papers.arxiv_2102_10836.sum_multiHopWeight_eq_one`
- `Papers.arxiv_2102_10836.multiHopWeight_eq_pow_of_inDegree_eq_one`
- `Papers.arxiv_2102_10836.bernoulliStepMeasure`
- `Papers.arxiv_2102_10836.bernoulliProcessMeasure`
- `Papers.arxiv_2102_10836.coverageEvent`
- `Papers.arxiv_2102_10836.coverageEventProb`
- `Papers.arxiv_2102_10836.coverageEventProb_eq_one_sub_prod`
- `Papers.arxiv_2102_10836.coverageEventProb_eq_sum_firstSuccess`

## Source correspondence

- `UAV_channelMap_Distributed_GAN.tex`:
  - Section III-B (``, Theorem 1 proof sketch, lines 333–347): multi-hop weight
    propagation `multiHopWeight` and independent-trial coverage probability `coverageEventProb`.
  - All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10836

open Finset MeasureTheory
open scoped ENNReal

/-! ### Part A: Multi-Hop Digraph Mixture Propagation Dynamics -/

section MultiHopDynamics

variable {ι : Type*}

/-- The multi-hop mixture propagation weight from source UAV `u` to target UAV `v` after `t`
iterations in a directed communication network `G : Digraph ι` with sharing ratio `eta` and
homogeneous in-degree parameter `N`. At `t = 0` each UAV holds only its own data (`δ_{u, v}`); at
each subsequent iteration, local data retains weight `1 / (1 + N * eta)` while each in-neighbor's
mixture contributes with factor `eta / (1 + N * eta)`. -/
noncomputable def multiHopWeight [Fintype ι] (G : Digraph ι) (eta : ℝ) (N : ℕ) :
    ℕ → ι → ι → ℝ
  | 0, u, v => by classical exact if u = v then 1 else 0
  | t + 1, u, v => by
      classical
      exact (if u = v then 1 / (1 + (N : ℝ) * eta) else 0) +
        (eta / (1 + (N : ℝ) * eta)) *
          ∑ w ∈ inNeighbors G v, multiHopWeight G eta N t u w

/-- Base case (`t = 0`) of `multiHopWeight`. -/
@[simp]
theorem multiHopWeight_zero [Fintype ι] [DecidableEq ι] (G : Digraph ι) (eta : ℝ) (N : ℕ)
    (u v : ι) :
    multiHopWeight G eta N 0 u v = if u = v then 1 else 0 := by
  rw [multiHopWeight]
  split_ifs <;> rfl

/-- Recursive step (`t + 1`) of `multiHopWeight`. -/
@[simp]
theorem multiHopWeight_succ [Fintype ι] [DecidableEq ι] (G : Digraph ι) (eta : ℝ) (N : ℕ)
    (t : ℕ) (u v : ι) :
    multiHopWeight G eta N (t + 1) u v =
      (if u = v then 1 / (1 + (N : ℝ) * eta) else 0) +
        (eta / (1 + (N : ℝ) * eta)) *
          ∑ w ∈ inNeighbors G v, multiHopWeight G eta N t u w := by
  rw [multiHopWeight]
  split_ifs <;> rfl

/-- Helper: decomposing a directed walk of positive length at its final arc. -/
private lemma exists_adj_of_arrowWalk_length_succ {G : Digraph ι} {u v : ι} {d : ℕ}
    (p : TauCeti.ArrowWalk G.AdjHom u v) (hp : p.length = d + 1) :
    ∃ w : ι, G.Adj w v ∧ ∃ q : TauCeti.ArrowWalk G.AdjHom u w, q.length = d := by
  cases p with
  | nil => simp at hp
  | @cons w _ q h =>
    exact ⟨w, h.down, q, by simpa using hp⟩

/-- Helper: if `G` is strongly connected and `G.dist u v = d + 1`, then there is an in-neighbor `w`
of `v` at distance `d` from `u`. -/
private lemma exists_inNeighbor_dist_eq {G : Digraph ι} (hSC : G.IsStronglyConnected)
    {u v : ι} {d : ℕ} (hd : G.dist u v = d + 1) :
    ∃ w : ι, G.Adj w v ∧ G.dist u w = d := by
  obtain ⟨p, _, hp⟩ := hSC.exists_isPath_length_eq_dist u v
  rw [hd] at hp
  obtain ⟨w, hwv, q, hq⟩ := exists_adj_of_arrowWalk_length_succ p hp
  have hle : G.dist u w ≤ d := hq ▸ hSC.dist_le_length q
  have htri : G.dist u v ≤ G.dist u w + G.dist w v := hSC.dist_triangle u w v
  have h1 : G.dist w v ≤ 1 := hSC.dist_le_of_adj hwv
  exact ⟨w, hwv, by omega⟩

/-- For every `eta ≥ 0`, `multiHopWeight G eta N t u v` is nonnegative. -/
theorem multiHopWeight_nonneg [Fintype ι] {G : Digraph ι} {eta : ℝ} {N : ℕ}
    (heta : 0 ≤ eta) (t : ℕ) (u v : ι) :
    0 ≤ multiHopWeight G eta N t u v := by
  classical
  have hden : 0 < 1 + (N : ℝ) * eta := by
    have : 0 ≤ (N : ℝ) * eta := mul_nonneg (Nat.cast_nonneg N) heta
    linarith
  induction t generalizing v with
  | zero =>
    rw [multiHopWeight_zero]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [multiHopWeight_succ]
    refine add_nonneg ?_ (mul_nonneg (div_nonneg heta hden.le)
      (Finset.sum_nonneg fun w _ ↦ ih w))
    split_ifs
    · exact div_nonneg zero_le_one hden.le
    · exact le_rfl

/-- In a strongly connected digraph `G`, no sample mass propagates from `u` to `v` in strictly fewer
than `G.dist u v` iterations. -/
theorem multiHopWeight_eq_zero_of_lt_dist [Fintype ι] {G : Digraph ι}
    (hSC : G.IsStronglyConnected) (eta : ℝ) (N : ℕ) {t : ℕ} {u v : ι}
    (ht : t < G.dist u v) :
    multiHopWeight G eta N t u v = 0 := by
  classical
  induction t generalizing v with
  | zero =>
    rw [multiHopWeight_zero]
    have hne : u ≠ v := by
      intro h
      subst h
      simp [Digraph.dist_self] at ht
    simp [hne]
  | succ t ih =>
    rw [multiHopWeight_succ]
    have hne : u ≠ v := by
      intro h
      subst h
      simp [Digraph.dist_self] at ht
    have hsum : ∑ w ∈ inNeighbors G v, multiHopWeight G eta N t u w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ih ?_
      have hadj : G.Adj w v := mem_inNeighbors_iff.mp hw
      have htri : G.dist u v ≤ G.dist u w + G.dist w v := hSC.dist_triangle u w v
      have h1 : G.dist w v ≤ 1 := hSC.dist_le_of_adj hadj
      omega
    simp [hne, hsum]

/-- In any nonempty finite strongly connected digraph `G`, for every iteration `T < G.diam`, there
exists a pair of vertices `(u, v)` with zero propagated weight at iteration `T`. -/
theorem exists_multiHopWeight_eq_zero_of_lt_diam [Fintype ι] [Nonempty ι] {G : Digraph ι}
    (hSC : G.IsStronglyConnected) (eta : ℝ) (N : ℕ) {T : ℕ} (hT : T < G.diam) :
    ∃ u v : ι, multiHopWeight G eta N T u v = 0 := by
  obtain ⟨u, v, huv⟩ := hSC.exists_dist_eq_diam
  exact ⟨u, v, multiHopWeight_eq_zero_of_lt_dist hSC eta N (huv.symm ▸ hT)⟩

/-- At the shortest-path arrival iteration `t = G.dist u v`, the multi-hop propagation weight from
`u` to `v` is at least `(eta / (1 + N * eta)) ^ G.dist u v`. -/
theorem pow_le_multiHopWeight_dist [Fintype ι] {G : Digraph ι} {eta : ℝ} {N : ℕ}
    (heta : 0 < eta) (hSC : G.IsStronglyConnected) (u v : ι) :
    (eta / (1 + (N : ℝ) * eta)) ^ G.dist u v ≤
      multiHopWeight G eta N (G.dist u v) u v := by
  classical
  have hden : 0 < 1 + (N : ℝ) * eta := by
    have : 0 ≤ (N : ℝ) * eta := mul_nonneg (Nat.cast_nonneg N) heta.le
    linarith
  have hstep : 0 ≤ eta / (1 + (N : ℝ) * eta) := div_nonneg heta.le hden.le
  suffices ∀ d : ℕ, ∀ v : ι, G.dist u v = d →
      (eta / (1 + (N : ℝ) * eta)) ^ d ≤ multiHopWeight G eta N d u v from
    this (G.dist u v) v rfl
  intro d
  induction d with
  | zero =>
    intro v hd
    have huv : u = v := hSC.dist_eq_zero_iff.mp hd
    simp [huv]
  | succ d ih =>
    intro v hd
    obtain ⟨w, hwv, hdw⟩ := exists_inNeighbor_dist_eq hSC hd
    have hw_mem : w ∈ inNeighbors G v := mem_inNeighbors_iff.mpr hwv
    have hsum_ge :
        multiHopWeight G eta N d u w ≤
          ∑ w' ∈ inNeighbors G v, multiHopWeight G eta N d u w' :=
      Finset.single_le_sum (fun w' _ ↦ multiHopWeight_nonneg heta.le d u w') hw_mem
    have hself_nonneg : 0 ≤ if u = v then 1 / (1 + (N : ℝ) * eta) else 0 := by
      split_ifs
      · exact div_nonneg zero_le_one hden.le
      · exact le_rfl
    rw [multiHopWeight_succ, pow_succ']
    calc
      (eta / (1 + (N : ℝ) * eta)) * (eta / (1 + (N : ℝ) * eta)) ^ d
          ≤ (eta / (1 + (N : ℝ) * eta)) * multiHopWeight G eta N d u w :=
            mul_le_mul_of_nonneg_left (ih w hdw) hstep
      _ ≤ (eta / (1 + (N : ℝ) * eta)) *
            ∑ w' ∈ inNeighbors G v, multiHopWeight G eta N d u w' :=
            mul_le_mul_of_nonneg_left hsum_ge hstep
      _ ≤ (if u = v then 1 / (1 + (N : ℝ) * eta) else 0) +
            (eta / (1 + (N : ℝ) * eta)) *
              ∑ w' ∈ inNeighbors G v, multiHopWeight G eta N d u w' :=
            le_add_of_nonneg_left hself_nonneg

/-- Helper: self-weight `multiHopWeight G eta N t u u` is strictly positive for every `t`. -/
private lemma multiHopWeight_self_pos [Fintype ι] {G : Digraph ι} {eta : ℝ} {N : ℕ}
    (heta : 0 < eta) (t : ℕ) (u : ι) :
    0 < multiHopWeight G eta N t u u := by
  classical
  have hden : 0 < 1 + (N : ℝ) * eta := by
    have : 0 ≤ (N : ℝ) * eta := mul_nonneg (Nat.cast_nonneg N) heta.le
    linarith
  cases t with
  | zero => simp
  | succ t =>
    rw [multiHopWeight_succ]
    simp only [↓reduceIte]
    have h1 : 0 < 1 / (1 + (N : ℝ) * eta) := div_pos one_pos hden
    have h2 : 0 ≤ (eta / (1 + (N : ℝ) * eta)) *
        ∑ w ∈ inNeighbors G u, multiHopWeight G eta N t u w :=
      mul_nonneg (div_nonneg heta.le hden.le)
        (Finset.sum_nonneg fun w _ ↦ multiHopWeight_nonneg heta.le t u w)
    linarith

/-- Whenever `eta > 0`, `G` is strongly connected, and `G.dist u v ≤ t`, the propagated weight from
`u` to `v` at iteration `t` is strictly positive. -/
theorem multiHopWeight_pos_of_dist_le [Fintype ι] {G : Digraph ι} {eta : ℝ} {N : ℕ}
    (heta : 0 < eta) (hSC : G.IsStronglyConnected) {t : ℕ} {u v : ι}
    (ht : G.dist u v ≤ t) :
    0 < multiHopWeight G eta N t u v := by
  classical
  have hden : 0 < 1 + (N : ℝ) * eta := by
    have : 0 ≤ (N : ℝ) * eta := mul_nonneg (Nat.cast_nonneg N) heta.le
    linarith
  have hstep : 0 < eta / (1 + (N : ℝ) * eta) := div_pos heta hden
  suffices ∀ d : ℕ, ∀ v : ι, ∀ t : ℕ, G.dist u v = d → d ≤ t →
      0 < multiHopWeight G eta N t u v from
    this (G.dist u v) v t rfl ht
  intro d
  induction d with
  | zero =>
    intro v t hd _
    have huv : u = v := hSC.dist_eq_zero_iff.mp hd
    subst huv
    exact multiHopWeight_self_pos heta t u
  | succ d ih =>
    intro v t hd hdt
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨w, hwv, hdw⟩ := exists_inNeighbor_dist_eq hSC hd
      have hw_mem : w ∈ inNeighbors G v := mem_inNeighbors_iff.mpr hwv
      have hw_pos : 0 < multiHopWeight G eta N t u w := ih w t hdw (by omega)
      have hsum_pos : 0 < ∑ w' ∈ inNeighbors G v, multiHopWeight G eta N t u w' :=
        lt_of_lt_of_le hw_pos
          (Finset.single_le_sum (fun w' _ ↦ multiHopWeight_nonneg heta.le t u w') hw_mem)
      have hself_nonneg : 0 ≤ if u = v then 1 / (1 + (N : ℝ) * eta) else 0 := by
        split_ifs
        · exact div_nonneg zero_le_one hden.le
        · exact le_rfl
      rw [multiHopWeight_succ]
      linarith [mul_pos hstep hsum_pos]

/-- Sharp positivity characterization of multi-hop sample propagation: for `eta > 0` in a strongly
connected digraph `G`, `multiHopWeight G eta N t u v > 0` if and only if `G.dist u v ≤ t`. -/
theorem multiHopWeight_pos_iff_dist_le [Fintype ι] {G : Digraph ι} {eta : ℝ} {N : ℕ}
    (heta : 0 < eta) (hSC : G.IsStronglyConnected) (t : ℕ) (u v : ι) :
    0 < multiHopWeight G eta N t u v ↔ G.dist u v ≤ t := by
  constructor
  · intro hpos
    by_contra hlt
    have hzero := multiHopWeight_eq_zero_of_lt_dist hSC eta N (not_le.mp hlt)
    linarith
  · exact multiHopWeight_pos_of_dist_le heta hSC

/-- Network-wide propagation threshold: in a finite strongly connected digraph `G` with
`eta > 0`, every UAV `v` has received positive weight from every UAV `u` after `T` iterations if
and only if `G.diam ≤ T`. -/
theorem forall_multiHopWeight_pos_iff_diam_le [Fintype ι] {G : Digraph ι}
    {eta : ℝ} {N : ℕ} (heta : 0 < eta) (hSC : G.IsStronglyConnected) (T : ℕ) :
    (∀ u v : ι, 0 < multiHopWeight G eta N T u v) ↔ G.diam ≤ T := by
  simp only [multiHopWeight_pos_iff_dist_le heta hSC]
  exact hSC.diam_le_iff.symm

/-- Column-stochasticity: on an `N`-in-regular digraph `G`, the multi-hop mixture weights into any
UAV `v` sum to `1` at every iteration `t`. -/
theorem sum_multiHopWeight_eq_one [Fintype ι] {G : Digraph ι} {eta : ℝ} {N : ℕ}
    (heta : 0 < eta) (hreg : ∀ v : ι, G.inDegree v = N) (t : ℕ) (v : ι) :
    ∑ u : ι, multiHopWeight G eta N t u v = 1 := by
  classical
  have hden : 0 < 1 + (N : ℝ) * eta := by
    have : 0 ≤ (N : ℝ) * eta := mul_nonneg (Nat.cast_nonneg N) heta.le
    linarith
  induction t generalizing v with
  | zero =>
    simp [multiHopWeight_zero]
  | succ t ih =>
    simp_rw [multiHopWeight_succ]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ v) h),
      ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [ih]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_inNeighbors_eq_inDegree, hreg v]
    have hne : 1 + (N : ℝ) * eta ≠ 0 := hden.ne'
    field_simp [hne]

/-- On a `1`-in-regular strongly connected digraph `G` (such as a directed ring), the exact
shortest-path weight at arrival time `t = G.dist u v` equals `(eta / (1 + eta)) ^ G.dist u v`. -/
theorem multiHopWeight_eq_pow_of_inDegree_eq_one [Fintype ι] {G : Digraph ι} (eta : ℝ)
    (hSC : G.IsStronglyConnected) (hin : ∀ v : ι, G.inDegree v = 1)
    (u v : ι) :
    multiHopWeight G eta 1 (G.dist u v) u v = (eta / (1 + eta)) ^ G.dist u v := by
  classical
  suffices ∀ d : ℕ, ∀ v : ι, G.dist u v = d →
      multiHopWeight G eta 1 d u v = (eta / (1 + eta)) ^ d from
    this (G.dist u v) v rfl
  intro d
  induction d with
  | zero =>
    intro v hd
    have huv : u = v := hSC.dist_eq_zero_iff.mp hd
    simp [huv]
  | succ d ih =>
    intro v hd
    have hne : u ≠ v := by
      intro h
      subst h
      simp [Digraph.dist_self] at hd
    obtain ⟨w, hwv, hdw⟩ := exists_inNeighbor_dist_eq hSC hd
    have hw_mem : w ∈ inNeighbors G v := mem_inNeighbors_iff.mpr hwv
    have hcard : #(inNeighbors G v) = 1 := by
      rw [card_inNeighbors_eq_inDegree, hin v]
    obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hcard
    have hww₀ : w = w₀ := by
      rw [hw₀, Finset.mem_singleton] at hw_mem
      exact hw_mem
    subst hww₀
    rw [multiHopWeight_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add, hw₀,
      Finset.sum_singleton, ih w hdw, Nat.cast_one, one_mul, pow_succ']

end MultiHopDynamics

/-! ### Part B: Genuine Bernoulli Trial Process on `Measure.infinitePi` -/

section BernoulliProcess

/-- Clamping helper projecting a real parameter `p` into `[0, 1]`. -/
private def clamp01 (p : ℝ) : ℝ :=
  max 0 (min 1 p)

private lemma clamp01_nonneg (p : ℝ) : 0 ≤ clamp01 p :=
  le_max_left 0 _

private lemma clamp01_le_one (p : ℝ) : clamp01 p ≤ 1 :=
  max_le zero_le_one (min_le_left 1 p)

private lemma clamp01_eq_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : clamp01 p = p := by
  rw [clamp01, min_eq_right hp1, max_eq_right hp0]

/-- Single-iteration Bernoulli trial probability measure on `Bool` with success probability
`clamp01 p = max 0 (min 1 p)`. Whenever `p ∈ [0, 1]`, this assigns mass `p` to `{true}` and
mass `1 - p` to `{false}`, and for every `p : ℝ` it is unconditionally a probability measure. -/
noncomputable def bernoulliStepMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (clamp01 p) • Measure.dirac true +
    ENNReal.ofReal (1 - clamp01 p) • Measure.dirac false

/-- Definitional unfolding of `bernoulliStepMeasure`. -/
lemma bernoulliStepMeasure_def (p : ℝ) :
    bernoulliStepMeasure p =
      ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac true +
        ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac false := by
  rfl

/-- For `p ∈ [0, 1]`, `bernoulliStepMeasure p {true} = ENNReal.ofReal p`. -/
theorem bernoulliStepMeasure_singleton_true {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    bernoulliStepMeasure p {true} = ENNReal.ofReal p := by
  rw [bernoulliStepMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton true)]
  simp [clamp01_eq_self hp.1 hp.2]

/-- For `p ∈ [0, 1]`, `bernoulliStepMeasure p {false} = ENNReal.ofReal (1 - p)`. -/
theorem bernoulliStepMeasure_singleton_false {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    bernoulliStepMeasure p {false} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliStepMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton false),
    Measure.dirac_apply' _ (measurableSet_singleton false)]
  simp [clamp01_eq_self hp.1 hp.2]

/-- `bernoulliStepMeasure p` is unconditionally a probability measure for every `p : ℝ`. -/
theorem isProbabilityMeasure_bernoulliStepMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliStepMeasure p) := by
  refine ⟨?_⟩
  rw [bernoulliStepMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (clamp01_nonneg p) (sub_nonneg.mpr (clamp01_le_one p)),
    add_sub_cancel, ENNReal.ofReal_one]

private local instance instIsProbabilityMeasureBernoulliStepMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliStepMeasure p) :=
  isProbabilityMeasure_bernoulliStepMeasure p

/-- The infinite product probability measure `Measure.infinitePi` on the canonical sample space
`ℕ → Bool` of independent per-iteration Bernoulli trials with success probability sequence `q`. -/
noncomputable def bernoulliProcessMeasure (q : ℕ → ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun j ↦ bernoulliStepMeasure (q j))

/-- Definitional unfolding of `bernoulliProcessMeasure`. -/
lemma bernoulliProcessMeasure_def (q : ℕ → ℝ) :
    bernoulliProcessMeasure q = Measure.infinitePi (fun j ↦ bernoulliStepMeasure (q j)) := by
  rfl

/-- `bernoulliProcessMeasure q` is unconditionally a probability measure for every `q : ℕ → ℝ`. -/
theorem isProbabilityMeasure_bernoulliProcessMeasure (q : ℕ → ℝ) :
    IsProbabilityMeasure (bernoulliProcessMeasure q) := by
  rw [bernoulliProcessMeasure_def]
  infer_instance

private local instance instIsProbabilityMeasureBernoulliProcessMeasure (q : ℕ → ℝ) :
    IsProbabilityMeasure (bernoulliProcessMeasure q) :=
  isProbabilityMeasure_bernoulliProcessMeasure q

/-- The measurable event on `ℕ → Bool` that full distribution coverage occurs in at least one
iteration `i ∈ {1, ..., T}`. -/
def coverageEvent (T : ℕ) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | ∃ i ∈ Finset.Icc 1 T, ω i = true}

/-- Definitional unfolding of `coverageEvent`. -/
lemma coverageEvent_def (T : ℕ) :
    coverageEvent T = {ω : ℕ → Bool | ∃ i ∈ Finset.Icc 1 T, ω i = true} := by
  rfl

/-- Membership characterization for `coverageEvent`. -/
@[simp, grind =]
theorem mem_coverageEvent_iff (T : ℕ) (ω : ℕ → Bool) :
    ω ∈ coverageEvent T ↔ ∃ i ∈ Finset.Icc 1 T, ω i = true := by
  rfl

/-- The genuine real-valued probability `(bernoulliProcessMeasure q (coverageEvent T)).toReal` that
at least one iteration in `{1, ..., T}` achieves coverage. -/
noncomputable def coverageEventProb (q : ℕ → ℝ) (T : ℕ) : ℝ :=
  (bernoulliProcessMeasure q (coverageEvent T)).toReal

/-- Definitional unfolding of `coverageEventProb`. -/
lemma coverageEventProb_def (q : ℕ → ℝ) (T : ℕ) :
    coverageEventProb q T = (bernoulliProcessMeasure q (coverageEvent T)).toReal := by
  rfl

/-- The complement of `coverageEvent T` is the cylinder set where every coordinate in
`Finset.Icc 1 T` takes the value `false`. -/
theorem coverageEvent_compl (T : ℕ) :
    (coverageEvent T)ᶜ = Set.pi (Finset.Icc 1 T : Set ℕ) (fun _ ↦ ({false} : Set Bool)) := by
  ext ω
  simp only [Set.mem_compl_iff, mem_coverageEvent_iff, not_exists, not_and, Set.mem_pi,
    Finset.mem_coe, Set.mem_singleton_iff]
  constructor
  · intro h i hi
    cases hω : ω i
    · rfl
    · exact absurd hω (h i hi)
  · intro h i hi htrue
    have hfalse := h i hi
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- `coverageEvent T` is measurable in the product σ-algebra on `ℕ → Bool`. -/
theorem measurableSet_coverageEvent (T : ℕ) : MeasurableSet (coverageEvent T) := by
  rw [← compl_compl (coverageEvent T), coverageEvent_compl]
  exact (MeasurableSet.pi (Finset.countable_toSet (Finset.Icc 1 T)) fun _ _ ↦
    measurableSet_singleton false).compl

/-- Exact product-measure evaluation of the complement event `(coverageEvent T)ᶜ` via
`Measure.infinitePi_pi`. -/
theorem bernoulliProcessMeasure_coverageEvent_compl {q : ℕ → ℝ} {T : ℕ}
    (hq : ∀ j ∈ Finset.Icc 1 T, 0 ≤ q j ∧ q j ≤ 1) :
    bernoulliProcessMeasure q (coverageEvent T)ᶜ =
      ∏ j ∈ Finset.Icc 1 T, ENNReal.ofReal (1 - q j) := by
  rw [bernoulliProcessMeasure_def, coverageEvent_compl,
    Measure.infinitePi_pi (fun j ↦ bernoulliStepMeasure (q j))
      (fun _ _ ↦ measurableSet_singleton false)]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact bernoulliStepMeasure_singleton_false (hq j hj)

/-- Complement-product formula for `coverageEventProb`, derived directly from
`Measure.infinitePi_pi` and the probability of the complementary event. -/
theorem coverageEventProb_eq_one_sub_prod {q : ℕ → ℝ} {T : ℕ}
    (hq : ∀ j ∈ Finset.Icc 1 T, 0 ≤ q j ∧ q j ≤ 1) :
    coverageEventProb q T = 1 - ∏ j ∈ Finset.Icc 1 T, (1 - q j) := by
  have hcomp :
      bernoulliProcessMeasure q (coverageEvent T) =
        1 - bernoulliProcessMeasure q (coverageEvent T)ᶜ := by
    have h := prob_compl_eq_one_sub (μ := bernoulliProcessMeasure q)
      (measurableSet_coverageEvent T).compl
    simpa [compl_compl] using h
  have hnonneg : ∀ j ∈ Finset.Icc 1 T, 0 ≤ 1 - q j := fun j hj ↦
    sub_nonneg.mpr (hq j hj).2
  have hle1 : ∀ j ∈ Finset.Icc 1 T, 1 - q j ≤ 1 := fun j hj ↦
    sub_le_self 1 (hq j hj).1
  have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 T, (1 - q j) :=
    Finset.prod_nonneg hnonneg
  have hprod_le_one : ∏ j ∈ Finset.Icc 1 T, (1 - q j) ≤ 1 :=
    Finset.prod_le_one₀ hnonneg hle1
  rw [coverageEventProb_def, hcomp, bernoulliProcessMeasure_coverageEvent_compl hq,
    ← ENNReal.ofReal_prod_of_nonneg hnonneg, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 hprod_nonneg,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hprod_le_one)]

/-- Algebraic telescoping identity equating the complement product to the sum of first-success
probabilities. -/
private lemma one_sub_prod_eq_sum_firstSuccess (q : ℕ → ℝ) (T : ℕ) :
    1 - ∏ j ∈ Finset.Icc 1 T, (1 - q j) =
      ∑ i ∈ Finset.Icc 1 T, (∏ j ∈ Finset.Ico 1 i, (1 - q j)) * q i := by
  induction T with
  | zero =>
    simp
  | succ T ih =>
    have hIcc : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : T + 1 ∉ Finset.Icc 1 T := by
      simp only [Finset.mem_Icc]
      omega
    have hIco : Finset.Ico 1 (T + 1) = Finset.Icc 1 T := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnot, Finset.sum_insert hnot, hIco, ← ih]
    ring

/-- First-success sum formula for `coverageEventProb`: the probability of at least one success in
`{1, ..., T}` equals the sum over first-success times `i ∈ {1, ..., T}` of
`(∏ j ∈ Finset.Ico 1 i, (1 - q j)) * q i`. -/
theorem coverageEventProb_eq_sum_firstSuccess {q : ℕ → ℝ} {T : ℕ}
    (hq : ∀ j ∈ Finset.Icc 1 T, 0 ≤ q j ∧ q j ≤ 1) :
    coverageEventProb q T =
      ∑ i ∈ Finset.Icc 1 T, (∏ j ∈ Finset.Ico 1 i, (1 - q j)) * q i := by
  rw [coverageEventProb_eq_one_sub_prod hq, one_sub_prod_eq_sum_firstSuccess]

/-- `coverageEventProb q T` is always nonnegative. -/
theorem coverageEventProb_nonneg (q : ℕ → ℝ) (T : ℕ) :
    0 ≤ coverageEventProb q T :=
  ENNReal.toReal_nonneg

/-- `coverageEventProb q T` is always bounded above by `1`. -/
theorem coverageEventProb_le_one (q : ℕ → ℝ) (T : ℕ) :
    coverageEventProb q T ≤ 1 := by
  rw [coverageEventProb_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- `coverageEventProb q` is monotone in the horizon `T`. -/
theorem coverageEventProb_mono (q : ℕ → ℝ) :
    Monotone (coverageEventProb q) := by
  intro T₁ T₂ hle
  rw [coverageEventProb_def, coverageEventProb_def]
  have hsub : coverageEvent T₁ ⊆ coverageEvent T₂ := by
    intro ω ⟨i, hi, hω⟩
    exact ⟨i, Finset.Icc_subset_Icc_right hle hi, hω⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- If every single-step success probability in `{1, ..., T}` vanishes, then
`coverageEventProb q T = 0`. -/
theorem coverageEventProb_eq_zero_of_forall_zero {q : ℕ → ℝ} {T : ℕ}
    (hzero : ∀ j ∈ Finset.Icc 1 T, q j = 0) :
    coverageEventProb q T = 0 := by
  have hq : ∀ j ∈ Finset.Icc 1 T, 0 ≤ q j ∧ q j ≤ 1 := fun j hj ↦ by
    rw [hzero j hj]
    exact ⟨le_rfl, zero_le_one⟩
  rw [coverageEventProb_eq_one_sub_prod hq]
  have hprod : ∏ j ∈ Finset.Icc 1 T, (1 - q j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [hzero j hj, sub_zero]
  rw [hprod, sub_self]

end BernoulliProcess

end Papers.arxiv_2102_10836
