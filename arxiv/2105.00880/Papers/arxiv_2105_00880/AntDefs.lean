module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Papers.arxiv_2105_00880.GraphPrelims
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Multi-Particle Ant Random Walk: Carriers, Kernels, Stopping Digraph, and Events

This module defines the multi-particle Ant Random Walk (Section 4) and its stopping-time digraph
$D_\tau$, auxiliary monotone process $\vec{Y}^\tau$, prefix Radon--Nikodym ratio
$\frac{d\vec{X}}{d\vec{Y}}$, and long-time events $\mathrm{Monot}$ and $\mathrm{LocTrapp}$
(Sections 4 and 5) from Dirk Erhard and Guilherme Reis, *Stochastic processes with competing
reinforcements*, `arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI `10.1214/24-aap2073`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.antSignedWeight`: signed reinforcement weight $W : \mathbb{Z} \to
  (0, \infty)$ combining $W_1$ on $\mathbb{Z}_{>0}$ and $W_2(-\cdot)$ on $\mathbb{Z}_{\le 0}$.
- `Papers.arxiv_2105_00880.antCrossUpdate`, `antWalkCross`: single-jump antisymmetric crossing
  update and cumulative crossing number $c_n(u, v) = \sum_{i=1}^N c_n^{(i)}(u, v)$ along a
  trajectory.
- `Papers.arxiv_2105_00880.antTotalFlow`, `antPosFlow`, `antNegFlow`: vertex flow $F_n(v) =
  \sum_{w \sim v} c_n(v, w)$ together with positive/negative parts $F^+$ and $F^-$.
- `Papers.arxiv_2105_00880.antKernel`, `antLaw`: Markov kernel and path law $\mathbb{P}_\xi$
  of the joint process $(\vec{X}_n, c_n)$ on $(V^N \times (V \to V \to \mathbb{Z}))^{\mathbb{N}}$.
- `Papers.arxiv_2105_00880.antEndSet`, `antStrongSet`, `antTau`, `antStopVerts`,
  `antStopDigraph`: endpoint set $\mathrm{End}$, high-crossing set $S$, stopping time $\tau$, and
  stopping digraph $D_\tau = (V_\tau, \vec{E}_\tau)$.
- `Papers.arxiv_2105_00880.antAuxKernel`, `antAuxLaw`, `antAuxGoodSet`, `antRnRatio`: auxiliary
  directed reinforced walk $\vec{Y}$ on $D$, monotone path set $\mathcal{A}^\uparrow_\tau$, and
  finite-horizon Radon--Nikodym ratio $\frac{d\vec{X}}{d\vec{Y}}(\pi_\tau^m)$.
- `Papers.arxiv_2105_00880.antInfVertices`, `antInfInducedDigraph`, `antMonotEvent`,
  `antLocTrappEvent`: infinite-visit graph $\mathcal{D}^\infty$,
  monotonicity event $\mathrm{Monot}$, and local trapping event $\mathrm{LocTrapp}$.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 4
  and Section 5.

## Formalization Notes

See `README.md#formalization-notes` for the distinction between the vertex-induced infinite
graph $\mathcal{D}^\infty$ / $G^\infty$ and edges crossed infinitely often, and the normalization
index typo in `\label{eq:transitions}`.
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Section 4: Signed Reinforcement Weight and Crossing Updates -/

/-- Signed reinforcement weight $W : \mathbb{Z} \to \mathbb{R}$ equal to $W_1(k)$ for $k > 0$
and $W_2(-k)$ for $k \le 0$ (`ER_Polynomial_Reinforcement_RW-R2.tex`, Section 4, lines 868--874). -/
def antSignedWeight (W₁ W₂ : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 < k then W₁ k.toNat else W₂ (-k).toNat

theorem antSignedWeight_def (W₁ W₂ : ℕ → ℝ) (k : ℤ) :
    antSignedWeight W₁ W₂ k = if 0 < k then W₁ k.toNat else W₂ (-k).toNat := by rfl

@[simp]
theorem antSignedWeight_of_pos (W₁ W₂ : ℕ → ℝ) {k : ℤ} (hk : 0 < k) :
    antSignedWeight W₁ W₂ k = W₁ k.toNat := by
  rw [antSignedWeight_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

@[simp]
theorem antSignedWeight_of_nonpos (W₁ W₂ : ℕ → ℝ) {k : ℤ} (hk : k ≤ 0) :
    antSignedWeight W₁ W₂ k = W₂ (-k).toNat := by
  rw [antSignedWeight_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)

theorem antSignedWeight_pos {W₁ W₂ : ℕ → ℝ} (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    (k : ℤ) : 0 < antSignedWeight W₁ W₂ k := by
  by_cases hk : 0 < k
  · rw [antSignedWeight_of_pos W₁ W₂ hk]; exact hW₁ _
  · rw [antSignedWeight_of_nonpos W₁ W₂ (not_lt.mp hk)]; exact hW₂ _

section CrossingOps

variable {V : Type*}

/-- Antisymmetric crossing-number update after a single jump from `u` to `v` (`u ≠ v`):
increments `c u v` by `1`, decrements `c v u` by `1`, and leaves all other arcs unchanged. -/
noncomputable def antCrossUpdate (c : V → V → ℤ) (u v : V) (x y : V) : ℤ :=
  by
    classical
    exact if u = v then c x y else
      if x = u ∧ y = v then c x y + 1 else if x = v ∧ y = u then c x y - 1 else c x y

theorem antCrossUpdate_def [DecidableEq V] (c : V → V → ℤ) (u v x y : V) :
    antCrossUpdate c u v x y =
      if u = v then c x y else
        if x = u ∧ y = v then c x y + 1 else if x = v ∧ y = u then c x y - 1 else c x y := by
  classical
  simp only [antCrossUpdate]
  congr!

@[simp]
theorem antCrossUpdate_self (c : V → V → ℤ) {u v : V} (huv : u ≠ v) :
    antCrossUpdate c u v u v = c u v + 1 := by
  classical simp [antCrossUpdate, huv]

@[simp]
theorem antCrossUpdate_symm (c : V → V → ℤ) {u v : V} (huv : u ≠ v) :
    antCrossUpdate c u v v u = c v u - 1 := by
  classical simp [antCrossUpdate, huv, huv.symm]

@[simp]
theorem antCrossUpdate_other (c : V → V → ℤ) {u v x y : V}
    (h₁ : ¬ (x = u ∧ y = v)) (h₂ : ¬ (x = v ∧ y = u)) :
    antCrossUpdate c u v x y = c x y := by
  classical
  simp only [antCrossUpdate]
  split_ifs <;> tauto

/-- Forward-only crossing-number update associated with the auxiliary process $\vec{Y}^\tau$:
increments only `c u v` by `1` (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 1103). -/
noncomputable def antAuxCrossUpdate (c : V → V → ℤ) (u v : V) (x y : V) : ℤ :=
  by
    classical
    exact if x = u ∧ y = v then c x y + 1 else c x y

theorem antAuxCrossUpdate_def [DecidableEq V] (c : V → V → ℤ) (u v x y : V) :
    antAuxCrossUpdate c u v x y = if x = u ∧ y = v then c x y + 1 else c x y := by
  classical
  simp only [antAuxCrossUpdate]
  congr!

@[simp]
theorem antAuxCrossUpdate_self (c : V → V → ℤ) (u v : V) :
    antAuxCrossUpdate c u v u v = c u v + 1 := by
  classical simp [antAuxCrossUpdate]

@[simp]
theorem antAuxCrossUpdate_of_ne (c : V → V → ℤ) {u v x y : V} (h : (x, y) ≠ (u, v)) :
    antAuxCrossUpdate c u v x y = c x y := by
  classical
  have h' : ¬ (x = u ∧ y = v) := fun hp ↦ h (Prod.ext hp.1 hp.2)
  simp [antAuxCrossUpdate, h']

/-- Antisymmetry predicate $c(u, v) = -c(v, u)$ on a crossing-number field `c`. -/
def IsAntisymmCross (c : V → V → ℤ) : Prop :=
  ∀ u v : V, c u v = -c v u

theorem isAntisymmCross_def (c : V → V → ℤ) :
    IsAntisymmCross c ↔ ∀ u v : V, c u v = -c v u := by rfl

theorem isAntisymmCross_zero : IsAntisymmCross (fun _ _ : V ↦ (0 : ℤ)) := by
  intro _ _; simp

theorem IsAntisymmCross.antCrossUpdate {c : V → V → ℤ} (hc : IsAntisymmCross c) (u v : V) :
    IsAntisymmCross (antCrossUpdate c u v) := by
  intro x y
  by_cases huv : u = v
  · subst huv
    have hid : arxiv_2105_00880.antCrossUpdate c u u = c := by
      ext a b
      classical
      simp [arxiv_2105_00880.antCrossUpdate_def]
    rw [hid]
    exact hc x y
  · by_cases hxy : x = u ∧ y = v
    · rcases hxy with ⟨rfl, rfl⟩
      rw [antCrossUpdate_self c huv, antCrossUpdate_symm c huv, hc x y]
      ring
    · by_cases hyx : x = v ∧ y = u
      · rcases hyx with ⟨rfl, rfl⟩
        rw [antCrossUpdate_symm c huv, antCrossUpdate_self c huv, hc y x]
        ring
      · rw [antCrossUpdate_other c hxy hyx,
          antCrossUpdate_other c (fun h ↦ hyx ⟨h.2, h.1⟩) (fun h ↦ hxy ⟨h.2, h.1⟩)]
        exact hc x y

/-- Zero-edge vanishing predicate: `c u v = 0` whenever `¬ G.Adj u v`. -/
def IsSupportedOnGraph (G : SimpleGraph V) (c : V → V → ℤ) : Prop :=
  ∀ u v : V, ¬ G.Adj u v → c u v = 0

theorem isSupportedOnGraph_def (G : SimpleGraph V) (c : V → V → ℤ) :
    IsSupportedOnGraph G c ↔ ∀ u v : V, ¬ G.Adj u v → c u v = 0 := by rfl

theorem isSupportedOnGraph_zero (G : SimpleGraph V) :
    IsSupportedOnGraph G (fun _ _ ↦ (0 : ℤ)) := fun _ _ _ ↦ rfl

theorem IsSupportedOnGraph.antCrossUpdate {G : SimpleGraph V} {c : V → V → ℤ}
    (hc : IsSupportedOnGraph G c) {u v : V} (huv : G.Adj u v) :
    IsSupportedOnGraph G (antCrossUpdate c u v) := by
  intro x y hxy
  have h1 : ¬ (x = u ∧ y = v) := by
    rintro ⟨rfl, rfl⟩; exact hxy huv
  have h2 : ¬ (x = v ∧ y = u) := by
    rintro ⟨rfl, rfl⟩; exact hxy huv.symm
  rw [antCrossUpdate_other c h1 h2]
  exact hc x y hxy

/-- Individual crossing number $c_n^{(i)}(u, v)$ accumulated by walker `i` along trajectory
`x : ℕ → Fin N → V` up to step `n` (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 859). -/
def antIndCross [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) (i : Fin N) (n : ℕ) (u v : V) :
    ℤ :=
  ∑ m ∈ Finset.range n,
    ((if x m i = u ∧ x (m + 1) i = v then (1 : ℤ) else 0) -
      (if x m i = v ∧ x (m + 1) i = u then (1 : ℤ) else 0))

theorem antIndCross_def [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) (i : Fin N) (n : ℕ)
    (u v : V) :
    antIndCross x i n u v =
      ∑ m ∈ Finset.range n,
        ((if x m i = u ∧ x (m + 1) i = v then (1 : ℤ) else 0) -
          (if x m i = v ∧ x (m + 1) i = u then (1 : ℤ) else 0)) := by rfl

@[simp]
theorem antIndCross_zero [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) (i : Fin N) (u v : V) :
    antIndCross x i 0 u v = 0 := by simp [antIndCross_def]

theorem antIndCross_succ [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) (i : Fin N) (n : ℕ)
    (u v : V) :
    antIndCross x i (n + 1) u v = antIndCross x i n u v +
      ((if x n i = u ∧ x (n + 1) i = v then (1 : ℤ) else 0) -
        (if x n i = v ∧ x (n + 1) i = u then (1 : ℤ) else 0)) := by
  rw [antIndCross_def, Finset.sum_range_succ, ← antIndCross_def]

theorem antIndCross_antisymm [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) (i : Fin N) (n : ℕ)
    (u v : V) : antIndCross x i n u v = -antIndCross x i n v u := by
  simp only [antIndCross_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Collective crossing number $c_n(u, v) = \sum_{i=1}^N c_n^{(i)}(u, v)$ associated to path
`x : ℕ → Fin N → V` (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 864). -/
def antWalkCross [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) (n : ℕ) (u v : V) : ℤ :=
  ∑ i : Fin N, antIndCross x i n u v

theorem antWalkCross_def [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) (n : ℕ) (u v : V) :
    antWalkCross x n u v = ∑ i : Fin N, antIndCross x i n u v := by rfl

@[simp]
theorem antWalkCross_zero [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) (u v : V) :
    antWalkCross x 0 u v = 0 := by simp [antWalkCross_def]

theorem antWalkCross_antisymm [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) (n : ℕ) :
    IsAntisymmCross (antWalkCross x n) := by
  intro u v
  simp only [antWalkCross_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ antIndCross_antisymm x i n u v

theorem antWalkCross_succ_of_single_step [DecidableEq V] {N : ℕ} (x : ℕ → Fin N → V) {n : ℕ}
    {j : Fin N} (hfix : ∀ i : Fin N, i ≠ j → x (n + 1) i = x n i) (hne : x n j ≠ x (n + 1) j) :
    antWalkCross x (n + 1) = antCrossUpdate (antWalkCross x n) (x n j) (x (n + 1) j) := by
  ext u v
  rw [antWalkCross_def]
  have hterm : ∀ i : Fin N, antIndCross x i (n + 1) u v = antIndCross x i n u v +
      if i = j then ((if x n j = u ∧ x (n + 1) j = v then (1 : ℤ) else 0) -
        (if x n j = v ∧ x (n + 1) j = u then (1 : ℤ) else 0)) else 0 := fun i ↦ by
    rw [antIndCross_succ]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, hfix i hij]
      have hz : ((if x n i = u ∧ x n i = v then (1 : ℤ) else 0) -
          (if x n i = v ∧ x n i = u then (1 : ℤ) else 0)) = 0 := by
        by_cases hu : x n i = u <;> by_cases hv : x n i = v <;> simp [hu, hv]
      rw [hz]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← antWalkCross_def]
  by_cases huv : u = x n j ∧ v = x (n + 1) j
  · rcases huv with ⟨rfl, rfl⟩
    rw [antCrossUpdate_self _ hne]
    simp [hne]
  · by_cases hvu : u = x (n + 1) j ∧ v = x n j
    · rcases hvu with ⟨rfl, rfl⟩
      rw [antCrossUpdate_symm _ hne]
      simp [hne]
      ring
    · rw [antCrossUpdate_other _ huv hvu]
      have h1 : ¬ (x n j = u ∧ x (n + 1) j = v) := fun h ↦ huv ⟨h.1.symm, h.2.symm⟩
      have h2 : ¬ (x n j = v ∧ x (n + 1) j = u) := fun h ↦ hvu ⟨h.2.symm, h.1.symm⟩
      simp [h1, h2]

end CrossingOps

/-! ### Section 5.1–5.2: Vertex Flows $F_n(v)$, $F_n^+(v)$, $F_n^-(v)$ -/

section Flows

variable {V : Type*} [Fintype V]

/-- Total flow $F_n(v) = \sum_{w \sim_G v} c_n(v, w)$ at vertex `v`. -/
noncomputable def antTotalFlow (G : SimpleGraph V) (c : V → V → ℤ) (v : V) : ℤ :=
  by
    classical
    exact ∑ w ∈ G.neighborFinset v, c v w

theorem antTotalFlow_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → ℤ) (v : V) :
    antTotalFlow G c v = ∑ w ∈ G.neighborFinset v, c v w := by
  classical
  simp only [antTotalFlow]
  congr!

/-- Positive outgoing flow $F_n^+(v) = \sum_{w \sim_G v, c_n(v, w) > 0} c_n(v, w)$ at `v`
(`ER_Polynomial_Reinforcement_RW-R2.tex`, line 1380). -/
noncomputable def antPosFlow (G : SimpleGraph V) (c : V → V → ℤ) (v : V) : ℤ :=
  by
    classical
    exact ∑ w ∈ G.neighborFinset v, if 0 < c v w then c v w else 0

theorem antPosFlow_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → ℤ) (v : V) :
    antPosFlow G c v = ∑ w ∈ G.neighborFinset v, if 0 < c v w then c v w else 0 := by
  classical
  simp only [antPosFlow]
  congr!

/-- Negative incoming flow $F_n^-(v) = \sum_{w \sim_G v, c_n(v, w) \le 0} (-c_n(v, w))$ at `v`
(`ER_Polynomial_Reinforcement_RW-R2.tex`, line 1381). -/
noncomputable def antNegFlow (G : SimpleGraph V) (c : V → V → ℤ) (v : V) : ℤ :=
  by
    classical
    exact ∑ w ∈ G.neighborFinset v, if c v w ≤ 0 then -c v w else 0

theorem antNegFlow_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → ℤ) (v : V) :
    antNegFlow G c v = ∑ w ∈ G.neighborFinset v, if c v w ≤ 0 then -c v w else 0 := by
  classical
  simp only [antNegFlow]
  congr!

theorem antPosFlow_nonneg (G : SimpleGraph V) (c : V → V → ℤ) (v : V) :
    0 ≤ antPosFlow G c v := by
  classical
  rw [antPosFlow_def]
  exact Finset.sum_nonneg fun w _ ↦ by split_ifs with h <;> omega

theorem antNegFlow_nonneg (G : SimpleGraph V) (c : V → V → ℤ) (v : V) :
    0 ≤ antNegFlow G c v := by
  classical
  rw [antNegFlow_def]
  exact Finset.sum_nonneg fun w _ ↦ by split_ifs with h <;> omega

/-- Identity $F_k^+(v) - F_k^-(v) = F_k(v)$ (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 1393). -/
theorem antPosFlow_sub_antNegFlow (G : SimpleGraph V) (c : V → V → ℤ) (v : V) :
    antPosFlow G c v - antNegFlow G c v = antTotalFlow G c v := by
  classical
  rw [antPosFlow_def, antNegFlow_def, antTotalFlow_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : 0 < c v w
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

/-- Flow update under a single graph jump `(u, v)` (`G.Adj u v`): `F(u)` increases by `1`,
`F(v)` decreases by `1`, and `F(z)` is unchanged for `z ∉ {u, v}`. -/
theorem antTotalFlow_antCrossUpdate [DecidableEq V] (G : SimpleGraph V) (c : V → V → ℤ)
    {u v : V} (huv : G.Adj u v) (z : V) :
    antTotalFlow G (antCrossUpdate c u v) z =
      antTotalFlow G c z + (if z = u then 1 else 0) - (if z = v then 1 else 0) := by
  classical
  have hne : u ≠ v := G.ne_of_adj huv
  rw [antTotalFlow_def, antTotalFlow_def]
  by_cases hzu : z = u
  · subst hzu
    have hv : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).mpr huv
    simp only [↓reduceIte, hne]
    rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ (c z) hv,
      antCrossUpdate_self c hne]
    have hrest : ∑ w ∈ (G.neighborFinset z).erase v, antCrossUpdate c z v z w =
        ∑ w ∈ (G.neighborFinset z).erase v, c z w := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwv : w ≠ v := Finset.ne_of_mem_erase hw
      exact antCrossUpdate_other c (fun h ↦ hwv h.2) (fun h ↦ hne h.1)
    rw [hrest]; omega
  · by_cases hzv : z = v
    · subst hzv
      have hu : u ∈ G.neighborFinset z := (G.mem_neighborFinset z u).mpr huv.symm
      simp only [hzu, ↓reduceIte, add_zero]
      rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ (c z) hu,
        antCrossUpdate_symm c hne]
      have hrest : ∑ w ∈ (G.neighborFinset z).erase u, antCrossUpdate c u z z w =
          ∑ w ∈ (G.neighborFinset z).erase u, c z w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwu : w ≠ u := Finset.ne_of_mem_erase hw
        exact antCrossUpdate_other c (fun h ↦ hne h.1.symm) (fun h ↦ hwu h.2)
      rw [hrest]; omega
    · simp only [hzu, hzv, ↓reduceIte, add_zero, sub_zero]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      exact antCrossUpdate_other c (fun h ↦ hzu h.1) (fun h ↦ hzv h.1)

/-- Individual walk flow identity (`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 1300--1305,
citing Erhard--Franco--Reis): for any graph-valid walk `x` of walker `i`,
$F_n^{(i)}(v) = \mathbf{1}_{\{x_0(i) = v\}} - \mathbf{1}_{\{x_n(i) = v\}}$. -/
theorem antTotalFlow_antIndCross [DecidableEq V] (G : SimpleGraph V) {N : ℕ}
    (x : ℕ → Fin N → V) (hx : ∀ m, ∀ i, x (m + 1) i = x m i ∨ G.Adj (x m i) (x (m + 1) i))
    (i : Fin N) (n : ℕ) (v : V) :
    antTotalFlow G (antIndCross x i n) v =
      (if x 0 i = v then (1 : ℤ) else 0) - (if x n i = v then (1 : ℤ) else 0) := by
  classical
  rw [antTotalFlow_def]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsucc : ∑ w ∈ G.neighborFinset v, antIndCross x i (n + 1) v w =
        (∑ w ∈ G.neighborFinset v, antIndCross x i n v w) +
          ((if x n i = v ∧ G.Adj v (x (n + 1) i) then (1 : ℤ) else 0) -
            (if G.Adj v (x n i) ∧ x (n + 1) i = v then (1 : ℤ) else 0)) := by
      simp_rw [antIndCross_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      have h1 : (∑ w ∈ G.neighborFinset v,
            if x n i = v ∧ x (n + 1) i = w then (1 : ℤ) else 0) =
          if x n i = v ∧ G.Adj v (x (n + 1) i) then 1 else 0 := by
        by_cases hxn : x n i = v
        · by_cases hadj : G.Adj v (x (n + 1) i)
          · have hmem : x (n + 1) i ∈ G.neighborFinset v := (G.mem_neighborFinset v _).mpr hadj
            simp [hxn, hadj, hmem]
          · have hmem : x (n + 1) i ∉ G.neighborFinset v := by
              rw [G.mem_neighborFinset]; exact hadj
            simp [hxn, hadj, hmem]
        · simp [hxn]
      have h2 : (∑ w ∈ G.neighborFinset v,
            if x n i = w ∧ x (n + 1) i = v then (1 : ℤ) else 0) =
          if G.Adj v (x n i) ∧ x (n + 1) i = v then 1 else 0 := by
        by_cases hxn1 : x (n + 1) i = v
        · by_cases hadj : G.Adj v (x n i)
          · have hmem : x n i ∈ G.neighborFinset v := (G.mem_neighborFinset v _).mpr hadj
            simp [hxn1, hadj, hmem]
          · have hmem : x n i ∉ G.neighborFinset v := by
              rw [G.mem_neighborFinset]; exact hadj
            simp [hxn1, hadj, hmem]
        · simp [hxn1]
      rw [h1, h2]
    rw [hsucc, ih]
    rcases hx n i with heq | hadj
    · have hne1 : ¬ (x n i = v ∧ G.Adj v (x (n + 1) i)) := by
        rintro ⟨h1, h2⟩; rw [heq, h1] at h2; exact G.loopless.irrefl v h2
      have hne2 : ¬ (G.Adj v (x n i) ∧ x (n + 1) i = v) := by
        rintro ⟨h1, h2⟩; rw [← heq, h2] at h1; exact G.loopless.irrefl v h1
      have hzero : ((if x n i = v ∧ G.Adj v (x (n + 1) i) then (1 : ℤ) else 0) -
          (if G.Adj v (x n i) ∧ x (n + 1) i = v then (1 : ℤ) else 0)) = 0 := by
        simp [hne1, hne2]
      rw [hzero, add_zero, heq]
    · by_cases h1 : x n i = v
      · have hadj' : G.Adj v (x (n + 1) i) := h1 ▸ hadj
        have hne : x (n + 1) i ≠ v := (G.ne_of_adj hadj').symm
        simp [h1, hadj', hne]
      · by_cases h2 : x (n + 1) i = v
        · have hadj' : G.Adj v (x n i) := (h2 ▸ hadj).symm
          simp only [h1, false_and, ↓reduceIte, h2, hadj', and_self, zero_sub]
          ring
        · simp [h1, h2]

/-- Total flow bounds (`\label{def:Totalflow}`, lines 1312--1315): along any valid walk `x`,
$-N \le F_n(v) \le N$ for all $v \in V$, and $F_n(v) \ge 0$ whenever $v \notin \mathrm{End}_n$. -/
theorem antTotalFlow_antWalkCross_bounds [DecidableEq V] (G : SimpleGraph V) {N : ℕ}
    (x : ℕ → Fin N → V) (hx : ∀ m, ∀ i, x (m + 1) i = x m i ∨ G.Adj (x m i) (x (m + 1) i))
    (n : ℕ) (v : V) :
    -(N : ℤ) ≤ antTotalFlow G (antWalkCross x n) v ∧
      antTotalFlow G (antWalkCross x n) v ≤ N ∧
      (v ∉ Set.range (x n) → 0 ≤ antTotalFlow G (antWalkCross x n) v) := by
  classical
  have hsum : antTotalFlow G (antWalkCross x n) v =
      ∑ i : Fin N, antTotalFlow G (antIndCross x i n) v := by
    simp only [antTotalFlow_def, antWalkCross_def]
    exact Finset.sum_comm
  rw [hsum]
  have hterm : ∀ i : Fin N, -(1 : ℤ) ≤ antTotalFlow G (antIndCross x i n) v ∧
      antTotalFlow G (antIndCross x i n) v ≤ 1 ∧
      (v ∉ Set.range (x n) → 0 ≤ antTotalFlow G (antIndCross x i n) v) := fun i ↦ by
    rw [antTotalFlow_antIndCross G x hx i n v]
    refine ⟨?_, ?_, fun hv ↦ ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · have hne : x n i ≠ v := fun h ↦ hv ⟨i, h⟩
      simp [hne]
      split_ifs <;> omega
  refine ⟨?_, ?_, fun hv ↦ ?_⟩
  · calc -(N : ℤ) = ∑ _i : Fin N, (-1 : ℤ) := by simp
      _ ≤ ∑ i : Fin N, antTotalFlow G (antIndCross x i n) v :=
        Finset.sum_le_sum fun i _ ↦ (hterm i).1
  · calc ∑ i : Fin N, antTotalFlow G (antIndCross x i n) v
        ≤ ∑ _i : Fin N, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ (hterm i).2.1
      _ = N := by simp
  · exact Finset.sum_nonneg fun i _ ↦ (hterm i).2.2 hv

end Flows

/-! ### Section 4: Original Ant RW Markov Kernel and Path Law -/

section AntKernel

variable {V : Type*}

private abbrev AntMove (V : Type*) (N : ℕ) := Fin N × V

private noncomputable def antStepTarget {N : ℕ} (s : (Fin N → V) × (V → V → ℤ))
    (m : AntMove V N) : (Fin N → V) × (V → V → ℤ) :=
  (Function.update s.1 m.1 m.2, antCrossUpdate s.2 (s.1 m.1) m.2)

private theorem antStepTarget_injOn {N : ℕ} (G : SimpleGraph V) (s : (Fin N → V) × (V → V → ℤ)) :
    Set.InjOn (antStepTarget s) {m : AntMove V N | G.Adj (s.1 m.1) m.2} := by
  rintro ⟨j₁, u₁⟩ h₁ ⟨j₂, u₂⟩ h₂ heq
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  have hvec : Function.update s.1 j₁ u₁ = Function.update s.1 j₂ u₂ := (Prod.ext_iff.mp heq).1
  have hj : j₁ = j₂ := by
    by_contra hne
    have hval := congrFun hvec j₁
    rw [Function.update_self, Function.update_of_ne hne] at hval
    exact G.ne_of_adj h₁ hval.symm
  subst hj
  have hu : u₁ = u₂ := by
    have hval := congrFun hvec j₁
    simpa [Function.update_self] using hval
  subst hu
  rfl

private noncomputable def antMoveProb [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : ℕ) (W₁ W₂ : ℕ → ℝ) (s : (Fin N → V) × (V → V → ℤ)) (m : AntMove V N) :
    ℝ≥0∞ :=
  if G.Adj (s.1 m.1) m.2 then
    ENNReal.ofReal ((1 / (N : ℝ)) *
      (antSignedWeight W₁ W₂ (s.2 (s.1 m.1) m.2) /
        ∑ w ∈ G.neighborFinset (s.1 m.1), antSignedWeight W₁ W₂ (s.2 (s.1 m.1) w)))
  else 0

private theorem antMoveSum_pos [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty)
    {W₁ W₂ : ℕ → ℝ} (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (c : V → V → ℤ) (v : V) :
    0 < ∑ w ∈ G.neighborFinset v, antSignedWeight W₁ W₂ (c v w) := by
  obtain ⟨w₀, hw₀⟩ := hdeg v
  have hmem : w₀ ∈ G.neighborFinset v := (G.mem_neighborFinset v w₀).mpr hw₀
  exact Finset.sum_pos (fun w _ ↦ antSignedWeight_pos hW₁ hW₂ _) ⟨w₀, hmem⟩

private theorem sum_antMoveProb [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] {W₁ W₂ : ℕ → ℝ}
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (s : (Fin N → V) × (V → V → ℤ)) :
    ∑ m : AntMove V N, antMoveProb G N W₁ W₂ s m = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hnorm : ∀ j : Fin N,
      (∑ u : V, antMoveProb G N W₁ W₂ s (j, u)) = ENNReal.ofReal (1 / (N : ℝ)) := fun j ↦ by
    have hsum_pos := antMoveSum_pos G hdeg hW₁ hW₂ s.2 (s.1 j)
    have hterm_nn : ∀ u : V, 0 ≤ if G.Adj (s.1 j) u then
        (1 / (N : ℝ)) * (antSignedWeight W₁ W₂ (s.2 (s.1 j) u) /
          ∑ w ∈ G.neighborFinset (s.1 j), antSignedWeight W₁ W₂ (s.2 (s.1 j) w)) else 0 := by
      intro u
      split_ifs
      · exact mul_nonneg (by positivity)
          (div_nonneg (antSignedWeight_pos hW₁ hW₂ _).le hsum_pos.le)
      · exact le_rfl
    have heq : (∑ u : V, antMoveProb G N W₁ W₂ s (j, u)) =
        ∑ u : V, ENNReal.ofReal (if G.Adj (s.1 j) u then
          (1 / (N : ℝ)) * (antSignedWeight W₁ W₂ (s.2 (s.1 j) u) /
            ∑ w ∈ G.neighborFinset (s.1 j), antSignedWeight W₁ W₂ (s.2 (s.1 j) w)) else 0) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [antMoveProb]
      split_ifs <;> simp
    rw [heq, ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hterm_nn u)]
    have hsum_real : (∑ u : V, if G.Adj (s.1 j) u then
        (1 / (N : ℝ)) * (antSignedWeight W₁ W₂ (s.2 (s.1 j) u) /
          ∑ w ∈ G.neighborFinset (s.1 j), antSignedWeight W₁ W₂ (s.2 (s.1 j) w)) else 0) =
        1 / (N : ℝ) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun u : V ↦ G.Adj (s.1 j) u) =
          G.neighborFinset (s.1 j) := by
        ext u; simp [G.mem_neighborFinset]
      rw [hfilt, ← Finset.mul_sum, ← Finset.sum_div, div_self hsum_pos.ne', mul_one]
    rw [hsum_real]
  rw [Fintype.sum_prod_type]
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    mul_one_div_cancel hNpos.ne', ENNReal.ofReal_one]

/-- One-step transition `PMF` of the multi-particle Ant RW on state
space `(Fin N → V) × (V → V → ℤ)`. -/
noncomputable def antPMF [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (s : (Fin N → V) × (V → V → ℤ)) :
    PMF ((Fin N → V) × (V → V → ℤ)) := by
  classical
  exact (PMF.ofFintype (antMoveProb G N W₁ W₂ s) (sum_antMoveProb G hdeg N hW₁ hW₂ s)).map
    (antStepTarget s)

/-- Transition Markov kernel of the multi-particle Ant RW on `(Fin N → V) × (V → V → ℤ)`. -/
noncomputable def antKernel [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    Kernel ((Fin N → V) × (V → V → ℤ)) ((Fin N → V) × (V → V → ℤ)) := by
  let _ := Fintype.ofFinite V
  exact Kernel.ofPMF (antPMF G hdeg N W₁ W₂ hW₁ hW₂)

theorem antKernel_def [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    antKernel G hdeg N W₁ W₂ hW₁ hW₂ = Kernel.ofPMF (antPMF G hdeg N W₁ W₂ hW₁ hW₂) := by
  unfold antKernel
  congr!

instance instIsMarkovKernelAntKernel [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    IsMarkovKernel (antKernel G hdeg N W₁ W₂ hW₁ hW₂) := by
  let _ := Fintype.ofFinite V
  rw [antKernel_def]; infer_instance

/-- Path law $\mathbb{P}_\xi$ of the Ant RW Markov chain started from state `ξ = (x₀, c₀)`. -/
noncomputable def antLaw [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ξ : (Fin N → V) × (V → V → ℤ)) : Measure (ℕ → (Fin N → V) × (V → V → ℤ)) :=
  markovChainLaw (Measure.dirac ξ) (antKernel G hdeg N W₁ W₂ hW₁ hW₂)

theorem antLaw_def [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ξ : (Fin N → V) × (V → V → ℤ)) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ =
      markovChainLaw (Measure.dirac ξ) (antKernel G hdeg N W₁ W₂ hW₁ hW₂) := by rfl

instance instIsProbabilityMeasureAntLaw [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (ξ : (Fin N → V) × (V → V → ℤ)) :
    IsProbabilityMeasure (antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ) := by
  rw [antLaw_def]; infer_instance

/-- Standard initial state `(x₀, fun _ _ ↦ 0)` with zero initial crossing numbers. -/
def antInitState {N : ℕ} (x₀ : Fin N → V) : (Fin N → V) × (V → V → ℤ) :=
  (x₀, fun _ _ ↦ 0)

theorem antInitState_def {N : ℕ} (x₀ : Fin N → V) :
    antInitState x₀ = (x₀, fun _ _ ↦ 0) := by rfl

@[simp]
theorem antInitState_fst {N : ℕ} (x₀ : Fin N → V) : (antInitState x₀).1 = x₀ := by rfl

@[simp]
theorem antInitState_snd {N : ℕ} (x₀ : Fin N → V) (u v : V) :
    (antInitState x₀).2 u v = 0 := by rfl

/-- Exact single-step transition probability for walker `j` jumping from `s.1 j` to neighbor `u`
(`ER_Polynomial_Reinforcement_RW-R2.tex`, Eq. `\label{eq:transitions}`). -/
@[simp]
theorem antKernel_apply_step [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (s : (Fin N → V) × (V → V → ℤ)) {j : Fin N} {u : V}
    (hadj : G.Adj (s.1 j) u) :
    antKernel G hdeg N W₁ W₂ hW₁ hW₂ s
        {(Function.update s.1 j u, antCrossUpdate s.2 (s.1 j) u)} =
      ENNReal.ofReal ((1 / (N : ℝ)) *
        (antSignedWeight W₁ W₂ (s.2 (s.1 j) u) /
          ∑ w ∈ by classical exact G.neighborFinset (s.1 j),
            antSignedWeight W₁ W₂ (s.2 (s.1 j) w))) := by
  classical
  rw [antKernel_def, Kernel.ofPMF_apply_singleton, antPMF, PMF.map_apply, tsum_fintype]
  have hsum_eq : (∑ a : AntMove V N,
      if antStepTarget s (j, u) = antStepTarget s a then
        (PMF.ofFintype (antMoveProb G N W₁ W₂ s) (sum_antMoveProb G hdeg N hW₁ hW₂ s)) a
      else 0) = antMoveProb G N W₁ W₂ s (j, u) := by
    rw [Finset.sum_eq_single (j, u)]
    · simp [PMF.ofFintype_apply]
    · rintro ⟨j', u'⟩ _ hne
      by_cases hadj' : G.Adj (s.1 j') u'
      · have hne' : antStepTarget s (j, u) ≠ antStepTarget s (j', u') := fun h ↦
          hne ((antStepTarget_injOn G s hadj hadj' h).symm)
        simp [hne']
      · simp [PMF.ofFintype_apply, antMoveProb, hadj']
    · intro h
      exact (h (Finset.mem_univ (j, u))).elim
  simpa [antStepTarget, antMoveProb, hadj] using hsum_eq

/-- A configuration `s'` has zero one-step mass from `s` whenever no single neighbor jump
`(j, u)` maps `s` to `s'`. -/
theorem antKernel_apply_eq_zero [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {s s' : (Fin N → V) × (V → V → ℤ)}
    (h : ∀ j : Fin N, ∀ u : V, G.Adj (s.1 j) u →
      s' ≠ (Function.update s.1 j u, antCrossUpdate s.2 (s.1 j) u)) :
    antKernel G hdeg N W₁ W₂ hW₁ hW₂ s {s'} = 0 := by
  classical
  let _ := Fintype.ofFinite V
  rw [antKernel_def, Kernel.ofPMF_apply_singleton, antPMF, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun ⟨j, u⟩ _ ↦ ?_
  by_cases hadj : G.Adj (s.1 j) u
  · have hne : s' ≠ antStepTarget s (j, u) := h j u hadj
    simp [hne]
  · simp [PMF.ofFintype_apply, antMoveProb, hadj]

/-- Every connected graph with at least two vertices has nonempty neighbor set at every vertex. -/
theorem nonempty_neighborSet_of_connected {G : SimpleGraph V} [Nontrivial V]
    (hconn : G.Connected) (v : V) : (G.neighborSet v).Nonempty := by
  obtain ⟨u, hu⟩ := exists_ne v
  obtain ⟨w⟩ := hconn v u
  cases w with
  | nil => exact absurd rfl hu
  | @cons _ y _ hadj _ => exact ⟨y, hadj⟩

end AntKernel

/-! ### Section 5: Stopping Sets, Stopping Time $\tau$, Stopping Digraph $D_\tau$,
and Auxiliary Process $\vec{Y}^\tau$ -/

section StoppingDigraphDefs

variable {V : Type*}

/-- Endpoint set $\mathrm{End}(x) = \{x_j : j \in \mathrm{Fin}\,N\}$. -/
def antEndSet {N : ℕ} (x : Fin N → V) : Set V :=
  Set.range x

theorem antEndSet_def {N : ℕ} (x : Fin N → V) : antEndSet x = Set.range x := by rfl

@[simp]
theorem mem_antEndSet_iff {N : ℕ} {x : Fin N → V} {v : V} :
    v ∈ antEndSet x ↔ ∃ j : Fin N, x j = v := by rfl

/-- Strong crossing set $S(c) = \{v \in V : \exists w \in V, |c(v, w)| \ge N + 1\}$. -/
def antStrongSet (N : ℕ) (c : V → V → ℤ) : Set V :=
  {v : V | ∃ w : V, (N + 1 : ℤ) ≤ |c v w|}

theorem antStrongSet_def (N : ℕ) (c : V → V → ℤ) :
    antStrongSet N c = {v : V | ∃ w : V, (N + 1 : ℤ) ≤ |c v w|} := by rfl

@[simp]
theorem mem_antStrongSet_iff (N : ℕ) {c : V → V → ℤ} {v : V} :
    v ∈ antStrongSet N c ↔ ∃ w : V, (N + 1 : ℤ) ≤ |c v w| := by rfl

/-- States `(x, c)` satisfying $\mathrm{End}(x) \subseteq S(c)$. -/
def antTauTarget (V : Type*) (N : ℕ) : Set ((Fin N → V) × (V → V → ℤ)) :=
  {s | antEndSet s.1 ⊆ antStrongSet N s.2}

theorem antTauTarget_def (V : Type*) (N : ℕ) :
    antTauTarget V N = {s | antEndSet s.1 ⊆ antStrongSet N s.2} := by rfl

@[simp]
theorem mem_antTauTarget_iff {N : ℕ} {s : (Fin N → V) × (V → V → ℤ)} :
    s ∈ antTauTarget V N ↔ antEndSet s.1 ⊆ antStrongSet N s.2 := by rfl

/-- Vertex set $V_\tau$ of the stopping digraph $D(x, c)$ (`\label{def:D}`, line 1078):
$\mathrm{End}(x) \cup \{v \notin \mathrm{End}(x) : \exists w \sim_G v,\ c(v, w) \ne 0\}$. -/
def antStopVerts (G : SimpleGraph V) {N : ℕ} (x : Fin N → V) (c : V → V → ℤ) : Set V :=
  antEndSet x ∪ {v : V | v ∉ antEndSet x ∧ ∃ w : V, G.Adj v w ∧ c v w ≠ 0}

theorem antStopVerts_def (G : SimpleGraph V) {N : ℕ} (x : Fin N → V) (c : V → V → ℤ) :
    antStopVerts G x c =
      antEndSet x ∪ {v : V | v ∉ antEndSet x ∧ ∃ w : V, G.Adj v w ∧ c v w ≠ 0} := by rfl

theorem antStopVerts_eq_union (G : SimpleGraph V) {N : ℕ} (x : Fin N → V) (c : V → V → ℤ) :
    antStopVerts G x c = antEndSet x ∪ {v : V | ∃ w : V, G.Adj v w ∧ c v w ≠ 0} := by
  ext v
  simp only [antStopVerts_def, Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-- Directed stopping graph $D(x, c) = (V_\tau, \vec{E}_\tau)$ (`\label{def:D}`, line 1079):
arcs are ordered pairs `(v, w)` with `v, w ∈ V_\tau`, `G.Adj v w`, and `c v w > 0`. -/
def antStopDigraph (G : SimpleGraph V) {N : ℕ} (x : Fin N → V) (c : V → V → ℤ) : Digraph V where
  Adj v w := v ∈ antStopVerts G x c ∧ w ∈ antStopVerts G x c ∧ G.Adj v w ∧ 0 < c v w

@[simp]
theorem antStopDigraph_adj (G : SimpleGraph V) {N : ℕ} (x : Fin N → V) (c : V → V → ℤ) (v w : V) :
    (antStopDigraph G x c).Adj v w ↔
      v ∈ antStopVerts G x c ∧ w ∈ antStopVerts G x c ∧ G.Adj v w ∧ 0 < c v w := by rfl

theorem antStopDigraph_isOriented (G : SimpleGraph V) {N : ℕ} (x : Fin N → V) {c : V → V → ℤ}
    (hc : IsAntisymmCross c) : (antStopDigraph G x c).IsOriented := by
  rw [Digraph.isOriented_iff]
  rintro u v ⟨_, _, _, huv⟩ ⟨_, _, _, hvu⟩
  have heq : c u v = -c v u := hc u v
  omega

theorem antStopDigraph_isLoopless (G : SimpleGraph V) {N : ℕ} (x : Fin N → V) (c : V → V → ℤ) :
    (antStopDigraph G x c).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v hv
  exact G.loopless.irrefl v hv.2.2.1

/-- First hitting time $\tau$ (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 1072):
the first time `n ≥ 0` at which $\mathrm{End}_n \subseteq S_n$. -/
noncomputable def antTau (V : Type*) (N : ℕ) :
    (ℕ → (Fin N → V) × (V → V → ℤ)) → WithTop ℕ :=
  hittingAfter (fun k ω ↦ ω k) (antTauTarget V N) 0

theorem antTau_def (V : Type*) (N : ℕ) :
    antTau V N = hittingAfter (fun k ω ↦ ω k) (antTauTarget V N) 0 := by rfl

/-- Shifted stopping time $\tau_\rho = \rho + \tau(\theta_\rho \omega)$ after a stopping time
`ρ` (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 1072 & line 1257). -/
noncomputable def antTauAfter (V : Type*) (N : ℕ)
    (ρ : (ℕ → (Fin N → V) × (V → V → ℤ)) → WithTop ℕ)
    (ω : ℕ → (Fin N → V) × (V → V → ℤ)) : WithTop ℕ :=
  match ρ ω with
  | ⊤ => ⊤
  | (r : ℕ) => (r : WithTop ℕ) + antTau V N (pathTail ω r)

theorem antTauAfter_def (V : Type*) (N : ℕ)
    (ρ : (ℕ → (Fin N → V) × (V → V → ℤ)) → WithTop ℕ)
    (ω : ℕ → (Fin N → V) × (V → V → ℤ)) :
    antTauAfter V N ρ ω = match ρ ω with
      | ⊤ => ⊤
      | (r : ℕ) => (r : WithTop ℕ) + antTau V N (pathTail ω r) := by rfl

@[simp]
theorem antTauAfter_zero (V : Type*) (N : ℕ) (ω : ℕ → (Fin N → V) × (V → V → ℤ)) :
    antTauAfter V N (fun _ ↦ 0) ω = antTau V N ω := by
  rw [antTauAfter_def]
  change (0 : WithTop ℕ) + antTau V N (pathTail ω 0) = _
  rw [zero_add, pathTail_zero]

theorem isStoppingTime_antTau [Finite V] [MeasurableSpace V] (N : ℕ)
    [DiscreteMeasurableSpace V] :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → V) × (V → V → ℤ)))
      (antTau V N) := by
  have : DiscreteMeasurableSpace ((Fin N → V) × (V → V → ℤ)) := inferInstance
  exact Filtration.adapted_piLE.isStoppingTime_hittingAfter (MeasurableSet.of_discrete)

end StoppingDigraphDefs

/-! ### Section 5: Auxiliary Directed Walk $\vec{Y}$, Monotone Set $\mathcal{A}^\uparrow$,
and Radon--Nikodym Ratio -/

section AuxiliaryProcess

variable {V : Type*}

private noncomputable def antAuxStepTarget {N : ℕ} (s : (Fin N → V) × (V → V → ℤ))
    (m : AntMove V N) : (Fin N → V) × (V → V → ℤ) :=
  (Function.update s.1 m.1 m.2, antAuxCrossUpdate s.2 (s.1 m.1) m.2)

private theorem antAuxStepTarget_injOn {N : ℕ} (D : Digraph V) (hloop : D.IsLoopless)
    (s : (Fin N → V) × (V → V → ℤ)) :
    Set.InjOn (antAuxStepTarget s) {m : AntMove V N | D.Adj (s.1 m.1) m.2} := by
  rintro ⟨j₁, u₁⟩ h₁ ⟨j₂, u₂⟩ h₂ heq
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  have hvec : Function.update s.1 j₁ u₁ = Function.update s.1 j₂ u₂ := (Prod.ext_iff.mp heq).1
  have hj : j₁ = j₂ := by
    by_contra hne
    have hval := congrFun hvec j₁
    rw [Function.update_self, Function.update_of_ne hne] at hval
    exact hloop.ne_of_adj h₁ hval.symm
  subst hj
  have hu : u₁ = u₂ := by
    have hval := congrFun hvec j₁
    simpa [Function.update_self] using hval
  subst hu
  rfl

private noncomputable def antAuxMoveProb [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (N : ℕ) (W₁ : ℕ → ℝ) (s : (Fin N → V) × (V → V → ℤ)) (m : AntMove V N) :
    ℝ≥0∞ :=
  by
    classical
    exact if ∃ w : V, D.Adj (s.1 m.1) w then
      if D.Adj (s.1 m.1) m.2 then
        ENNReal.ofReal ((1 / (N : ℝ)) *
          (W₁ (s.2 (s.1 m.1) m.2).toNat /
            ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj (s.1 m.1) w),
              W₁ (s.2 (s.1 m.1) w).toNat))
      else 0
    else if m.2 = s.1 m.1 then ENNReal.ofReal (1 / (N : ℝ)) else 0

private theorem sum_antAuxMoveProb [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (N : ℕ) [NeZero N] {W₁ : ℕ → ℝ} (hW₁ : ∀ k, 0 < W₁ k) (s : (Fin N → V) × (V → V → ℤ)) :
    ∑ m : AntMove V N, antAuxMoveProb D N W₁ s m = 1 := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hnorm : ∀ j : Fin N,
      (∑ u : V, antAuxMoveProb D N W₁ s (j, u)) = ENNReal.ofReal (1 / (N : ℝ)) := fun j ↦ by
    by_cases hout : ∃ w : V, D.Adj (s.1 j) w
    · obtain ⟨w₀, hw₀⟩ := hout
      have hne_filt : (Finset.univ.filter fun w : V ↦ D.Adj (s.1 j) w).Nonempty :=
        ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩⟩
      have hden_pos : 0 < ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj (s.1 j) w),
          W₁ (s.2 (s.1 j) w).toNat :=
        Finset.sum_pos (fun w _ ↦ hW₁ _) hne_filt
      have hterm_nn : ∀ u : V, 0 ≤ if D.Adj (s.1 j) u then
          (1 / (N : ℝ)) * (W₁ (s.2 (s.1 j) u).toNat /
            ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj (s.1 j) w),
              W₁ (s.2 (s.1 j) w).toNat) else 0 := fun u ↦ by
        split_ifs
        · exact mul_nonneg (by positivity) (div_nonneg (hW₁ _).le hden_pos.le)
        · exact le_rfl
      have heq : (∑ u : V, antAuxMoveProb D N W₁ s (j, u)) =
          ∑ u : V, ENNReal.ofReal (if D.Adj (s.1 j) u then
            (1 / (N : ℝ)) * (W₁ (s.2 (s.1 j) u).toNat /
              ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj (s.1 j) w),
                W₁ (s.2 (s.1 j) w).toNat) else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have h1 : ∃ w : V, D.Adj (s.1 j) w := ⟨w₀, hw₀⟩
        by_cases hadj : D.Adj (s.1 j) u
        · simp [antAuxMoveProb, h1, hadj]
        · simp [antAuxMoveProb, h1, hadj]
      rw [heq, ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hterm_nn u)]
      have hsum_real : (∑ u : V, if D.Adj (s.1 j) u then
          (1 / (N : ℝ)) * (W₁ (s.2 (s.1 j) u).toNat /
            ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj (s.1 j) w),
              W₁ (s.2 (s.1 j) w).toNat) else 0) = 1 / (N : ℝ) := by
        rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_div, div_self hden_pos.ne',
          mul_one]
      rw [hsum_real]
    · have heq : (∑ u : V, antAuxMoveProb D N W₁ s (j, u)) =
          ∑ u : V, if u = s.1 j then ENNReal.ofReal (1 / (N : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [antAuxMoveProb, hout]
      rw [heq]
      simp
  rw [Fintype.sum_prod_type]
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    mul_one_div_cancel hNpos.ne', ENNReal.ofReal_one]

/-- One-step transition `PMF` of the auxiliary directed reinforced random walk $\vec{Y}$ on a
directed graph `D`, advancing `c` forward-only via `antAuxCrossUpdate`
(`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 1094--1105). -/
noncomputable def antAuxPMF [Fintype V] (D : Digraph V) (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (s : (Fin N → V) × (V → V → ℤ)) :
    PMF ((Fin N → V) × (V → V → ℤ)) := by
  classical
  exact (PMF.ofFintype (antAuxMoveProb D N W₁ s) (sum_antAuxMoveProb D N hW₁ s)).map
    (antAuxStepTarget s)

/-- Markov kernel of the auxiliary directed reinforced random walk $\vec{Y}$ on digraph `D`. -/
noncomputable def antAuxKernel [Finite V] (D : Digraph V) (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    Kernel ((Fin N → V) × (V → V → ℤ)) ((Fin N → V) × (V → V → ℤ)) := by
  let _ := Fintype.ofFinite V
  exact Kernel.ofPMF (antAuxPMF D N W₁ hW₁)

theorem antAuxKernel_def [Fintype V] (D : Digraph V) (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    antAuxKernel D N W₁ hW₁ = Kernel.ofPMF (antAuxPMF D N W₁ hW₁) := by
  unfold antAuxKernel
  congr!

instance instIsMarkovKernelAntAuxKernel [Finite V] (D : Digraph V) (N : ℕ) [NeZero N]
    (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    IsMarkovKernel (antAuxKernel D N W₁ hW₁) := by
  let _ := Fintype.ofFinite V
  rw [antAuxKernel_def]; infer_instance

/-- Path law of the auxiliary directed process $\vec{Y}$ on digraph `D` started from state `ξ`. -/
noncomputable def antAuxLaw [Finite V] (D : Digraph V) (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ξ : (Fin N → V) × (V → V → ℤ)) : Measure (ℕ → (Fin N → V) × (V → V → ℤ)) :=
  markovChainLaw (Measure.dirac ξ) (antAuxKernel D N W₁ hW₁)

theorem antAuxLaw_def [Finite V] (D : Digraph V) (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ξ : (Fin N → V) × (V → V → ℤ)) :
    antAuxLaw D N W₁ hW₁ ξ = markovChainLaw (Measure.dirac ξ) (antAuxKernel D N W₁ hW₁) := by rfl

instance instIsProbabilityMeasureAntAuxLaw [Finite V] (D : Digraph V) (N : ℕ) [NeZero N]
    (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ξ : (Fin N → V) × (V → V → ℤ)) :
    IsProbabilityMeasure (antAuxLaw D N W₁ hW₁ ξ) := by
  rw [antAuxLaw_def]; infer_instance

/-- Exact single-step transition probability for the auxiliary walk $\vec{Y}$ along an arc
`D.Adj (s.1 j) u` in a loopless digraph `D` (`ER_Polynomial_Reinforcement_RW-R2.tex`,
line 1098). -/
@[simp]
theorem antAuxKernel_apply_step [Fintype V] (D : Digraph V) (hloop : D.IsLoopless)
    (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (s : (Fin N → V) × (V → V → ℤ)) {j : Fin N} {u : V}
    (hadj : D.Adj (s.1 j) u) :
    antAuxKernel D N W₁ hW₁ s
        {(Function.update s.1 j u, antAuxCrossUpdate s.2 (s.1 j) u)} =
      ENNReal.ofReal ((1 / (N : ℝ)) *
        (W₁ (s.2 (s.1 j) u).toNat /
          ∑ w ∈ by classical exact Finset.univ.filter (fun w : V ↦ D.Adj (s.1 j) w),
            W₁ (s.2 (s.1 j) w).toNat)) := by
  classical
  rw [antAuxKernel_def, Kernel.ofPMF_apply_singleton, antAuxPMF, PMF.map_apply, tsum_fintype]
  have hout : ∃ w : V, D.Adj (s.1 j) w := ⟨u, hadj⟩
  have hsum_eq : (∑ a : AntMove V N,
      if antAuxStepTarget s (j, u) = antAuxStepTarget s a then
        (PMF.ofFintype (antAuxMoveProb D N W₁ s) (sum_antAuxMoveProb D N hW₁ s)) a
      else 0) = antAuxMoveProb D N W₁ s (j, u) := by
    rw [Finset.sum_eq_single (j, u)]
    · simp [PMF.ofFintype_apply]
    · rintro ⟨j', u'⟩ _ hne
      by_cases hout' : ∃ w : V, D.Adj (s.1 j') w
      · by_cases hadj' : D.Adj (s.1 j') u'
        · have hne' : antAuxStepTarget s (j, u) ≠ antAuxStepTarget s (j', u') := fun h ↦
            hne ((antAuxStepTarget_injOn D hloop s hadj hadj' h).symm)
          simp [hne']
        · simp [PMF.ofFintype_apply, antAuxMoveProb, hout', hadj']
      · by_cases hu' : u' = s.1 j'
        · have hne' : antAuxStepTarget s (j, u) ≠ antAuxStepTarget s (j', u') := by
            intro h
            have hvec := congrFun (Prod.ext_iff.mp h).1 j
            have hupd : Function.update s.1 j' u' = s.1 := by
              subst hu'; exact Function.update_eq_self j' s.1
            change Function.update s.1 j u j = Function.update s.1 j' u' j at hvec
            rw [hupd, Function.update_self] at hvec
            exact hloop.ne_of_adj hadj hvec.symm
          simp [hne']
        · simp [PMF.ofFintype_apply, antAuxMoveProb, hout', hu']
    · intro h
      exact (h (Finset.mem_univ (j, u))).elim
  have hval : antAuxMoveProb D N W₁ s (j, u) =
      ENNReal.ofReal ((1 / (N : ℝ)) *
        (W₁ (s.2 (s.1 j) u).toNat /
          ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj (s.1 j) w),
            W₁ (s.2 (s.1 j) w).toNat)) := by
    simp only [antAuxMoveProb, hout, ↓reduceIte, hadj]
  simpa [antAuxStepTarget, hval] using hsum_eq

/-- A configuration `s'` has zero one-step mass under `antAuxKernel` whenever no arc jump
`(j, u)` maps `s` to `s'` (assuming every occupied vertex has an outgoing arc in `D`). -/
theorem antAuxKernel_apply_eq_zero [Finite V] (D : Digraph V) (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {s s' : (Fin N → V) × (V → V → ℤ)}
    (hout : ∀ j : Fin N, ∃ w : V, D.Adj (s.1 j) w)
    (h : ∀ j : Fin N, ∀ u : V, D.Adj (s.1 j) u →
      s' ≠ (Function.update s.1 j u, antAuxCrossUpdate s.2 (s.1 j) u)) :
    antAuxKernel D N W₁ hW₁ s {s'} = 0 := by
  classical
  let _ := Fintype.ofFinite V
  rw [antAuxKernel_def, Kernel.ofPMF_apply_singleton, antAuxPMF, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun ⟨j, u⟩ _ ↦ ?_
  have hj_out := hout j
  by_cases hadj : D.Adj (s.1 j) u
  · have hne : s' ≠ antAuxStepTarget s (j, u) := h j u hadj
    simp [hne]
  · simp [PMF.ofFintype_apply, antAuxMoveProb, hj_out, hadj]

end AuxiliaryProcess

/-! ### Section 5: Monotone Set $\mathcal{A}^\uparrow_\tau$, Radon--Nikodym Ratio
$\frac{d\vec{X}}{d\vec{Y}}$, $\mathcal{D}^\infty$, $\mathrm{Monot}$, and $\mathrm{LocTrapp}$ -/

section AntEventsAndRN

variable {V : Type*}

/-- Position-only lattice step condition: consecutive configurations `x, y : Fin N → V` differ in
a single moving coordinate along an arc of `D : Digraph V`. -/
def IsAuxStep (D : Digraph V) {N : ℕ} (x y : Fin N → V) : Prop :=
  (latticeDigraph D N).Adj x y

theorem isAuxStep_def (D : Digraph V) {N : ℕ} (x y : Fin N → V) :
    IsAuxStep D x y ↔ (latticeDigraph D N).Adj x y := by rfl

/-- Monotone path set $\mathcal{A}^\uparrow(D)$ (`\label{def:Atau}`, line 1115): infinite
trajectories `π : ℕ → Fin N → V` forming a path in the lattice digraph $D^N$. -/
def antAuxGoodTrajSet (D : Digraph V) (N : ℕ) : Set (ℕ → Fin N → V) :=
  {π | ∀ n : ℕ, IsAuxStep D (π n) (π (n + 1))}

theorem antAuxGoodTrajSet_def (D : Digraph V) (N : ℕ) :
    antAuxGoodTrajSet D N = {π | ∀ n : ℕ, IsAuxStep D (π n) (π (n + 1))} := by rfl

@[simp]
theorem mem_antAuxGoodTrajSet_iff {D : Digraph V} {N : ℕ} {π : ℕ → Fin N → V} :
    π ∈ antAuxGoodTrajSet D N ↔ ∀ n : ℕ, (latticeDigraph D N).Adj (π n) (π (n + 1)) := by
  rfl

/-- Finite-horizon monotone path prefix predicate $\pi_0^m \in \mathcal{A}^\uparrow(D)$ starting
at `x₀ : Fin N → V`. -/
def antAuxGoodPrefix (D : Digraph V) {N : ℕ} (x₀ : Fin N → V) (m : ℕ)
    (π : Fin (m + 1) → Fin N → V) : Prop :=
  π 0 = x₀ ∧ ∀ k : Fin m, (latticeDigraph D N).Adj (π k.castSucc) (π k.succ)

theorem antAuxGoodPrefix_def (D : Digraph V) {N : ℕ} (x₀ : Fin N → V) (m : ℕ)
    (π : Fin (m + 1) → Fin N → V) :
    antAuxGoodPrefix D x₀ m π ↔
      π 0 = x₀ ∧ ∀ k : Fin m, (latticeDigraph D N).Adj (π k.castSucc) (π k.succ) := by rfl

/-- Crossing-number step determined by two consecutive lattice configurations `x, y : Fin N → V`:
if `x i = y i` for all `i ≠ j` and `x j ≠ y j` for some unique coordinate `j`, update `c` by
`antCrossUpdate c (x j) (y j)`; otherwise leave `c` unchanged. -/
noncomputable def antStepCrossUpdate {N : ℕ} (c : V → V → ℤ) (x y : Fin N → V) :
    V → V → ℤ := by
  classical
  exact if h : ∃ j : Fin N, (∀ i ≠ j, x i = y i) ∧ x j ≠ y j then
    let j := Classical.choose h
    antCrossUpdate c (x j) (y j)
  else c

theorem antStepCrossUpdate_eq_of_adj {N : ℕ} {D : Digraph V}
    (hloop : D.IsLoopless) (c : V → V → ℤ) {x y : Fin N → V} {j : Fin N}
    (hfix : ∀ i ≠ j, x i = y i) (hadj : D.Adj (x j) (y j)) :
    antStepCrossUpdate c x y = antCrossUpdate c (x j) (y j) := by
  classical
  have hne : x j ≠ y j := hloop.ne_of_adj hadj
  have hex : ∃ k : Fin N, (∀ i ≠ k, x i = y i) ∧ x k ≠ y k := ⟨j, hfix, hne⟩
  have hpos : antStepCrossUpdate c x y =
      antCrossUpdate c (x (Classical.choose hex)) (y (Classical.choose hex)) := by
    simp only [antStepCrossUpdate, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have huniq : Classical.choose hex = j := by
    by_contra hdiff
    exact hspec.2 (hfix (Classical.choose hex) hdiff)
  rw [hpos, huniq]

/-- Forward-only crossing-number step along `(x, y)` for the auxiliary walk $\vec{Y}$. -/
noncomputable def antAuxStepCrossUpdate {N : ℕ} (c : V → V → ℤ) (x y : Fin N → V) :
    V → V → ℤ := by
  classical
  exact if h : ∃ j : Fin N, (∀ i ≠ j, x i = y i) ∧ x j ≠ y j then
    let j := Classical.choose h
    antAuxCrossUpdate c (x j) (y j)
  else c

theorem antAuxStepCrossUpdate_eq_of_adj {N : ℕ} {D : Digraph V}
    (hloop : D.IsLoopless) (c : V → V → ℤ) {x y : Fin N → V} {j : Fin N}
    (hfix : ∀ i ≠ j, x i = y i) (hadj : D.Adj (x j) (y j)) :
    antAuxStepCrossUpdate c x y = antAuxCrossUpdate c (x j) (y j) := by
  classical
  have hne : x j ≠ y j := hloop.ne_of_adj hadj
  have hex : ∃ k : Fin N, (∀ i ≠ k, x i = y i) ∧ x k ≠ y k := ⟨j, hfix, hne⟩
  have hpos : antAuxStepCrossUpdate c x y =
      antAuxCrossUpdate c (x (Classical.choose hex)) (y (Classical.choose hex)) := by
    simp only [antAuxStepCrossUpdate, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have huniq : Classical.choose hex = j := by
    by_contra hdiff
    exact hspec.2 (hfix (Classical.choose hex) hdiff)
  rw [hpos, huniq]

private noncomputable def antCrossAtStep {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) : ℕ → V → V → ℤ
  | 0 => c₀
  | k + 1 =>
    if hk : k < m then
      antStepCrossUpdate (antCrossAtStep c₀ π k)
        (π ⟨k, Nat.lt_succ_of_lt hk⟩) (π ⟨k + 1, Nat.succ_lt_succ hk⟩)
    else c₀

private noncomputable def antAuxCrossAtStep {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) : ℕ → V → V → ℤ
  | 0 => c₀
  | k + 1 =>
    if hk : k < m then
      antAuxStepCrossUpdate (antAuxCrossAtStep c₀ π k)
        (π ⟨k, Nat.lt_succ_of_lt hk⟩) (π ⟨k + 1, Nat.succ_lt_succ hk⟩)
    else c₀

/-- Prefix lifting of a position path `π : Fin (m + 1) → Fin N → V` to the joint Ant RW state
space `(Fin N → V) × (V → V → ℤ)` starting from crossing field `c₀`. -/
noncomputable def antLiftPrefix {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) (k : Fin (m + 1)) : (Fin N → V) × (V → V → ℤ) :=
  (π k, antCrossAtStep c₀ π k.1)

/-- Prefix lifting of `π` to the auxiliary forward-only crossing field `(V → V → ℤ)`. -/
noncomputable def antAuxLiftPrefix {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) (k : Fin (m + 1)) : (Fin N → V) × (V → V → ℤ) :=
  (π k, antAuxCrossAtStep c₀ π k.1)

@[simp]
theorem antLiftPrefix_zero {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) : antLiftPrefix c₀ π 0 = (π 0, c₀) := by rfl

@[simp]
theorem antAuxLiftPrefix_zero {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) : antAuxLiftPrefix c₀ π 0 = (π 0, c₀) := by rfl

theorem antLiftPrefix_succ {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) (k : Fin m) :
    antLiftPrefix c₀ π k.succ =
      (π k.succ,
        antStepCrossUpdate (antLiftPrefix c₀ π k.castSucc).2 (π k.castSucc) (π k.succ)) := by
  simp only [antLiftPrefix, Fin.val_succ, antCrossAtStep, Fin.isLt, ↓reduceDIte,
    Fin.val_castSucc]
  rfl

theorem antAuxLiftPrefix_succ {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) (k : Fin m) :
    antAuxLiftPrefix c₀ π k.succ =
      (π k.succ,
        antAuxStepCrossUpdate
          (antAuxLiftPrefix c₀ π k.castSucc).2 (π k.castSucc) (π k.succ)) := by
  simp only [antAuxLiftPrefix, Fin.val_succ, antAuxCrossAtStep, Fin.isLt, ↓reduceDIte,
    Fin.val_castSucc]
  rfl

/-- Finite-horizon Radon--Nikodym likelihood ratio
$\frac{d\vec{X}}{d\vec{Y}}(\pi_0^m) =
\frac{\mathbb{P}_{\xi_0}(\vec{X}_0^m = \pi_0^m)}{\mathbb{P}_{\xi_0}(\vec{Y}_0^m = \pi_0^m)}$
along a monotone path prefix `π` starting from `ξ₀ = (x₀, c₀)` (`\label{def:dXdY}`, lines
1120--1122). -/
noncomputable def antRnRatio [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (D : Digraph V) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ξ₀ : (Fin N → V) × (V → V → ℤ)) (m : ℕ) (π : Fin (m + 1) → Fin N → V) : ℝ :=
  (((antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ₀).map
      fun ω (k : Fin (m + 1)) ↦ (ω k.1).1).real {π}) /
    (((antAuxLaw D N W₁ hW₁ ξ₀).map
      fun ω (k : Fin (m + 1)) ↦ (ω k.1).1).real {π})

theorem antRnRatio_def [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (D : Digraph V) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ξ₀ : (Fin N → V) × (V → V → ℤ)) (m : ℕ) (π : Fin (m + 1) → Fin N → V) :
    antRnRatio G hdeg D N W₁ W₂ hW₁ hW₂ ξ₀ m π =
      (((antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ₀).map
          fun ω (k : Fin (m + 1)) ↦ (ω k.1).1).real {π}) /
        (((antAuxLaw D N W₁ hW₁ ξ₀).map
          fun ω (k : Fin (m + 1)) ↦ (ω k.1).1).real {π}) := by rfl

/-- Set of vertices $V^\infty$ visited infinitely often by a multi-walker trajectory
`x : ℕ → Fin N → V` (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 896 & `\label{def:Dinfty}`). -/
def antInfVertices {N : ℕ} (x : ℕ → Fin N → V) : Set V :=
  {v : V | ∃ j : Fin N, ∀ m : ℕ, ∃ n ≥ m, x n j = v}

theorem antInfVertices_def {N : ℕ} (x : ℕ → Fin N → V) :
    antInfVertices x = {v : V | ∃ j : Fin N, ∀ m : ℕ, ∃ n ≥ m, x n j = v} := by rfl

theorem mem_antInfVertices_iff {N : ℕ} {x : ℕ → Fin N → V} {v : V} :
    v ∈ antInfVertices x ↔ ∃ j : Fin N, ∀ m : ℕ, ∃ n ≥ m, x n j = v := by rfl

/-- Equivalence for any `N`: a vertex is visited infinitely often by some walker iff it is visited
at arbitrarily large times by the collection. -/
theorem mem_antInfVertices_iff_forall_exists {N : ℕ} {x : ℕ → Fin N → V} {v : V} :
    v ∈ antInfVertices x ↔ ∀ m : ℕ, ∃ n ≥ m, ∃ j : Fin N, x n j = v := by
  constructor
  · rintro ⟨j, hj⟩ m
    obtain ⟨n, hn, hnv⟩ := hj m
    exact ⟨n, hn, j, hnv⟩
  · intro hall
    by_contra hnone
    simp only [mem_antInfVertices_iff, not_exists, not_forall] at hnone
    choose m hm using hnone
    let M := Finset.univ.sup fun j : Fin N ↦ m j
    obtain ⟨n, hn, j, hj⟩ := hall M
    have hm_le : m j ≤ n := (Finset.le_sup (f := m) (Finset.mem_univ j)).trans hn
    exact hm j n ⟨hm_le, hj⟩

/-- Vertex-induced directed graph
$\mathcal{D}^\infty = (\mathcal{V}^\infty, \vec{\mathcal{E}}^\infty)$ with vertex set
`antInfVertices x` and arcs inherited from `D` (`\label{def:Dinfty}`, line 1146; see
`README.md#formalization-notes` for why edge-wise infinite crossings form disjoint circuits even
when the vertex
induced subgraph includes unused chords). -/
def antInfInducedDigraph (D : Digraph V) {N : ℕ} (x : ℕ → Fin N → V) : Digraph V where
  Adj u v := u ∈ antInfVertices x ∧ v ∈ antInfVertices x ∧ D.Adj u v

@[simp]
theorem antInfInducedDigraph_adj (D : Digraph V) {N : ℕ} (x : ℕ → Fin N → V) (u v : V) :
    (antInfInducedDigraph D x).Adj u v ↔
      u ∈ antInfVertices x ∧ v ∈ antInfVertices x ∧ D.Adj u v := by rfl

/-- Directed infinite-crossing graph whose arcs `(u, v)` are those crossed infinitely often by
the trajectory `x` (equal to a disjoint union of directed circuits on $\mathrm{LocTrapp}$). -/
def antInfArcDigraph {N : ℕ} (x : ℕ → Fin N → V) : Digraph V where
  Adj u v := u ≠ v ∧ ∀ m : ℕ, ∃ n ≥ m, ∃ j : Fin N, x n j = u ∧ x (n + 1) j = v

@[simp]
theorem antInfArcDigraph_adj {N : ℕ} (x : ℕ → Fin N → V) (u v : V) :
    (antInfArcDigraph x).Adj u v ↔
      u ≠ v ∧ ∀ m : ℕ, ∃ n ≥ m, ∃ j : Fin N, x n j = u ∧ x (n + 1) j = v := by rfl

/-- Event $\mathrm{Monot}$ (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 905): there exists
$m \in \mathbb{N}$ such that $n \mapsto c_n(u, v)$ is monotone (nondecreasing or nonincreasing) on
`[m, ∞)` for every ordered pair `(u, v)`. -/
def antMonotEvent (V : Type*) (N : ℕ) :
    Set (ℕ → (Fin N → V) × (V → V → ℤ)) :=
  {ω | ∃ m : ℕ, ∀ u v : V,
    (∀ n₁ n₂ : ℕ, m ≤ n₁ → n₁ ≤ n₂ → (ω n₁).2 u v ≤ (ω n₂).2 u v) ∨
      (∀ n₁ n₂ : ℕ, m ≤ n₁ → n₁ ≤ n₂ → (ω n₂).2 u v ≤ (ω n₁).2 u v)}

theorem antMonotEvent_def (V : Type*) (N : ℕ) :
    antMonotEvent V N =
      {ω | ∃ m : ℕ, ∀ u v : V,
        (∀ n₁ n₂ : ℕ, m ≤ n₁ → n₁ ≤ n₂ → (ω n₁).2 u v ≤ (ω n₂).2 u v) ∨
          (∀ n₁ n₂ : ℕ, m ≤ n₁ → n₁ ≤ n₂ → (ω n₂).2 u v ≤ (ω n₁).2 u v)} := by rfl

/-- Local trapping event $\mathrm{LocTrapp}$ (`ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 907--913 & 1153--1165): `Monot` occurs after some time `m`, and there exist `1 ≤ K ≤ N` and
pairwise vertex-disjoint circuits $(C_i)_{i \in [K]}$ in $G$ (each directed in the eventual
crossing orientation) such that $V^\infty = \bigcup_{i=1}^K V(C_i)$ and the edges crossed
infinitely often coincide with $\bigcup_{i=1}^K \vec{E}(C_i)$. -/
def antLocTrappEvent (G : SimpleGraph V) (N : ℕ) :
    Set (ℕ → (Fin N → V) × (V → V → ℤ)) :=
  {ω | ω ∈ antMonotEvent V N ∧
    ∃ (K : ℕ) (C : Fin K → List V),
      1 ≤ K ∧ K ≤ N ∧
      (∀ i : Fin K, G.toDigraph.IsDirectedCycle (C i)) ∧
      (∀ i j : Fin K, i ≠ j → List.Disjoint (C i) (C j)) ∧
      (antInfVertices (fun n ↦ (ω n).1) = ⋃ i : Fin K, {v : V | v ∈ C i}) ∧
      ((antInfArcDigraph (fun n ↦ (ω n).1)).arcSet =
        ⋃ i : Fin K, cycleListArcSet (C i))}

theorem antLocTrappEvent_def (G : SimpleGraph V) (N : ℕ) :
    antLocTrappEvent G N =
      {ω | ω ∈ antMonotEvent V N ∧
        ∃ (K : ℕ) (C : Fin K → List V),
          1 ≤ K ∧ K ≤ N ∧
          (∀ i : Fin K, G.toDigraph.IsDirectedCycle (C i)) ∧
          (∀ i j : Fin K, i ≠ j → List.Disjoint (C i) (C j)) ∧
          (antInfVertices (fun n ↦ (ω n).1) = ⋃ i : Fin K, {v : V | v ∈ C i}) ∧
          ((antInfArcDigraph (fun n ↦ (ω n).1)).arcSet =
            ⋃ i : Fin K, cycleListArcSet (C i))} := by rfl

/-- Directed monotone trapping event $\mathcal{C}^\uparrow(D)$
(`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 1153--1158): trajectories `π : ℕ → Fin N → V` in
$\mathcal{A}^\uparrow(D)$ whose infinite visits and infinitely crossed arcs decompose into
$1 \le K \le N$ pairwise vertex-disjoint directed circuits in `D`. -/
def antAuxTrapSet (D : Digraph V) (N : ℕ) : Set (ℕ → Fin N → V) :=
  {π | π ∈ antAuxGoodTrajSet D N ∧
    ∃ (K : ℕ) (C : Fin K → List V),
      1 ≤ K ∧ K ≤ N ∧
      (∀ i : Fin K, D.IsDirectedCycle (C i)) ∧
      (∀ i j : Fin K, i ≠ j → List.Disjoint (C i) (C j)) ∧
      (antInfVertices π = ⋃ i : Fin K, {v : V | v ∈ C i}) ∧
      ((antInfArcDigraph π).arcSet = ⋃ i : Fin K, cycleListArcSet (C i))}

theorem antAuxTrapSet_def (D : Digraph V) (N : ℕ) :
    antAuxTrapSet D N =
      {π | π ∈ antAuxGoodTrajSet D N ∧
        ∃ (K : ℕ) (C : Fin K → List V),
          1 ≤ K ∧ K ≤ N ∧
          (∀ i : Fin K, D.IsDirectedCycle (C i)) ∧
          (∀ i j : Fin K, i ≠ j → List.Disjoint (C i) (C j)) ∧
          (antInfVertices π = ⋃ i : Fin K, {v : V | v ∈ C i}) ∧
          ((antInfArcDigraph π).arcSet = ⋃ i : Fin K, cycleListArcSet (C i))} := by rfl

theorem antAuxTrapSet_subset_antAuxGoodTrajSet (D : Digraph V) (N : ℕ) :
    antAuxTrapSet D N ⊆ antAuxGoodTrajSet D N := fun _ h ↦ h.1

end AntEventsAndRN

end Papers.arxiv_2105_00880
