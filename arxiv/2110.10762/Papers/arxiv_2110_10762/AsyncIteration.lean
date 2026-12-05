module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic Magoules, Guillaume
   Gbikpi-Benissan, "Asynchronous parareal time discretization for partial differential
   equations", arXiv:2110.10762 (v1), https://arxiv.org/abs/2110.10762. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Asynchronous Iterations

Formalization of the general multi-argument asynchronous iterative computational model, weighted
maximum norms, nested-box capture mechanics, and the convergence theorems of El Tarazi (1982) and
Bertsekas (1983) from Section 2 of Magoulès and Gbikpi-Benissan (`arXiv:2110.10762v1`).

## Main declarations

- `Papers.arxiv_2110_10762.asyncIter`: general $m$-argument asynchronous iterative sequence
  $x^{k+1}_i = \widetilde{f}_i((x^{\tau^i_{j,r}(k)}_j)_{j,r})$ for $i \in P^{(k)}$ and
  $x^{k+1}_i = x^k_i$ for $i \notin P^{(k)}$.
- `Papers.arxiv_2110_10762.InfiniteUpdates`, `Papers.arxiv_2110_10762.UnboundedDelays`,
  `Papers.arxiv_2110_10762.CausalDelays`: classical fairness, bounded-delay, and causality
  conditions on the update schedule $P$ and delay indices $\tau$.
- `Papers.arxiv_2110_10762.syncIter`, `Papers.arxiv_2110_10762.asyncIter_eq_syncIter`:
  classical synchronous fixed-point iteration and its specialization from `asyncIter`.
- `Papers.arxiv_2110_10762.weightedMaxNorm`,
  `Papers.arxiv_2110_10762.weightedMaxNorm_ones_eq_norm`: weighted maximum norm
  $\|x\|_\infty^w = \max_i \|x_i\|_{(i)} / w_i$ and equivalence with the standard product sup norm
  when $w = \mathbf{1}$.
- `Papers.arxiv_2110_10762.eventually_mem_nestedSet`: box-capture lemma showing that invariant
  shrinking product sets $S^{(l)} = \prod_i S^{(l)}_i$ eventually trap all asynchronous iterates.
- `Papers.arxiv_2110_10762.el_tarazi_convergence`: El Tarazi's (1982) convergence theorem under
  weighted-maximum-norm multi-argument contraction ($\alpha < 1$).
- `Papers.arxiv_2110_10762.bertsekas_convergence`: Bertsekas's (1983) convergence theorem via
  nested Cartesian-product sets converging to a fixed point.

## Source correspondence

- `paper.tex` (Section 2):
  - Eqs. (2), (5): `asyncIter`, `syncIter`, `asyncIter_eq_syncIter`.
  - Eq. (3): `InfiniteUpdates`.
  - Eq. (4): `UnboundedDelays`.
  - Eq. (6): `weightedMaxNorm`, `weightedMaxNorm_ones_eq_norm`.
  - Theorem 1: `el_tarazi_convergence`.
  - Theorem 2: `bertsekas_convergence`.
-/

@[expose] public section

namespace Papers.arxiv_2110_10762

open Filter Topology

section AsynchronousModel

/-- Delayed indices never look into the future: $\tau^i_{j,r}(k) \le k$. -/
def CausalDelays {ι : Type*} {m : ℕ} (τ : ℕ → ι → Fin m → ι → ℕ) : Prop :=
  ∀ (k : ℕ) (i : ι) (r : Fin m) (j : ι), τ k i r j ≤ k

lemma causalDelays_def {ι : Type*} {m : ℕ} (τ : ℕ → ι → Fin m → ι → ℕ) :
    CausalDelays τ ↔ ∀ (k : ℕ) (i : ι) (r : Fin m) (j : ι), τ k i r j ≤ k := Iff.rfl

/-- General $m$-argument asynchronous iterative sequence on a product space
$\prod_{i \in \iota} E_i$: at step $k$, coordinates $i \in P^{(k)}$ are updated via
$\widetilde{f}_i$ at causal delayed iterates $x^{\min(k, \tau^i_{j,r}(k))}_j$, while coordinates
$i \notin P^{(k)}$ retain $x^k_i$. Under `CausalDelays τ`,
$\min(k, \tau^i_{j,r}(k)) = \tau^i_{j,r}(k)$. -/
def asyncIter {ι : Type*} [DecidableEq ι] {m : ℕ} {E : ι → Type*}
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i)
    (P : ℕ → Finset ι) (τ : ℕ → ι → Fin m → ι → ℕ)
    (x₀ : ∀ i : ι, E i) : ℕ → ∀ i : ι, E i
  | 0 => x₀
  | k + 1 => fun i =>
      if i ∈ P k then
        f (fun r j => asyncIter f P τ x₀ (min k (τ k i r j)) j) i
      else
        asyncIter f P τ x₀ k i

@[simp, grind =]
lemma asyncIter_zero {ι : Type*} [DecidableEq ι] {m : ℕ} {E : ι → Type*}
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i)
    (P : ℕ → Finset ι) (τ : ℕ → ι → Fin m → ι → ℕ)
    (x₀ : ∀ i : ι, E i) :
    asyncIter f P τ x₀ 0 = x₀ := by simp [asyncIter]

lemma asyncIter_succ_of_mem {ι : Type*} [DecidableEq ι] {m : ℕ} {E : ι → Type*}
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i)
    (P : ℕ → Finset ι) (τ : ℕ → ι → Fin m → ι → ℕ)
    (x₀ : ∀ i : ι, E i) (hcausal : CausalDelays τ) (k : ℕ) {i : ι} (hi : i ∈ P k) :
    asyncIter f P τ x₀ (k + 1) i =
      f (fun r j => asyncIter f P τ x₀ (τ k i r j) j) i := by
  have hmin : ∀ r j, min k (τ k i r j) = τ k i r j := fun r j => Nat.min_eq_right (hcausal k i r j)
  simp [asyncIter, hi, hmin]

lemma asyncIter_succ_of_notMem {ι : Type*} [DecidableEq ι] {m : ℕ} {E : ι → Type*}
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i)
    (P : ℕ → Finset ι) (τ : ℕ → ι → Fin m → ι → ℕ)
    (x₀ : ∀ i : ι, E i) (k : ℕ) {i : ι} (hi : i ∉ P k) :
    asyncIter f P τ x₀ (k + 1) i = asyncIter f P τ x₀ k i := by
  simp [asyncIter, hi]

/-- Classical synchronous fixed-point iteration $x^{k+1} = \widetilde{f}(x^k, \ldots, x^k)$. -/
def syncIter {ι : Type*} {m : ℕ} {E : ι → Type*}
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i)
    (x₀ : ∀ i : ι, E i) : ℕ → ∀ i : ι, E i
  | 0 => x₀
  | k + 1 => f (fun _ => syncIter f x₀ k)

@[simp, grind =]
lemma syncIter_zero {ι : Type*} {m : ℕ} {E : ι → Type*}
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i) (x₀ : ∀ i : ι, E i) :
    syncIter f x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma syncIter_succ {ι : Type*} {m : ℕ} {E : ι → Type*}
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i) (x₀ : ∀ i : ι, E i) (k : ℕ) :
    syncIter f x₀ (k + 1) = f (fun _ => syncIter f x₀ k) := rfl

/-- Synchronous iteration is the special case of `asyncIter` with $P^{(k)} = \mathrm{univ}$ and
$\tau^i_{j,r}(k) = k$. -/
theorem asyncIter_eq_syncIter {ι : Type*} [DecidableEq ι] [Fintype ι] {m : ℕ} {E : ι → Type*}
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i) (x₀ : ∀ i : ι, E i) (k : ℕ) :
    asyncIter f (fun _ => Finset.univ) (fun step _ _ _ => step) x₀ k = syncIter f x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext i
    simp [asyncIter, syncIter, ih]

/-- Every coordinate $i \in \iota$ is relaxed infinitely often:
$\mathrm{card}\{k \in \mathbb{N} \mid i \in P^{(k)}\} = +\infty$. -/
def InfiniteUpdates {ι : Type*} (P : ℕ → Finset ι) : Prop :=
  ∀ i : ι, {k : ℕ | i ∈ P k}.Infinite

lemma infiniteUpdates_def {ι : Type*} (P : ℕ → Finset ι) :
    InfiniteUpdates P ↔ ∀ i : ι, {k : ℕ | i ∈ P k}.Infinite := Iff.rfl

lemma infiniteUpdates_iff_forall_exists {ι : Type*} (P : ℕ → Finset ι) :
    InfiniteUpdates P ↔ ∀ (i : ι) (N : ℕ), ∃ k ≥ N, i ∈ P k := by
  refine forall_congr' fun i => ?_
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨k, hk, hgt⟩ := h N
    exact ⟨k, le_of_lt hgt, hk⟩
  · intro h N
    obtain ⟨k, hk, hmem⟩ := h (N + 1)
    exact ⟨k, hmem, Nat.lt_of_succ_le hk⟩

/-- Delays to access updated components remain bounded, so $\lim_{k \to +\infty} \tau^i_{j,r}(k) =
+\infty$ for all $i, j \in \iota$ and argument slots $r \in \mathrm{Fin}\,m$. -/
def UnboundedDelays {ι : Type*} {m : ℕ} (τ : ℕ → ι → Fin m → ι → ℕ) : Prop :=
  ∀ (i : ι) (r : Fin m) (j : ι), Tendsto (fun k => τ k i r j) atTop atTop

lemma unboundedDelays_def {ι : Type*} {m : ℕ} (τ : ℕ → ι → Fin m → ι → ℕ) :
    UnboundedDelays τ ↔
      ∀ (i : ι) (r : Fin m) (j : ι), Tendsto (fun k => τ k i r j) atTop atTop := Iff.rfl

lemma infiniteUpdates_univ {ι : Type*} [Fintype ι] :
    InfiniteUpdates (fun _ : ℕ => (Finset.univ : Finset ι)) := by
  rw [infiniteUpdates_iff_forall_exists]
  intro i N
  exact ⟨N, le_rfl, Finset.mem_univ i⟩

lemma unboundedDelays_id {ι : Type*} {m : ℕ} :
    UnboundedDelays (fun (k : ℕ) (_ : ι) (_ : Fin m) (_ : ι) => k) :=
  fun _ _ _ => tendsto_id

lemma causalDelays_id {ι : Type*} {m : ℕ} :
    CausalDelays (fun (k : ℕ) (_ : ι) (_ : Fin m) (_ : ι) => k) :=
  fun _ _ _ _ => le_rfl

/-- Round-robin single-component schedule $P^{(k)} = \{k \bmod p\}$ on $\mathrm{Fin}\,p$ ($p > 0$),
verifying non-vacuity of `InfiniteUpdates` for strictly asynchronous schedules. -/
def roundRobinSchedule (p : ℕ) [NeZero p] (k : ℕ) : Finset (Fin p) :=
  {⟨k % p, Nat.mod_lt k (NeZero.pos p)⟩}

lemma infiniteUpdates_roundRobinSchedule (p : ℕ) [NeZero p] :
    InfiniteUpdates (roundRobinSchedule p) := by
  rw [infiniteUpdates_iff_forall_exists]
  intro i N
  refine ⟨N * p + i.val, ?_, ?_⟩
  · have hp : 1 ≤ p := NeZero.pos p
    nlinarith [i.isLt]
  · simp only [roundRobinSchedule, Finset.mem_singleton]
    ext
    simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

/-- Bounded-lag delay function $\tau(k, i, r, j) = k - d$ (truncated at $0$) for a fixed delay
bound $d \in \mathbb{N}$, verifying non-vacuity of `UnboundedDelays` and `CausalDelays`. -/
def boundedLagDelay {ι : Type*} {m : ℕ} (d : ℕ) (k : ℕ) (_ : ι) (_ : Fin m) (_ : ι) : ℕ :=
  k - d

lemma causalDelays_boundedLagDelay {ι : Type*} {m : ℕ} (d : ℕ) :
    CausalDelays (boundedLagDelay (ι := ι) (m := m) d) :=
  fun k _ _ _ => Nat.sub_le k d

lemma unboundedDelays_boundedLagDelay {ι : Type*} {m : ℕ} (d : ℕ) :
    UnboundedDelays (boundedLagDelay (ι := ι) (m := m) d) := by
  intro _ _ _
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b + d, fun k hk => ?_⟩
  simp only [boundedLagDelay]
  omega

end AsynchronousModel

section NestedSets

/-- Cartesian product of coordinate sets $S_i \subseteq E_i$ across $i \in \iota$. -/
def coordProdSet {ι : Type*} {E : ι → Type*} (S : ∀ i : ι, Set (E i)) : Set (∀ i : ι, E i) :=
  {x | ∀ i, x i ∈ S i}

@[simp, grind =]
lemma mem_coordProdSet {ι : Type*} {E : ι → Type*} (S : ∀ i : ι, Set (E i))
    (x : ∀ i : ι, E i) :
    x ∈ coordProdSet S ↔ ∀ i, x i ∈ S i := Iff.rfl

/-- Box-capture lemma: if $S^{(l)} = \prod_i S^{(l)}_i$ satisfies $x^0 \in S^{(0)}$,
$S^{(l+1)} \subseteq S^{(l)}$, and $\widetilde{f}((S^{(l)})^m) \subseteq S^{(l+1)}$, then under
`InfiniteUpdates`, `UnboundedDelays`, and `CausalDelays`, for every $l \in \mathbb{N}$ there exists
$K \in \mathbb{N}$ such that $x^k \in S^{(l)}$ for all $k \ge K$. -/
theorem eventually_mem_nestedSet {ι : Type*} [DecidableEq ι] [Finite ι] {m : ℕ} {E : ι → Type*}
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i)
    (P : ℕ → Finset ι) (τ : ℕ → ι → Fin m → ι → ℕ)
    (x₀ : ∀ i : ι, E i) (S : ℕ → ∀ i : ι, Set (E i))
    (hx₀ : x₀ ∈ coordProdSet (S 0))
    (hanti : ∀ l, coordProdSet (S (l + 1)) ⊆ coordProdSet (S l))
    (hstep : ∀ l (X : Fin m → ∀ i, E i),
      (∀ r, X r ∈ coordProdSet (S l)) → f X ∈ coordProdSet (S (l + 1)))
    (hP : InfiniteUpdates P) (hτ : UnboundedDelays τ) (hcausal : CausalDelays τ) :
    ∀ l : ℕ, ∃ K : ℕ, ∀ k ≥ K, asyncIter f P τ x₀ k ∈ coordProdSet (S l) := by
  cases nonempty_fintype ι
  have hzero : ∀ k, asyncIter f P τ x₀ k ∈ coordProdSet (S 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simpa using hx₀
      | succ k =>
        intro i
        by_cases hi : i ∈ P k
        · rw [asyncIter_succ_of_mem _ _ _ _ hcausal _ hi]
          have hmem1 : f (fun r j => asyncIter f P τ x₀ (τ k i r j) j) ∈
              coordProdSet (S 1) := by
            refine hstep 0 (fun r j => asyncIter f P τ x₀ (τ k i r j) j) fun r j => ?_
            exact ih (τ k i r j) (Nat.lt_succ_of_le (hcausal k i r j)) j
          exact hanti 0 hmem1 i
        · rw [asyncIter_succ_of_notMem _ _ _ _ _ hi]
          exact ih k (Nat.lt_succ_self k) i
  intro l
  induction l with
  | zero => exact ⟨0, fun k _ => hzero k⟩
  | succ l ih =>
    obtain ⟨Kl, hKl⟩ := ih
    have hdelay : ∀ (i : ι) (r : Fin m) (j : ι), ∃ M : ℕ, ∀ k ≥ M, Kl ≤ τ k i r j := fun i r j =>
      (tendsto_atTop.mp (hτ i r j) Kl).exists_forall_of_atTop
    choose M hM using hdelay
    let K' : ℕ := max Kl (Finset.univ.sup fun p : ι × Fin m × ι => M p.1 p.2.1 p.2.2)
    have hK' : ∀ k ≥ K', ∀ (i : ι) (r : Fin m) (j : ι), Kl ≤ τ k i r j := by
      intro k hk i r j
      refine hM i r j k (le_trans ?_ hk)
      refine le_trans ?_ (le_max_right Kl _)
      exact Finset.le_sup (f := fun p : ι × Fin m × ι => M p.1 p.2.1 p.2.2)
        (Finset.mem_univ (i, r, j))
    have hpersist : ∀ {k₀ : ℕ} {i : ι}, K' ≤ k₀ →
        asyncIter f P τ x₀ k₀ i ∈ S (l + 1) i →
        ∀ k ≥ k₀, asyncIter f P τ x₀ k i ∈ S (l + 1) i := by
      intro k₀ i hk₀ hinit k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simpa using hinit
      | succ d ihd =>
        rw [← Nat.add_assoc]
        have hk₀d : K' ≤ k₀ + d := le_trans hk₀ (Nat.le_add_right k₀ d)
        by_cases hi : i ∈ P (k₀ + d)
        · rw [asyncIter_succ_of_mem _ _ _ _ hcausal _ hi]
          exact hstep l (fun r j => asyncIter f P τ x₀ (τ (k₀ + d) i r j) j)
            (fun r j => hKl _ (hK' (k₀ + d) hk₀d i r j) j) i
        · rw [asyncIter_succ_of_notMem _ _ _ _ _ hi]
          exact ihd (by omega)
    rw [infiniteUpdates_iff_forall_exists] at hP
    have hex : ∀ i : ι, ∃ ki ≥ K', i ∈ P ki := fun i => hP i K'
    choose kIdx hkIdx_ge hkIdx_mem using hex
    refine ⟨Finset.univ.sup (fun i => kIdx i + 1), fun k hk i => ?_⟩
    have hki : kIdx i + 1 ≤ k :=
      le_trans (Finset.le_sup (f := fun j => kIdx j + 1) (Finset.mem_univ i)) hk
    have hstep_i : asyncIter f P τ x₀ (kIdx i + 1) i ∈ S (l + 1) i := by
      rw [asyncIter_succ_of_mem _ _ _ _ hcausal _ (hkIdx_mem i)]
      exact hstep l (fun r j => asyncIter f P τ x₀ (τ (kIdx i) i r j) j)
        (fun r j => hKl _ (hK' (kIdx i) (hkIdx_ge i) i r j) j) i
    exact hpersist (le_trans (hkIdx_ge i) (Nat.le_succ (kIdx i))) hstep_i k hki

/-- Bertsekas's (1983) convergence theorem (Theorem 2): if a sequence of nested product
sets $S^{(l)} = \prod_i S^{(l)}_i$ contains $x^0$, is mapped from $(S^{(l)})^m$ into $S^{(l+1)}$
by $\widetilde{f}$, and shrinks into every neighborhood of $x^*$, then the asynchronous iteration
converges to $x^*$. -/
theorem bertsekas_convergence {ι : Type*} [DecidableEq ι] [Finite ι] {m : ℕ} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)]
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i)
    (P : ℕ → Finset ι) (τ : ℕ → ι → Fin m → ι → ℕ)
    (x₀ xStar : ∀ i : ι, E i) (S : ℕ → ∀ i : ι, Set (E i))
    (hx₀ : x₀ ∈ coordProdSet (S 0))
    (hanti : ∀ l, coordProdSet (S (l + 1)) ⊆ coordProdSet (S l))
    (hstep : ∀ l (X : Fin m → ∀ i, E i),
      (∀ r, X r ∈ coordProdSet (S l)) → f X ∈ coordProdSet (S (l + 1)))
    (hlim : ∀ U ∈ 𝓝 xStar, ∃ L : ℕ, ∀ l ≥ L, coordProdSet (S l) ⊆ U)
    (hP : InfiniteUpdates P) (hτ : UnboundedDelays τ) (hcausal : CausalDelays τ) :
    Tendsto (asyncIter f P τ x₀) atTop (𝓝 xStar) := by
  rw [tendsto_atTop']
  intro U hU
  obtain ⟨L, hL⟩ := hlim U hU
  obtain ⟨K, hK⟩ := eventually_mem_nestedSet f P τ x₀ S hx₀ hanti hstep hP hτ hcausal L
  exact ⟨K, fun k hk => hL L le_rfl (hK k hk)⟩

end NestedSets

section WeightedMaxNorm

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Weighted maximum norm $\|x\|_\infty^w = \max_{i \in \iota} \frac{\|x_i\|_{(i)}}{w_i}$
(Eq. (6)). -/
noncomputable def weightedMaxNorm (w : ι → ℝ) (x : ∀ i : ι, E i) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i‖ / w i)

lemma weightedMaxNorm_def (w : ι → ℝ) (x : ∀ i : ι, E i) :
    weightedMaxNorm w x = Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i‖ / w i) := rfl

lemma div_norm_le_weightedMaxNorm (w : ι → ℝ) (x : ∀ i : ι, E i) (i : ι) :
    ‖x i‖ / w i ≤ weightedMaxNorm w x :=
  Finset.le_sup' (fun j => ‖x j‖ / w j) (Finset.mem_univ i)

lemma weightedMaxNorm_le_iff (w : ι → ℝ) (x : ∀ i : ι, E i) (C : ℝ) :
    weightedMaxNorm w x ≤ C ↔ ∀ i : ι, ‖x i‖ / w i ≤ C := by
  simp [weightedMaxNorm]

lemma weightedMaxNorm_nonneg {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x : ∀ i : ι, E i) :
    0 ≤ weightedMaxNorm w x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_trans (div_nonneg (norm_nonneg _) (le_of_lt (hw i₀)))
    (div_norm_le_weightedMaxNorm w x i₀)

@[simp, grind =]
lemma weightedMaxNorm_zero (w : ι → ℝ) :
    weightedMaxNorm w (0 : ∀ i : ι, E i) = 0 := by
  apply le_antisymm
  · rw [weightedMaxNorm_le_iff]
    intro i
    simp
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 : (0 : ℝ) = ‖(0 : ∀ i : ι, E i) i₀‖ / w i₀ := by simp
    rw [h0]
    exact div_norm_le_weightedMaxNorm w 0 i₀

lemma weightedMaxNorm_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x : ∀ i : ι, E i) :
    weightedMaxNorm w x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hle : ‖x i‖ / w i ≤ 0 := h ▸ div_norm_le_weightedMaxNorm w x i
    have hnonneg : 0 ≤ ‖x i‖ / w i := div_nonneg (norm_nonneg _) (le_of_lt (hw i))
    have hdiv0 : ‖x i‖ / w i = 0 := le_antisymm hle hnonneg
    rw [div_eq_zero_iff, norm_eq_zero] at hdiv0
    exact hdiv0.resolve_right (ne_of_gt (hw i))
  · rintro rfl
    exact weightedMaxNorm_zero w

lemma weightedMaxNorm_add_le {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x y : ∀ i : ι, E i) :
    weightedMaxNorm w (x + y) ≤ weightedMaxNorm w x + weightedMaxNorm w y := by
  rw [weightedMaxNorm_le_iff]
  intro i
  calc
    ‖(x + y) i‖ / w i ≤ (‖x i‖ + ‖y i‖) / w i :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (le_of_lt (hw i))
    _ = ‖x i‖ / w i + ‖y i‖ / w i := add_div _ _ _
    _ ≤ weightedMaxNorm w x + weightedMaxNorm w y :=
      add_le_add (div_norm_le_weightedMaxNorm w x i) (div_norm_le_weightedMaxNorm w y i)

lemma weightedMaxNorm_smul [∀ i, NormedSpace ℝ (E i)] (w : ι → ℝ)
    (c : ℝ) (x : ∀ i : ι, E i) :
    weightedMaxNorm w (c • x) = |c| * weightedMaxNorm w x := by
  apply le_antisymm
  · rw [weightedMaxNorm_le_iff]
    intro i
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_norm_le_weightedMaxNorm w x i) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have habs : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' habs, weightedMaxNorm_le_iff]
      intro i
      have hi := div_norm_le_weightedMaxNorm w (c • x) i
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_div_assoc] at hi
      exact (le_div_iff₀' habs).mpr hi

/-- For unit weights $w \equiv 1$, the weighted maximum norm coincides with the standard product
supremum norm on $\prod_{i \in \iota} E_i$. -/
lemma weightedMaxNorm_ones_eq_norm (x : ∀ i : ι, E i) :
    weightedMaxNorm (fun _ => (1 : ℝ)) x = ‖x‖ := by
  apply le_antisymm
  · rw [weightedMaxNorm_le_iff]
    intro i
    simpa using norm_le_pi_norm x i
  · rw [pi_norm_le_iff_of_nonneg (weightedMaxNorm_nonneg (fun _ => zero_lt_one) x)]
    intro i
    simpa using div_norm_le_weightedMaxNorm (fun _ => (1 : ℝ)) x i

lemma norm_le_weightedMaxNorm_mul_sup {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x : ∀ i : ι, E i) :
    ‖x‖ ≤ weightedMaxNorm w x * Finset.univ.sup' Finset.univ_nonempty w := by
  have hW : 0 ≤ Finset.univ.sup' Finset.univ_nonempty w := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_trans (le_of_lt (hw i₀)) (Finset.le_sup' w (Finset.mem_univ i₀))
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (weightedMaxNorm_nonneg hw x) hW)]
  intro i
  have h1 : ‖x i‖ ≤ weightedMaxNorm w x * w i :=
    (div_le_iff₀ (hw i)).mp (div_norm_le_weightedMaxNorm w x i)
  exact le_trans h1 (mul_le_mul_of_nonneg_left
    (Finset.le_sup' w (Finset.mem_univ i)) (weightedMaxNorm_nonneg hw x))

lemma weightedMaxNorm_le_norm_div_inf {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x : ∀ i : ι, E i) :
    weightedMaxNorm w x ≤ ‖x‖ / Finset.univ.inf' Finset.univ_nonempty w := by
  rw [weightedMaxNorm_le_iff]
  intro i
  have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty w := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hw j
  exact div_le_div₀ (norm_nonneg _) (norm_le_pi_norm x i) hinf
    (Finset.inf'_le w (Finset.mem_univ i))

/-- El Tarazi's (1982) convergence theorem (Theorem 1): if $\widetilde{f} : E^m \to E$
is a contraction with respect to a weighted maximum norm $\|\cdot\|_\infty^w$ on a finite product of
Banach spaces, then $\widetilde{f}$ has a unique fixed point $x^*$ and every asynchronous iteration
satisfying `InfiniteUpdates`, `UnboundedDelays`, and `CausalDelays` converges to $x^*$. -/
theorem el_tarazi_convergence [DecidableEq ι] [∀ i, CompleteSpace (E i)]
    {m : ℕ} [NeZero m]
    (f : (Fin m → ∀ i : ι, E i) → ∀ i : ι, E i)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcontr : ∀ X Y : Fin m → ∀ i : ι, E i,
      weightedMaxNorm w (f X - f Y) ≤
        α * Finset.univ.sup' Finset.univ_nonempty (fun r => weightedMaxNorm w (X r - Y r))) :
    (∃! xStar : ∀ i : ι, E i, f (fun _ => xStar) = xStar) ∧
      ∀ (P : ℕ → Finset ι) (τ : ℕ → ι → Fin m → ι → ℕ) (x₀ xStar : ∀ i : ι, E i),
        f (fun _ => xStar) = xStar →
        InfiniteUpdates P → UnboundedDelays τ → CausalDelays τ →
        Tendsto (asyncIter f P τ x₀) atTop (𝓝 xStar) := by
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  have hdiag_contr : ∀ x y : ∀ i : ι, E i,
      weightedMaxNorm w (f (fun _ => x) - f (fun _ => y)) ≤ α * weightedMaxNorm w (x - y) := by
    intro x y
    have hsup : Finset.univ.sup' hm_ne (fun _ : Fin m => weightedMaxNorm w (x - y)) =
        weightedMaxNorm w (x - y) := by
      apply le_antisymm
      · simp
      · obtain ⟨r₀⟩ := (inferInstance : Nonempty (Fin m))
        exact Finset.le_sup' (fun _ : Fin m => weightedMaxNorm w (x - y)) (Finset.mem_univ r₀)
    simpa [hsup] using hcontr (fun _ => x) (fun _ => y)
  have hW_pos : 0 < Finset.univ.sup' Finset.univ_nonempty w := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hw i₀) (Finset.le_sup' w (Finset.mem_univ i₀))
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty w :=
    (Finset.lt_inf'_iff _).mpr fun i _ => hw i
  have hex_uniq : ∃! xStar : ∀ i : ι, E i, f (fun _ => xStar) = xStar := by
    let g : (∀ i : ι, E i) → (∀ i : ι, E i) := fun x => f (fun _ => x)
    have hg_iter : ∀ (x : ∀ i : ι, E i) (n : ℕ),
        weightedMaxNorm w (g^[n + 1] x - g^[n] x) ≤ α ^ n * weightedMaxNorm w (g x - x) := by
      intro x n
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          weightedMaxNorm w (g^[n + 2] x - g^[n + 1] x)
              = weightedMaxNorm w (g (g^[n + 1] x) - g (g^[n] x)) := by
                rw [Function.iterate_succ_apply' g (n + 1) x, Function.iterate_succ_apply' g n x]
          _ ≤ α * weightedMaxNorm w (g^[n + 1] x - g^[n] x) := hdiag_contr _ _
          _ ≤ α * (α ^ n * weightedMaxNorm w (g x - x)) :=
              mul_le_mul_of_nonneg_left ih hα0
          _ = α ^ (n + 1) * weightedMaxNorm w (g x - x) := by ring
    let xInit : ∀ i : ι, E i := 0
    have hcauchy : CauchySeq (fun n => g^[n] xInit) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      let C := weightedMaxNorm w (g xInit - xInit) * Finset.univ.sup' Finset.univ_nonempty w /
        (1 - α)
      have hgeom : Tendsto (fun N : ℕ => C * α ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).const_mul C
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hgeom).2 ε hε)
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hpart : ∀ d : ℕ, weightedMaxNorm w (g^[N + d] xInit - g^[N] xInit) ≤
          α ^ N * (1 - α ^ d) * weightedMaxNorm w (g xInit - xInit) / (1 - α) := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd =>
          have htri : g^[N + (d + 1)] xInit - g^[N] xInit =
              (g^[N + d + 1] xInit - g^[N + d] xInit) + (g^[N + d] xInit - g^[N] xInit) := by
            abel_nf
          rw [htri]
          have h1 : weightedMaxNorm w (g^[N + d + 1] xInit - g^[N + d] xInit) +
              weightedMaxNorm w (g^[N + d] xInit - g^[N] xInit) ≤
              α ^ (N + d) * weightedMaxNorm w (g xInit - xInit) +
                α ^ N * (1 - α ^ d) * weightedMaxNorm w (g xInit - xInit) / (1 - α) :=
            add_le_add (hg_iter xInit (N + d)) ihd
          have hident : α ^ (N + d) * (1 - α) + α ^ N * (1 - α ^ d) =
              α ^ N * (1 - α ^ (d + 1)) := by
            rw [pow_add, pow_succ]
            ring
          calc
            weightedMaxNorm w ((g^[N + d + 1] xInit - g^[N + d] xInit) +
                (g^[N + d] xInit - g^[N] xInit))
                ≤ weightedMaxNorm w (g^[N + d + 1] xInit - g^[N + d] xInit) +
                    weightedMaxNorm w (g^[N + d] xInit - g^[N] xInit) :=
                  weightedMaxNorm_add_le hw _ _
            _ ≤ α ^ (N + d) * weightedMaxNorm w (g xInit - xInit) +
                  α ^ N * (1 - α ^ d) * weightedMaxNorm w (g xInit - xInit) / (1 - α) := h1
            _ = (α ^ (N + d) * (1 - α) + α ^ N * (1 - α ^ d)) *
                  weightedMaxNorm w (g xInit - xInit) / (1 - α) := by
                field_simp [show (1 - α) ≠ 0 by linarith]
            _ = α ^ N * (1 - α ^ (d + 1)) * weightedMaxNorm w (g xInit - xInit) / (1 - α) := by
                rw [hident]
      have hsum : weightedMaxNorm w (g^[N + d] xInit - g^[N] xInit) ≤
          α ^ N * weightedMaxNorm w (g xInit - xInit) / (1 - α) := by
        refine le_trans (hpart d) ?_
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have hd_nonneg : 0 ≤ α ^ d := pow_nonneg hα0 d
        refine mul_le_mul_of_nonneg_right ?_ (weightedMaxNorm_nonneg hw _)
        exact mul_le_of_le_one_right (pow_nonneg hα0 N) (by linarith)
      rw [dist_eq_norm]
      calc
        ‖g^[N + d] xInit - g^[N] xInit‖
            ≤ weightedMaxNorm w (g^[N + d] xInit - g^[N] xInit) *
                Finset.univ.sup' Finset.univ_nonempty w :=
              norm_le_weightedMaxNorm_mul_sup hw _
        _ ≤ (α ^ N * weightedMaxNorm w (g xInit - xInit) / (1 - α)) *
              Finset.univ.sup' Finset.univ_nonempty w :=
              mul_le_mul_of_nonneg_right hsum (le_of_lt hW_pos)
        _ = C * α ^ N := by simp [C]; ring
        _ < ε := hN N le_rfl
    obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hg_cont : Continuous g := by
      rw [Metric.continuous_iff]
      intro x ε hε
      let K := Finset.univ.sup' Finset.univ_nonempty w / Finset.univ.inf' Finset.univ_nonempty w
      have hK_pos : 0 < K := div_pos hW_pos hinf_pos
      refine ⟨ε / (K + 1), div_pos hε (by linarith), fun y hy => ?_⟩
      rw [dist_eq_norm] at hy ⊢
      calc
        ‖g y - g x‖ ≤ weightedMaxNorm w (g y - g x) * Finset.univ.sup' Finset.univ_nonempty w :=
          norm_le_weightedMaxNorm_mul_sup hw _
        _ ≤ (α * weightedMaxNorm w (y - x)) * Finset.univ.sup' Finset.univ_nonempty w :=
          mul_le_mul_of_nonneg_right (hdiag_contr y x) (le_of_lt hW_pos)
        _ ≤ (1 * (‖y - x‖ / Finset.univ.inf' Finset.univ_nonempty w)) *
              Finset.univ.sup' Finset.univ_nonempty w := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hW_pos)
          exact mul_le_mul (le_of_lt hα1) (weightedMaxNorm_le_norm_div_inf hw _)
            (weightedMaxNorm_nonneg hw _) zero_le_one
        _ = K * ‖y - x‖ := by simp [K]; ring
        _ < K * (ε / (K + 1)) := mul_lt_mul_of_pos_left hy hK_pos
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
    have hfix : g xStar = xStar := by
      have h1 : Tendsto (fun n => g (g^[n] xInit)) atTop (𝓝 (g xStar)) :=
        hg_cont.continuousAt.tendsto.comp hxStar
      have h2 : Tendsto (fun n => g (g^[n] xInit)) atTop (𝓝 xStar) := by
        have hshift : (fun n => g (g^[n] xInit)) = (fun n => g^[n + 1] xInit) := by
          funext n
          exact (Function.iterate_succ_apply' g n xInit).symm
        rw [hshift]
        exact hxStar.comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique h1 h2
    refine ⟨xStar, hfix, fun y hy => ?_⟩
    have hdiff : weightedMaxNorm w (y - xStar) ≤ α * weightedMaxNorm w (y - xStar) := by
      calc
        weightedMaxNorm w (y - xStar) = weightedMaxNorm w (g y - g xStar) := by
          simp [g, hy, hfix]
        _ ≤ α * weightedMaxNorm w (y - xStar) := hdiag_contr y xStar
    have hzero_norm : weightedMaxNorm w (y - xStar) = 0 := by
      have hnn := weightedMaxNorm_nonneg hw (y - xStar)
      nlinarith
    exact sub_eq_zero.mp ((weightedMaxNorm_eq_zero_iff hw _).mp hzero_norm)
  refine ⟨hex_uniq, fun P τ x₀ xStar hfix hP hτ hcausal => ?_⟩
  let D₀ := weightedMaxNorm w (x₀ - xStar)
  let S : ℕ → ∀ i : ι, Set (E i) := fun l i =>
    {xi | ‖xi - xStar i‖ / w i ≤ α ^ l * D₀}
  refine bertsekas_convergence f P τ x₀ xStar S ?_ ?_ ?_ ?_ hP hτ hcausal
  · intro i
    simpa [S, D₀] using div_norm_le_weightedMaxNorm w (x₀ - xStar) i
  · intro l x hx i
    have hpow : α ^ (l + 1) ≤ α ^ l :=
      mul_le_of_le_one_right (pow_nonneg hα0 l) (le_of_lt hα1)
    exact le_trans (hx i) (mul_le_mul_of_nonneg_right hpow (weightedMaxNorm_nonneg hw _))
  · intro l X hX i
    have hX_norm : ∀ r : Fin m,
        weightedMaxNorm w (fun j => X r j - xStar j) ≤ α ^ l * D₀ := by
      intro r
      rw [weightedMaxNorm_le_iff]
      intro j
      exact hX r j
    have hsup_le : Finset.univ.sup' hm_ne
        (fun r => weightedMaxNorm w (fun j => X r j - xStar j)) ≤ α ^ l * D₀ := by
      rw [Finset.sup'_le_iff]
      intro r _
      exact hX_norm r
    calc
      ‖f X i - xStar i‖ / w i = ‖(f X - f (fun _ => xStar)) i‖ / w i := by simp [hfix]
      _ ≤ weightedMaxNorm w (f X - f (fun _ => xStar)) :=
          div_norm_le_weightedMaxNorm w _ i
      _ ≤ α * Finset.univ.sup' hm_ne
            (fun r => weightedMaxNorm w (fun j => X r j - xStar j)) :=
          hcontr X (fun _ => xStar)
      _ ≤ α * (α ^ l * D₀) := mul_le_mul_of_nonneg_left hsup_le hα0
      _ = α ^ (l + 1) * D₀ := by ring
  · intro U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU
    let C := D₀ * Finset.univ.sup' Finset.univ_nonempty w
    have hgeom : Tendsto (fun l : ℕ => C * α ^ l) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).const_mul C
    obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_order.mp hgeom).2 ε hε)
    refine ⟨L, fun l hl x hx => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hxw : weightedMaxNorm w (x - xStar) ≤ α ^ l * D₀ :=
      (weightedMaxNorm_le_iff w (x - xStar) _).mpr hx
    have hpow_le : α ^ l ≤ α ^ L := pow_le_pow_of_le_one hα0 (le_of_lt hα1) hl
    calc
      ‖x - xStar‖ ≤ weightedMaxNorm w (x - xStar) * Finset.univ.sup' Finset.univ_nonempty w :=
        norm_le_weightedMaxNorm_mul_sup hw _
      _ ≤ (α ^ l * D₀) * Finset.univ.sup' Finset.univ_nonempty w :=
        mul_le_mul_of_nonneg_right hxw (le_of_lt hW_pos)
      _ ≤ (α ^ L * D₀) * Finset.univ.sup' Finset.univ_nonempty w := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hW_pos)
        exact mul_le_mul_of_nonneg_right hpow_le (weightedMaxNorm_nonneg hw _)
      _ = C * α ^ L := by simp [C]; ring
      _ < ε := hL L le_rfl

end WeightedMaxNorm

end Papers.arxiv_2110_10762
