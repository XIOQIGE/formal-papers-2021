module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silun Zhang, Thomas Ohlson Timoudas,
and Munther Dahleh, "Network Consensus with Privacy: A Secret Sharing Method",
arXiv:2103.03432 (v1), https://arxiv.org/abs/2103.03432.
Original paper copyright (c) 2021 Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03432.SyncUpdate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Steady-State Derivation, High-Dimensional Extension, Conventional Consensus, and Benchmark

Formalizes the steady-state invariant-moment derivation under distinct privacy degrees, an
explicit non-average consensus witness, the coordinate-wise $\mathbb{R}^d$ state extension, the
conventional undirected neighbor-Laplacian consensus baseline, a $C_6$ counterexample to the literal
all-vertex-sum formula in Footnote 5, and the six-node benchmark network topology from Silun Zhang,
Thomas Ohlson Timoudas, and Munther Dahleh, *"Network Consensus with Privacy: A Secret Sharing
Method"* (`arXiv:2103.03432v1`), under standard Lean axioms.

## Source correspondence

* Appendix B (`\label{sec:appendix_intuition}`, lines 1476–1514 of
  `privacy.tex`), Assumption 1
  (`\label{ass:converge_to_consensus}`), Remark 6 (`\label{rmk:r_inf_different_degree}`), and
  eqs. (37)–(38) (`\label{eq:r_inf_relation}`, `\label{eq:hat_r_inf_relation}`):
  `vandermonde_moment_syncEncoded_invariant`, `transpose_vandermondeRect_sum_syncEncoded_invariant`,
  `vandermonde_moment_limit_eq_initial`, `IsConsensusPoint`,
  `consensus_fixed_iff_forall_projEncodedMatrix_fixed`,
  `exists_vandermondeRect_mulVec_of_projEncodedMatrix_fixed`,
  `eq_steadyState_of_consensus_fixed_and_moment`, `diffDegree_witness_consensus_eq_three`.
* Remark 7 (`\label{rem:high_dim}`, lines 539 and 1356–1358): `syncStateVec`, `syncEncodedVec`,
  `reconstructState_syncEncodedVec`, `tendsto_syncStateVec_iff`.
* Section VI.A Footnote 5 (eq. (36) `\label{eq:converntional_consensus_alg}`, lines 1388–1406)
  and Section VI.A–B Figure 1 (`\label{sec:simu}`, `\label{Fig:graph}`, `fig_graph.png`,
  lines 1363–1430): `conventionalConsensusStep`, `conventionalConsensusRun`,
  `tendsto_conventionalConsensusRun`, `literalAllVertexConsensusStep`,
  `literalAllVertexConsensusRun_cycleGraph_six_diverges`, `fig1Graph`, `fig1Keys`,
  `fig1DiffPrivacyDegree`.

## Formalization notes

In `arXiv:2103.03432v1`, Section VI.A Footnote 5 (`privacy.tex`, lines 1388–1392, eq. (36)
`\label{eq:converntional_consensus_alg}`) writes the conventional undirected consensus baseline as
$x_i(t + 1) = x_i(t) + \overline{\gamma} \sum_{j \in \mathcal{V}} (x_j(t) - x_i(t))$ with step size
$\overline{\gamma} \in (0, 1 / d_{\max})$, summing over all vertices $\mathcal{V}$ rather than
the neighborhood $\mathcal{N}_i$ (cf. Olfati-Saber et al. [36] and Figure 2(b)). Summing literally
over all $j \in \mathcal{V}$ turns the update into $I_N - \overline{\gamma} L_{K_N}$ and
diverges whenever $\overline{\gamma} \in (2 / N, 1 / d_{\max})$:
`literalAllVertexConsensusRun_cycleGraph_six_diverges` proves this on the connected 6-cycle
$G = C_6$ (`SimpleGraph.cycleGraph 6`, $d_{\max} = 2$) with $\overline{\gamma} = 2 / 5 \in
(0, 1 / 2)$ and $x_0(i) = (-1)^i$, where trajectories satisfy $x_i(t) = (-7/5)^t (-1)^i$ and
diverge rather than converging to the average $0$. `conventionalConsensusStep` formalizes the
intended neighbor-sum update $\sum_{j \in \mathcal{N}_i} (x_j(t) - x_i(t))$, which converges
under $\overline{\gamma} \in (0, 1 / d_{\max})$ (`tendsto_conventionalConsensusRun`).
-/

public section

namespace Papers.arxiv_2103_03432

open Finset Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Steady-State Moment Conservation, Consensus Points, and Unique Limit Derivation -/

section SteadyStateDerivation
variable {N M : ℕ}

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma transpose_vandermondeRect_sum_apply (s : Fin M → ℝ) (pBar : ℕ)
    (f : Fin N → Fin M → ℝ) (ℓ : Fin (pBar + 1)) :
    ((vandermondeRect s pBar)ᵀ.mulVec (fun k ↦ ∑ i : Fin N, f i k)) ℓ =
      ∑ i : Fin N, dotProduct (vandermondeCol s ℓ.1) (f i) := by
  simp only [mulVec, dotProduct, transpose_apply, vandermondeRect_apply, vandermondeCol_apply,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- Channel-wise sum conservation across agents for `intermediateEncodedStep`. -/
theorem sum_intermediateEncodedStep (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (γ : ℝ)
    (c : G.EdgeLabeling (Fin M)) (r : Fin N → Fin M → ℝ) (k : Fin M) :
    (∑ i : Fin N, intermediateEncodedStep G γ c r i k) = ∑ i : Fin N, r i k := by
  simp_rw [intermediateEncodedStep_eq_channelLapMatrix]
  calc
    (∑ i : Fin N, ((1 - γ • channelLapMatrix G c k) *ᵥ fun j ↦ r j k) i) =
        dotProduct ((1 : Fin N → ℝ) ᵥ* (1 - γ • channelLapMatrix G c k)) (fun j ↦ r j k) := by
      rw [← dotProduct_mulVec]; simp [dotProduct]
    _ = ∑ i : Fin N, r i k := by
      rw [one_vecMul_one_sub_smul_channelLapMatrix]; simp [dotProduct]

/-- Conservation of low-degree Vandermonde moments along `syncEncoded` for all `m ≤ pBar`. -/
theorem vandermonde_moment_syncEncoded_invariant (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ) {p : Fin N → ℕ}
    (hp : ∀ i : Fin N, p i + 1 ≤ M) {pBar : ℕ} (hp_le : ∀ i : Fin N, pBar ≤ p i)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    {m : ℕ} (hm : m ≤ pBar) (t : ℕ) :
    (∑ i : Fin N, dotProduct (vandermondeCol s m) (syncEncoded G s γ p x₀ a₀ c t i)) =
      ∑ i : Fin N, dotProduct (vandermondeCol s m) (syncEncoded G s γ p x₀ a₀ c 0 i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let r := syncEncoded G s γ p x₀ a₀ c t
    have hproj : ∀ i : Fin N,
        dotProduct (vandermondeCol s m) (syncEncoded G s γ p x₀ a₀ c (t + 1) i) =
          dotProduct (vandermondeCol s m) (intermediateEncodedStep G γ (c t) r i) := fun i ↦ by
      rw [syncEncoded_succ, dotProduct_mulVec, ← mulVec_transpose, transpose_projEncodedMatrix,
        projEncodedMatrix_mulVec_vandermondeCol hs (hp i) (hm.trans (hp_le i))]
    simp_rw [hproj, dotProduct]
    rw [Finset.sum_comm]
    have hpull : (∑ k : Fin M, ∑ i : Fin N,
          vandermondeCol s m k * intermediateEncodedStep G γ (c t) r i k) =
        ∑ k : Fin M, vandermondeCol s m k * ∑ i : Fin N, r i k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, sum_intermediateEncodedStep]
    have hpush : (∑ k : Fin M, vandermondeCol s m k * ∑ i : Fin N, r i k) =
        ∑ i : Fin N, dotProduct (vandermondeCol s m) (r i) := by
      simp_rw [Finset.mul_sum, dotProduct]; exact Finset.sum_comm
    rw [hpull, hpush, ih]; rfl

/-- Matrix-vector form of low-degree Vandermonde moment conservation:
$\widetilde{\Phi}^T \sum_{i=1}^N r_i(t) = \widetilde{\Phi}^T \sum_{i=1}^N r_i(0)$. -/
theorem transpose_vandermondeRect_sum_syncEncoded_invariant (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {pBar : ℕ}
    (hp_le : ∀ i : Fin N, pBar ≤ p i) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    (vandermondeRect s pBar)ᵀ.mulVec (fun k ↦ ∑ i : Fin N, syncEncoded G s γ p x₀ a₀ c t i k) =
      (vandermondeRect s pBar)ᵀ.mulVec
        (fun k ↦ ∑ i : Fin N, syncEncoded G s γ p x₀ a₀ c 0 i k) := by
  ext ℓ
  rw [transpose_vandermondeRect_sum_apply, transpose_vandermondeRect_sum_apply]
  exact vandermonde_moment_syncEncoded_invariant G hs γ hp hp_le x₀ a₀ c
    (Nat.le_of_lt_succ ℓ.2) t

/-- Limit moment identity: if `syncEncoded` converges coordinate-wise to `rInf`, then every
Vandermonde moment of degree `m ≤ pBar` of `rInf` equals the initial moment at `t = 0`. -/
theorem vandermonde_moment_limit_eq_initial (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ) {p : Fin N → ℕ}
    (hp : ∀ i : Fin N, p i + 1 ≤ M) {pBar : ℕ} (hp_le : ∀ i : Fin N, pBar ≤ p i)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    {rInf : Fin M × Fin N → ℝ}
    (hlim : ∀ (i : Fin N) (k : Fin M),
      Filter.Tendsto (fun t ↦ syncEncoded G s γ p x₀ a₀ c t i k) Filter.atTop
        (nhds (rInf (k, i))))
    {m : ℕ} (hm : m ≤ pBar) :
    (∑ i : Fin N, dotProduct (vandermondeCol s m) (fun k ↦ rInf (k, i))) =
      ∑ i : Fin N, dotProduct (vandermondeCol s m) (syncEncoded G s γ p x₀ a₀ c 0 i) := by
  let f : ℕ → ℝ := fun t ↦
    ∑ i : Fin N, dotProduct (vandermondeCol s m) (syncEncoded G s γ p x₀ a₀ c t i)
  have htend : Filter.Tendsto f Filter.atTop
      (nhds (∑ i : Fin N, dotProduct (vandermondeCol s m) (fun k ↦ rInf (k, i)))) :=
    tendsto_finset_sum_real Finset.univ fun i _ ↦ by
      simp only [dotProduct]
      exact tendsto_finset_sum_real Finset.univ fun k _ ↦
        (hlim i k).const_mul (vandermondeCol s m k)
  have hconst : Filter.Tendsto f Filter.atTop
      (nhds (∑ i : Fin N,
        dotProduct (vandermondeCol s m) (syncEncoded G s γ p x₀ a₀ c 0 i))) := by
    dsimp only [f]
    simp_rw [vandermonde_moment_syncEncoded_invariant G hs γ hp hp_le x₀ a₀ c hm]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend hconst

/-- Matrix-vector form of the limit moment identity:
$\widetilde{\Phi}^T \sum_{i=1}^N r_{\infty, i} = \widetilde{\Phi}^T \sum_{i=1}^N r_i(0)$. -/
theorem transpose_vandermondeRect_limit_eq_initial (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ) {p : Fin N → ℕ}
    (hp : ∀ i : Fin N, p i + 1 ≤ M) {pBar : ℕ} (hp_le : ∀ i : Fin N, pBar ≤ p i)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    {rInf : Fin M × Fin N → ℝ}
    (hlim : ∀ (i : Fin N) (k : Fin M),
      Filter.Tendsto (fun t ↦ syncEncoded G s γ p x₀ a₀ c t i k) Filter.atTop
        (nhds (rInf (k, i)))) :
    (vandermondeRect s pBar)ᵀ.mulVec (fun k ↦ ∑ i : Fin N, rInf (k, i)) =
      (vandermondeRect s pBar)ᵀ.mulVec
        (fun k ↦ ∑ i : Fin N, syncEncoded G s γ p x₀ a₀ c 0 i k) := by
  ext ℓ
  rw [transpose_vandermondeRect_sum_apply s pBar (fun i k ↦ rInf (k, i)),
    transpose_vandermondeRect_sum_apply]
  exact vandermonde_moment_limit_eq_initial G hs γ hp hp_le x₀ a₀ c hlim (Nat.le_of_lt_succ ℓ.2)

/-- Consensus-point predicate on stacked channel-major vectors:
$r_\infty = \overline{r}_\infty \otimes \mathbf{1}_N$ for some $\overline{r}_\infty \in
\mathbb{R}^M$. -/
def IsConsensusPoint (rInf : Fin M × Fin N → ℝ) : Prop :=
  ∃ rBar : Fin M → ℝ, rInf = fun ki ↦ rBar ki.1
theorem isConsensusPoint_def (rInf : Fin M × Fin N → ℝ) :
    IsConsensusPoint rInf ↔ ∃ rBar : Fin M → ℝ, rInf = fun ki ↦ rBar ki.1 := by rfl
@[simp, grind =] theorem isConsensusPoint_iff (rInf : Fin M × Fin N → ℝ) :
    IsConsensusPoint rInf ↔ ∃ rBar : Fin M → ℝ, rInf = fun ki ↦ rBar ki.1 := by rfl

/-- Any consensus vector $\overline{r} \otimes \mathbf{1}_N$ is fixed by
$I_{MN} - \gamma \overline{L}(t)$ for every edge-channel labeling $c$. -/
@[simp] theorem one_sub_smul_blockChannelLapMatrix_mulVec_consensus (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (γ : ℝ) (c : G.EdgeLabeling (Fin M)) (rBar : Fin M → ℝ) :
    (1 - γ • blockChannelLapMatrix G c) *ᵥ (fun ki : Fin M × Fin N ↦ rBar ki.1) =
      fun ki ↦ rBar ki.1 := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, blockChannelLapMatrix_mulVec_kronecker_one, smul_zero,
    sub_zero]

/-- Pure agent-wise projection fixed-point equivalence on consensus vectors. -/
theorem agentwise_projEncodedMatrix_fixed_iff (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rBar : Fin M → ℝ) :
    ((fun ki : Fin M × Fin N ↦ ((projEncodedMatrix s (p ki.2)).mulVec rBar) ki.1) =
      fun ki : Fin M × Fin N ↦ rBar ki.1) ↔
      ∀ i : Fin N, (projEncodedMatrix s (p i)).mulVec rBar = rBar :=
  ⟨fun h i ↦ funext fun k ↦ congrFun h (k, i), fun h ↦ funext fun ⟨k, i⟩ ↦ congrFun (h i) k⟩

/-- Fixed-point equivalence on consensus vectors under the full one-step operator. -/
theorem consensus_fixed_iff_forall_projEncodedMatrix_fixed (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ)
    (c : G.EdgeLabeling (Fin M)) (rBar : Fin M → ℝ) :
    ((fun ki : Fin M × Fin N ↦
        ((projEncodedMatrix s (p ki.2)).mulVec fun k' ↦
          ((1 - γ • blockChannelLapMatrix G c) *ᵥ
            fun kj : Fin M × Fin N ↦ rBar kj.1) (k', ki.2)) ki.1) =
      fun ki : Fin M × Fin N ↦ rBar ki.1) ↔
      ∀ i : Fin N, (projEncodedMatrix s (p i)).mulVec rBar = rBar := by
  rw [one_sub_smul_blockChannelLapMatrix_mulVec_consensus]
  exact agentwise_projEncodedMatrix_fixed_iff s p rBar

/-- If $\overline{T}_i \overline{r} = \overline{r}$ for all $i$ and some agent $\ell$ has
$p_\ell = \overline{p}$, then $\overline{r}$ lies in the column space of
$\widetilde{\Phi} = \mathrm{vandermondeRect}\,s\,\overline{p}$. -/
theorem exists_vandermondeRect_mulVec_of_projEncodedMatrix_fixed (s : Fin M → ℝ)
    {p : Fin N → ℕ} {pBar : ℕ} (hℓ : ∃ ℓ : Fin N, p ℓ = pBar) {rBar : Fin M → ℝ}
    (hfix : ∀ i : Fin N, (projEncodedMatrix s (p i)).mulVec rBar = rBar) :
    ∃ ϑ : Fin (pBar + 1) → ℝ, rBar = (vandermondeRect s pBar).mulVec ϑ := by
  rcases hℓ with ⟨ℓ, hℓ_eq⟩
  refine ⟨(projCoeffMatrix s pBar).mulVec rBar, ?_⟩
  have hfix_bar : (projEncodedMatrix s pBar).mulVec rBar = rBar := hℓ_eq ▸ hfix ℓ
  rw [mulVec_mulVec, ← projEncodedMatrix_def, hfix_bar]

/-- Under injective keys $s$ and $\overline{p} + 1 \le M$, any $\overline{r}$ fixed by every
$\overline{T}_i$ (with $\exists \ell,\, p_\ell = \overline{p}$) admits a unique coordinate vector
$\vartheta \in \mathbb{R}^{\overline{p} + 1}$ with $\overline{r} = \widetilde{\Phi} \vartheta$. -/
theorem existsUnique_vandermondeRect_mulVec_of_projEncodedMatrix_fixed {s : Fin M → ℝ}
    (hs : Function.Injective s) {p : Fin N → ℕ} {pBar : ℕ} (hpBar : pBar + 1 ≤ M)
    (hℓ : ∃ ℓ : Fin N, p ℓ = pBar) {rBar : Fin M → ℝ}
    (hfix : ∀ i : Fin N, (projEncodedMatrix s (p i)).mulVec rBar = rBar) :
    ∃! ϑ : Fin (pBar + 1) → ℝ, rBar = (vandermondeRect s pBar).mulVec ϑ := by
  obtain ⟨ϑ, hϑ⟩ := exists_vandermondeRect_mulVec_of_projEncodedMatrix_fixed s hℓ hfix
  exact ⟨ϑ, hϑ, fun ϑ' hϑ' ↦ mulVec_vandermondeRect_injective hs hpBar (hϑ'.symm.trans hϑ)⟩

/-- Unique steady-state derivation: if $1 \le N$, $s$ is injective, $\overline{p} + 1 \le M$, and
some agent $\ell$ has $p_\ell = \overline{p}$, then any $\overline{r} \in \mathbb{R}^M$ fixed by
every $\overline{T}_i$ and satisfying the low-degree Vandermonde moment balance with initial
shares $r_0$ equals $\overline{T}_{\overline{p}} \bigl(\frac{1}{N} \sum_{i=1}^N r_0(i)\bigr)$
with $\vartheta = \frac{1}{N} T_{\overline{p}} \sum_{i=1}^N r_0(i)$. -/
theorem eq_steadyState_of_consensus_fixed_and_moment (hN : 1 ≤ N) {s : Fin M → ℝ}
    (hs : Function.Injective s) {p : Fin N → ℕ} {pBar : ℕ} (hpBar : pBar + 1 ≤ M)
    (hℓ : ∃ ℓ : Fin N, p ℓ = pBar) (r₀ : Fin N → Fin M → ℝ) {rBar : Fin M → ℝ}
    (hfix : ∀ i : Fin N, (projEncodedMatrix s (p i)).mulVec rBar = rBar)
    (hmom : (vandermondeRect s pBar)ᵀ.mulVec (fun k ↦ ∑ _i : Fin N, rBar k) =
      (vandermondeRect s pBar)ᵀ.mulVec (fun k ↦ ∑ i : Fin N, r₀ i k)) :
    let ϑ : Fin (pBar + 1) → ℝ :=
      (1 / (N : ℝ)) • (projCoeffMatrix s pBar).mulVec (fun k ↦ ∑ i : Fin N, r₀ i k)
    rBar = (vandermondeRect s pBar).mulVec ϑ ∧
      rBar = (projEncodedMatrix s pBar).mulVec (fun k ↦ (∑ i : Fin N, r₀ i k) / (N : ℝ)) := by
  intro ϑ
  obtain ⟨ϑ₀, hϑ₀⟩ := exists_vandermondeRect_mulVec_of_projEncodedMatrix_fixed s hℓ hfix
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hsum_const : (fun k : Fin M ↦ ∑ _i : Fin N, rBar k) = (N : ℝ) • rBar := by
    ext k; simp [Finset.sum_const, nsmul_eq_mul]
  have hgram_eq :
      ((vandermondeRect s pBar)ᵀ * vandermondeRect s pBar).mulVec ((N : ℝ) • ϑ₀) =
        (vandermondeRect s pBar)ᵀ.mulVec (fun k ↦ ∑ i : Fin N, r₀ i k) := by
    rw [← mulVec_mulVec, mulVec_smul, mulVec_smul, ← mulVec_smul, ← hϑ₀, ← hsum_const, hmom]
  have hϑ₀_eq : ϑ₀ = ϑ := by
    have hdet := isUnit_det_transpose_vandermondeRect_mul_self hs hpBar
    have hinv := congrArg
      (((vandermondeRect s pBar)ᵀ * vandermondeRect s pBar)⁻¹.mulVec) hgram_eq
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_mulVec,
      ← projCoeffMatrix_def] at hinv
    simpa [smul_smul, inv_mul_cancel₀ hN_ne, ϑ] using congrArg ((1 / (N : ℝ)) • ·) hinv
  have hrBar_ϑ : rBar = (vandermondeRect s pBar).mulVec ϑ := hϑ₀_eq ▸ hϑ₀
  refine ⟨hrBar_ϑ, ?_⟩
  rw [hrBar_ϑ]; dsimp only [ϑ]
  rw [mulVec_smul, mulVec_mulVec, ← projEncodedMatrix_def, ← mulVec_smul]
  congr 1; ext k; simp [div_eq_inv_mul]

/-- Converse verification: $\overline{r}_\infty = \overline{T}_{\overline{p}}
\bigl(\frac{1}{N} \sum_{i=1}^N r_0(i)\bigr)$ satisfies both $\overline{T}_i \overline{r}_\infty =
\overline{r}_\infty$ for all $i$ and the Vandermonde moment balance. -/
theorem steadyState_satisfies_consensus_fixed_and_moment (hN : 1 ≤ N) {s : Fin M → ℝ}
    (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    {pBar : ℕ} (hp_le : ∀ i : Fin N, pBar ≤ p i) (r₀ : Fin N → Fin M → ℝ) :
    let rBar : Fin M → ℝ :=
      (projEncodedMatrix s pBar).mulVec (fun k ↦ (∑ i : Fin N, r₀ i k) / (N : ℝ))
    (∀ i : Fin N, (projEncodedMatrix s (p i)).mulVec rBar = rBar) ∧
      (vandermondeRect s pBar)ᵀ.mulVec (fun k ↦ ∑ _i : Fin N, rBar k) =
        (vandermondeRect s pBar)ᵀ.mulVec (fun k ↦ ∑ i : Fin N, r₀ i k) := by
  intro rBar
  have hpBar : pBar + 1 ≤ M := (Nat.add_le_add_right (hp_le ⟨0, hN⟩) 1).trans (hp ⟨0, hN⟩)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  refine ⟨fun i ↦ by
      dsimp only [rBar]
      rw [mulVec_mulVec, projEncodedMatrix_mul_projEncodedMatrix_of_le hs (hp_le i) (hp i)], ?_⟩
  have hsum_const : (fun k : Fin M ↦ ∑ _i : Fin N, rBar k) =
      (projEncodedMatrix s pBar).mulVec (fun k ↦ ∑ i : Fin N, r₀ i k) := by
    ext k; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rBar]
    have hsc : (fun k' : Fin M ↦ (∑ i : Fin N, r₀ i k') / (N : ℝ)) =
        (N : ℝ)⁻¹ • fun k' : Fin M ↦ ∑ i : Fin N, r₀ i k' := by ext k'; simp [div_eq_inv_mul]
    rw [hsc, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
  have htr :
      (vandermondeRect s pBar)ᵀ * projEncodedMatrix s pBar = (vandermondeRect s pBar)ᵀ := by
    rw [← transpose_projEncodedMatrix s pBar, ← transpose_mul,
      projEncodedMatrix_mul_vandermondeRect hs hpBar]
  rw [hsum_const, mulVec_mulVec, htr]

/-- Closed-form reconstruction of a degree-zero Vandermonde projection over `[M]`. -/
theorem reconstructState_projEncodedMatrix_zero {s : Fin M → ℝ} (hs : Function.Injective s)
    (hM : 1 ≤ M) (w : Fin M → ℝ) :
    reconstructState s Finset.univ ((projEncodedMatrix s 0).mulVec w) =
      (∑ k : Fin M, w k) / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  let c : Fin 1 → ℝ := fun _ ↦ (∑ k : Fin M, w k) / (M : ℝ)
  have hgram : ((vandermondeRect s 0)ᵀ * vandermondeRect s 0).mulVec c =
      (vandermondeRect s 0)ᵀ.mulVec w := by
    ext j; obtain rfl : j = 0 := Fin.ext (by omega)
    simp only [mulVec, dotProduct, c]
    rw [Finset.sum_eq_single 0 (fun b _ hb ↦ False.elim (hb (Fin.ext (by omega))))
      (fun h ↦ False.elim (h (Finset.mem_univ 0)))]
    simp [Matrix.mul_apply, mul_div_cancel₀ _ hM_ne]
  have hc_eq : (projCoeffMatrix s 0).mulVec w = c := by
    have hdet := isUnit_det_transpose_vandermondeRect_mul_self hs hM
    have hinv := congrArg (((vandermondeRect s 0)ᵀ * vandermondeRect s 0)⁻¹.mulVec) hgram
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hinv
    rw [projCoeffMatrix_def, ← mulVec_mulVec, ← hinv]
  rw [projEncodedMatrix_def, ← mulVec_mulVec, hc_eq,
    reconstructState_univ_vandermondeRect_mulVec hs hM]

/-- Concrete coefficient family on $N = 2$ agents with privacy degrees $p = (0, 1)$, where agent
$0$ holds the empty tuple and agent $1$ holds linear coefficient $a_1 = (3)$. -/
def diffDegreeWitnessCoeff : ∀ i : Fin 2, Fin (if i = 0 then 0 else 1) → ℝ :=
  fun i ↦ match i with | ⟨0, _⟩ => Fin.elim0 | ⟨1, _⟩ => ![(3 : ℝ)]
theorem diffDegreeWitnessCoeff_def :
    diffDegreeWitnessCoeff = fun i : Fin 2 ↦
      match i with | ⟨0, _⟩ => Fin.elim0 | ⟨1, _⟩ => ![(3 : ℝ)] := by rfl
@[simp, grind =] theorem diffDegreeWitnessCoeff_zero :
    diffDegreeWitnessCoeff 0 = Fin.elim0 := by rfl
@[simp, grind =] theorem diffDegreeWitnessCoeff_one :
    diffDegreeWitnessCoeff 1 = ![(3 : ℝ)] := by rfl

/-- Concrete non-average steady-state calculation for distinct privacy degrees: on $N = 2$,
$M = 3$, $s = (1, 2, 3)$, $p = (0, 1)$ ($\overline{p} = 0$), $x_0 = (0, 0)$, and
$a_0 = (\emptyset, (3))$, the steady-state consensus value equals $3$ while the initial state
average is $0$. -/
theorem diffDegree_witness_consensus_eq_three :
    let s : Fin 3 → ℝ := ![1, 2, 3]
    let x₀ : Fin 2 → ℝ := ![0, 0]
    reconstructState s Finset.univ
        ((projEncodedMatrix s 0).mulVec fun k ↦
          (∑ j : Fin 2, encodeState s (x₀ j) (diffDegreeWitnessCoeff j) k) / 2) = 3 ∧
      (∑ j : Fin 2, x₀ j) / 2 = 0 := by
  dsimp only
  have hs : Function.Injective (![1, 2, 3] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [reconstructState_projEncodedMatrix_zero hs (by omega)]
  refine ⟨?_, by simp [Fin.sum_univ_two]⟩
  simp [Fin.sum_univ_three, Fin.sum_univ_two, encodeState_apply, encodingEval_def]; norm_num

/-- Distinct privacy degrees $p = (0, 1)$ on $N = 2$, $M = 3$ achieve consensus on a value that
need not equal the unweighted average of initial states. -/
theorem exists_diffDegree_steadyState_ne_average :
    ∃ (s : Fin 3 → ℝ) (p : Fin 2 → ℕ) (x₀ : Fin 2 → ℝ) (a₀ : ∀ i : Fin 2, Fin (p i) → ℝ),
      Function.Injective s ∧ (∀ k : Fin 3, s k ≠ 0) ∧ p = ![0, 1] ∧ p 0 ≠ p 1 ∧
      (∀ i : Fin 2, p i + 1 ≤ 3) ∧
      reconstructState s Finset.univ
          ((projEncodedMatrix s (p 0)).mulVec fun k ↦
            (∑ j : Fin 2, encodeState s (x₀ j) (a₀ j) k) / 2) ≠
        (∑ j : Fin 2, x₀ j) / 2 := by
  refine ⟨![1, 2, 3], fun i ↦ if i = 0 then 0 else 1, ![0, 0], diffDegreeWitnessCoeff,
    ?_, ?_, ?_, by decide, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro k; fin_cases k <;> norm_num
  · ext i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> decide
  · have h := diffDegree_witness_consensus_eq_three
    have h0 : (if (0 : Fin 2) = 0 then 0 else 1) = 0 := rfl
    dsimp only at h ⊢; rw [h0, h.1, h.2]; norm_num

end SteadyStateDerivation

/-! ### 2. Coordinate-Wise Multi-Dimensional State Space Extension ($\mathbb{R}^d$) -/

section MultiDimExtension
variable {N M : ℕ}

/-- Coordinate-wise $d$-dimensional state trajectory $x_i(t) \in \mathbb{R}^d$. -/
noncomputable def syncStateVec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (d : ℕ) (x₀ : Fin N → Fin d → ℝ)
    (a₀ : ∀ i : Fin N, Fin d → Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) : Fin d → ℝ :=
  fun coord ↦ syncState G s γ p (fun j ↦ x₀ j coord) (fun j ↦ a₀ j coord) c t i
theorem syncStateVec_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (d : ℕ) (x₀ : Fin N → Fin d → ℝ)
    (a₀ : ∀ i : Fin N, Fin d → Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) :
    syncStateVec G s γ p d x₀ a₀ c t i =
      fun coord ↦ syncState G s γ p (fun j ↦ x₀ j coord) (fun j ↦ a₀ j coord) c t i := by rfl
@[simp, grind =] theorem syncStateVec_apply (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (d : ℕ) (x₀ : Fin N → Fin d → ℝ)
    (a₀ : ∀ i : Fin N, Fin d → Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) (coord : Fin d) :
    syncStateVec G s γ p d x₀ a₀ c t i coord =
      syncState G s γ p (fun j ↦ x₀ j coord) (fun j ↦ a₀ j coord) c t i := by rfl
@[simp, grind =] theorem syncStateVec_zero (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (d : ℕ) (x₀ : Fin N → Fin d → ℝ)
    (a₀ : ∀ i : Fin N, Fin d → Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (i : Fin N) :
    syncStateVec G s γ p d x₀ a₀ c 0 i = x₀ i := by ext coord; simp

/-- Coordinate-wise $(M \times N \times d)$ encoded share trajectory for $\mathbb{R}^d$ states. -/
noncomputable def syncEncodedVec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (d : ℕ) (x₀ : Fin N → Fin d → ℝ)
    (a₀ : ∀ i : Fin N, Fin d → Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) (k : Fin M) (coord : Fin d) : ℝ :=
  syncEncoded G s γ p (fun j ↦ x₀ j coord) (fun j ↦ a₀ j coord) c t i k
theorem syncEncodedVec_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (d : ℕ) (x₀ : Fin N → Fin d → ℝ)
    (a₀ : ∀ i : Fin N, Fin d → Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) :
    syncEncodedVec G s γ p d x₀ a₀ c t i = fun k coord ↦
      syncEncoded G s γ p (fun j ↦ x₀ j coord) (fun j ↦ a₀ j coord) c t i k := by rfl
@[simp, grind =] theorem syncEncodedVec_apply (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (d : ℕ) (x₀ : Fin N → Fin d → ℝ)
    (a₀ : ∀ i : Fin N, Fin d → Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) (k : Fin M) (coord : Fin d) :
    syncEncodedVec G s γ p d x₀ a₀ c t i k coord =
      syncEncoded G s γ p (fun j ↦ x₀ j coord) (fun j ↦ a₀ j coord) c t i k := by rfl

/-- Coordinate-wise Lagrange reconstruction for $\mathbb{R}^d$ trajectories when
$|\mathcal{I}| \ge p_i + 1$. -/
theorem reconstructState_syncEncodedVec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ) (p : Fin N → ℕ) (d : ℕ)
    (x₀ : Fin N → Fin d → ℝ) (a₀ : ∀ i : Fin N, Fin d → Fin (p i) → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) (i : Fin N) {I : Finset (Fin M)}
    (hI : p i + 1 ≤ I.card) :
    (fun coord : Fin d ↦
        reconstructState s I (fun k ↦ syncEncodedVec G s γ p d x₀ a₀ c t i k coord)) =
      syncStateVec G s γ p d x₀ a₀ c t i := by
  ext coord
  exact reconstructState_syncEncoded G hs γ p (fun j ↦ x₀ j coord) (fun j ↦ a₀ j coord) c t i hI

/-- Convergence of `syncStateVec` in $\mathbb{R}^d$ is equivalent to coordinate-wise scalar
convergence across all `coord : Fin d`. -/
theorem tendsto_syncStateVec_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (d : ℕ) (x₀ : Fin N → Fin d → ℝ)
    (a₀ : ∀ i : Fin N, Fin d → Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (i : Fin N) (xInfVec : Fin d → ℝ) :
    Filter.Tendsto (fun t ↦ syncStateVec G s γ p d x₀ a₀ c t i) Filter.atTop (nhds xInfVec) ↔
      ∀ coord : Fin d,
        Filter.Tendsto
          (fun t ↦ syncState G s γ p (fun j ↦ x₀ j coord) (fun j ↦ a₀ j coord) c t i)
          Filter.atTop (nhds (xInfVec coord)) := by
  rw [tendsto_pi_nhds]; rfl

end MultiDimExtension

/-! ### 3. Conventional Undirected Consensus Dynamics and Deterministic Convergence -/

section ConventionalConsensus
variable {N : ℕ}

/-- Single step of the conventional undirected consensus algorithm:
$x_i(t + 1) = x_i(t) + \overline{\gamma} \sum_{j \in \mathcal{N}_i} (x_j(t) - x_i(t))$. -/
def conventionalConsensusStep (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (γBar : ℝ)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ x i + γBar * ∑ j ∈ G.neighborFinset i, (x j - x i)
theorem conventionalConsensusStep_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (γBar : ℝ)
    (x : Fin N → ℝ) :
    conventionalConsensusStep G γBar x =
      fun i ↦ x i + γBar * ∑ j ∈ G.neighborFinset i, (x j - x i) := by rfl
@[simp, grind =] theorem conventionalConsensusStep_apply (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (γBar : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    conventionalConsensusStep G γBar x i =
      x i + γBar * ∑ j ∈ G.neighborFinset i, (x j - x i) := by rfl

/-- Discrete-time trajectory generated by iterating `conventionalConsensusStep` from `x₀`. -/
def conventionalConsensusRun (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (γBar : ℝ)
    (x₀ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => x₀
  | t + 1 => conventionalConsensusStep G γBar (conventionalConsensusRun G γBar x₀ t)
@[simp, grind =] theorem conventionalConsensusRun_zero (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (γBar : ℝ) (x₀ : Fin N → ℝ) :
    conventionalConsensusRun G γBar x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem conventionalConsensusRun_succ (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (γBar : ℝ) (x₀ : Fin N → ℝ) (t : ℕ) :
    conventionalConsensusRun G γBar x₀ (t + 1) =
      conventionalConsensusStep G γBar (conventionalConsensusRun G γBar x₀ t) := by rfl

/-- Matrix-vector form of `conventionalConsensusStep`:
$x(t + 1) = (I_N - \overline{\gamma} L) x(t)$. -/
theorem conventionalConsensusStep_eq_lapMatrix (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (γBar : ℝ) (x : Fin N → ℝ) :
    conventionalConsensusStep G γBar x = (1 - γBar • G.lapMatrix ℝ) *ᵥ x := by
  ext i
  rw [conventionalConsensusStep_apply, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, SimpleGraph.lapMatrix_mulVec_apply, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  ring

private lemma one_vecMul_lapMatrix_fin (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (1 : Fin N → ℝ) ᵥ* G.lapMatrix ℝ = 0 := by
  rw [← mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq]
  ext i; simp [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.card_neighborFinset_eq_degree]

private lemma lapMatrix_mulVec_const_fin (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : ℝ) :
    G.lapMatrix ℝ *ᵥ (fun _ : Fin N ↦ c) = 0 := by
  ext i; simp [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.card_neighborFinset_eq_degree,
    Finset.sum_const, nsmul_eq_mul]

/-- Total state sum conservation along `conventionalConsensusRun`. -/
theorem sum_conventionalConsensusRun (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (γBar : ℝ)
    (x₀ : Fin N → ℝ) (t : ℕ) :
    (∑ i : Fin N, conventionalConsensusRun G γBar x₀ t i) = ∑ i : Fin N, x₀ i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [conventionalConsensusRun_succ, conventionalConsensusStep_eq_lapMatrix]
    have hstep : (∑ i : Fin N,
        ((1 - γBar • G.lapMatrix ℝ) *ᵥ conventionalConsensusRun G γBar x₀ t) i) =
        ∑ i : Fin N, conventionalConsensusRun G γBar x₀ t i := by
      calc
        (∑ i : Fin N,
            ((1 - γBar • G.lapMatrix ℝ) *ᵥ conventionalConsensusRun G γBar x₀ t) i) =
            dotProduct ((1 : Fin N → ℝ) ᵥ* (1 - γBar • G.lapMatrix ℝ))
              (conventionalConsensusRun G γBar x₀ t) := by
          rw [← dotProduct_mulVec]; simp [dotProduct]
        _ = ∑ i : Fin N, conventionalConsensusRun G γBar x₀ t i := by
          rw [vecMul_sub, vecMul_one, vecMul_smul, one_vecMul_lapMatrix_fin, smul_zero, sub_zero]
          simp [dotProduct]
    rw [hstep, ih]

/-- Quadratic Rayleigh-sandwich contraction on the zero-sum disagreement subspace for
$I_N - \overline{\gamma} L$. -/
theorem sum_sq_one_sub_smul_lapMatrix_le (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {γBar : ℝ} (hγ₀ : 0 ≤ γBar) (hγ_max : γBar * G.maxLapEigenvalue ≤ 2)
    {y : Fin N → ℝ} (hy : ∑ i : Fin N, y i = 0) :
    (∑ i : Fin N, (((1 - γBar • G.lapMatrix ℝ) *ᵥ y) i) ^ 2) ≤
      (1 - γBar * (2 - γBar * G.maxLapEigenvalue) * G.algebraicConnectivity) *
        ∑ i : Fin N, (y i) ^ 2 := by
  have hexpand : (∑ i : Fin N, (((1 - γBar • G.lapMatrix ℝ) *ᵥ y) i) ^ 2) =
      (y ⬝ᵥ y) - 2 * γBar * (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y)) +
        γBar ^ 2 * ∑ i : Fin N, ((G.lapMatrix ℝ *ᵥ y) i) ^ 2 := by
    have hpt : ∀ i : Fin N, (((1 - γBar • G.lapMatrix ℝ) *ᵥ y) i) ^ 2 =
        (y i) ^ 2 - 2 * γBar * (y i * (G.lapMatrix ℝ *ᵥ y) i) +
          γBar ^ 2 * ((G.lapMatrix ℝ *ᵥ y) i) ^ 2 := fun i ↦ by
      rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [dotProduct, sq]
  have hmul : γBar ^ 2 * ∑ i : Fin N, ((G.lapMatrix ℝ *ᵥ y) i) ^ 2 ≤
      γBar ^ 2 * (G.maxLapEigenvalue * (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y))) :=
    mul_le_mul_of_nonneg_left (G.sum_sq_lapMatrix_mulVec_le_mul_dotProduct y) (sq_nonneg γBar)
  have hstep2 : γBar * (2 - γBar * G.maxLapEigenvalue) * (G.algebraicConnectivity * (y ⬝ᵥ y)) ≤
      γBar * (2 - γBar * G.maxLapEigenvalue) * (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y)) :=
    mul_le_mul_of_nonneg_left (G.lapMatrix_rayleigh_sandwich hy).1 (mul_nonneg hγ₀ (by linarith))
  have hdot : y ⬝ᵥ y = ∑ i : Fin N, (y i) ^ 2 := by simp [dotProduct, sq]
  rw [hexpand, ← hdot]; nlinarith

/-- Deterministic average-consensus convergence (division-free step-size condition): for any
connected graph $G$ on `Fin N` and $\overline{\gamma} > 0$ with $\overline{\gamma} d_{\max} < 1$,
`conventionalConsensusRun G γBar x₀` converges to $\frac{1}{N} \sum_{j=1}^N x_0(j)$. -/
theorem tendsto_conventionalConsensusRun_of_mul_lt_one {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (hG : G.Connected) {γBar : ℝ} (hγ₀ : 0 < γBar)
    (hγ₁ : γBar * (G.maxDegree : ℝ) < 1) (x₀ : Fin N → ℝ) (i : Fin N) :
    Filter.Tendsto (fun t ↦ conventionalConsensusRun G γBar x₀ t i) Filter.atTop
      (nhds ((∑ j : Fin N, x₀ j) / (N : ℝ))) := by
  have hN_pos : 0 < N := Fin.pos hG.nonempty.some
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  by_cases hN2 : 2 ≤ N
  · have : Nontrivial (Fin N) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
    let xBar : ℝ := (∑ j : Fin N, x₀ j) / (N : ℝ)
    let y : ℕ → Fin N → ℝ := fun t j ↦ conventionalConsensusRun G γBar x₀ t j - xBar
    have hy_sum : ∀ t : ℕ, ∑ j : Fin N, y t j = 0 := fun t ↦ by
      simp only [y, Finset.sum_sub_distrib, sum_conventionalConsensusRun, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, xBar]
      rw [mul_div_cancel₀ _ hN_ne, sub_self]
    have hy_succ : ∀ t : ℕ, y (t + 1) = (1 - γBar • G.lapMatrix ℝ) *ᵥ y t := fun t ↦ by
      have hconst : (1 - γBar • G.lapMatrix ℝ) *ᵥ (fun _ : Fin N ↦ xBar) = fun _ ↦ xBar := by
        rw [sub_mulVec, one_mulVec, smul_mulVec, lapMatrix_mulVec_const_fin, smul_zero, sub_zero]
      change conventionalConsensusRun G γBar x₀ (t + 1) - (fun _ ↦ xBar) =
        (1 - γBar • G.lapMatrix ℝ) *ᵥ (conventionalConsensusRun G γBar x₀ t - fun _ ↦ xBar)
      rw [conventionalConsensusRun_succ, conventionalConsensusStep_eq_lapMatrix, mulVec_sub,
        hconst]
    let u : ℝ := γBar * G.maxLapEigenvalue
    let v : ℝ := γBar * G.algebraicConnectivity
    let ρ : ℝ := 1 - γBar * (2 - γBar * G.maxLapEigenvalue) * G.algebraicConnectivity
    have hlam_pos : 0 < G.algebraicConnectivity :=
      G.algebraicConnectivity_pos_iff_connected.mpr hG
    have hmax_le : G.maxLapEigenvalue ≤ 2 * (G.maxDegree : ℝ) :=
      G.maxLapEigenvalue_le_two_mul_of_forall_degree_le G.degree_le_maxDegree
    have hu_lt_two : u < 2 := by dsimp only [u]; nlinarith
    have hρ_eq : ρ = 1 - v * (2 - u) := by dsimp only [ρ, u, v]; ring
    have hρ_nonneg : 0 ≤ ρ := by
      have hprod : v * (2 - u) ≤ u * (2 - u) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left G.algebraicConnectivity_le_maxLapEigenvalue hγ₀.le)
          (by linarith)
      rw [hρ_eq]; nlinarith [sq_nonneg (1 - u)]
    have hρ_lt_one : ρ < 1 := by
      linarith [mul_pos (mul_pos hγ₀ hlam_pos) (show 0 < 2 - u by linarith)]
    have hnorm_bound : ∀ t : ℕ,
        (∑ j : Fin N, (y t j) ^ 2) ≤ ρ ^ t * ∑ j : Fin N, (y 0 j) ^ 2 := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [hy_succ, pow_succ', mul_assoc]
        exact (sum_sq_one_sub_smul_lapMatrix_le G hγ₀.le hu_lt_two.le (hy_sum t)).trans
          (mul_le_mul_of_nonneg_left ih hρ_nonneg)
    have hsq_tendsto : Filter.Tendsto (fun t ↦ (y t i) ^ 2) Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun t ↦ ρ ^ t * ∑ j : Fin N, (y 0 j) ^ 2) Filter.atTop
          (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).mul_const
          (∑ j : Fin N, (y 0 j) ^ 2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun _ ↦ sq_nonneg _) fun t ↦
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y t j)) (Finset.mem_univ i)).trans
            (hnorm_bound t)
    have hy_tendsto : Filter.Tendsto (fun t ↦ y t i) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hsq_tendsto ⊢
      intro ε hε
      obtain ⟨T, hT⟩ := hsq_tendsto (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨T, fun t ht ↦ ?_⟩
      have hlt := hT t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hlt hε.le)
    simpa [y, xBar] using hy_tendsto.add_const xBar
  · have hN1 : N = 1 := by omega
    subst hN1; obtain rfl : i = 0 := Subsingleton.elim i 0
    have hconst : ∀ t : ℕ, conventionalConsensusRun G γBar x₀ t 0 = x₀ 0 := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [conventionalConsensusRun_succ, conventionalConsensusStep_apply, ih]
        have hempty : G.neighborFinset 0 = ∅ := by ext j; simp [Subsingleton.elim j 0]
        rw [hempty, Finset.sum_empty, mul_zero, add_zero]
    simp_rw [hconst, Fin.sum_univ_one, Nat.cast_one, div_one]
    exact tendsto_const_nhds

/-- Deterministic average-consensus convergence under $\overline{\gamma} \in (0, 1 / d_{\max})$ on
any connected network of $N \ge 2$ agents (where $d_{\max} \ge 1$ guarantees $d_{\max} \ne 0$). -/
theorem tendsto_conventionalConsensusRun (hN : 2 ≤ N) {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (hG : G.Connected) {γBar : ℝ} (hγ₀ : 0 < γBar)
    (hγ₁ : γBar < 1 / (G.maxDegree : ℝ)) (x₀ : Fin N → ℝ) (i : Fin N) :
    Filter.Tendsto (fun t ↦ conventionalConsensusRun G γBar x₀ t i) Filter.atTop
      (nhds ((∑ j : Fin N, x₀ j) / (N : ℝ))) := by
  have : Nontrivial (Fin N) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hd_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxDegree_of_connected hG)
  exact tendsto_conventionalConsensusRun_of_mul_lt_one hG hγ₀ ((lt_div_iff₀ hd_pos).mp hγ₁) x₀ i

/-- Deterministic average-consensus convergence for $\overline{\gamma} = 1 / (d_{\max} + 1)$
across all connected graphs on `Fin N`. -/
theorem tendsto_conventionalConsensusRun_inv_maxDegree_add_one {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (hG : G.Connected) (x₀ : Fin N → ℝ) (i : Fin N) :
    Filter.Tendsto
      (fun t ↦ conventionalConsensusRun G (1 / ((G.maxDegree : ℝ) + 1)) x₀ t i)
      Filter.atTop (nhds ((∑ j : Fin N, x₀ j) / (N : ℝ))) := by
  have hd_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  refine tendsto_conventionalConsensusRun_of_mul_lt_one hG (div_pos one_pos hd_pos) ?_ x₀ i
  rw [one_div_mul_eq_div, div_lt_one hd_pos]; linarith

/-- Literal all-vertex-sum consensus step $x_i + \overline{\gamma} \sum_{j \in \mathcal{V}}
(x_j - x_i)$ written in place of the neighborhood sum $\sum_{j \in \mathcal{N}_i}$. -/
def literalAllVertexConsensusStep (γBar : ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ x i + γBar * ∑ j : Fin N, (x j - x i)
theorem literalAllVertexConsensusStep_def (γBar : ℝ) (x : Fin N → ℝ) :
    literalAllVertexConsensusStep γBar x =
      fun i ↦ x i + γBar * ∑ j : Fin N, (x j - x i) := by rfl
@[simp, grind =] theorem literalAllVertexConsensusStep_apply (γBar : ℝ) (x : Fin N → ℝ)
    (i : Fin N) :
    literalAllVertexConsensusStep γBar x i = x i + γBar * ∑ j : Fin N, (x j - x i) := by rfl

/-- Discrete-time trajectory generated by iterating `literalAllVertexConsensusStep` from `x₀`. -/
def literalAllVertexConsensusRun (γBar : ℝ) (x₀ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => x₀
  | t + 1 => literalAllVertexConsensusStep γBar (literalAllVertexConsensusRun γBar x₀ t)
@[simp, grind =] theorem literalAllVertexConsensusRun_zero (γBar : ℝ) (x₀ : Fin N → ℝ) :
    literalAllVertexConsensusRun γBar x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem literalAllVertexConsensusRun_succ (γBar : ℝ) (x₀ : Fin N → ℝ) (t : ℕ) :
    literalAllVertexConsensusRun γBar x₀ (t + 1) =
      literalAllVertexConsensusStep γBar (literalAllVertexConsensusRun γBar x₀ t) := by rfl

/-- Counterexample on the connected 6-cycle $C_6$ (`SimpleGraph.cycleGraph 6`, $d_{\max} = 2$)
with $\overline{\gamma} = 2 / 5 \in (0, 1 / d_{\max})$ and alternating initial state
$x_0(i) = (-1)^i$ (average $0$): the literal all-vertex sum evolves as
$x_i(t) = (-7 / 5)^t (-1)^i$ and fails to converge to the initial state average $0$. -/
theorem literalAllVertexConsensusRun_cycleGraph_six_diverges :
    let G : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
    let γBar : ℝ := 2 / 5
    let x₀ : Fin 6 → ℝ := fun i ↦ (-1 : ℝ) ^ i.1
    G.Connected ∧ G.maxDegree = 2 ∧ 0 < γBar ∧ γBar < 1 / (G.maxDegree : ℝ) ∧
      (∑ j : Fin 6, x₀ j) / 6 = 0 ∧
      (∀ t : ℕ, ∀ i : Fin 6,
        literalAllVertexConsensusRun γBar x₀ t i = (-7 / 5 : ℝ) ^ t * x₀ i) ∧
      ∀ i : Fin 6,
        ¬ Filter.Tendsto (fun t ↦ literalAllVertexConsensusRun γBar x₀ t i) Filter.atTop
          (nhds ((∑ j : Fin 6, x₀ j) / 6)) := by
  let G : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
  let γBar : ℝ := 2 / 5
  let x₀ : Fin 6 → ℝ := fun i ↦ (-1 : ℝ) ^ i.1
  have hconn : G.Connected := SimpleGraph.connected_cycleGraph_add_one
  have hmax : G.maxDegree = 2 := by
    have hdeg : ∀ v : Fin 6, G.degree v = 2 := fun v ↦
      SimpleGraph.cycleGraph_degree_three_le (n := 3)
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    exact hv.trans (hdeg v)
  have hx0_sum : (∑ j : Fin 6, x₀ j) = 0 := by
    simp [x₀, Fin.sum_univ_six]; norm_num
  have hrun : ∀ t : ℕ, ∀ i : Fin 6,
      literalAllVertexConsensusRun γBar x₀ t i = (-7 / 5 : ℝ) ^ t * x₀ i := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      rw [literalAllVertexConsensusRun_succ, literalAllVertexConsensusStep_apply]
      have hsum_t : (∑ j : Fin 6, (literalAllVertexConsensusRun γBar x₀ t j -
          literalAllVertexConsensusRun γBar x₀ t i)) =
          (-6 : ℝ) * literalAllVertexConsensusRun γBar x₀ t i := by
        have hzero_sum : ∑ j : Fin 6, literalAllVertexConsensusRun γBar x₀ t j = 0 := by
          simp_rw [ih, ← Finset.mul_sum, hx0_sum, mul_zero]
        rw [Finset.sum_sub_distrib, hzero_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_t, ih i]
      dsimp only [γBar]
      rw [pow_succ']
      ring
  refine ⟨hconn, hmax, by norm_num [γBar], by rw [hmax]; norm_num [γBar],
    by rw [hx0_sum]; norm_num, hrun, fun i htend ↦ ?_⟩
  rw [hx0_sum, zero_div] at htend
  have h_even : Filter.Tendsto (fun k : ℕ ↦ literalAllVertexConsensusRun γBar x₀ (2 * k) i)
      Filter.atTop (nhds 0) :=
    htend.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have hx0_sq : x₀ i = 1 ∨ x₀ i = -1 := by
    dsimp only [x₀]
    rcases Nat.even_or_odd i.1 with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; rw [hm, ← two_mul, pow_mul]; norm_num
    · right; rw [hm, pow_add, pow_one, pow_mul]; norm_num
  have habs_ge : ∀ k : ℕ, (1 : ℝ) ≤ |literalAllVertexConsensusRun γBar x₀ (2 * k) i| := by
    intro k
    rw [hrun (2 * k) i, abs_mul, pow_mul, abs_pow]
    have hbase : (1 : ℝ) ≤ |((-7 / 5 : ℝ) ^ 2)| := by norm_num
    have hx_abs : |x₀ i| = 1 := by rcases hx0_sq with h | h <;> rw [h] <;> norm_num
    rw [hx_abs, mul_one]
    exact one_le_pow₀ hbase
  have hlim_abs := h_even.abs
  rw [abs_zero] at hlim_abs
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim_abs (1 / 2) (by norm_num)
  have hlt := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_abs] at hlt
  linarith [habs_ge K]

end ConventionalConsensus

/-! ### 4. Six-Node Benchmark Network Topology and Privacy Configurations -/

section BenchmarkNetwork

/-- Boolean adjacency relation of the six-node benchmark network graph from Figure 1
(`fig_graph.png`), under 0-based vertex indexing $i \mapsto i + 1$ with 1-based undirected edges
$\{1, 3\}, \{1, 5\}, \{1, 6\}, \{2, 4\}, \{2, 5\}, \{2, 6\}, \{3, 5\}, \{4, 6\}, \{5, 6\}$. -/
def fig1Adj (i j : Fin 6) : Bool :=
  (i == 0 && (j == 2 || j == 4 || j == 5)) || (i == 1 && (j == 3 || j == 4 || j == 5)) ||
  (i == 2 && (j == 0 || j == 4)) || (i == 3 && (j == 1 || j == 5)) ||
  (i == 4 && (j == 0 || j == 1 || j == 2 || j == 5)) ||
  (i == 5 && (j == 0 || j == 1 || j == 3 || j == 4))
theorem fig1Adj_def (i j : Fin 6) :
    fig1Adj i j =
      ((i == 0 && (j == 2 || j == 4 || j == 5)) || (i == 1 && (j == 3 || j == 4 || j == 5)) ||
      (i == 2 && (j == 0 || j == 4)) || (i == 3 && (j == 1 || j == 5)) ||
      (i == 4 && (j == 0 || j == 1 || j == 2 || j == 5)) ||
      (i == 5 && (j == 0 || j == 1 || j == 3 || j == 4))) := by rfl

/-- Six-node undirected communication graph from Figure 1 (`fig_graph.png`) with adjacency
relation `fig1Adj`. -/
def fig1Graph : SimpleGraph (Fin 6) where
  Adj i j := fig1Adj i j = true
  symm := ⟨fun i j ↦ by revert i j; decide⟩
  loopless := ⟨fun i ↦ by revert i; decide⟩
/-- Decidable adjacency instance for the six-node benchmark graph `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (fig1Adj i j = true))
@[simp, grind =] theorem fig1Graph_adj_iff (i j : Fin 6) :
    fig1Graph.Adj i j ↔ fig1Adj i j = true := by rfl

/-- Exact vertex degrees $(3, 3, 2, 2, 4, 4)$ of `fig1Graph`. -/
theorem fig1Graph_degrees :
    fig1Graph.degree 0 = 3 ∧ fig1Graph.degree 1 = 3 ∧ fig1Graph.degree 2 = 2 ∧
      fig1Graph.degree 3 = 2 ∧ fig1Graph.degree 4 = 4 ∧ fig1Graph.degree 5 = 4 := by decide

/-- The six-node graph `fig1Graph` has $9$ undirected edges. -/
theorem fig1Graph_card_edgeFinset : fig1Graph.edgeFinset.card = 9 := by decide

/-- Maximum vertex degree of `fig1Graph`: $d_{\max} = 4$. -/
theorem fig1Graph_maxDegree : fig1Graph.maxDegree = 4 := by decide

/-- Channel count threshold $2 d_{\max} - 1 = 7$ for `fig1Graph`. -/
theorem two_mul_fig1Graph_maxDegree_sub_one : 2 * fig1Graph.maxDegree - 1 = 7 := by
  rw [fig1Graph_maxDegree]

/-- Connectivity of the six-node benchmark network `fig1Graph`. -/
theorem fig1Graph_connected : fig1Graph.Connected := by
  have hr : ∀ v : Fin 6, fig1Graph.Reachable 5 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (v := 0) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Reachable.refl 5
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- Seven-channel communication key vector $S = (1, 2, \dots, 7)$ for the benchmark network. -/
def fig1Keys : Fin 7 → ℝ := fun k ↦ (k.1 : ℝ) + 1
theorem fig1Keys_def : fig1Keys = fun k : Fin 7 ↦ (k.1 : ℝ) + 1 := by rfl
@[simp, grind =] theorem fig1Keys_apply (k : Fin 7) : fig1Keys k = (k.1 : ℝ) + 1 := by rfl

/-- Injectivity of the communication key vector `fig1Keys`. -/
theorem fig1Keys_injective : Function.Injective fig1Keys := fun _ _ hk ↦
  Fin.ext (Nat.cast_inj.mp (add_right_cancel hk))

/-- Every communication key in `fig1Keys` is strictly non-zero. -/
theorem fig1Keys_ne_zero (k : Fin 7) : fig1Keys k ≠ 0 := by rw [fig1Keys_apply]; positivity

/-- Common privacy degree vector $p = (2, 2, 2, 2, 2, 2)$ on the six-node benchmark network. -/
def fig1CommonPrivacyDegree : Fin 6 → ℕ := fun _ ↦ 2
theorem fig1CommonPrivacyDegree_def : fig1CommonPrivacyDegree = fun _ : Fin 6 ↦ 2 := by rfl
@[simp, grind =] theorem fig1CommonPrivacyDegree_apply (i : Fin 6) :
    fig1CommonPrivacyDegree i = 2 := by rfl

/-- Admissibility of $M = 7$ channels and step size $\gamma = 0.95$ for the common privacy degree
configuration on `fig1Graph`, yielding contraction factor $\overline{c} \in [3/7, 1)$. -/
theorem fig1CommonPrivacyDegree_admissible :
    (∀ i : Fin 6, fig1CommonPrivacyDegree i + 1 ≤ 7) ∧ 2 * fig1Graph.maxDegree ≤ 7 + 1 ∧
      (3 : ℝ) / 7 ≤ consensusContractionFactor fig1Graph 7 (19 / 20 : ℝ) ∧
      consensusContractionFactor fig1Graph 7 (19 / 20 : ℝ) < 1 := by
  have hdeg : 2 * fig1Graph.maxDegree ≤ 7 + 1 := by rw [fig1Graph_maxDegree]
  have hrate := consensusContractionFactor_ge_maxDegree_ratio fig1Graph_connected hdeg
    (by norm_num : (0 : ℝ) < 19 / 20) (by norm_num : (19 / 20 : ℝ) < 1)
  rw [fig1Graph_maxDegree] at hrate; norm_num at hrate
  exact ⟨fun _ ↦ by simp, hdeg, hrate.1, hrate.2.2⟩

/-- Node-dependent privacy degree vector $p_i = |\mathcal{N}_i| - 1$ on `fig1Graph`. -/
def fig1DiffPrivacyDegree : Fin 6 → ℕ := fun i ↦ (fig1Graph.neighborFinset i).card - 1
theorem fig1DiffPrivacyDegree_def :
    fig1DiffPrivacyDegree = fun i : Fin 6 ↦ (fig1Graph.neighborFinset i).card - 1 := by rfl
@[simp, grind =] theorem fig1DiffPrivacyDegree_apply (i : Fin 6) :
    fig1DiffPrivacyDegree i = (fig1Graph.neighborFinset i).card - 1 := by rfl

/-- Explicit tuple evaluation `fig1DiffPrivacyDegree = ![2, 2, 1, 1, 3, 3]`. -/
theorem fig1DiffPrivacyDegree_eq : fig1DiffPrivacyDegree = ![2, 2, 1, 1, 3, 3] := by
  ext i; fin_cases i <;> decide

/-- Every node's distinct privacy degree on `fig1Graph` satisfies $p_i + 1 \le 7$, with minimum
privacy degree $\overline{p} = 1$ attained at node $2$ (1-based node $3$). -/
theorem fig1DiffPrivacyDegree_bounds :
    (∀ i : Fin 6, fig1DiffPrivacyDegree i + 1 ≤ 7) ∧
      (∀ i : Fin 6, 1 ≤ fig1DiffPrivacyDegree i) ∧ fig1DiffPrivacyDegree 2 = 1 := by
  rw [fig1DiffPrivacyDegree_eq]
  exact ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide, rfl⟩

/-- Under any proper $7$-channel edge coloring of `fig1Graph` (which exists since
$d_{\max} + 1 = 5 \le 7$), `syncEdgeEncoding` achieves exact privacy degree
`fig1DiffPrivacyDegree`, keeping every node's state confidential against any proper subset of its
neighbors. -/
theorem fig1DiffPrivacyDegree_privacy_and_existence :
    Nonempty {c : fig1Graph.EdgeLabeling (Fin 7) // fig1Graph.IsProperEdgeColoring c} ∧
      ∀ {c : fig1Graph.EdgeLabeling (Fin 7)}, fig1Graph.IsProperEdgeColoring c →
        HasExactPrivacyDegree fig1Graph fig1DiffPrivacyDegree
          (syncEdgeEncoding fig1Graph fig1Keys fig1DiffPrivacyDegree c 0) ∧
        ∀ (i : Fin 6) {I : Finset (Fin 6)}, I ⊂ fig1Graph.neighborFinset i →
          ∀ (x : ℝ) (a : Fin (fig1DiffPrivacyDegree i) → ℝ) (x' : ℝ),
            ∃ a' : Fin (fig1DiffPrivacyDegree i) → ℝ, ∀ ℓ ∈ I,
              syncEdgeEncoding fig1Graph fig1Keys fig1DiffPrivacyDegree c 0 i x' a' ℓ =
                syncEdgeEncoding fig1Graph fig1Keys fig1DiffPrivacyDegree c 0 i x a ℓ := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · have hcol : fig1Graph.lineGraph.Colorable 7 :=
      fig1Graph.colorable_lineGraph_maxDegree_add_one.mono
        (by rw [fig1Graph_maxDegree]; omega)
    obtain ⟨c, hc⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
    exact ⟨⟨c, hc⟩⟩
  · have hexact := hasExactPrivacyDegree_syncEdgeEncoding fig1Graph fig1Keys_injective
      fig1Keys_ne_zero fig1DiffPrivacyDegree hc 0
    have hpriv := ((hasExactPrivacyDegree_iff _ _ _).mp hexact).1
    exact ⟨hexact, fun i I hI ↦ (hpriv.confidential_of_ssubset_neighborFinset rfl hI).1⟩

/-- Conventional consensus on `fig1Graph` with step size $\overline{\gamma} = 1 / (d_{\max} + 1)
= 1 / 5$ converges deterministically to $\frac{1}{6} \sum_{j=1}^6 x_0(j)$ for every $x_0 \in
\mathbb{R}^6$. -/
theorem tendsto_conventionalConsensusRun_fig1Graph (x₀ : Fin 6 → ℝ) (i : Fin 6) :
    Filter.Tendsto (fun t ↦ conventionalConsensusRun fig1Graph (1 / 5 : ℝ) x₀ t i) Filter.atTop
      (nhds ((∑ j : Fin 6, x₀ j) / 6)) := by
  have hstep : (1 / 5 : ℝ) = 1 / ((fig1Graph.maxDegree : ℝ) + 1) := by
    rw [fig1Graph_maxDegree]; norm_num
  rw [hstep]
  simpa using tendsto_conventionalConsensusRun_inv_maxDegree_add_one fig1Graph_connected x₀ i

end BenchmarkNetwork

end Papers.arxiv_2103_03432
