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

public import PaperLib.Dynamics.Amenable.GromovMeanDimension
public import Papers.arxiv_2102_10339.Minimality

/-!
# Mean Dimension of the Minimal Hilbert Cube Subshift

This module formalizes the dynamical-embedding and full-shift mean-dimension preliminaries
(Sections 1 and 2), the width-dimension lower bound and full mean dimension $\mathrm{mdim}(X,
\sigma) = 1$ of the minimal Hilbert-cube subshift $(X, \sigma)$ (Section 3.3), intended-domain
non-degeneracy (`Nontrivial` and properness $X \ne [0, 1]^\mathbb{Z}$), the main existence theorem
(`\label{main}`), and its finite-$D$ generalization to $([0, 1]^D)^\mathbb{Z}$ from Lei Jin and
Yixiao Qiao, *The Hilbert cube contains a minimal subshift of full mean dimension*.

## Main declarations

- `Papers.«arxiv-2102.10339».coveringDim_eq_lim_widimWith`,
  `Papers.«arxiv-2102.10339».widim_cube_eq`: 1-to-1 recalls of Remark 2.1
  ($\dim(X) = \lim_{\varepsilon \to 0^+} \mathrm{Widim}_\varepsilon(X, \rho)$) and Lemma 3.1
  (`\label{widimcube}`, $\mathrm{Widim}_\delta([0, \tau]^n, d_{\ell^\infty}) = n$).
- `Papers.«arxiv-2102.10339».dynamicalEmbedsIn_iff_exists_isEmbedding`,
  `Papers.«arxiv-2102.10339».meanDim_hilbertCubeShift`,
  `Papers.«arxiv-2102.10339».mulAction_meanDim_hilbertCubeShift`,
  `Papers.«arxiv-2102.10339».meanDim_hilbertCubeShiftFin`,
  `Papers.«arxiv-2102.10339».mulAction_meanDim_hilbertCubeShiftFin`,
  `Papers.«arxiv-2102.10339».meanDim_le_of_dynamicalEmbedsIn_hilbertCubeShiftFin`,
  `Papers.«arxiv-2102.10339».meanDim_le_one_of_dynamicalEmbedsIn_hilbertCubeShift`,
  `Papers.«arxiv-2102.10339».not_dynamicalEmbedsIn_hilbertCubeShiftFin_of_lt_meanDim`,
  `Papers.«arxiv-2102.10339».not_dynamicalEmbedsIn_hilbertCubeShift_of_one_lt_meanDim`:
  compact-to-Hausdorff topological-embedding characterization of `Dynamics.DynamicalEmbedsIn`,
  exact mean dimensions of $([0, 1]^\mathbb{Z}, \sigma)$ and $(([0, 1]^D)^\mathbb{Z}, \sigma)$, and
  mean-dimension obstructions to dynamical embedding.
- `Papers.«arxiv-2102.10339».dist_le_dynDist_spliceMap`,
  `Papers.«arxiv-2102.10339».widim_blockSet_le_widimWith_subshift`,
  `Papers.«arxiv-2102.10339».widim_blockSet_eq_widim_pi_Icc`,
  `Papers.«arxiv-2102.10339».widim_blockSet_ge_wideCard`,
  `Papers.«arxiv-2102.10339».exists_scale_index_of_lt_one`,
  `Papers.«arxiv-2102.10339».ofReal_η₂_le_widim_blockSet_div`,
  `Papers.«arxiv-2102.10339».ofReal_η₁_le_widimWith_subshift_div`,
  `Papers.«arxiv-2102.10339».ofReal_η₁_le_meanWidimWith_subshift`,
  `Papers.«arxiv-2102.10339».one_le_meanDim_subshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».meanDim_subshiftHomeomorph_le_one`,
  `Papers.«arxiv-2102.10339».meanDim_subshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».mulAction_meanDim_subshiftHomeomorph`: splicing-map distance
  monotonicity into `Dynamics.dynDist`, coordinate-box width-dimension lower bounds on $B_k$,
  dyadic triangular scale selection, subsequence ratio bounds, and $\mathrm{mdim}(X, \sigma) = 1$.
- `Papers.«arxiv-2102.10339».instNontrivialLimitShiftSet`,
  `Papers.«arxiv-2102.10339».limitShiftSet_ne_univ`,
  `Papers.«arxiv-2102.10339».instNontrivialLimitBlockShiftSet`,
  `Papers.«arxiv-2102.10339».limitBlockShiftSet_ne_univ`,
  `Papers.«arxiv-2102.10339».exists_minimal_meanDim_eq_one_embedsIn_hilbertCubeShift`,
  `Papers.«arxiv-2102.10339».meanDim_subshiftHomeomorph_zpow_D`,
  `Papers.«arxiv-2102.10339».meanDim_blockSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».mulAction_meanDim_blockSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».exists_minimal_meanDim_eq_embedsIn_hilbertCubeShiftFin`:
  nontriviality and properness of the constructed subshifts, the main theorem for
  $[0, 1]^\mathbb{Z}$, and the finite-$D$ generalization for $([0, 1]^D)^\mathbb{Z}$.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`Main result`, lines 28–35, `\label{main}` lines 58–60, lines 70–74):
  `not_dynamicalEmbedsIn_hilbertCubeShift_of_one_lt_meanDim`,
  `exists_minimal_meanDim_eq_one_embedsIn_hilbertCubeShift`,
  `meanDim_subshiftHomeomorph_zpow_D`, `meanDim_blockSubshiftHomeomorph`,
  `mulAction_meanDim_blockSubshiftHomeomorph`,
  `exists_minimal_meanDim_eq_embedsIn_hilbertCubeShiftFin`.
- Section 2 (`Terminologies`, lines 86–97; Remark 2.1, lines 91–93):
  `coveringDim_eq_lim_widimWith`, `dynamicalEmbedsIn_iff_exists_isEmbedding`,
  `meanDim_hilbertCubeShift`, `mulAction_meanDim_hilbertCubeShift`, `meanDim_hilbertCubeShiftFin`,
  `mulAction_meanDim_hilbertCubeShiftFin`, `meanDim_le_of_dynamicalEmbedsIn_hilbertCubeShiftFin`,
  `meanDim_le_one_of_dynamicalEmbedsIn_hilbertCubeShift`,
  `not_dynamicalEmbedsIn_hilbertCubeShiftFin_of_lt_meanDim`.
- Section 3.3 (`Mean dimension of (X, σ)`, Lemma 3.1 / `\label{widimcube}` lines 182–184 and
  lines 188–189):
  `widim_cube_eq`, `dist_le_dynDist_spliceMap`, `widim_blockSet_le_widimWith_subshift`,
  `widim_blockSet_eq_widim_pi_Icc`, `widim_blockSet_ge_wideCard`,
  `exists_scale_index_of_lt_one`, `ofReal_η₂_le_widim_blockSet_div`,
  `ofReal_η₁_le_widimWith_subshift_div`, `ofReal_η₁_le_meanWidimWith_subshift`,
  `one_le_meanDim_subshiftHomeomorph`, `meanDim_subshiftHomeomorph_le_one`,
  `meanDim_subshiftHomeomorph`, `mulAction_meanDim_subshiftHomeomorph`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10339

open Filter Function Set Topology
open scoped ENNReal

/-! ### Sections 1 & 2: Full-shift mean dimension and dynamical embedding bridges -/

section FullShiftsAndEmbeddings

/-- Remark 2.1 (`main.tex` lines 91–93): the Lebesgue covering dimension of a nonempty compact
metrizable space $X$ with compatible metric $\rho$ is recovered as
$\dim(X) = \lim_{\varepsilon \to 0^+} \mathrm{Widim}_\varepsilon(X, \rho)$. -/
theorem coveringDim_eq_lim_widimWith {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    Tendsto (fun ε : ℝ ↦ (Dynamics.widimWith ρ ε : WithBot ℕ∞)) (𝓝[>] 0) (𝓝 (coveringDim X)) :=
  Dynamics.tendsto_widimWith_nhdsGT_zero hρ

/-- Lemma 3.1 (`\label{widimcube}`, `main.tex` lines 182–184): for any $0 < \delta < \tau$ and any
$n \in \mathbb{N}$ (in particular every positive integer $n$),
$\mathrm{Widim}_\delta([0, \tau]^n, d_{\ell^\infty}) = n$. -/
theorem widim_cube_eq {δ τ : ℝ} (hδ : 0 < δ) (hδτ : δ < τ) (n : ℕ) :
    Metric.widim δ (Fin n → Set.Icc (0 : ℝ) τ) = (n : ℕ∞) :=
  Metric.widim_pi_Icc_const hδ hδτ n

/-- For a compact space $X$ and a Hausdorff space $Y$, $(X, f)$ embeds dynamically into $(Y, g)$
if and only if there exists an equivariant topological embedding $\varphi : X \to Y$ intertwining
$f$ and $g$. -/
theorem dynamicalEmbedsIn_iff_exists_isEmbedding {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → X} {g : Y → Y} :
    Dynamics.DynamicalEmbedsIn f g ↔
      ∃ φ : X → Y, Topology.IsEmbedding φ ∧ Function.Semiconj φ f g := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hsemi⟩ := Dynamics.dynamicalEmbedsIn_iff_exists_isClosedEmbedding.mp h
    exact ⟨φ, hφ.isEmbedding, hsemi⟩
  · rintro ⟨φ, hφ, hsemi⟩
    exact Dynamics.dynamicalEmbedsIn_of_continuous_injective_equivariant
      hφ.continuous hφ.injective hsemi

/-- The two-sided shift on the Hilbert cube $[0, 1]^\mathbb{Z}$ has Gromov mean dimension $1$. -/
@[simp]
theorem meanDim_hilbertCubeShift : Dynamics.meanDim ⇑hilbertCubeShift = 1 := by
  rw [hilbertCubeShift_def]
  exact Dynamics.meanDim_twoSidedShift_unitInterval

/-- The `Multiplicative ℤ` shift action induced by `hilbertCubeShift` on $[0, 1]^\mathbb{Z}$ has
Følner open-cover mean dimension $1$. -/
theorem mulAction_meanDim_hilbertCubeShift :
    @MulAction.meanDim (Multiplicative ℤ) (ℤ → unitInterval) _ _
      (Homeomorph.mulActionMultiplicativeInt hilbertCubeShift) = 1 := by
  rw [← Dynamics.meanDim_homeomorph_eq_mulAction_meanDim hilbertCubeShift,
    meanDim_hilbertCubeShift]

/-- For every $D \in \mathbb{N}$, the two-sided shift on $([0, 1]^D)^\mathbb{Z}$ has Gromov mean
dimension $D$. -/
@[simp]
theorem meanDim_hilbertCubeShiftFin (D : ℕ) :
    Dynamics.meanDim ⇑(hilbertCubeShiftFin D) = (D : ℝ≥0∞) := by
  rw [hilbertCubeShiftFin_def]
  exact Dynamics.meanDim_twoSidedShift_pi_unitInterval D

/-- For every $D \in \mathbb{N}$, the `Multiplicative ℤ` shift action induced by
`hilbertCubeShiftFin D` on $([0, 1]^D)^\mathbb{Z}$ has Følner open-cover mean dimension $D$. -/
theorem mulAction_meanDim_hilbertCubeShiftFin (D : ℕ) :
    @MulAction.meanDim (Multiplicative ℤ) (ℤ → Fin D → unitInterval) _ _
      (Homeomorph.mulActionMultiplicativeInt (hilbertCubeShiftFin D)) = (D : ℝ≥0∞) := by
  rw [← Dynamics.meanDim_homeomorph_eq_mulAction_meanDim (hilbertCubeShiftFin D),
    meanDim_hilbertCubeShiftFin]

/-- Any compact dynamical system $(X, T)$ that embeds dynamically into $(([0, 1]^D)^\mathbb{Z},
\sigma)$ has Gromov mean dimension at most $D$. -/
theorem meanDim_le_of_dynamicalEmbedsIn_hilbertCubeShiftFin {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {T : X → X} {D : ℕ}
    (h : Dynamics.DynamicalEmbedsIn T ⇑(hilbertCubeShiftFin D)) :
    Dynamics.meanDim T ≤ (D : ℝ≥0∞) :=
  h.meanDim_le.trans_eq (meanDim_hilbertCubeShiftFin D)

/-- Any compact dynamical system $(X, T)$ that embeds dynamically into $([0, 1]^\mathbb{Z},
\sigma)$ has Gromov mean dimension at most $1$. -/
theorem meanDim_le_one_of_dynamicalEmbedsIn_hilbertCubeShift {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {T : X → X}
    (h : Dynamics.DynamicalEmbedsIn T ⇑hilbertCubeShift) :
    Dynamics.meanDim T ≤ 1 :=
  h.meanDim_le.trans_eq meanDim_hilbertCubeShift

/-- No compact dynamical system $(X, T)$ with $\mathrm{mdim}(X, T) > D$ can embed dynamically into
$(([0, 1]^D)^\mathbb{Z}, \sigma)$. -/
theorem not_dynamicalEmbedsIn_hilbertCubeShiftFin_of_lt_meanDim {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {T : X → X} {D : ℕ} (h : (D : ℝ≥0∞) < Dynamics.meanDim T) :
    ¬ Dynamics.DynamicalEmbedsIn T ⇑(hilbertCubeShiftFin D) :=
  fun hemb ↦ h.not_ge (meanDim_le_of_dynamicalEmbedsIn_hilbertCubeShiftFin hemb)

/-- No compact dynamical system $(X, T)$ with $\mathrm{mdim}(X, T) > 1$ can embed dynamically into
the Hilbert cube shift $([0, 1]^\mathbb{Z}, \sigma)$. -/
theorem not_dynamicalEmbedsIn_hilbertCubeShift_of_one_lt_meanDim {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {T : X → X} (h : 1 < Dynamics.meanDim T) :
    ¬ Dynamics.DynamicalEmbedsIn T ⇑hilbertCubeShift :=
  fun hemb ↦ h.not_ge (meanDim_le_one_of_dynamicalEmbedsIn_hilbertCubeShift hemb)

end FullShiftsAndEmbeddings

/-! ### Section 3.3: Width dimension of $B_k$ and mean dimension of $(X, \sigma)$ -/

section SubshiftMeanDimension

/-- The splicing map $F_k : B_k \to X$ associated with any zero-aligned configuration $z$ is
distance-nondecreasing from the $\ell^\infty$ metric on $B_k$ to the $b_k$-step Bowen–Dinaburg
dynamical metric $d_{b_k}$ on $X$. -/
theorem dist_le_dynDist_spliceMap {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {z : ℤ → unitInterval} (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ)
    (w w' : ↥(blockSet sched hD k)) :
    dist w w' ≤
      Dynamics.dynDist ⇑(subshiftHomeomorph sched hD) (subshiftDist sched hD)
        (blockLen sched hD k) (spliceMap hz k w) (spliceMap hz k w') := by
  rw [Dynamics.dynDist_eq_sup' _ _ (blockLen_pos sched hD k)]
  exact dist_le_sup_range_subshiftDist_iterate_spliceMap hz k w w'

/-- For every scale $\varepsilon \in \mathbb{R}$ and stage $k \in \mathbb{N}$, the $\ell^\infty$
width dimension of the block $B_k$ is bounded above by the $(d_{b_k}, \varepsilon)$-width
dimension of the subshift $X$. -/
theorem widim_blockSet_le_widimWith_subshift (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (k : ℕ) (ε : ℝ) :
    Metric.widim ε ↥(blockSet sched hD k) ≤
      Dynamics.widimWith
        (Dynamics.dynDist ⇑(subshiftHomeomorph sched hD) (subshiftDist sched hD)
          (blockLen sched hD k)) ε := by
  obtain ⟨z, hz⟩ := exists_mem_iInter_zeroAlignedSet sched hD
  exact Dynamics.widimWith_le_of_distanceIncreasing (continuous_spliceMap hz k)
    (dist_le_dynDist_spliceMap hz k)

/-- Isometric invariance of `Metric.widim` between `↥(blockSet sched hD k)` and the ambient real
coordinate box $\prod_{j < b_k} [a_j^{(k)}, b_j^{(k)}]$. -/
theorem widim_blockSet_eq_widim_pi_Icc (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (k : ℕ) (ε : ℝ) :
    Metric.widim ε ↥(blockSet sched hD k) =
      Metric.widim ε (∀ j : Fin (blockLen sched hD k),
        Set.Icc (stepInterval sched hD k j).lo (stepInterval sched hD k j).hi) := by
  let e := blockSetIsometryEquiv sched hD k
  exact le_antisymm
    (Metric.widim_le_of_distanceIncreasing e.continuous fun w w' ↦ (e.dist_eq w w').ge)
    (Metric.widim_le_of_distanceIncreasing e.symm.continuous
      fun u u' ↦ (e.symm.dist_eq u u').ge)

/-- Lower bound on the $\varepsilon$-width dimension of $B_k$ by the number of coordinate intervals
of length at least $1 / 2^{s(s+1)/2}$ whenever $0 < \varepsilon < 1 / 2^{s(s+1)/2}$. -/
theorem widim_blockSet_ge_wideCard (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) {s k : ℕ}
    (hε_lt : ε < (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2)) :
    ((Finset.univ.filter fun j : Fin (blockLen sched hD k) ↦
      (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (stepInterval sched hD k j).len).card : ℕ∞) ≤
      Metric.widim ε ↥(blockSet sched hD k) := by
  rw [widim_blockSet_eq_widim_pi_Icc sched hD k ε]
  simp_rw [ClosedSubinterval.len_def]
  exact Metric.widim_pi_Icc_ge_card (fun j ↦ (stepInterval sched hD k j).lo_le_hi) hε hε_lt

/-- For every $\varepsilon \in (0, 1)$, there exists a nonnegative integer $s$ bracketing
$\varepsilon$ between consecutive dyadic triangular scales:
$1 / 2^{(s+1)(s+2)/2} \le \varepsilon < 1 / 2^{s(s+1)/2}$. -/
theorem exists_scale_index_of_lt_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ s : ℕ, (1 : ℝ) / (2 : ℝ) ^ ((s + 1) * (s + 2) / 2) ≤ ε ∧
      ε < (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) := by
  classical
  let P : ℕ → Prop := fun n ↦ (1 : ℝ) / (2 : ℝ) ^ (n * (n + 1) / 2) ≤ ε
  have hex : ∃ n : ℕ, P n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N + 1, ?_⟩
    have hdiv : N ≤ (N + 1) * (N + 2) / 2 :=
      (Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith)
    have hpow : (1 / ε : ℝ) ≤ (2 : ℝ) ^ ((N + 1) * (N + 2) / 2) :=
      hN.le.trans <| (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ (2 : ℝ) ^ N).trans
        (pow_le_pow_right₀ (by norm_num) hdiv)
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ ((N + 1) * (N + 2) / 2) := by positivity
    rw [show P (N + 1) ↔ (1 : ℝ) / (2 : ℝ) ^ ((N + 1) * (N + 2) / 2) ≤ ε from Iff.rfl,
      div_le_iff₀ hpos_pow]
    have hmul := mul_le_mul_of_nonneg_left hpow hε.le
    rwa [mul_one_div_cancel hε.ne'] at hmul
  have hm : P (Nat.find hex) := Nat.find_spec hex
  have hm_ne : Nat.find hex ≠ 0 := by
    intro hm0
    rw [hm0] at hm
    have hle : (1 : ℝ) ≤ ε := by simpa [P] using hm
    linarith
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hlt : s < Nat.find hex := by omega
  have hnot : ¬ P s := Nat.find_min hex hlt
  rw [hs] at hm
  exact ⟨s, hm, not_le.mp hnot⟩

/-- Normalized block width-dimension lower bound: for $0 < \varepsilon < 1 / 2^{s(s+1)/2}$ and
$s < k$, $\mathrm{widim}_\varepsilon(B_k) / b_k \ge \eta(s, k)$. -/
theorem ofReal_η₂_le_widim_blockSet_div (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) {s k : ℕ} (hsk : s < k)
    (hε_lt : ε < (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2)) :
    ENNReal.ofReal (sched.η₂ s k) ≤
      (Metric.widim ε ↥(blockSet sched hD k)).toENNReal / (blockLen sched hD k : ℝ≥0∞) := by
  let c : ℕ := (Finset.univ.filter fun j : Fin (blockLen sched hD k) ↦
    (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (stepInterval sched hD k j).len).card
  have hb_pos : (0 : ℝ) < (blockLen sched hD k : ℝ) :=
    Nat.cast_pos.mpr (blockLen_pos sched hD k)
  have hc_le : (c : ℝ≥0∞) ≤ (Metric.widim ε ↥(blockSet sched hD k)).toENNReal := by
    rw [← ENat.toENNReal_coe]
    exact ENat.toENNReal_mono (widim_blockSet_ge_wideCard sched hD hε hε_lt)
  calc ENNReal.ofReal (sched.η₂ s k)
      ≤ ENNReal.ofReal ((c : ℝ) / (blockLen sched hD k : ℝ)) :=
        ENNReal.ofReal_le_ofReal (wideInterval_proportion_ge sched hD hsk)
    _ = (c : ℝ≥0∞) / (blockLen sched hD k : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos hb_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ (Metric.widim ε ↥(blockSet sched hD k)).toENNReal / (blockLen sched hD k : ℝ≥0∞) :=
        ENNReal.div_le_div_right hc_le _

/-- Subshift dynamical width-dimension ratio bound along $b_k$: for $0 < \varepsilon <
1 / 2^{s(s+1)/2}$ and $s < k$, $\mathrm{widim}_\varepsilon(X, d_{b_k}) / b_k \ge \eta(s)$. -/
theorem ofReal_η₁_le_widimWith_subshift_div (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) {s k : ℕ} (hsk : s < k)
    (hε_lt : ε < (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2)) :
    ENNReal.ofReal (sched.η₁ s) ≤
      (Dynamics.widimWith
        (Dynamics.dynDist ⇑(subshiftHomeomorph sched hD) (subshiftDist sched hD)
          (blockLen sched hD k)) ε).toENNReal / (blockLen sched hD k : ℝ≥0∞) :=
  (ENNReal.ofReal_le_ofReal (sched.η₁_lt_η₂ hsk).le).trans <|
    (ofReal_η₂_le_widim_blockSet_div sched hD hε hsk hε_lt).trans <|
      ENNReal.div_le_div_right
        (ENat.toENNReal_mono (widim_blockSet_le_widimWith_subshift sched hD k ε)) _

/-- Passing to $k \to +\infty$ along the strictly increasing subsequence $b_k$, for every
$0 < \varepsilon < 1 / 2^{s(s+1)/2}$ the scale-$\varepsilon$ mean width dimension of $(X, \sigma)$
is bounded below by $\eta(s)$. -/
theorem ofReal_η₁_le_meanWidimWith_subshift (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) {s : ℕ}
    (hε_lt : ε < (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2)) :
    ENNReal.ofReal (sched.η₁ s) ≤
      Dynamics.meanWidimWith ⇑(subshiftHomeomorph sched hD) (subshiftDist sched hD) ε := by
  refine Dynamics.le_meanWidimWith_of_subseq (isCompatibleMetric_subshiftDist sched hD)
    (subshiftHomeomorph sched hD).continuous hε (strictMono_blockLen sched hD).tendsto_atTop ?_
  filter_upwards [eventually_gt_atTop s] with k hsk
    using ofReal_η₁_le_widimWith_subshift_div sched hD hε hsk hε_lt

/-- Passing to $s \to +\infty$ as $\varepsilon \to 0^+$, the Gromov mean dimension of the
constructed Hilbert-cube subshift $(X, \sigma)$ is at least $1$. -/
theorem one_le_meanDim_subshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    1 ≤ Dynamics.meanDim ⇑(subshiftHomeomorph sched hD) := by
  refine le_of_forall_lt fun r hr ↦ ?_
  have htend : Tendsto (fun s : ℕ ↦ ENNReal.ofReal (sched.η₁ s)) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp sched.tendsto_η₁
  obtain ⟨S, hS⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hr))
  let M : ℕ := (S + 1) * (S + 2) / 2
  let ε : ℝ := (1 : ℝ) / (2 : ℝ) ^ (M + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_M : ε < (1 : ℝ) / (2 : ℝ) ^ M :=
    one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self M))
  have hε_lt_one : ε < 1 :=
    hε_lt_M.trans_le ((div_le_one (by positivity)).mpr
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  obtain ⟨s, hs_lo, hs_hi⟩ := exists_scale_index_of_lt_one hε_pos hε_lt_one
  have hS_le_s : S ≤ s := by
    by_contra hlt
    have htri_le : (s + 1) * (s + 2) / 2 ≤ M :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    have hle_div : (1 : ℝ) / (2 : ℝ) ^ M ≤ (1 : ℝ) / (2 : ℝ) ^ ((s + 1) * (s + 2) / 2) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) htri_le)
    linarith
  exact (hS s hS_le_s).trans_le
    ((ofReal_η₁_le_meanWidimWith_subshift sched hD hε_pos hs_hi).trans
      (Dynamics.le_meanDim_of_isCompatibleMetric (isCompatibleMetric_subshiftDist sched hD)
        hε_pos))

/-- Because $(X, \sigma)$ embeds dynamically into $([0, 1]^\mathbb{Z}, \sigma)$, its Gromov mean
dimension is at most $1$. -/
theorem meanDim_subshiftHomeomorph_le_one (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Dynamics.meanDim ⇑(subshiftHomeomorph sched hD) ≤ 1 :=
  meanDim_le_one_of_dynamicalEmbedsIn_hilbertCubeShift
    (dynamicalEmbedsIn_hilbertCubeShift sched hD)

/-- The minimal Hilbert-cube subshift $(X, \sigma)$ has Gromov mean dimension equal to $1$. -/
@[simp]
theorem meanDim_subshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Dynamics.meanDim ⇑(subshiftHomeomorph sched hD) = 1 :=
  le_antisymm (meanDim_subshiftHomeomorph_le_one sched hD)
    (one_le_meanDim_subshiftHomeomorph sched hD)

/-- The `Multiplicative ℤ` action induced by `subshiftHomeomorph sched hD` on $X$ has Følner
open-cover mean dimension equal to $1$. -/
theorem mulAction_meanDim_subshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    @MulAction.meanDim (Multiplicative ℤ) ↥(limitShiftSet sched hD) _ _
      (Homeomorph.mulActionMultiplicativeInt (subshiftHomeomorph sched hD)) = 1 := by
  have : TopologicalSpace.MetrizableSpace ↥(limitShiftSet sched hD) :=
    (isCompatibleMetric_subshiftDist sched hD).metrizableSpace
  rw [← Dynamics.meanDim_homeomorph_eq_mulAction_meanDim (subshiftHomeomorph sched hD),
    meanDim_subshiftHomeomorph]

end SubshiftMeanDimension

/-! ### Intended-domain non-degeneracy, main theorem, and finite-$D$ generalization -/

section MainTheoremAndFiniteD

private lemma nontrivial_of_meanDim_ne_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (h : Dynamics.meanDim T ≠ 0) : Nontrivial X := by
  by_contra hnot
  have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnot
  have hcov : coveringDim X < ⊤ :=
    (coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton X)).trans_lt
      (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 0))
  exact h (Dynamics.meanDim_eq_zero_of_coveringDim_lt_top hcov)

/-- Nontriviality of the limit subshift `↥(limitShiftSet sched hD)` (its Gromov mean dimension is
$1 > 0$, whereas every subsingleton space has mean dimension $0$). -/
instance instNontrivialLimitShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Nontrivial ↥(limitShiftSet sched hD) :=
  nontrivial_of_meanDim_ne_zero (T := ⇑(subshiftHomeomorph sched hD)) (by simp)

/-- Properness of the minimal subshift $X \subsetneq [0, 1]^\mathbb{Z}$: `limitShiftSet sched hD`
is strictly smaller than `Set.univ` because $[0, 1]^\mathbb{Z}$ contains shift fixed points whereas
$(X, \sigma)$ is minimal and nontrivial. -/
theorem limitShiftSet_ne_univ (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    limitShiftSet sched hD ≠ Set.univ := by
  intro huniv
  let c : ℤ → unitInterval := fun _ ↦ 0
  let x₀ : ↥(limitShiftSet sched hD) := ⟨c, huniv.symm ▸ Set.mem_univ c⟩
  have horb : (Set.range fun n : ℤ ↦ ((subshiftHomeomorph sched hD) ^ n) x₀) ⊆ {x₀} := by
    rintro _ ⟨n, rfl⟩
    have hval : (((subshiftHomeomorph sched hD) ^ n) x₀).1 = x₀.1 := by
      ext m
      simp [coe_subshiftHomeomorph_zpow, x₀, c]
    exact Set.mem_singleton_iff.mpr (Subtype.ext hval)
  have hcl : (Set.univ : Set ↥(limitShiftSet sched hD)) ⊆ {x₀} := by
    rw [← (dense_orbit_subshiftHomeomorph sched hD x₀).closure_eq]
    exact closure_minimal horb isClosed_singleton
  obtain ⟨y, hy⟩ := exists_ne x₀
  exact hy (Set.mem_singleton_iff.mp (hcl (Set.mem_univ y)))

/-- Nontriviality of the $D$-block subshift `↥(limitBlockShiftSet sched hD)`. -/
instance instNontrivialLimitBlockShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Nontrivial ↥(limitBlockShiftSet sched hD) :=
  (limitBlockConjugacy sched hD).injective.nontrivial

/-- Properness of the $D$-block minimal subshift $X^{(D)} \subsetneq ([0, 1]^D)^\mathbb{Z}$. -/
theorem limitBlockShiftSet_ne_univ (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    limitBlockShiftSet sched hD ≠ Set.univ := by
  intro huniv
  refine limitShiftSet_ne_univ sched hD (Set.eq_univ_of_forall fun x ↦ ?_)
  have hmem : hilbertCubeBlockHomeomorph hD x ∈ limitBlockShiftSet sched hD :=
    huniv.symm ▸ Set.mem_univ _
  simpa using mem_limitBlockShiftSet_iff.mp hmem

/-- There exists a nonempty compact metrizable minimal topological dynamical system $(X, T)$ of
Gromov mean dimension equal to $1$ that embeds dynamically into the two-sided shift on the Hilbert
cube $[0, 1]^\mathbb{Z}$. -/
theorem exists_minimal_meanDim_eq_one_embedsIn_hilbertCubeShift :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      (∀ x : X, Dense (Set.range fun n : ℤ ↦ (T ^ n) x)) ∧
      Dynamics.meanDim (⇑T) = 1 ∧
      Dynamics.DynamicalEmbedsIn (⇑T) ⇑hilbertCubeShift :=
  ⟨↥(limitShiftSet defaultEtaSchedule zero_lt_one), inferInstance, inferInstance,
    (isCompatibleMetric_subshiftDist defaultEtaSchedule zero_lt_one).metrizableSpace,
    inferInstance, subshiftHomeomorph defaultEtaSchedule zero_lt_one,
    dense_orbit_subshiftHomeomorph defaultEtaSchedule zero_lt_one,
    meanDim_subshiftHomeomorph defaultEtaSchedule zero_lt_one,
    dynamicalEmbedsIn_hilbertCubeShift defaultEtaSchedule zero_lt_one⟩

/-- For every positive integer $D$, the $D$-th iterate $(X, \sigma^D)$ of the constructed subshift
has Gromov mean dimension equal to $D$. -/
theorem meanDim_subshiftHomeomorph_zpow_D (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Dynamics.meanDim ⇑((subshiftHomeomorph sched hD) ^ (D : ℤ)) = (D : ℝ≥0∞) := by
  have : TopologicalSpace.MetrizableSpace ↥(limitShiftSet sched hD) :=
    (isCompatibleMetric_subshiftDist sched hD).metrizableSpace
  rw [Dynamics.meanDim_homeomorph_zpow, Int.natAbs_natCast, meanDim_subshiftHomeomorph, mul_one]

/-- For every positive integer $D$, the minimal subshift $(X^{(D)}, \sigma)$ of
$([0, 1]^D)^\mathbb{Z}$ has Gromov mean dimension equal to $D$. -/
@[simp]
theorem meanDim_blockSubshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Dynamics.meanDim ⇑(blockSubshiftHomeomorph sched hD) = (D : ℝ≥0∞) := by
  have hconj : Dynamics.IsTopologicallyConjugate
      ⇑((subshiftHomeomorph sched hD) ^ (D : ℤ)) ⇑(blockSubshiftHomeomorph sched hD) :=
    Dynamics.isTopologicallyConjugate_iff.mpr
      ⟨limitBlockConjugacy sched hD, isTopologicalConjugacy_limitBlockConjugacy sched hD⟩
  rw [← hconj.meanDim_eq, meanDim_subshiftHomeomorph_zpow_D]

/-- For every positive integer $D$, the `Multiplicative ℤ` action induced by
`blockSubshiftHomeomorph sched hD` on $X^{(D)}$ has Følner open-cover mean dimension equal to
$D$. -/
theorem mulAction_meanDim_blockSubshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    @MulAction.meanDim (Multiplicative ℤ) ↥(limitBlockShiftSet sched hD) _ _
      (Homeomorph.mulActionMultiplicativeInt (blockSubshiftHomeomorph sched hD)) =
      (D : ℝ≥0∞) := by
  have : TopologicalSpace.MetrizableSpace ↥(limitBlockShiftSet sched hD) :=
    ((isCompatibleMetric_subshiftDist sched hD).comap
      (limitBlockConjugacy sched hD).symm.isEmbedding).metrizableSpace
  rw [← Dynamics.meanDim_homeomorph_eq_mulAction_meanDim (blockSubshiftHomeomorph sched hD),
    meanDim_blockSubshiftHomeomorph]

/-- For every positive integer $D$, there exists a nonempty compact metrizable minimal topological
dynamical system $(X, T)$ of Gromov mean dimension equal to $D$ that embeds dynamically into the
two-sided shift on $([0, 1]^D)^\mathbb{Z}$. -/
theorem exists_minimal_meanDim_eq_embedsIn_hilbertCubeShiftFin {D : ℕ} (hD : 0 < D) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      (∀ x : X, Dense (Set.range fun n : ℤ ↦ (T ^ n) x)) ∧
      Dynamics.meanDim (⇑T) = (D : ℝ≥0∞) ∧
      Dynamics.DynamicalEmbedsIn (⇑T) ⇑(hilbertCubeShiftFin D) :=
  ⟨↥(limitBlockShiftSet defaultEtaSchedule hD), inferInstance, inferInstance,
    ((isCompatibleMetric_subshiftDist defaultEtaSchedule hD).comap
      (limitBlockConjugacy defaultEtaSchedule hD).symm.isEmbedding).metrizableSpace,
    inferInstance, blockSubshiftHomeomorph defaultEtaSchedule hD,
    dense_orbit_blockSubshiftHomeomorph defaultEtaSchedule hD,
    meanDim_blockSubshiftHomeomorph defaultEtaSchedule hD,
    dynamicalEmbedsIn_blockSubshift_hilbertCubeShiftFin defaultEtaSchedule hD⟩

end MainTheoremAndFiniteD

end Papers.arxiv_2102_10339
