module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Probability.MixingCutoff.Basic
public import PaperLib.Probability.MixingCutoff.ExpanderCutoff
public import Papers.arxiv_2102_05279.LowerBound
public import Papers.arxiv_2102_05279.UpperBound

/-!
# Main Cutoff Phenomenon, Window Size, Hypercube Specialization, and Phase Transition

This module completes the formalization of Heejune Kim, *Cutoff phenomenon of the Glauber dynamics
for the Ising model on complete multipartite graphs in the high temperature regime*
(`arXiv:2102.05279`), assembling the pre-cutoff lower bound (`LowerBound`) and post-cutoff upper
bound (`UpperBound`) into the main cutoff theorem, mixing-time equivalence, linear $O(n)$ window,
the $m = 1$ lazy hypercube specialization, the low-temperature slow-mixing re-export, and a
non-uniform $K_{n/3, 2n/3}$ joint non-vacuity witness covering both phases.

## Main declarations

- **Exact block-size realization and mixing-time bridge**:
  `canonicalSizes_eq_of_mul_eq`, `glauberMixingTime_eq_profileMixingTime`,
  `glauberMaxTvDist_antitone_all`, `tendsto_cutoffTime_atTop`, `tendsto_natCast_div_cutoffTime`.
- **Main cutoff theorems (Theorem 1.1)**:
  `hasCutoff_glauberMaxTvDist`, `hasCutoff_glauberMaxTvDist_of_lt_betaCr`,
  `tendsto_glauberMixingTime_div_cutoffTime`, `tendsto_glauberMixingTime_div_one_sub`,
  `cutoff_window_linear`, `cutoff_window_linear_of_lt_betaCr`,
  `hasCutoff_glauberMaxTvDist_of_partProp_eq`,
  `hasCutoff_glauberMaxTvDist_of_partProp_eq_of_lt_betaCr`,
  `tendsto_glauberMixingTime_div_cutoffTime_of_partProp_eq`,
  `tendsto_glauberMixingTime_div_one_sub_of_partProp_eq`,
  `cutoff_window_linear_of_partProp_eq`, `cutoff_window_linear_of_partProp_eq_of_lt_betaCr`.
- **Single-part ($m = 1$) lazy hypercube specialization**:
  `hypercubeVertexEquiv`, `hypercubeConfigEquiv`, `multipartiteCoupling_finOne_eq_zero`,
  `gibbsVec_finOne_eq_uniform`, `glauberMatrix_finOne_eq_lazyHypercube`,
  `glauberMaxTvDist_finOne_eq_lazyHypercube`, `glauberMixingTime_finOne_eq_lazyHypercube`,
  `hasCutoff_glauberMaxTvDist_one`, `hasCutoff_lazyHypercube`,
  `cutoff_window_linear_one`, `cutoff_window_linear_lazyHypercube`.
- **Low-temperature phase and joint non-vacuity witnesses**:
  `exists_exp_le_glauberMixingTime_lowTemp`,
  `exists_exp_le_glauberMixingTime_lowTemp_quarter`,
  `exists_exp_le_glauberMixingTime_lowTemp_of_partProp_eq`,
  `exists_exp_le_glauberMixingTime_lowTemp_quarter_of_partProp_eq`,
  `invBetaCr_finTwo`, `betaCr_finTwo`, `exists_joint_highTemp_and_lowTemp_witness`,
  `exists_exact_bipartite_highTemp_and_lowTemp_witness`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Section `\label{subsection 1.2}` (cutoff definition & mixing-time ratio):
  `glauberMixingTime_eq_profileMixingTime`, `tendsto_glauberMixingTime_div_one_sub`,
  `cutoff_window_linear`.
- Section 1.4 (`np_i \in \mathbb{N}` realization): `canonicalSizes_eq_of_mul_eq`,
  `hasCutoff_glauberMaxTvDist_of_partProp_eq`,
  `hasCutoff_glauberMaxTvDist_of_partProp_eq_of_lt_betaCr`,
  `tendsto_glauberMixingTime_div_cutoffTime_of_partProp_eq`,
  `tendsto_glauberMixingTime_div_one_sub_of_partProp_eq`,
  `cutoff_window_linear_of_partProp_eq`, `cutoff_window_linear_of_partProp_eq_of_lt_betaCr`.
- Main result (Theorem 1.1): `hasCutoff_glauberMaxTvDist`,
  `hasCutoff_glauberMaxTvDist_of_lt_betaCr`, `tendsto_glauberMixingTime_div_cutoffTime`,
  `cutoff_window_linear`, `cutoff_window_linear_of_lt_betaCr`.
- Theorem `\thlabel{lowtempresult}`: `exists_exp_le_glauberMixingTime_lowTemp`,
  `exists_exp_le_glauberMixingTime_lowTemp_quarter`,
  `exists_exp_le_glauberMixingTime_lowTemp_of_partProp_eq`,
  `exists_exp_le_glauberMixingTime_lowTemp_quarter_of_partProp_eq`.
- Single-block hypercube remark (lines 220–221): `glauberMatrix_finOne_eq_lazyHypercube`,
  `glauberMaxTvDist_finOne_eq_lazyHypercube`, `glauberMixingTime_finOne_eq_lazyHypercube`,
  `hasCutoff_glauberMaxTvDist_one`, `hasCutoff_lazyHypercube`,
  `cutoff_window_linear_one`, `cutoff_window_linear_lazyHypercube`.

## Source notes

None. (See `Contraction` and `CoordChain` for the two intermediate-lemma statement discrepancies
repaired upstream.)
-/

public section

namespace Papers.arxiv_2102_05279

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Exact integer realization, profile bridges, and cutoff-time asymptotics -/

section CutoffPrelims

/-- Whenever `sizes : Fin m → ℕ` realizes `n * p i` identically as integers (`∑ i, p i = 1`),
`canonicalSizes p n` coincides pointwise with `sizes`. -/
theorem canonicalSizes_eq_of_mul_eq {m : ℕ} {p : Fin m → ℝ}
    (hp_sum : ∑ i : Fin m, p i = 1) {n : ℕ}
    {sizes : Fin m → ℕ} (h : ∀ i : Fin m, (sizes i : ℝ) = (n : ℝ) * p i) :
    canonicalSizes p n = sizes := by
  ext i
  rw [canonicalSizes_def]
  split_ifs with hi
  · rw [← h i, Nat.floor_natCast]
  · have htot : ∑ j : Fin m, sizes j = n := by
      have hr : ((∑ j : Fin m, sizes j : ℕ) : ℝ) = (n : ℝ) := by
        rw [Nat.cast_sum]
        calc ∑ j : Fin m, (sizes j : ℝ) = ∑ j : Fin m, (n : ℝ) * p j :=
              Finset.sum_congr rfl fun j _ ↦ h j
          _ = (n : ℝ) * ∑ j : Fin m, p j := (Finset.mul_sum _ _ _).symm
          _ = (n : ℝ) := by rw [hp_sum, mul_one]
      exact_mod_cast hr
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]
      have hi_eq : i.1 = m - 1 := by have := i.2; omega
      have hj := j.2
      omega
    have hfloor_eq :
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m), ⌊(n : ℝ) * p j⌋₊ =
          ∑ j ∈ Finset.univ.erase i, sizes j := by
      rw [hfilt]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← h j, Nat.floor_natCast]
    rw [hfloor_eq]
    have hsplit := Finset.add_sum_erase Finset.univ sizes (Finset.mem_univ i)
    omega

/-- `glauberMixingTime sizes β ε` is definitionally equal to the canonical
`ProbabilityTheory.profileMixingTime` of `glauberMaxTvDist sizes β`. -/
theorem glauberMixingTime_eq_profileMixingTime {m : ℕ} (sizes : Fin m → ℕ) (β ε : ℝ) :
    glauberMixingTime sizes β ε = profileMixingTime (glauberMaxTvDist sizes β) ε := rfl

private lemma glauberMaxTvDist_eq_zero_of_totalVertices_eq_zero {m : ℕ} {sizes : Fin m → ℕ}
    (h0 : totalVertices sizes = 0) (β : ℝ) (t : ℕ) : glauberMaxTvDist sizes β t = 0 := by
  have hE : IsEmpty (MultipartiteVertex sizes) :=
    Fintype.card_eq_zero_iff.mp (by rw [card_multipartiteVertex, h0])
  have hsub : Subsingleton (Config sizes) := ⟨fun σ τ ↦ funext fun u ↦ (hE.false u).elim⟩
  have hP1 : glauberMatrix sizes β = 1 := by
    ext σ τ
    rw [glauberMatrix_def, Matrix.uniformizedChain_apply, h0, Nat.cast_zero, _root_.inv_zero,
      zero_mul, add_zero]
  rw [glauberMaxTvDist_def]
  have hle0 : (glauberMatrix sizes β).maxTvDist (gibbsVec sizes β) t ≤ 0 := by
    refine Matrix.maxTvDist_le_of_forall le_rfl fun ν hν ↦ ?_
    rw [hP1, one_pow, Matrix.vecMul_one]
    have hEq : ν = gibbsVec sizes β := by
      ext σ
      have h1 := hν.sum_eq_one
      have h2 := (isProbDist_gibbsVec sizes β).sum_eq_one
      rw [Finset.sum_eq_single σ (fun τ _ hne ↦ absurd (Subsingleton.elim τ σ) hne)
        (fun h ↦ (h (Finset.mem_univ σ)).elim)] at h1 h2
      exact h1.trans h2.symm
    rw [hEq, tvDistVec_self]
  exact le_antisymm hle0 (Matrix.maxTvDist_nonneg _ _ t)

/-- `glauberMaxTvDist sizes β` is antitone in time `t` for every block-size vector `sizes`
(including the degenerate empty-vertex case `totalVertices sizes = 0`). -/
theorem glauberMaxTvDist_antitone_all {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    Antitone (glauberMaxTvDist sizes β) := by
  by_cases hn : 0 < totalVertices sizes
  · exact glauberMaxTvDist_antitone hn β
  · intro s t _
    have h0 : totalVertices sizes = 0 := Nat.eq_zero_of_not_pos hn
    rw [glauberMaxTvDist_eq_zero_of_totalVertices_eq_zero h0,
      glauberMaxTvDist_eq_zero_of_totalVertices_eq_zero h0]

/-- Divergence of the cutoff time scale `cutoffTime p β n → ∞` whenever `0 < upsilon p β`. -/
theorem tendsto_cutoffTime_atTop {m : ℕ} {p : Fin m → ℝ} {β : ℝ} (hυ : 0 < upsilon p β) :
    Tendsto (cutoffTime p β) atTop atTop := by
  have hc : 0 < (1 / (2 * upsilon p β)) := by positivity
  have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hscaled := hprod.const_mul_atTop hc
  refine hscaled.congr fun n ↦ ?_
  rw [cutoffTime_def]; ring

/-- The linear window `w_n = n` is negligible relative to `cutoffTime p β n`:
`n / cutoffTime p β n → 0` whenever `0 < upsilon p β`. -/
theorem tendsto_natCast_div_cutoffTime {m : ℕ} {p : Fin m → ℝ} {β : ℝ} (hυ : 0 < upsilon p β) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / cutoffTime p β n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (2 * upsilon p β) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [cutoffTime_def]
  field_simp [hn_pos.ne', hlog_pos.ne', hυ.ne']

end CutoffPrelims

/-! ### 2. Main Cutoff Theorem, Mixing-Time Ratios, and Linear $O(n)$ Window -/

section MainCutoff

/-- **Main result (Theorem 1.1, unified across `m ≥ 1`)**: for `0 < m`, strictly positive block
proportions `p` summing to `1`, `0 ≤ β`, and `(β : WithTop ℝ) < betaCrTop p`, the Glauber
dynamics on `canonicalSizes p n` exhibits a cutoff at `cutoffTime p β`. -/
theorem hasCutoff_glauberMaxTvDist {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : (β : WithTop ℝ) < betaCrTop p) :
    HasCutoff (fun n t ↦ glauberMaxTvDist (canonicalSizes p n) β t) (cutoffTime p β) := by
  have hυ : 0 < upsilon p β := (upsilon_pos_iff_lt_betaCrTop hm hp β).mpr hβ_lt
  refine ⟨tendsto_cutoffTime_atTop hυ, fun ε hε0 _ ↦ ?_, fun ε hε0 _ ↦ ?_⟩
  · exact tendsto_glauberMaxTvDist_one_add_mul hm hp hp_sum hβ hυ hε0
  · exact tendsto_glauberMaxTvDist_one_sub_mul hm hp hp_sum hβ hυ hε0

/-- **Main result (Theorem 1.1, explicit `2 ≤ m` critical temperature form)**:
for `2 ≤ m`, strictly positive `p` summing to `1`, and `0 ≤ β < betaCr p`, the Glauber dynamics
exhibits a cutoff at $\frac{1}{2(1 - \beta / \beta_{\mathrm{cr}})} n \ln n$. -/
theorem hasCutoff_glauberMaxTvDist_of_lt_betaCr {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : β < betaCr p) :
    HasCutoff (fun n t ↦ glauberMaxTvDist (canonicalSizes p n) β t)
      (fun (n : ℕ) ↦ (1 / (2 * (1 - β / betaCr p))) * (n : ℝ) * Real.log (n : ℝ)) := by
  have hcut := hasCutoff_glauberMaxTvDist (by omega) hp hp_sum hβ
    (by rw [betaCrTop_of_two_le hm p, WithTop.coe_lt_coe]; exact hβ_lt)
  have heq : cutoffTime p β =
      fun (n : ℕ) ↦ (1 / (2 * (1 - β / betaCr p))) * (n : ℝ) * Real.log (n : ℝ) :=
    funext fun n ↦ cutoffTime_eq_betaCr hm hp β n
  rwa [heq] at hcut

/-- Asymptotic mixing-time equivalence `t_mix(ε) / cutoffTime p β n → 1` for every `ε ∈ (0, 1)`
in the high-temperature regime. -/
theorem tendsto_glauberMixingTime_div_cutoffTime {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : (β : WithTop ℝ) < betaCrTop p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦
      (glauberMixingTime (canonicalSizes p n) β ε : ℝ) / cutoffTime p β n) atTop (𝓝 1) := by
  simpa only [glauberMixingTime_eq_profileMixingTime] using
    (hasCutoff_glauberMaxTvDist hm hp hp_sum hβ hβ_lt).tendsto_profileMixingTime_div
      (fun n ↦ glauberMaxTvDist_antitone_all (canonicalSizes p n) β) hε0 hε1

/-- **Cutoff mixing-time ratio characterization** (`main.tex` line 179):
for every `ε ∈ (0, 1 / 2)` in the high-temperature regime,
`t_mix^{(n)}(ε) / t_mix^{(n)}(1 - ε) → 1` as `n → ∞`. -/
theorem tendsto_glauberMixingTime_div_one_sub {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : (β : WithTop ℝ) < betaCrTop p) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦
      (glauberMixingTime (canonicalSizes p n) β ε : ℝ) /
        (glauberMixingTime (canonicalSizes p n) β (1 - ε) : ℝ)) atTop (𝓝 1) := by
  have hε1 : ε < 1 := by linarith
  have h1m0 : 0 < 1 - ε := by linarith
  have h1m1 : 1 - ε < 1 := by linarith
  have hnum := tendsto_glauberMixingTime_div_cutoffTime hm hp hp_sum hβ hβ_lt hε0 hε1
  have hden := tendsto_glauberMixingTime_div_cutoffTime hm hp hp_sum hβ hβ_lt h1m0 h1m1
  have hdiv : Tendsto (fun n : ℕ ↦
      ((glauberMixingTime (canonicalSizes p n) β ε : ℝ) / cutoffTime p β n) /
        ((glauberMixingTime (canonicalSizes p n) β (1 - ε) : ℝ) / cutoffTime p β n))
      atTop (𝓝 (1 / 1)) := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  have hυ : 0 < upsilon p β := (upsilon_pos_iff_lt_betaCrTop hm hp β).mpr hβ_lt
  refine hdiv.congr' ?_
  filter_upwards [(tendsto_cutoffTime_atTop hυ).eventually (eventually_gt_atTop 0)] with n htn
  field_simp [htn.ne']

/-- **Linear $O(n)$ cutoff window** (`main.tex` lines 180–182 and Theorem 1.1):
$n = o(t_n)$, $\lim_{\gamma \to \infty} \liminf_n d_n(\lfloor t_n - \gamma n \rfloor) = 1$, and
$\lim_{\gamma \to \infty} \limsup_n d_n(\lfloor t_n + \gamma n \rfloor) = 0$. -/
theorem cutoff_window_linear {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : (β : WithTop ℝ) < betaCrTop p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / cutoffTime p β n) atTop (𝓝 0) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.liminf (fun n : ℕ ↦
          glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊) atTop)
        atTop (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦
          glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊) atTop)
        atTop (𝓝 0) := by
  have hυ : 0 < upsilon p β := (upsilon_pos_iff_lt_betaCrTop hm hp β).mpr hβ_lt
  exact ⟨tendsto_natCast_div_cutoffTime hυ,
    tendsto_liminf_glauberMaxTvDist_sub hm hp hp_sum hβ hυ,
    tendsto_limsup_glauberMaxTvDist_add hm hp hp_sum hβ hυ⟩

/-- **Linear $O(n)$ cutoff window (Theorem 1.1, explicit `2 ≤ m` critical temperature form)**:
for `2 ≤ m`, strictly positive `p` summing to `1`, and `0 ≤ β < betaCr p`, the Glauber dynamics
exhibits a linear $O(n)$ cutoff window around
$\frac{1}{2(1 - \beta / \beta_{\mathrm{cr}})} n \ln n$. -/
theorem cutoff_window_linear_of_lt_betaCr {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : β < betaCr p) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) / ((1 / (2 * (1 - β / betaCr p))) * (n : ℝ) * Real.log (n : ℝ)))
        atTop (𝓝 0) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.liminf (fun n : ℕ ↦
          glauberMaxTvDist (canonicalSizes p n) β
            ⌊(1 / (2 * (1 - β / betaCr p))) * (n : ℝ) * Real.log (n : ℝ) -
              γ * (n : ℝ)⌋₊) atTop)
        atTop (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦
          glauberMaxTvDist (canonicalSizes p n) β
            ⌊(1 / (2 * (1 - β / betaCr p))) * (n : ℝ) * Real.log (n : ℝ) +
              γ * (n : ℝ)⌋₊) atTop)
        atTop (𝓝 0) := by
  have hw := cutoff_window_linear (by omega) hp hp_sum hβ
    (by rw [betaCrTop_of_two_le hm p, WithTop.coe_lt_coe]; exact hβ_lt)
  have heq : cutoffTime p β =
      fun (n : ℕ) ↦ (1 / (2 * (1 - β / betaCr p))) * (n : ℝ) * Real.log (n : ℝ) :=
    funext fun n ↦ cutoffTime_eq_betaCr hm hp β n
  rwa [heq] at hw

/-- **Exact-proportion sequence cutoff** (`K_{n p_1, ..., n p_m}` when `n_r p_i ∈ ℕ`):
for any sequence `sizes : ℕ → Fin m → ℕ` with exact block proportions `partProp (sizes r) = p` and
`totalVertices (sizes r) → ∞`, the dynamics exhibits a cutoff at `cutoffTime p β (totalVertices
(sizes r))`. -/
theorem hasCutoff_glauberMaxTvDist_of_partProp_eq {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : (β : WithTop ℝ) < betaCrTop p) {sizes : ℕ → Fin m → ℕ}
    (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop) :
    HasCutoff (fun r t ↦ glauberMaxTvDist (sizes r) β t)
      (fun r ↦ cutoffTime p β (totalVertices (sizes r))) := by
  have hcanon : ∀ᶠ r in atTop, canonicalSizes p (totalVertices (sizes r)) = sizes r := by
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with r hr
    refine canonicalSizes_eq_of_mul_eq hp_sum fun i ↦ ?_
    rw [← congrFun (hprop r) i, totalVertices_mul_partProp hr i]
  have hc := hasCutoff_glauberMaxTvDist hm hp hp_sum hβ hβ_lt
  refine ⟨hc.tendsto_atTop.comp hn_tendsto, fun ε hε0 hε1 ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
  · refine ((hc.tendsto_upper hε0 hε1).comp hn_tendsto).congr' ?_
    filter_upwards [hcanon] with r hr
    simp only [Function.comp_apply, hr]
  · refine ((hc.tendsto_lower hε0 hε1).comp hn_tendsto).congr' ?_
    filter_upwards [hcanon] with r hr
    simp only [Function.comp_apply, hr]

/-- Asymptotic mixing-time equivalence `t_mix(ε) / cutoffTime p β (totalVertices (sizes r)) → 1`
for every `ε ∈ (0, 1)` along any exact-proportion sequence `sizes` with `partProp (sizes r) = p` and
`totalVertices (sizes r) → ∞`. -/
theorem tendsto_glauberMixingTime_div_cutoffTime_of_partProp_eq {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : (β : WithTop ℝ) < betaCrTop p) {sizes : ℕ → Fin m → ℕ}
    (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun r : ℕ ↦
      (glauberMixingTime (sizes r) β ε : ℝ) / cutoffTime p β (totalVertices (sizes r)))
      atTop (𝓝 1) := by
  have hc := hasCutoff_glauberMaxTvDist_of_partProp_eq hm hp hp_sum hβ hβ_lt hprop hn_tendsto
  have hd : ∀ r, Antitone (glauberMaxTvDist (sizes r) β) :=
    fun r ↦ glauberMaxTvDist_antitone_all (sizes r) β
  simpa only [glauberMixingTime_eq_profileMixingTime] using
    hc.tendsto_profileMixingTime_div hd hε0 hε1

/-- Mixing-time ratio `t_mix(ε) / t_mix(1 - ε) → 1` along any exact-proportion sequence `sizes`
with `partProp (sizes r) = p` and `totalVertices (sizes r) → ∞`. -/
theorem tendsto_glauberMixingTime_div_one_sub_of_partProp_eq {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : (β : WithTop ℝ) < betaCrTop p) {sizes : ℕ → Fin m → ℕ}
    (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    Tendsto (fun r : ℕ ↦
      (glauberMixingTime (sizes r) β ε : ℝ) /
        (glauberMixingTime (sizes r) β (1 - ε) : ℝ)) atTop (𝓝 1) := by
  have hc := hasCutoff_glauberMaxTvDist_of_partProp_eq hm hp hp_sum hβ hβ_lt hprop hn_tendsto
  have hd : ∀ r, Antitone (glauberMaxTvDist (sizes r) β) :=
    fun r ↦ glauberMaxTvDist_antitone_all (sizes r) β
  have hnum := hc.tendsto_profileMixingTime_div hd (ε := ε) hε0 (by linarith)
  have hden := hc.tendsto_profileMixingTime_div hd (ε := 1 - ε) (by linarith) (by linarith)
  have hdiv : Tendsto (fun r : ℕ ↦
      ((profileMixingTime (glauberMaxTvDist (sizes r) β) ε : ℝ) /
          cutoffTime p β (totalVertices (sizes r))) /
        ((profileMixingTime (glauberMaxTvDist (sizes r) β) (1 - ε) : ℝ) /
          cutoffTime p β (totalVertices (sizes r)))) atTop (𝓝 (1 / 1)) :=
    hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hc.tendsto_atTop.eventually (eventually_gt_atTop 0)] with r htr
  simp only [glauberMixingTime_eq_profileMixingTime]
  field_simp [htr.ne']

/-- **Exact-proportion sequence cutoff (`2 ≤ m`, explicit `betaCr p` form)**:
for `2 ≤ m`, strictly positive `p` summing to `1`, `0 ≤ β < betaCr p`, and any sequence
`sizes : ℕ → Fin m → ℕ` with exact proportions `partProp (sizes r) = p` and
`totalVertices (sizes r) → ∞`, the Glauber dynamics exhibits a cutoff at
$\frac{1}{2(1 - \beta / \beta_{\mathrm{cr}})} n_r \ln n_r$ (`n_r = totalVertices (sizes r)`). -/
theorem hasCutoff_glauberMaxTvDist_of_partProp_eq_of_lt_betaCr {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : β < betaCr p) {sizes : ℕ → Fin m → ℕ} (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop) :
    HasCutoff (fun r t ↦ glauberMaxTvDist (sizes r) β t)
      (fun r ↦ (1 / (2 * (1 - β / betaCr p))) * (totalVertices (sizes r) : ℝ) *
        Real.log (totalVertices (sizes r) : ℝ)) := by
  have hc := hasCutoff_glauberMaxTvDist_of_partProp_eq (by omega) hp hp_sum hβ
    (by rw [betaCrTop_of_two_le hm p, WithTop.coe_lt_coe]; exact hβ_lt) hprop hn_tendsto
  have heq : (fun r ↦ cutoffTime p β (totalVertices (sizes r))) =
      fun r ↦ (1 / (2 * (1 - β / betaCr p))) * (totalVertices (sizes r) : ℝ) *
        Real.log (totalVertices (sizes r) : ℝ) :=
    funext fun r ↦ cutoffTime_eq_betaCr hm hp β (totalVertices (sizes r))
  rwa [heq] at hc

/-- **Linear $O(n_r)$ cutoff window along any exact-proportion sequence** (`K_{n_r p_1, ..., n_r
p_m}`): for `0 < m`, strictly positive `p` summing to `1`, `(β : WithTop ℝ) < betaCrTop p`, and
`sizes : ℕ → Fin m → ℕ` with `partProp (sizes r) = p` and `totalVertices (sizes r) → ∞`, the
window size is `O(totalVertices (sizes r))`. -/
theorem cutoff_window_linear_of_partProp_eq {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : (β : WithTop ℝ) < betaCrTop p) {sizes : ℕ → Fin m → ℕ}
    (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop) :
    Tendsto (fun r : ℕ ↦
        (totalVertices (sizes r) : ℝ) / cutoffTime p β (totalVertices (sizes r))) atTop (𝓝 0) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.liminf (fun r : ℕ ↦ glauberMaxTvDist (sizes r) β
          ⌊cutoffTime p β (totalVertices (sizes r)) - γ * (totalVertices (sizes r) : ℝ)⌋₊) atTop)
        atTop (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.limsup (fun r : ℕ ↦ glauberMaxTvDist (sizes r) β
          ⌊cutoffTime p β (totalVertices (sizes r)) + γ * (totalVertices (sizes r) : ℝ)⌋₊) atTop)
        atTop (𝓝 0) := by
  have hυ : 0 < upsilon p β := (upsilon_pos_iff_lt_betaCrTop hm hp β).mpr hβ_lt
  have hcanon : ∀ᶠ r in atTop, canonicalSizes p (totalVertices (sizes r)) = sizes r := by
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with r hr
    refine canonicalSizes_eq_of_mul_eq hp_sum fun i ↦ ?_
    rw [← congrFun (hprop r) i, totalVertices_mul_partProp hr i]
  refine ⟨(tendsto_natCast_div_cutoffTime hυ).comp hn_tendsto, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨γ₀, -, hbound⟩ :=
      eventually_one_sub_le_glauberMaxTvDist_sub hm hp hp_sum hβ hυ (half_pos hε)
    refine ⟨γ₀, fun γ hγ ↦ ?_⟩
    have hev_lo : ∀ᶠ r : ℕ in atTop, 1 - ε / 2 ≤ glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) - γ * (totalVertices (sizes r) : ℝ)⌋₊ := by
      filter_upwards [hcanon, hn_tendsto.eventually (hbound γ hγ)] with r hcr hr
      rw [hcr] at hr
      exact hr
    have hev_hi : ∀ᶠ r : ℕ in atTop, glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) - γ * (totalVertices (sizes r) : ℝ)⌋₊ ≤ 1 := by
      filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with r hr
      exact glauberMaxTvDist_le_one hr β _
    have hev_nn : ∀ᶠ r : ℕ in atTop, 0 ≤ glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) - γ * (totalVertices (sizes r) : ℝ)⌋₊ :=
      Eventually.of_forall fun r ↦ glauberMaxTvDist_nonneg _ β _
    have hlim_lo : 1 - ε / 2 ≤ Filter.liminf (fun r : ℕ ↦ glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) - γ * (totalVertices (sizes r) : ℝ)⌋₊)
        atTop :=
      Filter.le_liminf_of_le
        (Filter.isBoundedUnder_of_eventually_le hev_hi).isCoboundedUnder_ge hev_lo
    have hlim_hi : Filter.liminf (fun r : ℕ ↦ glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) - γ * (totalVertices (sizes r) : ℝ)⌋₊)
        atTop ≤ 1 :=
      Filter.liminf_le_of_frequently_le
        hev_hi.frequently (Filter.isBoundedUnder_of_eventually_ge hev_nn)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨γ₀, -, hbound⟩ :=
      eventually_glauberMaxTvDist_add_le_eps hm hp hp_sum hβ hυ (half_pos hε)
    refine ⟨γ₀, fun γ hγ ↦ ?_⟩
    have hev_hi : ∀ᶠ r : ℕ in atTop, glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) + γ * (totalVertices (sizes r) : ℝ)⌋₊ ≤
        ε / 2 := by
      filter_upwards [hcanon, hn_tendsto.eventually (hbound γ hγ)] with r hcr hr
      rw [hcr] at hr
      exact hr
    have hev_nn : ∀ᶠ r : ℕ in atTop, 0 ≤ glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) + γ * (totalVertices (sizes r) : ℝ)⌋₊ :=
      Eventually.of_forall fun r ↦ glauberMaxTvDist_nonneg _ β _
    have hev_le1 : ∀ᶠ r : ℕ in atTop, glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) + γ * (totalVertices (sizes r) : ℝ)⌋₊ ≤ 1 := by
      filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with r hr
      exact glauberMaxTvDist_le_one hr β _
    have hlim_hi : Filter.limsup (fun r : ℕ ↦ glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) + γ * (totalVertices (sizes r) : ℝ)⌋₊)
        atTop ≤ ε / 2 :=
      Filter.limsup_le_of_le
        (Filter.isBoundedUnder_of_eventually_ge hev_nn).isCoboundedUnder_le hev_hi
    have hlim_lo : 0 ≤ Filter.limsup (fun r : ℕ ↦ glauberMaxTvDist (sizes r) β
        ⌊cutoffTime p β (totalVertices (sizes r)) + γ * (totalVertices (sizes r) : ℝ)⌋₊)
        atTop :=
      Filter.le_limsup_of_frequently_le
        hev_nn.frequently (Filter.isBoundedUnder_of_eventually_le hev_le1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlim_lo]
    linarith only [hlim_hi, hε]

/-- **Linear $O(n_r)$ cutoff window along any exact-proportion sequence (`2 ≤ m`, explicit
`betaCr p` form)**: for `2 ≤ m`, strictly positive `p` summing to `1`, `0 ≤ β < betaCr p`, and
`sizes : ℕ → Fin m → ℕ` with `partProp (sizes r) = p` and `totalVertices (sizes r) → ∞`, the
window size is `O(totalVertices (sizes r))` around
$\frac{1}{2(1 - \beta / \beta_{\mathrm{cr}})} n_r \ln n_r$. -/
theorem cutoff_window_linear_of_partProp_eq_of_lt_betaCr {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : β < betaCr p) {sizes : ℕ → Fin m → ℕ} (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop) :
    Tendsto (fun r : ℕ ↦
        (totalVertices (sizes r) : ℝ) /
          ((1 / (2 * (1 - β / betaCr p))) * (totalVertices (sizes r) : ℝ) *
            Real.log (totalVertices (sizes r) : ℝ)))
        atTop (𝓝 0) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.liminf (fun r : ℕ ↦ glauberMaxTvDist (sizes r) β
          ⌊(1 / (2 * (1 - β / betaCr p))) * (totalVertices (sizes r) : ℝ) *
            Real.log (totalVertices (sizes r) : ℝ) -
            γ * (totalVertices (sizes r) : ℝ)⌋₊) atTop)
        atTop (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.limsup (fun r : ℕ ↦ glauberMaxTvDist (sizes r) β
          ⌊(1 / (2 * (1 - β / betaCr p))) * (totalVertices (sizes r) : ℝ) *
            Real.log (totalVertices (sizes r) : ℝ) +
            γ * (totalVertices (sizes r) : ℝ)⌋₊) atTop)
        atTop (𝓝 0) := by
  have hw := cutoff_window_linear_of_partProp_eq (by omega) hp hp_sum hβ
    (by rw [betaCrTop_of_two_le hm p, WithTop.coe_lt_coe]; exact hβ_lt) hprop hn_tendsto
  have heq : cutoffTime p β =
      fun (n : ℕ) ↦ (1 / (2 * (1 - β / betaCr p))) * (n : ℝ) * Real.log (n : ℝ) :=
    funext fun n ↦ cutoffTime_eq_betaCr hm hp β n
  rwa [heq] at hw

end MainCutoff

/-! ### 3. Single-Block (`m = 1`) Lazy Hypercube Random Walk Specialization -/

section HypercubeSpecialization

/-- Canonical bijection between the vertex set of the single-part graph `K_n` (`m = 1`) and
`Fin n`. -/
@[expose] def hypercubeVertexEquiv (n : ℕ) : MultipartiteVertex (![n] : Fin 1 → ℕ) ≃ Fin n where
  toFun u := Fin.cast (by rw [Fin.eq_zero u.1]; rfl) u.2
  invFun v := ⟨0, v⟩
  left_inv u := by
    rcases u with ⟨i, v⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi; rfl
  right_inv v := rfl

@[simp, grind =]
theorem hypercubeVertexEquiv_apply (n : ℕ) (v : Fin n) :
    hypercubeVertexEquiv n ⟨0, v⟩ = v := rfl

@[simp, grind =]
theorem hypercubeVertexEquiv_symm_apply (n : ℕ) (v : Fin n) :
    (hypercubeVertexEquiv n).symm v = ⟨0, v⟩ := rfl

/-- Canonical bijection between spin configurations `Config (![n] : Fin 1 → ℕ)` and binary
hypercube vertices `Fin n → Bool`. -/
@[expose] def hypercubeConfigEquiv (n : ℕ) : Config (![n] : Fin 1 → ℕ) ≃ (Fin n → Bool) where
  toFun σ v := σ ⟨0, v⟩
  invFun x u := x (hypercubeVertexEquiv n u)
  left_inv σ := by
    funext ⟨i, v⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi; rfl
  right_inv x := rfl

@[simp, grind =]
theorem hypercubeConfigEquiv_apply (n : ℕ) (σ : Config (![n] : Fin 1 → ℕ)) (v : Fin n) :
    hypercubeConfigEquiv n σ v = σ ⟨0, v⟩ := rfl

@[simp, grind =]
theorem hypercubeConfigEquiv_symm_apply (n : ℕ) (x : Fin n → Bool) (i : Fin 1) (v : Fin (![n] i)) :
    (hypercubeConfigEquiv n).symm x ⟨i, v⟩ = x ((hypercubeVertexEquiv n) ⟨i, v⟩) := rfl

/-- When `m = 1`, there are no inter-block pairs, so `multipartiteCoupling ![n]` vanishes
identically. -/
theorem multipartiteCoupling_finOne_eq_zero (n : ℕ) :
    multipartiteCoupling (![n] : Fin 1 → ℕ) = 0 := by
  ext u v
  rw [multipartiteCoupling_apply, Matrix.zero_apply, ite_eq_right]
  intro hne
  exact absurd (by rw [Fin.eq_zero u.1, Fin.eq_zero v.1]) hne

/-- For `m = 1` and any inverse temperature `β`, the Gibbs distribution on `Config ![n]` is the
uniform distribution `1 / 2 ^ n`. -/
theorem gibbsVec_finOne_eq_uniform (n : ℕ) (β : ℝ) (σ : Config (![n] : Fin 1 → ℕ)) :
    gibbsVec (![n] : Fin 1 → ℕ) β σ = 1 / (2 : ℝ) ^ n := by
  rw [gibbsVec_def, multipartiteCoupling_finOne_eq_zero, isingGibbsVec_zero,
    card_multipartiteVertex, totalVertices_def, Fin.sum_univ_one]
  rfl

private lemma hypercubeConfigEquiv_isingFlipSite (n : ℕ) (σ : Config (![n] : Fin 1 → ℕ))
    (u : MultipartiteVertex (![n] : Fin 1 → ℕ)) :
    hypercubeConfigEquiv n (isingFlipSite σ u) =
      Function.update (hypercubeConfigEquiv n σ) (hypercubeVertexEquiv n u)
        (!(hypercubeConfigEquiv n σ (hypercubeVertexEquiv n u))) := by
  rcases u with ⟨i, v⟩
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  change Fin n at v
  ext w
  by_cases hw : w = v
  · subst hw
    rw [hypercubeConfigEquiv_apply, isingFlipSite_same,
      hypercubeVertexEquiv_apply, hypercubeConfigEquiv_apply, Function.update_self]
  · have hne : (⟨0, w⟩ : MultipartiteVertex (![n] : Fin 1 → ℕ)) ≠ ⟨0, v⟩ := by
      intro h; exact hw (by cases h; rfl)
    rw [hypercubeConfigEquiv_apply, isingFlipSite_ne _ hne,
      hypercubeVertexEquiv_apply, Function.update_of_ne hw, hypercubeConfigEquiv_apply]

/-- **Exact identification with the lazy hypercube walk** (`main.tex` lines 220–221):
for every `n : ℕ` and every `β : ℝ`, under the canonical bijection `hypercubeConfigEquiv n`, the
single-part (`m = 1`) Ising Glauber transition matrix `glauberMatrix ![n] β` equals
`(SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain`. -/
theorem glauberMatrix_finOne_eq_lazyHypercube (n : ℕ) (β : ℝ)
    (σ τ : Config (![n] : Fin 1 → ℕ)) :
    glauberMatrix (![n] : Fin 1 → ℕ) β σ τ =
      (SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain
        (hypercubeConfigEquiv n σ) (hypercubeConfigEquiv n τ) := by
  have htot : totalVertices (![n] : Fin 1 → ℕ) = n := by
    rw [totalVertices_def, Fin.sum_univ_one]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hE : IsEmpty (MultipartiteVertex (![0] : Fin 1 → ℕ)) :=
      Fintype.card_eq_zero_iff.mp (by rw [card_multipartiteVertex, htot])
    have hst : σ = τ := funext fun u ↦ (hE.false u).elim
    subst hst
    rw [glauberMatrix_def, Matrix.uniformizedChain_apply, htot, Nat.cast_zero, _root_.inv_zero,
      zero_mul, add_zero, Matrix.one_apply_eq, Matrix.lazyChain_apply,
      SimpleGraph.randomWalkMatrix_def, Matrix.of_apply, SimpleGraph.degree_hypercubeGraph]
    norm_num
  · have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
    by_cases hst : σ = τ
    · subst hst
      set x := hypercubeConfigEquiv n σ
      have hdeg_x : 0 < (SimpleGraph.hypercubeGraph n).degree x := by
        rw [SimpleGraph.degree_hypercubeGraph]; exact hn_pos
      have hadj : ¬ (SimpleGraph.hypercubeGraph n).Adj x x :=
        (SimpleGraph.hypercubeGraph n).loopless.irrefl x
      rw [Matrix.lazyChain_apply,
        SimpleGraph.randomWalkMatrix_apply_of_degree_pos _ hdeg_x,
        SimpleGraph.degree_hypercubeGraph, glauberMatrix_def, multipartiteCoupling_finOne_eq_zero,
        htot, Matrix.uniformizedChain_diag, isingGlauberGenerator_diag]
      simp_rw [isingGlauberFlipRate_zero]
      have hcard : Fintype.card (MultipartiteVertex (![n] : Fin 1 → ℕ)) = n := by
        rw [card_multipartiteVertex, htot]
      rw [ite_eq_right hadj]
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ↓reduceIte, add_zero]
      field_simp [hn_ne]
      ring
    · set x := hypercubeConfigEquiv n σ
      set y := hypercubeConfigEquiv n τ
      have hdeg_x : 0 < (SimpleGraph.hypercubeGraph n).degree x := by
        rw [SimpleGraph.degree_hypercubeGraph]; exact hn_pos
      have hxy : x ≠ y := fun h ↦ hst ((hypercubeConfigEquiv n).injective h)
      rw [Matrix.lazyChain_apply,
        SimpleGraph.randomWalkMatrix_apply_of_degree_pos _ hdeg_x,
        SimpleGraph.degree_hypercubeGraph, glauberMatrix_def, multipartiteCoupling_finOne_eq_zero,
        htot, Matrix.uniformizedChain_of_ne _ _ hst, ite_eq_right hxy, zero_add]
      by_cases hflip : ∃ u : MultipartiteVertex (![n] : Fin 1 → ℕ), τ = isingFlipSite σ u
      · obtain ⟨u, rfl⟩ := hflip
        have hadj : (SimpleGraph.hypercubeGraph n).Adj x
            (hypercubeConfigEquiv n (isingFlipSite σ u)) := by
          rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not]
          exact ⟨hypercubeVertexEquiv n u, hypercubeConfigEquiv_isingFlipSite n σ u⟩
        rw [isingGlauberGenerator_flip, isingGlauberFlipRate_zero, ite_eq_left hadj]
        ring
      · push Not at hflip
        have hnadj : ¬ (SimpleGraph.hypercubeGraph n).Adj x y := by
          rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not]
          rintro ⟨v, hv⟩
          have heq : τ = isingFlipSite σ ((hypercubeVertexEquiv n).symm v) := by
            apply (hypercubeConfigEquiv n).injective
            rw [hypercubeConfigEquiv_isingFlipSite]
            simpa [x, y] using hv
          exact hflip _ heq
        rw [isingGlauberGenerator_eq_zero_of_ne_flip β 0 0 (Ne.symm hst)
          (fun u h ↦ hflip u h), mul_zero, ite_eq_right hnadj, mul_zero]

private lemma pow_glauberMatrix_finOne_eq_lazyHypercube (n : ℕ) (β : ℝ) (t : ℕ)
    (σ τ : Config (![n] : Fin 1 → ℕ)) :
    (glauberMatrix (![n] : Fin 1 → ℕ) β ^ t) σ τ =
      ((SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain ^ t)
        (hypercubeConfigEquiv n σ) (hypercubeConfigEquiv n τ) := by
  induction t generalizing σ τ with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hst : σ = τ
    · subst hst; simp
    · have hne : hypercubeConfigEquiv n σ ≠ hypercubeConfigEquiv n τ :=
        fun h ↦ hst ((hypercubeConfigEquiv n).injective h)
      simp [Matrix.one_apply_ne hst, Matrix.one_apply_ne hne]
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (hypercubeConfigEquiv n)]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [ih σ η, glauberMatrix_finOne_eq_lazyHypercube]

/-- Exact equality of worst-case total-variation distances between the single-part (`m = 1`) Ising
Glauber chain and the lazy random walk on the $n$-dimensional hypercube `SimpleGraph.hypercubeGraph
n`. -/
theorem glauberMaxTvDist_finOne_eq_lazyHypercube (n : ℕ) (β : ℝ) (t : ℕ) :
    glauberMaxTvDist (![n] : Fin 1 → ℕ) β t =
      ((SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain).maxTvDist
        (fun _ : Fin n → Bool ↦ 1 / (2 : ℝ) ^ n) t := by
  have htv (σ : Config (![n] : Fin 1 → ℕ)) :
      tvDistVec ((glauberMatrix (![n] : Fin 1 → ℕ) β ^ t) σ) (gibbsVec (![n] : Fin 1 → ℕ) β) =
        tvDistVec (((SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain ^ t)
          (hypercubeConfigEquiv n σ)) (fun _ : Fin n → Bool ↦ 1 / (2 : ℝ) ^ n) := by
    rw [tvDistVec_apply, tvDistVec_apply, ← Equiv.sum_comp (hypercubeConfigEquiv n)]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [pow_glauberMatrix_finOne_eq_lazyHypercube, gibbsVec_finOne_eq_uniform]
  rw [glauberMaxTvDist_def, Matrix.maxTvDist_eq_sup', Matrix.maxTvDist_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    rw [htv σ]
    exact Finset.le_sup' (fun x ↦ tvDistVec
      (((SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain ^ t) x)
      (fun _ : Fin n → Bool ↦ 1 / (2 : ℝ) ^ n)) (Finset.mem_univ _)
  · refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have hx := htv ((hypercubeConfigEquiv n).symm x)
    simp only [Equiv.apply_symm_apply] at hx
    rw [← hx]
    exact Finset.le_sup' (fun σ ↦ tvDistVec ((glauberMatrix (![n] : Fin 1 → ℕ) β ^ t) σ)
      (gibbsVec (![n] : Fin 1 → ℕ) β)) (Finset.mem_univ _)

/-- Exact equality of mixing times between the single-part (`m = 1`) Ising Glauber chain and the
lazy random walk on `SimpleGraph.hypercubeGraph n`. -/
theorem glauberMixingTime_finOne_eq_lazyHypercube (n : ℕ) (β ε : ℝ) :
    glauberMixingTime (![n] : Fin 1 → ℕ) β ε =
      ((SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain).mixingTime
        (fun _ : Fin n → Bool ↦ 1 / (2 : ℝ) ^ n) ε := by
  simp only [glauberMixingTime_def, Matrix.mixingTime_def, ← glauberMaxTvDist_def,
    glauberMaxTvDist_finOne_eq_lazyHypercube]

/-- **Single-block (`m = 1`) cutoff specialization** (`main.tex` lines 220–221):
for `m = 1` and every `β ≥ 0`, `glauberMaxTvDist ![n] β` exhibits a cutoff at `(1 / 2) * n * ln n`
with linear window $O(n)$. -/
theorem hasCutoff_glauberMaxTvDist_one (β : ℝ) (hβ : 0 ≤ β) :
    HasCutoff (fun n t ↦ glauberMaxTvDist ![n] β t)
      (fun (n : ℕ) ↦ (1 / 2) * (n : ℝ) * Real.log (n : ℝ)) := by
  let p : Fin 1 → ℝ := fun _ ↦ 1
  have hp : ∀ i : Fin 1, 0 < p i := fun _ ↦ zero_lt_one
  have hp_sum : ∑ i : Fin 1, p i = 1 := by simp [p]
  have hcanon (n : ℕ) : canonicalSizes p n = ![n] := by
    refine canonicalSizes_eq_of_mul_eq hp_sum fun i ↦ ?_
    rw [Fin.eq_zero i]; simp [p]
  have hlt : (β : WithTop ℝ) < betaCrTop p := by
    rw [betaCrTop_of_one p]; exact WithTop.coe_lt_top β
  have hc := hasCutoff_glauberMaxTvDist Nat.zero_lt_one hp hp_sum hβ hlt
  have hcut_eq : cutoffTime p β = fun (n : ℕ) ↦ (1 / 2) * (n : ℝ) * Real.log (n : ℝ) :=
    funext fun n ↦ cutoffTime_eq_one p β n
  rw [hcut_eq] at hc
  simpa only [hcanon] using hc

/-- **Lazy hypercube random walk cutoff** (`main.tex` lines 220–221):
the $\frac{1}{2}$-lazy simple random walk on the $n$-dimensional hypercube
`SimpleGraph.hypercubeGraph n` exhibits an Aldous–Diaconis cutoff at `(1 / 2) * n * ln n`. -/
theorem hasCutoff_lazyHypercube :
    HasCutoff
      (fun n t ↦ ((SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain).maxTvDist
        (fun _ : Fin n → Bool ↦ 1 / (2 : ℝ) ^ n) t)
      (fun (n : ℕ) ↦ (1 / 2) * (n : ℝ) * Real.log (n : ℝ)) := by
  simpa only [← glauberMaxTvDist_finOne_eq_lazyHypercube _ (0 : ℝ)] using
    hasCutoff_glauberMaxTvDist_one 0 le_rfl

/-- **Single-block (`m = 1`) linear $O(n)$ cutoff window** (`main.tex` lines 220–221):
for `m = 1` and every `β ≥ 0`, `glauberMaxTvDist ![n] β` has window size `O(n)` around
`(1 / 2) * n * ln n`. -/
theorem cutoff_window_linear_one (β : ℝ) (hβ : 0 ≤ β) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.liminf (fun n : ℕ ↦
          glauberMaxTvDist ![n] β ⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - γ * (n : ℝ)⌋₊)
          atTop) atTop (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦
          glauberMaxTvDist ![n] β ⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + γ * (n : ℝ)⌋₊)
          atTop) atTop (𝓝 0) := by
  let p : Fin 1 → ℝ := fun _ ↦ 1
  have hp : ∀ i : Fin 1, 0 < p i := fun _ ↦ zero_lt_one
  have hp_sum : ∑ i : Fin 1, p i = 1 := by simp [p]
  have hcanon (n : ℕ) : canonicalSizes p n = ![n] := by
    refine canonicalSizes_eq_of_mul_eq hp_sum fun i ↦ ?_
    rw [Fin.eq_zero i]; simp [p]
  have hlt : (β : WithTop ℝ) < betaCrTop p := by
    rw [betaCrTop_of_one p]; exact WithTop.coe_lt_top β
  have hw := cutoff_window_linear Nat.zero_lt_one hp hp_sum hβ hlt
  have hcut_eq : cutoffTime p β = fun (n : ℕ) ↦ (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
    funext fun n ↦ cutoffTime_eq_one p β n
  rw [hcut_eq] at hw
  simpa only [hcanon] using hw

/-- **Lazy hypercube random walk linear $O(n)$ cutoff window** (`main.tex` lines 220–221):
the $\frac{1}{2}$-lazy simple random walk on the $n$-dimensional hypercube
`SimpleGraph.hypercubeGraph n` exhibits a cutoff at `(1 / 2) * n * ln n` with linear window `O(n)`.
-/
theorem cutoff_window_linear_lazyHypercube :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.liminf (fun n : ℕ ↦
          ((SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain).maxTvDist
            (fun _ : Fin n → Bool ↦ 1 / (2 : ℝ) ^ n)
            ⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - γ * (n : ℝ)⌋₊) atTop)
        atTop (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦
          ((SimpleGraph.hypercubeGraph n).randomWalkMatrix.lazyChain).maxTvDist
            (fun _ : Fin n → Bool ↦ 1 / (2 : ℝ) ^ n)
            ⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + γ * (n : ℝ)⌋₊) atTop)
        atTop (𝓝 0) := by
  simpa only [← glauberMaxTvDist_finOne_eq_lazyHypercube _ (0 : ℝ)] using
    cutoff_window_linear_one 0 le_rfl

end HypercubeSpecialization

/-! ### 4. Low-Temperature Exponential Slow Mixing and Joint Non-Vacuity Witnesses -/

section LowTempAndWitness

/-- **Low-temperature exponentially slow mixing (`\thlabel{lowtempresult}`)**:
for `2 ≤ m`, strictly positive block proportions `p` summing to `1`, and `betaCr p < β`, there
exist `C₁ > 0` and `C₂ > 0` independent of `n` such that for every `ε ∈ (0, 1 / 2)`,
`C₁ * exp (C₂ * n) ≤ glauberMixingTime (canonicalSizes p n) β ε` for all `n` with
`∀ i, 1 ≤ n * p i`. -/
theorem exists_exp_le_glauberMixingTime_lowTemp {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ, (∀ i : Fin m, 1 ≤ (n : ℝ) * p i) →
      C₁ * Real.exp (C₂ * (n : ℝ)) ≤
        (glauberMixingTime (canonicalSizes p n) β ε : ℝ) :=
  exists_exp_le_glauberMixingTime_canonicalSizes hm hp_pos hp_sum hβ hε0 hε1

/-- **Low-temperature exponentially slow mixing (`\thlabel{lowtempresult}`, exact `K_{n_r p_1, ...,
n_r p_m}` sequence form)**: for `2 ≤ m`, strictly positive `p` summing to `1`, `betaCr p < β`,
`ε ∈ (0, 1 / 2)`, and any sequence `sizes : ℕ → Fin m → ℕ` with exact proportions
`partProp (sizes r) = p` and `totalVertices (sizes r) → ∞`, there exist `C₁ > 0` and `C₂ > 0`
such that `C₁ * exp (C₂ * totalVertices (sizes r)) ≤ glauberMixingTime (sizes r) β ε` for all
`r`. -/
theorem exists_exp_le_glauberMixingTime_lowTemp_of_partProp_eq {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β) {sizes : ℕ → Fin m → ℕ} (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ r : ℕ,
      C₁ * Real.exp (C₂ * (totalVertices (sizes r) : ℝ)) ≤
        (glauberMixingTime (sizes r) β ε : ℝ) :=
  exists_exp_le_glauberMixingTime_of_partProp_eq hm hp_pos hp_sum hβ hprop hn_tendsto hε0 hε1

/-- **Low-temperature exponentially slow mixing (`\thlabel{lowtempresult}`, standard `ε = 1 / 4`
threshold)**: for `2 ≤ m`, strictly positive `p` summing to `1`, and `betaCr p < β`, there exist
`C₁ > 0` and `C₂ > 0` such that
`C₁ * exp (C₂ * n) ≤ glauberMixingTime (canonicalSizes p n) β (1 / 4)` for all `n` with
`∀ i, 1 ≤ n * p i`. -/
theorem exists_exp_le_glauberMixingTime_lowTemp_quarter {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ, (∀ i : Fin m, 1 ≤ (n : ℝ) * p i) →
      C₁ * Real.exp (C₂ * (n : ℝ)) ≤
        (glauberMixingTime (canonicalSizes p n) β (1 / 4) : ℝ) :=
  exists_exp_le_glauberMixingTime_quarter_canonicalSizes hm hp_pos hp_sum hβ

/-- **Low-temperature exponentially slow mixing (`\thlabel{lowtempresult}`, exact-proportion
sequence at `ε = 1 / 4`)**: for `2 ≤ m`, strictly positive `p` summing to `1`, `betaCr p < β`, and
any sequence `sizes : ℕ → Fin m → ℕ` with exact proportions `partProp (sizes r) = p` and
`totalVertices (sizes r) → ∞`, there exist `C₁ > 0` and `C₂ > 0` such that
`C₁ * exp (C₂ * totalVertices (sizes r)) ≤ glauberMixingTime (sizes r) β (1 / 4)` for all `r`. -/
theorem exists_exp_le_glauberMixingTime_lowTemp_quarter_of_partProp_eq {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β) {sizes : ℕ → Fin m → ℕ} (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ r : ℕ,
      C₁ * Real.exp (C₂ * (totalVertices (sizes r) : ℝ)) ≤
        (glauberMixingTime (sizes r) β (1 / 4) : ℝ) :=
  exists_exp_le_glauberMixingTime_quarter_of_partProp_eq hm hp_pos hp_sum hβ hprop hn_tendsto

/-- Exact closed form `invBetaCr p = √(p 0 * p 1)` for bipartite (`m = 2`) graphs. -/
theorem invBetaCr_finTwo {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) :
    invBetaCr p = Real.sqrt (p 0 * p 1) := by
  have hr_pos : 0 < invBetaCr p := invBetaCr_pos (by omega) hp
  have hchar := sum_div_invBetaCr_add_eq_one (m := 2) (by omega) hp
  rw [Fin.sum_univ_two] at hchar
  have hd0 : invBetaCr p + p 0 ≠ 0 := (add_pos hr_pos (hp 0)).ne'
  have hd1 : invBetaCr p + p 1 ≠ 0 := (add_pos hr_pos (hp 1)).ne'
  have hsq : invBetaCr p ^ 2 = p 0 * p 1 := by
    field_simp [hd0, hd1] at hchar
    linarith
  exact (Real.sqrt_eq_iff_eq_sq (mul_pos (hp 0) (hp 1)).le hr_pos.le).mpr hsq.symm |>.symm

/-- Exact closed form `betaCr p = 1 / √(p 0 * p 1)` for bipartite (`m = 2`) graphs. -/
theorem betaCr_finTwo {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) :
    betaCr p = 1 / Real.sqrt (p 0 * p 1) := by
  rw [betaCr_eq_inv_invBetaCr (by omega) hp, invBetaCr_finTwo hp, one_div]

/-- **Intended-domain joint non-vacuity witness** on the unbalanced bipartite model `m = 2`,
`p = ![1 / 3, 2 / 3]` ($K_{n/3, 2n/3}$):
1. `p` has distinct strictly positive proportions summing to `1`;
2. `2 < betaCr p` and `betaCr p < 5 / 2`;
3. `β = 1` lies strictly in the high-temperature regime (`0 ≤ 1 < betaCr p`), yielding both
   `HasCutoff` at `1 / (2 * (1 - 1 / betaCr p)) * n * log n` and the linear $O(n)$ window;
4. `β = 3` lies strictly in the low-temperature regime (`betaCr p < 3`), yielding exponential slow
   mixing `C₁ * exp (C₂ * n) ≤ glauberMixingTime (canonicalSizes p n) 3 (1 / 4)`. -/
theorem exists_joint_highTemp_and_lowTemp_witness :
    ∃ (p : Fin 2 → ℝ), p 0 ≠ p 1 ∧ (∀ i, 0 < p i) ∧ (∑ i : Fin 2, p i = 1) ∧
      (2 : ℝ) < betaCr p ∧ betaCr p < 5 / 2 ∧
      HasCutoff (fun n t ↦ glauberMaxTvDist (canonicalSizes p n) 1 t)
        (fun (n : ℕ) ↦ (1 / (2 * (1 - 1 / betaCr p))) * (n : ℝ) * Real.log (n : ℝ)) ∧
      (∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ, (∀ i : Fin 2, 1 ≤ (n : ℝ) * p i) →
        C₁ * Real.exp (C₂ * (n : ℝ)) ≤
          (glauberMixingTime (canonicalSizes p n) 3 (1 / 4) : ℝ)) := by
  let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hne : p 0 ≠ p 1 := by norm_num [p]
  have hp : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hcr_eq : betaCr p = 1 / Real.sqrt (2 / 9) := by
    rw [betaCr_finTwo hp]
    norm_num [p]
  have hsqrt_lt : Real.sqrt (2 / 9) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_gt : 2 / 5 < Real.sqrt (2 / 9) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (2 / 9) := Real.sqrt_pos.mpr (by norm_num)
  have hcr_gt : (2 : ℝ) < betaCr p := by
    rw [hcr_eq, lt_div_iff₀ hsqrt_pos]; linarith
  have hcr_lt : betaCr p < 5 / 2 := by
    rw [hcr_eq, div_lt_iff₀ hsqrt_pos]; linarith
  refine ⟨p, hne, hp, hp_sum, hcr_gt, hcr_lt,
    hasCutoff_glauberMaxTvDist_of_lt_betaCr (by omega) hp hp_sum zero_le_one (by linarith),
    exists_exp_le_glauberMixingTime_lowTemp (by omega) hp hp_sum (by linarith)
      (by norm_num) (by norm_num)⟩

/-- **Exact-integer unbalanced bipartite joint witness** on `K_{r + 1, 2 * (r + 1)}`
(`sizes r = ![r + 1, 2 * (r + 1)]`, exact block proportions `![1 / 3, 2 / 3]` with zero rounding):
exhibits both a cutoff at $\frac{1}{2(1 - 1/\beta_{\mathrm{cr}})} n_r \ln n_r$ with linear
$O(n_r)$ window at `β = 1` (`n_r = 3 * (r + 1)`), and unconditional exponential slow mixing
`C₁ * exp (C₂ * n_r) ≤ glauberMixingTime (sizes r) 3 (1 / 4)` for all `r : ℕ` at `β = 3`. -/
theorem exists_exact_bipartite_highTemp_and_lowTemp_witness :
    let sizes : ℕ → Fin 2 → ℕ := fun r ↦ ![r + 1, 2 * (r + 1)]
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    (∀ r, partProp (sizes r) = p) ∧
      HasCutoff (fun r t ↦ glauberMaxTvDist (sizes r) 1 t)
        (fun r ↦ (1 / (2 * (1 - 1 / betaCr p))) * (totalVertices (sizes r) : ℝ) *
          Real.log (totalVertices (sizes r) : ℝ)) ∧
      (∃ C₁ > 0, ∃ C₂ > 0, ∀ r : ℕ,
        C₁ * Real.exp (C₂ * (totalVertices (sizes r) : ℝ)) ≤
          (glauberMixingTime (sizes r) 3 (1 / 4) : ℝ)) := by
  intro sizes p
  have hp : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have htot (r : ℕ) : totalVertices (sizes r) = 3 * (r + 1) := by
    rw [totalVertices_def, Fin.sum_univ_two]
    dsimp [sizes]
    omega
  have hprop : ∀ r, partProp (sizes r) = p := fun r ↦ by
    ext i
    rw [partProp_def, htot r]
    have hr0 : ((r : ℝ) + 1) ≠ 0 := by positivity
    fin_cases i <;> dsimp [sizes, p] <;> push_cast <;> field_simp [hr0]
  have hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop := by
    simp_rw [htot]
    exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by omega⟩
  have hcr_eq : betaCr p = 1 / Real.sqrt (2 / 9) := by
    rw [betaCr_finTwo hp]; norm_num [p]
  have hsqrt_pos : 0 < Real.sqrt (2 / 9) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt (2 / 9) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_gt : 2 / 5 < Real.sqrt (2 / 9) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcr_gt : (2 : ℝ) < betaCr p := by
    rw [hcr_eq, lt_div_iff₀ hsqrt_pos]; linarith
  have hcr_lt : betaCr p < 5 / 2 := by
    rw [hcr_eq, div_lt_iff₀ hsqrt_pos]; linarith
  refine ⟨hprop,
    hasCutoff_glauberMaxTvDist_of_partProp_eq_of_lt_betaCr (by omega) hp hp_sum zero_le_one
      (by linarith) hprop hn_tendsto,
    exists_exp_le_glauberMixingTime_lowTemp_of_partProp_eq (by omega) hp hp_sum (by linarith)
      hprop hn_tendsto (by norm_num) (by norm_num)⟩

end LowTempAndWitness

end Papers.arxiv_2102_05279
