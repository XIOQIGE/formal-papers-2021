module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Gianluca Priori,
   Simone Sagratella, "On the solution of monotone nested variational inequalities",
   arXiv:2105.13463, https://arxiv.org/abs/2105.13463. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13463.Defs
import Papers.arxiv_2105_13463.OptimalityAndMerit
public import Papers.arxiv_2105_13463.StepsizeBounds

/-!
# Convergence and Complexity Analysis of PATA

Subsequential convergence and finite-termination complexity bounds for the Projected Averaging
Tikhonov Algorithm (PATA) from Lampariello, Priori, and Sagratella, *On the solution of monotone
nested variational inequalities* (`arXiv:2105.13463`, Section 4).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2105.13463».pata_outerIdx_tendsto_atTop`: divergence of the outer iteration
  counter $i_k \to +\infty$ under diminishing nonsummable stepsizes.
- `Papers.«arxiv-2105.13463».pata_clusterPt_isNestedVISol` and
  `Papers.«arxiv-2105.13463».pata_exists_clusterPt_isNestedVISol`: every cluster point of the
  outer sequence $\{w^i\}$ solves $\mathrm{VI}(G, \mathrm{SOL}(F, Y))$, and at least one such
  cluster point exists on compact domains.
- `Papers.«arxiv-2105.13463».pataC1`, `Papers.«arxiv-2105.13463».pataC2`,
  `Papers.«arxiv-2105.13463».pataImax`, `Papers.«arxiv-2105.13463».pataSigma`, and
  `Papers.«arxiv-2105.13463».pata_finite_termination`: explicit iteration complexity bound for
  reaching prescribed upper-level primal and lower-level natural residual tolerances.
- `Papers.«arxiv-2105.13463».pataEasyImax`, `Papers.«arxiv-2105.13463».pataEasySigma`, and
  `Papers.«arxiv-2105.13463».pata_dual_finite_termination`: single-stage dual complexity bound
  with pre-set Tikhonov regularization parameter $\bar{\tau}^0 = \bar{I}_{\max}$.

## Source correspondence

- `th:conv2`, `eq: conditions for convergence`, `optimality G`, `optimality F`:
  `pata_outerIdx_tendsto_atTop`, `pata_clusterPt_isNestedVISol`,
  `pata_exists_clusterPt_isNestedVISol`.
- `th:ftermination`, `eq: constants C1 and C2`: `pataC1`, `pataC2`, `pataImax`, `pataSigma`,
  `pata_finite_termination`.
- `th:ftermination easy`: `pataEasyImax`, `pataEasySigma`, `pata_dual_finite_termination`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the outer-stage factor
$(I_{\max} + 1)$ and radius constant $(D + R + H)$ in `pataSigma`, and the diameter factor
$H D + 1$ in `pataEasyImax`.
-/

namespace Papers.arxiv_2105_13463

open Filter Topology

public section

section AsymptoticConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pataSeq_step_cases (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) (k : ℕ) :
    let s := pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k
    let s1 := pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)
    (IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx) s1.z ∧
      s1.outerIdx = s.outerIdx + 1 ∧ s1.restartIdx = k + 1) ∨
    (¬ IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx) s1.z ∧
      s1.outerIdx = s.outerIdx ∧ s1.restartIdx = s.restartIdx) := by
  classical
  dsimp only
  set s := pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k
  have hz_eq : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).z =
      (∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx))⁻¹ •
        ∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx) •
          Function.update s.yHist (k + 1)
            (GameTheory.hilbertProjection Y hne hcomp hconv
              (s.y - gamma (k - s.restartIdx) • tikhonovOp F G (barTau s.outerIdx) s.y)) j := by
    rw [pataSeq_succ]
    change PataIterate.z (if _ then _ else _) = _
    rw [apply_ite PataIterate.z, ite_self]
  by_cases htrig : IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx)
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).z
  · refine Or.inl ⟨htrig, ?_, ?_⟩
    · rw [hz_eq] at htrig
      rw [pataSeq_succ]
      change PataIterate.outerIdx (if _ then _ else _) = s.outerIdx + 1
      rw [apply_ite PataIterate.outerIdx, ite_eq_left_iff]
      intro hnot
      exact False.elim (hnot htrig)
    · rw [hz_eq] at htrig
      rw [pataSeq_succ]
      change PataIterate.restartIdx (if _ then _ else _) = k + 1
      rw [apply_ite PataIterate.restartIdx, ite_eq_left_iff]
      intro hnot
      exact False.elim (hnot htrig)
  · refine Or.inr ⟨htrig, ?_, ?_⟩
    · rw [hz_eq] at htrig
      rw [pataSeq_succ]
      change PataIterate.outerIdx (if _ then _ else _) = s.outerIdx
      rw [apply_ite PataIterate.outerIdx, ite_eq_right_iff]
      intro hpos
      exact False.elim (htrig hpos)
    · rw [hz_eq] at htrig
      rw [pataSeq_succ]
      change PataIterate.restartIdx (if _ then _ else _) = s.restartIdx
      rw [apply_ite PataIterate.restartIdx, ite_eq_right_iff]
      intro hpos
      exact False.elim (htrig hpos)

private lemma pataSeq_outerIdx_le_succ (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) (k : ℕ) :
    (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).outerIdx ≤
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx + 1 := by
  rcases pataSeq_step_cases Y hne hcomp hconv F G barEps barTau gamma y₀ k with h | h <;> omega

private lemma pataSeq_restartIdx_eq_of_outerIdx_eq {Y : Set E} {hne : Y.Nonempty}
    {hcomp : IsComplete Y} {hconv : Convex ℝ Y} {F G : E → E} {barEps barTau gamma : ℕ → ℝ}
    {y₀ : E} {k : ℕ}
    (heq : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).outerIdx =
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx) :
    (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).restartIdx =
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).restartIdx := by
  rcases pataSeq_step_cases Y hne hcomp hconv F G barEps barTau gamma y₀ k with h | h
  · omega
  · exact h.2.2

private lemma pataSeq_restartIdx_eq_of_outerIdx_succ {Y : Set E} {hne : Y.Nonempty}
    {hcomp : IsComplete Y} {hconv : Convex ℝ Y} {F G : E → E} {barEps barTau gamma : ℕ → ℝ}
    {y₀ : E} {k : ℕ}
    (hsucc : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).outerIdx =
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx + 1) :
    (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).restartIdx = k + 1 := by
  rcases pataSeq_step_cases Y hne hcomp hconv F G barEps barTau gamma y₀ k with h | h
  · exact h.2.2
  · omega

private lemma pataSeq_outerIdx_succ_of_trigger {Y : Set E} {hne : Y.Nonempty}
    {hcomp : IsComplete Y} {hconv : Convex ℝ Y} {F G : E → E} {barEps barTau gamma : ℕ → ℝ}
    {y₀ : E} {k : ℕ}
    (htrig : IsApproxVISol Y
      (tikhonovOp F G (barTau (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx))
      (barEps (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx)
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).z) :
    (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).outerIdx =
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx + 1 := by
  rcases pataSeq_step_cases Y hne hcomp hconv F G barEps barTau gamma y₀ k with h | h
  · exact h.2.1
  · exact False.elim (h.1 htrig)

/-- When `outerIdx` is bounded above along `pataSeq`, there exist a terminal outer index `i₀`
and a final restart step `k0` from which `outerIdx` remains constant and step `(S.4)` never
triggers. -/
private lemma exists_terminal_outer_cycle {Y : Set E} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E)
    (hbdd : ∃ B : ℕ, ∀ k,
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx < B) :
    ∃ k0 i₀ : ℕ,
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k0).outerIdx = i₀ ∧
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k0).restartIdx = k0 ∧
      (∀ j ≥ k0,
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ j).outerIdx = i₀ ∧
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ j).restartIdx = k0 ∧
        ¬ IsApproxVISol Y (tikhonovOp F G (barTau i₀)) (barEps i₀)
          (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (j + 1)).z) := by
  classical
  let s := pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀
  have hub_ex : ∃ B : ℕ, ∀ k, (s k).outerIdx ≤ B := by
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨B, fun k ↦ Nat.le_of_lt (hB k)⟩
  let i₀ := Nat.find hub_ex
  have hi₀_ub : ∀ k, (s k).outerIdx ≤ i₀ := Nat.find_spec hub_ex
  have hi₀_att : ∃ k, (s k).outerIdx = i₀ := by
    by_cases hi0 : i₀ = 0
    · refine ⟨0, ?_⟩
      have h0 := hi₀_ub 0
      omega
    · obtain ⟨m, hm⟩ : ∃ m, i₀ = m + 1 := ⟨i₀ - 1, by omega⟩
      have hnot : ¬ ∀ k, (s k).outerIdx ≤ m := Nat.find_min hub_ex (by omega)
      push Not at hnot
      obtain ⟨k, hk⟩ := hnot
      have hle := hi₀_ub k
      exact ⟨k, by omega⟩
  let k0 := Nat.find hi₀_att
  have hk0_out : (s k0).outerIdx = i₀ := Nat.find_spec hi₀_att
  have hk0_rest : (s k0).restartIdx = k0 := by
    cases hk0 : k0 with
    | zero =>
      dsimp only [s]
      rw [pataSeq_zero]
      rfl
    | succ k' =>
      have hk'_ne : (s k').outerIdx ≠ i₀ := Nat.find_min hi₀_att (by omega)
      have hk'_le : (s k').outerIdx ≤ (s (k' + 1)).outerIdx :=
        pataSeq_outerIdx_mono Y hne hcomp hconv F G barEps barTau gamma y₀ (Nat.le_succ k')
      have hstep := pataSeq_outerIdx_le_succ Y hne hcomp hconv F G barEps barTau gamma y₀ k'
      have hk1_out : (s (k' + 1)).outerIdx = i₀ := by simpa [hk0] using hk0_out
      dsimp only [s] at hk'_ne hk'_le hk1_out
      exact pataSeq_restartIdx_eq_of_outerIdx_succ (by omega)
  refine ⟨k0, i₀, hk0_out, hk0_rest, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have hout1 : (s (k0 + 1)).outerIdx = i₀ := by
      have hge := pataSeq_outerIdx_mono Y hne hcomp hconv F G barEps barTau gamma y₀
        (Nat.le_succ k0)
      have hle := hi₀_ub (k0 + 1)
      dsimp only [s] at hge hle hk0_out ⊢
      rw [Nat.succ_eq_add_one] at hge
      omega
    have hnot : ¬ IsApproxVISol Y (tikhonovOp F G (barTau i₀)) (barEps i₀) (s (k0 + 1)).z := by
      intro htrig
      rw [← hk0_out] at htrig
      have hadv := pataSeq_outerIdx_succ_of_trigger htrig
      dsimp only [s] at hout1 hk0_out
      omega
    exact ⟨hk0_out, hk0_rest, hnot⟩
  | succ j hj_ge ih =>
    obtain ⟨hj_out, hj_rest, _⟩ := ih
    have hj1_out : (s (j + 1)).outerIdx = i₀ := by
      have hge := pataSeq_outerIdx_mono Y hne hcomp hconv F G barEps barTau gamma y₀
        (Nat.le_succ j)
      have hle := hi₀_ub (j + 1)
      dsimp only [s] at hge hj_out hle ⊢
      rw [Nat.succ_eq_add_one] at hge
      omega
    have hj2_out : (s (j + 2)).outerIdx = i₀ := by
      have hge := pataSeq_outerIdx_mono Y hne hcomp hconv F G barEps barTau gamma y₀
        (Nat.le_succ (j + 1))
      have hle := hi₀_ub (j + 2)
      dsimp only [s] at hge hj1_out hle ⊢
      rw [show (j + 1).succ = j + 2 from rfl] at hge
      omega
    have hj1_rest : (s (j + 1)).restartIdx = k0 := by
      rw [← hj_rest]
      exact pataSeq_restartIdx_eq_of_outerIdx_eq (hj1_out.trans hj_out.symm)
    have hnot_j1 : ¬ IsApproxVISol Y (tikhonovOp F G (barTau i₀)) (barEps i₀) (s (j + 2)).z := by
      intro htrig
      rw [← hj1_out] at htrig
      have hadv := pataSeq_outerIdx_succ_of_trigger htrig
      dsimp only [s] at hj1_out hj2_out
      rw [show j + 1 + 1 = j + 2 from rfl] at hadv
      omega
    exact ⟨hj1_out, hj1_rest, hnot_j1⟩

/-- Uniform approximate primal VI criterion around a Minty solution `z ∈ Y` of a continuous
operator `Ψ` on a compact set `Y`. -/
private lemma isApproxVISol_of_minty_near {Y : Set E} (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) {Ψ : E → E} (hΨ_mono : GameTheory.IsMonotoneOperatorOn Y Ψ)
    (hΨ_cont : ContinuousOn Ψ Y) {z x : E} (hz : z ∈ Y) (hx : x ∈ Y)
    (hminty : ∀ v ∈ Y, 0 ≤ inner ℝ (Ψ v) (v - z)) {ε : ℝ}
    (hnear : ‖Ψ x - Ψ z‖ * Metric.diam Y + opSupNorm Y Ψ * ‖z - x‖ ≤ ε) :
    IsApproxVISol Y Ψ ε x := by
  have hsol : GameTheory.IsVariationalInequalitySol Y Ψ z :=
    (GameTheory.isVariationalInequalitySol_iff_minty hY_conv hΨ_mono hΨ_cont).mpr ⟨hz, hminty⟩
  rw [GameTheory.isVariationalInequalitySol_iff] at hsol
  rw [isApproxVISol_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  have hsplit : inner ℝ (Ψ x) (y - x) =
      inner ℝ (Ψ z) (y - z) + inner ℝ (Ψ x - Ψ z) (y - z) + inner ℝ (Ψ x) (z - x) := by
    have hyx : y - x = (y - z) + (z - x) := by abel
    have hψ : Ψ x = Ψ z + (Ψ x - Ψ z) := by abel
    rw [hyx, inner_add_right]
    conv_lhs =>
      arg 1
      rw [hψ, inner_add_left]
  have hb1 : -(‖Ψ x - Ψ z‖ * Metric.diam Y) ≤ inner ℝ (Ψ x - Ψ z) (y - z) := by
    have hcs := real_inner_le_norm (-(Ψ x - Ψ z)) (y - z)
    rw [inner_neg_left, norm_neg] at hcs
    have hmul : ‖Ψ x - Ψ z‖ * ‖y - z‖ ≤ ‖Ψ x - Ψ z‖ * Metric.diam Y :=
      mul_le_mul_of_nonneg_left (norm_sub_le_diam hY_comp hy hz) (norm_nonneg _)
    linarith
  have hb2 : -(opSupNorm Y Ψ * ‖z - x‖) ≤ inner ℝ (Ψ x) (z - x) := by
    have hcs := real_inner_le_norm (-Ψ x) (z - x)
    rw [inner_neg_left, norm_neg] at hcs
    have hmul : ‖Ψ x‖ * ‖z - x‖ ≤ opSupNorm Y Ψ * ‖z - x‖ :=
      mul_le_mul_of_nonneg_right (norm_le_opSupNorm hY_comp hΨ_cont hx) (norm_nonneg _)
    linarith
  have hz_ineq : 0 ≤ inner ℝ (Ψ z) (y - z) := hsol.2 y hy
  linarith

/-- Theorem `th:conv2` (first part): under conditions `eq: conditions for convergence`, the outer
iteration index `outerIdx` of PATA diverges to `+∞`. -/
theorem pata_outerIdx_tendsto_atTop {Y : Set E} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn Y F)
    (hG_mono : GameTheory.IsMonotoneOperatorOn Y G)
    (hF_cont : ContinuousOn F Y) (hG_cont : ContinuousOn G Y)
    {y₀ : E} (hy₀ : y₀ ∈ Y) {gamma barTau barEps : ℕ → ℝ}
    (hgamma_pos : ∀ k, 0 < gamma k)
    (hgamma_sum : Tendsto (fun K ↦ ∑ k ∈ Finset.range (K + 1), gamma k) atTop atTop)
    (hgamma_ratio : Tendsto (fun K ↦ (∑ k ∈ Finset.range (K + 1), gamma k ^ 2) /
      (∑ k ∈ Finset.range (K + 1), gamma k)) atTop (nhds 0))
    (hbarTau_pos : ∀ i, 0 < barTau i)
    {c β : ℝ} (hc : 0 < c) (hbarEps : ∀ i, barEps i = c / (barTau i) ^ β) :
    Tendsto
      (fun k ↦ (pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀ k).outerIdx)
      atTop atTop := by
  let s := pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
  have hmono : Monotone (fun k ↦ (s k).outerIdx) :=
    pataSeq_outerIdx_mono Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
  by_contra hnot_tendsto
  have hbdd : ∃ B : ℕ, ∀ k, (s k).outerIdx < B := by
    by_contra hnbdd
    push Not at hnbdd
    apply hnot_tendsto
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨k₀, hk₀⟩ := hnbdd B
    exact ⟨k₀, fun k hk ↦ hk₀.trans (hmono hk)⟩
  obtain ⟨k0, i₀, hk0_out, hk0_rest, hstay⟩ :=
    exists_terminal_outer_cycle hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀ hbdd
  let Ψ := tikhonovOp F G (barTau i₀)
  let y₀' := (s k0).y
  have hy₀' : y₀' ∈ Y :=
    pataSeq_y_mem Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma hy₀ k0
  have hΨ_mono : GameTheory.IsMonotoneOperatorOn Y Ψ :=
    isMonotoneOperatorOn_tikhonovOp hF_mono hG_mono (hbarTau_pos i₀).le
  have hΨ_cont : ContinuousOn Ψ Y :=
    continuousOn_tikhonovOp hF_cont hG_cont (barTau i₀)
  let δ : ℕ → ℝ := fun m ↦
    (Metric.diam Y ^ 2 + (∑ j ∈ Finset.range (m + 1), gamma j ^ 2) * opSupNorm Y Ψ ^ 2) /
      (2 * ∑ j ∈ Finset.range (m + 1), gamma j)
  have hδ_lim : Tendsto δ atTop (nhds 0) := by
    have hsplit : δ = fun m ↦
        (Metric.diam Y ^ 2 / 2) * (∑ j ∈ Finset.range (m + 1), gamma j)⁻¹ +
          (opSupNorm Y Ψ ^ 2 / 2) *
            ((∑ j ∈ Finset.range (m + 1), gamma j ^ 2) /
              (∑ j ∈ Finset.range (m + 1), gamma j)) := by
      ext m
      dsimp only [δ]
      field_simp
    rw [hsplit]
    have h1 : Tendsto (fun m ↦
        (Metric.diam Y ^ 2 / 2) * (∑ j ∈ Finset.range (m + 1), gamma j)⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hgamma_sum).const_mul (Metric.diam Y ^ 2 / 2)
    have h2 : Tendsto (fun m ↦
        (opSupNorm Y Ψ ^ 2 / 2) *
          ((∑ j ∈ Finset.range (m + 1), gamma j ^ 2) /
            (∑ j ∈ Finset.range (m + 1), gamma j))) atTop (nhds 0) := by
      simpa using hgamma_ratio.const_mul (opSupNorm Y Ψ ^ 2 / 2)
    simpa using h1.add h2
  have hz_cycle : ∀ m ≥ 1, (s (k0 + m)).z =
      innerAvgSeq Y hY_ne hY_comp.isComplete hY_conv Ψ gamma y₀' m := by
    intro m hm
    have hcyc := pataSeq_inner_cycle_eq Y hY_ne hY_comp.isComplete hY_conv F G
      barEps barTau gamma y₀ (Nat.le_add_right k0 m)
      (fun j hj1 hj2 ↦ ⟨(hstay j hj1).1, (hstay j hj1).2.1⟩)
    have hsub : k0 + m - k0 = m := Nat.add_sub_cancel_left k0 m
    rw [hsub] at hcyc
    exact hcyc.2 hm
  let u : ℕ → E := fun n ↦ (s (k0 + (n + 1))).z
  have hu_mem : ∀ n, u n ∈ Y := fun n ↦
    pataSeq_z_mem Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma hy₀ hgamma_pos
      (k0 + (n + 1))
  obtain ⟨z, hzY, φ, hφ_mono, hφ_lim⟩ := hY_comp.tendsto_subseq hu_mem
  have hφ1_top : Tendsto (fun n ↦ φ n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
  have hminty : ∀ v ∈ Y, 0 ≤ inner ℝ (Ψ v) (v - z) := by
    intro v hv
    have h1 : Tendsto (fun n ↦ -δ (φ n + 1)) atTop (nhds 0) := by
      simpa using (hδ_lim.comp hφ1_top).neg
    have h2 : Tendsto (fun n ↦ inner ℝ (Ψ v) (v - (u ∘ φ) n)) atTop
        (nhds (inner ℝ (Ψ v) (v - z))) :=
      (continuous_const.inner (continuous_const.sub continuous_id)).tendsto z |>.comp hφ_lim
    refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n ↦ ?_)
    have hdual := innerAvgSeq_isApproxDualVISol hY_ne hY_comp.isComplete hY_conv hY_comp
      hΨ_mono hΨ_cont hgamma_pos hy₀' (φ n + 1)
    have hgap := hdual.le_inner hv
    rw [← hz_cycle (φ n + 1) (by omega)] at hgap
    exact hgap
  have hε_pos : 0 < barEps i₀ := by
    rw [hbarEps i₀]
    exact div_pos hc (Real.rpow_pos_of_pos (hbarTau_pos i₀) β)
  have hΨ_lim : Tendsto (fun n ↦ Ψ ((u ∘ φ) n)) atTop (nhds (Ψ z)) := by
    have hwithin : Tendsto (u ∘ φ) atTop (nhdsWithin z Y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun n ↦ hu_mem (φ n))
    exact (hΨ_cont.continuousWithinAt hzY).tendsto.comp hwithin
  have herr_lim : Tendsto (fun n ↦
      ‖Ψ ((u ∘ φ) n) - Ψ z‖ * Metric.diam Y + opSupNorm Y Ψ * ‖z - (u ∘ φ) n‖)
      atTop (nhds 0) := by
    have hlim1 : Tendsto (fun n ↦ ‖Ψ ((u ∘ φ) n) - Ψ z‖ * Metric.diam Y) atTop (nhds 0) := by
      have hsub : Tendsto (fun n ↦ Ψ ((u ∘ φ) n) - Ψ z) atTop (nhds 0) := by
        simpa using hΨ_lim.sub (tendsto_const_nhds (x := Ψ z))
      simpa using hsub.norm.mul_const (Metric.diam Y)
    have hlim2 : Tendsto (fun n ↦ opSupNorm Y Ψ * ‖z - (u ∘ φ) n‖) atTop (nhds 0) := by
      have hsub : Tendsto (fun n ↦ z - (u ∘ φ) n) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := z)).sub hφ_lim
      simpa using hsub.norm.const_mul (opSupNorm Y Ψ)
    simpa using hlim1.add hlim2
  obtain ⟨n, hn⟩ := (herr_lim.eventually (Iic_mem_nhds hε_pos)).exists
  have happrox : IsApproxVISol Y Ψ (barEps i₀) ((u ∘ φ) n) :=
    isApproxVISol_of_minty_near hY_comp hY_conv hΨ_mono hΨ_cont hzY (hu_mem (φ n)) hminty hn
  have hcontra := (hstay (k0 + φ n) (Nat.le_add_right k0 (φ n))).2.2
  have hidx_eq : k0 + φ n + 1 = k0 + (φ n + 1) := by omega
  rw [hidx_eq] at hcontra
  exact hcontra happrox

private lemma tendsto_rpow_zero_of_nonneg {u : ℕ → ℝ} (hu_nonneg : ∀ n, 0 ≤ u n)
    (hu_lim : Tendsto u atTop (nhds 0)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n ↦ u n ^ p) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hu_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu_lim ((ε / 2) ^ p⁻¹) (Real.rpow_pos_of_pos (half_pos hε) p⁻¹)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hun := hu_nonneg n
  have hlt : u n < (ε / 2) ^ p⁻¹ := by
    simpa [Real.dist_eq, abs_of_nonneg hun] using hN n hn
  have hle : u n ^ p ≤ ((ε / 2) ^ p⁻¹) ^ p := Real.rpow_le_rpow hun hlt.le hp.le
  rw [← Real.rpow_mul (half_pos hε).le, inv_mul_cancel₀ hp.ne', Real.rpow_one] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hun p)]
  linarith

/-- Every cluster point of the outer sequence `{w^i}` generated by PATA is a solution of the
nested variational inequality `VI(G, SOL(F, Y))`. -/
theorem pata_clusterPt_isNestedVISol {Y : Set E} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn Y F)
    (hG_mono : GameTheory.IsMonotoneOperatorOn Y G)
    (hF_cont : ContinuousOn F Y) (hG_cont : ContinuousOn G Y)
    {y₀ : E} (hy₀ : y₀ ∈ Y) {gamma barTau barEps : ℕ → ℝ}
    (hgamma_pos : ∀ k, 0 < gamma k)
    (hgamma_sum : Tendsto (fun K ↦ ∑ k ∈ Finset.range (K + 1), gamma k) atTop atTop)
    (hgamma_ratio : Tendsto (fun K ↦ (∑ k ∈ Finset.range (K + 1), gamma k ^ 2) /
      (∑ k ∈ Finset.range (K + 1), gamma k)) atTop (nhds 0))
    (hbarTau_pos : ∀ i, 0 < barTau i)
    (hbarTau_tendsto : Tendsto (fun i ↦ (barTau i)⁻¹) atTop (nhds 0))
    {c β : ℝ} (hc : 0 < c) (hbeta : 1 < β) (hbarEps : ∀ i, barEps i = c / (barTau i) ^ β)
    {wStar : E}
    (hclust : MapClusterPt wStar atTop
      (pataOuterSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀)) :
    IsNestedVISol Y F G wStar := by
  let w := pataOuterSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
  have hout_top := pata_outerIdx_tendsto_atTop hY_ne hY_comp hY_conv hF_mono hG_mono
    hF_cont hG_cont hy₀ hgamma_pos hgamma_sum hgamma_ratio hbarTau_pos hc hbarEps
  have hw_spec : ∀ m : ℕ, IsApproxVISol Y (tikhonovOp F G (barTau m)) (barEps m) (w (m + 1)) := by
    intro m
    exact pataOuterSeq_spec Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀ m
      ((tendsto_atTop.mp hout_top (m + 1)).exists)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := subseq_tendsto_of_neBot hclust
  let m : ℕ → ℕ := fun n ↦ φ (n + 1) - 1
  have hm_succ : ∀ n, m n + 1 = φ (n + 1) := by
    intro n
    have hge : n + 1 ≤ φ (n + 1) := hφ_mono.id_le (n + 1)
    dsimp only [m]
    omega
  have hm_top : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_id
    have hge : n + 1 ≤ φ (n + 1) := hφ_mono.id_le (n + 1)
    change n ≤ φ (n + 1) - 1
    omega
  have hw_sub_lim : Tendsto (fun n ↦ w (m n + 1)) atTop (nhds wStar) := by
    have hsub : (fun n ↦ w (m n + 1)) = fun n ↦ (w ∘ φ) (n + 1) := by
      ext n
      simp [hm_succ n]
    rw [hsub]
    exact hφ_lim.comp (tendsto_add_atTop_nat 1)
  have hwStarY : wStar ∈ Y :=
    hY_comp.isClosed.mem_of_tendsto hw_sub_lim (Eventually.of_forall fun n ↦ (hw_spec (m n)).mem)
  have hw_within : Tendsto (fun n ↦ w (m n + 1)) atTop (nhdsWithin wStar Y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_sub_lim
      (Eventually.of_forall fun n ↦ (hw_spec (m n)).mem)
  have hF_lim : Tendsto (fun n ↦ F (w (m n + 1))) atTop (nhds (F wStar)) :=
    (hF_cont.continuousWithinAt hwStarY).tendsto.comp hw_within
  have hG_lim : Tendsto (fun n ↦ G (w (m n + 1))) atTop (nhds (G wStar)) :=
    (hG_cont.continuousWithinAt hwStarY).tendsto.comp hw_within
  have htau_sub : Tendsto (fun n ↦ (barTau (m n))⁻¹) atTop (nhds 0) :=
    hbarTau_tendsto.comp hm_top
  have htau_nonneg : ∀ n, 0 ≤ (barTau (m n))⁻¹ := fun n ↦ inv_nonneg.mpr (hbarTau_pos (m n)).le
  have hlow_err_lim : Tendsto (fun n ↦
      -(c * (barTau (m n))⁻¹ ^ β + (barTau (m n))⁻¹ * (opSupNorm Y G * Metric.diam Y)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦ c * (barTau (m n))⁻¹ ^ β) atTop (nhds 0) := by
      have hpow := tendsto_rpow_zero_of_nonneg htau_nonneg htau_sub (by linarith : 0 < β)
      simpa using hpow.const_mul c
    have h2 : Tendsto (fun n ↦ (barTau (m n))⁻¹ * (opSupNorm Y G * Metric.diam Y))
        atTop (nhds 0) := by
      simpa using htau_sub.mul_const (opSupNorm Y G * Metric.diam Y)
    simpa using (h1.add h2).neg
  have hup_err_lim : Tendsto (fun n ↦ -(c * (barTau (m n))⁻¹ ^ (β - 1))) atTop (nhds 0) := by
    have hpow := tendsto_rpow_zero_of_nonneg htau_nonneg htau_sub (by linarith : 0 < β - 1)
    simpa using (hpow.const_mul c).neg
  have hwStar_sol : wStar ∈ solSet Y F := by
    rw [mem_solSet_iff, GameTheory.isVariationalInequalitySol_iff]
    refine ⟨hwStarY, fun y hyY ↦ ?_⟩
    have hinner_lim : Tendsto (fun n ↦ inner ℝ (F (w (m n + 1))) (y - w (m n + 1)))
        atTop (nhds (inner ℝ (F wStar) (y - wStar))) :=
      hF_lim.inner (tendsto_const_nhds.sub hw_sub_lim)
    refine le_of_tendsto_of_tendsto hlow_err_lim hinner_lim (Eventually.of_forall fun n ↦ ?_)
    have htau_pos := hbarTau_pos (m n)
    have hε_eq : barEps (m n) = c * (barTau (m n))⁻¹ ^ β := by
      rw [hbarEps (m n), div_eq_mul_inv, Real.inv_rpow htau_pos.le]
    have hlow := approxVISol_tikhonov_imp_lower hY_comp hG_cont htau_pos (hw_spec (m n))
      (by rw [hε_eq])
    exact hlow.le_inner hyY
  rw [isNestedVISol_iff, GameTheory.isVariationalInequalitySol_iff]
  refine ⟨hwStar_sol, fun y hy_sol ↦ ?_⟩
  have hinner_lim : Tendsto (fun n ↦ inner ℝ (G (w (m n + 1))) (y - w (m n + 1)))
      atTop (nhds (inner ℝ (G wStar) (y - wStar))) :=
    hG_lim.inner (tendsto_const_nhds.sub hw_sub_lim)
  refine le_of_tendsto_of_tendsto hup_err_lim hinner_lim (Eventually.of_forall fun n ↦ ?_)
  have htau_pos := hbarTau_pos (m n)
  have hε_eq : barEps (m n) * barTau (m n) = c * (barTau (m n))⁻¹ ^ (β - 1) := by
    rw [hbarEps (m n), Real.rpow_sub (inv_pos.mpr htau_pos), Real.rpow_one,
      Real.inv_rpow htau_pos.le]
    field_simp [htau_pos.ne', (Real.rpow_pos_of_pos htau_pos β).ne']
  have hup := approxVISol_tikhonov_imp_upper hF_mono htau_pos (hw_spec (m n)) (by rw [hε_eq])
  exact hup y hy_sol

/-- On a compact set `Y`, the outer sequence `{w^i}` generated by PATA admits at least one
cluster point, and hence at least one limit point solving `VI(G, SOL(F, Y))`. -/
theorem pata_exists_clusterPt_isNestedVISol {Y : Set E} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn Y F)
    (hG_mono : GameTheory.IsMonotoneOperatorOn Y G)
    (hF_cont : ContinuousOn F Y) (hG_cont : ContinuousOn G Y)
    {y₀ : E} (hy₀ : y₀ ∈ Y) {gamma barTau barEps : ℕ → ℝ}
    (hgamma_pos : ∀ k, 0 < gamma k)
    (hgamma_sum : Tendsto (fun K ↦ ∑ k ∈ Finset.range (K + 1), gamma k) atTop atTop)
    (hgamma_ratio : Tendsto (fun K ↦ (∑ k ∈ Finset.range (K + 1), gamma k ^ 2) /
      (∑ k ∈ Finset.range (K + 1), gamma k)) atTop (nhds 0))
    (hbarTau_pos : ∀ i, 0 < barTau i)
    (hbarTau_tendsto : Tendsto (fun i ↦ (barTau i)⁻¹) atTop (nhds 0))
    {c β : ℝ} (hc : 0 < c) (hbeta : 1 < β) (hbarEps : ∀ i, barEps i = c / (barTau i) ^ β) :
    ∃ wStar : E,
      MapClusterPt wStar atTop
        (pataOuterSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀) ∧
      IsNestedVISol Y F G wStar := by
  let w := pataOuterSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
  have hout_top := pata_outerIdx_tendsto_atTop hY_ne hY_comp hY_conv hF_mono hG_mono
    hF_cont hG_cont hy₀ hgamma_pos hgamma_sum hgamma_ratio hbarTau_pos hc hbarEps
  have hw_mem : ∀ m : ℕ, w (m + 1) ∈ Y := fun m ↦
    (pataOuterSeq_spec Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀ m
      ((tendsto_atTop.mp hout_top (m + 1)).exists)).mem
  obtain ⟨wStar, _, φ, hφ_mono, hφ_lim⟩ := hY_comp.tendsto_subseq hw_mem
  let ψ : ℕ → ℕ := fun n ↦ φ n + 1
  have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) 1
  have hψ_lim : Tendsto (w ∘ ψ) atTop (nhds wStar) := hφ_lim
  have hclust : MapClusterPt wStar atTop w :=
    neBot_of_le (le_inf hψ_lim (Filter.map_mono hψ_mono.tendsto_atTop))
  exact ⟨wStar, hclust, pata_clusterPt_isNestedVISol hY_ne hY_comp hY_conv hF_mono hG_mono
    hF_cont hG_cont hy₀ hgamma_pos hgamma_sum hgamma_ratio hbarTau_pos hbarTau_tendsto
    hc hbeta hbarEps hclust⟩

end AsymptoticConvergence

section ComplexityConstants

/-- First polynomial complexity constant $C_1 = (D^2 + \frac{5}{4}(R + H)^2)^2$. -/
noncomputable def pataC1 (D R H : ℝ) : ℝ :=
  (D ^ 2 + (5 / 4) * (R + H) ^ 2) ^ 2

/-- Definitional unfolding of `pataC1`. -/
lemma pataC1_def (D R H : ℝ) :
    pataC1 D R H = (D ^ 2 + (5 / 4) * (R + H) ^ 2) ^ 2 := by
  unfold pataC1
  rfl

/-- Second polynomial complexity constant $C_{2,\eta} = ((R + H)^2 / (4\eta))^{2 / (1 - 2\eta)}$. -/
noncomputable def pataC2 (R H η : ℝ) : ℝ :=
  ((R + H) ^ 2 / (4 * η)) ^ ((2 : ℝ) / (1 - 2 * η))

/-- Definitional unfolding of `pataC2`. -/
lemma pataC2_def (R H η : ℝ) :
    pataC2 R H η = ((R + H) ^ 2 / (4 * η)) ^ ((2 : ℝ) / (1 - 2 * η)) := by
  unfold pataC2
  rfl

/-- Outer iteration threshold $I_{\max} = \lceil \max\{1 / \delta_{\mathrm{up}},
(H + 1) / \widehat{\delta}_{\mathrm{low}}\} \rceil$. -/
noncomputable def pataImax (H δ_up δ_low_hat : ℝ) : ℕ :=
  ⌈max (1 / δ_up) ((H + 1) / δ_low_hat)⌉₊

/-- Definitional unfolding of `pataImax`. -/
lemma pataImax_def (H δ_up δ_low_hat : ℝ) :
    pataImax H δ_up δ_low_hat = ⌈max (1 / δ_up) ((H + 1) / δ_low_hat)⌉₊ := by
  unfold pataImax
  rfl

/-- Per-stage inner iteration bound $M$ for the multi-stage complexity estimate. -/
private noncomputable def pataStageBound (D R H LΦ δ_up δ_low_hat η : ℝ) : ℕ :=
  let I := pataImax H δ_up δ_low_hat
  ⌈max ((I : ℝ) ^ 8 * ((D + R + H) ^ 4 / (1 - LΦ) ^ 2) * pataC1 D R H)
    ((I : ℝ) ^ ((8 : ℝ) / (1 - 2 * η)) *
      ((D + R + H) ^ ((4 : ℝ) / (1 - 2 * η)) / (1 - LΦ) ^ ((2 : ℝ) / (1 - 2 * η))) *
      pataC2 R H η)⌉₊

private lemma pataStageBound_pos {D R H LΦ δ_up δ_low_hat η : ℝ}
    (hD0 : 0 ≤ D) (h_nondeg : 0 < D + R + H) (hL : LΦ < 1) (hδ_up0 : 0 < δ_up) :
    1 ≤ pataStageBound D R H LΦ δ_up δ_low_hat η := by
  dsimp only [pataStageBound]
  have hI_ge1 : 1 ≤ pataImax H δ_up δ_low_hat := by
    rw [pataImax_def]
    exact Nat.ceil_pos.mpr (lt_max_of_lt_left (div_pos one_pos hδ_up0))
  have hI_pos : (0 : ℝ) < (pataImax H δ_up δ_low_hat : ℝ) := Nat.cast_pos.mpr hI_ge1
  have h1L : 0 < 1 - LΦ := sub_pos.mpr hL
  have hc1_pos : 0 < pataC1 D R H := by
    rw [pataC1_def]
    have hinner_pos : 0 < D ^ 2 + (5 / 4) * (R + H) ^ 2 := by
      rcases lt_or_eq_of_le hD0 with hDpos | hD0'
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hDpos)
          (mul_nonneg (by norm_num) (sq_nonneg _))
      · have hRH : 0 < R + H := by linarith
        exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (by norm_num) (sq_pos_of_pos hRH))
    exact sq_pos_of_pos hinner_pos
  exact Nat.ceil_pos.mpr (lt_max_of_lt_left (by positivity))

/-- Total iteration complexity bound $\sigma$ for PATA. -/
noncomputable def pataSigma (D R H LΦ δ_up δ_low_hat η : ℝ) : ℕ :=
  let I := pataImax H δ_up δ_low_hat
  (I + 1) * ⌈max ((I : ℝ) ^ 8 * ((D + R + H) ^ 4 / (1 - LΦ) ^ 2) * pataC1 D R H)
    ((I : ℝ) ^ ((8 : ℝ) / (1 - 2 * η)) *
      ((D + R + H) ^ ((4 : ℝ) / (1 - 2 * η)) / (1 - LΦ) ^ ((2 : ℝ) / (1 - 2 * η))) *
      pataC2 R H η)⌉₊

/-- Definitional unfolding of `pataSigma`. -/
lemma pataSigma_def (D R H LΦ δ_up δ_low_hat η : ℝ) :
    pataSigma D R H LΦ δ_up δ_low_hat η =
      let I := pataImax H δ_up δ_low_hat
      (I + 1) * ⌈max ((I : ℝ) ^ 8 * ((D + R + H) ^ 4 / (1 - LΦ) ^ 2) * pataC1 D R H)
        ((I : ℝ) ^ ((8 : ℝ) / (1 - 2 * η)) *
          ((D + R + H) ^ ((4 : ℝ) / (1 - 2 * η)) / (1 - LΦ) ^ ((2 : ℝ) / (1 - 2 * η))) *
          pataC2 R H η)⌉₊ := by
  unfold pataSigma
  rfl

/-- Single-stage outer parameter $\bar{I}_{\max} = \lceil (H D + 1) / \delta \rceil$. -/
noncomputable def pataEasyImax (H D δ : ℝ) : ℕ :=
  ⌈(H * D + 1) / δ⌉₊

/-- Definitional unfolding of `pataEasyImax`. -/
lemma pataEasyImax_def (H D δ : ℝ) :
    pataEasyImax H D δ = ⌈(H * D + 1) / δ⌉₊ := by
  unfold pataEasyImax
  rfl

/-- Single-stage iteration complexity bound $\bar{\sigma}$ with fixed regularization. -/
noncomputable def pataEasySigma (D R H δ η : ℝ) : ℕ :=
  let I := pataEasyImax H D δ
  ⌈max ((I : ℝ) ^ 4 * pataC1 D R H) ((I : ℝ) ^ ((4 : ℝ) / (1 - 2 * η)) * pataC2 R H η)⌉₊

/-- Definitional unfolding of `pataEasySigma`. -/
lemma pataEasySigma_def (D R H δ η : ℝ) :
    pataEasySigma D R H δ η =
      let I := pataEasyImax H D δ
      ⌈max ((I : ℝ) ^ 4 * pataC1 D R H) ((I : ℝ) ^ ((4 : ℝ) / (1 - 2 * η)) * pataC2 R H η)⌉₊ := by
  unfold pataEasySigma
  rfl

end ComplexityConstants

section FiniteTermination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator supremum norm bound `opSupNorm Y (tikhonovOp F G τ) ≤ opSupNorm Y F + opSupNorm Y G`
for `1 ≤ τ`. -/
private lemma opSupNorm_tikhonovOp_le_of_one_le {Y : Set E} (hY_ne : Y.Nonempty)
    (hY_comp : IsCompact Y) {F G : E → E} (hF_cont : ContinuousOn F Y)
    (hG_cont : ContinuousOn G Y) {τ : ℝ} (hτ : 1 ≤ τ) :
    opSupNorm Y (tikhonovOp F G τ) ≤ opSupNorm Y F + opSupNorm Y G := by
  rw [opSupNorm_def]
  refine csSup_le (hY_ne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact norm_tikhonovOp_le_of_one_le hY_ne hY_comp hF_cont hG_cont hτ hy

/-- Dual inner-cycle accuracy estimate `eq: dual error inner` for `polyStepsize (1 / 2) (1 / 2)`
and `1 ≤ τ`. -/
private lemma innerAvgSeq_tikhonov_isApproxDualVISol {Y : Set E} (hY_ne : Y.Nonempty)
    (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y) {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn Y F)
    (hG_mono : GameTheory.IsMonotoneOperatorOn Y G)
    (hF_cont : ContinuousOn F Y) (hG_cont : ContinuousOn G Y)
    {τ η : ℝ} (hτ : 1 ≤ τ) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {y₀ : E} (hy₀ : y₀ ∈ Y) {m : ℕ} (hm : 1 ≤ m) :
    let D := Metric.diam Y
    let R := opSupNorm Y F
    let H := opSupNorm Y G
    IsApproxDualVISol Y (tikhonovOp F G τ)
      (max ((pataC1 D R H) ^ ((1 : ℝ) / 2) / (m : ℝ) ^ ((1 : ℝ) / 2))
        ((pataC2 R H η) ^ ((1 - 2 * η) / 2) / (m : ℝ) ^ ((1 - 2 * η) / 2)))
      (innerAvgSeq Y hY_ne hY_comp.isComplete hY_conv (tikhonovOp F G τ)
        (polyStepsize (1 / 2) (1 / 2)) y₀ m) := by
  dsimp only
  set D := Metric.diam Y
  set R := opSupNorm Y F
  set H := opSupNorm Y G
  set Ψ := tikhonovOp F G τ
  set gamma := polyStepsize (1 / 2) (1 / 2)
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have hΨ_mono : GameTheory.IsMonotoneOperatorOn Y Ψ :=
    isMonotoneOperatorOn_tikhonovOp hF_mono hG_mono hτ_pos.le
  have hΨ_cont : ContinuousOn Ψ Y := continuousOn_tikhonovOp hF_cont hG_cont τ
  have hgamma_pos : ∀ j, 0 < gamma j := fun j ↦ polyStepsize_pos (by norm_num) j
  have hbase := innerAvgSeq_isApproxDualVISol hY_ne hY_comp.isComplete hY_conv hY_comp
    hΨ_mono hΨ_cont hgamma_pos hy₀ m
  rw [isApproxDualVISol_iff] at hbase ⊢
  refine ⟨hbase.1, fun y hy ↦ ?_⟩
  have hgap := hbase.2 y hy
  have hR_nonneg : 0 ≤ R := opSupNorm_nonneg hY_ne hY_comp hF_cont
  have hH_nonneg : 0 ≤ H := opSupNorm_nonneg hY_ne hY_comp hG_cont
  have hΨ_nonneg : 0 ≤ opSupNorm Y Ψ := opSupNorm_nonneg hY_ne hY_comp hΨ_cont
  have hΨ_le : opSupNorm Y Ψ ≤ R + H :=
    opSupNorm_tikhonovOp_le_of_one_le hY_ne hY_comp hF_cont hG_cont hτ
  have hΨ_sq : opSupNorm Y Ψ ^ 2 ≤ (R + H) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg hΨ_nonneg, abs_of_nonneg (add_nonneg hR_nonneg hH_nonneg)]
      exact hΨ_le)
  have hsum_ge : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ ∑ j ∈ Finset.range (m + 1), gamma j :=
    sum_polyStepsize_half_ge hm
  have hsum_sq_le : (∑ j ∈ Finset.range (m + 1), gamma j ^ 2) ≤
      5 / 4 + (1 / (4 * η)) * (m : ℝ) ^ η :=
    sum_polyStepsize_half_sq_le hm hη0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden_pos : 0 < 2 * (m : ℝ) ^ ((1 : ℝ) / 2) :=
    mul_pos two_pos (Real.rpow_pos_of_pos hm_pos _)
  have hnum_le : D ^ 2 + (∑ j ∈ Finset.range (m + 1), gamma j ^ 2) * opSupNorm Y Ψ ^ 2 ≤
      D ^ 2 + (5 / 4 + (1 / (4 * η)) * (m : ℝ) ^ η) * (R + H) ^ 2 := by
    have hprod : (∑ j ∈ Finset.range (m + 1), gamma j ^ 2) * opSupNorm Y Ψ ^ 2 ≤
        (5 / 4 + (1 / (4 * η)) * (m : ℝ) ^ η) * (R + H) ^ 2 :=
      mul_le_mul hsum_sq_le hΨ_sq (sq_nonneg _)
        (add_nonneg (by norm_num)
          (mul_nonneg (div_nonneg one_pos.le (by positivity)) (Real.rpow_nonneg hm_pos.le _)))
    linarith
  have hrhs_nonneg : 0 ≤ D ^ 2 + (5 / 4 + (1 / (4 * η)) * (m : ℝ) ^ η) * (R + H) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (add_nonneg (by norm_num)
      (mul_nonneg (div_nonneg one_pos.le (by positivity)) (Real.rpow_nonneg hm_pos.le _)))
      (sq_nonneg _))
  have hfrac_le :
      (D ^ 2 + (∑ j ∈ Finset.range (m + 1), gamma j ^ 2) * opSupNorm Y Ψ ^ 2) /
          (2 * ∑ j ∈ Finset.range (m + 1), gamma j) ≤
        (D ^ 2 + (5 / 4 + (1 / (4 * η)) * (m : ℝ) ^ η) * (R + H) ^ 2) /
          (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) :=
    div_le_div₀ hrhs_nonneg hnum_le hden_pos (mul_le_mul_of_nonneg_left hsum_ge two_pos.le)
  have hterm1 : (D ^ 2 + (5 / 4) * (R + H) ^ 2) / (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) =
      ((pataC1 D R H) ^ ((1 : ℝ) / 2) / (m : ℝ) ^ ((1 : ℝ) / 2)) / 2 := by
    have hnonneg : 0 ≤ D ^ 2 + (5 / 4) * (R + H) ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hc1 : (pataC1 D R H) ^ ((1 : ℝ) / 2) = D ^ 2 + (5 / 4) * (R + H) ^ 2 := by
      rw [pataC1_def, ← Real.rpow_natCast (D ^ 2 + (5 / 4) * (R + H) ^ 2) 2,
        ← Real.rpow_mul hnonneg]
      norm_num
    rw [hc1]
    ring
  have hterm2 : ((1 / (4 * η)) * (m : ℝ) ^ η * (R + H) ^ 2) / (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) =
      ((pataC2 R H η) ^ ((1 - 2 * η) / 2) / (m : ℝ) ^ ((1 - 2 * η) / 2)) / 2 := by
    have h12η : 0 < 1 - 2 * η := by linarith
    have hbase_nonneg : 0 ≤ (R + H) ^ 2 / (4 * η) := div_nonneg (sq_nonneg _) (by positivity)
    have hc2 : (pataC2 R H η) ^ ((1 - 2 * η) / 2) = (R + H) ^ 2 / (4 * η) := by
      rw [pataC2_def, ← Real.rpow_mul hbase_nonneg]
      have hexp : (2 : ℝ) / (1 - 2 * η) * ((1 - 2 * η) / 2) = 1 := by
        field_simp [h12η.ne']
      rw [hexp, Real.rpow_one]
    have hm_pow : (m : ℝ) ^ η / (m : ℝ) ^ ((1 : ℝ) / 2) =
        ((m : ℝ) ^ ((1 - 2 * η) / 2))⁻¹ := by
      rw [← Real.rpow_sub hm_pos, ← Real.rpow_neg hm_pos.le]
      congr 1
      ring
    rw [hc2]
    calc ((1 / (4 * η)) * (m : ℝ) ^ η * (R + H) ^ 2) / (2 * (m : ℝ) ^ ((1 : ℝ) / 2))
        = (((R + H) ^ 2 / (4 * η)) * ((m : ℝ) ^ η / (m : ℝ) ^ ((1 : ℝ) / 2))) / 2 := by ring
      _ = (((R + H) ^ 2 / (4 * η)) * ((m : ℝ) ^ ((1 - 2 * η) / 2))⁻¹) / 2 := by rw [hm_pow]
      _ = (((R + H) ^ 2 / (4 * η)) / (m : ℝ) ^ ((1 - 2 * η) / 2)) / 2 := by ring
  have hsplit_rhs : (D ^ 2 + (5 / 4 + (1 / (4 * η)) * (m : ℝ) ^ η) * (R + H) ^ 2) /
      (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) =
      (D ^ 2 + (5 / 4) * (R + H) ^ 2) / (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) +
        ((1 / (4 * η)) * (m : ℝ) ^ η * (R + H) ^ 2) / (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) := by
    ring
  have hmax : (D ^ 2 + (5 / 4 + (1 / (4 * η)) * (m : ℝ) ^ η) * (R + H) ^ 2) /
      (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) ≤
      max ((pataC1 D R H) ^ ((1 : ℝ) / 2) / (m : ℝ) ^ ((1 : ℝ) / 2))
        ((pataC2 R H η) ^ ((1 - 2 * η) / 2) / (m : ℝ) ^ ((1 - 2 * η) / 2)) := by
    rw [hsplit_rhs, hterm1, hterm2]
    linarith [le_max_left ((pataC1 D R H) ^ ((1 : ℝ) / 2) / (m : ℝ) ^ ((1 : ℝ) / 2))
      ((pataC2 R H η) ^ ((1 - 2 * η) / 2) / (m : ℝ) ^ ((1 - 2 * η) / 2)),
      le_max_right ((pataC1 D R H) ^ ((1 : ℝ) / 2) / (m : ℝ) ^ ((1 : ℝ) / 2))
      ((pataC2 R H η) ^ ((1 - 2 * η) / 2) / (m : ℝ) ^ ((1 - 2 * η) / 2))]
  linarith

/-- Sufficient iteration count for the dual error bound in `innerAvgSeq_tikhonov_isApproxDualVISol`
to fall below a target tolerance `ε_target > 0`. -/
private lemma dual_rate_le_of_ge_max {D R H η ε_target : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hε : 0 < ε_target) {m : ℕ} (hm : 1 ≤ m)
    (hm_ge : max (pataC1 D R H / ε_target ^ 2)
      (pataC2 R H η / ε_target ^ ((2 : ℝ) / (1 - 2 * η))) ≤ (m : ℝ)) :
    max ((pataC1 D R H) ^ ((1 : ℝ) / 2) / (m : ℝ) ^ ((1 : ℝ) / 2))
      ((pataC2 R H η) ^ ((1 - 2 * η) / 2) / (m : ℝ) ^ ((1 - 2 * η) / 2)) ≤ ε_target := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h12η : 0 < 1 - 2 * η := by linarith
  refine max_le ?_ ?_
  · have hb1 : pataC1 D R H / ε_target ^ 2 ≤ (m : ℝ) := le_trans (le_max_left _ _) hm_ge
    have hc1_nonneg : 0 ≤ pataC1 D R H := by
      rw [pataC1_def]
      exact sq_nonneg _
    have hmul : pataC1 D R H ≤ ε_target ^ 2 * (m : ℝ) := (div_le_iff₀' (sq_pos_of_pos hε)).mp hb1
    have hpow := Real.rpow_le_rpow hc1_nonneg hmul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (sq_nonneg ε_target) hm_pos.le,
      ← Real.rpow_natCast ε_target 2, ← Real.rpow_mul hε.le] at hpow
    norm_num at hpow
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hm_pos _)).mpr hpow
  · have hb2 : pataC2 R H η / ε_target ^ ((2 : ℝ) / (1 - 2 * η)) ≤ (m : ℝ) :=
      le_trans (le_max_right _ _) hm_ge
    have hc2_nonneg : 0 ≤ pataC2 R H η := by
      rw [pataC2_def]
      exact Real.rpow_nonneg (div_nonneg (sq_nonneg _) (by positivity)) _
    have hmul : pataC2 R H η ≤ ε_target ^ ((2 : ℝ) / (1 - 2 * η)) * (m : ℝ) :=
      (div_le_iff₀' (Real.rpow_pos_of_pos hε _)).mp hb2
    have hpow := Real.rpow_le_rpow hc2_nonneg hmul (by positivity : 0 ≤ (1 - 2 * η) / 2)
    rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) hm_pos.le, ← Real.rpow_mul hε.le] at hpow
    have hexp : (2 : ℝ) / (1 - 2 * η) * ((1 - 2 * η) / 2) = 1 := by field_simp [h12η.ne']
    rw [hexp, Real.rpow_one] at hpow
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hm_pos _)).mpr hpow

/-- Inner-cycle primal approximation guarantee: within `pataStageBound` steps of any outer stage
`i ≤ I`, `innerAvgSeq` satisfies the primal subproblem criterion with tolerance `(max 1 i)⁻²`. -/
private lemma innerAvgSeq_primal_trigger_of_le_Imax {Y : Set E} (hY_ne : Y.Nonempty)
    (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y) {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn Y F)
    (hG_mono : GameTheory.IsMonotoneOperatorOn Y G)
    (hF_cont : ContinuousOn F Y) (hG_cont : ContinuousOn G Y)
    {LF LG : ℝ}
    (hF_lip : ∀ x ∈ Y, ∀ y ∈ Y, ‖F x - F y‖ ≤ LF * ‖x - y‖)
    (hG_lip : ∀ x ∈ Y, ∀ y ∈ Y, ‖G x - G y‖ ≤ LG * ‖x - y‖)
    (hL : LF + LG < 1)
    (h_nondeg : 0 < Metric.diam Y + opSupNorm Y F + opSupNorm Y G)
    {δ_up δ_low_hat η : ℝ}
    (hδ_up0 : 0 < δ_up)
    (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {y₀' : E} (hy₀' : y₀' ∈ Y) {i : ℕ} (hi : i ≤ pataImax (opSupNorm Y G) δ_up δ_low_hat) :
    let M := pataStageBound (Metric.diam Y) (opSupNorm Y F) (opSupNorm Y G) (LF + LG)
      δ_up δ_low_hat η
    IsApproxVISol Y (tikhonovOp F G (max 1 (i : ℝ))) ((max 1 (i : ℝ) ^ 2)⁻¹)
      (innerAvgSeq Y hY_ne hY_comp.isComplete hY_conv (tikhonovOp F G (max 1 (i : ℝ)))
        (polyStepsize (1 / 2) (1 / 2)) y₀' M) := by
  dsimp only
  set D := Metric.diam Y
  set R := opSupNorm Y F
  set H := opSupNorm Y G
  set LΦ := LF + LG
  set I := pataImax H δ_up δ_low_hat
  set M := pataStageBound D R H LΦ δ_up δ_low_hat η
  have hI_ge1 : 1 ≤ I := by
    dsimp only [I]
    rw [pataImax_def]
    exact Nat.ceil_pos.mpr (lt_max_of_lt_left (div_pos one_pos hδ_up0))
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI_ge1
  have h1L : 0 < 1 - LΦ := sub_pos.mpr hL
  have h12η : 0 < 1 - 2 * η := by linarith
  have hM_ge1 : 1 ≤ M := pataStageBound_pos Metric.diam_nonneg h_nondeg hL hδ_up0
  set ε_target : ℝ := (1 - LΦ) / ((D + R + H) ^ 2 * (I : ℝ) ^ 4)
  have hε_pos : 0 < ε_target := by positivity
  have hm_ge : max (pataC1 D R H / ε_target ^ 2)
      (pataC2 R H η / ε_target ^ ((2 : ℝ) / (1 - 2 * η))) ≤ (M : ℝ) := by
    dsimp only [M, pataStageBound, I]
    refine (le_of_eq ?_).trans (Nat.le_ceil _)
    congr 1
    · dsimp only [ε_target, I]
      field_simp [h1L.ne', h_nondeg.ne', hI_pos.ne']
    · dsimp only [ε_target, I]
      rw [Real.div_rpow h1L.le (by positivity),
        Real.mul_rpow (sq_nonneg _) (pow_nonneg hI_pos.le 4),
        ← Real.rpow_natCast (D + R + H) 2, ← Real.rpow_mul h_nondeg.le,
        ← Real.rpow_natCast (I : ℝ) 4, ← Real.rpow_mul hI_pos.le]
      have h22 : (2 : ℝ) * ((2 : ℝ) / (1 - 2 * η)) = (4 : ℝ) / (1 - 2 * η) := by ring
      have h42 : (4 : ℝ) * ((2 : ℝ) / (1 - 2 * η)) = (8 : ℝ) / (1 - 2 * η) := by ring
      push_cast
      rw [h22, h42]
      field_simp [h1L.ne', (Real.rpow_pos_of_pos h1L _).ne']
      dsimp only [I]
  set τ : ℝ := max 1 (i : ℝ)
  have hτ1 : 1 ≤ τ := le_max_left 1 (i : ℝ)
  have hdual_raw := innerAvgSeq_tikhonov_isApproxDualVISol hY_ne hY_comp hY_conv hF_mono hG_mono
    hF_cont hG_cont hτ1 hη0 hη1 hy₀' hM_ge1
  have hdual : IsApproxDualVISol Y (tikhonovOp F G τ) ε_target
      (innerAvgSeq Y hY_ne hY_comp.isComplete hY_conv (tikhonovOp F G τ)
        (polyStepsize (1 / 2) (1 / 2)) y₀' M) := by
    rw [isApproxDualVISol_iff] at hdual_raw ⊢
    refine ⟨hdual_raw.1, fun y hy ↦ ?_⟩
    have hrate := dual_rate_le_of_ge_max hη0 hη1 hε_pos hM_ge1 hm_ge
    linarith [hdual_raw.2 y hy]
  have hres := approxDualVISol_imp_naturalResidual_le hY_ne hY_comp.isComplete hY_conv hL
    (fun x hx y hy ↦ norm_tikhonovOp_sub_le_of_one_le hF_lip hG_lip hτ1 hx hy) hε_pos.le hdual
  have hprim := naturalResidual_le_imp_isApproxVISol hY_ne hY_comp.isComplete hY_conv hY_comp
    (continuousOn_tikhonovOp hF_cont hG_cont τ) hdual.mem hres le_rfl
  rw [isApproxVISol_iff] at hprim ⊢
  refine ⟨hprim.1, fun y hy ↦ ?_⟩
  have hdiam_op : Metric.diam Y + opSupNorm Y (tikhonovOp F G τ) ≤ D + R + H := by
    have hop := opSupNorm_tikhonovOp_le_of_one_le hY_ne hY_comp hF_cont hG_cont hτ1
    dsimp only [D, R, H]
    linarith
  have hsqrt_ε : Real.sqrt ε_target / Real.sqrt (1 - LΦ) =
      ((D + R + H) * (I : ℝ) ^ 2)⁻¹ := by
    dsimp only [ε_target]
    rw [Real.sqrt_div h1L.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_nondeg.le,
      show (I : ℝ) ^ 4 = ((I : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    field_simp [h1L.ne', (Real.sqrt_pos.mpr h1L).ne', h_nondeg.ne', hI_pos.ne']
  have htau_le_I : τ ≤ (I : ℝ) := by
    dsimp only [τ]
    exact max_le (Nat.one_le_cast.mpr hI_ge1) (Nat.cast_le.mpr hi)
  have hinv_le : ((I : ℝ) ^ 2)⁻¹ ≤ (τ ^ 2)⁻¹ := by
    refine inv_anti₀ (sq_pos_of_pos (zero_lt_one.trans_le hτ1)) ?_
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (zero_le_one.trans hτ1), abs_of_nonneg hI_pos.le]
      exact htau_le_I)
  have hbound : (Metric.diam Y + opSupNorm Y (tikhonovOp F G τ)) *
      (Real.sqrt ε_target / Real.sqrt (1 - LΦ)) ≤ (τ ^ 2)⁻¹ := by
    rw [hsqrt_ε]
    calc (Metric.diam Y + opSupNorm Y (tikhonovOp F G τ)) * ((D + R + H) * (I : ℝ) ^ 2)⁻¹
        ≤ (D + R + H) * ((D + R + H) * (I : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hdiam_op (inv_nonneg.mpr (by positivity))
      _ = ((I : ℝ) ^ 2)⁻¹ := by
          field_simp [h_nondeg.ne', hI_pos.ne']
      _ ≤ (τ ^ 2)⁻¹ := hinv_le
  linarith [hprim.2 y hy]

/-- Inner-cycle escape lemma: starting from a restart state `(k0, i)` with `i ≤ I`, within at
most `pataStageBound` iterations the outer index advances from `i` to `i + 1`. -/
private lemma exists_outer_step_within_M {Y : Set E} (hY_ne : Y.Nonempty)
    (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y) {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn Y F)
    (hG_mono : GameTheory.IsMonotoneOperatorOn Y G)
    (hF_cont : ContinuousOn F Y) (hG_cont : ContinuousOn G Y)
    {LF LG : ℝ}
    (hF_lip : ∀ x ∈ Y, ∀ y ∈ Y, ‖F x - F y‖ ≤ LF * ‖x - y‖)
    (hG_lip : ∀ x ∈ Y, ∀ y ∈ Y, ‖G x - G y‖ ≤ LG * ‖x - y‖)
    (hL : LF + LG < 1)
    (h_nondeg : 0 < Metric.diam Y + opSupNorm Y F + opSupNorm Y G)
    {δ_up δ_low_hat η : ℝ}
    (hδ_up0 : 0 < δ_up)
    (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {y₀ : E} (hy₀ : y₀ ∈ Y) {k0 i : ℕ} (hi : i ≤ pataImax (opSupNorm Y G) δ_up δ_low_hat)
    (hk0_out : (pataSeq Y hY_ne hY_comp.isComplete hY_conv F G
      (fun j ↦ ((max 1 (j : ℝ)) ^ 2)⁻¹) (fun j ↦ max 1 (j : ℝ))
      (polyStepsize (1 / 2) (1 / 2)) y₀ k0).outerIdx = i)
    (hk0_rest : (pataSeq Y hY_ne hY_comp.isComplete hY_conv F G
      (fun j ↦ ((max 1 (j : ℝ)) ^ 2)⁻¹) (fun j ↦ max 1 (j : ℝ))
      (polyStepsize (1 / 2) (1 / 2)) y₀ k0).restartIdx = k0) :
    let M := pataStageBound (Metric.diam Y) (opSupNorm Y F) (opSupNorm Y G) (LF + LG)
      δ_up δ_low_hat η
    let seq := pataSeq Y hY_ne hY_comp.isComplete hY_conv F G
      (fun j ↦ ((max 1 (j : ℝ)) ^ 2)⁻¹) (fun j ↦ max 1 (j : ℝ))
      (polyStepsize (1 / 2) (1 / 2)) y₀
    ∃ r < M,
      (seq (k0 + r)).outerIdx = i ∧
      (seq (k0 + r + 1)).outerIdx = i + 1 ∧
      (seq (k0 + r + 1)).restartIdx = k0 + r + 1 := by
  dsimp only
  set M := pataStageBound (Metric.diam Y) (opSupNorm Y F) (opSupNorm Y G) (LF + LG)
    δ_up δ_low_hat η
  let barTau : ℕ → ℝ := fun j ↦ max 1 (j : ℝ)
  let barEps : ℕ → ℝ := fun j ↦ ((barTau j) ^ 2)⁻¹
  let gamma := polyStepsize (1 / 2) (1 / 2)
  let seq := pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
  have hM_ge1 : 1 ≤ M := pataStageBound_pos Metric.diam_nonneg h_nondeg hL hδ_up0
  have hrest_of_out : ∀ r, (∀ t ≤ r, (seq (k0 + t)).outerIdx = i) →
      (seq (k0 + r)).restartIdx = k0 := by
    intro r hall
    induction r with
    | zero => exact hk0_rest
    | succ r ih =>
      have hr_out : (seq (k0 + r)).outerIdx = i := hall r (Nat.le_succ r)
      have hr1_out : (seq (k0 + r + 1)).outerIdx = i := by
        simpa [Nat.add_assoc] using hall (r + 1) le_rfl
      have hr_rest : (seq (k0 + r)).restartIdx = k0 :=
        ih (fun t ht ↦ hall t (Nat.le_succ_of_le ht))
      have hstep := pataSeq_restartIdx_eq_of_outerIdx_eq (hr1_out.trans hr_out.symm)
      rw [← Nat.add_assoc]
      exact hstep.trans hr_rest
  have hex : ∃ r ≤ M, (seq (k0 + r)).outerIdx ≠ i := by
    by_contra hno
    push Not at hno
    have hstay : ∀ j, k0 ≤ j → j < k0 + M → (seq j).outerIdx = i ∧ (seq j).restartIdx = k0 := by
      intro j hj1 hj2
      have hsub : k0 + (j - k0) = j := Nat.add_sub_of_le hj1
      rw [← hsub]
      refine ⟨hno (j - k0) (by omega), hrest_of_out (j - k0) fun t ht ↦ hno t (by omega)⟩
    have hcyc := pataSeq_inner_cycle_eq Y hY_ne hY_comp.isComplete hY_conv F G
      barEps barTau gamma y₀ (Nat.le_add_right k0 M) hstay
    have hsubM : k0 + M - k0 = M := Nat.add_sub_cancel_left k0 M
    rw [hsubM] at hcyc
    have htrig := innerAvgSeq_primal_trigger_of_le_Imax hY_ne hY_comp hY_conv hF_mono hG_mono
      hF_cont hG_cont hF_lip hG_lip hL h_nondeg hδ_up0 hη0 hη1
      (pataSeq_y_mem Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma hy₀ k0) hi
    dsimp only at htrig
    change IsApproxVISol Y (tikhonovOp F G (barTau i)) (barEps i)
      (innerAvgSeq Y hY_ne hY_comp.isComplete hY_conv (tikhonovOp F G (barTau i)) gamma
        (pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀ k0).y M) at htrig
    rw [← hcyc.2 hM_ge1] at htrig
    obtain ⟨m', hm'⟩ : ∃ m', M = m' + 1 := ⟨M - 1, by omega⟩
    have hm'_out : (seq (k0 + m')).outerIdx = i := hno m' (by omega)
    have hM_out : (seq (k0 + M)).outerIdx = i := hno M le_rfl
    have heq_idx : k0 + M = (k0 + m') + 1 := by omega
    rw [heq_idx] at htrig hM_out
    rw [← hm'_out] at htrig
    have hadv := pataSeq_outerIdx_succ_of_trigger htrig
    change (seq (k0 + m' + 1)).outerIdx = (seq (k0 + m')).outerIdx + 1 at hadv
    omega
  let r₀ := Nat.find hex
  have hr₀_spec : r₀ ≤ M ∧ (seq (k0 + r₀)).outerIdx ≠ i := Nat.find_spec hex
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0
    have hr0_eq : r₀ = 0 := by omega
    have := hr₀_spec.2
    rw [hr0_eq, Nat.add_zero] at this
    exact this hk0_out
  obtain ⟨r, hr⟩ : ∃ r, r₀ = r + 1 := ⟨r₀ - 1, by omega⟩
  have hr_lt : r < M := by omega
  have hr_all : ∀ t ≤ r, (seq (k0 + t)).outerIdx = i := by
    intro t ht
    by_contra hne
    have hmin := Nat.find_min hex (m := t) (by omega)
    exact hmin ⟨by omega, hne⟩
  have hr_out : (seq (k0 + r)).outerIdx = i := hr_all r le_rfl
  have hr1_ne : (seq (k0 + r + 1)).outerIdx ≠ i := by
    have h := hr₀_spec.2
    rwa [hr, ← Nat.add_assoc] at h
  have hr1_out : (seq (k0 + r + 1)).outerIdx = i + 1 := by
    have hge := pataSeq_outerIdx_mono Y hY_ne hY_comp.isComplete hY_conv F G
      barEps barTau gamma y₀ (Nat.le_succ (k0 + r))
    have hle := pataSeq_outerIdx_le_succ Y hY_ne hY_comp.isComplete hY_conv F G
      barEps barTau gamma y₀ (k0 + r)
    change (seq (k0 + r)).outerIdx ≤ (seq (k0 + r + 1)).outerIdx at hge
    change (seq (k0 + r + 1)).outerIdx ≤ (seq (k0 + r)).outerIdx + 1 at hle
    omega
  have hr1_rest : (seq (k0 + r + 1)).restartIdx = k0 + r + 1 := by
    have hadv : (pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
        (k0 + r + 1)).outerIdx =
      (pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
        (k0 + r)).outerIdx + 1 := by
      change (seq (k0 + r + 1)).outerIdx = (seq (k0 + r)).outerIdx + 1
      omega
    exact pataSeq_restartIdx_eq_of_outerIdx_succ hadv
  exact ⟨r, hr_lt, hr_out, hr1_out, hr1_rest⟩

/-- Under Lipschitz continuity of `F` and `G` with `LF + LG < 1`, polynomial stepsizes
$\gamma^k = \min\{1, \frac{1}{2}k^{-1/2}\}$, and Tikhonov parameters $\bar{\tau}^i = \max\{1, i\}$,
$\bar{\varepsilon}^i = (\bar{\tau}^i)^{-2}$, PATA reaches upper-level tolerance
$\delta_{\mathrm{up}}$, lower-level natural residual tolerance $\widehat{\delta}_{\mathrm{low}}$,
and triggers the outer update in at most $\sigma$ iterations. -/
theorem pata_finite_termination {Y : Set E} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn Y F)
    (hG_mono : GameTheory.IsMonotoneOperatorOn Y G)
    (hF_cont : ContinuousOn F Y) (hG_cont : ContinuousOn G Y)
    {LF LG : ℝ}
    (hF_lip : ∀ x ∈ Y, ∀ y ∈ Y, ‖F x - F y‖ ≤ LF * ‖x - y‖)
    (hG_lip : ∀ x ∈ Y, ∀ y ∈ Y, ‖G x - G y‖ ≤ LG * ‖x - y‖)
    (hL : LF + LG < 1)
    {δ_up δ_low_hat η : ℝ}
    (hδ_up0 : 0 < δ_up)
    (hδ_low0 : 0 < δ_low_hat)
    (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {y₀ : E} (hy₀ : y₀ ∈ Y) :
    (let gamma := polyStepsize (1 / 2) (1 / 2)
     let barTau : ℕ → ℝ := fun i ↦ max 1 (i : ℝ)
     let barEps : ℕ → ℝ := fun i ↦ ((barTau i) ^ 2)⁻¹
     let seq := pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
     ∃ k ≤ pataSigma (Metric.diam Y) (opSupNorm Y F) (opSupNorm Y G) (LF + LG)
         δ_up δ_low_hat η,
       let x := (seq (k + 1)).z
       (∀ y ∈ solSet Y F, -δ_up ≤ inner ℝ (G x) (y - x)) ∧
         naturalResidual Y hY_ne hY_comp.isComplete hY_conv F x ≤ δ_low_hat ∧
         IsApproxVISol Y (tikhonovOp F G (barTau (seq k).outerIdx))
           (barEps (seq k).outerIdx) x) := by
  dsimp only
  set D := Metric.diam Y
  set R := opSupNorm Y F
  set H := opSupNorm Y G
  let gamma := polyStepsize (1 / 2) (1 / 2)
  let barTau : ℕ → ℝ := fun i ↦ max 1 (i : ℝ)
  let barEps : ℕ → ℝ := fun i ↦ ((barTau i) ^ 2)⁻¹
  let seq := pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
  by_cases h_nondeg : 0 < D + R + H
  · set I := pataImax H δ_up δ_low_hat
    set M := pataStageBound D R H (LF + LG) δ_up δ_low_hat η
    have hI_ge1 : 1 ≤ I := by
      dsimp only [I]
      rw [pataImax_def]
      exact Nat.ceil_pos.mpr (lt_max_of_lt_left (div_pos one_pos hδ_up0))
    have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI_ge1
    have hstage : ∀ i ≤ I, ∃ ki ≤ i * M, (seq ki).outerIdx = i ∧ (seq ki).restartIdx = ki := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨0, Nat.zero_le _, rfl, rfl⟩
      | succ i ih =>
        intro hi1
        obtain ⟨ki, hki_le, hki_out, hki_rest⟩ := ih (Nat.le_of_succ_le hi1)
        obtain ⟨r, hr_lt, _, hr1_out, hr1_rest⟩ := exists_outer_step_within_M hY_ne hY_comp hY_conv
          hF_mono hG_mono hF_cont hG_cont hF_lip hG_lip hL h_nondeg hδ_up0 hη0 hη1
          hy₀ (Nat.le_of_succ_le hi1) hki_out hki_rest
        change r < M at hr_lt
        refine ⟨ki + r + 1, ?_, hr1_out, hr1_rest⟩
        calc ki + r + 1 ≤ i * M + M := by omega
          _ = (i + 1) * M := by ring
    obtain ⟨kI, hkI_le, hkI_out, hkI_rest⟩ := hstage I le_rfl
    obtain ⟨r, hr_lt, hr_out, hr1_out, _⟩ := exists_outer_step_within_M hY_ne hY_comp hY_conv
      hF_mono hG_mono hF_cont hG_cont hF_lip hG_lip hL h_nondeg hδ_up0 hη0 hη1
      hy₀ le_rfl hkI_out hkI_rest
    change r < M at hr_lt
    refine ⟨kI + r, ?_, ?_⟩
    · rw [pataSigma_def]
      dsimp only
      exact Nat.le_of_lt (by
        calc kI + r < I * M + M := by omega
          _ = (I + 1) * M := by ring)
    · have hadv : (seq (kI + r + 1)).outerIdx = (seq (kI + r)).outerIdx + 1 := by
        rw [hr_out, hr1_out]
      have htrig := (pataSeq_trigger_spec Y hY_ne hY_comp.isComplete hY_conv F G
        barEps barTau gamma y₀ (kI + r) hadv).2
      rw [hr_out] at htrig
      have htau_I : barTau I = (I : ℝ) := max_eq_right (Nat.one_le_cast.mpr hI_ge1)
      have htau_I_pos : 0 < barTau I := by
        rw [htau_I]
        exact hI_pos
      have heps_I : barEps I = ((I : ℝ) ^ 2)⁻¹ := by
        dsimp only [barEps]
        rw [htau_I]
      have hI_ge_max : max (1 / δ_up) ((H + 1) / δ_low_hat) ≤ (I : ℝ) := by
        dsimp only [I]
        rw [pataImax_def]
        exact Nat.le_ceil _
      have hinv_up : (I : ℝ)⁻¹ ≤ δ_up := by
        have h1 : 1 / δ_up ≤ (I : ℝ) := le_trans (le_max_left _ _) hI_ge_max
        rw [one_div] at h1
        exact (inv_le_comm₀ hI_pos hδ_up0).mpr h1
      have hinv_low : (H + 1) / (I : ℝ) ≤ δ_low_hat := by
        have h2 : (H + 1) / δ_low_hat ≤ (I : ℝ) := le_trans (le_max_right _ _) hI_ge_max
        exact (div_le_comm₀ hI_pos hδ_low0).mpr h2
      refine ⟨?_, ?_, ?_⟩
      · refine approxVISol_tikhonov_imp_upper hF_mono htau_I_pos htrig ?_
        rw [heps_I, htau_I]
        calc ((I : ℝ) ^ 2)⁻¹ * (I : ℝ) = (I : ℝ)⁻¹ := by field_simp [hI_pos.ne']
          _ ≤ δ_up := hinv_up
      · have hres_tik := isApproxVISol_imp_naturalResidual_le hY_ne hY_comp.isComplete hY_conv
          htrig le_rfl
        have hres_low := naturalResidual_lower_le hY_ne hY_comp.isComplete hY_conv F G
          htau_I_pos (seq (kI + r + 1)).z
        have hG_le : ‖G (seq (kI + r + 1)).z‖ ≤ H :=
          norm_le_opSupNorm hY_comp hG_cont htrig.mem
        rw [htau_I, heps_I] at hres_tik
        rw [htau_I] at hres_low
        have hsqrt_I : Real.sqrt (((I : ℝ) ^ 2)⁻¹) = (I : ℝ)⁻¹ := by
          rw [Real.sqrt_inv, Real.sqrt_sq hI_pos.le]
        rw [hsqrt_I] at hres_tik
        have hmul_G : (I : ℝ)⁻¹ * ‖G (seq (kI + r + 1)).z‖ ≤ (I : ℝ)⁻¹ * H :=
          mul_le_mul_of_nonneg_left hG_le (inv_nonneg.mpr hI_pos.le)
        have hsum_eq : (I : ℝ)⁻¹ * H + (I : ℝ)⁻¹ = (H + 1) / (I : ℝ) := by ring
        linarith
      · rw [hr_out]
        exact htrig
  · have hD0 : 0 ≤ D := Metric.diam_nonneg
    have hR0 : 0 ≤ R := opSupNorm_nonneg hY_ne hY_comp hF_cont
    have hH0 : 0 ≤ H := opSupNorm_nonneg hY_ne hY_comp hG_cont
    have hD_eq : D = 0 := by linarith
    have hx_mem : (seq 1).z ∈ Y :=
      pataSeq_z_mem Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma hy₀
        (fun m ↦ polyStepsize_pos (by norm_num) m) 1
    have h_sub_zero : ∀ z₁ ∈ Y, ∀ z₂ ∈ Y, z₁ - z₂ = 0 := by
      intro z₁ hz₁ z₂ hz₂
      have hle : ‖z₁ - z₂‖ ≤ D := norm_sub_le_diam hY_comp hz₁ hz₂
      rw [hD_eq] at hle
      exact sub_eq_zero.mpr (eq_of_norm_sub_le_zero hle)
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_⟩
    · intro y hy
      have hy_mem : y ∈ Y := solSet_subset hy
      rw [h_sub_zero y hy_mem (seq 1).z hx_mem, inner_zero_right]
      linarith
    · rw [naturalResidual_def]
      have hp_mem : GameTheory.hilbertProjection Y hY_ne hY_comp.isComplete hY_conv
          ((seq 1).z - F (seq 1).z) ∈ Y :=
        GameTheory.hilbertProjection_mem Y hY_ne hY_comp.isComplete hY_conv _
      rw [h_sub_zero _ hp_mem (seq 1).z hx_mem, norm_zero]
      exact hδ_low0.le
    · rw [isApproxVISol_iff]
      refine ⟨hx_mem, fun y hy ↦ ?_⟩
      rw [h_sub_zero y hy (seq 1).z hx_mem, inner_zero_right]
      have heps_nonneg : 0 ≤ barEps (seq 0).outerIdx := by
        dsimp only [barEps, barTau]
        positivity
      linarith

/-- Single-stage dual finite termination when $\bar{\tau}^0$ is initialized to
$\bar{I}_{\max} = \lceil (H D + 1) / \delta \rceil$ and $\bar{\varepsilon}^0 = 0$. -/
theorem pata_dual_finite_termination {Y : Set E} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn Y F)
    (hG_mono : GameTheory.IsMonotoneOperatorOn Y G)
    (hF_cont : ContinuousOn F Y) (hG_cont : ContinuousOn G Y)
    {δ η : ℝ} (hδ0 : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {y₀ : E} (hy₀ : y₀ ∈ Y) {barTau barEps : ℕ → ℝ}
    (hbarTau0 : barTau 0 = (pataEasyImax (opSupNorm Y G) (Metric.diam Y) δ : ℝ))
    (hbarEps0 : barEps 0 = 0) :
    (let gamma := polyStepsize (1 / 2) (1 / 2)
     let seq := pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
     ∃ k ≤ pataEasySigma (Metric.diam Y) (opSupNorm Y F) (opSupNorm Y G) δ η,
       let x := (seq (k + 1)).z
       (∀ y ∈ solSet Y F, -δ ≤ inner ℝ (G y) (y - x)) ∧
         IsApproxDualVISol Y F δ x) := by
  dsimp only
  set D := Metric.diam Y
  set R := opSupNorm Y F
  set H := opSupNorm Y G
  set I := pataEasyImax H D δ
  set S := pataEasySigma D R H δ η
  let gamma := polyStepsize (1 / 2) (1 / 2)
  let seq := pataSeq Y hY_ne hY_comp.isComplete hY_conv F G barEps barTau gamma y₀
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hH0 : 0 ≤ H := opSupNorm_nonneg hY_ne hY_comp hG_cont
  have hI_ge1 : 1 ≤ I := by
    dsimp only [I]
    rw [pataEasyImax_def]
    exact Nat.ceil_pos.mpr (div_pos (by nlinarith) hδ0)
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI_ge1
  have hτ0_ge1 : 1 ≤ barTau 0 := by
    rw [hbarTau0]
    exact Nat.one_le_cast.mpr hI_ge1
  have hτ0_pos : 0 < barTau 0 := zero_lt_one.trans_le hτ0_ge1
  set ε_target : ℝ := ((I : ℝ) ^ 2)⁻¹
  have hε_pos : 0 < ε_target := inv_pos.mpr (sq_pos_of_pos hI_pos)
  set m : ℕ := max 1 S
  have hm_ge1 : 1 ≤ m := le_max_left 1 S
  have hex_dual : ∃ k ≤ S,
      IsApproxDualVISol Y (tikhonovOp F G (barTau 0)) ε_target (seq (k + 1)).z := by
    by_cases hall : ∀ j < m, (seq (j + 1)).outerIdx = 0
    · have hstay : ∀ j, 0 ≤ j → j < m → (seq j).outerIdx = 0 ∧ (seq j).restartIdx = 0 := by
        intro j
        induction j with
        | zero =>
          intro _ _
          exact ⟨rfl, rfl⟩
        | succ j ih =>
          intro _ hj
          obtain ⟨hj_out, hj_rest⟩ := ih (Nat.zero_le j) (by omega)
          have hj1_out : (seq (j + 1)).outerIdx = 0 := hall j (by omega)
          have hstep := pataSeq_restartIdx_eq_of_outerIdx_eq (hj1_out.trans hj_out.symm)
          exact ⟨hj1_out, hstep.trans hj_rest⟩
      have hcyc := pataSeq_inner_cycle_eq Y hY_ne hY_comp.isComplete hY_conv F G
        barEps barTau gamma y₀ (Nat.zero_le m) hstay
      simp only [Nat.sub_zero, pataSeq_zero] at hcyc
      have hy0_eq : (pataInit y₀).y = y₀ := rfl
      rw [hy0_eq] at hcyc
      have hm_le : max (pataC1 D R H / ε_target ^ 2)
          (pataC2 R H η / ε_target ^ ((2 : ℝ) / (1 - 2 * η))) ≤ (m : ℝ) := by
        have hS_le : max (pataC1 D R H / ε_target ^ 2)
            (pataC2 R H η / ε_target ^ ((2 : ℝ) / (1 - 2 * η))) ≤ (S : ℝ) := by
          dsimp only [S]
          rw [pataEasySigma_def]
          refine (le_of_eq ?_).trans (Nat.le_ceil _)
          congr 1
          · dsimp only [ε_target, I]
            field_simp [hI_pos.ne']
          · dsimp only [ε_target, I]
            rw [Real.inv_rpow (sq_nonneg _), div_inv_eq_mul,
              ← Real.rpow_natCast ((pataEasyImax H D δ : ℝ)) 2,
              ← Real.rpow_mul (Nat.cast_nonneg _)]
            push_cast
            have h22 : (2 : ℝ) * ((2 : ℝ) / (1 - 2 * η)) = (4 : ℝ) / (1 - 2 * η) := by ring
            rw [h22, mul_comm]
        exact hS_le.trans (Nat.cast_le.mpr (le_max_right 1 S))
      have hdual_raw := innerAvgSeq_tikhonov_isApproxDualVISol hY_ne hY_comp hY_conv hF_mono hG_mono
        hF_cont hG_cont hτ0_ge1 hη0 hη1 hy₀ hm_ge1
      have hrate := dual_rate_le_of_ge_max hη0 hη1 hε_pos hm_ge1 hm_le
      refine ⟨m - 1, by omega, ?_⟩
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_ge1
      rw [hm_eq, hcyc.2 hm_ge1]
      rw [isApproxDualVISol_iff] at hdual_raw ⊢
      refine ⟨hdual_raw.1, fun y hy ↦ ?_⟩
      linarith [hdual_raw.2 y hy]
    · push Not at hall
      let j₀ := Nat.find hall
      have hj₀_spec : j₀ < m ∧ (seq (j₀ + 1)).outerIdx ≠ 0 := Nat.find_spec hall
      have hj₀_out : (seq j₀).outerIdx = 0 := by
        cases hj0 : j₀ with
        | zero => rfl
        | succ j' =>
          by_contra hne
          exact Nat.find_min hall (m := j') (by omega) ⟨by omega, hne⟩
      have hj₀1_out : (seq (j₀ + 1)).outerIdx = 1 := by
        have hle := pataSeq_outerIdx_le_succ Y hY_ne hY_comp.isComplete hY_conv F G
          barEps barTau gamma y₀ j₀
        change (seq (j₀ + 1)).outerIdx ≤ (seq j₀).outerIdx + 1 at hle
        have := hj₀_spec.2
        omega
      have hadv : (seq (j₀ + 1)).outerIdx = (seq j₀).outerIdx + 1 := by
        rw [hj₀_out, hj₀1_out]
      have htrig := (pataSeq_trigger_spec Y hY_ne hY_comp.isComplete hY_conv F G
        barEps barTau gamma y₀ j₀ hadv).2
      rw [hj₀_out, hbarEps0] at htrig
      have hdual0 := htrig.toDual
        (isMonotoneOperatorOn_tikhonovOp hF_mono hG_mono (zero_le_one.trans hτ0_ge1))
      refine ⟨j₀, by omega, ?_⟩
      rw [isApproxDualVISol_iff] at hdual0 ⊢
      refine ⟨hdual0.1, fun y hy ↦ ?_⟩
      linarith [hdual0.2 y hy]
  obtain ⟨k, hk_le, hdual⟩ := hex_dual
  have hI_ge_bound : (H * D + 1) / δ ≤ (I : ℝ) := by
    dsimp only [I]
    rw [pataEasyImax_def]
    exact Nat.le_ceil _
  have hbound_δ : (H * D + 1) / (I : ℝ) ≤ δ :=
    (div_le_comm₀ hI_pos hδ0).mpr hI_ge_bound
  have hinv_le : ((I : ℝ) ^ 2)⁻¹ ≤ (I : ℝ)⁻¹ := by
    refine inv_anti₀ hI_pos ?_
    nlinarith [Nat.one_le_cast (α := ℝ).mpr hI_ge1]
  refine ⟨k, hk_le, ?_, ?_⟩
  · refine approxDualVISol_tikhonov_imp_upper hτ0_pos hdual ?_
    dsimp only [ε_target]
    rw [hbarTau0]
    have h1 : ((I : ℝ) ^ 2)⁻¹ * (I : ℝ) = (I : ℝ)⁻¹ := by field_simp [hI_pos.ne']
    have h2 : (I : ℝ)⁻¹ ≤ (H * D + 1) / (I : ℝ) := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hI_pos.le
    linarith
  · refine approxDualVISol_tikhonov_imp_lower hY_comp hG_cont hτ0_pos hdual ?_
    dsimp only [ε_target]
    rw [hbarTau0]
    have h2 : ((I : ℝ) ^ 2)⁻¹ + (I : ℝ)⁻¹ * (H * D) ≤ (I : ℝ)⁻¹ + (I : ℝ)⁻¹ * (H * D) := by
      linarith
    have h3 : (I : ℝ)⁻¹ + (I : ℝ)⁻¹ * (H * D) = (H * D + 1) / (I : ℝ) := by ring
    linarith

end FiniteTermination

end

end Papers.arxiv_2105_13463
