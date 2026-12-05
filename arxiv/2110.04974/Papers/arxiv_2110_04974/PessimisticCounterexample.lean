/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v1), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04974.Convergence

/-!
# Pessimistic Minimizer Counterexample for Corollary 1

This module formalizes the compiling `C^∞` counterexample on `[-1, 1]` for Corollary 1 of Liu,
Liu, Zeng, Zhang, and Zhang (`arXiv:2110.04974v1`, `draft.tex` lines 2966–3001):

- **`erratum_corollary1_pessimistic_minimizer`**:
  With `F(x, y) = x^2 + 5y^2 - y^4`, `f(x, y) = y^2(y - 1)^2 - x y^2`, strictly positive schedules
  `μ_k = θ_k = 1 / (k + 1)^2 → 0`, and `P_k(ω) = quadPenalty ω (1 / (k + 1)^8)`, all stated
  hypotheses of Corollary 1 hold and global minimizers `x_k ∈ argmin_{x ∈ [-1, 1]} φ^p_k(x)`
  satisfy `x_k → 0` and `inf_{x ∈ [-1, 1]} φ^p_k(x) → inf_{x ∈ [-1, 1]} φ^p(x) = 0`, yet
  `0 ∉ argmin_{x ∈ [-1, 1]} φ^p(x)` because `φ^p(0) = 4 > 1/4 = φ^p(-1/2)`.

## Main declarations

- `Papers.arxiv_2110_04974.erratum_corollary1_pessimistic_minimizer`

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 4.1, Corollary 1 (`\label{corollary}`, lines 2966–3001):
  `erratum_corollary1_pessimistic_minimizer`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical explanations and references to the
repaired statements in `Papers/arxiv_2110_04974/Convergence.lean`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel

namespace Papers.arxiv_2110_04974

private lemma continuousOn_iInf_Icc {a b c d : ℝ} (hcd : c ≤ d)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x : ℝ ↦ ⨅ y : Set.Icc c d, G (x, y)) (Set.Icc a b) := by
  have : Nonempty (Set.Icc c d) := ⟨⟨c, left_mem_Icc.2 hcd⟩⟩
  have hunif : UniformContinuousOn G (Set.Icc a b ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδpos, fun x hx hdist ↦ ?_⟩
  have hpoint : ∀ y : Set.Icc c d, |G (x, y) - G (x₀, y)| < ε / 2 := fun y ↦ by
    have hp1 : (x, (y : ℝ)) ∈ Set.Icc a b ×ˢ Set.Icc c d := ⟨hx, y.2⟩
    have hp0 : (x₀, (y : ℝ)) ∈ Set.Icc a b ×ˢ Set.Icc c d := ⟨hx₀, y.2⟩
    have hpd : dist (x, (y : ℝ)) (x₀, (y : ℝ)) < δ := by
      simpa [Prod.dist_eq, dist_self] using hdist
    simpa [Real.dist_eq] using hδ (x, y) hp1 (x₀, y) hp0 hpd
  have hbdd_x : BddBelow (Set.range fun y : Set.Icc c d ↦ G (x, y)) := by
    have hGx : ContinuousOn (fun y : ℝ ↦ G (x, y)) (Set.Icc c d) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn hGx
    exact ⟨-M, by rintro _ ⟨y, rfl⟩; linarith [(abs_le.1 (hM y y.2)).1]⟩
  have hbdd_x0 : BddBelow (Set.range fun y : Set.Icc c d ↦ G (x₀, y)) := by
    have hGx0 : ContinuousOn (fun y : ℝ ↦ G (x₀, y)) (Set.Icc c d) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx₀, hy⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn hGx0
    exact ⟨-M, by rintro _ ⟨y, rfl⟩; linarith [(abs_le.1 (hM y y.2)).1]⟩
  have hle1 : (⨅ y : Set.Icc c d, G (x, y)) ≤ (⨅ y : Set.Icc c d, G (x₀, y)) + ε / 2 := by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ ?_
    have h1 : (⨅ y : Set.Icc c d, G (x, y)) ≤ G (x, y) := ciInf_le hbdd_x y
    have h2 : G (x, y) - G (x₀, y) < ε / 2 := (abs_lt.1 (hpoint y)).2
    linarith
  have hle2 : (⨅ y : Set.Icc c d, G (x₀, y)) ≤ (⨅ y : Set.Icc c d, G (x, y)) + ε / 2 := by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ ?_
    have h1 : (⨅ y : Set.Icc c d, G (x₀, y)) ≤ G (x₀, y) := ciInf_le hbdd_x0 y
    have h2 : -(ε / 2) < G (x, y) - G (x₀, y) := (abs_lt.1 (hpoint y)).1
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma continuousOn_iSup_Icc {a b c d : ℝ} (hcd : c ≤ d)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x : ℝ ↦ ⨆ y : Set.Icc c d, H (x, y)) (Set.Icc a b) := by
  have : Nonempty (Set.Icc c d) := ⟨⟨c, left_mem_Icc.2 hcd⟩⟩
  have hneg_cont : ContinuousOn (fun x : ℝ ↦ -(⨅ y : Set.Icc c d, -H (x, y))) (Set.Icc a b) :=
    (continuousOn_iInf_Icc hcd hH.neg).neg
  refine hneg_cont.congr fun x hx ↦ ?_
  have hHx : ContinuousOn (fun y : ℝ ↦ H (x, y)) (Set.Icc c d) :=
    hH.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn hHx
  have hbdd_sup : BddAbove (Set.range fun y : Set.Icc c d ↦ H (x, y)) :=
    ⟨M, by rintro _ ⟨y, rfl⟩; exact (abs_le.1 (hM y y.2)).2⟩
  have hbdd_inf : BddBelow (Set.range fun y : Set.Icc c d ↦ -H (x, y)) :=
    ⟨-M, by rintro _ ⟨y, rfl⟩; linarith [(abs_le.1 (hM y y.2)).2]⟩
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun y ↦ le_neg_of_le_neg (ciInf_le hbdd_inf y)
  · exact neg_le.2 (le_ciInf fun y ↦ neg_le_neg (le_ciSup hbdd_sup y))

section PessimisticCounterexample

/-- **Erratum 2 Counterexample (`arXiv:2110.04974v1`, Corollary 1 `\label{corollary}`, `draft.tex`
lines 2966–3001)**:
On `E = ℝ`, `Y = ℝ`, `X = [-1, 1]` with `F(x, y) = x^2 + 5y^2 - y^4`,
`f(x, y) = y^2(y - 1)^2 - x y^2`, strictly positive schedules `μ_k = θ_k = 1 / (k + 1)^2`, and
`P_k(ω) = quadPenalty ω (1 / (k + 1)^8)`:
- `X` is closed and compact, `S(x)` is nonempty for all `x ∈ X`, `F, f ∈ C^∞`, `-F` is
  level-bounded in `y` locally uniformly on `X`, and `P_k` satisfies Lemma 1;
- For every `k : ℕ`, there exists `x_k ∈ argmin_{x ∈ X} φ^p_k(x)`, and `x_k → 0` with
  `inf_{x ∈ X} φ^p_k(x) → 0 = inf_{x ∈ X} φ^p(x)`;
- Yet `0 ∉ argmin_{x ∈ X} φ^p(x)`, because `S(0) = {0, 1}` gives `φ^p(0) = 4`, whereas for
  `x < 0` we have `S(x) = {0}` and `φ^p(x) = x^2` (so `φ^p(-1/2) = 1/4 < 4`). -/
theorem erratum_corollary1_pessimistic_minimizer :
    let F : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + 5 * p.2 ^ 2 - p.2 ^ 4
    let f : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 * (p.2 - 1) ^ 2 - p.1 * p.2 ^ 2
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let μ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
    let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
    let P_f : ℕ → ℝ → EReal := fun k ω ↦ quadPenalty ω (1 / ((k : ℝ) + 1) ^ 8)
    IsClosed X ∧
      (∀ x ∈ X, (lowerSolSet f x).Nonempty) ∧
      ContDiff ℝ 1 F ∧
      ContDiff ℝ 1 f ∧
      IsLevelBoundedLocallyUniformlyOn (fun p ↦ (-F p : EReal)) X ∧
      IsSeqPenaltyOrModifiedBarrier P_f ∧
      (∀ k, 0 < θ k) ∧ Tendsto θ atTop (𝓝 0) ∧
      (∀ k, 0 < μ k) ∧ Tendsto μ atTop (𝓝 0) ∧
      (∃ x_seq : ℕ → ℝ,
        (∀ k : ℕ, x_seq k ∈ X ∧ IsMinOn (pessBvfsmApproxVal F f (P_f k) (θ k) (μ k)) X (x_seq k)) ∧
        Tendsto x_seq atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ ⨅ x ∈ X, pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) x)
          atTop (𝓝 (⨅ x ∈ X, pessBilevelVal F f x)) ∧
        ¬ IsMinOn (pessBilevelVal F f) X 0) := by
  intro F f X μ θ P_f
  have hF_c1 : ContDiff ℝ 1 F :=
    ((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).sub (contDiff_snd.pow 4)
  have hf_c1 : ContDiff ℝ 1 f :=
    ((contDiff_snd.pow 2).mul ((contDiff_snd.sub contDiff_const).pow 2)).sub
      (contDiff_fst.mul (contDiff_snd.pow 2))
  have hne : ∀ x ∈ X, (lowerSolSet f x).Nonempty := by
    intro x _
    let M : ℝ := |x| + 2
    have hM_nn : 0 ≤ M := by positivity
    obtain ⟨z, hz_mem, hz_min⟩ := (isCompact_Icc (a := -M) (b := M)).exists_isMinOn
      ⟨0, ⟨by linarith, by linarith⟩⟩
      (hf_c1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine ⟨z, fun y ↦ ?_⟩
    by_cases hy : y ∈ Set.Icc (-M) M
    · exact hz_min hy
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (-M) M := ⟨by linarith, by linarith⟩
      have hfz0 : f (x, z) ≤ 0 := by
        have h := hz_min h0_mem
        dsimp [f] at h ⊢
        linarith
      have habs : M < |y| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with hy1 | hy2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hy1_ge : |x| + 1 < |y - 1| := by
        have := abs_sub_abs_le_abs_sub y 1
        rw [abs_one] at this
        linarith
      have hsq : |x| < (y - 1) ^ 2 := by
        have hpos : 0 ≤ |x| + 1 := by positivity
        nlinarith [sq_abs (y - 1), abs_nonneg x]
      have hfy_nn : 0 ≤ f (x, y) := by
        dsimp [f]
        have hx_le : x ≤ |x| := le_abs_self x
        nlinarith [sq_nonneg y]
      linarith
  have hF_neg_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (-F p : EReal)) X := by
    rw [isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le]
    intro x₀ _ α
    refine ⟨X, self_mem_nhdsWithin, Real.sqrt (5 / 2 + Real.sqrt (max (α + 29 / 4) 0)),
      fun x hx y hy ↦ ?_⟩
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at hy
    have hx_sq : x ^ 2 ≤ 1 := by rcases hx with ⟨h1, h2⟩; nlinarith
    have hcomp : (y ^ 2 - 5 / 2) ^ 2 ≤ max (α + 29 / 4) 0 := by
      dsimp [F] at hy
      exact le_trans (by linarith) (le_max_left _ _)
    have habs : |y ^ 2 - 5 / 2| ≤ Real.sqrt (max (α + 29 / 4) 0) := Real.abs_le_sqrt hcomp
    have hy_sq : y ^ 2 ≤ 5 / 2 + Real.sqrt (max (α + 29 / 4) 0) := by
      linarith [(abs_le.1 habs).2]
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt hy_sq
  have hσ_pos : ∀ k : ℕ, 0 < (1 : ℝ) / ((k : ℝ) + 1) ^ 8 := fun k ↦ by positivity
  have hσ_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 8) atTop (𝓝 0) := by
    have hpow := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 8
    have h0 : (0 : ℝ) ^ 8 = 0 := by norm_num
    rw [h0] at hpow
    exact hpow.congr' (Eventually.of_forall fun k ↦ by rw [one_div_pow])
  have hP_f : IsSeqPenaltyOrModifiedBarrier P_f :=
    isStdPenalty_quadPenalty.isSeqPenaltyOrModifiedBarrier hσ_pos hσ_lim
  have hθ_pos : ∀ k : ℕ, 0 < θ k := fun k ↦ by positivity
  have hθ_nn : ∀ k : ℕ, 0 ≤ θ k := fun k ↦ (hθ_pos k).le
  have hθ_lim : Tendsto θ atTop (𝓝 0) := by
    have hpow := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0] at hpow
    exact hpow.congr' (Eventually.of_forall fun k ↦ by dsimp [θ]; rw [one_div_pow])
  have hμ_pos : ∀ k : ℕ, 0 < μ k := hθ_pos
  have hμ_nn : ∀ k : ℕ, 0 ≤ μ k := hθ_nn
  have hμ_lim : Tendsto μ atTop (𝓝 0) := hθ_lim
  have hreg_eq : ∀ (k : ℕ) {x : ℝ}, x ∈ X →
      regLowerVal f (μ k) x =
        ((⨅ y : Set.Icc (-2 : ℝ) 2, (f (x, y) + (μ k / 2) * y ^ 2 : ℝ) : ℝ) : EReal) ∧
      ∃ z ∈ Set.Icc (-2 : ℝ) 2,
        regLowerVal f (μ k) x = ((f (x, z) + (μ k / 2) * z ^ 2 : ℝ) : EReal) := by
    intro k x hx
    let g : ℝ → ℝ := fun y ↦ f (x, y) + (μ k / 2) * y ^ 2
    have hg_cont : Continuous g := by
      dsimp [g, f]; fun_prop
    obtain ⟨z, hz_mem, hz_min⟩ :=
      (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMinOn ⟨0, by norm_num, by norm_num⟩
        hg_cont.continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hgz0 : g z ≤ 0 := by
      have h := hz_min h0_mem
      dsimp [g, f] at h ⊢
      linarith
    have hglobal : ∀ y : ℝ, g z ≤ g y := fun y ↦ by
      by_cases hy : y ∈ Set.Icc (-2 : ℝ) 2
      · exact hz_min hy
      · have hy_sq : 4 < y ^ 2 := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with hy1 | hy2 <;> nlinarith
        have hx1 : x ≤ 1 := hx.2
        have hμ_pos_k : 0 < μ k := hμ_pos k
        have hgy_nn : 0 ≤ g y := by
          dsimp [g, f]
          have h1 : 1 ≤ (y - 1) ^ 2 := by nlinarith
          nlinarith [sq_nonneg y]
        linarith
    have hreg : regLowerVal f (μ k) x = (g z : EReal) := by
      rw [regLowerVal_def]
      refine le_antisymm ?_ (le_iInf fun y ↦ EReal.coe_le_coe_iff.2 ?_)
      · convert iInf_le (fun y : ℝ ↦ ((f (x, y) + (μ k / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) z using 2
        dsimp [g]
        simp only [sq_abs]
      · simpa [g, sq_abs] using hglobal y
    have hci : (⨅ y : Set.Icc (-2 : ℝ) 2, g y) = g z := by
      have : Nonempty (Set.Icc (-2 : ℝ) 2) := ⟨⟨0, by norm_num, by norm_num⟩⟩
      have hbdd : BddBelow (Set.range fun y : Set.Icc (-2 : ℝ) 2 ↦ g y) :=
        ⟨g z, by rintro _ ⟨y, rfl⟩; exact hz_min y.2⟩
      exact le_antisymm (ciInf_le hbdd ⟨z, hz_mem⟩) (le_ciInf fun y ↦ hz_min y.2)
    exact ⟨by rw [hreg, hci], z, hz_mem, hreg⟩
  have hex_min : ∀ k : ℕ, ∃ x_k ∈ X,
      IsMinOn (pessBvfsmApproxVal F f (P_f k) (θ k) (μ k)) X x_k := by
    intro k
    let r : ℝ → ℝ := fun x ↦ ⨅ y : Set.Icc (-2 : ℝ) 2, (f (x, y) + (μ k / 2) * y ^ 2 : ℝ)
    have hr_cont : ContinuousOn r X := by
      dsimp [X]
      refine continuousOn_iInf_Icc (a := (-1 : ℝ)) (b := 1) (c := (-2 : ℝ)) (d := 2)
        (G := fun p : ℝ × ℝ ↦ f p + (μ k / 2) * p.2 ^ 2) (by norm_num) ?_
      have hc : Continuous (fun p : ℝ × ℝ ↦ f p + (μ k / 2) * p.2 ^ 2) := by
        dsimp [f]; fun_prop
      exact hc.continuousOn
    let H : ℝ × ℝ → ℝ := fun p ↦
      F p - (P_f k (f p - r p.1)).toReal - (θ k / 2) * p.2 ^ 2
    have hH_cont : ContinuousOn H (X ×ˢ Set.Icc (-3 : ℝ) 3) := by
      have hP_cont : Continuous (fun ω : ℝ ↦ (P_f k ω).toReal) := by
        have heq : (fun ω : ℝ ↦ (P_f k ω).toReal) =
            fun ω : ℝ ↦ (1 / (2 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 8))) * (max ω 0) ^ 2 := by
          ext ω
          dsimp [P_f]
          rw [← EReal.coe_mul, EReal.toReal_coe]
        rw [heq]
        exact continuous_const.mul ((continuous_id.max continuous_const).pow 2)
      have hr1 : ContinuousOn (fun p : ℝ × ℝ ↦ r p.1) (X ×ˢ Set.Icc (-3 : ℝ) 3) :=
        hr_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1
      have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ f p - r p.1) (X ×ˢ Set.Icc (-3 : ℝ) 3) :=
        hf_c1.continuous.continuousOn.sub hr1
      exact (hF_c1.continuous.continuousOn.sub (hP_cont.comp_continuousOn hsub)).sub
        (continuous_const.mul (continuous_snd.pow 2)).continuousOn
    let ψ_k : ℝ → ℝ := fun x ↦ ⨆ y : Set.Icc (-3 : ℝ) 3, H (x, y)
    have hψ_cont : ContinuousOn ψ_k X := continuousOn_iSup_Icc (by norm_num) hH_cont
    obtain ⟨x_k, hx_mem, hx_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, by norm_num, by norm_num⟩ hψ_cont
    have hpess_eq : ∀ x ∈ X, pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) x = (ψ_k x : EReal) := by
      intro x hx
      obtain ⟨hreg_r, z, hz_mem, hreg_z⟩ := hreg_eq k hx
      have hterm : ∀ y : ℝ,
          (F (x, y) : EReal) - erealLift (P_f k) ((f (x, y) : EReal) - regLowerVal f (μ k) x) -
            (((θ k / 2) * ‖y‖ ^ 2 : ℝ) : EReal) = (H (x, y) : EReal) := by
        intro y
        rw [hreg_r]
        have hP_coe : (((P_f k (f (x, y) - r x)).toReal : ℝ) : EReal) = P_f k (f (x, y) - r x) :=
          EReal.coe_toReal ((isStdPenalty_quadPenalty _ (by positivity)).1 _).1
            ((isStdPenalty_quadPenalty _ (by positivity)).1 _).2
        rw [← EReal.coe_sub, erealLift_coe, ← hP_coe, ← EReal.coe_sub, ← EReal.coe_sub]
        dsimp [H, r]
        simp only [sq_abs]
      have hH_cont_x : ContinuousOn (fun y : ℝ ↦ H (x, y)) (Set.Icc (-3 : ℝ) 3) :=
        hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
      obtain ⟨w, hw_mem, hw_max⟩ :=
        (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_isMaxOn ⟨0, by norm_num, by norm_num⟩
          hH_cont_x
      have hz_mem3 : z ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith [hz_mem.1], by linarith [hz_mem.2]⟩
      have hHz_ge : -16 ≤ H (x, z) := by
        have hdiff_le : f (x, z) - r x ≤ 0 := by
          have h1 : (f (x, z) : EReal) - regLowerVal f (μ k) x =
              ((-(μ k / 2 * z ^ 2) : ℝ) : EReal) := by
            rw [hreg_z, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
            ring
          rw [hreg_r, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h1
          have hμ_pos_k : 0 < μ k := hμ_pos k
          nlinarith [sq_nonneg z]
        have hPz0 : (P_f k (f (x, z) - r x)).toReal = 0 := by
          simp [P_f, quadPenalty_apply, max_eq_right hdiff_le]
        have hθ_le : θ k ≤ 1 := by
          dsimp [θ]
          rw [div_le_one (by positivity)]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
          nlinarith
        dsimp [H, F]
        rw [hPz0]
        rcases hz_mem with ⟨hz1, hz2⟩
        have hz_sq4 : z ^ 2 ≤ 4 := by nlinarith
        nlinarith [sq_nonneg x, sq_nonneg z]
      have hglobal_max : ∀ y : ℝ, H (x, y) ≤ H (x, w) := fun y ↦ by
        by_cases hy : y ∈ Set.Icc (-3 : ℝ) 3
        · exact hw_max hy
        · have hy_sq : 9 < y ^ 2 := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
            rcases hy with hy1 | hy2 <;> nlinarith
          have hx_sq : x ^ 2 ≤ 1 := by rcases hx with ⟨h1, h2⟩; nlinarith
          have hP_nn : 0 ≤ (P_f k (f (x, y) - r x)).toReal :=
            EReal.toReal_nonneg (isStdPenalty_quadPenalty.nonneg (by positivity) _)
          have hq_nn : 0 ≤ (θ k / 2) * y ^ 2 := by have := hθ_nn k; positivity
          have hHy_le : H (x, y) ≤ -35 := by
            dsimp [H, F]
            nlinarith
          have hzw : H (x, z) ≤ H (x, w) := hw_max hz_mem3
          linarith
      have hsup_eq : pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) x = (H (x, w) : EReal) := by
        rw [pessBvfsmApproxVal_def]
        simp_rw [hterm]
        exact le_antisymm (iSup_le fun y ↦ EReal.coe_le_coe_iff.2 (hglobal_max y))
          (le_iSup (fun y : ℝ ↦ (H (x, y) : EReal)) w)
      have hci : ψ_k x = H (x, w) := by
        have : Nonempty (Set.Icc (-3 : ℝ) 3) := ⟨⟨0, by norm_num, by norm_num⟩⟩
        have hbdd : BddAbove (Set.range fun y : Set.Icc (-3 : ℝ) 3 ↦ H (x, y)) :=
          ⟨H (x, w), by rintro _ ⟨y, rfl⟩; exact hw_max y.2⟩
        exact le_antisymm (ciSup_le fun y ↦ hw_max y.2) (le_ciSup hbdd ⟨w, hw_mem⟩)
      rw [hsup_eq, hci]
    refine ⟨x_k, hx_mem, fun x hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq, hpess_eq x_k hx_mem, hpess_eq x hx, EReal.coe_le_coe_iff]
    exact hx_min hx
  choose x_seq hx_seq using hex_min
  have hneg_a_mem : ∀ k : ℕ, -(μ k) ∈ X := fun k ↦ by
    have hpos : 0 < μ k := hμ_pos k
    have hle1 : μ k ≤ 1 := by
      dsimp [μ]
      rw [div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have hreg_nonpos : ∀ (k : ℕ) {x : ℝ}, x ≤ μ k / 2 → regLowerVal f (μ k) x = 0 := by
    intro k x hx
    rw [regLowerVal_def]
    refine le_antisymm ?_ (le_iInf fun y ↦ EReal.coe_nonneg.2 ?_)
    · exact (iInf_le _ 0).trans_eq (EReal.coe_eq_coe_iff.2 (by dsimp [f]; simp))
    · dsimp [f]
      simp only [sq_abs]
      nlinarith [sq_nonneg y, sq_nonneg (y - 1)]
  have hupper_neg_a : ∀ k : ℕ,
      pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) (-(μ k)) ≤
        (((27 / 2 : ℝ) * (μ k) ^ 2 : ℝ) : EReal) := by
    intro k
    have ha_pos : 0 < μ k := hμ_pos k
    rw [pessBvfsmApproxVal_def, hreg_nonpos k (by linarith)]
    simp_rw [sub_zero]
    refine iSup_le fun y ↦ ?_
    have hf_ge : (μ k) * y ^ 2 ≤ f (-(μ k), y) := by
      dsimp [f]
      nlinarith [sq_nonneg y, sq_nonneg (y - 1)]
    have hf_nn : 0 ≤ f (-(μ k), y) := by nlinarith [sq_nonneg y]
    have hP_ge : (((1 / (2 * (μ k) ^ 2)) * y ^ 4 : ℝ) : EReal) ≤
        erealLift (P_f k) (f (-(μ k), y) : EReal) := by
      rw [erealLift_coe]
      dsimp [P_f]
      rw [max_eq_left hf_nn, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hσ_eq : (1 : ℝ) / ((k : ℝ) + 1) ^ 8 = (μ k) ^ 4 := by
        dsimp [μ]
        field_simp
      rw [hσ_eq]
      have hsq : ((μ k) * y ^ 2) ^ 2 ≤ (f (-(μ k), y)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hf_ge 2
      have h1 : (1 / (2 * (μ k) ^ 2)) * y ^ 4 = (1 / (2 * (μ k) ^ 4)) * ((μ k) * y ^ 2) ^ 2 := by
        field_simp [ha_pos.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hterm_le : (F (-(μ k), y) : EReal) - erealLift (P_f k) (f (-(μ k), y) : EReal) -
        (((θ k / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
        (((μ k) ^ 2 + 5 * y ^ 2 - (1 + 1 / (2 * (μ k) ^ 2)) * y ^ 4 : ℝ) : EReal) := by
      have hP_toReal : erealLift (P_f k) (f (-(μ k), y) : EReal) =
          (((P_f k (f (-(μ k), y))).toReal : ℝ) : EReal) := by
        rw [erealLift_coe]
        exact (EReal.coe_toReal ((isStdPenalty_quadPenalty _ (by positivity)).1 _).1
          ((isStdPenalty_quadPenalty _ (by positivity)).1 _).2).symm
      rw [hP_toReal, EReal.coe_le_coe_iff] at hP_ge
      rw [hP_toReal, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hq_nn : 0 ≤ (θ k / 2) * ‖y‖ ^ 2 := by have := hθ_nn k; positivity
      dsimp [F]
      nlinarith
    refine hterm_le.trans (EReal.coe_le_coe_iff.2 ?_)
    set A : ℝ := 1 + 1 / (2 * (μ k) ^ 2)
    have hA_pos : 0 < A := by positivity
    have hcs : 5 * y ^ 2 - A * y ^ 4 ≤ 25 / (4 * A) := by
      have hsq : 0 ≤ A * (y ^ 2 - 5 / (2 * A)) ^ 2 := by positivity
      have hid : 25 / (4 * A) - (5 * y ^ 2 - A * y ^ 4) = A * (y ^ 2 - 5 / (2 * A)) ^ 2 := by
        field_simp; ring
      linarith
    have h25 : 25 / (4 * A) ≤ (25 / 2) * (μ k) ^ 2 := by
      have hmul : 2 / (μ k) ^ 2 ≤ 4 * A := by
        dsimp [A]
        ring_nf
        linarith
      rw [div_le_iff₀ (by positivity)]
      calc
        25 = (25 / 2) * (μ k) ^ 2 * (2 / (μ k) ^ 2) := by field_simp
        _ ≤ (25 / 2) * (μ k) ^ 2 * (4 * A) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
    linarith
  have hlower_nonpos : ∀ (k : ℕ) {x : ℝ}, x ≤ μ k / 2 →
      (x ^ 2 : EReal) ≤ pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) x := by
    intro k x hx
    rw [pessBvfsmApproxVal_def]
    refine (le_iSup _ 0).trans_eq' ?_
    rw [hreg_nonpos k hx]
    have hf0 : (f (x, 0) : EReal) = 0 := EReal.coe_eq_coe_iff.2 (by dsimp [f]; simp)
    rw [hf0, sub_zero, ← EReal.coe_zero, erealLift_coe]
    dsimp [F, P_f]
    simp
  have hlower_gt : ∀ (k : ℕ) {x : ℝ}, μ k / 2 < x → x ≤ 1 →
      ((1 / 2 : ℝ) : EReal) ≤ pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) x := by
    intro k x hx_gt hx_le
    obtain ⟨_, z, _, hreg_z⟩ := hreg_eq k ⟨by have := hμ_nn k; linarith, hx_le⟩
    set u : ℝ := x - μ k / 2
    have hμ_pos_k : 0 < μ k := hμ_pos k
    have hu_pos : 0 < u := sub_pos.2 hx_gt
    have hu_lt1 : u < 1 := by dsimp [u]; linarith
    have hz_min1 : f (x, z) + (μ k / 2) * z ^ 2 ≤ f (x, 1) + (μ k / 2) * 1 ^ 2 := by
      have hle : regLowerVal f (μ k) x ≤ ((f (x, 1) + (μ k / 2) * ‖(1 : ℝ)‖ ^ 2 : ℝ) : EReal) :=
        regLowerVal_def f (μ k) x ▸ iInf_le _ 1
      rw [hreg_z, EReal.coe_le_coe_iff] at hle
      simpa using hle
    have hz_eq : f (x, z) + (μ k / 2) * z ^ 2 = z ^ 2 * ((z - 1) ^ 2 - u) := by
      dsimp [f, u]; ring
    have h1_eq : f (x, 1) + (μ k / 2) * 1 ^ 2 = -u := by
      dsimp [f, u]; ring
    rw [hz_eq, h1_eq] at hz_min1
    have hz_sq_ge : 1 ≤ z ^ 2 := by
      have hsub : -u * z ^ 2 ≤ z ^ 2 * ((z - 1) ^ 2 - u) := by
        nlinarith [sq_nonneg z, sq_nonneg (z - 1)]
      nlinarith
    have hz_sq_lt : z ^ 2 < 4 := by
      have hfac : z ^ 2 * ((z - 1) ^ 2 - u) < 0 := by linarith
      have hpos_sq : 0 < z ^ 2 := by linarith
      have hzm1 : (z - 1) ^ 2 < u := by nlinarith
      nlinarith
    rw [pessBvfsmApproxVal_def]
    refine le_trans ?_ (le_iSup _ z)
    rw [hreg_z, ← EReal.coe_sub]
    have hdiff_le : f (x, z) - (f (x, z) + (μ k / 2) * z ^ 2) ≤ 0 := by
      have := hμ_nn k; nlinarith [sq_nonneg z]
    have hP0 : erealLift (P_f k)
        ((f (x, z) - (f (x, z) + (μ k / 2) * z ^ 2) : ℝ) : EReal) = 0 := by
      rw [erealLift_coe]
      dsimp [P_f]
      rw [max_eq_right hdiff_le]
      simp
    rw [hP0, sub_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hθ_le : θ k ≤ 1 := by
      dsimp [θ]
      rw [div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      nlinarith
    dsimp [F]
    simp only [sq_abs]
    nlinarith [sq_nonneg x]
  have hx_bound : ∀ k ≥ 2, |x_seq k| ≤ 4 * μ k ∧
      (pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) (x_seq k)).toReal ≤ (27 / 2 : ℝ) * (μ k) ^ 2 := by
    intro k hk
    have hk_real : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    have hμ_le : μ k ≤ 1 / 9 := by
      dsimp [μ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hmin_le : pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) (x_seq k) ≤
        (((27 / 2 : ℝ) * (μ k) ^ 2 : ℝ) : EReal) :=
      ((hx_seq k).2 (hneg_a_mem k)).trans (hupper_neg_a k)
    have h27_lt : (27 / 2 : ℝ) * (μ k) ^ 2 < 1 / 2 := by
      have hμ_nn_k := hμ_nn k
      nlinarith
    have hx_le_half : x_seq k ≤ μ k / 2 := by
      by_contra hgt
      have h12 := hlower_gt k (lt_of_not_ge hgt) (hx_seq k).1.2
      have hlt : ((1 / 2 : ℝ) : EReal) < ((1 / 2 : ℝ) : EReal) :=
        h12.trans_lt (hmin_le.trans_lt (EReal.coe_lt_coe_iff.2 h27_lt))
      exact lt_irrefl _ hlt
    have hx_sq_le : (x_seq k) ^ 2 ≤ (27 / 2 : ℝ) * (μ k) ^ 2 := by
      have h1 := (hlower_nonpos k hx_le_half).trans hmin_le
      exact EReal.coe_le_coe_iff.1 h1
    have habs_le : |x_seq k| ≤ 4 * μ k :=
      abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (μ k)])
        (by have := hμ_nn k; positivity))
    have htoReal : (pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) (x_seq k)).toReal ≤
        (27 / 2 : ℝ) * (μ k) ^ 2 := by
      have hbot : pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) (x_seq k) ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe _) (hlower_nonpos k hx_le_half)).ne'
      have htop : pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) (x_seq k) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) hmin_le
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hmin_le
      exact hmin_le
    exact ⟨habs_le, htoReal⟩
  have hx_tendsto : Tendsto x_seq atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h4μ : Tendsto (fun k ↦ 4 * μ k) atTop (𝓝 0) := by simpa using hμ_lim.const_mul 4
    filter_upwards [eventually_ge_atTop 2, (tendsto_order.1 h4μ).2 ε hε] with k hk hlt
    rw [Real.dist_eq, sub_zero]
    exact (hx_bound k hk).1.trans_lt hlt
  have hval0 : pessBilevelVal F f 0 = ((4 : ℝ) : EReal) := by
    rw [pessBilevelVal_def]
    have h1_mem : (1 : ℝ) ∈ lowerSolSet f 0 := fun z ↦ by
      dsimp [f]; nlinarith [sq_nonneg z, sq_nonneg (z - 1)]
    have hF01 : (F (0, 1) : EReal) = ((4 : ℝ) : EReal) := by
      have h : F (0, 1) = 4 := by dsimp [F]; norm_num
      rw [h]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.2 ?_
      have hy0 : y ^ 2 * (y - 1) ^ 2 ≤ 0 := by
        have := hy 0
        dsimp [f] at this
        simpa using this
      have hzero : y = 0 ∨ y = 1 := by
        have hprod : (y * (y - 1)) ^ 2 ≤ 0 := by linarith
        rcases mul_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hprod (sq_nonneg _))) with h0 | h1
        · exact .inl h0
        · exact .inr (sub_eq_zero.1 h1)
      rcases hzero with rfl | rfl <;> (dsimp [F]; norm_num)
    · rw [← hF01]
      exact le_iSup₂ (f := fun y (_ : y ∈ lowerSolSet f 0) ↦ (F (0, y) : EReal)) 1 h1_mem
  have hval_neg_half : pessBilevelVal F f (-1 / 2) = ((1 / 4 : ℝ) : EReal) := by
    rw [pessBilevelVal_def]
    have h0_mem : (0 : ℝ) ∈ lowerSolSet f (-1 / 2) := fun z ↦ by
      dsimp [f]; nlinarith [sq_nonneg z, sq_nonneg (z - 1)]
    have hF_nh : (F (-1 / 2, 0) : EReal) = ((1 / 4 : ℝ) : EReal) := by
      have h : F (-1 / 2, 0) = 1 / 4 := by dsimp [F]; norm_num
      rw [h]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.2 ?_
      have hy0 : y = 0 := by
        have hle := hy 0
        dsimp [f] at hle
        nlinarith [sq_nonneg y, sq_nonneg (y - 1)]
      rw [hy0]
      dsimp [F]
      norm_num
    · rw [← hF_nh]
      exact le_iSup₂ (f := fun y (_ : y ∈ lowerSolSet f (-1 / 2)) ↦
        (F (-1 / 2, y) : EReal)) 0 h0_mem
  have hinf_opt : (⨅ x ∈ X, pessBilevelVal F f x) = 0 := by
    refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ ?_)
    · rw [← EReal.coe_zero, ← not_lt]
      intro hlt
      obtain ⟨r, hr0, hr_inf⟩ := EReal.exists_between_coe_real hlt
      replace hr0 : 0 < r := EReal.coe_lt_coe_iff.1 hr0
      set x_t : ℝ := -min (1 / 2 : ℝ) (Real.sqrt (r / 2))
      have hxt_neg : x_t < 0 := by
        have hpos : 0 < min (1 / 2 : ℝ) (Real.sqrt (r / 2)) :=
          lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))
        linarith
      have hxt_mem : x_t ∈ X := by
        have hle : min (1 / 2 : ℝ) (Real.sqrt (r / 2)) ≤ 1 / 2 := min_le_left _ _
        exact ⟨by linarith, by linarith⟩
      have hsol_xt : lowerSolSet f x_t = {0} := by
        ext y
        rw [mem_lowerSolSet_iff, Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hy z ↦ ?_⟩
        · have hle := hy 0
          dsimp [f] at hle
          have hprod : 0 ≤ y ^ 2 * (y - 1) ^ 2 := by positivity
          have hnx : 0 < -x_t := neg_pos.2 hxt_neg
          have hxy : 0 ≤ -x_t * y ^ 2 := by positivity
          have hy2 : y ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.1 hy2
        · rw [hy]
          dsimp [f]
          nlinarith [sq_nonneg z, sq_nonneg (z - 1)]
      have hpess_xt : pessBilevelVal F f x_t = (x_t ^ 2 : EReal) := by
        rw [pessBilevelVal_def, hsol_xt]
        simp [F]
      have hxt_sq : x_t ^ 2 ≤ r / 2 := by
        have hle : min (1 / 2 : ℝ) (Real.sqrt (r / 2)) ≤ Real.sqrt (r / 2) := min_le_right _ _
        have hnn : 0 ≤ min (1 / 2 : ℝ) (Real.sqrt (r / 2)) :=
          le_min (by norm_num) (Real.sqrt_nonneg _)
        calc
          x_t ^ 2 = (min (1 / 2 : ℝ) (Real.sqrt (r / 2))) ^ 2 := by ring
          _ ≤ (Real.sqrt (r / 2)) ^ 2 := pow_le_pow_left₀ hnn hle 2
          _ = r / 2 := Real.sq_sqrt (by positivity)
      have hle_inf : (⨅ x ∈ X, pessBilevelVal F f x) ≤ (r : EReal) := by
        refine (iInf₂_le x_t hxt_mem).trans ?_
        rw [hpess_xt, ← EReal.coe_pow, EReal.coe_le_coe_iff]
        linarith
      exact not_lt_of_ge hle_inf hr_inf
    · obtain ⟨y, hy⟩ := hne x hx
      rw [pessBilevelVal_def]
      refine (EReal.coe_nonneg.2 ?_).trans
        (le_iSup₂ (f := fun z (_ : z ∈ lowerSolSet f x) ↦ (F (x, z) : EReal)) y hy)
      rcases le_or_gt x 0 with hx0 | hx0
      · by_cases hy1 : y = 0
        · rw [hy1]; dsimp [F]; ring_nf; positivity
        · have hx_zero : x = 0 := by
            rcases lt_or_eq_of_le hx0 with hx_lt | rfl
            · exfalso
              apply hy1
              have hle := hy 0
              dsimp [f] at hle
              have hprod : 0 ≤ y ^ 2 * (y - 1) ^ 2 := by positivity
              have hnx : 0 < -x := neg_pos.2 hx_lt
              have hxy : 0 ≤ -x * y ^ 2 := by positivity
              have hy2 : y ^ 2 = 0 := by nlinarith
              exact sq_eq_zero_iff.1 hy2
            · rfl
          rw [hx_zero]
          have hle := hy 0
          dsimp [f] at hle
          rw [hx_zero] at hle
          have h01 : y = 0 ∨ y = 1 := by
            have hprod : (y * (y - 1)) ^ 2 ≤ 0 := by linarith
            rcases mul_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hprod (sq_nonneg _))) with h0 | h1
            · exact .inl h0
            · exact .inr (sub_eq_zero.1 h1)
          rcases h01 with rfl | rfl <;> (dsimp [F]; norm_num)
      · have hy_min1 : f (x, y) ≤ f (x, 1) := hy 1
        dsimp [f] at hy_min1
        have h1_eq : 1 ^ 2 * (1 - 1 : ℝ) ^ 2 - x * 1 ^ 2 = -x := by ring
        rw [h1_eq] at hy_min1
        have hy_sq_ge : 1 ≤ y ^ 2 := by
          have hsub : -x * y ^ 2 ≤ y ^ 2 * (y - 1) ^ 2 - x * y ^ 2 := by
            nlinarith [sq_nonneg y, sq_nonneg (y - 1)]
          nlinarith
        have hy_sq_lt : y ^ 2 < 4 := by
          have hfac : y ^ 2 * ((y - 1) ^ 2 - x) < 0 := by linarith
          have hpos_sq : 0 < y ^ 2 := by linarith
          have hym1 : (y - 1) ^ 2 < x := by nlinarith
          have hx1 : x ≤ 1 := hx.2
          nlinarith
        dsimp [F]
        nlinarith [sq_nonneg x]
  have hval_tendsto : Tendsto (fun k : ℕ ↦ ⨅ x ∈ X, pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) x)
      atTop (𝓝 (⨅ x ∈ X, pessBilevelVal F f x)) := by
    rw [hinf_opt]
    have hinf_eq : ∀ k : ℕ, (⨅ x ∈ X, pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) x) =
        pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) (x_seq k) := fun k ↦
      le_antisymm (iInf₂_le (x_seq k) (hx_seq k).1) (le_iInf₂ fun x hx ↦ (hx_seq k).2 hx)
    simp_rw [hinf_eq]
    rw [tendsto_order]
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hx_le_half : x_seq k ≤ μ k / 2 := by
        by_contra hgt
        have h12 := hlower_gt k (lt_of_not_ge hgt) (hx_seq k).1.2
        have hmin_le := ((hx_seq k).2 (hneg_a_mem k)).trans (hupper_neg_a k)
        have hμ_le : μ k ≤ 1 / 9 := by
          have hk_real : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
          dsimp [μ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have h27_lt : (27 / 2 : ℝ) * (μ k) ^ 2 < 1 / 2 := by have := hμ_nn k; nlinarith
        exact lt_irrefl ((1 / 2 : ℝ) : EReal)
          (h12.trans_lt (hmin_le.trans_lt (EReal.coe_lt_coe_iff.2 h27_lt)))
      exact hc.trans_le
        ((EReal.coe_nonneg.2 (sq_nonneg (x_seq k))).trans (hlower_nonpos k hx_le_half))
    · obtain ⟨r, hr0, hrc⟩ := EReal.exists_between_coe_real hc
      replace hr0 : 0 < r := EReal.coe_lt_coe_iff.1 hr0
      have h27_lim : Tendsto (fun k ↦ (27 / 2 : ℝ) * (μ k) ^ 2) atTop (𝓝 0) := by
        simpa using (hμ_lim.pow 2).const_mul (27 / 2 : ℝ)
      filter_upwards [eventually_ge_atTop 2, (tendsto_order.1 h27_lim).2 r hr0] with k hk hrk
      have hmin_le := ((hx_seq k).2 (hneg_a_mem k)).trans (hupper_neg_a k)
      exact hmin_le.trans_lt ((EReal.coe_lt_coe_iff.2 hrk).trans hrc)
  have hnot_min : ¬ IsMinOn (pessBilevelVal F f) X 0 := by
    intro hmin0
    have hle : pessBilevelVal F f 0 ≤ pessBilevelVal F f (-1 / 2) :=
      hmin0 (⟨by norm_num, by norm_num⟩ : (-1 / 2 : ℝ) ∈ X)
    rw [hval0, hval_neg_half, EReal.coe_le_coe_iff] at hle
    norm_num at hle
  exact ⟨isClosed_Icc, hne, hF_c1, hf_c1, hF_neg_lb, hP_f, hθ_pos, hθ_lim, hμ_pos, hμ_lim,
    x_seq, hx_seq, hx_tendsto, hval_tendsto, hnot_min⟩

end PessimisticCounterexample

end Papers.arxiv_2110_04974
