/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Alberto G. Setti, Radosław
   K. Wojciechowski, "The generalized porous medium equation on graphs: existence and uniqueness
   of solutions with $$\ell ^1$$ data", arXiv:2112.01733, https://arxiv.org/abs/2112.01733, DOI:
   https://doi.org/10.1007/s00526-022-02249-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01733.GraphSetup

/-!
# Weighted Nonlinear Minimum Principle, Comparison Theorems, and Forward-Neighbor Exhaustions

This module develops the nonlinear comparison and minimum/maximum principles for operators of the
form $\sigma \Psi + \lambda \Delta$ and $\Psi + \lambda \Delta$ on weighted graphs
$G = (X, w, \kappa, \mu)$ (`arXiv:2112.01733v2`), together with the graph-metric sphere and
forward-neighbor machinery bridging to finite connected exhaustions (`lem:chain1`, `lem:chain2`).

## Main declarations

- **Descent step and nonlinear minimum/maximum principles**: `GPME.exists_adj_lt_of_neg`,
  `GPME.min_principle_nonneg_of_attainsMin`, `GPME.min_principle_nonneg_of_no_infinitePath`,
  `GPME.min_principle_nonneg_of_infinitePath_summable`, `GPME.min_principle_nonneg`,
  `GPME.comparison_principle_nonneg`, `GPME.weighted_comparison_principle_nonneg`,
  `GPME.min_principle_nonneg_finite`, `GPME.min_principle_nonpos_of_attainsMax`,
  `GPME.min_principle_nonpos_of_no_infinitePath`,
  `GPME.min_principle_nonpos_of_infinitePath_summable`, `GPME.min_principle_nonpos`,
  `GPME.comparison_principle_nonpos`, `GPME.weighted_comparison_principle_nonpos`,
  `GPME.min_principle_nonpos_finite`.
- **Strong minimum principle and zero propagation**: `GPME.strong_min_zero_of_exists_zero`,
  `GPME.strong_max_zero_of_exists_zero`, `GPME.strong_min_eq_zero_of_min_nonpos`,
  `GPME.strong_max_eq_zero_of_max_nonneg`.
- **Comparison principles for two solutions**: `GPME.comparison_of_attainsMin`,
  `GPME.comparison_of_no_infinitePath`, `GPME.comparison_finite`,
  `GPME.comparison_of_infinitePath_summable`, `GPME.comparison`,
  `GPME.comparison_dirichlet_finite`, `GPME.strong_comparison_eq_of_min_nonpos`,
  `GPME.strong_comparison_eq_of_le_of_exists_le`.
- **Spheres, forward neighbors, and exhaustion bridges**: `GPME.sphere`, `GPME.sphere_def`,
  `GPME.mem_sphere_iff`, `GPME.sphere_zero`, `GPME.forwardNeighbors`, `GPME.forwardNeighbors_def`,
  `GPME.mem_forwardNeighbors_iff`, `GPME.mem_sphere_succ_of_mem_forwardNeighbors`,
  `GPME.mem_forwardNeighbors_of_mem_sphere_adj`,
  `GPME.exists_mem_forwardNeighbors_of_connected_infinite`,
  `GPME.exists_forwardNeighbor_outside_of_finite`, `GPME.exists_geodesic_forwardNeighbors`,
  `GPME.sphere_finite_of_locallyFinite`, `GPME.closedBall_eq_biUnion_sphere`,
  `GPME.mem_vertexInterior_ball_iff_forwardNeighbors_empty`,
  `GPME.exists_connected_finite_exhaustion_with_forwardNeighbors`,
  `GPME.exists_locallyFinite_sphere_exhaustion`.
- **Positive and negative witnesses**: `GPME.comparison_finite_witness_fin2`,
  `GPME.comparison_principle_nonneg_witness_natRayGraph`,
  `GPME.exists_strong_min_counterexample_disconnected`,
  `GPME.exists_comparison_counterexample_psi_zero_pos`,
  `GPME.exists_strong_min_counterexample_not_inFormalDomain`,
  `GPME.exists_comparison_counterexample_finiteMeasureRay`.

## Source correspondence

Corresponds to `GPMEgraphs_REVISED-FINAL.tex` (`arXiv:2112.01733v2`):
- `\label{thm:min_principle}` (`lines 1894–1964`): `GPME.exists_adj_lt_of_neg`,
  `GPME.min_principle_nonneg_of_attainsMin`, `GPME.min_principle_nonneg_of_no_infinitePath`,
  `GPME.min_principle_nonneg_of_infinitePath_summable`, `GPME.min_principle_nonneg`,
  `GPME.comparison_principle_nonneg`, `GPME.min_principle_nonpos_of_attainsMax`,
  `GPME.min_principle_nonpos_of_no_infinitePath`,
  `GPME.min_principle_nonpos_of_infinitePath_summable`, `GPME.min_principle_nonpos`,
  `GPME.comparison_principle_nonpos`, `GPME.strong_min_zero_of_exists_zero`,
  `GPME.strong_max_zero_of_exists_zero`.
- `\label{remark:strongmin}` (`lines 1966–1969`): `GPME.strong_min_eq_zero_of_min_nonpos`,
  `GPME.strong_max_eq_zero_of_max_nonneg`.
- `\label{cor:comparison}` (`lines 1971–1978`): `GPME.weighted_comparison_principle_nonneg`,
  `GPME.weighted_comparison_principle_nonpos`.
- `\label{cor:min}` and `\label{rmk:strongmin}` (`lines 1981–2013`):
  `GPME.comparison_of_attainsMin`, `GPME.comparison_of_no_infinitePath`,
  `GPME.comparison_finite`, `GPME.comparison_of_infinitePath_summable`, `GPME.comparison`,
  `GPME.comparison_dirichlet_finite`, `GPME.strong_comparison_eq_of_min_nonpos`,
  `GPME.strong_comparison_eq_of_le_of_exists_le`.
- Spheres, forward neighbors, and exhaustion bridges (`lines 2021–2028`, `\label{lem:chain1}`,
  `\label{lem:chain2}`): `GPME.sphere`, `GPME.forwardNeighbors`,
  `GPME.exists_mem_forwardNeighbors_of_connected_infinite`,
  `GPME.exists_forwardNeighbor_outside_of_finite`, `GPME.exists_geodesic_forwardNeighbors`,
  `GPME.exists_connected_finite_exhaustion_with_forwardNeighbors`,
  `GPME.exists_locallyFinite_sphere_exhaustion`.
-/

@[expose] public section

namespace Papers.arxiv_2112_01733.GPME

open WeightedGraph SimpleGraph

/-! ### Weighted Nonlinear Minimum and Comparison Principles -/

section MinimumPrinciple

variable {X : Type*} {w : X → X → ℝ} {κ μ σ : X → ℝ} {ψ : ℝ → ℝ} {lam : ℝ} {v : X → ℝ}

/-- **Fundamental descent step**: at any vertex $x$ with $v(x) < 0$ where
$\sigma(x) \psi(v(x)) + \lambda (\Delta v)(x) \ge 0$ (for $\kappa(x) \ge 0$, $\mu(x) > 0$,
$\sigma(x) > 0$, $\lambda > 0$, strictly monotone $\psi$ with $\psi(0) \le 0$, and
$v \in \mathrm{dom}(\Delta)$), there exists an adjacent vertex $y \sim x$ with $v(y) < v(x)$. -/
theorem exists_adj_lt_of_neg (hw : IsGraphWeight w) {x : X}
    (hκ : 0 ≤ κ x) (hμ : 0 < μ x) (hv : InFormalDomain w v) (hσ : 0 < σ x)
    (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam)
    (hsuper : 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x) (hx : v x < 0) :
    ∃ y, (supportGraph w hw).Adj x y ∧ v y < v x := by
  have hψx : ψ (v x) < 0 := (hψ hx).trans_le hψ0
  have hσψ : σ x * ψ (v x) < 0 := mul_neg_of_pos_of_neg hσ hψx
  have hκv : κ x * v x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ hx.le
  rw [weightedSchrodinger_eq_add_div] at hsuper
  have hlap : 0 < formalLaplacian w v x := by
    by_contra hle
    push Not at hle
    have hnum : formalLaplacian w v x + κ x * v x ≤ 0 := add_nonpos hle hκv
    have hdiv : (formalLaplacian w v x + κ x * v x) / μ x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hμ.le
    have hlamdiv : lam * ((formalLaplacian w v x + κ x * v x) / μ x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam.le hdiv
    linarith
  rw [formalLaplacian_def] at hlap
  by_contra hno
  push Not at hno
  have hterm : ∀ y, w x y * (v x - v y) ≤ 0 := fun y ↦ by
    rcases lt_or_eq_of_le (hw.nonneg x y) with hpos | hzero
    · have hadj : (supportGraph w hw).Adj x y := (supportGraph_adj w hw x y).mpr hpos
      exact mul_nonpos_of_nonneg_of_nonpos (hw.nonneg x y) (sub_nonpos.mpr (hno y hadj))
    · rw [← hzero, zero_mul]
  have htsum : ∑' y, w x y * (v x - v y) ≤ 0 := by
    have hle := (summable_edge_diff hw hv x).tsum_le_tsum hterm summable_zero
    simpa only [tsum_zero] using hle
  linarith

private lemma exists_injectiveRay_of_neg (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam)
    (hsuper : ∀ x, 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x)
    {x₀ : X} (hx₀ : v x₀ < 0) :
    ∃ γ : ℕ → X,
      (supportGraph w hw).IsInjectiveRay γ ∧ γ 0 = x₀ ∧ StrictAnti (fun n ↦ v (γ n)) := by
  have hstep : ∀ x : X, v x < 0 → ∃ y, (supportGraph w hw).Adj x y ∧ v y < v x := fun x hx ↦
    exists_adj_lt_of_neg hw (hκ x) (hμ x) hv (hσ x) hψ hψ0 hlam (hsuper x) hx
  let step : {x : X // v x < 0} → {x : X // v x < 0} := fun p ↦
    ⟨Classical.choose (hstep p.1 p.2), (Classical.choose_spec (hstep p.1 p.2)).2.trans p.2⟩
  let seq : ℕ → {x : X // v x < 0} := fun n ↦ step^[n] ⟨x₀, hx₀⟩
  let γ : ℕ → X := fun n ↦ (seq n).1
  have hsucc : ∀ n, γ (n + 1) = (step (seq n)).1 := fun n ↦
    congrArg Subtype.val (Function.iterate_succ_apply' step n ⟨x₀, hx₀⟩)
  have hadj : ∀ n, (supportGraph w hw).Adj (γ n) (γ (n + 1)) := fun n ↦ by
    rw [hsucc n]
    exact (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1
  have hanti : StrictAnti (fun n ↦ v (γ n)) := strictAnti_nat_of_succ_lt fun n ↦ by
    rw [hsucc n]
    exact (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2
  have hinj : Function.Injective γ := fun _ _ hmn ↦ hanti.injective (congrArg v hmn)
  exact ⟨γ, ⟨hinj, hadj⟩, rfl, hanti⟩

/-- **Weighted nonlinear minimum principle, Case 1**: if $(\sigma \Psi + \lambda \Delta) v \ge 0$
with $\sigma > 0$, $\psi$ strictly monotone, $\psi(0) \le 0$, $\lambda > 0$, $\kappa \ge 0$,
$\mu > 0$, $v \in \mathrm{dom}(\Delta)$, and $v$ attains its global minimum, then $v \ge 0$. -/
theorem min_principle_nonneg_of_attainsMin (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam)
    (hsuper : ∀ x, 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x)
    (hmin : ∃ x₀, ∀ x, v x₀ ≤ v x) :
    ∀ x, 0 ≤ v x := by
  obtain ⟨x₀, hx₀⟩ := hmin
  by_contra hneg
  push Not at hneg
  obtain ⟨x, hx⟩ := hneg
  have hx₀_neg : v x₀ < 0 := (hx₀ x).trans_lt hx
  obtain ⟨y, _, hy⟩ := exists_adj_lt_of_neg hw (hκ x₀) (hμ x₀) hv (hσ x₀) hψ hψ0 hlam
    (hsuper x₀) hx₀_neg
  linarith [hx₀ y]

/-- **Weighted nonlinear minimum principle, Case 2**: if $(\sigma \Psi + \lambda \Delta) v \ge 0$
with $\sigma > 0$, $\psi$ strictly monotone, $\psi(0) \le 0$, $\lambda > 0$, $\kappa \ge 0$,
$\mu > 0$, $v \in \mathrm{dom}(\Delta)$, and the support graph contains no infinite injective ray,
then $v \ge 0$. -/
theorem min_principle_nonneg_of_no_infinitePath (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam)
    (hsuper : ∀ x, 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x)
    (hno : ¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) :
    ∀ x, 0 ≤ v x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨x₀, hx₀⟩ := hneg
  obtain ⟨γ, hγ, _, _⟩ := exists_injectiveRay_of_neg hw hκ hμ hv hσ hψ hψ0 hlam hsuper hx₀
  exact hno ⟨γ, hγ⟩

/-- **Weighted nonlinear minimum principle, Case 3**: if $(\sigma \Psi + \lambda \Delta) v \ge 0$
with $\sigma > 0$, $\psi$ strictly monotone, $\psi(0) \le 0$, $\lambda > 0$, $\kappa \ge 0$,
$\mu > 0$, $v \in \mathrm{dom}(\Delta)$, and along every injective ray $\gamma$ we have
$\sum_n \mu(\gamma(n)) = \infty$ and $\sum_n |v(\gamma(n))|^p \mu(\gamma(n)) < \infty$ for some
$p > 0$, then $v \ge 0$. -/
theorem min_principle_nonneg_of_infinitePath_summable (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam)
    (hsuper : ∀ x, 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x)
    (hray : ∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
      ¬ Summable (fun n ↦ μ (γ n)) ∧
        ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * μ (γ n))) :
    ∀ x, 0 ≤ v x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨x₀, hx₀⟩ := hneg
  obtain ⟨γ, hγ, hγ0, hanti⟩ :=
    exists_injectiveRay_of_neg hw hκ hμ hv hσ hψ hψ0 hlam hsuper hx₀
  obtain ⟨hnot_sum, p, hp, hsum⟩ := hray γ hγ
  have hpos_c : 0 < -v x₀ := neg_pos.mpr hx₀
  have hbound : ∀ n, (-v x₀) ^ p * μ (γ n) ≤ |v (γ n)| ^ p * μ (γ n) := fun n ↦ by
    have hvn : v (γ n) ≤ v x₀ := by
      simpa only [hγ0] using hanti.antitone (Nat.zero_le n)
    have hvn_neg : v (γ n) < 0 := hvn.trans_lt hx₀
    have habs : -v x₀ ≤ |v (γ n)| := by
      rw [abs_of_neg hvn_neg]
      linarith
    have hrpow : (-v x₀) ^ p ≤ |v (γ n)| ^ p := Real.rpow_le_rpow hpos_c.le habs hp.le
    exact mul_le_mul_of_nonneg_right hrpow (hμ (γ n)).le
  have hsum_scaled : Summable (fun n ↦ (-v x₀) ^ p * μ (γ n)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg hpos_c.le p) (hμ (γ n)).le)
      hbound hsum
  have hc_pos : 0 < (-v x₀) ^ p := Real.rpow_pos_of_pos hpos_c p
  exact hnot_sum ((hsum_scaled.mul_left ((-v x₀) ^ p)⁻¹).congr fun n ↦
    inv_mul_cancel_left₀ hc_pos.ne' (μ (γ n)))

/-- **Unified weighted nonlinear minimum principle**: if $(\sigma \Psi + \lambda \Delta) v \ge 0$
under any of Cases 1, 2, or 3, then $v \ge 0$. -/
theorem min_principle_nonneg (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam)
    (hsuper : ∀ x, 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x)
    (hcase : (∃ x₀, ∀ x, v x₀ ≤ v x) ∨
      (¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) ∨
      (∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
        ¬ Summable (fun n ↦ μ (γ n)) ∧
          ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * μ (γ n)))) :
    ∀ x, 0 ≤ v x := by
  rcases hcase with hmin | hno | hray
  · exact min_principle_nonneg_of_attainsMin hw hκ hμ hv hσ hψ hψ0 hlam hsuper hmin
  · exact min_principle_nonneg_of_no_infinitePath hw hκ hμ hv hσ hψ hψ0 hlam hsuper hno
  · exact min_principle_nonneg_of_infinitePath_summable hw hκ hμ hv hσ hψ hψ0 hlam hsuper hray

/-- Specialization of `GPME.min_principle_nonneg` to $\sigma \equiv 1$
($(\Psi + \lambda \Delta) v \ge 0 \implies v \ge 0$). -/
theorem comparison_principle_nonneg (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam)
    (hsuper : ∀ x, 0 ≤ ψ (v x) + lam * weightedSchrodinger w κ μ v x)
    (hcase : (∃ x₀, ∀ x, v x₀ ≤ v x) ∨
      (¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) ∨
      (∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
        ¬ Summable (fun n ↦ μ (γ n)) ∧
          ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * μ (γ n)))) :
    ∀ x, 0 ≤ v x :=
  min_principle_nonneg hw hκ hμ hv (fun _ ↦ zero_lt_one) hψ hψ0 hlam
    (fun x ↦ by simpa only [one_mul] using hsuper x) hcase

/-- Nemytskii-operator formulation of `GPME.min_principle_nonneg` for positive vertex weights
$\sigma > 0$ ($(\sigma \Psi + \lambda \Delta) v \ge 0 \implies v \ge 0$). -/
theorem weighted_comparison_principle_nonneg (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam)
    (hsuper : ∀ x, 0 ≤ σ x * nemytskii ψ v x + lam * weightedSchrodinger w κ μ v x)
    (hcase : (∃ x₀, ∀ x, v x₀ ≤ v x) ∨
      (¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) ∨
      (∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
        ¬ Summable (fun n ↦ μ (γ n)) ∧
          ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * μ (γ n)))) :
    ∀ x, 0 ≤ v x :=
  min_principle_nonneg hw hκ hμ hv hσ hψ hψ0 hlam
    (fun x ↦ by simpa only [nemytskii_apply] using hsuper x) hcase

/-- Every real-valued function on a finite vertex set lies in the formal domain of any graph
weight. -/
theorem inFormalDomain_of_finite [Finite X] (w : X → X → ℝ) (u : X → ℝ) :
    InFormalDomain w u :=
  (inFormalDomain_iff w u).mpr fun _ ↦ Summable.of_finite

/-- Finite-graph specialization of `GPME.min_principle_nonneg`: on any finite graph,
$(\sigma \Psi + \lambda \Delta) v \ge 0$ with $\psi(0) \le 0$ implies $v \ge 0$. -/
theorem min_principle_nonneg_finite [Finite X] (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hσ : ∀ x, 0 < σ x)
    (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam)
    (hsuper : ∀ x, 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x) :
    ∀ x, 0 ≤ v x :=
  min_principle_nonneg_of_no_infinitePath hw hκ hμ (inFormalDomain_of_finite w v)
    hσ hψ hψ0 hlam hsuper fun ⟨γ, hγ⟩ ↦ not_injective_infinite_finite γ hγ.injective

private lemma strictMono_neg_comp_neg {f : ℝ → ℝ} (hf : StrictMono f) :
    StrictMono (fun t ↦ -f (-t)) := fun _ _ hab ↦
  neg_lt_neg (hf (neg_lt_neg hab))

private lemma neg_super_of_sub {x : X}
    (hsub : σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤ 0) :
    0 ≤ σ x * (-ψ (-(-v) x)) + lam * weightedSchrodinger w κ μ (-v) x := by
  rw [weightedSchrodinger_neg, Pi.neg_apply, neg_neg]
  linarith

/-- **Weighted nonlinear maximum principle, Case 1**: if $(\sigma \Psi + \lambda \Delta) v \le 0$
with $\sigma > 0$, $\psi$ strictly monotone, $\psi(0) \ge 0$, $\lambda > 0$, $\kappa \ge 0$,
$\mu > 0$, $v \in \mathrm{dom}(\Delta)$, and $v$ attains its global maximum, then $v \le 0$. -/
theorem min_principle_nonpos_of_attainsMax (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : 0 ≤ ψ 0) (hlam : 0 < lam)
    (hsub : ∀ x, σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤ 0)
    (hmax : ∃ x₀, ∀ x, v x ≤ v x₀) :
    ∀ x, v x ≤ 0 := by
  have h := min_principle_nonneg_of_attainsMin hw hκ hμ (inFormalDomain_neg hv) hσ
    (strictMono_neg_comp_neg hψ) (by simpa only [neg_zero, neg_nonpos] using hψ0) hlam
    (fun x ↦ neg_super_of_sub (hsub x))
    (let ⟨x₀, hx₀⟩ := hmax; ⟨x₀, fun x ↦ neg_le_neg (hx₀ x)⟩)
  exact fun x ↦ neg_nonneg.mp (h x)

/-- **Weighted nonlinear maximum principle, Case 2**: if $(\sigma \Psi + \lambda \Delta) v \le 0$
with $\sigma > 0$, $\psi$ strictly monotone, $\psi(0) \ge 0$, $\lambda > 0$, $\kappa \ge 0$,
$\mu > 0$, $v \in \mathrm{dom}(\Delta)$, and the support graph contains no infinite injective ray,
then $v \le 0$. -/
theorem min_principle_nonpos_of_no_infinitePath (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : 0 ≤ ψ 0) (hlam : 0 < lam)
    (hsub : ∀ x, σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤ 0)
    (hno : ¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) :
    ∀ x, v x ≤ 0 := by
  have h := min_principle_nonneg_of_no_infinitePath hw hκ hμ (inFormalDomain_neg hv) hσ
    (strictMono_neg_comp_neg hψ) (by simpa only [neg_zero, neg_nonpos] using hψ0) hlam
    (fun x ↦ neg_super_of_sub (hsub x)) hno
  exact fun x ↦ neg_nonneg.mp (h x)

/-- **Weighted nonlinear maximum principle, Case 3**: if $(\sigma \Psi + \lambda \Delta) v \le 0$
with $\sigma > 0$, $\psi$ strictly monotone, $\psi(0) \ge 0$, $\lambda > 0$, $\kappa \ge 0$,
$\mu > 0$, $v \in \mathrm{dom}(\Delta)$, and along every injective ray $\gamma$ we have
$\sum_n \mu(\gamma(n)) = \infty$ and $\sum_n |v(\gamma(n))|^p \mu(\gamma(n)) < \infty$ for some
$p > 0$, then $v \le 0$. -/
theorem min_principle_nonpos_of_infinitePath_summable (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : 0 ≤ ψ 0) (hlam : 0 < lam)
    (hsub : ∀ x, σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤ 0)
    (hray : ∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
      ¬ Summable (fun n ↦ μ (γ n)) ∧
        ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * μ (γ n))) :
    ∀ x, v x ≤ 0 := by
  have h := min_principle_nonneg_of_infinitePath_summable hw hκ hμ (inFormalDomain_neg hv) hσ
    (strictMono_neg_comp_neg hψ) (by simpa only [neg_zero, neg_nonpos] using hψ0) hlam
    (fun x ↦ neg_super_of_sub (hsub x)) fun γ hγ ↦ by
      obtain ⟨hns, p, hp, hs⟩ := hray γ hγ
      exact ⟨hns, p, hp, hs.congr fun n ↦ by simp only [Pi.neg_apply, abs_neg]⟩
  exact fun x ↦ neg_nonneg.mp (h x)

/-- **Unified weighted nonlinear maximum principle**: if $(\sigma \Psi + \lambda \Delta) v \le 0$
with $\psi(0) \ge 0$ under any of Cases 1, 2, or 3, then $v \le 0$. -/
theorem min_principle_nonpos (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : 0 ≤ ψ 0) (hlam : 0 < lam)
    (hsub : ∀ x, σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤ 0)
    (hcase : (∃ x₀, ∀ x, v x ≤ v x₀) ∨
      (¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) ∨
      (∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
        ¬ Summable (fun n ↦ μ (γ n)) ∧
          ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * μ (γ n)))) :
    ∀ x, v x ≤ 0 := by
  rcases hcase with hmax | hno | hray
  · exact min_principle_nonpos_of_attainsMax hw hκ hμ hv hσ hψ hψ0 hlam hsub hmax
  · exact min_principle_nonpos_of_no_infinitePath hw hκ hμ hv hσ hψ hψ0 hlam hsub hno
  · exact min_principle_nonpos_of_infinitePath_summable hw hκ hμ hv hσ hψ hψ0 hlam hsub hray

/-- Specialization of `GPME.min_principle_nonpos` to $\sigma \equiv 1$
($(\Psi + \lambda \Delta) v \le 0 \implies v \le 0$). -/
theorem comparison_principle_nonpos (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hψ : StrictMono ψ) (hψ0 : 0 ≤ ψ 0) (hlam : 0 < lam)
    (hsub : ∀ x, ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤ 0)
    (hcase : (∃ x₀, ∀ x, v x ≤ v x₀) ∨
      (¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) ∨
      (∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
        ¬ Summable (fun n ↦ μ (γ n)) ∧
          ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * μ (γ n)))) :
    ∀ x, v x ≤ 0 :=
  min_principle_nonpos hw hκ hμ hv (fun _ ↦ zero_lt_one) hψ hψ0 hlam
    (fun x ↦ by simpa only [one_mul] using hsub x) hcase

/-- Nemytskii-operator formulation of `GPME.min_principle_nonpos` for positive vertex weights
$\sigma > 0$ ($(\sigma \Psi + \lambda \Delta) v \le 0 \implies v \le 0$). -/
theorem weighted_comparison_principle_nonpos (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : 0 ≤ ψ 0) (hlam : 0 < lam)
    (hsub : ∀ x, σ x * nemytskii ψ v x + lam * weightedSchrodinger w κ μ v x ≤ 0)
    (hcase : (∃ x₀, ∀ x, v x ≤ v x₀) ∨
      (¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) ∨
      (∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
        ¬ Summable (fun n ↦ μ (γ n)) ∧
          ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * μ (γ n)))) :
    ∀ x, v x ≤ 0 :=
  min_principle_nonpos hw hκ hμ hv hσ hψ hψ0 hlam
    (fun x ↦ by simpa only [nemytskii_apply] using hsub x) hcase

/-- Finite-graph specialization of `GPME.min_principle_nonpos`: on any finite graph,
$(\sigma \Psi + \lambda \Delta) v \le 0$ with $\psi(0) \ge 0$ implies $v \le 0$. -/
theorem min_principle_nonpos_finite [Finite X] (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hσ : ∀ x, 0 < σ x)
    (hψ : StrictMono ψ) (hψ0 : 0 ≤ ψ 0) (hlam : 0 < lam)
    (hsub : ∀ x, σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤ 0) :
    ∀ x, v x ≤ 0 :=
  min_principle_nonpos_of_no_infinitePath hw hκ hμ (inFormalDomain_of_finite w v)
    hσ hψ hψ0 hlam hsub fun ⟨γ, hγ⟩ ↦ not_injective_infinite_finite γ hγ.injective

/-! ### Strong Minimum Principle and Zero Propagation -/

private lemma eq_zero_of_adj_of_super_zero (hw : IsGraphWeight w)
    (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v) (hσ : ∀ x, 0 ≤ σ x)
    (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam) (hv_nonneg : ∀ x, 0 ≤ v x)
    (hsuper : ∀ x, 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x)
    {y z : X} (hy0 : v y = 0) (hadj : (supportGraph w hw).Adj y z) : v z = 0 := by
  have h0 := hsuper y
  rw [hy0, weightedSchrodinger_eq_add_div, formalLaplacian_def, hy0, mul_zero, add_zero] at h0
  have hneg : (∑' u, w y u * (0 - v u)) = -(∑' u, w y u * v u) := by
    rw [← tsum_neg]
    exact tsum_congr fun _ ↦ by ring
  rw [hneg] at h0
  have hσψ : σ y * ψ 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hσ y) hψ0
  have hsum_nonneg : 0 ≤ ∑' u, w y u * v u :=
    tsum_nonneg fun u ↦ mul_nonneg (hw.nonneg y u) (hv_nonneg u)
  have hlamdiv : lam * (-(∑' u, w y u * v u) / μ y) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos hlam.le ?_
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsum_nonneg) (hμ y).le
  have hsum_zero : ∑' u, w y u * v u = 0 := by
    have hge0 : 0 ≤ lam * (-(∑' u, w y u * v u) / μ y) := by linarith
    have hdiv_ge0 : 0 ≤ -(∑' u, w y u * v u) / μ y :=
      nonneg_of_mul_nonneg_right hge0 hlam
    have hneg_ge0 : 0 ≤ -(∑' u, w y u * v u) :=
      (le_div_iff₀ (hμ y)).mp hdiv_ge0 |>.trans_eq' (by ring)
    linarith
  have hterm_le : w y z * v z ≤ ∑' u, w y u * v u :=
    (summable_edge_mul hw hv y).le_tsum z fun u _ ↦ mul_nonneg (hw.nonneg y u) (hv_nonneg u)
  have hmul_zero : w y z * v z = 0 :=
    le_antisymm (hterm_le.trans_eq hsum_zero) (mul_nonneg (hw.nonneg y z) (hv_nonneg z))
  exact (mul_eq_zero.mp hmul_zero).resolve_left ((supportGraph_adj w hw y z).mp hadj).ne'

/-- **Zero propagation (strong minimum principle)**: on a connected graph, if $v \ge 0$,
$v \in \mathrm{dom}(\Delta)$, $\psi(0) \le 0$, $\sigma \ge 0$, $\lambda > 0$,
$(\sigma \Psi + \lambda \Delta) v \ge 0$, and $v(x_0) = 0$ at some vertex $x_0$, then
$v \equiv 0$. -/
theorem strong_min_zero_of_exists_zero (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 ≤ σ x) (hψ0 : ψ 0 ≤ 0) (hlam : 0 < lam) (hv_nonneg : ∀ x, 0 ≤ v x)
    (hsuper : ∀ x, 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x)
    (hx₀ : ∃ x₀, v x₀ = 0) :
    ∀ x, v x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hx₀
  intro x
  obtain ⟨p⟩ := hconn x₀ x
  have hwalk : ∀ {a b : X}, (supportGraph w hw).Walk a b → v a = 0 → v b = 0 := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | cons hadj _ ih =>
      exact ih (eq_zero_of_adj_of_super_zero hw hμ hv hσ hψ0 hlam hv_nonneg hsuper ha hadj)
  exact hwalk p hx₀

/-- **Zero propagation (strong maximum principle)**: on a connected graph, if $v \le 0$,
$v \in \mathrm{dom}(\Delta)$, $\psi(0) \ge 0$, $\sigma \ge 0$, $\lambda > 0$,
$(\sigma \Psi + \lambda \Delta) v \le 0$, and $v(x_0) = 0$ at some vertex $x_0$, then
$v \equiv 0$. -/
theorem strong_max_zero_of_exists_zero (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) (hμ : ∀ x, 0 < μ x) (hv : InFormalDomain w v)
    (hσ : ∀ x, 0 ≤ σ x) (hψ0 : 0 ≤ ψ 0) (hlam : 0 < lam) (hv_nonpos : ∀ x, v x ≤ 0)
    (hsub : ∀ x, σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤ 0)
    (hx₀ : ∃ x₀, v x₀ = 0) :
    ∀ x, v x = 0 := by
  have h := strong_min_zero_of_exists_zero (ψ := fun t ↦ -ψ (-t)) (v := -v) hw hconn hμ
    (inFormalDomain_neg hv) hσ (by simpa only [neg_zero, neg_nonpos] using hψ0) hlam
    (fun x ↦ neg_nonneg.mpr (hv_nonpos x)) (fun x ↦ neg_super_of_sub (hsub x))
    (let ⟨x₀, hx₀⟩ := hx₀; ⟨x₀, by simp only [Pi.neg_apply, hx₀, neg_zero]⟩)
  exact fun x ↦ neg_eq_zero.mp (h x)

/-- **Strong minimum vanishing**: on a connected graph, if $(\sigma \Psi + \lambda \Delta) v \ge 0$
with $\sigma > 0$, $\psi$ strictly monotone, $\psi(0) \le 0$, $\lambda > 0$, $\kappa \ge 0$,
$\mu > 0$, $v \in \mathrm{dom}(\Delta)$, and $v$ attains a nonpositive global minimum, then
$v \equiv 0$. -/
theorem strong_min_eq_zero_of_min_nonpos (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    (hv : InFormalDomain w v) (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 ≤ 0)
    (hlam : 0 < lam) (hsuper : ∀ x, 0 ≤ σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x)
    (hmin : ∃ x₀, v x₀ ≤ 0 ∧ ∀ x, v x₀ ≤ v x) :
    ∀ x, v x = 0 := by
  obtain ⟨x₀, hx₀_nonpos, hx₀_min⟩ := hmin
  have hv_nonneg : ∀ x, 0 ≤ v x :=
    min_principle_nonneg_of_attainsMin hw hκ hμ hv hσ hψ hψ0 hlam hsuper ⟨x₀, hx₀_min⟩
  have hx₀_zero : v x₀ = 0 := le_antisymm hx₀_nonpos (hv_nonneg x₀)
  exact strong_min_zero_of_exists_zero hw hconn hμ hv (fun x ↦ (hσ x).le) hψ0 hlam
    hv_nonneg hsuper ⟨x₀, hx₀_zero⟩

/-- **Strong maximum vanishing**: on a connected graph, if $(\sigma \Psi + \lambda \Delta) v \le 0$
with $\sigma > 0$, $\psi$ strictly monotone, $\psi(0) \ge 0$, $\lambda > 0$, $\kappa \ge 0$,
$\mu > 0$, $v \in \mathrm{dom}(\Delta)$, and $v$ attains a nonnegative global maximum, then
$v \equiv 0$. -/
theorem strong_max_eq_zero_of_max_nonneg (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    (hv : InFormalDomain w v) (hσ : ∀ x, 0 < σ x) (hψ : StrictMono ψ) (hψ0 : 0 ≤ ψ 0)
    (hlam : 0 < lam) (hsub : ∀ x, σ x * ψ (v x) + lam * weightedSchrodinger w κ μ v x ≤ 0)
    (hmax : ∃ x₀, 0 ≤ v x₀ ∧ ∀ x, v x ≤ v x₀) :
    ∀ x, v x = 0 := by
  have h := strong_min_eq_zero_of_min_nonpos (ψ := fun t ↦ -ψ (-t)) (v := -v) hw hconn hκ hμ
    (inFormalDomain_neg hv) hσ (strictMono_neg_comp_neg hψ)
    (by simpa only [neg_zero, neg_nonpos] using hψ0) hlam (fun x ↦ neg_super_of_sub (hsub x))
    (let ⟨x₀, h0, hm⟩ := hmax; ⟨x₀, neg_nonpos.mpr h0, fun x ↦ neg_le_neg (hm x)⟩)
  exact fun x ↦ neg_eq_zero.mp (h x)

/-! ### Comparison Principles for Two Solutions -/

private lemma comparison_diff_sigma (hw : IsGraphWeight w)
    (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) {v₁ v₂ : X → ℝ}
    (hv₁ : InFormalDomain w v₁) (hv₂ : InFormalDomain w v₂)
    (hle : ∀ x, ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x ≤
      ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x) :
    ∃ σ' : X → ℝ, (∀ x, 0 < σ' x) ∧
      ∀ x, 0 ≤ σ' x * ψ ((v₁ - v₂) x) + lam * weightedSchrodinger w κ μ (v₁ - v₂) x := by
  classical
  let σ' : X → ℝ := fun x ↦
    if v₁ x = v₂ x then 1 else (ψ (v₁ x) - ψ (v₂ x)) / ψ (v₁ x - v₂ x)
  refine ⟨σ', fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [σ']
    split_ifs with heq
    · exact zero_lt_one
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hnum : ψ (v₁ x) - ψ (v₂ x) < 0 := sub_neg.mpr (hψ hlt)
        have hden : ψ (v₁ x - v₂ x) < 0 := hψ0 ▸ hψ (sub_neg.mpr hlt)
        exact div_pos_of_neg_of_neg hnum hden
      · have hnum : 0 < ψ (v₁ x) - ψ (v₂ x) := sub_pos.mpr (hψ hgt)
        have hden : 0 < ψ (v₁ x - v₂ x) := hψ0 ▸ hψ (sub_pos.mpr hgt)
        exact div_pos hnum hden
  · have hmul : σ' x * ψ ((v₁ - v₂) x) = ψ (v₁ x) - ψ (v₂ x) := by
      dsimp only [σ']
      rw [Pi.sub_apply]
      split_ifs with heq
      · rw [heq, sub_self, hψ0, mul_zero, sub_self]
      · have hne : ψ (v₁ x - v₂ x) ≠ 0 := by
          intro h0
          apply heq
          exact sub_eq_zero.mp (hψ.injective (h0.trans hψ0.symm))
        exact div_mul_cancel₀ _ hne
    rw [hmul, weightedSchrodinger_sub hw κ μ hv₁ hv₂ x]
    linarith [hle x]

/-- **Comparison principle, Case 1**: for strictly monotone $\psi$ with $\psi(0) = 0$,
$\lambda > 0$, $\kappa \ge 0$, $\mu > 0$, and $v_1, v_2 \in \mathrm{dom}(\Delta)$, if
$(\Psi + \lambda \Delta) v_2 \le (\Psi + \lambda \Delta) v_1$ and $v_1 - v_2$ attains a
global minimum, then $v_2 \le v_1$. -/
theorem comparison_of_attainsMin (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) (hlam : 0 < lam)
    {v₁ v₂ : X → ℝ} (hv₁ : InFormalDomain w v₁) (hv₂ : InFormalDomain w v₂)
    (hle : ∀ x, ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x ≤
      ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x)
    (hmin : ∃ x₀, ∀ x, v₁ x₀ - v₂ x₀ ≤ v₁ x - v₂ x) :
    ∀ x, v₂ x ≤ v₁ x := by
  obtain ⟨σ', hσ', hsuper⟩ := comparison_diff_sigma hw hψ hψ0 hv₁ hv₂ hle
  have h := min_principle_nonneg_of_attainsMin hw hκ hμ (inFormalDomain_sub hw hv₁ hv₂)
    hσ' hψ hψ0.le hlam hsuper hmin
  exact fun x ↦ sub_nonneg.mp (h x)

/-- **Comparison principle, Case 2**: if the support graph has no infinite injective rays and
$(\Psi + \lambda \Delta) v_2 \le (\Psi + \lambda \Delta) v_1$ for
$v_1, v_2 \in \mathrm{dom}(\Delta)$, then $v_2 \le v_1$. -/
theorem comparison_of_no_infinitePath (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) (hlam : 0 < lam)
    {v₁ v₂ : X → ℝ} (hv₁ : InFormalDomain w v₁) (hv₂ : InFormalDomain w v₂)
    (hle : ∀ x, ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x ≤
      ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x)
    (hno : ¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) :
    ∀ x, v₂ x ≤ v₁ x := by
  obtain ⟨σ', hσ', hsuper⟩ := comparison_diff_sigma hw hψ hψ0 hv₁ hv₂ hle
  have h := min_principle_nonneg_of_no_infinitePath hw hκ hμ (inFormalDomain_sub hw hv₁ hv₂)
    hσ' hψ hψ0.le hlam hsuper hno
  exact fun x ↦ sub_nonneg.mp (h x)

/-- **Comparison principle on finite graphs**: on any finite vertex set $X$,
$(\Psi + \lambda \Delta) v_2 \le (\Psi + \lambda \Delta) v_1$ implies $v_2 \le v_1$. -/
theorem comparison_finite [Finite X] (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) (hlam : 0 < lam)
    {v₁ v₂ : X → ℝ}
    (hle : ∀ x, ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x ≤
      ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x) :
    ∀ x, v₂ x ≤ v₁ x :=
  comparison_of_no_infinitePath hw hκ hμ hψ hψ0 hlam
    (inFormalDomain_of_finite w v₁) (inFormalDomain_of_finite w v₂) hle
    fun ⟨γ, hγ⟩ ↦ not_injective_infinite_finite γ hγ.injective

/-- **Comparison principle, Case 3**: if along every injective ray $\gamma$ we have
$\sum_n \mu(\gamma(n)) = \infty$ and $\sum_n |v_1(\gamma(n)) - v_2(\gamma(n))|^p \mu(\gamma(n))
< \infty$ for some $p > 0$, then $(\Psi + \lambda \Delta) v_2 \le (\Psi + \lambda \Delta) v_1$
implies $v_2 \le v_1$. -/
theorem comparison_of_infinitePath_summable (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) (hlam : 0 < lam)
    {v₁ v₂ : X → ℝ} (hv₁ : InFormalDomain w v₁) (hv₂ : InFormalDomain w v₂)
    (hle : ∀ x, ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x ≤
      ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x)
    (hray : ∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
      ¬ Summable (fun n ↦ μ (γ n)) ∧
        ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v₁ (γ n) - v₂ (γ n)| ^ p * μ (γ n))) :
    ∀ x, v₂ x ≤ v₁ x := by
  obtain ⟨σ', hσ', hsuper⟩ := comparison_diff_sigma hw hψ hψ0 hv₁ hv₂ hle
  have h := min_principle_nonneg_of_infinitePath_summable hw hκ hμ (inFormalDomain_sub hw hv₁ hv₂)
    hσ' hψ hψ0.le hlam hsuper hray
  exact fun x ↦ sub_nonneg.mp (h x)

/-- **Unified nonlinear comparison principle**: under any of Cases 1, 2, or 3 for $v_1 - v_2$,
$(\Psi + \lambda \Delta) v_2 \le (\Psi + \lambda \Delta) v_1$ implies $v_2 \le v_1$. -/
theorem comparison (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) (hlam : 0 < lam)
    {v₁ v₂ : X → ℝ} (hv₁ : InFormalDomain w v₁) (hv₂ : InFormalDomain w v₂)
    (hle : ∀ x, ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x ≤
      ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x)
    (hcase : (∃ x₀, ∀ x, v₁ x₀ - v₂ x₀ ≤ v₁ x - v₂ x) ∨
      (¬ ∃ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ) ∨
      (∀ γ : ℕ → X, (supportGraph w hw).IsInjectiveRay γ →
        ¬ Summable (fun n ↦ μ (γ n)) ∧
          ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v₁ (γ n) - v₂ (γ n)| ^ p * μ (γ n)))) :
    ∀ x, v₂ x ≤ v₁ x := by
  rcases hcase with hmin | hno | hray
  · exact comparison_of_attainsMin hw hκ hμ hψ hψ0 hlam hv₁ hv₂ hle hmin
  · exact comparison_of_no_infinitePath hw hκ hμ hψ hψ0 hlam hv₁ hv₂ hle hno
  · exact comparison_of_infinitePath_summable hw hκ hμ hψ hψ0 hlam hv₁ hv₂ hle hray

/-- **Finite Dirichlet subgraph comparison principle**: on any finite vertex subset $A \subseteq X$,
$(\Psi + \lambda \Delta_{\mathrm{dir}, A}) v_2 \le (\Psi + \lambda \Delta_{\mathrm{dir}, A}) v_1$
implies $v_2 \le v_1$ on $A$. -/
theorem comparison_dirichlet_finite (hw : IsGraphWeight w)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {A : Set X} (hA : A.Finite)
    (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) (hlam : 0 < lam) {v₁ v₂ : A → ℝ}
    (hle : ∀ x : A, ψ (v₂ x) + lam * dirichletSchrodinger w κ μ A v₂ x ≤
      ψ (v₁ x) + lam * dirichletSchrodinger w κ μ A v₁ x) :
    ∀ x : A, v₂ x ≤ v₁ x := by
  have hfin : Finite A := hA.to_subtype
  simp only [dirichletSchrodinger_def] at hle
  exact comparison_finite (isGraphWeight_restrict hw A) (dirichletKilling_nonneg hw hκ A)
    (fun x : A ↦ hμ x.1) hψ hψ0 hlam hle

/-- **Strong comparison principle (attained minimum)**: on a connected graph, if
$(\Psi + \lambda \Delta) v_2 \le (\Psi + \lambda \Delta) v_1$ and $v_1 - v_2$ attains a
nonpositive global minimum, then $v_1 = v_2$ and $(\Psi + \lambda \Delta) v_1 =
(\Psi + \lambda \Delta) v_2$. -/
theorem strong_comparison_eq_of_min_nonpos (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) (hlam : 0 < lam)
    {v₁ v₂ : X → ℝ} (hv₁ : InFormalDomain w v₁) (hv₂ : InFormalDomain w v₂)
    (hle : ∀ x, ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x ≤
      ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x)
    (hmin : ∃ x₀, v₁ x₀ ≤ v₂ x₀ ∧ ∀ x, v₁ x₀ - v₂ x₀ ≤ v₁ x - v₂ x) :
    v₁ = v₂ ∧ ∀ x, ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x =
      ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x := by
  obtain ⟨σ', hσ', hsuper⟩ := comparison_diff_sigma hw hψ hψ0 hv₁ hv₂ hle
  have hdiff : ∀ x, (v₁ - v₂) x = 0 :=
    strong_min_eq_zero_of_min_nonpos hw hconn hκ hμ (inFormalDomain_sub hw hv₁ hv₂)
      hσ' hψ hψ0.le hlam hsuper
      (let ⟨x₀, hx₀_le, hx₀_min⟩ := hmin; ⟨x₀, sub_nonpos.mpr hx₀_le, hx₀_min⟩)
  have heq : v₁ = v₂ := funext fun x ↦ sub_eq_zero.mp (hdiff x)
  exact ⟨heq, fun x ↦ by rw [heq]⟩

/-- **Strong comparison principle (ordered solutions touching at a point)**: on a connected graph,
if $(\Psi + \lambda \Delta) v_2 \le (\Psi + \lambda \Delta) v_1$, $v_2 \le v_1$, and
$v_1(x_0) \le v_2(x_0)$ at some $x_0$, then $v_1 = v_2$ and
$(\Psi + \lambda \Delta) v_1 = (\Psi + \lambda \Delta) v_2$. -/
theorem strong_comparison_eq_of_le_of_exists_le (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    (hψ : StrictMono ψ) (hψ0 : ψ 0 = 0) (hlam : 0 < lam)
    {v₁ v₂ : X → ℝ} (hv₁ : InFormalDomain w v₁) (hv₂ : InFormalDomain w v₂)
    (hle : ∀ x, ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x ≤
      ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x)
    (hge : ∀ x, v₂ x ≤ v₁ x) (hx₀ : ∃ x₀, v₁ x₀ ≤ v₂ x₀) :
    v₁ = v₂ ∧ ∀ x, ψ (v₁ x) + lam * weightedSchrodinger w κ μ v₁ x =
      ψ (v₂ x) + lam * weightedSchrodinger w κ μ v₂ x := by
  obtain ⟨x₀, hx₀⟩ := hx₀
  exact strong_comparison_eq_of_min_nonpos hw hconn hκ hμ hψ hψ0 hlam hv₁ hv₂ hle
    ⟨x₀, hx₀, fun x ↦ by linarith [hge x]⟩

end MinimumPrinciple

/-! ### Graph-Metric Spheres, Forward Neighbors, and Exhaustion Bridges -/

section SpheresAndForwardNeighbors

variable {X : Type*}

/-- The graph-metric sphere $S_r(x_0) = \{x \in X \mid d(x_0, x) = r \text{ and } x_0 \sim^* x\}$
around $x_0$ of radius $r \in \mathbb{N}$ in the support graph of $w$. -/
def sphere (w : X → X → ℝ) (hw : IsGraphWeight w) (x₀ : X) (r : ℕ) : Set X :=
  {x | (supportGraph w hw).Reachable x₀ x ∧ (supportGraph w hw).dist x₀ x = r}

lemma sphere_def (w : X → X → ℝ) (hw : IsGraphWeight w) (x₀ : X) (r : ℕ) :
    sphere w hw x₀ r =
      {x | (supportGraph w hw).Reachable x₀ x ∧ (supportGraph w hw).dist x₀ x = r} := rfl

@[simp, grind =]
lemma mem_sphere_iff (w : X → X → ℝ) (hw : IsGraphWeight w) (x₀ x : X) (r : ℕ) :
    x ∈ sphere w hw x₀ r ↔
      (supportGraph w hw).Reachable x₀ x ∧ (supportGraph w hw).dist x₀ x = r := Iff.rfl

@[simp]
lemma sphere_zero (w : X → X → ℝ) (hw : IsGraphWeight w) (x₀ : X) :
    sphere w hw x₀ 0 = {x₀} := by
  ext x
  simp only [mem_sphere_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr, hd⟩
    exact (hr.dist_eq_zero_iff.mp hd).symm
  · rintro rfl
    exact ⟨SimpleGraph.Reachable.rfl, SimpleGraph.dist_self⟩

/-- The forward neighbor set
$N_+(x) = \{y \in X \mid x \sim y,\, x_0 \sim^* y,\, d(x_0, y) = d(x_0, x) + 1\}$ relative to
a base vertex $x_0 \in X$. -/
def forwardNeighbors (w : X → X → ℝ) (hw : IsGraphWeight w) (x₀ x : X) : Set X :=
  {y | (supportGraph w hw).Adj x y ∧ (supportGraph w hw).Reachable x₀ y ∧
    (supportGraph w hw).dist x₀ y = (supportGraph w hw).dist x₀ x + 1}

lemma forwardNeighbors_def (w : X → X → ℝ) (hw : IsGraphWeight w) (x₀ x : X) :
    forwardNeighbors w hw x₀ x =
      {y | (supportGraph w hw).Adj x y ∧ (supportGraph w hw).Reachable x₀ y ∧
        (supportGraph w hw).dist x₀ y = (supportGraph w hw).dist x₀ x + 1} := rfl

@[simp, grind =]
lemma mem_forwardNeighbors_iff (w : X → X → ℝ) (hw : IsGraphWeight w) (x₀ x y : X) :
    y ∈ forwardNeighbors w hw x₀ x ↔
      (supportGraph w hw).Adj x y ∧ (supportGraph w hw).Reachable x₀ y ∧
        (supportGraph w hw).dist x₀ y = (supportGraph w hw).dist x₀ x + 1 := Iff.rfl

lemma mem_sphere_succ_of_mem_forwardNeighbors {w : X → X → ℝ} {hw : IsGraphWeight w}
    {x₀ x y : X} {r : ℕ} (hx : x ∈ sphere w hw x₀ r)
    (hy : y ∈ forwardNeighbors w hw x₀ x) : y ∈ sphere w hw x₀ (r + 1) := by
  rw [mem_sphere_iff] at hx ⊢
  rw [mem_forwardNeighbors_iff] at hy
  exact ⟨hy.2.1, hy.2.2.trans (congrArg (· + 1) hx.2)⟩

lemma mem_forwardNeighbors_of_mem_sphere_adj {w : X → X → ℝ} {hw : IsGraphWeight w}
    {x₀ x y : X} {r : ℕ} (hx : x ∈ sphere w hw x₀ r) (hy : y ∈ sphere w hw x₀ (r + 1))
    (hadj : (supportGraph w hw).Adj x y) : y ∈ forwardNeighbors w hw x₀ x := by
  rw [mem_sphere_iff] at hx hy
  rw [mem_forwardNeighbors_iff]
  exact ⟨hadj, hy.1, hy.2.trans (congrArg (· + 1) hx.2.symm)⟩

private lemma dist_getVert_eq_of_length_eq_dist {w : X → X → ℝ} {hw : IsGraphWeight w}
    {x₀ z : X} {p : (supportGraph w hw).Walk x₀ z}
    (hp : p.length = (supportGraph w hw).dist x₀ z) {k : ℕ} (hk : k ≤ p.length) :
    (supportGraph w hw).dist x₀ (p.getVert k) = k := by
  have hr1 : (supportGraph w hw).Reachable x₀ (p.getVert k) := (p.take k).reachable
  have h1 : (supportGraph w hw).dist x₀ (p.getVert k) ≤ k :=
    (SimpleGraph.dist_le (p.take k)).trans (by simp [hk])
  have h2 : (supportGraph w hw).dist (p.getVert k) z ≤ p.length - k :=
    (SimpleGraph.dist_le (p.drop k)).trans (by simp)
  have htri : (supportGraph w hw).dist x₀ z ≤
      (supportGraph w hw).dist x₀ (p.getVert k) + (supportGraph w hw).dist (p.getVert k) z :=
    hr1.dist_triangle_left z
  omega

/-- On any infinite connected weighted graph, the base vertex $x_0$ has at least one forward
neighbor. -/
theorem exists_mem_forwardNeighbors_of_connected_infinite [Infinite X]
    {w : X → X → ℝ} (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected) (x₀ : X) :
    ∃ y, y ∈ forwardNeighbors w hw x₀ x₀ := by
  obtain ⟨z, hz⟩ := exists_ne x₀
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ z
  have hpos : 0 < p.length := hp.symm ▸ hconn.pos_dist_of_ne hz.symm
  refine ⟨p.getVert 1, ?_⟩
  rw [mem_forwardNeighbors_iff]
  refine ⟨?_, hconn x₀ _, ?_⟩
  · simpa only [Walk.getVert_zero] using p.adj_getVert_succ hpos
  · rw [dist_getVert_eq_of_length_eq_dist hp hpos, SimpleGraph.dist_self]

/-- On any infinite connected weighted graph, every finite subset $A$ containing $x_0$ contains a
vertex with a forward neighbor outside $A$. -/
theorem exists_forwardNeighbor_outside_of_finite [Infinite X]
    {w : X → X → ℝ} (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected)
    (x₀ : X) {A : Set X} (hA : A.Finite) (hx₀ : x₀ ∈ A) :
    ∃ x ∈ A, ∃ y ∉ A, y ∈ forwardNeighbors w hw x₀ x := by
  classical
  obtain ⟨z, hz⟩ := (Set.infinite_univ.sdiff hA).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, true_and] at hz
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ z
  have hex : ∃ k, p.getVert k ∉ A := ⟨p.length, by simpa only [Walk.getVert_length] using hz⟩
  let k := Nat.find hex
  have hk_not : p.getVert k ∉ A := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    apply hk_not
    simpa only [h0, Walk.getVert_zero] using hx₀
  let m := k - 1
  have hm_eq : m + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
  have hm_not : p.getVert (m + 1) ∉ A := by rw [hm_eq]; exact hk_not
  have hm_in : p.getVert m ∈ A := by
    by_contra hnot
    exact Nat.find_min hex (show m < k by omega) hnot
  have hm_lt : m < p.length := by
    by_contra hm_ge
    push Not at hm_ge
    exact hz ((p.getVert_of_length_le hm_ge) ▸ hm_in)
  refine ⟨p.getVert m, hm_in, p.getVert (m + 1), hm_not, ?_⟩
  rw [mem_forwardNeighbors_iff]
  refine ⟨p.adj_getVert_succ hm_lt, hconn x₀ _, ?_⟩
  rw [dist_getVert_eq_of_length_eq_dist hp (Nat.succ_le_of_lt hm_lt),
    dist_getVert_eq_of_length_eq_dist hp hm_lt.le]

/-- Geodesic path via forward neighbors: any vertex $x$ reachable from $x_0$ at distance $r$ is
connected to $x_0$ by a sequence $y_0 = x_0, y_1, \ldots, y_r = x$ with $y_k \in S_k(x_0)$ and
$y_{k+1} \in N_+(y_k)$. -/
theorem exists_geodesic_forwardNeighbors {w : X → X → ℝ} (hw : IsGraphWeight w)
    {x₀ x : X} (hr : (supportGraph w hw).Reachable x₀ x) :
    ∃ γ : ℕ → X,
      γ 0 = x₀ ∧
      γ ((supportGraph w hw).dist x₀ x) = x ∧
      (∀ k ≤ (supportGraph w hw).dist x₀ x, γ k ∈ sphere w hw x₀ k) ∧
      (∀ k < (supportGraph w hw).dist x₀ x, γ (k + 1) ∈ forwardNeighbors w hw x₀ (γ k)) := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  refine ⟨p.getVert, p.getVert_zero, hp ▸ p.getVert_length, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [mem_sphere_iff]
    exact ⟨(p.take k).reachable, dist_getVert_eq_of_length_eq_dist hp (hp ▸ hk)⟩
  · rw [mem_forwardNeighbors_iff]
    have hk' : k < p.length := hp ▸ hk
    refine ⟨p.adj_getVert_succ hk', (p.take (k + 1)).reachable, ?_⟩
    rw [dist_getVert_eq_of_length_eq_dist hp (Nat.succ_le_of_lt hk'),
      dist_getVert_eq_of_length_eq_dist hp hk'.le]

/-- Under local finiteness of the support graph, every graph-metric sphere $S_r(x_0)$ is finite. -/
theorem sphere_finite_of_locallyFinite {w : X → X → ℝ} (hw : IsGraphWeight w)
    (hloc : (supportGraph w hw).LocallyFinite) (x₀ : X) :
    ∀ r : ℕ, (sphere w hw x₀ r).Finite
  | 0 => by rw [sphere_zero]; exact Set.finite_singleton x₀
  | r + 1 => by
    have ih := sphere_finite_of_locallyFinite hw hloc x₀ r
    have hsub : sphere w hw x₀ (r + 1) ⊆
        ⋃ x ∈ sphere w hw x₀ r, (supportGraph w hw).neighborSet x := by
      intro y hy
      rw [mem_sphere_iff] at hy
      obtain ⟨p, hp⟩ := hy.1.exists_walk_length_eq_dist
      have hlen : p.length = r + 1 := hp.trans hy.2
      have hx_mem : p.getVert r ∈ sphere w hw x₀ r := by
        rw [mem_sphere_iff]
        exact ⟨(p.take r).reachable, dist_getVert_eq_of_length_eq_dist hp (by omega)⟩
      have hadj : (supportGraph w hw).Adj (p.getVert r) y := by
        have h1 := p.adj_getVert_succ (i := r) (by omega)
        simpa only [← hlen, Walk.getVert_length] using h1
      exact Set.mem_biUnion hx_mem hadj
    exact (ih.biUnion fun x _ ↦
      have hft : Fintype ((supportGraph w hw).neighborSet x) := hloc x
      Set.toFinite _).subset hsub

/-- Decomposition of closed metric balls into unions of spheres. -/
theorem closedBall_eq_biUnion_sphere {w : X → X → ℝ} (hw : IsGraphWeight w) (x₀ : X) (n : ℕ) :
    {x | (supportGraph w hw).Reachable x₀ x ∧ (supportGraph w hw).dist x₀ x ≤ n} =
      ⋃ r ≤ n, sphere w hw x₀ r := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_sphere_iff, exists_prop]
  constructor
  · rintro ⟨hr, hd⟩
    exact ⟨(supportGraph w hw).dist x₀ x, hd, hr, rfl⟩
  · rintro ⟨r, hrn, hr, rfl⟩
    exact ⟨hr, hrn⟩

/-- On a connected graph, a vertex $x \in S_n(x_0)$ belongs to the vertex interior of the closed
ball $B_n(x_0)$ if and only if it has no forward neighbors. -/
theorem mem_vertexInterior_ball_iff_forwardNeighbors_empty {w : X → X → ℝ}
    (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected) {x₀ x : X} {n : ℕ}
    (hx : x ∈ sphere w hw x₀ n) :
    x ∈ vertexInterior w {z | (supportGraph w hw).dist x₀ z ≤ n} ↔
      forwardNeighbors w hw x₀ x = ∅ := by
  rw [mem_sphere_iff] at hx
  rw [mem_vertexInterior_iff]
  constructor
  · rintro ⟨_, hzero⟩
    ext y
    simp only [mem_forwardNeighbors_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hadj _ hdist
    have hy_not : y ∉ {z | (supportGraph w hw).dist x₀ z ≤ n} := by
      simp only [Set.mem_ofPred_eq, not_le]
      omega
    exact ((supportGraph_adj w hw x y).mp hadj).ne' (hzero y hy_not)
  · intro hempty
    refine ⟨hx.2.le, fun y hy_not ↦ ?_⟩
    by_contra hne
    have hadj : (supportGraph w hw).Adj x y :=
      (supportGraph_adj w hw x y).mpr (lt_of_le_of_ne (hw.nonneg x y) (Ne.symm hne))
    have htri : (supportGraph w hw).dist x₀ y ≤
        (supportGraph w hw).dist x₀ x + (supportGraph w hw).dist x y := hconn.dist_triangle
    have hd1 : (supportGraph w hw).dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    simp only [Set.mem_ofPred_eq, not_le] at hy_not
    have hdist : (supportGraph w hw).dist x₀ y = (supportGraph w hw).dist x₀ x + 1 := by omega
    have hmem : y ∈ forwardNeighbors w hw x₀ x := by
      rw [mem_forwardNeighbors_iff]
      exact ⟨hadj, hconn x₀ y, hdist⟩
    rw [hempty] at hmem
    exact hmem

/-- **Bridge to Lemma A.4 (`lem:chain1`)**: on any countable infinite connected weighted graph,
every connected finite exhaustion from `GPME.exists_connected_finite_exhaustion` admits a
forward-neighbor boundary witness out of each stage containing the base vertex $x_0$. -/
theorem exists_connected_finite_exhaustion_with_forwardNeighbors [Countable X] [Infinite X]
    {w : X → X → ℝ} (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected) (x₀ : X) :
    ∃ Xseq : ℕ → Set X,
      IsFiniteExhaustion Xseq ∧
      (∀ n, Xseq n ⊂ Xseq (n + 1)) ∧
      (∀ n, ((supportGraph w hw).induce (Xseq n)).Connected) ∧
      HasBoundaryProgress w Xseq ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ Xseq n, ∃ y ∉ Xseq n, y ∈ forwardNeighbors w hw x₀ x := by
  obtain ⟨Xseq, ⟨hfin_x, hmono_x, hunion_x⟩, hssub, hconn_n, hbnd⟩ :=
    exists_connected_finite_exhaustion hw hconn
  have hx₀_mem : ∃ N, x₀ ∈ Xseq N := by
    have hmem : x₀ ∈ ⋃ n, Xseq n := hunion_x.symm ▸ Set.mem_univ x₀
    exact Set.mem_iUnion.mp hmem
  obtain ⟨N, hN⟩ := hx₀_mem
  refine ⟨Xseq, ⟨hfin_x, hmono_x, hunion_x⟩, hssub, hconn_n, hbnd, N, fun n hn ↦ ?_⟩
  exact exists_forwardNeighbor_outside_of_finite hw hconn x₀ (hfin_x n) (hmono_x hn hN)

/-- **Bridge to Lemma A.5 (`lem:chain2`)**: on any infinite locally finite connected weighted graph,
the closed-ball exhaustion $X_n = \bigcup_{r \le n} S_r(x_0)$ satisfies all properties of
`GPME.exists_locallyFinite_ball_exhaustion`, decomposes as $X_{n+1} \setminus X_n = S_{n+1}(x_0)$,
and exhibits forward-neighbor boundary progress from $S_n(x_0)$ into $S_{n+1}(x_0)$ at every step.
-/
theorem exists_locallyFinite_sphere_exhaustion [Infinite X]
    {w : X → X → ℝ} (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected)
    (hloc : (supportGraph w hw).LocallyFinite) (x₀ : X) :
    let Xseq : ℕ → Set X := fun n ↦ ⋃ r ≤ n, sphere w hw x₀ r
    Xseq 0 = {x₀} ∧
      IsFiniteExhaustion Xseq ∧
      (∀ n, Xseq n ⊂ Xseq (n + 1)) ∧
      (∀ n, vertexInterior w (Xseq n) ⊂ vertexInterior w (Xseq (n + 1))) ∧
      (⋃ n, vertexInterior w (Xseq n)) = Set.univ ∧
      (∀ n, ((supportGraph w hw).induce (Xseq n)).Connected) ∧
      HasBoundaryProgress w Xseq ∧
      (∀ n, Xseq (n + 1) \ Xseq n = sphere w hw x₀ (n + 1)) ∧
      (∀ n, ∃ x ∈ sphere w hw x₀ n, ∃ y ∈ sphere w hw x₀ (n + 1),
        y ∈ forwardNeighbors w hw x₀ x) := by
  let Xseq : ℕ → Set X := fun n ↦ ⋃ r ≤ n, sphere w hw x₀ r
  have hXseq_eq : ∀ n, Xseq n = {x | (supportGraph w hw).dist x₀ x ≤ n} := fun n ↦ by
    have h := closedBall_eq_biUnion_sphere hw x₀ n
    have hcov :
        {x | (supportGraph w hw).Reachable x₀ x ∧ (supportGraph w hw).dist x₀ x ≤ n} =
          {x | (supportGraph w hw).dist x₀ x ≤ n} := by
      ext x
      simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      exact hconn x₀ x
    rw [← hcov, h]
  have hX0 : Xseq 0 = {x₀} := by
    simp only [Xseq, Nat.le_zero, Set.iUnion_iUnion_eq_left, sphere_zero]
  have hfin : ∀ n, (Xseq n).Finite := fun n ↦
    (Set.finite_le_nat n).biUnion fun r _ ↦ sphere_finite_of_locallyFinite hw hloc x₀ r
  have hmono : Monotone Xseq := fun m n hmn x hx ↦ by
    rw [hXseq_eq m, Set.mem_ofPred_eq] at hx
    rw [hXseq_eq n, Set.mem_ofPred_eq]
    exact hx.trans hmn
  have hunion : (⋃ n, Xseq n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(supportGraph w hw).dist x₀ x, by rw [hXseq_eq, Set.mem_ofPred_eq]⟩
  have hsdiff : ∀ n, Xseq (n + 1) \ Xseq n = sphere w hw x₀ (n + 1) := fun n ↦ by
    ext x
    simp only [Set.mem_sdiff, hXseq_eq, Set.mem_ofPred_eq, not_le, mem_sphere_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hconn x₀ x, by omega⟩
    · rintro ⟨_, h1⟩
      omega
  have hfnb : ∀ n, ∃ x ∈ sphere w hw x₀ n, ∃ y ∈ sphere w hw x₀ (n + 1),
      y ∈ forwardNeighbors w hw x₀ x := fun n ↦ by
    obtain ⟨z, hz⟩ := (Set.infinite_univ.sdiff (hfin n)).nonempty
    simp only [Set.mem_sdiff, Set.mem_univ, true_and] at hz
    rw [hXseq_eq n, Set.mem_ofPred_eq, not_le] at hz
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ z
    have hn1 : n + 1 ≤ p.length := hp.symm ▸ hz
    have hx_mem : p.getVert n ∈ sphere w hw x₀ n := by
      rw [mem_sphere_iff]
      exact ⟨(p.take n).reachable, dist_getVert_eq_of_length_eq_dist hp (by omega)⟩
    have hy_mem : p.getVert (n + 1) ∈ sphere w hw x₀ (n + 1) := by
      rw [mem_sphere_iff]
      exact ⟨(p.take (n + 1)).reachable, dist_getVert_eq_of_length_eq_dist hp hn1⟩
    have hadj : (supportGraph w hw).Adj (p.getVert n) (p.getVert (n + 1)) :=
      p.adj_getVert_succ (by omega)
    exact ⟨p.getVert n, hx_mem, p.getVert (n + 1), hy_mem,
      mem_forwardNeighbors_of_mem_sphere_adj hx_mem hy_mem hadj⟩
  have hbnd : HasBoundaryProgress w Xseq := fun n ↦ by
    obtain ⟨x, hx, y, hy, hy_fn⟩ := hfnb n
    have hx_in : x ∈ Xseq n := Set.mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩
    have hy_diff : y ∈ Xseq (n + 1) \ Xseq n := by rw [hsdiff n]; exact hy
    exact ⟨x, hx_in, y, hy_diff, (mem_forwardNeighbors_iff w hw x₀ x y).mp hy_fn |>.1⟩
  have hssub : ∀ n, Xseq n ⊂ Xseq (n + 1) := fun n ↦ by
    obtain ⟨_, _, y, hy_diff, _⟩ := hbnd n
    exact Set.ssubset_iff_subset_ne.mpr ⟨hmono (Nat.le_succ n), fun h ↦ hy_diff.2 (h ▸ hy_diff.1)⟩
  have hsub_int : ∀ n, Xseq n ⊆ vertexInterior w (Xseq (n + 1)) := fun n x hx ↦ by
    rw [mem_vertexInterior_iff]
    refine ⟨hmono (Nat.le_succ n) hx, fun y hy_not ↦ ?_⟩
    by_contra hne
    have hadj : (supportGraph w hw).Adj x y := (supportGraph_adj w hw x y).mpr
      (lt_of_le_of_ne (hw.nonneg x y) (Ne.symm hne))
    have htri : (supportGraph w hw).dist x₀ y ≤
        (supportGraph w hw).dist x₀ x + (supportGraph w hw).dist x y := hconn.dist_triangle
    have hd1 : (supportGraph w hw).dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    rw [hXseq_eq n, Set.mem_ofPred_eq] at hx
    rw [hXseq_eq (n + 1), Set.mem_ofPred_eq] at hy_not
    omega
  have hint_ssub : ∀ n, vertexInterior w (Xseq n) ⊂ vertexInterior w (Xseq (n + 1)) := fun n ↦ by
    have hle : vertexInterior w (Xseq n) ⊆ vertexInterior w (Xseq (n + 1)) :=
      vertexInterior_mono w (hmono (Nat.le_succ n))
    obtain ⟨x, hx, _, hy_diff, hadj⟩ := hbnd n
    have hx_not_int : x ∉ vertexInterior w (Xseq n) := fun hint ↦
      hadj.ne' ((mem_vertexInterior_iff).mp hint |>.2 _ hy_diff.2)
    exact Set.ssubset_iff_subset_ne.mpr ⟨hle, fun heq ↦ hx_not_int (heq ▸ hsub_int n hx)⟩
  have hunion_int : (⋃ n, vertexInterior w (Xseq n)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(supportGraph w hw).dist x₀ x + 1,
      hsub_int ((supportGraph w hw).dist x₀ x) (by rw [hXseq_eq, Set.mem_ofPred_eq])⟩
  have hconn_n : ∀ n, ((supportGraph w hw).induce (Xseq n)).Connected := fun n ↦ by
    have hx₀_n : x₀ ∈ Xseq n := by rw [hXseq_eq, Set.mem_ofPred_eq]; simp
    refine ((supportGraph w hw).induce (Xseq n)).connected_iff_exists_forall_reachable.mpr
      ⟨⟨x₀, hx₀_n⟩, ?_⟩
    rintro ⟨z, hz⟩
    rw [hXseq_eq n, Set.mem_ofPred_eq] at hz
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ z
    have hlen : p.length ≤ n := hp.le.trans hz
    have hmem_supp : ∀ y ∈ p.support, y ∈ Xseq n := fun y hy ↦ by
      rw [hXseq_eq n, Set.mem_ofPred_eq]
      obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.mp hy
      have hq_len : q.length ≤ p.length := by
        have := congrArg Walk.length hqr
        rw [Walk.length_append] at this
        omega
      exact (SimpleGraph.dist_le q).trans (hq_len.trans hlen)
    exact ⟨p.induce (Xseq n) hmem_supp⟩
  exact ⟨hX0, ⟨hfin, hmono, hunion⟩, hssub, hint_ssub, hunion_int, hconn_n, hbnd, hsdiff, hfnb⟩

end SpheresAndForwardNeighbors

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: the comparison principle `GPME.comparison_finite` applies on the
complete graph on `Fin 2`, certifying `v₂ ≤ v₁` whenever `(Ψ + λ Δ) v₂ ≤ (Ψ + λ Δ) v₁`. -/
theorem comparison_finite_witness_fin2 :
    ∃ (v₁ v₂ : Fin 2 → ℝ),
      (∀ i : Fin 2, v₂ i + weightedSchrodinger (simpleGraphWeight (completeGraph (Fin 2)))
          (fun _ ↦ 0) (fun _ ↦ 1) v₂ i ≤
        v₁ i + weightedSchrodinger (simpleGraphWeight (completeGraph (Fin 2)))
          (fun _ ↦ 0) (fun _ ↦ 1) v₁ i) ∧
      (∀ i : Fin 2, v₂ i ≤ v₁ i) ∧ v₂ 0 < v₁ 0 := by
  let w := simpleGraphWeight (completeGraph (Fin 2))
  let v₁ : Fin 2 → ℝ := ![2, 2]
  let v₂ : Fin 2 → ℝ := ![0, 1]
  have hle : ∀ i : Fin 2,
      v₂ i + 1 * weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v₂ i ≤
        v₁ i + 1 * weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v₁ i := by
    intro i
    have hcalc : ∀ (u : Fin 2 → ℝ) (j : Fin 2),
        weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) u j =
          ∑ k : Fin 2, w j k * (u j - u k) := fun u j ↦ by
      rw [weightedSchrodinger_eq_add_div, formalLaplacian_def, zero_mul, add_zero, div_one,
        tsum_fintype]
    fin_cases i
    · change v₂ 0 + 1 * weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v₂ 0 ≤
        v₁ 0 + 1 * weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v₁ 0
      rw [hcalc v₁ 0, hcalc v₂ 0]
      simp [w, v₁, v₂, simpleGraphWeight_eq_ite]
      norm_num
    · change v₂ 1 + 1 * weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v₂ 1 ≤
        v₁ 1 + 1 * weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v₁ 1
      rw [hcalc v₁ 1, hcalc v₂ 1]
      simp [w, v₁, v₂, simpleGraphWeight_eq_ite]
      norm_num
  have hcmp := comparison_finite (isGraphWeight_simpleGraphWeight (completeGraph (Fin 2)))
    (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one) strictMono_id rfl zero_lt_one hle
  refine ⟨v₁, v₂, ?_, hcmp, by norm_num [v₁, v₂]⟩
  intro i
  simpa only [one_mul] using hle i

private lemma inFormalDomain_natRayGraph (v : ℕ → ℝ) :
    InFormalDomain (simpleGraphWeight natRayGraph) v :=
  inFormalDomain_of_locallyFinite (fun n ↦ by
    refine (Set.Finite.subset (s := ({n + 1, n - 1} : Set ℕ)) (by simp) ?_)
    intro k hk
    have hadj : natRayGraph.Adj n k := by
      by_contra hnot
      exact hk (simpleGraphWeight_of_not_adj hnot)
    rcases (natRayGraph_adj n k).mp hadj with rfl | rfl <;> simp) v

private lemma formalLaplacian_natRayGraph_zero (v : ℕ → ℝ) :
    formalLaplacian (simpleGraphWeight natRayGraph) v 0 = v 0 - v 1 := by
  rw [formalLaplacian_def, tsum_eq_sum (s := ({1} : Finset ℕ))]
  · rw [Finset.sum_singleton, simpleGraphWeight_of_adj (G := natRayGraph) (Or.inl rfl), one_mul]
  · intro k hk
    have hnot : ¬ natRayGraph.Adj 0 k := by
      rw [natRayGraph_adj]
      rintro (rfl | h)
      · exact hk (Finset.mem_singleton_self 1)
      · omega
    rw [simpleGraphWeight_of_not_adj hnot, zero_mul]

private lemma formalLaplacian_natRayGraph_succ (v : ℕ → ℝ) (m : ℕ) :
    formalLaplacian (simpleGraphWeight natRayGraph) v (m + 1) =
      (v (m + 1) - v m) + (v (m + 1) - v (m + 2)) := by
  rw [formalLaplacian_def, tsum_eq_sum (s := ({m, m + 2} : Finset ℕ))]
  · have hm1 : simpleGraphWeight natRayGraph (m + 1) m = 1 :=
      simpleGraphWeight_of_adj (Or.inr rfl)
    have hm2 : simpleGraphWeight natRayGraph (m + 1) (m + 2) = 1 :=
      simpleGraphWeight_of_adj (Or.inl rfl)
    rw [Finset.sum_pair (by omega : m ≠ m + 2), hm1, hm2, one_mul, one_mul]
  · intro k hk
    have hnot : ¬ natRayGraph.Adj (m + 1) k := by
      rw [natRayGraph_adj]
      rintro (h | h) <;> apply hk <;> simp <;> omega
    rw [simpleGraphWeight_of_not_adj hnot, zero_mul]

/-- Positive witness on `SimpleGraph.natRayGraph` (Case 3): with unit measure $\mu \equiv 1$,
every injective ray has infinite measure, and $v(n) = 2^{-n}$ satisfies $(\Psi + \Delta) v \ge 0$
and $\sum_n |v(\gamma(n))| \mu(\gamma(n)) < \infty$, so `GPME.comparison_principle_nonneg`
applies to conclude $v \ge 0$. -/
theorem comparison_principle_nonneg_witness_natRayGraph :
    ∃ (v : ℕ → ℝ),
      InFormalDomain (simpleGraphWeight natRayGraph) v ∧
      (∀ n, 0 ≤ v n + 1 * weightedSchrodinger (simpleGraphWeight natRayGraph)
        (fun _ ↦ 0) (fun _ ↦ 1) v n) ∧
      (∀ γ : ℕ → ℕ,
        (supportGraph (simpleGraphWeight natRayGraph)
          (isGraphWeight_simpleGraphWeight natRayGraph)).IsInjectiveRay γ →
        ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) ∧
          ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * 1)) ∧
      (∀ n, 0 ≤ v n) := by
  let w := simpleGraphWeight natRayGraph
  let hw := isGraphWeight_simpleGraphWeight natRayGraph
  let v : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hv_dom : InFormalDomain w v := inFormalDomain_natRayGraph v
  have hsuper : ∀ n, 0 ≤ v n + 1 * weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v n := by
    intro n
    rw [one_mul, weightedSchrodinger_eq_add_div, zero_mul, add_zero, div_one]
    cases n with
    | zero =>
      rw [formalLaplacian_natRayGraph_zero]
      dsimp only [v]
      norm_num
    | succ m =>
      rw [formalLaplacian_natRayGraph_succ]
      dsimp only [v]
      have hpow1 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
      have hpow2 : (1 / 2 : ℝ) ^ (m + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
      rw [hpow1, hpow2]
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith
  have hcase : ∀ γ : ℕ → ℕ, (supportGraph w hw).IsInjectiveRay γ →
      ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) ∧
        ∃ p : ℝ, 0 < p ∧ Summable (fun n ↦ |v (γ n)| ^ p * 1) := by
    intro γ hγ
    refine ⟨fun hs ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero),
      1, zero_lt_one, ?_⟩
    have hγ' : natRayGraph.IsInjectiveRay γ := by
      rwa [← supportGraph_simpleGraphWeight natRayGraph]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) summable_geometric_two
    simp only [Real.rpow_one, mul_one, v, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (γ n))]
    rw [hγ'.natRayGraph_eq_add n]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left n (γ 0))
  have hnonneg := comparison_principle_nonneg hw (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one)
    hv_dom strictMono_id le_rfl zero_lt_one hsuper (Or.inr (Or.inr hcase))
  exact ⟨v, hv_dom, hsuper, hcase, hnonneg⟩

/-- Negative witness for zero propagation when $G$ is disconnected: on `Fin 2` with zero edge
weight, `v = ![0, 1]` is nonnegative, vanishes at `0`, and satisfies `(Ψ + Δ) v ≥ 0`, yet
`v 1 ≠ 0`. -/
theorem exists_strong_min_counterexample_disconnected :
    ∃ (w : Fin 2 → Fin 2 → ℝ) (hw : IsGraphWeight w) (v : Fin 2 → ℝ),
      ¬ (supportGraph w hw).Connected ∧
      InFormalDomain w v ∧
      (∀ i, 0 ≤ v i) ∧
      (∀ i, 0 ≤ v i + weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v i) ∧
      v 0 = 0 ∧ v 1 ≠ 0 := by
  let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  have hw : IsGraphWeight w :=
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ summable_zero⟩
  refine ⟨w, hw, ![0, 1], ?_, inFormalDomain_of_finite w _, ?_, ?_, rfl, one_ne_zero⟩
  · intro hconn
    obtain ⟨p⟩ := hconn 0 1
    cases p with
    | cons hadj _ =>
      have hpos : (0 : ℝ) < 0 := (supportGraph_adj w hw _ _).mp hadj
      exact lt_irrefl _ hpos
  · intro i; fin_cases i <;> norm_num
  · intro i
    have hzero : weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) ![0, 1] i = 0 := by
      rw [weightedSchrodinger_eq_add_div, formalLaplacian_def]
      simp [w]
    rw [hzero, add_zero]
    fin_cases i <;> norm_num

/-- Negative witness when $\psi(0) > 0$: on connected `Fin 2`, $\psi(t) = t + 1$ satisfies
$\psi(0) = 1 > 0$, and the constant function $v \equiv -1/2$ satisfies $(\Psi + \Delta) v \ge 0$
yet $v < 0$. -/
theorem exists_comparison_counterexample_psi_zero_pos :
    ∃ (ψ : ℝ → ℝ) (v : Fin 2 → ℝ),
      (supportGraph (simpleGraphWeight (completeGraph (Fin 2)))
        (isGraphWeight_simpleGraphWeight (completeGraph (Fin 2)))).Connected ∧
      StrictMono ψ ∧ 0 < ψ 0 ∧
      (∀ i : Fin 2, 0 ≤ ψ (v i) + weightedSchrodinger (simpleGraphWeight (completeGraph (Fin 2)))
        (fun _ ↦ 0) (fun _ ↦ 1) v i) ∧
      v 0 < 0 := by
  refine ⟨fun t ↦ t + 1, fun _ ↦ (-1 / 2 : ℝ), ?_, fun _ _ h ↦ by linarith,
    by norm_num, fun i ↦ ?_, by norm_num⟩
  · rw [supportGraph_simpleGraphWeight]
    exact SimpleGraph.connected_top
  · rw [weightedSchrodinger_eq_add_div, formalLaplacian_def]
    simp only [sub_self, mul_zero, tsum_zero, zero_add]
    norm_num

/-- Negative witness for zero propagation when $v \notin \mathrm{dom}(\Delta)$: on the connected
star graph on $\mathbb{N}$ with $w(0, n) = 2^{-n}$, the function $v(0) = 0$ and $v(n) = 2^n$
($n \ge 1$) is nonnegative, vanishes at $0$, and has $0 \le v(n) + (\Delta v)(n)$ under Lean's
totalized `tsum`, yet $v(1) = 2 \neq 0$ because $v \notin \mathrm{dom}(\Delta)$. -/
theorem exists_strong_min_counterexample_not_inFormalDomain :
    ∃ (w : ℕ → ℕ → ℝ) (hw : IsGraphWeight w) (v : ℕ → ℝ),
      (supportGraph w hw).Connected ∧
      ¬ InFormalDomain w v ∧
      (∀ n, 0 ≤ v n) ∧
      (∀ n, 0 ≤ v n + weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v n) ∧
      v 0 = 0 ∧ v 1 ≠ 0 := by
  let w : ℕ → ℕ → ℝ := fun m n ↦
    if m = 0 ∧ 0 < n then (1 / 2 : ℝ) ^ n
    else if n = 0 ∧ 0 < m then (1 / 2 : ℝ) ^ m
    else 0
  have hw : IsGraphWeight w := by
    refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
    · dsimp only [w]; split_ifs <;> positivity
    · dsimp only [w]
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
    · dsimp only [w]; by_cases hm : m = 0 <;> simp [hm]
    · cases m with
      | zero =>
        refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) summable_geometric_two
        · dsimp only [w]; split_ifs <;> positivity
        · dsimp only [w]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd h2.2 (lt_irrefl 0)
          · positivity
      | succ k =>
        refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ ?_
        have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
        dsimp only [w]; simp [hn0]
  let v : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (2 : ℝ) ^ n
  have hconn : (supportGraph w hw).Connected := by
    refine (supportGraph w hw).connected_iff_exists_forall_reachable.mpr ⟨0, fun n ↦ ?_⟩
    cases n with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k =>
      have hadj : (supportGraph w hw).Adj 0 (k + 1) := by
        rw [supportGraph_adj]
        dsimp only [w]
        simp only [true_and, Nat.zero_lt_succ, ↓reduceIte]
        positivity
      exact hadj.reachable
  have hnot_dom : ¬ InFormalDomain w v := by
    intro hdom
    have hsum : Summable (fun n ↦ w 0 n * |v n|) := (inFormalDomain_iff w v).mp hdom 0
    have hconst : ∀ n : ℕ, n ≥ 1 → w 0 n * |v n| = 1 := fun n hn ↦ by
      have hn0 : n ≠ 0 := by omega
      have h0n : w 0 n = (1 / 2 : ℝ) ^ n := by dsimp only [w]; split_ifs <;> [rfl; omega; omega]
      have hvn : v n = (2 : ℝ) ^ n := by dsimp only [v]; split_ifs <;> [omega; rfl]
      rw [h0n, hvn, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)]
    have htend : Filter.Tendsto (fun n ↦ w 0 n * |v n|) Filter.atTop (nhds 0) :=
      hsum.tendsto_atTop_zero
    have hev : ∀ᶠ n in Filter.atTop, w 0 n * |v n| = 1 :=
      Filter.eventually_atTop.mpr ⟨1, hconst⟩
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr'
      (hev.mono fun _ h ↦ h.symm)) htend)
  have hsuper : ∀ n, 0 ≤ v n + weightedSchrodinger w (fun _ ↦ 0) (fun _ ↦ 1) v n := fun n ↦ by
    rw [weightedSchrodinger_eq_add_div, formalLaplacian_def, zero_mul, add_zero, div_one]
    cases n with
    | zero =>
      have hnot_sum : ¬ Summable (fun y ↦ w 0 y * (v 0 - v y)) := by
        intro hs
        have htend := hs.tendsto_atTop_zero
        have hev : ∀ᶠ y in Filter.atTop, w 0 y * (v 0 - v y) = -1 := by
          refine Filter.eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩
          have hy0 : y ≠ 0 := by omega
          have h0y : w 0 y = (1 / 2 : ℝ) ^ y := by
            dsimp only [w]; split_ifs <;> [rfl; omega; omega]
          have hvy : v y = (2 : ℝ) ^ y := by dsimp only [v]; split_ifs <;> [omega; rfl]
          have hv0 : v 0 = 0 := rfl
          rw [h0y, hvy, hv0, zero_sub, one_div, inv_pow, mul_neg,
            inv_mul_cancel₀ (pow_ne_zero y two_ne_zero)]
        exact (by norm_num : (-1 : ℝ) ≠ 0) (tendsto_nhds_unique
          (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) htend)
      have hv0 : v 0 = 0 := rfl
      rw [tsum_eq_zero_of_not_summable hnot_sum, hv0, add_zero]
    | succ k =>
      have htsum : (∑' y, w (k + 1) y * (v (k + 1) - v y)) =
          w (k + 1) 0 * (v (k + 1) - v 0) := by
        refine tsum_eq_single 0 fun y hy ↦ ?_
        dsimp only [w]
        simp [hy]
      rw [htsum]
      have hpos1 : 0 ≤ v (k + 1) := by dsimp only [v]; positivity
      have hpos2 : 0 ≤ w (k + 1) 0 * (v (k + 1) - v 0) := by
        have hv0 : v 0 = 0 := rfl
        rw [hv0, sub_zero]
        exact mul_nonneg (hw.nonneg _ _) hpos1
      linarith
  exact ⟨w, hw, v, hconn, hnot_dom, fun n ↦ by dsimp only [v]; split_ifs <;> positivity,
    hsuper, rfl, by dsimp only [v]; norm_num⟩

/-- Negative witness when Case 3's infinite-measure ray condition fails: on connected
`SimpleGraph.natRayGraph` with summable vertex measure $\mu(n) = 4^{-n}$, the function
$v(n) = -2^n$ lies in $\mathrm{dom}(\Delta)$, satisfies $\sum_n |v(n)| \mu(n) < \infty$,
and solves $v + \Delta v \ge 0$, yet $v(n) < 0$ everywhere. -/
theorem exists_comparison_counterexample_finiteMeasureRay :
    ∃ (μ v : ℕ → ℝ),
      (∀ n, 0 < μ n) ∧
      InFormalDomain (simpleGraphWeight natRayGraph) v ∧
      Summable μ ∧
      Summable (fun n ↦ |v n| * μ n) ∧
      (∀ n, 0 ≤ v n + weightedSchrodinger (simpleGraphWeight natRayGraph)
        (fun _ ↦ 0) μ v n) ∧
      ∀ n, v n < 0 := by
  let w := simpleGraphWeight natRayGraph
  let μ : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ n
  let v : ℕ → ℝ := fun n ↦ -((2 : ℝ) ^ n)
  have hμ : ∀ n, 0 < μ n := fun n ↦ by positivity
  have hv_dom : InFormalDomain w v := inFormalDomain_natRayGraph v
  have hsum_μ : Summable μ :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hsum_v : Summable (fun n ↦ |v n| * μ n) := by
    refine summable_geometric_two.congr fun n ↦ ?_
    dsimp only [v, μ]
    rw [abs_neg, abs_of_nonneg (by positivity), one_div, one_div, inv_pow, inv_pow]
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [h4, mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), mul_one]
  have hsuper : ∀ n, 0 ≤ v n + weightedSchrodinger w (fun _ ↦ 0) μ v n := by
    intro n
    rw [weightedSchrodinger_eq_add_div, zero_mul, add_zero]
    cases n with
    | zero =>
      rw [formalLaplacian_natRayGraph_zero]
      simp only [μ, v, pow_zero, pow_one, div_one]
      norm_num
    | succ m =>
      rw [formalLaplacian_natRayGraph_succ]
      dsimp only [v, μ]
      have hsum_eq :
          (-(2 : ℝ) ^ (m + 1) - -(2 : ℝ) ^ m) + (-(2 : ℝ) ^ (m + 1) - -(2 : ℝ) ^ (m + 2)) =
            (2 : ℝ) ^ m := by
        ring
      rw [hsum_eq]
      have hdiv : (2 : ℝ) ^ m / (1 / 4 : ℝ) ^ (m + 1) = 4 * (8 : ℝ) ^ m := by
        rw [one_div, inv_pow, div_inv_eq_mul, pow_succ]
        have h8 : (8 : ℝ) ^ m = (2 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        rw [h8]; ring
      rw [hdiv]
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hpow_le : (2 : ℝ) ^ m ≤ (8 : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) (by norm_num) m
      have hv_eq : -(2 : ℝ) ^ (m + 1) = -2 * (2 : ℝ) ^ m := by ring
      linarith
  have hv_neg : ∀ n, v n < 0 := fun n ↦ by dsimp only [v]; exact neg_lt_zero.mpr (by positivity)
  exact ⟨μ, v, hμ, hv_dom, hsum_μ, hsum_v, hsuper, hv_neg⟩

end Witnesses

end Papers.arxiv_2112_01733.GPME
