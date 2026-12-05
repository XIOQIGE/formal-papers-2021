module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Slawomir Stanczak, "Robust Cell-Load Learning with a Small Sample Set", arXiv:2103.11467
   (v1), https://arxiv.org/abs/2103.11467. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2103_11467.Defs
public import Papers.arxiv_2103_11467.FeasibleRegion
public import Papers.arxiv_2103_11467.FunctionCompactness
public import Papers.arxiv_2103_11467.ImplicitDifferentiability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimax Optimal Approximation and Uncertainty Reduction

Formalizes the end-to-end cell-load implicit map theorems, the Chebyshev worst-case approximation
framework, Beliakov's central interpolation bounds and minimax optimality on meet-closed domains
(including the feasible rate region `net.feasibleRateRegion`), and the uncertainty reduction
guaranteed by monotonicity prior knowledge from Section V of Awan, Cavalcante, and Stanczak
(`arXiv:2103.11467v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11467.LoadCouplingNetwork.contDiffOn_solvableRateRegion_implicitLoad`,
  `exists_isLIMF_implicitLoad`, `exists_mem_limfBoundedContinuousSet_implicitLoad`.
- `Papers.arxiv_2103_11467.chebyshevErrorOn`, `worstCaseError`, `IsMinimaxOptimalApprox`.
- `Papers.arxiv_2103_11467.centralLowerBound`, `centralUpperBound`, `centralInterpolant`.
- `Papers.arxiv_2103_11467.centralLowerBound_le_of_isMonotone_isVecLipschitz`,
  `le_centralUpperBound_of_isMonotone_isVecLipschitz`, `centralInterpolant_interpolates`,
  `centralInterpolant_isLIMF`, `centralInterpolant_minimaxOptimal`,
  `LoadCouplingNetwork.implicitLoad_minimaxOptimal`,
  `exists_centralLowerBound_neg_on_feasibleRateRegion`.
- `Papers.arxiv_2103_11467.lipschitzLowerBound`, `lipschitzUpperBound`,
  `monotoneUncertainty`, `lipschitzUncertainty`, `proposition_three_le`,
  `proposition_three_lt`, `LoadCouplingNetwork.implicitLoad_proposition_three_le`,
  `LoadCouplingNetwork.implicitLoad_proposition_three_lt`,
  `exists_coupled_minimax_and_strict_uncertainty_fin2`,
  `exists_proposition_three_eq_of_lipschitz_zero`.

## Source correspondence

Corresponds to `daniyal_jrnl_signal_processing_oct.tex`:
- Section V:
  - `\label{theorem:two}`: `LoadCouplingNetwork.contDiffOn_solvableRateRegion_implicitLoad`,
    `LoadCouplingNetwork.exists_isLIMF_implicitLoad`,
    `LoadCouplingNetwork.exists_mem_limfBoundedContinuousSet_implicitLoad`.
  - Eq., `\label{problem:classical_minimax}`: `chebyshevErrorOn`,
    `worstCaseError`.
  - `\label{def:optimal_approximation}`, `\label{problem:main}`: `IsMinimaxOptimalApprox`.
  - Eq., `\label{fact:main}`: `centralLowerBound`,
    `centralUpperBound`, `centralInterpolant`, `centralInterpolant_interpolates`,
    `centralInterpolant_isLIMF`, `centralInterpolant_minimaxOptimal`,
    `LoadCouplingNetwork.implicitLoad_minimaxOptimal`.
  - `\label{rem:three}`, `\label{proposition:proposition_three}`: `lipschitzLowerBound`,
    `lipschitzUpperBound`, `monotoneUncertainty`, `lipschitzUncertainty`,
    `proposition_three_le`, `proposition_three_lt`,
    `LoadCouplingNetwork.implicitLoad_proposition_three_le`,
    `LoadCouplingNetwork.implicitLoad_proposition_three_lt`.

## Formalization Notes

- `\label{proposition:proposition_three}`: strict inequality `U_mon(r) < U(r)` when condition (a)
  or (b) fails requires `0 < L i`; when `L i = 0`, both uncertainties vanish
  (`exists_proposition_three_eq_of_lipschitz_zero`).
- `\label{def:optimal_approximation}`, and `\label{fact:main}`: the
  unclipped central lower bound `σ_l^i(r)` and central interpolant `g*_i(r)` can fall below `ρ_min`
  or `0` on `ℛ` even when `L_i` is the exact least Lipschitz constant of `f*_i` on `ℛ`
  (`exists_centralLowerBound_neg_on_feasibleRateRegion`), while minimax optimality of
  `centralInterpolant` holds unconditionally over `ℝ^M`-valued `LIMF` functions on `ℛ`
  (`centralInterpolant_minimaxOptimal`, `LoadCouplingNetwork.implicitLoad_minimaxOptimal`).
-/

public section

open Filter Set
open scoped BigOperators BoundedContinuousFunction Topology

namespace Papers.arxiv_2103_11467

/-! ### End-to-End Differentiability and LIMF Regularity of `implicitLoad` -/

namespace LoadCouplingNetwork

variable {M N : ℕ} (net : LoadCouplingNetwork M N)

/-- The canonical implicit rate-to-load map `net.implicitLoad` is continuously differentiable
(`ContDiffOn ℝ 1`) on the solvable rate region `net.solvableRateRegion`. -/
theorem contDiffOn_solvableRateRegion_implicitLoad :
    ContDiffOn ℝ 1 net.implicitLoad net.solvableRateRegion :=
  net.contDiffOn_solvableRateRegion_of_fix fun _ hr ↦
    ⟨net.implicitLoad_pos hr, net.implicitLoad_spec hr⟩

/-- The canonical implicit rate-to-load map `net.implicitLoad` belongs to the `LIMF` class on
`net.feasibleRateRegion` for some nonnegative Lipschitz vector `L : Fin M → ℝ`. -/
theorem exists_isLIMF_implicitLoad :
    ∃ L : Fin M → ℝ, IsLIMF net.feasibleRateRegion L net.implicitLoad :=
  net.exists_isLIMF_of_fix_on_compact
    (fun _ hr ↦ ⟨net.implicitLoad_pos hr, net.implicitLoad_spec hr⟩)
    net.isCompact_feasibleRateRegion
    net.isMonotoneOnSet_feasibleRateRegion_implicitLoad

/-- The restriction of `net.implicitLoad` to `net.feasibleRateRegion` defines an element of the
compact `LIMF` bounded-continuous function class
`limfBoundedContinuousSet net.feasibleRateRegion net.feasibleLoadSet L`. -/
theorem exists_mem_limfBoundedContinuousSet_implicitLoad :
    ∃ (L : Fin M → ℝ) (f : ↥net.feasibleRateRegion →ᵇ (Fin M → ℝ)),
      (∀ r : ↥net.feasibleRateRegion, f r = net.implicitLoad r.1) ∧
      f ∈ limfBoundedContinuousSet net.feasibleRateRegion net.feasibleLoadSet L ∧
      IsCompact (limfBoundedContinuousSet net.feasibleRateRegion net.feasibleLoadSet L) := by
  obtain ⟨L, hLIMF⟩ := net.exists_isLIMF_implicitLoad
  have hcompR : IsCompact net.feasibleRateRegion := net.isCompact_feasibleRateRegion
  have hcompL : IsCompact net.feasibleLoadSet := net.isCompact_feasibleLoadSet
  have : CompactSpace ↥net.feasibleRateRegion := isCompact_iff_compactSpace.mp hcompR
  have hcont : Continuous fun r : ↥net.feasibleRateRegion ↦ net.implicitLoad r.1 :=
    ((isLIMF_def _ _ _).mp hLIMF).1.comp_continuous continuous_subtype_val fun r ↦ r.2
  let f : ↥net.feasibleRateRegion →ᵇ (Fin M → ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨fun r ↦ net.implicitLoad r.1, hcont⟩
  refine ⟨L, f, fun _ ↦ rfl, ?_, isCompact_limfBoundedContinuousSet hcompR hcompL L⟩
  rw [mem_limfBoundedContinuousSet_iff]
  rcases (isLIMF_def _ _ _).mp hLIMF with ⟨_, hmono, hlip⟩
  refine ⟨fun r ↦ net.implicitLoad_mem_feasibleLoadSet r.2, ?_, ?_⟩
  · rw [isMonotoneOnSet_def] at hmono ⊢
    intro x hx y hy hxy
    rw [Function.extend_val_apply hx, Function.extend_val_apply hy]
    exact hmono x hx y hy hxy
  · rw [isVecLipschitzOnSet_def] at hlip ⊢
    refine ⟨hlip.1, fun i x hx y hy ↦ ?_⟩
    rw [Function.extend_val_apply hx, Function.extend_val_apply hy]
    exact hlip.2 i x hx y hy

end LoadCouplingNetwork

/-! ### Helper Properties of Positive-Part Euclidean Distance -/

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hlt
  have h1 : b < a := not_le.mp hlt
  have h2 : 0 < a - b := sub_pos.mpr h1
  have h3 : 0 < a + b := by linarith
  have h4 : 0 < (a - b) * (a + b) := mul_pos h2 h3
  nlinarith

private lemma posPartVec_zero {N : ℕ} : posPartVec (0 : Fin N → ℝ) = 0 := by
  ext j
  simp [posPartVec_apply]

private lemma posPartVec_sub_self {N : ℕ} (x : Fin N → ℝ) : posPartVec (x - x) = 0 := by
  rw [sub_self, posPartVec_zero]

private lemma posPartVec_sub_self_eq_inf {N : ℕ} (x y : Fin N → ℝ) :
    x - posPartVec (x - y) = x ⊓ y := by
  ext j
  simp only [Pi.sub_apply, Pi.inf_apply, posPartVec_apply]
  rcases le_total (x j) (y j) with hxy | hyx
  · have h1 : x j - y j ≤ 0 := sub_nonpos.mpr hxy
    rw [max_eq_right h1, sub_zero, inf_eq_left.mpr hxy]
  · have h1 : 0 ≤ x j - y j := sub_nonneg.mpr hyx
    rw [max_eq_left h1, sub_sub_cancel, inf_eq_right.mpr hyx]

private lemma sub_inf_eq_posPartVec_sub {N : ℕ} (x y : Fin N → ℝ) :
    x - (x ⊓ y) = posPartVec (x - y) := by
  have h := posPartVec_sub_self_eq_inf x y
  ext j
  have hj := congr_fun h j
  simp only [Pi.sub_apply] at hj ⊢
  linarith

private lemma euclideanNorm_posPartVec_sub_antitone_right {N : ℕ} (a x y : Fin N → ℝ)
    (hxy : x ≤ y) :
    euclideanNorm (posPartVec (a - y)) ≤ euclideanNorm (posPartVec (a - x)) := by
  refine le_of_sq_le_sq_nonneg (euclideanNorm_nonneg _) ?_
  rw [euclideanNorm_sq, euclideanNorm_sq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [posPartVec_apply, Pi.sub_apply]
  have h1 : 0 ≤ max (a j - y j) 0 := le_max_right _ _
  have h2 : max (a j - y j) 0 ≤ max (a j - x j) 0 :=
    max_le_max_right 0 (sub_le_sub_left (hxy j) (a j))
  nlinarith

private lemma euclideanNorm_posPartVec_sub_monotone_left {N : ℕ} (a x y : Fin N → ℝ)
    (hxy : x ≤ y) :
    euclideanNorm (posPartVec (x - a)) ≤ euclideanNorm (posPartVec (y - a)) := by
  refine le_of_sq_le_sq_nonneg (euclideanNorm_nonneg _) ?_
  rw [euclideanNorm_sq, euclideanNorm_sq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [posPartVec_apply, Pi.sub_apply]
  have h1 : 0 ≤ max (x j - a j) 0 := le_max_right _ _
  have h2 : max (x j - a j) 0 ≤ max (y j - a j) 0 :=
    max_le_max_right 0 (sub_le_sub_right (hxy j) (a j))
  nlinarith

private lemma abs_euclideanNorm_sub_le {N : ℕ} (u v : Fin N → ℝ) :
    |euclideanNorm u - euclideanNorm v| ≤ euclideanNorm (u - v) := by
  rw [euclideanNorm_def, euclideanNorm_def, euclideanNorm_def]
  have hsub : (WithLp.equiv 2 (Fin N → ℝ)).symm (u - v) =
      (WithLp.equiv 2 (Fin N → ℝ)).symm u - (WithLp.equiv 2 (Fin N → ℝ)).symm v := rfl
  rw [hsub]
  exact abs_norm_sub_norm_le _ _

private lemma euclideanNorm_posPartVec_sub_lipschitz_right {N : ℕ} (a x y : Fin N → ℝ) :
    |euclideanNorm (posPartVec (a - x)) - euclideanNorm (posPartVec (a - y))| ≤
      euclideanNorm (x - y) := by
  refine le_trans (abs_euclideanNorm_sub_le _ _) ?_
  refine le_of_sq_le_sq_nonneg (euclideanNorm_nonneg _) ?_
  rw [euclideanNorm_sq, euclideanNorm_sq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Pi.sub_apply, posPartVec_apply]
  have habs : |max (a j - x j) 0 - max (a j - y j) 0| ≤ |x j - y j| := by
    rw [abs_sub_le_iff]
    constructor
    · refine sub_le_iff_le_add'.mpr (max_le ?_ ?_)
      · linarith [neg_abs_le (x j - y j), le_max_left (a j - y j) 0]
      · linarith [le_max_right (a j - y j) 0, abs_nonneg (x j - y j)]
    · refine sub_le_iff_le_add'.mpr (max_le ?_ ?_)
      · linarith [le_abs_self (x j - y j), le_max_left (a j - x j) 0]
      · linarith [le_max_right (a j - x j) 0, abs_nonneg (x j - y j)]
  have hsq' : |max (a j - x j) 0 - max (a j - y j) 0| ^ 2 ≤ |x j - y j| ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
  simpa [sq_abs] using hsq'

private lemma euclideanNorm_posPartVec_sub_lipschitz_left {N : ℕ} (a x y : Fin N → ℝ) :
    |euclideanNorm (posPartVec (x - a)) - euclideanNorm (posPartVec (y - a))| ≤
      euclideanNorm (x - y) := by
  refine le_trans (abs_euclideanNorm_sub_le _ _) ?_
  refine le_of_sq_le_sq_nonneg (euclideanNorm_nonneg _) ?_
  rw [euclideanNorm_sq, euclideanNorm_sq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Pi.sub_apply, posPartVec_apply]
  have habs : |max (x j - a j) 0 - max (y j - a j) 0| ≤ |x j - y j| := by
    rw [abs_sub_le_iff]
    constructor
    · refine sub_le_iff_le_add'.mpr (max_le ?_ ?_)
      · linarith [le_abs_self (x j - y j), le_max_left (y j - a j) 0]
      · linarith [le_max_right (y j - a j) 0, abs_nonneg (x j - y j)]
    · refine sub_le_iff_le_add'.mpr (max_le ?_ ?_)
      · linarith [neg_abs_le (x j - y j), le_max_left (x j - a j) 0]
      · linarith [le_max_right (x j - a j) 0, abs_nonneg (x j - y j)]
  have hsq' : |max (x j - a j) 0 - max (y j - a j) 0| ^ 2 ≤ |x j - y j| ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
  simpa [sq_abs] using hsq'

private lemma continuous_of_isVecLipschitzOnUniv {N M : ℕ} {L : Fin M → ℝ}
    {f : (Fin N → ℝ) → (Fin M → ℝ)} (hlip : IsVecLipschitzOnSet Set.univ L f) :
    ContinuousOn f Set.univ := by
  rw [continuousOn_univ, continuous_pi_iff]
  intro i
  rw [Metric.continuous_iff]
  intro x ε hε
  have hli := (isVecLipschitzOnSet_def Set.univ L f).mp hlip
  let C : ℝ := L i * Real.sqrt N + 1
  have hC : 0 < C := by
    have := mul_nonneg (hli.1 i) (Real.sqrt_nonneg N)
    linarith
  refine ⟨ε / C, div_pos hε hC, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |f y i - f x i| ≤ L i * euclideanNorm (y - x) :=
    hli.2 i y (mem_univ _) x (mem_univ _)
  have hnorm_le : euclideanNorm (y - x) ≤ Real.sqrt N * dist y x := by
    refine le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg N) dist_nonneg) ?_
    rw [euclideanNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hsum : ∑ j : Fin N, (y - x) j ^ 2 ≤ ∑ _j : Fin N, dist y x ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : |(y - x) j| ≤ dist y x := by
        simpa [Pi.sub_apply, Real.dist_eq] using dist_le_pi_dist y x j
      have hsq' : |(y - x) j| ^ 2 ≤ dist y x ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg dist_nonneg])
      simpa [sq_abs] using hsq'
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have h2 : L i * euclideanNorm (y - x) ≤ C * dist y x := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_le (hli.1 i)
    have hdist0 : 0 ≤ dist y x := dist_nonneg
    nlinarith
  have h3 : C * dist y x < ε := (lt_div_iff₀' hC).mp hy
  linarith

private lemma isLIMF_mono {N M : ℕ} {X Y : Set (Fin N → ℝ)} (hXY : X ⊆ Y) {L : Fin M → ℝ}
    {f : (Fin N → ℝ) → (Fin M → ℝ)} (h : IsLIMF Y L f) :
    IsLIMF X L f := by
  rw [isLIMF_def] at h ⊢
  rcases h with ⟨hcont, hmono, hlip⟩
  refine ⟨hcont.mono hXY, ?_, ?_⟩
  · rw [isMonotoneOnSet_def] at hmono ⊢
    exact fun x hx y hy hxy ↦ hmono x (hXY hx) y (hXY hy) hxy
  · rw [isVecLipschitzOnSet_def] at hlip ⊢
    exact ⟨hlip.1, fun i x hx y hy ↦ hlip.2 i x (hXY hx) y (hXY hy)⟩

/-- Key monotone-Lipschitz inequality on any componentwise meet-closed domain `X`: if `f` is
monotonic and `L`-Lipschitz on `X` and `∀ u ∈ X, ∀ v ∈ X, u ⊓ v ∈ X`, then
`f x i - f y i ≤ L i * ‖(x - y)_+‖` for all `x, y ∈ X`. -/
private lemma sub_le_posPartVec_of_isMonotone_isVecLipschitz {N M : ℕ}
    {X : Set (Fin N → ℝ)} (hX_inf : ∀ u ∈ X, ∀ v ∈ X, u ⊓ v ∈ X)
    {L : Fin M → ℝ} {f : (Fin N → ℝ) → (Fin M → ℝ)}
    (hmono : IsMonotoneOnSet X f) (hLip : IsVecLipschitzOnSet X L f)
    {x y : Fin N → ℝ} (hx : x ∈ X) (hy : y ∈ X) (i : Fin M) :
    f x i - f y i ≤ L i * euclideanNorm (posPartVec (x - y)) := by
  rw [isMonotoneOnSet_def] at hmono
  rw [isVecLipschitzOnSet_def] at hLip
  let z : Fin N → ℝ := x ⊓ y
  have hzX : z ∈ X := hX_inf x hx y hy
  have hzy : z ≤ y := inf_le_right
  have hfz_le : f z i ≤ f y i := hmono z hzX y hy hzy i
  have hlip_xz := hLip.2 i x hx z hzX
  rw [sub_inf_eq_posPartVec_sub] at hlip_xz
  have hsub : f x i - f z i ≤ L i * euclideanNorm (posPartVec (x - y)) :=
    (le_abs_self _).trans hlip_xz
  linarith

/-! ### Uniform Chebyshev Error and Minimax Optimal Approximation -/

/-- Uniform Chebyshev approximation error `‖f - g‖_{C(X)}` on `X`. -/
noncomputable def chebyshevErrorOn {N M : ℕ} (X : Set (Fin N → ℝ))
    (f g : (Fin N → ℝ) → (Fin M → ℝ)) : ℝ :=
  sSup {d : ℝ | ∃ r ∈ X, ∃ i : Fin M, d = |f r i - g r i|}

/-- Worst-case approximation error `E_max(g) = sup_{f ∈ F} ‖f - g‖_{C(X)}` over `F`. -/
noncomputable def worstCaseError {N M : ℕ} (X : Set (Fin N → ℝ))
    (F : Set ((Fin N → ℝ) → (Fin M → ℝ))) (g : (Fin N → ℝ) → (Fin M → ℝ)) : ℝ :=
  sSup {e : ℝ | ∃ f ∈ F, e = chebyshevErrorOn X f g}

/-- Minimax optimal approximation predicate over a candidate class `S` and uncertainty class `F`. -/
def IsMinimaxOptimalApprox {N M : ℕ} (X : Set (Fin N → ℝ))
    (F S : Set ((Fin N → ℝ) → (Fin M → ℝ))) (gStar : (Fin N → ℝ) → (Fin M → ℝ)) : Prop :=
  gStar ∈ S ∧ ∀ g ∈ S, worstCaseError X F gStar ≤ worstCaseError X F g

/-! ### Beliakov Central Interpolation Bounds -/

/-- Componentwise tight lower bound `σ_l^i(r) = max_k {ρ_i^k - L_i ‖(r^k - r)_+‖}`. -/
noncomputable def centralLowerBound {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦
    rhoSample k i - L i * euclideanNorm (posPartVec (rSample k - r))

/-- Componentwise tight upper bound `σ_u^i(r) = min_k {ρ_i^k + L_i ‖(r - r^k)_+‖}`. -/
noncomputable def centralUpperBound {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦
    rhoSample k i + L i * euclideanNorm (posPartVec (r - rSample k))

/-- Beliakov central interpolant `g*_i(r) = (σ_l^i(r) + σ_u^i(r)) / 2`. -/
noncomputable def centralInterpolant {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) : ℝ :=
  (centralLowerBound L rSample rhoSample r i + centralUpperBound L rSample rhoSample r i) / 2

@[simp]
theorem centralLowerBound_apply {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) :
    centralLowerBound L rSample rhoSample r i =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦
        rhoSample k i - L i * euclideanNorm (posPartVec (rSample k - r)) := by
  rfl

@[simp]
theorem centralUpperBound_apply {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) :
    centralUpperBound L rSample rhoSample r i =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦
        rhoSample k i + L i * euclideanNorm (posPartVec (r - rSample k)) := by
  rfl

@[simp]
theorem centralInterpolant_apply {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) :
    centralInterpolant L rSample rhoSample r i =
      (centralLowerBound L rSample rhoSample r i +
        centralUpperBound L rSample rhoSample r i) / 2 := by
  rfl

/-- On any componentwise meet-closed domain `X`, every monotonic `L`-Lipschitz function `f` on `X`
interpolating `(rSample k, rhoSample k)` (`rSample k ∈ X`) is bounded below by `centralLowerBound`
at every `r ∈ X`. -/
theorem centralLowerBound_le_of_isMonotone_isVecLipschitz {N M : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] {X : Set (Fin N → ℝ)}
    (hX_inf : ∀ u ∈ X, ∀ v ∈ X, u ⊓ v ∈ X)
    {L : Fin M → ℝ} {rSample : ι → (Fin N → ℝ)} (hrS : ∀ k, rSample k ∈ X)
    {rhoSample : ι → (Fin M → ℝ)} {f : (Fin N → ℝ) → (Fin M → ℝ)}
    (hmono : IsMonotoneOnSet X f) (hLip : IsVecLipschitzOnSet X L f)
    (hinterp : ∀ k, f (rSample k) = rhoSample k) {r : Fin N → ℝ} (hr : r ∈ X) (i : Fin M) :
    centralLowerBound L rSample rhoSample r i ≤ f r i := by
  rw [centralLowerBound, Finset.sup'_le_iff]
  intro k _
  have h := sub_le_posPartVec_of_isMonotone_isVecLipschitz hX_inf hmono hLip (hrS k) hr i
  rw [hinterp k] at h
  linarith

/-- On any componentwise meet-closed domain `X`, every monotonic `L`-Lipschitz function `f` on `X`
interpolating `(rSample k, rhoSample k)` (`rSample k ∈ X`) is bounded above by `centralUpperBound`
at every `r ∈ X`. -/
theorem le_centralUpperBound_of_isMonotone_isVecLipschitz {N M : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] {X : Set (Fin N → ℝ)}
    (hX_inf : ∀ u ∈ X, ∀ v ∈ X, u ⊓ v ∈ X)
    {L : Fin M → ℝ} {rSample : ι → (Fin N → ℝ)} (hrS : ∀ k, rSample k ∈ X)
    {rhoSample : ι → (Fin M → ℝ)} {f : (Fin N → ℝ) → (Fin M → ℝ)}
    (hmono : IsMonotoneOnSet X f) (hLip : IsVecLipschitzOnSet X L f)
    (hinterp : ∀ k, f (rSample k) = rhoSample k) {r : Fin N → ℝ} (hr : r ∈ X) (i : Fin M) :
    f r i ≤ centralUpperBound L rSample rhoSample r i := by
  rw [centralUpperBound, Finset.le_inf'_iff]
  intro k _
  have h := sub_le_posPartVec_of_isMonotone_isVecLipschitz hX_inf hmono hLip hr (hrS k) i
  rw [hinterp k] at h
  linarith

/-- `centralLowerBound` belongs to the LIMF class on `ℝ^N`. -/
theorem centralLowerBound_isLIMF {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : Fin M → ℝ} (hL : ∀ i, 0 ≤ L i) (rSample : ι → (Fin N → ℝ))
    (rhoSample : ι → (Fin M → ℝ)) :
    IsLIMF Set.univ L (centralLowerBound L rSample rhoSample) := by
  have hmono : IsMonotoneOnSet Set.univ (centralLowerBound L rSample rhoSample) := by
    rw [isMonotoneOnSet_def]
    intro x _ y _ hxy i
    rw [centralLowerBound, centralLowerBound, Finset.sup'_le_iff]
    intro k _
    refine le_trans ?_ (Finset.le_sup' (fun m ↦ rhoSample m i -
      L i * euclideanNorm (posPartVec (rSample m - y))) (Finset.mem_univ k))
    have hant := euclideanNorm_posPartVec_sub_antitone_right (rSample k) x y hxy
    nlinarith [hL i]
  have hlip : IsVecLipschitzOnSet Set.univ L (centralLowerBound L rSample rhoSample) := by
    rw [isVecLipschitzOnSet_def]
    refine ⟨hL, fun i x _ y _ ↦ ?_⟩
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add']
      unfold centralLowerBound
      rw [Finset.sup'_le_iff]
      intro k _
      have hk := Finset.le_sup' (fun m ↦ rhoSample m i -
        L i * euclideanNorm (posPartVec (rSample m - y))) (Finset.mem_univ k)
      have hdist := (abs_sub_le_iff.mp
        (euclideanNorm_posPartVec_sub_lipschitz_right (rSample k) x y)).2
      nlinarith [hL i]
    · rw [sub_le_iff_le_add']
      unfold centralLowerBound
      rw [Finset.sup'_le_iff]
      intro k _
      have hk := Finset.le_sup' (fun m ↦ rhoSample m i -
        L i * euclideanNorm (posPartVec (rSample m - x))) (Finset.mem_univ k)
      have hdist := (abs_sub_le_iff.mp
        (euclideanNorm_posPartVec_sub_lipschitz_right (rSample k) x y)).1
      nlinarith [hL i]
  rw [isLIMF_def]
  exact ⟨continuous_of_isVecLipschitzOnUniv hlip, hmono, hlip⟩

/-- `centralUpperBound` belongs to the LIMF class on `ℝ^N`. -/
theorem centralUpperBound_isLIMF {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : Fin M → ℝ} (hL : ∀ i, 0 ≤ L i) (rSample : ι → (Fin N → ℝ))
    (rhoSample : ι → (Fin M → ℝ)) :
    IsLIMF Set.univ L (centralUpperBound L rSample rhoSample) := by
  have hmono : IsMonotoneOnSet Set.univ (centralUpperBound L rSample rhoSample) := by
    rw [isMonotoneOnSet_def]
    intro x _ y _ hxy i
    rw [centralUpperBound, centralUpperBound, Finset.le_inf'_iff]
    intro k _
    refine le_trans (Finset.inf'_le (fun m ↦ rhoSample m i +
      L i * euclideanNorm (posPartVec (x - rSample m))) (Finset.mem_univ k)) ?_
    have hmon := euclideanNorm_posPartVec_sub_monotone_left (rSample k) x y hxy
    nlinarith [hL i]
  have hlip : IsVecLipschitzOnSet Set.univ L (centralUpperBound L rSample rhoSample) := by
    rw [isVecLipschitzOnSet_def]
    refine ⟨hL, fun i x _ y _ ↦ ?_⟩
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      unfold centralUpperBound
      rw [Finset.le_inf'_iff]
      intro k _
      have hk := Finset.inf'_le (fun m ↦ rhoSample m i +
        L i * euclideanNorm (posPartVec (x - rSample m))) (Finset.mem_univ k)
      have hdist := (abs_sub_le_iff.mp
        (euclideanNorm_posPartVec_sub_lipschitz_left (rSample k) x y)).1
      nlinarith [hL i]
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      unfold centralUpperBound
      rw [Finset.le_inf'_iff]
      intro k _
      have hk := Finset.inf'_le (fun m ↦ rhoSample m i +
        L i * euclideanNorm (posPartVec (y - rSample m))) (Finset.mem_univ k)
      have hdist := (abs_sub_le_iff.mp
        (euclideanNorm_posPartVec_sub_lipschitz_left (rSample k) x y)).2
      nlinarith [hL i]
  rw [isLIMF_def]
  exact ⟨continuous_of_isVecLipschitzOnUniv hlip, hmono, hlip⟩

/-- Beliakov's central interpolant `centralInterpolant` preserves `L`-Lipschitz continuity and
monotonicity on any domain `X ⊆ ℝ^N`. -/
theorem centralInterpolant_isLIMF {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : Set (Fin N → ℝ)) {L : Fin M → ℝ} (hL : ∀ i, 0 ≤ L i)
    (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ)) :
    IsLIMF X L (centralInterpolant L rSample rhoSample) := by
  have hlow := (isLIMF_def Set.univ L _).mp (centralLowerBound_isLIMF hL rSample rhoSample)
  have hhigh := (isLIMF_def Set.univ L _).mp (centralUpperBound_isLIMF hL rSample rhoSample)
  have hmono : IsMonotoneOnSet X (centralInterpolant L rSample rhoSample) := by
    rw [isMonotoneOnSet_def]
    intro x _ y _ hxy i
    have hl := (isMonotoneOnSet_def Set.univ _).mp hlow.2.1 x (mem_univ _) y (mem_univ _) hxy i
    have hu := (isMonotoneOnSet_def Set.univ _).mp hhigh.2.1 x (mem_univ _) y (mem_univ _) hxy i
    simp only [centralInterpolant]
    linarith
  have hlip : IsVecLipschitzOnSet X L (centralInterpolant L rSample rhoSample) := by
    rw [isVecLipschitzOnSet_def]
    refine ⟨hL, fun i x _ y _ ↦ ?_⟩
    have hl := ((isVecLipschitzOnSet_def Set.univ L _).mp hlow.2.2).2 i
      x (mem_univ _) y (mem_univ _)
    have hu := ((isVecLipschitzOnSet_def Set.univ L _).mp hhigh.2.2).2 i
      x (mem_univ _) y (mem_univ _)
    simp only [centralInterpolant]
    rw [abs_sub_le_iff] at hl hu ⊢
    constructor <;> linarith
  have hcont : ContinuousOn (centralInterpolant L rSample rhoSample) X := by
    have hcontU : ContinuousOn (centralInterpolant L rSample rhoSample) Set.univ := by
      rw [continuousOn_univ, continuous_pi_iff]
      intro i
      have h1 := (continuous_pi_iff.mp (continuousOn_univ.mp hlow.1)) i
      have h2 := (continuous_pi_iff.mp (continuousOn_univ.mp hhigh.1)) i
      simpa [centralInterpolant] using (h1.add h2).div_const 2
    exact hcontU.mono (subset_univ X)
  rw [isLIMF_def]
  exact ⟨hcont, hmono, hlip⟩

/-- `centralInterpolant` interpolates every sample `(rSample j, rhoSample j)` whenever `X` is
meet-closed, `rSample k ∈ X`, and the sample data is consistent with at least one monotonic
`L`-Lipschitz function on `X`. -/
theorem centralInterpolant_interpolates {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Set (Fin N → ℝ)} (hX_inf : ∀ u ∈ X, ∀ v ∈ X, u ⊓ v ∈ X)
    {L : Fin M → ℝ} {rSample : ι → (Fin N → ℝ)} (hrS : ∀ k, rSample k ∈ X)
    {rhoSample : ι → (Fin M → ℝ)} {fStar : (Fin N → ℝ) → (Fin M → ℝ)}
    (hmono : IsMonotoneOnSet X fStar) (hLip : IsVecLipschitzOnSet X L fStar)
    (hinterp : ∀ k, fStar (rSample k) = rhoSample k) (j : ι) :
    centralInterpolant L rSample rhoSample (rSample j) = rhoSample j := by
  ext i
  have hlow_le : centralLowerBound L rSample rhoSample (rSample j) i ≤ rhoSample j i := by
    rw [← hinterp j]
    exact centralLowerBound_le_of_isMonotone_isVecLipschitz
      hX_inf hrS hmono hLip hinterp (hrS j) i
  have hle_low : rhoSample j i ≤ centralLowerBound L rSample rhoSample (rSample j) i := by
    have hk := Finset.le_sup' (fun k ↦ rhoSample k i -
      L i * euclideanNorm (posPartVec (rSample k - rSample j))) (Finset.mem_univ j)
    rw [posPartVec_sub_self, euclideanNorm_eq_zero.mpr rfl, mul_zero, sub_zero] at hk
    exact hk
  have hhigh_ge : rhoSample j i ≤ centralUpperBound L rSample rhoSample (rSample j) i := by
    rw [← hinterp j]
    exact le_centralUpperBound_of_isMonotone_isVecLipschitz
      hX_inf hrS hmono hLip hinterp (hrS j) i
  have hge_high : centralUpperBound L rSample rhoSample (rSample j) i ≤ rhoSample j i := by
    have hk := Finset.inf'_le (fun k ↦ rhoSample k i +
      L i * euclideanNorm (posPartVec (rSample j - rSample k))) (Finset.mem_univ j)
    rw [posPartVec_sub_self, euclideanNorm_eq_zero.mpr rfl, mul_zero, add_zero] at hk
    exact hk
  simp only [centralInterpolant]
  linarith

private lemma chebyshevErrorOn_fin0 {N : ℕ} (X : Set (Fin N → ℝ))
    (f g : (Fin N → ℝ) → (Fin 0 → ℝ)) :
    chebyshevErrorOn X f g = 0 := by
  rw [chebyshevErrorOn]
  have hemp : {d : ℝ | ∃ r ∈ X, ∃ i : Fin 0, d = |f r i - g r i|} = ∅ := by
    ext d
    simp
  rw [hemp, Real.sSup_empty]

/-- Minimax optimality of `centralInterpolant` over the domain-restricted `LIMF` interpolation
class `{f | IsLIMF X L f ∧ ∀ k, f (rSample k) = rhoSample k}` on any compact nonempty
componentwise meet-closed domain `X`. -/
theorem centralInterpolant_minimaxOptimal {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : Set (Fin N → ℝ)) (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hX_inf : ∀ u ∈ X, ∀ v ∈ X, u ⊓ v ∈ X)
    {L : Fin M → ℝ}
    (rSample : ι → (Fin N → ℝ)) (hrS : ∀ k, rSample k ∈ X)
    (rhoSample : ι → (Fin M → ℝ))
    {fStar : (Fin N → ℝ) → (Fin M → ℝ)}
    (hmono : IsMonotoneOnSet X fStar) (hLip : IsVecLipschitzOnSet X L fStar)
    (hinterp : ∀ k, fStar (rSample k) = rhoSample k) :
    IsMinimaxOptimalApprox X
      {f | IsLIMF X L f ∧ ∀ k, f (rSample k) = rhoSample k}
      {g | ContinuousOn g X ∧ ∀ k, g (rSample k) = rhoSample k}
      (centralInterpolant L rSample rhoSample) := by
  have hL : ∀ i, 0 ≤ L i := ((isVecLipschitzOnSet_def X L fStar).mp hLip).1
  let F_D : Set ((Fin N → ℝ) → (Fin M → ℝ)) :=
    {f | IsLIMF X L f ∧ ∀ k, f (rSample k) = rhoSample k}
  let S_D : Set ((Fin N → ℝ) → (Fin M → ℝ)) :=
    {g | ContinuousOn g X ∧ ∀ k, g (rSample k) = rhoSample k}
  let gStar := centralInterpolant L rSample rhoSample
  have hgStar_mem : gStar ∈ S_D :=
    ⟨((isLIMF_def X L gStar).mp (centralInterpolant_isLIMF X hL rSample rhoSample)).1,
      fun k ↦ centralInterpolant_interpolates hX_inf hrS hmono hLip hinterp k⟩
  refine ⟨hgStar_mem, fun g hg ↦ ?_⟩
  have hlow_mem : centralLowerBound L rSample rhoSample ∈ F_D := by
    refine ⟨isLIMF_mono (subset_univ X) (centralLowerBound_isLIMF hL rSample rhoSample),
      fun j ↦ ?_⟩
    ext i
    have h1 : centralLowerBound L rSample rhoSample (rSample j) i ≤ rhoSample j i := by
      rw [← hinterp j]
      exact centralLowerBound_le_of_isMonotone_isVecLipschitz
        hX_inf hrS hmono hLip hinterp (hrS j) i
    have h2 : rhoSample j i ≤ centralLowerBound L rSample rhoSample (rSample j) i := by
      have hk := Finset.le_sup' (fun k ↦ rhoSample k i -
        L i * euclideanNorm (posPartVec (rSample k - rSample j))) (Finset.mem_univ j)
      rw [posPartVec_sub_self, euclideanNorm_eq_zero.mpr rfl, mul_zero, sub_zero] at hk
      exact hk
    linarith
  have hhigh_mem : centralUpperBound L rSample rhoSample ∈ F_D := by
    refine ⟨isLIMF_mono (subset_univ X) (centralUpperBound_isLIMF hL rSample rhoSample),
      fun j ↦ ?_⟩
    ext i
    have h1 : rhoSample j i ≤ centralUpperBound L rSample rhoSample (rSample j) i := by
      rw [← hinterp j]
      exact le_centralUpperBound_of_isMonotone_isVecLipschitz
        hX_inf hrS hmono hLip hinterp (hrS j) i
    have h2 : centralUpperBound L rSample rhoSample (rSample j) i ≤ rhoSample j i := by
      have hk := Finset.inf'_le (fun k ↦ rhoSample k i +
        L i * euclideanNorm (posPartVec (rSample j - rSample k))) (Finset.mem_univ j)
      rw [posPartVec_sub_self, euclideanNorm_eq_zero.mpr rfl, mul_zero, add_zero] at hk
      exact hk
    linarith
  have h_err_bdd : ∀ f ∈ F_D, ∀ h ∈ S_D,
      BddAbove {d : ℝ | ∃ r ∈ X, ∃ i : Fin M, d = |f r i - h r i|} := by
    intro f hf h hh
    have hf_cont : ContinuousOn f X := ((isLIMF_def X L f).mp hf.1).1
    by_cases hM : M = 0
    · subst hM
      refine ⟨0, ?_⟩
      rintro d ⟨_, _, i, _⟩
      exact Fin.elim0 i
    · have hM_ne : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
      let φ : (Fin N → ℝ) → ℝ := fun r ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |f r i - h r i|)
      have hφ_cont : ContinuousOn φ X := by
        refine ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_
        exact ((continuous_apply i).comp_continuousOn hf_cont).sub
          ((continuous_apply i).comp_continuousOn hh.1) |>.abs
      obtain ⟨B, hB⟩ := hX_comp.bddAbove_image hφ_cont
      refine ⟨B, ?_⟩
      rintro d ⟨r, hr, i, rfl⟩
      exact le_trans (Finset.le_sup' (fun j ↦ |f r j - h r j|) (Finset.mem_univ i))
        (hB ⟨r, hr, rfl⟩)
  have h_worst_bdd : ∀ h ∈ S_D,
      BddAbove {e : ℝ | ∃ f ∈ F_D, e = chebyshevErrorOn X f h} := by
    intro h hh
    let B₀ := max (chebyshevErrorOn X (centralLowerBound L rSample rhoSample) h)
      (chebyshevErrorOn X (centralUpperBound L rSample rhoSample) h)
    refine ⟨B₀, ?_⟩
    rintro e ⟨f, hf, rfl⟩
    have hf_limf := (isLIMF_def X L f).mp hf.1
    obtain ⟨r₀, hr₀⟩ := hX_ne
    by_cases hM : M = 0
    · subst hM
      rw [chebyshevErrorOn_fin0]
      have hlow0 : chebyshevErrorOn X (centralLowerBound L rSample rhoSample) h = 0 :=
        chebyshevErrorOn_fin0 X _ h
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [chebyshevErrorOn]
      have hM_ne : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
      obtain ⟨i₀⟩ := hM_ne
      have hne_set : {d : ℝ | ∃ r ∈ X, ∃ i : Fin M, d = |f r i - h r i|}.Nonempty :=
        ⟨|f r₀ i₀ - h r₀ i₀|, r₀, hr₀, i₀, rfl⟩
      refine csSup_le hne_set ?_
      rintro d ⟨r, hr, i, rfl⟩
      have hl := centralLowerBound_le_of_isMonotone_isVecLipschitz
        hX_inf hrS hf_limf.2.1 hf_limf.2.2 hf.2 hr i
      have hu := le_centralUpperBound_of_isMonotone_isVecLipschitz
        hX_inf hrS hf_limf.2.1 hf_limf.2.2 hf.2 hr i
      have hdiff_le : |f r i - h r i| ≤
          max (|centralLowerBound L rSample rhoSample r i - h r i|)
            (|centralUpperBound L rSample rhoSample r i - h r i|) := by
        rw [abs_le]
        constructor
        · have h1 : -|centralLowerBound L rSample rhoSample r i - h r i| ≤
              centralLowerBound L rSample rhoSample r i - h r i := neg_abs_le _
          have h2 : |centralLowerBound L rSample rhoSample r i - h r i| ≤
              max (|centralLowerBound L rSample rhoSample r i - h r i|)
                (|centralUpperBound L rSample rhoSample r i - h r i|) := le_max_left _ _
          linarith
        · have h1 : centralUpperBound L rSample rhoSample r i - h r i ≤
              |centralUpperBound L rSample rhoSample r i - h r i| := le_abs_self _
          have h2 : |centralUpperBound L rSample rhoSample r i - h r i| ≤
              max (|centralLowerBound L rSample rhoSample r i - h r i|)
                (|centralUpperBound L rSample rhoSample r i - h r i|) := le_max_right _ _
          linarith
      refine le_trans hdiff_le (max_le ?_ ?_)
      · refine le_trans ?_ (le_max_left _ _)
        exact le_csSup (h_err_bdd _ hlow_mem h hh) ⟨r, hr, i, rfl⟩
      · refine le_trans ?_ (le_max_right _ _)
        exact le_csSup (h_err_bdd _ hhigh_mem h hh) ⟨r, hr, i, rfl⟩
  rw [worstCaseError]
  refine csSup_le
    ⟨chebyshevErrorOn X (centralLowerBound L rSample rhoSample) gStar,
      centralLowerBound L rSample rhoSample, hlow_mem, rfl⟩ ?_
  rintro e ⟨f, hf, rfl⟩
  have hf_limf := (isLIMF_def X L f).mp hf.1
  obtain ⟨r₀, hr₀⟩ := hX_ne
  by_cases hM : M = 0
  · subst hM
    rw [chebyshevErrorOn_fin0]
    have hlow0 : chebyshevErrorOn X (centralLowerBound L rSample rhoSample) g = 0 :=
      chebyshevErrorOn_fin0 X _ g
    calc (0 : ℝ) = chebyshevErrorOn X (centralLowerBound L rSample rhoSample) g := hlow0.symm
      _ ≤ worstCaseError X F_D g :=
        le_csSup (h_worst_bdd g hg) ⟨centralLowerBound L rSample rhoSample, hlow_mem, rfl⟩
  · rw [chebyshevErrorOn]
    have hM_ne : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
    obtain ⟨i₀⟩ := hM_ne
    have hne_set : {d : ℝ | ∃ r ∈ X, ∃ i : Fin M, d = |f r i - gStar r i|}.Nonempty :=
      ⟨|f r₀ i₀ - gStar r₀ i₀|, r₀, hr₀, i₀, rfl⟩
    refine csSup_le hne_set ?_
    rintro d ⟨r, hr, i, rfl⟩
    have hl := centralLowerBound_le_of_isMonotone_isVecLipschitz
      hX_inf hrS hf_limf.2.1 hf_limf.2.2 hf.2 hr i
    have hu := le_centralUpperBound_of_isMonotone_isVecLipschitz
      hX_inf hrS hf_limf.2.1 hf_limf.2.2 hf.2 hr i
    have hmid : |f r i - gStar r i| ≤
        (centralUpperBound L rSample rhoSample r i -
          centralLowerBound L rSample rhoSample r i) / 2 := by
      simp only [gStar, centralInterpolant]
      rw [abs_le]
      constructor <;> linarith
    have hgap : (centralUpperBound L rSample rhoSample r i -
        centralLowerBound L rSample rhoSample r i) / 2 ≤
        max (|centralUpperBound L rSample rhoSample r i - g r i|)
          (|centralLowerBound L rSample rhoSample r i - g r i|) := by
      have h1 : centralUpperBound L rSample rhoSample r i - g r i ≤
          |centralUpperBound L rSample rhoSample r i - g r i| := le_abs_self _
      have h2 : g r i - centralLowerBound L rSample rhoSample r i ≤
          |centralLowerBound L rSample rhoSample r i - g r i| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have hm1 : |centralUpperBound L rSample rhoSample r i - g r i| ≤
          max (|centralUpperBound L rSample rhoSample r i - g r i|)
            (|centralLowerBound L rSample rhoSample r i - g r i|) := le_max_left _ _
      have hm2 : |centralLowerBound L rSample rhoSample r i - g r i| ≤
          max (|centralUpperBound L rSample rhoSample r i - g r i|)
            (|centralLowerBound L rSample rhoSample r i - g r i|) := le_max_right _ _
      linarith
    refine le_trans (le_trans hmid hgap) (max_le ?_ ?_)
    · exact le_trans (le_csSup (h_err_bdd _ hhigh_mem g hg) ⟨r, hr, i, rfl⟩)
        (le_csSup (h_worst_bdd g hg) ⟨centralUpperBound L rSample rhoSample, hhigh_mem, rfl⟩)
    · exact le_trans (le_csSup (h_err_bdd _ hlow_mem g hg) ⟨r, hr, i, rfl⟩)
        (le_csSup (h_worst_bdd g hg) ⟨centralLowerBound L rSample rhoSample, hlow_mem, rfl⟩)

/-- End-to-end minimax optimality, shape preservation, and sample interpolation of
`centralInterpolant` for the cell-load mapping `net.implicitLoad` on `net.feasibleRateRegion`. -/
theorem LoadCouplingNetwork.implicitLoad_minimaxOptimal {M N : ℕ} (net : LoadCouplingNetwork M N)
    {ι : Type*} [Fintype ι] [Nonempty ι] {L : Fin M → ℝ}
    (hLIMF : IsLIMF net.feasibleRateRegion L net.implicitLoad)
    {rSample : ι → (Fin N → ℝ)} (hrS : ∀ k, rSample k ∈ net.feasibleRateRegion)
    {rhoSample : ι → (Fin M → ℝ)} (hinterp : ∀ k, net.implicitLoad (rSample k) = rhoSample k) :
    IsMinimaxOptimalApprox net.feasibleRateRegion
      {f | IsLIMF net.feasibleRateRegion L f ∧ ∀ k, f (rSample k) = rhoSample k}
      {g | ContinuousOn g net.feasibleRateRegion ∧ ∀ k, g (rSample k) = rhoSample k}
      (centralInterpolant L rSample rhoSample) ∧
    IsLIMF net.feasibleRateRegion L (centralInterpolant L rSample rhoSample) ∧
    ∀ j, centralInterpolant L rSample rhoSample (rSample j) = rhoSample j := by
  rcases (isLIMF_def _ _ _).mp hLIMF with ⟨_, hmono, hlip⟩
  have hL : ∀ i, 0 ≤ L i := ((isVecLipschitzOnSet_def _ _ _).mp hlip).1
  exact ⟨centralInterpolant_minimaxOptimal net.feasibleRateRegion
      net.feasibleRateRegion_nonempty net.isCompact_feasibleRateRegion
      (fun _ hx _ hy ↦ net.inf_mem_feasibleRateRegion hx hy) rSample hrS rhoSample
      hmono hlip hinterp,
    centralInterpolant_isLIMF net.feasibleRateRegion hL rSample rhoSample,
    centralInterpolant_interpolates
      (fun _ hx _ hy ↦ net.inf_mem_feasibleRateRegion hx hy) hrS hmono hlip hinterp⟩

/-- Concrete `LoadCouplingNetwork 1 1` witness showing that both the unclipped central lower bound
`centralLowerBound` and Beliakov's central interpolant `centralInterpolant` can become strictly
negative on `net.feasibleRateRegion` even when `fStar : ℛ → ℒ` is `IsLIMF net.feasibleRateRegion L`
and `L 0` is the exact least Lipschitz constant of `fStar` on `net.feasibleRateRegion`. -/
theorem exists_centralLowerBound_neg_on_feasibleRateRegion :
    ∃ (net : LoadCouplingNetwork 1 1) (L : Fin 1 → ℝ)
      (fStar : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (rSample : Fin 1 → (Fin 1 → ℝ)) (rhoSample : Fin 1 → (Fin 1 → ℝ))
      (r : Fin 1 → ℝ),
      IsLIMF net.feasibleRateRegion L fStar ∧
      (∀ x ∈ net.feasibleRateRegion, fStar x ∈ net.feasibleLoadSet) ∧
      (∀ L' : Fin 1 → ℝ, IsVecLipschitzOnSet net.feasibleRateRegion L' fStar → L 0 ≤ L' 0) ∧
      rSample 0 ∈ net.feasibleRateRegion ∧
      rhoSample 0 = fStar (rSample 0) ∧
      rhoSample 0 ∈ net.feasibleLoadSet ∧
      r ∈ net.feasibleRateRegion ∧
      centralLowerBound L rSample rhoSample r 0 < 0 ∧
      centralInterpolant L rSample rhoSample r 0 < 0 := by
  let net : LoadCouplingNetwork 1 1 := {
    power := fun _ ↦ 1
    power_pos := fun _ ↦ zero_lt_one
    gain := fun _ _ ↦ 1
    gain_pos := fun _ _ ↦ zero_lt_one
    noise := 1
    noise_pos := zero_lt_one
    numBlocks := 1
    numBlocks_pos := Nat.zero_lt_one
    bandwidth := 1
    bandwidth_pos := zero_lt_one
    usersOf := fun _ ↦ {0}
    usersOf_nonempty := fun _ ↦ Finset.singleton_nonempty 0
    user_served := fun j ↦ ⟨0, by fin_cases j; simp⟩
    rMin := fun _ ↦ 1 / 4
    rMin_pos := fun _ ↦ by norm_num
    rhoMin := fun _ ↦ 1 / 4
    rhoMin_pos := fun _ ↦ by norm_num
    rhoMin_le_one := fun _ ↦ by norm_num
    rMin_induces_rhoMin := by
      intro i
      fin_cases i
      dsimp only
      simp only [Fin.zero_eta, Fin.isValue]
      have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
      rw [herase, Finset.sum_empty, Finset.sum_singleton]
      rw [show (1 : ℝ) + 1 * 1 / (0 + 1) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
      norm_num
  }
  have hsinr : ∀ rho : Fin 1 → ℝ, net.sinr rho 0 0 = 1 := by
    intro rho
    simp [LoadCouplingNetwork.sinr_def, net]
  have hload : ∀ (rho : Fin 1 → ℝ) (x : Fin 1 → ℝ), net.loadMap rho x = x := by
    intro rho x
    ext i
    fin_cases i
    change net.loadMap rho x 0 = x 0
    have hu : net.usersOf 0 = {0} := rfl
    rw [LoadCouplingNetwork.loadMap_def, hu, Finset.sum_singleton, hsinr rho,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    norm_num [net]
  have hfeas_of_mem : ∀ c : ℝ, 1 / 4 ≤ c → c ≤ 1 →
      (fun _ : Fin 1 ↦ c) ∈ net.feasibleRateRegion := by
    intro c hlo hhi
    rw [LoadCouplingNetwork.feasibleRateRegion_def]
    refine ⟨fun _ ↦ by linarith, fun _ ↦ hlo, fun _ ↦ c, fun _ ↦ by linarith, ?_,
      fun _ ↦ hlo, fun _ ↦ hhi⟩
    rw [LoadCouplingNetwork.interferenceMap_def, hload]
  have hload_of_mem : ∀ c : ℝ, 1 / 4 ≤ c → c ≤ 1 →
      (fun _ : Fin 1 ↦ c) ∈ net.feasibleLoadSet := by
    intro c hlo hhi
    rw [LoadCouplingNetwork.feasibleLoadSet_def]
    refine ⟨fun _ ↦ by linarith, fun _ ↦ c, hfeas_of_mem c hlo hhi, fun _ ↦ hlo, ?_,
      fun _ ↦ hhi⟩
    rw [LoadCouplingNetwork.interferenceMap_def, hload]
  let L : Fin 1 → ℝ := fun _ ↦ 2
  let fStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun x _ ↦ max (1 / 4) (1 / 4 + 2 * (x 0 - 3 / 4))
  let rSample : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 3 / 4
  let rhoSample : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1 / 4
  let r : Fin 1 → ℝ := fun _ ↦ 1 / 4
  have hrS_feas : rSample 0 ∈ net.feasibleRateRegion :=
    hfeas_of_mem (3 / 4) (by norm_num) (by norm_num)
  have hr_feas : r ∈ net.feasibleRateRegion :=
    hfeas_of_mem (1 / 4) (by norm_num) (by norm_num)
  have hr1_feas : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ net.feasibleRateRegion :=
    hfeas_of_mem 1 (by norm_num) (by norm_num)
  have hx_le_one : ∀ x ∈ net.feasibleRateRegion, x 0 ≤ 1 := by
    intro x hx
    rw [LoadCouplingNetwork.feasibleRateRegion_def] at hx
    rcases hx with ⟨_, _, rho, _, hfix, _, hle1⟩
    rw [LoadCouplingNetwork.interferenceMap_def, hload] at hfix
    have h0 := congr_fun hfix 0
    linarith [hle1 0]
  have hfStar_maps : ∀ x ∈ net.feasibleRateRegion, fStar x ∈ net.feasibleLoadSet := by
    intro x hx
    have hx1 := hx_le_one x hx
    have hlo : (1 / 4 : ℝ) ≤ max (1 / 4) (1 / 4 + 2 * (x 0 - 3 / 4)) := le_max_left _ _
    have hhi : max (1 / 4) (1 / 4 + 2 * (x 0 - 3 / 4)) ≤ 1 :=
      max_le (by norm_num) (by linarith)
    have heq : fStar x = fun _ ↦ max (1 / 4) (1 / 4 + 2 * (x 0 - 3 / 4)) := rfl
    rw [heq]
    exact hload_of_mem _ hlo hhi
  have hLIMF : IsLIMF net.feasibleRateRegion L fStar := by
    rw [isLIMF_def]
    refine ⟨?_, ?_, ?_⟩
    · refine (continuous_pi fun _ ↦ ?_).continuousOn
      exact continuous_const.max
        (continuous_const.add (continuous_const.mul ((continuous_apply 0).sub continuous_const)))
    · rw [isMonotoneOnSet_def]
      intro x _ y _ hxy i
      fin_cases i
      exact max_le_max_left (1 / 4) (by linarith [hxy 0])
    · rw [isVecLipschitzOnSet_def]
      refine ⟨fun _ ↦ by norm_num [L], fun i x _ y _ ↦ ?_⟩
      fin_cases i
      have hmax : |fStar x 0 - fStar y 0| ≤ 2 * |x 0 - y 0| := by
        simp only [fStar]
        rw [abs_sub_le_iff]
        constructor
        · refine sub_le_iff_le_add'.mpr (max_le ?_ ?_)
          · linarith [le_max_left (1 / 4 : ℝ) (1 / 4 + 2 * (y 0 - 3 / 4)), abs_nonneg (x 0 - y 0)]
          · linarith [le_max_right (1 / 4 : ℝ) (1 / 4 + 2 * (y 0 - 3 / 4)), le_abs_self (x 0 - y 0)]
        · refine sub_le_iff_le_add'.mpr (max_le ?_ ?_)
          · linarith [le_max_left (1 / 4 : ℝ) (1 / 4 + 2 * (x 0 - 3 / 4)), abs_nonneg (x 0 - y 0)]
          · linarith [le_max_right (1 / 4 : ℝ) (1 / 4 + 2 * (x 0 - 3 / 4)), neg_abs_le (x 0 - y 0)]
      have h2 : |x 0 - y 0| ≤ euclideanNorm (x - y) := by
        have hsup := norm_le_pi_norm (x - y) 0
        rw [Pi.sub_apply, Real.norm_eq_abs] at hsup
        exact hsup.trans (supNorm_le_euclideanNorm (x - y))
      change |fStar x 0 - fStar y 0| ≤ 2 * euclideanNorm (x - y)
      linarith
  have hleast : ∀ L' : Fin 1 → ℝ,
      IsVecLipschitzOnSet net.feasibleRateRegion L' fStar → L 0 ≤ L' 0 := by
    intro L' hLip'
    have hbound := ((isVecLipschitzOnSet_def _ _ _).mp hLip').2 0
      (fun _ ↦ 1) hr1_feas (rSample 0) hrS_feas
    have hf1 : fStar (fun _ ↦ 1) 0 = 3 / 4 := by
      simp only [fStar]
      norm_num
    have hfS : fStar (rSample 0) 0 = 1 / 4 := by
      simp only [fStar, rSample]
      norm_num
    have hnorm : euclideanNorm ((fun _ : Fin 1 ↦ (1 : ℝ)) - rSample 0) = 1 / 4 := by
      have hsq : euclideanNorm ((fun _ : Fin 1 ↦ (1 : ℝ)) - rSample 0) ^ 2 = (1 / 4) ^ 2 := by
        rw [euclideanNorm_sq]
        simp [rSample]
        norm_num
      nlinarith [euclideanNorm_nonneg ((fun _ : Fin 1 ↦ (1 : ℝ)) - rSample 0)]
    rw [hf1, hfS, hnorm] at hbound
    norm_num [L] at hbound ⊢
    linarith
  have hrhoS_eq : rhoSample 0 = fStar (rSample 0) := by
    ext i
    fin_cases i
    simp only [rhoSample, fStar, rSample]
    norm_num
  have hrhoS_mem : rhoSample 0 ∈ net.feasibleLoadSet := by
    rw [hrhoS_eq]
    exact hfStar_maps (rSample 0) hrS_feas
  refine ⟨net, L, fStar, rSample, rhoSample, r, hLIMF, hfStar_maps, hleast, hrS_feas,
    hrhoS_eq, hrhoS_mem, hr_feas, ?_⟩
  have hnorm_low : euclideanNorm (posPartVec (rSample 0 - r)) = 1 / 2 := by
    have hsq : euclideanNorm (posPartVec (rSample 0 - r)) ^ 2 = (1 / 2) ^ 2 := by
      rw [euclideanNorm_sq]
      simp [posPartVec_apply, rSample, r]
      norm_num
    nlinarith [euclideanNorm_nonneg (posPartVec (rSample 0 - r))]
  have hnorm_high : euclideanNorm (posPartVec (r - rSample 0)) = 0 := by
    have hzero : posPartVec (r - rSample 0) = 0 := by
      ext j
      fin_cases j
      simp only [posPartVec_apply, Pi.sub_apply, Pi.zero_apply, r, rSample]
      norm_num
    rw [hzero, euclideanNorm_eq_zero.mpr rfl]
  have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hlow_val : centralLowerBound L rSample rhoSample r 0 = -3 / 4 := by
    simp only [centralLowerBound, huniv1, Finset.sup'_singleton, hnorm_low, rhoSample, L]
    norm_num
  have hhigh_val : centralUpperBound L rSample rhoSample r 0 = 1 / 4 := by
    simp only [centralUpperBound, huniv1, Finset.inf'_singleton, hnorm_high, rhoSample, L]
    norm_num
  constructor
  · linarith
  · simp only [centralInterpolant, hlow_val, hhigh_val]
    norm_num

/-! ### Uncertainty Reduction from Monotonicity Prior Knowledge -/

/-- Lower bound `η_l^i(r) = max_k {ρ_i^k - L_i ‖r^k - r‖}` without monotonicity. -/
noncomputable def lipschitzLowerBound {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦
    rhoSample k i - L i * euclideanNorm (rSample k - r)

/-- Upper bound `η_u^i(r) = min_k {ρ_i^k + L_i ‖r - r^k‖}` without monotonicity. -/
noncomputable def lipschitzUpperBound {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦
    rhoSample k i + L i * euclideanNorm (r - rSample k)

/-- Magnitude of uncertainty `U_mon(r) = |σ_u^i(r) - σ_l^i(r)| / 2` with monotonicity. -/
noncomputable def monotoneUncertainty {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) : ℝ :=
  |centralUpperBound L rSample rhoSample r i - centralLowerBound L rSample rhoSample r i| / 2

/-- Magnitude of uncertainty `U(r) = |η_u^i(r) - η_l^i(r)| / 2` without monotonicity. -/
noncomputable def lipschitzUncertainty {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) : ℝ :=
  |lipschitzUpperBound L rSample rhoSample r i - lipschitzLowerBound L rSample rhoSample r i| / 2

private lemma lipschitzLowerBound_le_centralLowerBound {N M : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] {L : Fin M → ℝ} (hL : ∀ i, 0 ≤ L i)
    (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) :
    lipschitzLowerBound L rSample rhoSample r i ≤ centralLowerBound L rSample rhoSample r i := by
  rw [lipschitzLowerBound, centralLowerBound, Finset.sup'_le_iff]
  intro k _
  refine le_trans ?_ (Finset.le_sup' (fun m ↦ rhoSample m i -
    L i * euclideanNorm (posPartVec (rSample m - r))) (Finset.mem_univ k))
  have hnorm := euclideanNorm_posPartVec_le (rSample k - r)
  nlinarith [hL i]

private lemma centralUpperBound_le_lipschitzUpperBound {N M : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] {L : Fin M → ℝ} (hL : ∀ i, 0 ≤ L i)
    (rSample : ι → (Fin N → ℝ)) (rhoSample : ι → (Fin M → ℝ))
    (r : Fin N → ℝ) (i : Fin M) :
    centralUpperBound L rSample rhoSample r i ≤ lipschitzUpperBound L rSample rhoSample r i := by
  rw [centralUpperBound, lipschitzUpperBound, Finset.le_inf'_iff]
  intro k _
  refine le_trans (Finset.inf'_le (fun m ↦ rhoSample m i +
    L i * euclideanNorm (posPartVec (r - rSample m))) (Finset.mem_univ k)) ?_
  have hnorm := euclideanNorm_posPartVec_le (r - rSample k)
  nlinarith [hL i]

/-- Incorporating monotonicity never increases the worst-case uncertainty magnitude on any
componentwise meet-closed domain `X`: `monotoneUncertainty ≤ lipschitzUncertainty`. -/
theorem proposition_three_le {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Set (Fin N → ℝ)} (hX_inf : ∀ u ∈ X, ∀ v ∈ X, u ⊓ v ∈ X)
    {L : Fin M → ℝ} {rSample : ι → (Fin N → ℝ)} (hrS : ∀ k, rSample k ∈ X)
    {rhoSample : ι → (Fin M → ℝ)} {fStar : (Fin N → ℝ) → (Fin M → ℝ)}
    (hmono : IsMonotoneOnSet X fStar) (hLip : IsVecLipschitzOnSet X L fStar)
    (hinterp : ∀ k, fStar (rSample k) = rhoSample k) {r : Fin N → ℝ} (hr : r ∈ X) (i : Fin M) :
    monotoneUncertainty L rSample rhoSample r i ≤ lipschitzUncertainty L rSample rhoSample r i := by
  have hL := ((isVecLipschitzOnSet_def X L fStar).mp hLip).1
  have h1 := centralLowerBound_le_of_isMonotone_isVecLipschitz
    hX_inf hrS hmono hLip hinterp hr i
  have h2 := le_centralUpperBound_of_isMonotone_isVecLipschitz
    hX_inf hrS hmono hLip hinterp hr i
  have h3 := lipschitzLowerBound_le_centralLowerBound hL rSample rhoSample r i
  have h4 := centralUpperBound_le_lipschitzUpperBound hL rSample rhoSample r i
  simp only [monotoneUncertainty, lipschitzUncertainty]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

/-- Strict uncertainty reduction `monotoneUncertainty < lipschitzUncertainty` on any componentwise
meet-closed domain `X` for `0 < L i` whenever either order dominance condition `r ≤ rSample kStar`
(at a lower-bound maximizer `kStar`) or `rSample jStar ≤ r` (at an upper-bound minimizer `jStar`)
fails. -/
theorem proposition_three_lt {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Set (Fin N → ℝ)} (hX_inf : ∀ u ∈ X, ∀ v ∈ X, u ⊓ v ∈ X)
    {L : Fin M → ℝ} {rSample : ι → (Fin N → ℝ)} (hrS : ∀ k, rSample k ∈ X)
    {rhoSample : ι → (Fin M → ℝ)} {fStar : (Fin N → ℝ) → (Fin M → ℝ)}
    (hmono : IsMonotoneOnSet X fStar) (hLip : IsVecLipschitzOnSet X L fStar)
    (hinterp : ∀ k, fStar (rSample k) = rhoSample k)
    {r : Fin N → ℝ} (hr : r ∈ X) {i : Fin M} (hLi : 0 < L i)
    (hviol :
      (∃ kStar : ι,
        (∀ k, rhoSample k i - L i * euclideanNorm (rSample k - r) ≤
          rhoSample kStar i - L i * euclideanNorm (rSample kStar - r)) ∧
        ¬ (r ≤ rSample kStar)) ∨
      (∃ jStar : ι,
        (∀ j, rhoSample jStar i + L i * euclideanNorm (r - rSample jStar) ≤
          rhoSample j i + L i * euclideanNorm (r - rSample j)) ∧
        ¬ (rSample jStar ≤ r))) :
    monotoneUncertainty L rSample rhoSample r i < lipschitzUncertainty L rSample rhoSample r i := by
  have hL := ((isVecLipschitzOnSet_def X L fStar).mp hLip).1
  have h1 := centralLowerBound_le_of_isMonotone_isVecLipschitz
    hX_inf hrS hmono hLip hinterp hr i
  have h2 := le_centralUpperBound_of_isMonotone_isVecLipschitz
    hX_inf hrS hmono hLip hinterp hr i
  have h3 := lipschitzLowerBound_le_centralLowerBound hL rSample rhoSample r i
  have h4 := centralUpperBound_le_lipschitzUpperBound hL rSample rhoSample r i
  simp only [monotoneUncertainty, lipschitzUncertainty]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  rcases hviol with ⟨kStar, hkMax, hkNotGe⟩ | ⟨jStar, hjMin, hjNotLe⟩
  · have hcoord : ∃ m : Fin N, (rSample kStar - r) m < 0 := by
      by_contra hall
      push Not at hall
      exact hkNotGe fun m ↦ sub_nonneg.mp (hall m)
    have hlt_norm := euclideanNorm_posPartVec_lt hcoord
    have heq_eta : lipschitzLowerBound L rSample rhoSample r i =
        rhoSample kStar i - L i * euclideanNorm (rSample kStar - r) := by
      refine le_antisymm ?_ (Finset.le_sup' (fun k ↦ rhoSample k i -
        L i * euclideanNorm (rSample k - r)) (Finset.mem_univ kStar))
      rw [lipschitzLowerBound, Finset.sup'_le_iff]
      intro k _
      exact hkMax k
    have hlt_low : lipschitzLowerBound L rSample rhoSample r i <
        centralLowerBound L rSample rhoSample r i := by
      rw [heq_eta]
      have hk : rhoSample kStar i - L i * euclideanNorm (posPartVec (rSample kStar - r)) ≤
          centralLowerBound L rSample rhoSample r i :=
        Finset.le_sup' (fun k ↦ rhoSample k i -
          L i * euclideanNorm (posPartVec (rSample k - r))) (Finset.mem_univ kStar)
      have hmul : L i * euclideanNorm (posPartVec (rSample kStar - r)) <
          L i * euclideanNorm (rSample kStar - r) := mul_lt_mul_of_pos_left hlt_norm hLi
      linarith
    linarith
  · have hcoord : ∃ m : Fin N, (r - rSample jStar) m < 0 := by
      by_contra hall
      push Not at hall
      exact hjNotLe fun m ↦ sub_nonneg.mp (hall m)
    have hlt_norm := euclideanNorm_posPartVec_lt hcoord
    have heq_eta : lipschitzUpperBound L rSample rhoSample r i =
        rhoSample jStar i + L i * euclideanNorm (r - rSample jStar) := by
      refine le_antisymm (Finset.inf'_le (fun j ↦ rhoSample j i +
        L i * euclideanNorm (r - rSample j)) (Finset.mem_univ jStar)) ?_
      rw [lipschitzUpperBound, Finset.le_inf'_iff]
      intro j _
      exact hjMin j
    have hlt_high : centralUpperBound L rSample rhoSample r i <
        lipschitzUpperBound L rSample rhoSample r i := by
      rw [heq_eta]
      have hj : centralUpperBound L rSample rhoSample r i ≤
          rhoSample jStar i + L i * euclideanNorm (posPartVec (r - rSample jStar)) :=
        Finset.inf'_le (fun j ↦ rhoSample j i +
          L i * euclideanNorm (posPartVec (r - rSample j))) (Finset.mem_univ jStar)
      have hmul : L i * euclideanNorm (posPartVec (r - rSample jStar)) <
          L i * euclideanNorm (r - rSample jStar) := mul_lt_mul_of_pos_left hlt_norm hLi
      linarith
    linarith

/-- End-to-end weak uncertainty reduction `monotoneUncertainty ≤ lipschitzUncertainty` for samples
generated by `net.implicitLoad` on `net.feasibleRateRegion`. -/
theorem LoadCouplingNetwork.implicitLoad_proposition_three_le {M N : ℕ}
    (net : LoadCouplingNetwork M N) {ι : Type*} [Fintype ι] [Nonempty ι] {L : Fin M → ℝ}
    (hLIMF : IsLIMF net.feasibleRateRegion L net.implicitLoad)
    {rSample : ι → (Fin N → ℝ)} (hrS : ∀ k, rSample k ∈ net.feasibleRateRegion)
    {rhoSample : ι → (Fin M → ℝ)} (hinterp : ∀ k, net.implicitLoad (rSample k) = rhoSample k)
    {r : Fin N → ℝ} (hr : r ∈ net.feasibleRateRegion) (i : Fin M) :
    monotoneUncertainty L rSample rhoSample r i ≤ lipschitzUncertainty L rSample rhoSample r i := by
  rcases (isLIMF_def _ _ _).mp hLIMF with ⟨_, hmono, hlip⟩
  exact proposition_three_le
    (fun _ hx _ hy ↦ net.inf_mem_feasibleRateRegion hx hy) hrS hmono hlip hinterp hr i

/-- End-to-end strict uncertainty reduction `monotoneUncertainty < lipschitzUncertainty` for samples
generated by `net.implicitLoad` on `net.feasibleRateRegion`. -/
theorem LoadCouplingNetwork.implicitLoad_proposition_three_lt {M N : ℕ}
    (net : LoadCouplingNetwork M N) {ι : Type*} [Fintype ι] [Nonempty ι] {L : Fin M → ℝ}
    (hLIMF : IsLIMF net.feasibleRateRegion L net.implicitLoad)
    {rSample : ι → (Fin N → ℝ)} (hrS : ∀ k, rSample k ∈ net.feasibleRateRegion)
    {rhoSample : ι → (Fin M → ℝ)} (hinterp : ∀ k, net.implicitLoad (rSample k) = rhoSample k)
    {r : Fin N → ℝ} (hr : r ∈ net.feasibleRateRegion) {i : Fin M} (hLi : 0 < L i)
    (hviol :
      (∃ kStar : ι,
        (∀ k, rhoSample k i - L i * euclideanNorm (rSample k - r) ≤
          rhoSample kStar i - L i * euclideanNorm (rSample kStar - r)) ∧
        ¬ (r ≤ rSample kStar)) ∨
      (∃ jStar : ι,
        (∀ j, rhoSample jStar i + L i * euclideanNorm (r - rSample jStar) ≤
          rhoSample j i + L i * euclideanNorm (r - rSample j)) ∧
        ¬ (rSample jStar ≤ r))) :
    monotoneUncertainty L rSample rhoSample r i < lipschitzUncertainty L rSample rhoSample r i := by
  rcases (isLIMF_def _ _ _).mp hLIMF with ⟨_, hmono, hlip⟩
  exact proposition_three_lt
    (fun _ hx _ hy ↦ net.inf_mem_feasibleRateRegion hx hy) hrS hmono hlip hinterp hr hLi hviol

/-- Concrete coupled two-cell, two-user `LoadCouplingNetwork 2 2` witness demonstrating joint
satisfiability of minimax optimality and strict uncertainty reduction (`monotoneUncertainty <
lipschitzUncertainty`) for `fStar = net.implicitLoad` on `net.feasibleRateRegion`. -/
theorem exists_coupled_minimax_and_strict_uncertainty_fin2 :
    ∃ (net : LoadCouplingNetwork 2 2) (L : Fin 2 → ℝ)
      (rSample : Fin 1 → (Fin 2 → ℝ)) (rhoSample : Fin 1 → (Fin 2 → ℝ))
      (r : Fin 2 → ℝ),
      IsLIMF net.feasibleRateRegion L net.implicitLoad ∧
      (∀ i, 0 < L i) ∧
      (∀ k, rSample k ∈ net.feasibleRateRegion) ∧
      (∀ k, net.implicitLoad (rSample k) = rhoSample k) ∧
      r ∈ net.feasibleRateRegion ∧
      r ∉ Set.range rSample ∧
      IsMinimaxOptimalApprox net.feasibleRateRegion
        {f | IsLIMF net.feasibleRateRegion L f ∧ ∀ k, f (rSample k) = rhoSample k}
        {g | ContinuousOn g net.feasibleRateRegion ∧ ∀ k, g (rSample k) = rhoSample k}
        (centralInterpolant L rSample rhoSample) ∧
      ∀ i : Fin 2,
        monotoneUncertainty L rSample rhoSample r i <
          lipschitzUncertainty L rSample rhoSample r i := by
  obtain ⟨net, hbox, _⟩ := exists_nonempty_feasibleRateRegion_fin2
  obtain ⟨L₀, hLIMF₀⟩ := net.exists_isLIMF_implicitLoad
  rcases (isLIMF_def _ _ _).mp hLIMF₀ with ⟨hcont₀, hmono₀, hlip₀⟩
  rcases (isVecLipschitzOnSet_def _ _ _).mp hlip₀ with ⟨hL₀_nn, hL₀_bound⟩
  let L : Fin 2 → ℝ := fun i ↦ L₀ i + 1
  have hL_pos : ∀ i, 0 < L i := fun i ↦ by linarith [hL₀_nn i]
  have hLIMF : IsLIMF net.feasibleRateRegion L net.implicitLoad := by
    rw [isLIMF_def]
    refine ⟨hcont₀, hmono₀, ?_⟩
    rw [isVecLipschitzOnSet_def]
    refine ⟨fun i ↦ (hL_pos i).le, fun i x hx y hy ↦ ?_⟩
    have hb := hL₀_bound i x hx y hy
    have hnn := euclideanNorm_nonneg (x - y)
    dsimp only [L]
    nlinarith
  let rSample : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 2 / 3]
  let rhoSample : Fin 1 → (Fin 2 → ℝ) := fun k ↦ net.implicitLoad (rSample k)
  let r : Fin 2 → ℝ := ![2 / 3, 1]
  have hrS : ∀ k, rSample k ∈ net.feasibleRateRegion := by
    intro k
    refine hbox ⟨?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num [rSample]
    · intro j
      fin_cases j <;> norm_num [rSample]
  have hr : r ∈ net.feasibleRateRegion := by
    refine hbox ⟨?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num [r]
    · intro j
      fin_cases j <;> norm_num [r]
  have hinterp : ∀ k, net.implicitLoad (rSample k) = rhoSample k := fun _ ↦ rfl
  have hr_not_mem : r ∉ Set.range rSample := by
    rintro ⟨k, hk⟩
    have h0 := congr_fun hk 0
    simp [rSample, r] at h0
    norm_num at h0
  have hminimax := (net.implicitLoad_minimaxOptimal hLIMF hrS hinterp).1
  refine ⟨net, L, rSample, rhoSample, r, hLIMF, hL_pos, hrS, hinterp, hr, hr_not_mem,
    hminimax, fun i ↦ ?_⟩
  refine net.implicitLoad_proposition_three_lt hLIMF hrS hinterp hr (hL_pos i) (Or.inl ⟨0, ?_, ?_⟩)
  · intro k
    fin_cases k
    exact le_rfl
  · intro hle
    have h1 := hle 1
    simp [rSample, r] at h1
    norm_num at h1

/-- Boundary witness in `ℝ^2` on a genuine `LoadCouplingNetwork 1 2` showing that when `L 0 = 0`,
`monotoneUncertainty` equals `lipschitzUncertainty` even when `r ∈ net.feasibleRateRegion` with
`r ∉ Set.range rSample` is incomparable with `rSample 0 ∈ net.feasibleRateRegion`. -/
theorem exists_proposition_three_eq_of_lipschitz_zero :
    ∃ (net : LoadCouplingNetwork 1 2)
      (rSample : Fin 1 → (Fin 2 → ℝ)) (rhoSample : Fin 1 → (Fin 1 → ℝ))
      (fStar : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (r : Fin 2 → ℝ),
      IsLIMF net.feasibleRateRegion (fun _ ↦ 0) fStar ∧
      (∀ x ∈ net.feasibleRateRegion, fStar x ∈ net.feasibleLoadSet) ∧
      rSample 0 ∈ net.feasibleRateRegion ∧
      rhoSample 0 = fStar (rSample 0) ∧
      r ∈ net.feasibleRateRegion ∧
      r ∉ Set.range rSample ∧
      ¬ (r ≤ rSample 0) ∧ ¬ (rSample 0 ≤ r) ∧
      monotoneUncertainty (fun _ : Fin 1 ↦ (0 : ℝ)) rSample rhoSample r 0 =
        lipschitzUncertainty (fun _ : Fin 1 ↦ (0 : ℝ)) rSample rhoSample r 0 := by
  let net : LoadCouplingNetwork 1 2 := {
    power := fun _ ↦ 1
    power_pos := fun _ ↦ zero_lt_one
    gain := fun _ _ ↦ 1
    gain_pos := fun _ _ ↦ zero_lt_one
    noise := 1
    noise_pos := zero_lt_one
    numBlocks := 4
    numBlocks_pos := by norm_num
    bandwidth := 1
    bandwidth_pos := zero_lt_one
    usersOf := fun _ ↦ Finset.univ
    usersOf_nonempty := fun _ ↦ Finset.univ_nonempty
    user_served := fun j ↦ ⟨0, Finset.mem_univ j⟩
    rMin := fun _ ↦ 1
    rMin_pos := fun _ ↦ zero_lt_one
    rhoMin := fun _ ↦ 1 / 2
    rhoMin_pos := fun _ ↦ by norm_num
    rhoMin_le_one := fun _ ↦ by norm_num
    rMin_induces_rhoMin := by
      intro i
      fin_cases i
      dsimp only
      simp only [Fin.zero_eta, Fin.isValue]
      have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
      have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [herase, Finset.sum_empty, hu, Finset.sum_pair (by decide)]
      rw [show (1 : ℝ) + 1 * 1 / (0 + 1) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
      norm_num
  }
  have hsinr : ∀ (rho : Fin 1 → ℝ) (j : Fin 2), net.sinr rho 0 j = 1 := by
    intro rho j
    simp [LoadCouplingNetwork.sinr_def, net]
  have hload : ∀ (rho : Fin 1 → ℝ) (x : Fin 2 → ℝ),
      net.loadMap rho x = fun _ ↦ (x 0 + x 1) / 4 := by
    intro rho x
    ext i
    fin_cases i
    change net.loadMap rho x 0 = (x 0 + x 1) / 4
    have hu : net.usersOf 0 = {0, 1} := by decide
    rw [LoadCouplingNetwork.loadMap_def, hu, Finset.sum_pair (by decide),
      hsinr rho 0, hsinr rho 1, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.logb_self_eq_one one_lt_two]
    norm_num [net]
    ring
  let rSample : Fin 1 → (Fin 2 → ℝ) := fun _ j ↦ if j = 0 then 2 else 1
  let rhoSample : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 3 / 4
  let fStar : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 3 / 4
  let r : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
  have hrS_feas : rSample 0 ∈ net.feasibleRateRegion := by
    rw [LoadCouplingNetwork.feasibleRateRegion_def]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [rSample],
      fun j ↦ by fin_cases j <;> norm_num [net, rSample],
      rhoSample 0, fun _ ↦ by norm_num [rhoSample], ?_,
      fun _ ↦ by norm_num [net, rhoSample], fun _ ↦ by norm_num [rhoSample]⟩
    rw [LoadCouplingNetwork.interferenceMap_def, hload]
    ext i
    fin_cases i
    norm_num [rSample, rhoSample]
  have hr_feas : r ∈ net.feasibleRateRegion := by
    rw [LoadCouplingNetwork.feasibleRateRegion_def]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [r],
      fun j ↦ by fin_cases j <;> norm_num [net, r],
      rhoSample 0, fun _ ↦ by norm_num [rhoSample], ?_,
      fun _ ↦ by norm_num [net, rhoSample], fun _ ↦ by norm_num [rhoSample]⟩
    rw [LoadCouplingNetwork.interferenceMap_def, hload]
    ext i
    fin_cases i
    norm_num [r, rhoSample]
  have hrho_feas : rhoSample 0 ∈ net.feasibleLoadSet := by
    rw [LoadCouplingNetwork.feasibleLoadSet_def]
    refine ⟨fun _ ↦ by norm_num [rhoSample], rSample 0, hrS_feas,
      fun _ ↦ by norm_num [net, rhoSample], ?_, fun _ ↦ by norm_num [rhoSample]⟩
    rw [LoadCouplingNetwork.interferenceMap_def, hload]
    ext i
    fin_cases i
    norm_num [rSample, rhoSample]
  have hLIMF : IsLIMF net.feasibleRateRegion (fun _ ↦ 0) fStar := by
    rw [isLIMF_def]
    refine ⟨continuousOn_const, ?_, ?_⟩
    · rw [isMonotoneOnSet_def]
      intro _ _ _ _ _ _
      exact le_rfl
    · rw [isVecLipschitzOnSet_def]
      exact ⟨fun _ ↦ le_rfl, fun _ _ _ _ _ ↦ by simp [fStar]⟩
  refine ⟨net, rSample, rhoSample, fStar, r, hLIMF, fun _ _ ↦ hrho_feas,
    hrS_feas, rfl, hr_feas, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have h0 := congr_fun hk 0
    simp [rSample, r] at h0
  · intro hle
    have h1 := hle 1
    simp [rSample, r] at h1
  · intro hle
    have h0 := hle 0
    simp [rSample, r] at h0
  · simp [monotoneUncertainty, lipschitzUncertainty, centralLowerBound, centralUpperBound,
      lipschitzLowerBound, lipschitzUpperBound]

end Papers.arxiv_2103_11467
