module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giesl, Sigurdur Hafstein, Stefan
   Suhr, "Existence of complete Lyapunov functions with prescribed orbital derivative",
   arXiv:2107.00634 (v1), https://arxiv.org/abs/2107.00634. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.CompleteLyapunov.Basic
public import PaperLib.Dynamics.Flow.CompleteLyapunov.PlanarDipole
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Dynamics.Flow.CompleteLyapunov.Rescaling
import PaperLib.Dynamics.Flow.CompleteLyapunov.SuhrHafstein
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2107_00634.FlowBox
import Papers.arxiv_2107_00634.Modification
import Papers.arxiv_2107_00634.StepTwoPatch
import TauCeti.Analysis.Calculus.Gradient

/-!
# Existence of Complete Lyapunov Functions with Prescribed Orbital Derivative

This module proves the main theorem on the existence of complete $C^l$-Lyapunov functions with
prescribed negative orbital derivative on compact subsets off the chain-recurrent set on open
subsets $U \subseteq \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), together with its
finite-dimensional coordinate-free generalization, positive-rescaling transfer and Remark 2.11(a)
counterexample for incomplete vector fields, and a planar linear-contraction non-vacuity witness.

All results in this module, including the prescribed-orbital-derivative complete Lyapunov
existence theorems via `ODE.exists_completeLyapunovOn_of_isCompleteOn`
(`PaperLib.Dynamics.Flow.CompleteLyapunov.SuhrHafstein`), hold under standard Lean axioms:

1. **Smooth negative rate extension**: `exists_contDiffOn_neg_extension_eq_neg_one` extends
   $g : U_K \to (-\infty, 0)$ to $g_{\mathrm{ext}} \in C^l(U)$ agreeing with $g$ near $K$, equal
   to $-1$ outside compact $L \subseteq U \cap U_K$, and pinched in $[-a_2, -a_1] \subset
   (-\infty, 0)$ on $U$.
2. **Unit-rate complete $C^l$-Lyapunov**: `exists_completeLyapunovOn_orbitalDeriv_eq_neg_one_nhds`
   combines `ODE.exists_completeLyapunovOn_of_isCompleteOn`, `exists_flowBox_cover`, and
   `exists_modified_lyapunov_on_compact` to get $\dot{\overline{\tau}}_K \equiv -1$ near $K$.
3. **Prescribed orbital derivative**: `exists_completeLyapunovOn_prescribed_orbitalDeriv` (and
   `_nhds`, `_of_global_rate`, `_of_finiteDimensional`) uses the bounded rescaling
   $X_g = -(g_{\mathrm{ext}})^{-1} X$ (preserving $\mathcal{R}_X$ by
   `ODE.chainRecurrentSetOn_smul_eq_of_pos_bdd`) at unit rate and transports back to $X$.
4. **Incomplete vector fields and Remark 2.11(a) disproof**:
   `localFlow_smul_eq_on_open_of_eq_one`, `exists_rescaled_lyapunovOn_prescribed_orbitalDeriv`, and
   `exists_smooth_complete_rescaling_eq_one_nhds` establish the rescaled Lyapunov construction
   relative to $\mathcal{R}_{f X}$, while `not_chainRecurrentSetOn_smul_eq_of_planarDipole`
   refutes the source claim $\mathcal{R}_X = \mathcal{R}_{f X}$ for unbounded complete positive
   rescalings on `ODE.planarDipoleField`.
5. **Planar non-vacuity**: `linearContraction_prescribed_orbitalDeriv_nonvacuous` for $X(x) = -x$
   on $\mathbb{R}^2$, $K = \overline{B}((2, 0), 1/2)$, $g(p) = -(1 + \|p\|^2)$.

## Main declarations (`namespace Papers.arxiv_2107_00634`)

* `exists_contDiffOn_neg_extension_eq_neg_one`, `localFlow_smul_eq_on_open_of_eq_one`,
  `exists_smooth_complete_rescaling_eq_one_nhds`,
  `not_chainRecurrentSetOn_smul_eq_of_planarDipole`,
  `exists_completeLyapunovOn_orbitalDeriv_eq_neg_one_nhds`,
  `exists_completeLyapunovOn_prescribed_orbitalDeriv_nhds`,
  `exists_completeLyapunovOn_prescribed_orbitalDeriv`,
  `exists_completeLyapunovOn_prescribed_orbitalDeriv_of_global_rate`,
  `exists_completeLyapunovOn_prescribed_orbitalDeriv_of_finiteDimensional`,
  `exists_rescaled_lyapunovOn_prescribed_orbitalDeriv`,
  `linearContraction_prescribed_orbitalDeriv_nonvacuous`

## Source correspondence (`arXiv:2107.00634v1`)

* Section 2 (``), Theorem 2.10 (``, lines 246–255) & Section 3
  (``, lines 368–376): `exists_contDiffOn_neg_extension_eq_neg_one`,
  `exists_completeLyapunovOn_prescribed_orbitalDeriv_nhds`,
  `exists_completeLyapunovOn_prescribed_orbitalDeriv`,
  `exists_completeLyapunovOn_prescribed_orbitalDeriv_of_finiteDimensional`.
* Section 2 (``), Remark 2.11(a) (``, lines 259–267):
  `localFlow_smul_eq_on_open_of_eq_one`, `exists_rescaled_lyapunovOn_prescribed_orbitalDeriv`,
  `exists_smooth_complete_rescaling_eq_one_nhds`, and source-disproof
  `not_chainRecurrentSetOn_smul_eq_of_planarDipole`.
* Section 3 (``), Proposition 3.1 (``, lines 323–365):
  `exists_completeLyapunovOn_orbitalDeriv_eq_neg_one_nhds`.
* Section 4 (``, lines 685–686):
  `exists_completeLyapunovOn_prescribed_orbitalDeriv_of_global_rate`.

## Formalization Notes

* `arXiv:2107.00634v1`, Theorem 2.10 (``, lines 246–255) and Remark 2.11(a)
  (``, lines 259–267): Theorem 2.10 omits completeness of the local flow of $X$ from its
  hypotheses, relying on Remark 2.11(a), which claims that (i) for every continuous positive
  function $f : U \to (0, \infty)$ the chain-recurrent sets of $X$ and $f X$ coincide, and (ii)
  choosing a smooth complete positive rescaling $f$ with $f|_K \equiv 1$ satisfies
  $\mathcal{R}_X = \mathcal{R}_{f X}$ and reduces Theorem 2.10 to the complete vector field
  $f X$. Both claims fail when $X$ has finite-time blowup: for `ODE.planarDipoleField` on
  $\mathbb{R}^2$ and $K = \{(-1, 0)\} \subseteq \mathbb{R}^2 \setminus \mathcal{R}_X$, every
  $C^1$ positive complete rescaling $f$ yields $\mathcal{R}_{f X} = \mathbb{R}^2 \neq
  \mathcal{R}_X$ and $K \not\subseteq \mathbb{R}^2 \setminus \mathcal{R}_{f X}$
  (`not_chainRecurrentSetOn_smul_eq_of_planarDipole`), while $X$ admits no complete Lyapunov
  function (`not_exists_prescribed_lyapunov_planarDipole`). Contrast the sharp bounded-rescaling
  invariance `ODE.chainRecurrentSetOn_smul_eq_of_pos_bdd` (`0 < c₁ ≤ f ≤ c₂`), which holds in
  full generality. Requiring `ODE.IsCompleteOn U X` in
  `exists_completeLyapunovOn_prescribed_orbitalDeriv` (or stating the chain-recurrence and
  completeness clauses relative to $f X$ in `exists_rescaled_lyapunovOn_prescribed_orbitalDeriv`)
  restores the theorem.
-/

public section
noncomputable section

open Filter Function InnerProductSpace Metric Real Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2107_00634

/-! ### 1. Smooth Negative Rate Extension -/

section SmoothRateExtension

/-- Given an open set $U \subseteq \mathbb{R}^n$, compact $K \subseteq U$, an open neighborhood
$U_K$ of $K$, and a negative $C^l$ function $g : U_K \to (-\infty, 0)$, there exist an open
neighborhood $W_K$ of $K$, a compact set $L \subseteq U \cap U_K$, constants $0 < a_1 \le a_2$,
and a $C^l$ extension $g_{\mathrm{ext}} : \mathbb{R}^n \to \mathbb{R}$ on $U$ agreeing with $g$ on
$W_K$, equal to $-1$ on $U \setminus L$, and satisfying
$-a_2 \le g_{\mathrm{ext}}(x) \le -a_1$ for all $x \in U$. -/
theorem exists_contDiffOn_neg_extension_eq_neg_one {n : ℕ} {l : ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U)
    {U_K : Set (EuclideanSpace ℝ (Fin n))} (hUK : IsOpen U_K) (hK_UK : K ⊆ U_K)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiffOn ℝ l g U_K)
    (hg_neg : ∀ x ∈ U_K, g x < 0) :
    ∃ (W_K L : Set (EuclideanSpace ℝ (Fin n))) (a₁ a₂ : ℝ)
      (g_ext : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen W_K ∧ K ⊆ W_K ∧ W_K ⊆ L ∧ IsCompact L ∧ L ⊆ U ∩ U_K ∧
      0 < a₁ ∧ a₁ ≤ a₂ ∧ ContDiffOn ℝ l g_ext U ∧ EqOn g_ext g W_K ∧
      (∀ x ∈ U \ L, g_ext x = -1) ∧ ∀ x ∈ U, -a₂ ≤ g_ext x ∧ g_ext x ≤ -a₁ := by
  classical
  let O : Set (EuclideanSpace ℝ (Fin n)) := U ∩ U_K
  have hO : IsOpen O := hU.inter hUK
  have hKO : K ⊆ O := subset_inter hKU hK_UK
  have hex_rad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ closedBall x.1 r ⊆ O := by
    intro x
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp hO x.1 (hKO x.2)
    exact ⟨r' / 2, half_pos hr'_pos,
      (closedBall_subset_ball (half_lt_self hr'_pos)).trans hr'_sub⟩
  choose rx hrx_pos hrx_sub using hex_rad
  have hcov_all : K ⊆ ⋃ x : K, ball x.1 (rx x / 4) := by
    intro y hy
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self ?_⟩
    linarith [hrx_pos ⟨y, hy⟩]
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (rx x / 4))
    (fun _ ↦ isOpen_ball) hcov_all
  let W_K : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ F, ball x.1 (rx x / 4)
  let C₁ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ F, closedBall x.1 (rx x / 4)
  let W₂ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ F, ball x.1 (rx x / 2)
  let L : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ F, closedBall x.1 (rx x / 2)
  have hWK_open : IsOpen W_K := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hC₁_closed : IsClosed C₁ := isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
  have hW₂_open : IsOpen W₂ := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hL_compact : IsCompact L :=
    F.isCompact_biUnion fun x _ ↦ isCompact_closedBall x.1 (rx x / 2)
  have hWK_C₁ : W_K ⊆ C₁ := iUnion₂_mono fun _ _ ↦ ball_subset_closedBall
  have hC₁_W₂ : C₁ ⊆ W₂ :=
    iUnion₂_mono fun x _ ↦ closedBall_subset_ball (by linarith [hrx_pos x])
  have hW₂_L : W₂ ⊆ L := iUnion₂_mono fun _ _ ↦ ball_subset_closedBall
  have hWK_L : W_K ⊆ L := hWK_C₁.trans (hC₁_W₂.trans hW₂_L)
  have hL_O : L ⊆ O := iUnion₂_subset fun x _ ↦
    (closedBall_subset_closedBall (by linarith [hrx_pos x])).trans (hrx_sub x)
  obtain ⟨θ, hθ_cd, hθ_bds, hθ_supp, hθ_one⟩ :=
    exists_contDiff_ambient_cutoff hC₁_closed hW₂_open hC₁_W₂
  let g_ext : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ θ x * g x + (1 - θ x) * (-1)
  have hθ_cd_l : ContDiff ℝ l θ := hθ_cd.of_le (by exact_mod_cast (le_top : l ≤ ⊤))
  have hg_ext_eq : EqOn g_ext g W_K := by
    intro x hx
    have h1 : θ x = 1 := (hθ_one x).mp (hWK_C₁ hx)
    simp [g_ext, h1]
  have hg_ext_out : ∀ x ∈ U \ L, g_ext x = -1 := by
    intro x hx
    have hx_not_W₂ : x ∉ W₂ := fun h ↦ hx.2 (hW₂_L h)
    rw [← hθ_supp, Function.mem_support, not_not] at hx_not_W₂
    simp [g_ext, hx_not_W₂]
  have hcd_O : ContDiffOn ℝ l g_ext O :=
    (hθ_cd_l.contDiffOn.mul (hg_cd.mono inter_subset_right)).add
      ((contDiffOn_const.sub hθ_cd_l.contDiffOn).mul contDiffOn_const)
  have hopen_out : IsOpen (U \ L) := hU.sdiff hL_compact.isClosed
  have hcd_out : ContDiffOn ℝ l g_ext (U \ L) :=
    contDiffOn_const.congr fun x hx ↦ hg_ext_out x hx
  have hg_ext_cd : ContDiffOn ℝ l g_ext U := by
    intro x hxU
    by_cases hxL : x ∈ L
    · exact (hcd_O.contDiffAt (hO.mem_nhds (hL_O hxL))).contDiffWithinAt
    · exact (hcd_out.contDiffAt (hopen_out.mem_nhds ⟨hxU, hxL⟩)).contDiffWithinAt
  have hg_ext_neg_U : ∀ x ∈ U, g_ext x < 0 := by
    intro x hxU
    by_cases hxL : x ∈ L
    · have hgx : g x < 0 := hg_neg x (hL_O hxL).2
      obtain ⟨hθ0, hθ1⟩ := hθ_bds x
      rcases eq_or_lt_of_le hθ1 with h1 | hlt
      · simpa [g_ext, h1] using hgx
      · have hmul : θ x * g x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 hgx.le
        dsimp only [g_ext]
        linarith
    · rw [hg_ext_out x ⟨hxU, hxL⟩]; norm_num
  rcases L.eq_empty_or_nonempty with hL_empty | hL_ne
  · refine ⟨W_K, L, 1, 1, g_ext, hWK_open, hF_cov, hWK_L, hL_compact, hL_O,
      one_pos, le_rfl, hg_ext_cd, hg_ext_eq, hg_ext_out, fun x hxU ↦ ?_⟩
    rw [hg_ext_out x ⟨hxU, by simp [hL_empty]⟩]
    exact ⟨le_rfl, le_rfl⟩
  · have hcont_L : ContinuousOn g_ext L :=
      hg_ext_cd.continuousOn.mono (hL_O.trans inter_subset_left)
    obtain ⟨x_min, _, hxmin⟩ := hL_compact.exists_isMinOn hL_ne hcont_L
    obtain ⟨x_max, hxmax_L, hxmax⟩ := hL_compact.exists_isMaxOn hL_ne hcont_L
    let a₁ : ℝ := min 1 (-g_ext x_max)
    let a₂ : ℝ := max 1 (-g_ext x_min)
    refine ⟨W_K, L, a₁, a₂, g_ext, hWK_open, hF_cov, hWK_L, hL_compact, hL_O,
      lt_min one_pos (neg_pos.mpr (hg_ext_neg_U x_max (hL_O hxmax_L).1)),
      (min_le_left _ _).trans (le_max_left _ _), hg_ext_cd, hg_ext_eq, hg_ext_out, fun x hxU ↦ ?_⟩
    by_cases hxL : x ∈ L
    · exact ⟨by linarith [isMinOn_iff.mp hxmin x hxL, le_max_right 1 (-g_ext x_min)],
        by linarith [isMaxOn_iff.mp hxmax x hxL, min_le_right 1 (-g_ext x_max)]⟩
    · rw [hg_ext_out x ⟨hxU, hxL⟩]
      exact ⟨by linarith [le_max_left 1 (-g_ext x_min)],
        by linarith [min_le_left 1 (-g_ext x_max)]⟩

end SmoothRateExtension

/-! ### 2. Unit-Rate Complete Lyapunov Existence -/

section UnitRateExistence

/-- For any complete $C^l$ vector field $X$ ($1 \le l$) on an open set $U \subseteq \mathbb{R}^n$
and any compact subset $K \subseteq U \setminus \mathcal{R}_X$, there exist a complete
$C^l$-Lyapunov function $\overline{\tau}_K : \mathbb{R}^n \to \mathbb{R}$ and an open neighborhood
$U_{\mathrm{bar}} \subseteq U$ of $K$ such that $\dot{\overline{\tau}}_K \equiv -1$ on
$U_{\mathrm{bar}}$, $\dot{\overline{\tau}}_K < 0$ everywhere on $U \setminus \mathcal{R}_X$, and
$\{p \in U \mid \nabla \overline{\tau}_K(p) = 0\} = \mathcal{R}_X$. -/
theorem exists_completeLyapunovOn_orbitalDeriv_eq_neg_one_nhds {n : ℕ} {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKU : K ⊆ U \ ODE.chainRecurrentSetOn U X) :
    ∃ (τ_bar : EuclideanSpace ℝ (Fin n) → ℝ) (U_bar : Set (EuclideanSpace ℝ (Fin n))),
      ODE.IsCompleteLyapunovOn l U X τ_bar ∧
      IsOpen U_bar ∧ K ⊆ U_bar ∧ U_bar ⊆ U ∧
      (∀ p ∈ U_bar, Dynamics.orbitalDeriv X τ_bar p = -1) ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_bar p < 0) ∧
      {p ∈ U | gradient τ_bar p = 0} = ODE.chainRecurrentSetOn U X := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  obtain ⟨τ', -, hτ', -, -, hneg'⟩ :=
    ODE.exists_completeLyapunovOn_of_isCompleteOn n l hU hX1 hc
  obtain ⟨N, C, s, V, W, -, hτ, hneg, hs, hsec, hK_cov, hbound_cbox⟩ :=
    exists_flowBox_cover hl hU hX hc hK hKU hτ' hneg'
  obtain ⟨τ_bar, U_bar, hτ_bar, -, hU_open, hKU_bar, hU_sub, horb_bar, hneg_bar, hcrit⟩ :=
    exists_modified_lyapunov_on_compact hl hU hX hc hτ hneg hs
      (fun i ↦ (hsec i).1) (fun i ↦ (hsec i).2.1) (fun i ↦ (hsec i).2.2)
      hK_cov (orbitalDeriv_lt_on_flowBox_of_closedFlowBox hbound_cbox)
  exact ⟨τ_bar, U_bar, hτ_bar, hU_open, hKU_bar, hU_sub, horb_bar, hneg_bar, hcrit⟩

end UnitRateExistence

/-! ### 3. Complete Lyapunov Functions with Prescribed Orbital Derivative -/

section MainTheorem

/-- Neighborhood-equality form of the prescribed-orbital-derivative complete $C^l$-Lyapunov
theorem: for any complete $C^l$ vector field $X$ ($1 \le l$) on open $U \subseteq \mathbb{R}^n$,
compact $K \subseteq U \setminus \mathcal{R}_X$, open neighborhood $U_K$ of $K$, and negative
$C^l$ function $g : U_K \to (-\infty, 0)$, there exist a complete $C^l$-Lyapunov function
$\tau_K : \mathbb{R}^n \to \mathbb{R}$ and an open neighborhood $V_{\mathrm{eq}} \subseteq U \cap
U_K$ of $K$ such that $\dot{\tau}_K$ agrees with $g$ on $V_{\mathrm{eq}}$ (and hence on $K$),
$\dot{\tau}_K < 0$ everywhere on $U \setminus \mathcal{R}_X$, and
$\{p \in U \mid \nabla \tau_K(p) = 0\} = \mathcal{R}_X$. -/
theorem exists_completeLyapunovOn_prescribed_orbitalDeriv_nhds {n : ℕ} {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKU : K ⊆ U \ ODE.chainRecurrentSetOn U X)
    {U_K : Set (EuclideanSpace ℝ (Fin n))} (hUK : IsOpen U_K) (hK_UK : K ⊆ U_K)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiffOn ℝ l g U_K)
    (hg_neg : ∀ x ∈ U_K, g x < 0) :
    ∃ (τ_K : EuclideanSpace ℝ (Fin n) → ℝ) (V_eq : Set (EuclideanSpace ℝ (Fin n))),
      ODE.IsCompleteLyapunovOn l U X τ_K ∧
      IsOpen V_eq ∧ K ⊆ V_eq ∧ V_eq ⊆ U ∩ U_K ∧
      EqOn (Dynamics.orbitalDeriv X τ_K) g V_eq ∧ EqOn (Dynamics.orbitalDeriv X τ_K) g K ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_K p < 0) ∧
      {p ∈ U | gradient τ_K p = 0} = ODE.chainRecurrentSetOn U X := by
  obtain ⟨W_K, L, a₁, a₂, g_ext, hWK_open, hK_WK, hWK_L, -, hL_sub, ha₁_pos, ha₁₂,
      hg_ext_cd, hg_ext_eq, -, hg_ext_bds⟩ :=
    exists_contDiffOn_neg_extension_eq_neg_one hU hK (hKU.trans sdiff_subset)
      hUK hK_UK hg_cd hg_neg
  let μ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -(g_ext x)⁻¹
  let X_g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ μ x • X x
  have hc₁_pos : 0 < a₂⁻¹ := inv_pos.mpr (ha₁_pos.trans_le ha₁₂)
  have hg_ext_ne : ∀ x ∈ U, g_ext x ≠ 0 := fun x hx ↦ by linarith [(hg_ext_bds x hx).2]
  have hμ_cd : ContDiffOn ℝ l μ U := (hg_ext_cd.inv hg_ext_ne).neg
  have hμ_bds : ∀ x ∈ U, a₂⁻¹ ≤ μ x ∧ μ x ≤ a₁⁻¹ := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := hg_ext_bds x hx
    have h1 : a₂⁻¹ ≤ (-g_ext x)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have h2 : (-g_ext x)⁻¹ ≤ a₁⁻¹ := inv_anti₀ ha₁_pos (by linarith)
    simpa only [μ, inv_neg] using And.intro h1 h2
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hμ1 : ContDiffOn ℝ 1 μ U := hμ_cd.of_le (by exact_mod_cast hl)
  have hc_g : ODE.IsCompleteOn U X_g :=
    ODE.isCompleteOn_smul_of_pos_bdd hU hX1 hc hμ1 hc₁_pos hμ_bds
  have hR_eq : ODE.chainRecurrentSetOn U X_g = ODE.chainRecurrentSetOn U X :=
    ODE.chainRecurrentSetOn_smul_eq_of_pos_bdd hl hU hX hμ_cd hc₁_pos hμ_bds
  obtain ⟨τ_K, U_bar, hτ_K_g, hU_bar_open, hK_Ubar, _, horb_bar, hneg_g, hcrit_g⟩ :=
    exists_completeLyapunovOn_orbitalDeriv_eq_neg_one_nhds (X := X_g)
      hl hU (hμ_cd.smul hX) hc_g hK (hR_eq ▸ hKU)
  have hτ_K : ODE.IsCompleteLyapunovOn l U X τ_K :=
    (ODE.isCompleteLyapunovOn_smul_iff_of_pos_bdd hl hU hX hμ_cd hc₁_pos hμ_bds).mp hτ_K_g
  let V_eq : Set (EuclideanSpace ℝ (Fin n)) := U_bar ∩ W_K
  have hKV : K ⊆ V_eq := subset_inter hK_Ubar hK_WK
  have hV_sub : V_eq ⊆ U ∩ U_K := inter_subset_right.trans (hWK_L.trans hL_sub)
  have hEqOn_V : EqOn (Dynamics.orbitalDeriv X τ_K) g V_eq := by
    intro p hp
    have horb_smul : μ p * Dynamics.orbitalDeriv X τ_K p = -1 := by
      rw [← Dynamics.orbitalDeriv_smul]; exact horb_bar p hp.1
    have hμ_eq : μ p = -(g p)⁻¹ := by simp only [μ, hg_ext_eq hp.2]
    have hg_ne : g p ≠ 0 := (hg_neg p (hV_sub hp).2).ne
    rw [hμ_eq] at horb_smul
    field_simp [hg_ne] at horb_smul
    linarith
  refine ⟨τ_K, V_eq, hτ_K, hU_bar_open.inter hWK_open, hKV, hV_sub, hEqOn_V,
    hEqOn_V.mono hKV, ?_, hcrit_g.trans hR_eq⟩
  intro p hp
  have hsmul : Dynamics.orbitalDeriv (fun x ↦ μ x • X x) τ_K p < 0 := hneg_g p (hR_eq ▸ hp)
  rw [Dynamics.orbitalDeriv_smul] at hsmul
  nlinarith [hc₁_pos.trans_le (hμ_bds p hp.1).1]

/-- Existence of complete $C^l$-Lyapunov functions with prescribed orbital derivative: for every
open set $U \subseteq \mathbb{R}^n$, every complete $C^l$ vector field $X : \mathbb{R}^n \to
\mathbb{R}^n$ on $U$ ($1 \le l$), every compact set $K \subseteq U \setminus \mathcal{R}_X$, every
open neighborhood $U_K$ of $K$, and every $C^l$ function $g : U_K \to (-\infty, 0)$, there exists
a complete $C^l$-Lyapunov function $\tau_K : \mathbb{R}^n \to \mathbb{R}$ for $X$ on $U$ such that
$\dot{\tau}_K|_K \equiv g$, $\dot{\tau}_K < 0$ on $U \setminus \mathcal{R}_X$, and
$\{p \in U \mid \nabla \tau_K(p) = 0\} = \mathcal{R}_X$. -/
theorem exists_completeLyapunovOn_prescribed_orbitalDeriv {n : ℕ} {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKU : K ⊆ U \ ODE.chainRecurrentSetOn U X)
    {U_K : Set (EuclideanSpace ℝ (Fin n))} (hUK : IsOpen U_K) (hK_UK : K ⊆ U_K)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiffOn ℝ l g U_K)
    (hg_neg : ∀ x ∈ U_K, g x < 0) :
    ∃ τ_K : EuclideanSpace ℝ (Fin n) → ℝ,
      ODE.IsCompleteLyapunovOn l U X τ_K ∧
      EqOn (Dynamics.orbitalDeriv X τ_K) g K ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_K p < 0) ∧
      {p ∈ U | gradient τ_K p = 0} = ODE.chainRecurrentSetOn U X := by
  obtain ⟨τ_K, _, hτ_K, -, -, -, -, hEqOn_K, hneg, hcrit⟩ :=
    exists_completeLyapunovOn_prescribed_orbitalDeriv_nhds
      hl hU hX hc hK hKU hUK hK_UK hg_cd hg_neg
  exact ⟨τ_K, hτ_K, hEqOn_K, hneg, hcrit⟩

/-- Global-rate specialization of `exists_completeLyapunovOn_prescribed_orbitalDeriv`: when the
negative $C^l$ target rate $g : U \to (-\infty, 0)$ is defined on all of $U$, any compact subset
$K \subseteq U \setminus \mathcal{R}_X$ admits a complete $C^l$-Lyapunov function $\tau_K$ on $U$
with $\dot{\tau}_K|_K \equiv g$, $\dot{\tau}_K < 0$ on $U \setminus \mathcal{R}_X$, and critical
set $\mathcal{R}_X$. -/
theorem exists_completeLyapunovOn_prescribed_orbitalDeriv_of_global_rate {n : ℕ} {l : ℕ∞}
    (hl : 1 ≤ l) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKU : K ⊆ U \ ODE.chainRecurrentSetOn U X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiffOn ℝ l g U)
    (hg_neg : ∀ x ∈ U, g x < 0) :
    ∃ τ_K : EuclideanSpace ℝ (Fin n) → ℝ,
      ODE.IsCompleteLyapunovOn l U X τ_K ∧
      EqOn (Dynamics.orbitalDeriv X τ_K) g K ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_K p < 0) ∧
      {p ∈ U | gradient τ_K p = 0} = ODE.chainRecurrentSetOn U X :=
  exists_completeLyapunovOn_prescribed_orbitalDeriv hl hU hX hc hK hKU hU
    (hKU.trans sdiff_subset) hg_cd hg_neg

/-- Coordinate-free prescribed-orbital-derivative complete $C^l$-Lyapunov theorem on any
finite-dimensional real inner product space $E$: for every open subset $U \subseteq E$, every
complete $C^l$ vector field $X : E \to E$ on $U$ ($1 \le l$), every compact subset
$K \subseteq U \setminus \mathcal{R}_X$, every open neighborhood $U_K$ of $K$, and every negative
$C^l$ function $g : U_K \to (-\infty, 0)$, there exists a complete $C^l$-Lyapunov function
$\tau_K : E \to \mathbb{R}$ for $X$ on $U$ satisfying $\dot{\tau}_K|_K \equiv g$,
$\dot{\tau}_K < 0$ on $U \setminus \mathcal{R}_X$, and
$\{p \in U \mid \nabla \tau_K(p) = 0\} = \mathcal{R}_X$. -/
theorem exists_completeLyapunovOn_prescribed_orbitalDeriv_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {l : ℕ∞} (hl : 1 ≤ l) {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ l X U) (hc : ODE.IsCompleteOn U X)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U \ ODE.chainRecurrentSetOn U X)
    {U_K : Set E} (hUK : IsOpen U_K) (hK_UK : K ⊆ U_K)
    {g : E → ℝ} (hg_cd : ContDiffOn ℝ l g U_K) (hg_neg : ∀ x ∈ U_K, g x < 0) :
    ∃ τ_K : E → ℝ,
      ODE.IsCompleteLyapunovOn l U X τ_K ∧
      EqOn (Dynamics.orbitalDeriv X τ_K) g K ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_K p < 0) ∧
      {p ∈ U | gradient τ_K p = 0} = ODE.chainRecurrentSetOn U X := by
  let n : ℕ := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  let U' : Set (EuclideanSpace ℝ (Fin n)) := e.symm ⁻¹' U
  let X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ e (X (e.symm y))
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hU' : IsOpen U' := e.symm.continuous.isOpen_preimage U hU
  have hX' : ContDiffOn ℝ l X' U' :=
    e.contDiff.comp_contDiffOn (hX.comp e.symm.contDiff.contDiffOn fun _ hy ↦ hy)
  have hc' : ODE.IsCompleteOn U' X' :=
    (ODE.isCompleteOn_conj_linearIsometryEquiv_iff hU hX1 e).mpr hc
  have hR' : ODE.chainRecurrentSetOn U' X' = e.symm ⁻¹' ODE.chainRecurrentSetOn U X :=
    ODE.chainRecurrentSetOn_conj_linearIsometryEquiv hU hX1 e
  have hK'_sub : e '' K ⊆ U' \ ODE.chainRecurrentSetOn U' X' := by
    rintro _ ⟨p, hpK, rfl⟩
    refine ⟨by simpa [U'] using (hKU hpK).1, ?_⟩
    rw [hR']; simpa using (hKU hpK).2
  let U_K' : Set (EuclideanSpace ℝ (Fin n)) := e.symm ⁻¹' U_K
  have hUK' : IsOpen U_K' := e.symm.continuous.isOpen_preimage U_K hUK
  have hK_UK' : e '' K ⊆ U_K' := by rintro _ ⟨p, hpK, rfl⟩; simpa [U_K'] using hK_UK hpK
  let g' : EuclideanSpace ℝ (Fin n) → ℝ := g ∘ e.symm
  have hg'_cd : ContDiffOn ℝ l g' U_K' :=
    hg_cd.comp e.symm.contDiff.contDiffOn fun _ hy ↦ hy
  obtain ⟨τ', hτ', hEq', hneg', hcrit'⟩ :=
    exists_completeLyapunovOn_prescribed_orbitalDeriv hl hU' hX' hc'
      (hK.image e.continuous) hK'_sub hUK' hK_UK' hg'_cd fun y hy ↦ hg_neg (e.symm y) hy
  refine ⟨τ' ∘ e,
    (ODE.isCompleteLyapunovOn_comp_linearIsometryEquiv_iff hU hX1 e).mpr hτ', ?_, ?_, ?_⟩
  · intro p hpK
    rw [ODE.orbitalDeriv_comp_linearIsometryEquiv, hEq' (mem_image_of_mem e hpK)]
    simp [g']
  · intro p hp
    rw [ODE.orbitalDeriv_comp_linearIsometryEquiv]
    refine hneg' (e p) ⟨by simpa [U'] using hp.1, ?_⟩
    rw [hR']; simpa using hp.2
  · ext p
    simp only [mem_ofPred_eq, TauCeti.gradient_comp_linearIsometryEquiv_right,
      map_eq_zero_iff _ e.symm.injective]
    have hmem_iff : e p ∈ {y ∈ U' | gradient τ' y = 0} ↔
        p ∈ U ∧ gradient τ' (e p) = 0 := by simp [U']
    rw [← hmem_iff, hcrit', hR']
    simp

end MainTheorem

/-! ### 4. Complete Positive Rescaling and Incomplete Vector Fields -/

section RescaledIncompleteFields

/-- Local flow coincidence on regions where a $C^1$ scalar multiplier equals $1$: if $X$ and $\mu$
are $C^1$ on an open set $U \subseteq E$, $\mu \equiv 1$ on $W$, and the local flow of $X$ from
$p$ stays in $W$ over an open order-connected time interval $J \ni 0$, then for every $t \in J$
the rescaled field $\mu \cdot X$ is defined at $(t, p)$ and its local flow agrees with that of
$X$. -/
theorem localFlow_smul_eq_on_open_of_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U W : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {μ : E → ℝ} (hμ : ContDiffOn ℝ 1 μ U) (hμ_one : ∀ x ∈ W, μ x = 1)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    {p : E} (hJ_flow : ∀ s ∈ J, (s, p) ∈ ODE.localFlowDomain U X ∧ ODE.localFlow U X s p ∈ W)
    {t : ℝ} (ht : t ∈ J) :
    (t, p) ∈ ODE.localFlowDomain U (fun x ↦ μ x • X x) ∧
      ODE.localFlow U (fun x ↦ μ x • X x) t p = ODE.localFlow U X t p := by
  let δ : ℝ → E := fun s ↦ ODE.localFlow U X s p
  have hδ_sol : ∀ s ∈ J, δ s ∈ U ∧ HasDerivAt δ ((fun x ↦ μ x • X x) (δ s)) s := by
    intro s hs
    obtain ⟨hs_dom, hs_W⟩ := hJ_flow s hs
    refine ⟨ODE.localFlow_mem hs_dom, ?_⟩
    have hd := ODE.hasDerivAt_localFlow hU hX hs_dom
    simpa only [δ, hμ_one (ODE.localFlow U X s p) hs_W, one_smul] using hd
  obtain ⟨hdom, heq⟩ := ODE.subset_localFlowDomain_and_eqOn_of_solution
    hU (hμ.smul hX) hJ_open hJ_ord h0J (ODE.localFlow_zero U X p) hδ_sol
  exact ⟨hdom t ht, (heq ht).symm⟩

/-- Prescribed-orbital-derivative Lyapunov construction via a complete positive rescaling
(repaired relative to $\mathcal{R}_{f X}$): because unbounded positive rescalings of incomplete
vector fields need not preserve $\mathcal{R}_X$ (see
`not_chainRecurrentSetOn_smul_eq_of_planarDipole`, contrasting bounded-rescaling invariance
`ODE.chainRecurrentSetOn_smul_eq_of_pos_bdd`), for any $C^l$ vector field $X$ ($1 \le l$) on
open $U \subseteq \mathbb{R}^n$, any positive $C^l$ rescaling $f$ rendering $f \cdot X$ complete on
$U$ with $f|_K \equiv 1$ on a compact subset $K \subseteq U \setminus \mathcal{R}_{f X}$, and
any negative $C^l$ rate $g : U_K \to (-\infty, 0)$ on an open neighborhood $U_K$ of $K$, there
exists $\tau_K : \mathbb{R}^n \to \mathbb{R}$ which is simultaneously a complete $C^l$-Lyapunov
function for $f \cdot X$ and a $C^l$-Lyapunov function for $X$ satisfying $\dot{\tau}_K|_K \equiv
g$ along $X$, $\dot{\tau}_K < 0$ along $X$ on $U \setminus \mathcal{R}_{f X}$, and
$\{p \in U \mid \nabla \tau_K(p) = 0\} = \mathcal{R}_{f X}$. -/
theorem exists_rescaled_lyapunovOn_prescribed_orbitalDeriv {n : ℕ} {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiffOn ℝ l f U)
    (hf_pos : ∀ x ∈ U, 0 < f x) (hc_f : ODE.IsCompleteOn U (fun x ↦ f x • X x))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKU : K ⊆ U \ ODE.chainRecurrentSetOn U (fun x ↦ f x • X x))
    (hf_one : EqOn f 1 K)
    {U_K : Set (EuclideanSpace ℝ (Fin n))} (hUK : IsOpen U_K) (hK_UK : K ⊆ U_K)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiffOn ℝ l g U_K)
    (hg_neg : ∀ x ∈ U_K, g x < 0) :
    ∃ τ_K : EuclideanSpace ℝ (Fin n) → ℝ,
      ODE.IsCompleteLyapunovOn l U (fun x ↦ f x • X x) τ_K ∧
      ODE.IsLyapunovOn l U X τ_K ∧
      EqOn (Dynamics.orbitalDeriv X τ_K) g K ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U (fun x ↦ f x • X x),
        Dynamics.orbitalDeriv X τ_K p < 0) ∧
      {p ∈ U | gradient τ_K p = 0} =
        ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) := by
  obtain ⟨τ_K, hτ_cl, hEq_f, hneg_f, hcrit⟩ :=
    exists_completeLyapunovOn_prescribed_orbitalDeriv (X := fun x ↦ f x • X x)
      hl hU (hf_cd.smul hX) hc_f hK hKU hUK hK_UK hg_cd hg_neg
  have hτ_lyap : ODE.IsLyapunovOn l U X τ_K :=
    (ODE.isLyapunovOn_smul_iff_of_pos hf_pos).mp hτ_cl.isLyapunovOn
  refine ⟨τ_K, hτ_cl, hτ_lyap, ?_, ?_, hcrit⟩
  · intro p hpK
    have hsmul := hEq_f hpK
    rw [Dynamics.orbitalDeriv_smul, hf_one hpK, Pi.one_apply, one_mul] at hsmul
    exact hsmul
  · intro p hp
    have hsmul := hneg_f p hp
    rw [Dynamics.orbitalDeriv_smul] at hsmul
    nlinarith [hf_pos p hp.1]

/-- Existence of a smooth complete positive rescaling equal to $1$ near any compact subset: for
every open set $U \subseteq \mathbb{R}^n$, every compact subset $K \subseteq U$, and every $C^l$
vector field $X$ on $U$ ($1 \le l$), there exist a $C^\infty$ function $f : \mathbb{R}^n \to
\mathbb{R}$ taking values in $(0, 1]$ on $U$ and an open neighborhood $W \subseteq U$ of $K$ such
that $f|_W \equiv 1$, the rescaled vector field $f \cdot X$ is complete on $U$, and
$\mathcal{R}_{f X}$ is invariant under the global flow of $f \cdot X$. Note that when $X$ has
finite-time blowup, $\mathcal{R}_{f X}$ need not equal $\mathcal{R}_X$; see
`not_chainRecurrentSetOn_smul_eq_of_planarDipole` and contrast bounded-rescaling invariance
`ODE.chainRecurrentSetOn_smul_eq_of_pos_bdd`. -/
theorem exists_smooth_complete_rescaling_eq_one_nhds {n : ℕ} {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (W : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      (∀ x ∈ U, 0 < f x ∧ f x ≤ 1) ∧ EqOn f 1 W ∧
      ODE.IsCompleteOn U (fun x ↦ f x • X x) ∧
      (∀ p ∈ U, ∀ t : ℝ,
        ODE.localFlow U (fun x ↦ f x • X x) t p ∈
          ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) ↔
          p ∈ ODE.chainRecurrentSetOn U (fun x ↦ f x • X x)) := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  obtain ⟨f, W, hW_open, hKW, hWU, hf_cd, hf_bds, hf_one, hc_f⟩ :=
    ODE.exists_contDiffOn_pos_eq_one_nhds_isCompleteOn_smul hU hK hKU hX1
  refine ⟨f, W, hW_open, hKW, hWU, hf_cd, hf_bds, hf_one, hc_f, fun p hpU t ↦
    ODE.localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn hU
      ((hf_cd.of_le (by simp)).smul hX1) hc_f t hpU⟩

/-- Counterexample refuting Remark 2.11(a) (`arXiv:2107.00634v1`, lines 259–267): on
$U = \mathbb{R}^2$ with the smooth incomplete vector field $X = \mathrm{planarDipoleField}$ and
compact $K = \{(-1, 0)\} \subseteq U \setminus \mathcal{R}_X$, *every* $C^1$ positive function
$f : \mathbb{R}^2 \to (0, \infty)$ rendering $f \cdot X$ complete satisfies
$\mathcal{R}_{f X} = \mathbb{R}^2 \neq \mathcal{R}_X$ and
$K \not\subseteq U \setminus \mathcal{R}_{f X}$; in particular, a smooth complete positive
rescaling $f$ equal to $1$ near $K$ violates both $\mathcal{R}_{f X} = \mathcal{R}_X$ and
$K \subseteq U \setminus \mathcal{R}_{f X}$. Contrast `ODE.chainRecurrentSetOn_smul_eq_of_pos_bdd`
for bounded positive rescalings. -/
theorem not_chainRecurrentSetOn_smul_eq_of_planarDipole :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ODE.planarDipoleField
    let p_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (0 : ℝ)]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {p_neg}
    IsOpen U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) X U ∧
      IsCompact K ∧
      K ⊆ U \ ODE.chainRecurrentSetOn U X ∧
      (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffOn ℝ 1 f U →
        (∀ x ∈ U, 0 < f x) →
        ODE.IsCompleteOn U (fun x ↦ f x • X x) →
        ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) = Set.univ ∧
          ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) ≠ ODE.chainRecurrentSetOn U X ∧
          ¬ K ⊆ U \ ODE.chainRecurrentSetOn U (fun x ↦ f x • X x)) ∧
      ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (W : Set (EuclideanSpace ℝ (Fin 2))),
        IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
        (∀ x ∈ U, 0 < f x ∧ f x ≤ 1) ∧ EqOn f 1 W ∧
        ODE.IsCompleteOn U (fun x ↦ f x • X x) ∧
        ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) ≠ ODE.chainRecurrentSetOn U X ∧
        ¬ K ⊆ U \ ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) := by
  intro U X p_neg K
  have hK_sub : K ⊆ U \ ODE.chainRecurrentSetOn U X :=
    singleton_subset_iff.mpr ⟨mem_univ _, ODE.notMem_chainRecurrentSetOn_planarDipoleField⟩
  have hall : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ 1 f U → (∀ x ∈ U, 0 < f x) →
      ODE.IsCompleteOn U (fun x ↦ f x • X x) →
      ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) = Set.univ ∧
        ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) ≠ ODE.chainRecurrentSetOn U X ∧
        ¬ K ⊆ U \ ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) := by
    intro f hf_cd hf_pos hc_f
    have hRuniv : ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) = Set.univ :=
      ODE.chainRecurrentSetOn_smul_planarDipoleField_eq_univ_of_isCompleteOn hf_cd
        (fun x ↦ hf_pos x (mem_univ x)) hc_f
    have hRne : ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) ≠ ODE.chainRecurrentSetOn U X := by
      intro heq
      have hpR : p_neg ∈ ODE.chainRecurrentSetOn U X := by
        rw [← heq, hRuniv]; exact mem_univ p_neg
      exact ODE.notMem_chainRecurrentSetOn_planarDipoleField hpR
    have hK_not_sub : ¬ K ⊆ U \ ODE.chainRecurrentSetOn U (fun x ↦ f x • X x) := by
      intro hsub
      have hp_diff := hsub (mem_singleton p_neg)
      rw [hRuniv] at hp_diff
      exact hp_diff.2 (mem_univ p_neg)
    exact ⟨hRuniv, hRne, hK_not_sub⟩
  obtain ⟨f, W, hW_open, hKW, hWU, hf_cd, hf_bds, hf_one, hc_f, -⟩ :=
    exists_smooth_complete_rescaling_eq_one_nhds (le_top : (1 : ℕ∞) ≤ ⊤)
      isOpen_univ isCompact_singleton (subset_univ K) (ODE.contDiffOn_planarDipoleField Set.univ)
  obtain ⟨-, hRne, hK_not_sub⟩ :=
    hall f (hf_cd.of_le (by simp)) (fun x hx ↦ (hf_bds x hx).1) hc_f
  exact ⟨isOpen_univ, ODE.contDiffOn_planarDipoleField Set.univ, isCompact_singleton, hK_sub, hall,
    f, W, hW_open, hKW, hWU, hf_cd, hf_bds, hf_one, hc_f, hRne, hK_not_sub⟩

end RescaledIncompleteFields

/-! ### 5. Planar Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity of `exists_completeLyapunovOn_prescribed_orbitalDeriv` on $\mathbb{R}^2$
(`n = 2`): for the smooth complete planar linear contraction $X(x) = -x$ on $U = \mathbb{R}^2$
with nonempty chain-recurrent set $\mathcal{R}_X = \{0\}$, the nonempty compact disk
$K = \overline{B}((2, 0), 1/2) \subseteq \mathbb{R}^2 \setminus \{0\}$, and the non-constant
smooth negative rate $g(p) = -(1 + \|p\|^2)$, all hypotheses hold jointly and yield a smooth
complete Lyapunov function $\tau_K : \mathbb{R}^2 \to \mathbb{R}$ strictly decreasing off $\{0\}$
with $\nabla \tau_K(0) = 0$, $\dot{\tau}_K|_K \equiv g$, and $\dot{\tau}_K(2, 0) = -5$. -/
theorem linearContraction_prescribed_orbitalDeriv_nonvacuous :
    let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, (0 : ℝ)]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall p₀ (1 / 2)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -(1 + ‖p‖ ^ 2)
    ODE.IsCompleteOn Set.univ X ∧ ODE.chainRecurrentSetOn Set.univ X = {0} ∧
      K.Nonempty ∧ IsCompact K ∧ K ⊆ Set.univ \ ODE.chainRecurrentSetOn Set.univ X ∧
      ∃ τ_K : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) τ_K ∧ ODE.IsCompleteLyapunovOn (⊤ : ℕ∞) Set.univ X τ_K ∧
        EqOn (Dynamics.orbitalDeriv X τ_K) g K ∧
        (∀ p : EuclideanSpace ℝ (Fin 2), p ≠ 0 → Dynamics.orbitalDeriv X τ_K p < 0) ∧
        gradient τ_K 0 = 0 ∧ Dynamics.orbitalDeriv X τ_K p₀ = -5 := by
  intro X p₀ K g
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X Set.univ := contDiff_id.neg.contDiffOn
  have hc : ODE.IsCompleteOn Set.univ X := ODE.isCompleteOn_linear_contraction
  have hR : ODE.chainRecurrentSetOn Set.univ X = {0} :=
    ODE.chainRecurrentSetOn_linear_contraction
  have hp₀K : p₀ ∈ K := mem_closedBall_self (by norm_num)
  have hK_compact : IsCompact K := isCompact_closedBall p₀ (1 / 2)
  have hK_sub : K ⊆ Set.univ \ ODE.chainRecurrentSetOn Set.univ X := by
    rw [hR]
    intro q hq
    refine ⟨mem_univ q, ?_⟩
    rw [mem_singleton_iff]
    rintro rfl
    rw [mem_closedBall, dist_zero_left] at hq
    have hc0 : |p₀ 0| ≤ ‖p₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p₀ 0
    have hp₀0 : p₀ 0 = 2 := by simp [p₀]
    rw [hp₀0, abs_of_pos two_pos] at hc0
    linarith
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g Set.univ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).neg.contDiffOn
  have hg_neg : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), g p < 0 :=
    fun p _ ↦ by dsimp only [g]; linarith [sq_nonneg ‖p‖]
  obtain ⟨τ_K, hτ_K, hEq_K, hneg, hcrit⟩ :=
    exists_completeLyapunovOn_prescribed_orbitalDeriv (le_top : (1 : ℕ∞) ≤ ⊤)
      isOpen_univ hX_cd hc hK_compact hK_sub isOpen_univ (subset_univ K) hg_cd hg_neg
  have hgrad0 : gradient τ_K 0 = 0 := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        {p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) | gradient τ_K p = 0} := by
      rw [hcrit, hR]; exact mem_singleton 0
    exact h0_mem.2
  have hp₀_norm_sq : ‖p₀‖ ^ 2 = 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [p₀]; norm_num
  have horb_p₀ : Dynamics.orbitalDeriv X τ_K p₀ = -5 := by
    rw [hEq_K hp₀K]; dsimp only [g]; linarith [hp₀_norm_sq]
  refine ⟨hc, hR, ⟨p₀, hp₀K⟩, hK_compact, hK_sub, τ_K,
    contDiffOn_univ.mp hτ_K.contDiffOn, hτ_K, hEq_K, fun p hp0 ↦ ?_, hgrad0, horb_p₀⟩
  exact hneg p (by rw [hR]; exact ⟨mem_univ p, hp0⟩)

end NonVacuity

end Papers.arxiv_2107_00634
