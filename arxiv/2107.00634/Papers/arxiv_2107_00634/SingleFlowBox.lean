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
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2107_00634.FlowBox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Papers.arxiv_2107_00634.StepTwoPatch

/-!
# Single-Flow-Box Modification of Complete Lyapunov Functions

This module formalizes the four-step single-flow-box modification of a complete $C^l$-Lyapunov
function ($1 \le l$) on an open subset $U \subseteq \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`)
under standard Lean axioms:

Given a complete $C^l$ vector field $X$ on open $U \subseteq \mathbb{R}^n$, a complete
$C^l$-Lyapunov function $\tau$ with $\dot{\tau}_X < 0$ on $U \setminus \mathcal{R}_X$, a closed
subset $M \subseteq U \setminus \mathcal{R}_X$ on an open neighborhood $U_M \subseteq U$ of which
$\dot{\tau}_X \equiv -1$, nested transverse level sections $\overline{V_s} \subseteq W_s$, and
$k \ge 1$ such that $\dot{\tau}_X \le -k - 3$ (or $< -k - 3$) on
$\Phi([k, k + 1] \times \overline{W_s})$, we perform the four-step interpolation in flow-box
coordinates `(flowBoxTime, flowBoxProj)`:

* **Step 1**: lower time-collar interpolation $\tau_1$ on $[-3/2, -5/4]$;
* **Step 2**: finite partition-of-unity gluing $\tau_2$ of local implicit-function level-set
  patches `exists_step2_local_patch_coords` preserving $\dot{\tau}_2 = -1$ near
  $M \cup \overline{\mathcal{V}_{s, 1}}$;
* **Step 3**: upper time-collar interpolation $\tau_3$ on
  $[k + 1 - 2\varepsilon, k + 1 - \varepsilon]$ via the uniform gap $\tau < \tau_2$ at $k + 1$;
* **Step 4**: transverse boundary cutoff $\nu_2$ equal to $1$ near $\overline{V_s}$ and compactly
  supported in $W_s$, producing a complete $C^l$-Lyapunov function $\tilde{\tau}$ agreeing with
  $\tau$ outside $\mathcal{W}_{s, k + 1}$ with $\dot{\tilde{\tau}}_X \equiv -1$ on an open
  neighborhood of $\overline{\mathcal{V}_{s, 1}} \cup M$ and $\dot{\tilde{\tau}}_X < 0$ on
  $U \setminus \mathcal{R}_X$.

## Main declarations

* `Papers.arxiv_2107_00634.exists_modified_lyapunov_single_flowBox_coords`
* `Papers.arxiv_2107_00634.exists_modified_lyapunov_single_flowBox`

## Source correspondence

* Source preprint: `arXiv:2107.00634v1`, Section 3 (``), Lemma `\ref{L1}` and its
  four-step proof (lines 380–395, 443–677, Figures `\ref{fig1}`–`\ref{fig4}`):
  `exists_modified_lyapunov_single_flowBox_coords` and `exists_modified_lyapunov_single_flowBox`.

## Formalization Notes

* `arXiv:2107.00634v1`, Lemma 3.2 (``, lines 380–395) and Prelude (lines 445–448): the
  proof of Lemma 3.2 opens by stating that $\mathcal{R}_X$ is the set of critical points of $\tau$
  so that $\Phi : [-(k+1), k+1] \times \overline{W_s} \to \overline{\mathcal{W}_{s, k+1}}$ is a
  $C^l$-diffeomorphism, and uses $\dot{\tau} < 0$ across the flow box in Steps 1–4 and to deduce
  Proposition 3.1(iii). Under Definitions 2.5 and 2.7, $\tau$ may have inflection critical points
  off $\mathcal{R}_X$ (see `exists_isCompleteLyapunovOn_orbitalDeriv_eq_zero` and
  `not_exists_modified_lyapunov_criticalSet_cubicDrift`); including
  `∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0` makes this hypothesis
  explicit and preserves it inductively.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Metric Real Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2107_00634

/-! ### Four-step single-flow-box modification -/

section SingleFlowBox

variable {n : ℕ}

/-- Coordinate-parameterized single-flow-box modification: given transverse level sections
$\overline{V} \subseteq W$ of a reference $C^l$ function $\tau_0$ with $\dot{\tau}_0 < 0$ on
$U \setminus \mathcal{R}_X$, and a complete $C^l$-Lyapunov function $\tau$ ($1 \le l$) satisfying
$\dot{\tau}_X \le -k - 3$ on $\Phi([k, k + 1] \times \overline{W})$ and $\dot{\tau}_X = -1$ on an
open neighborhood $U_M$ of a closed set $M$, constructs a complete $C^l$-Lyapunov function
$\tilde{\tau}$ agreeing with $\tau$ outside `flowBox U X W (k + 1)` with
$\dot{\tilde{\tau}}_X = -1$ on an open neighborhood of `closedFlowBox U X V 1 ∪ M` and
$\dot{\tilde{\tau}}_X < 0$ on $U \setminus \mathcal{R}_X$. -/
theorem exists_modified_lyapunov_single_flowBox_coords {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ₀ τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ₀_cd : ContDiffOn ℝ l τ₀ U)
    (hneg₀ : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ₀ p < 0)
    (hτ : ODE.IsCompleteLyapunovOn l U X τ)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {M U_M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed ((Subtype.val : ↥(U \ ODE.chainRecurrentSetOn U X) →
      EuclideanSpace ℝ (Fin n)) ⁻¹' M))
    (hU_M_open : IsOpen U_M) (hMU_M : M ⊆ U_M) (hU_M_U : U_M ⊆ U)
    (hU_M_orb : ∀ p ∈ U_M, Dynamics.orbitalDeriv X τ p = -1)
    {s : ℝ} {V W : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsLevelSection U X τ₀ s V) (hW : IsLevelSection U X τ₀ s W)
    (hVW : closure V ⊆ W) {k : ℕ} (hk : 1 ≤ k)
    (hbound : ∀ p ∈
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2) ''
        (Icc (k : ℝ) ((k : ℝ) + 1) ×ˢ closure W),
      Dynamics.orbitalDeriv X τ p ≤ -(k : ℝ) - 3) :
    ∃ (τ_tilde : EuclideanSpace ℝ (Fin n) → ℝ) (U_tilde : Set (EuclideanSpace ℝ (Fin n))),
      ODE.IsCompleteLyapunovOn l U X τ_tilde ∧
      EqOn τ_tilde τ (U \ flowBox U X W ((k : ℝ) + 1)) ∧
      IsOpen U_tilde ∧
      closedFlowBox U X V 1 ∪ M ⊆ U_tilde ∧
      U_tilde ⊆ U ∧
      (∀ p ∈ U_tilde, Dynamics.orbitalDeriv X τ_tilde p = -1) ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_tilde p < 0) := by
  classical
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hτ₀_1 : ContDiffOn ℝ 1 τ₀ U := hτ₀_cd.of_le (by exact_mod_cast hl)
  have hτ1 : ContDiffOn ℝ 1 τ U := hτ.contDiffOn.of_le (by exact_mod_cast hl)
  have hτ_diff : DifferentiableOn ℝ τ U := hτ1.differentiableOn one_ne_zero
  have hopen_tube : IsOpen (flowTube U X τ₀ s) := isOpen_flowTube hl hU hX hc hτ₀_cd hneg₀ s
  have ht_cd : ContDiffOn ℝ l (flowBoxTime U X τ₀ s) (flowTube U X τ₀ s) :=
    contDiffOn_flowBoxTime hl hU hX hc hτ₀_cd hneg₀ s
  have hq_cd : ContDiffOn ℝ l (flowBoxProj U X τ₀ s) (flowTube U X τ₀ s) :=
    contDiffOn_flowBoxProj hl hU hX hc hτ₀_cd hneg₀ s
  let tCoord := flowBoxTime U X τ₀ s
  let qCoord := flowBoxProj U X τ₀ s
  have hboxW_open : IsOpen (flowBox U X W ((k : ℝ) + 1)) :=
    isOpen_flowBox hl hU hX hc hτ₀_cd hneg₀ hW ((k : ℝ) + 1)
  have hboxW_sub_tube : flowBox U X W ((k : ℝ) + 1) ⊆ flowTube U X τ₀ s :=
    flowBox_subset_flowTube hW.subset_levelHyperSurface ((k : ℝ) + 1)
  have hboxW_sub_diff : flowBox U X W ((k : ℝ) + 1) ⊆ U \ ODE.chainRecurrentSetOn U X :=
    flowBox_subset hl hU hX hc hW ((k : ℝ) + 1)
  have hboxV_sub_boxW : closedFlowBox U X V 1 ⊆ flowBox U X W ((k : ℝ) + 1) := by
    intro x hx
    obtain ⟨t, ht, q, hqV, rfl⟩ := mem_closedFlowBox_iff.mp hx
    have ht1 : -1 ≤ t := ht.1
    have ht2 : t ≤ 1 := ht.2
    have hlt1 : |t| < (k : ℝ) + 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_lt]
      constructor <;> linarith
    exact mem_flowBox_iff.mpr ⟨t, abs_lt.mp hlt1, q, hVW hqV, rfl⟩
  rcases W.eq_empty_or_nonempty with hW_emp | hW_ne
  · refine ⟨τ, U_M, hτ, fun _ _ ↦ rfl, hU_M_open, ?_, hU_M_U, hU_M_orb, hneg⟩
    rintro x (hx | hx)
    · obtain ⟨-, -, q, hq, -⟩ := mem_closedFlowBox_iff.mp hx
      have hqW : q ∈ W := hVW hq
      rw [hW_emp] at hqW
      exact False.elim hqW
    · exact hMU_M hx
  have hclW_compact : IsCompact (closure W) := hW.isCompact_closure
  have hclW_sub_lvl : closure W ⊆ levelHyperSurface U X τ₀ s :=
    hW.closure_subset_levelHyperSurface hτ₀_1
  have hclW_sub_U : closure W ⊆ U := hclW_sub_lvl.trans levelHyperSurface_subset
  have hclV_compact : IsCompact (closure V) := hV.isCompact_closure
  have ht_at_tube : ∀ x ∈ flowTube U X τ₀ s, ContinuousAt tCoord x := fun x hx ↦
    (ht_cd.contDiffAt (hopen_tube.mem_nhds hx)).continuousAt
  have hq_at_tube : ∀ x ∈ flowTube U X τ₀ s, ContinuousAt qCoord x := fun x hx ↦
    (hq_cd.contDiffAt (hopen_tube.mem_nhds hx)).continuousAt
  let μ₁ : ℝ → ℝ := smoothCutoffIcc (-3 / 2 : ℝ) (-5 / 4)
  have hμ₁_cd : ContDiff ℝ (⊤ : ℕ∞) μ₁ := smoothCutoffIcc_contDiff (-3 / 2) (-5 / 4)
  have hμ₁_zero : ∀ t ≤ (-3 / 2 : ℝ), μ₁ t = 0 := fun _ ht ↦
    smoothCutoffIcc_zero_of_le (by norm_num) ht
  have hμ₁_one : ∀ t, (-5 / 4 : ℝ) ≤ t → μ₁ t = 1 := fun _ ht ↦
    smoothCutoffIcc_one_of_le (by norm_num) ht
  have hμ₁_bds : ∀ t, 0 ≤ μ₁ t ∧ μ₁ t ≤ 1 := fun t ↦
    ⟨smoothCutoffIcc_nonneg _ _ t, smoothCutoffIcc_le_one _ _ t⟩
  have hμ₁_deriv_nonneg : ∀ t, 0 ≤ deriv μ₁ t :=
    smoothCutoffIcc_deriv_nonneg (by norm_num)
  let τ_neg1 : EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ τ (ODE.localFlow U X (-1) q)
  have hτ_neg1_cd : ContDiffOn ℝ l τ_neg1 U := by
    have hfl : ContDiffOn ℝ l (fun q ↦ ODE.localFlow U X (-1) q) U :=
      (hc.contDiffOn_localFlow hl hU hX).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ hq ↦ ⟨trivial, hq⟩
    exact hτ.contDiffOn.comp hfl fun q hq ↦ hc.localFlow_mem (-1) hq
  let τ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 - μ₁ (tCoord x)) * τ x + μ₁ (tCoord x) * (τ_neg1 (qCoord x) - (tCoord x + 3 / 2))
  have hτ₁_cd : ContDiffOn ℝ l τ₁ (flowTube U X τ₀ s) := by
    have h1 : ContDiffOn ℝ l (fun x ↦ 1 - μ₁ (tCoord x)) (flowTube U X τ₀ s) :=
      contDiffOn_const.sub ((hμ₁_cd.of_le (by exact_mod_cast (le_top : l ≤ ⊤))).contDiffOn.comp
        ht_cd fun _ _ ↦ mem_univ _)
    have h2 : ContDiffOn ℝ l τ (flowTube U X τ₀ s) :=
      hτ.contDiffOn.comp contDiffOn_id fun _ hx ↦ (flowTube_subset hl hU hX hc τ₀ s hx).1
    have h3 : ContDiffOn ℝ l (fun x ↦ μ₁ (tCoord x)) (flowTube U X τ₀ s) :=
      (hμ₁_cd.of_le (by exact_mod_cast (le_top : l ≤ ⊤))).contDiffOn.comp ht_cd
        fun _ _ ↦ mem_univ _
    have h4 : ContDiffOn ℝ l (fun x ↦ τ_neg1 (qCoord x)) (flowTube U X τ₀ s) :=
      hτ_neg1_cd.comp hq_cd fun _ hx ↦
        (levelHyperSurface_subset (flowBoxProj_mem_levelHyperSurface hx))
    have h5 : ContDiffOn ℝ l (fun x ↦ tCoord x + 3 / 2) (flowTube U X τ₀ s) :=
      ht_cd.add contDiffOn_const
    exact (h1.mul h2).add (h3.mul (h4.sub h5))
  have hτ₁_diff : DifferentiableOn ℝ τ₁ (flowTube U X τ₀ s) :=
    (hτ₁_cd.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  have hτ₁_lt : ∀ x ∈ flowTube U X τ₀ s, tCoord x ≤ -3 / 2 → τ₁ x = τ x := by
    intro x hx ht
    dsimp only [τ₁]
    rw [hμ₁_zero _ ht, sub_zero, one_mul, zero_mul, add_zero]
  have hτ₁_ge : ∀ x ∈ flowTube U X τ₀ s, -5 / 4 ≤ tCoord x →
      τ₁ x = τ_neg1 (qCoord x) - (tCoord x + 3 / 2) := by
    intro x hx ht
    dsimp only [τ₁]
    rw [hμ₁_one _ ht, sub_self, zero_mul, zero_add, one_mul]
  have hτ₁_orb_lt : ∀ x ∈ flowTube U X τ₀ s, tCoord x < -3 / 2 →
      Dynamics.orbitalDeriv X τ₁ x = Dynamics.orbitalDeriv X τ x := by
    intro x hx hlt
    have hev : τ₁ =ᶠ[𝓝 x] τ := by
      filter_upwards [hopen_tube.mem_nhds hx,
        (ht_at_tube x hx).tendsto.eventually (Iio_mem_nhds hlt)] with y hy hy_lt
      exact hτ₁_lt y hy hy_lt.le
    exact Dynamics.orbitalDeriv_congr_nhds rfl hev
  have hτ₁_orb_ge : ∀ x ∈ flowTube U X τ₀ s, -5 / 4 < tCoord x →
      Dynamics.orbitalDeriv X τ₁ x = -1 := by
    intro x hx hgt
    have hev : τ₁ =ᶠ[𝓝 x] fun y ↦ τ_neg1 (qCoord y) - (tCoord y + 3 / 2) := by
      filter_upwards [hopen_tube.mem_nhds hx,
        (ht_at_tube x hx).tendsto.eventually (Ioi_mem_nhds hgt)] with y hy hy_gt
      exact hτ₁_ge y hy hy_gt.le
    let G₁ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun pr ↦ τ_neg1 pr.2 - (pr.1 + 3 / 2)
    have hG₁ : HasDerivAt (fun u ↦ G₁ (u, qCoord x)) (-1) (tCoord x) := by
      let c := τ_neg1 (qCoord x)
      have hfn : (fun u ↦ G₁ (u, qCoord x)) = fun u ↦ c - (u + 3 / 2) := rfl
      rw [hfn]
      have hd_add : HasDerivAt (fun u : ℝ ↦ u + 3 / 2) 1 (tCoord x) :=
        (hasDerivAt_id (tCoord x)).add_const _
      exact ((hasDerivAt_const (tCoord x) c).sub hd_add).congr_deriv (by ring)
    exact orbitalDeriv_eq_of_flowBox_eventuallyEq hl hU hX hc hτ₀_cd hneg₀ hx
      hev (hτ₁_diff.differentiableAt (hopen_tube.mem_nhds hx)) hG₁
  have hτ₁_orb_neg : ∀ x ∈ flowTube U X τ₀ s, Dynamics.orbitalDeriv X τ₁ x < 0 := by
    intro x hx
    have hx_diff := flowTube_subset hl hU hX hc τ₀ s hx
    have hq_mem := flowBoxProj_mem_levelHyperSurface hx
    have hq_diff : qCoord x ∈ U \ ODE.chainRecurrentSetOn U X :=
      levelHyperSurface_subset_diff hq_mem
    have hτ₁_at : DifferentiableAt ℝ τ₁ x := hτ₁_diff.differentiableAt (hopen_tube.mem_nhds hx)
    rcases lt_or_ge (tCoord x) (-3 / 2) with hlt | hge
    · rw [hτ₁_orb_lt x hx hlt]
      exact hneg x hx_diff
    · rcases lt_or_ge (-5 / 4) (tCoord x) with hgt | hle
      · rw [hτ₁_orb_ge x hx hgt]
        norm_num
      · have hcomp_deriv : HasDerivAt (fun u : ℝ ↦ τ₁ (ODE.localFlow U X u (qCoord x)))
            ((1 - μ₁ (tCoord x)) * Dynamics.orbitalDeriv X τ x - μ₁ (tCoord x) +
              deriv μ₁ (tCoord x) * (τ_neg1 (qCoord x) - (tCoord x + 3 / 2) - τ x))
            (tCoord x) := by
          let f_τ : ℝ → ℝ := fun u ↦ τ (ODE.localFlow U X u (qCoord x))
          have hf_τ : HasDerivAt f_τ (Dynamics.orbitalDeriv X τ x) (tCoord x) := by
            have hfl_eq := localFlow_flowBoxTime_flowBoxProj hx
            have hd := ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
              ((ODE.isCompleteOn_iff.mp hc) (qCoord x) hq_diff.1 (tCoord x))
            rwa [hfl_eq] at hd
          have hμ_at : HasDerivAt μ₁ (deriv μ₁ (tCoord x)) (tCoord x) :=
            (differentiable_smoothCutoffIcc _ _ (tCoord x)).hasDerivAt
          have h1μ : HasDerivAt (fun u ↦ 1 - μ₁ u) (-deriv μ₁ (tCoord x)) (tCoord x) :=
            ((hasDerivAt_const (tCoord x) (1 : ℝ)).sub hμ_at).congr_deriv (by ring)
          have hlin : HasDerivAt (fun u ↦ τ_neg1 (qCoord x) - (u + 3 / 2)) (-1) (tCoord x) := by
            have hd_add : HasDerivAt (fun u : ℝ ↦ u + 3 / 2) 1 (tCoord x) :=
              (hasDerivAt_id (tCoord x)).add_const _
            exact ((hasDerivAt_const (tCoord x) (τ_neg1 (qCoord x))).sub hd_add).congr_deriv
              (by ring)
          have hsum := (h1μ.mul hf_τ).add (hμ_at.mul hlin)
          have hfn_eq : (fun u : ℝ ↦ τ₁ (ODE.localFlow U X u (qCoord x))) =
              fun u ↦ (1 - μ₁ u) * f_τ u + μ₁ u * (τ_neg1 (qCoord x) - (u + 3 / 2)) := by
            funext u
            dsimp only [τ₁, f_τ, tCoord, qCoord]
            rw [flowBoxTime_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_mem u,
              flowBoxProj_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_mem u]
          rw [hfn_eq]
          refine hsum.congr_deriv ?_
          have hrec := localFlow_flowBoxTime_flowBoxProj hx
          dsimp only [f_τ]
          rw [hrec]
          ring
        have horb_eq : Dynamics.orbitalDeriv X τ₁ x =
            (1 - μ₁ (tCoord x)) * Dynamics.orbitalDeriv X τ x - μ₁ (tCoord x) +
              deriv μ₁ (tCoord x) * (τ_neg1 (qCoord x) - (tCoord x + 3 / 2) - τ x) := by
          have hrec := localFlow_flowBoxTime_flowBoxProj hx
          have hτ₁_at' : HasFDerivAt τ₁ (fderiv ℝ τ₁ x)
              (ODE.localFlow U X (tCoord x) (qCoord x)) := by
            rw [hrec]; exact hτ₁_at.hasFDerivAt
          have hd := hτ₁_at'.comp_hasDerivAt (tCoord x)
            (hc.hasDerivAt_localFlow hU hX1 (tCoord x) hq_diff.1)
          rw [hrec] at hd
          have hfl_deriv : HasDerivAt (fun u ↦ τ₁ (ODE.localFlow U X u (qCoord x)))
              (Dynamics.orbitalDeriv X τ₁ x) (tCoord x) :=
            hd.congr_deriv (Dynamics.orbitalDeriv_def X τ₁ x).symm
          exact hfl_deriv.unique hcomp_deriv
        rw [horb_eq]
        obtain ⟨_, hμ1⟩ := hμ₁_bds (tCoord x)
        have hterm1 : (1 - μ₁ (tCoord x)) * Dynamics.orbitalDeriv X τ x - μ₁ (tCoord x) < 0 := by
          rcases eq_or_lt_of_le hμ1 with h_eq1 | h_lt1
          · rw [h_eq1]
            norm_num
          · have hpos : 0 < 1 - μ₁ (tCoord x) := sub_pos.mpr h_lt1
            have hmul : (1 - μ₁ (tCoord x)) * Dynamics.orbitalDeriv X τ x < 0 :=
              mul_neg_of_pos_of_neg hpos (hneg x hx_diff)
            linarith
        have hdiff_le : τ_neg1 (qCoord x) - (tCoord x + 3 / 2) - τ x ≤ 0 := by
          have hanti := strictAnti_comp_localFlow hl hU hX hc hτ.contDiffOn hneg hq_diff
          have hle_neg1 : tCoord x ≤ -1 := by linarith
          have hτ_le : τ_neg1 (qCoord x) ≤ τ x := by
            dsimp only [τ_neg1]
            have hfl_le : τ (ODE.localFlow U X (-1) (qCoord x)) ≤
                τ (ODE.localFlow U X (tCoord x) (qCoord x)) := hanti.antitone hle_neg1
            rwa [localFlow_flowBoxTime_flowBoxProj hx] at hfl_le
          linarith
        have hterm2 : deriv μ₁ (tCoord x) * (τ_neg1 (qCoord x) - (tCoord x + 3 / 2) - τ x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hμ₁_deriv_nonneg (tCoord x)) hdiff_le
        linarith
  let M_s : Set (EuclideanSpace ℝ (Fin n)) :=
    {q ∈ closure W | ∃ t ∈ Icc (-3 / 2 : ℝ) (-5 / 4), ODE.localFlow U X t q ∈ M}
  have hM_s_closed : IsClosed M_s := by
    obtain ⟨F, hF_closed, hF_eq⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hM_closed
    let Φ_prod : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ ODE.localFlow U X p.1 p.2
    have hΦ_cont : ContinuousOn Φ_prod (Icc (-3 / 2 : ℝ) (-5 / 4) ×ˢ closure W) :=
      (hc.contDiffOn_localFlow hl hU hX).continuousOn.comp continuousOn_id
        fun p hp ↦ ⟨trivial, hclW_sub_U hp.2⟩
    let Z : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
      (Icc (-3 / 2 : ℝ) (-5 / 4) ×ˢ closure W) ∩ Φ_prod ⁻¹' M
    have hZ_eq : Z = (Icc (-3 / 2 : ℝ) (-5 / 4) ×ˢ closure W) ∩ Φ_prod ⁻¹' F := by
      ext ⟨t, q⟩
      simp only [Z, mem_inter_iff, mem_prod, mem_preimage, Φ_prod, and_congr_right_iff]
      intro hmem
      have hΦ_diff : ODE.localFlow U X t q ∈ U \ ODE.chainRecurrentSetOn U X :=
        flowTube_subset hl hU hX hc τ₀ s (localFlow_mem_flowTube (hclW_sub_lvl hmem.2) t)
      exact (Set.ext_iff.mp hF_eq ⟨ODE.localFlow U X t q, hΦ_diff⟩).symm
    have hZ_comp : IsCompact Z := by
      rw [hZ_eq]
      exact (isCompact_Icc.prod hclW_compact).of_isClosed_subset
        (hΦ_cont.preimage_isClosed_of_isClosed
          (isClosed_Icc.prod hclW_compact.isClosed) hF_closed)
        fun _ h ↦ h.1
    have hM_s_eq : M_s = Prod.snd '' Z := by
      ext q
      simp only [M_s, Z, mem_ofPred_eq, mem_image, mem_inter_iff, mem_prod, mem_preimage,
        Φ_prod, Prod.exists]
      constructor
      · rintro ⟨hq, t, ht, hM⟩
        exact ⟨t, q, ⟨⟨ht, hq⟩, hM⟩, rfl⟩
      · rintro ⟨t, q', ⟨⟨ht, hq'⟩, hM⟩, rfl⟩
        exact ⟨hq', t, ht, hM⟩
    rw [hM_s_eq]
    exact (hZ_comp.image continuous_snd).isClosed
  have hM_s_comp : IsCompact M_s :=
    hclW_compact.of_isClosed_subset hM_s_closed fun _ h ↦ h.1
  have hpatch : ∀ q₀ ∈ M_s, ∃ (r_q : ℝ) (B_q : Set (EuclideanSpace ℝ (Fin n)))
      (φ_q σ_q : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < r_q ∧ Metric.closedBall q₀ r_q ⊆ B_q ∧ IsOpen B_q ∧
      ContDiffOn ℝ l φ_q B_q ∧
      (∀ q ∈ B_q, φ_q q ∈ Ioo (-7 / 4 : ℝ) (-1)) ∧
      (∀ q ∈ B_q, q ∈ levelHyperSurface U X τ₀ s → ODE.localFlow U X (φ_q q) q ∈ U_M) ∧
      ContDiffOn ℝ l σ_q (flowTube U X τ₀ s ∩ qCoord ⁻¹' B_q) ∧
      (∀ x ∈ flowTube U X τ₀ s, qCoord x ∈ B_q →
        (tCoord x ≤ φ_q (qCoord x) → σ_q x = τ x) ∧
        (φ_q (qCoord x) ≤ tCoord x →
          σ_q x = τ (ODE.localFlow U X (φ_q (qCoord x)) (qCoord x)) -
            tCoord x + φ_q (qCoord x)) ∧
        Dynamics.orbitalDeriv X σ_q x < 0 ∧
        (φ_q (qCoord x) ≤ tCoord x → Dynamics.orbitalDeriv X σ_q x = -1) ∧
        (x ∈ U_M → Dynamics.orbitalDeriv X σ_q x = -1)) := by
    intro q₀ hq₀
    obtain ⟨hq₀W, t₀, ht₀, htq₀_M⟩ := hq₀
    obtain ⟨B_q, φ_q, σ_q, hB_open, hq₀B, hφ_cd, hφ_Ioo, hφ_UM, hσ_cd, hσ_props⟩ :=
      exists_step2_local_patch_coords hl hU hX hc hτ₀_cd hneg₀ hτ.contDiffOn hneg hW hU_M_open
        hU_M_orb ht₀ hq₀W (hMU_M htq₀_M)
    obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hB_open q₀ hq₀B
    refine ⟨R₀ / 2, B_q, φ_q, σ_q, half_pos hR₀_pos,
      (Metric.closedBall_subset_ball (half_lt_self hR₀_pos)).trans hR₀_sub,
      hB_open, hφ_cd, hφ_Ioo, hφ_UM, hσ_cd, hσ_props⟩
  choose r_f B_f φ_f σ_f hr_pos hcl_sub hB_open hφ_cd hφ_Ioo hφ_UM hσ_cd hσ_props using hpatch
  have hcov : M_s ⊆ ⋃ p : {q // q ∈ M_s}, Metric.ball p.1 (r_f p.1 p.2 / 2) := fun q hq ↦
    mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_pos q hq))⟩
  obtain ⟨F_idx, hF_cov⟩ := hM_s_comp.elim_finite_subcover
    (fun p : {q // q ∈ M_s} ↦ Metric.ball p.1 (r_f p.1 p.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  let ι := {p : {q // q ∈ M_s} // p ∈ F_idx}
  have : Fintype ι := Fintype.ofFinite ι
  let q_i : ι → EuclideanSpace ℝ (Fin n) := fun i ↦ i.1.1
  let hq_i : ∀ i : ι, q_i i ∈ M_s := fun i ↦ i.1.2
  let r_i : ι → ℝ := fun i ↦ r_f (q_i i) (hq_i i)
  let B_i : ι → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ B_f (q_i i) (hq_i i)
  let φ_i : ι → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ φ_f (q_i i) (hq_i i)
  let σ_i : ι → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ σ_f (q_i i) (hq_i i)
  have hr_i_pos : ∀ i : ι, 0 < r_i i := fun i ↦ hr_pos (q_i i) (hq_i i)
  have hcl_i_sub : ∀ i : ι, Metric.closedBall (q_i i) (r_i i) ⊆ B_i i :=
    fun i ↦ hcl_sub (q_i i) (hq_i i)
  have hB_i_open : ∀ i : ι, IsOpen (B_i i) := fun i ↦ hB_open (q_i i) (hq_i i)
  have hφ_i_Ioo : ∀ i : ι, ∀ q ∈ B_i i, φ_i i q ∈ Ioo (-7 / 4 : ℝ) (-1) :=
    fun i ↦ hφ_Ioo (q_i i) (hq_i i)
  have hσ_i_cd : ∀ i : ι, ContDiffOn ℝ l (σ_i i) (flowTube U X τ₀ s ∩ qCoord ⁻¹' B_i i) :=
    fun i ↦ hσ_cd (q_i i) (hq_i i)
  have hσ_i_props : ∀ i : ι, ∀ x ∈ flowTube U X τ₀ s, qCoord x ∈ B_i i →
      (tCoord x ≤ φ_i i (qCoord x) → σ_i i x = τ x) ∧
      (φ_i i (qCoord x) ≤ tCoord x →
        σ_i i x = τ (ODE.localFlow U X (φ_i i (qCoord x)) (qCoord x)) -
          tCoord x + φ_i i (qCoord x)) ∧
      Dynamics.orbitalDeriv X (σ_i i) x < 0 ∧
      (φ_i i (qCoord x) ≤ tCoord x → Dynamics.orbitalDeriv X (σ_i i) x = -1) ∧
      (x ∈ U_M → Dynamics.orbitalDeriv X (σ_i i) x = -1) :=
    fun i ↦ hσ_props (q_i i) (hq_i i)
  have hψ_exists : ∀ i : ι, ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1) ∧
      support ψ = Metric.ball (q_i i) (r_i i) ∧
      (∀ q, q ∈ Metric.closedBall (q_i i) (3 * r_i i / 4) ↔ ψ q = 1) := by
    intro i
    exact exists_contDiff_ambient_cutoff Metric.isClosed_closedBall Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith [hr_i_pos i]))
  choose ψ_i hψ_cd hψ_bds hψ_supp hψ_one using hψ_exists
  let K_M : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : ι, Metric.closedBall (q_i i) (r_i i / 2)
  let O_sub : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : ι, Metric.ball (q_i i) (3 * r_i i / 4)
  have hK_M_closed : IsClosed K_M := isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall
  have hO_sub_open : IsOpen O_sub := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hK_M_sub_O_sub : K_M ⊆ O_sub := iUnion_mono fun i ↦
    Metric.closedBall_subset_ball (by linarith [hr_i_pos i])
  have hM_s_sub_int_K_M : M_s ⊆ ⋃ i : ι, Metric.ball (q_i i) (r_i i / 2) := by
    intro q hq
    obtain ⟨p, hpF, hqp⟩ := mem_iUnion₂.mp (hF_cov hq)
    exact mem_iUnion.mpr ⟨⟨p, hpF⟩, hqp⟩
  have hM_s_sub_K_M : M_s ⊆ K_M := hM_s_sub_int_K_M.trans
    (iUnion_mono fun _ ↦ Metric.ball_subset_closedBall)
  obtain ⟨ν₁, hν₁_cd, hν₁_bds, hν₁_supp, hν₁_one⟩ :=
    exists_contDiff_ambient_cutoff hK_M_closed hO_sub_open hK_M_sub_O_sub
  let sumΨ : EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ ∑ i : ι, ψ_i i q
  have hsumΨ_cd : ContDiff ℝ (⊤ : ℕ∞) sumΨ :=
    ContDiff.sum fun i _ ↦ hψ_cd i
  have hcl_O_sub : closure O_sub ⊆ ⋃ i : ι, Metric.ball (q_i i) (r_i i) := by
    have hcl_eq : closure O_sub = ⋃ i : ι, closure (Metric.ball (q_i i) (3 * r_i i / 4)) := by
      dsimp only [O_sub]; exact closure_iUnion_of_finite _
    rw [hcl_eq]
    exact iUnion_mono fun i ↦
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball
        (by linarith [hr_i_pos i]))
  have hsumΨ_pos_of_mem : ∀ q ∈ ⋃ i : ι, Metric.ball (q_i i) (r_i i), 0 < sumΨ q := by
    intro q hq
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hq
    have hi₀_pos : 0 < ψ_i i₀ q := by
      have hne : ψ_i i₀ q ≠ 0 := by rwa [← mem_support, hψ_supp i₀]
      exact lt_of_le_of_ne (hψ_bds i₀ q).1 hne.symm
    exact Finset.sum_pos' (fun i _ ↦ (hψ_bds i q).1) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  let μ_i : ι → EuclideanSpace ℝ (Fin n) → ℝ := fun i q ↦
    if sumΨ q = 0 then 0 else ν₁ q * ψ_i i q / sumΨ q
  have hμ_cd : ∀ i : ι, ContDiff ℝ (⊤ : ℕ∞) (μ_i i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq_cl : q ∈ closure O_sub
    · have hpos : 0 < sumΨ q := hsumΨ_pos_of_mem q (hcl_O_sub hq_cl)
      have hne_nhds : ∀ᶠ q' in 𝓝 q, sumΨ q' ≠ 0 :=
        (hsumΨ_cd.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds hpos)).mono
          fun _ h ↦ ne_of_gt h
      have hev : μ_i i =ᶠ[𝓝 q] fun q' ↦ ν₁ q' * ψ_i i q' / sumΨ q' :=
        hne_nhds.mono fun q' hq' ↦ by
          dsimp only [μ_i]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hq'
      have hdiv_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' ↦ ν₁ q' * ψ_i i q' / sumΨ q') q :=
        ((hν₁_cd.contDiffAt.mul (hψ_cd i).contDiffAt).div hsumΨ_cd.contDiffAt hpos.ne')
      exact hdiv_at.congr_of_eventuallyEq hev
    · have hzero_nhds : ∀ᶠ q' in 𝓝 q, ν₁ q' = 0 := by
        filter_upwards [(isClosed_closure.isOpen_compl.mem_nhds hq_cl)] with q' hq'
        have hnot : q' ∉ support ν₁ := fun h ↦ hq' (subset_closure (by rwa [hν₁_supp] at h))
        exact notMem_support.mp hnot
      have hev : μ_i i =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
        hzero_nhds.mono fun q' hq' ↦ by
          dsimp only [μ_i]
          split_ifs <;> simp [hq']
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hμ_nonneg : ∀ i q, 0 ≤ μ_i i q := by
    intro i q
    dsimp only [μ_i]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hν₁_bds q).1 (hψ_bds i q).1)
        (Finset.sum_nonneg fun j _ ↦ (hψ_bds j q).1)
  have hμ_sum : ∀ q, ∑ i : ι, μ_i i q = ν₁ q := by
    intro q
    dsimp only [μ_i]
    by_cases h0 : sumΨ q = 0
    · have hν0 : ν₁ q = 0 := by
        by_contra hν_ne
        have hq_O : q ∈ O_sub := by rwa [← hν₁_supp, mem_support]
        have hq_U : q ∈ ⋃ i : ι, Metric.ball (q_i i) (r_i i) :=
          hcl_O_sub (subset_closure hq_O)
        exact (hsumΨ_pos_of_mem q hq_U).ne' h0
      simp [h0, hν0]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ← Finset.sum_div, ← Finset.mul_sum]
      change ν₁ q * sumΨ q / sumΨ q = ν₁ q
      rw [mul_div_cancel_right₀ _ h0]
  have hμ_tsupport : ∀ i : ι, tsupport (μ_i i) ⊆ B_i i := by
    intro i
    have hsupp_sub : support (μ_i i) ⊆ Metric.closedBall (q_i i) (r_i i) := by
      intro q hq
      rw [mem_support] at hq
      have hψ_ne : ψ_i i q ≠ 0 := by
        intro h0
        apply hq
        dsimp only [μ_i]
        split_ifs <;> simp [h0]
      exact Metric.ball_subset_closedBall (by rwa [← hψ_supp i, mem_support])
    exact (closure_minimal hsupp_sub Metric.isClosed_closedBall).trans (hcl_i_sub i)
  let term_i : ι → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
    if qCoord x ∈ B_i i then μ_i i (qCoord x) * σ_i i x else 0
  let τ₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 - ν₁ (qCoord x)) * τ₁ x + ∑ i : ι, term_i i x
  have hterm_cd : ∀ i : ι, ContDiffOn ℝ l (term_i i) (flowTube U X τ₀ s) := by
    intro i x hx
    by_cases hxB : qCoord x ∈ B_i i
    · have hmemD : x ∈ flowTube U X τ₀ s ∩ qCoord ⁻¹' B_i i := ⟨hx, hxB⟩
      have hopenD : IsOpen (flowTube U X τ₀ s ∩ qCoord ⁻¹' B_i i) :=
        hq_cd.continuousOn.isOpen_inter_preimage hopen_tube (hB_i_open i)
      have hprod_cd : ContDiffOn ℝ l (fun y ↦ μ_i i (qCoord y) * σ_i i y)
          (flowTube U X τ₀ s ∩ qCoord ⁻¹' B_i i) :=
        ((hμ_cd i).of_le (by exact_mod_cast (le_top : l ≤ ⊤)) |>.contDiffOn.comp
          (hq_cd.mono inter_subset_left) fun _ _ ↦ mem_univ _).mul (hσ_i_cd i)
      have hev : term_i i =ᶠ[𝓝 x] fun y ↦ μ_i i (qCoord y) * σ_i i y := by
        filter_upwards [hopenD.mem_nhds hmemD] with y hy
        dsimp only [term_i]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h
      exact ((hprod_cd.contDiffAt (hopenD.mem_nhds hmemD)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hnot_tsupp : qCoord x ∉ tsupport (μ_i i) := fun h ↦ hxB (hμ_tsupport i h)
      have hev0 : ∀ᶠ y in 𝓝 x, μ_i i (qCoord y) = 0 := by
        have hcomp_open : IsOpen (tsupport (μ_i i))ᶜ := isClosed_closure.isOpen_compl
        filter_upwards [(hq_at_tube x hx).tendsto.eventually (hcomp_open.mem_nhds hnot_tsupp)]
          with y hy
        exact notMem_support.mp fun h ↦ hy (subset_closure h)
      have hev : term_i i =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hev0.mono fun y hy ↦ by
        dsimp only [term_i]
        split_ifs <;> simp [hy]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hτ₂_cd : ContDiffOn ℝ l τ₂ (flowTube U X τ₀ s) := by
    have h1 : ContDiffOn ℝ l (fun x ↦ (1 - ν₁ (qCoord x)) * τ₁ x) (flowTube U X τ₀ s) :=
      (contDiffOn_const.sub ((hν₁_cd.of_le (by exact_mod_cast (le_top : l ≤ ⊤))).contDiffOn.comp
        hq_cd fun _ _ ↦ mem_univ _)).mul hτ₁_cd
    have h2 : ContDiffOn ℝ l (fun x ↦ ∑ i : ι, term_i i x) (flowTube U X τ₀ s) :=
      ContDiffOn.sum fun i _ ↦ hterm_cd i
    exact h1.add h2
  have hτ₂_diff : DifferentiableOn ℝ τ₂ (flowTube U X τ₀ s) :=
    (hτ₂_cd.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  have horb_qConst : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
      {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ flowTube U X τ₀ s),
      Dynamics.orbitalDeriv X (fun y ↦ f (qCoord y)) x = 0 := by
    intro f hf_cd x hx
    have hf_at : DifferentiableAt ℝ (fun y ↦ f (qCoord y)) x :=
      ((hf_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt.comp x
        ((hq_cd.contDiffAt (hopen_tube.mem_nhds hx)).of_le
          (by exact_mod_cast hl))).differentiableAt one_ne_zero
    let G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun pr ↦ f pr.2
    have hG : HasDerivAt (fun u ↦ G (u, qCoord x)) 0 (tCoord x) := by
      simpa [G] using hasDerivAt_const (tCoord x) (f (qCoord x))
    exact orbitalDeriv_eq_of_flowBox_eventuallyEq hl hU hX hc hτ₀_cd hneg₀ hx
      EventuallyEq.rfl hf_at hG
  have horb_term_eq : ∀ (i : ι) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ flowTube U X τ₀ s),
      (qCoord x ∉ tsupport (μ_i i) → Dynamics.orbitalDeriv X (term_i i) x = 0) ∧
      (∀ hxB : qCoord x ∈ B_i i,
        Dynamics.orbitalDeriv X (term_i i) x =
          μ_i i (qCoord x) * Dynamics.orbitalDeriv X (σ_i i) x) := by
    intro i x hx
    constructor
    · intro hnot
      have hev0 : term_i i =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(hq_at_tube x hx).tendsto.eventually
          (isClosed_closure.isOpen_compl.mem_nhds hnot)] with y hy
        have hμ0 : μ_i i (qCoord y) = 0 := notMem_support.mp fun h ↦ hy (subset_closure h)
        dsimp only [term_i]
        split_ifs <;> simp [hμ0]
      rw [Dynamics.orbitalDeriv_congr_nhds rfl hev0, Dynamics.orbitalDeriv_const]
    · intro hxB
      have hopenD : IsOpen (flowTube U X τ₀ s ∩ qCoord ⁻¹' B_i i) :=
        hq_cd.continuousOn.isOpen_inter_preimage hopen_tube (hB_i_open i)
      have hmemD : x ∈ flowTube U X τ₀ s ∩ qCoord ⁻¹' B_i i := ⟨hx, hxB⟩
      have hev : term_i i =ᶠ[𝓝 x] fun y ↦ μ_i i (qCoord y) * σ_i i y := by
        filter_upwards [hopenD.mem_nhds hmemD] with y hy
        dsimp only [term_i]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h
      have hμq_at : DifferentiableAt ℝ (fun y ↦ μ_i i (qCoord y)) x :=
        (((hμ_cd i).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt.comp x
          ((hq_cd.contDiffAt (hopen_tube.mem_nhds hx)).of_le
            (by exact_mod_cast hl))).differentiableAt one_ne_zero
      have hσ_at : DifferentiableAt ℝ (σ_i i) x :=
        (((hσ_i_cd i).contDiffAt (hopenD.mem_nhds hmemD)).of_le
          (by exact_mod_cast hl)).differentiableAt one_ne_zero
      have horb_μ : Dynamics.orbitalDeriv X (fun y ↦ μ_i i (qCoord y)) x = 0 :=
        horb_qConst (μ_i i) (hμ_cd i) hx
      rw [Dynamics.orbitalDeriv_congr_nhds rfl hev, Dynamics.orbitalDeriv_mul X hμq_at hσ_at,
        horb_μ, mul_zero, add_zero]
  have horb_τ₂_formula : ∀ x ∈ flowTube U X τ₀ s,
      Dynamics.orbitalDeriv X τ₂ x =
        (1 - ν₁ (qCoord x)) * Dynamics.orbitalDeriv X τ₁ x +
          ∑ i : ι, (if qCoord x ∈ B_i i then
            μ_i i (qCoord x) * Dynamics.orbitalDeriv X (σ_i i) x else 0) := by
    intro x hx
    have hν1_top : ContDiffAt ℝ 1 ν₁ (qCoord x) :=
      (hν₁_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt
    have hν_at : DifferentiableAt ℝ (fun y ↦ ν₁ (qCoord y)) x :=
      (hν1_top.comp x ((hq_cd.contDiffAt (hopen_tube.mem_nhds hx)).of_le
        (by exact_mod_cast hl))).differentiableAt one_ne_zero
    have hνq_at : DifferentiableAt ℝ (fun y ↦ 1 - ν₁ (qCoord y)) x :=
      (differentiableAt_const 1).fun_sub hν_at
    have hτ₁_at : DifferentiableAt ℝ τ₁ x := hτ₁_diff.differentiableAt (hopen_tube.mem_nhds hx)
    have hterm_at : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (term_i i) x := fun i _ ↦
      ((hterm_cd i x hx).contDiffAt (hopen_tube.mem_nhds hx) |>.of_le
        (by exact_mod_cast hl)).differentiableAt one_ne_zero
    have hsum_at : DifferentiableAt ℝ (fun y ↦ ∑ i : ι, term_i i y) x :=
      DifferentiableAt.fun_sum hterm_at
    have horb_1ν : Dynamics.orbitalDeriv X (fun y ↦ 1 - ν₁ (qCoord y)) x = 0 := by
      rw [Dynamics.orbitalDeriv_sub X (differentiableAt_const 1) hν_at,
        Dynamics.orbitalDeriv_const, horb_qConst ν₁ hν₁_cd hx, sub_zero]
    change Dynamics.orbitalDeriv X
      (fun y ↦ (1 - ν₁ (qCoord y)) * τ₁ y + ∑ i : ι, term_i i y) x = _
    rw [Dynamics.orbitalDeriv_add X (hνq_at.fun_mul hτ₁_at) hsum_at,
      Dynamics.orbitalDeriv_mul X hνq_at hτ₁_at, horb_1ν, mul_zero, add_zero,
      Dynamics.orbitalDeriv_sum Finset.univ X hterm_at]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxB : qCoord x ∈ B_i i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxB h]
      exact (horb_term_eq i hx).2 hxB
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxB]
      exact (horb_term_eq i hx).1 fun h ↦ hxB (hμ_tsupport i h)
  have hτ₂_orb_neg : ∀ x ∈ flowTube U X τ₀ s, Dynamics.orbitalDeriv X τ₂ x < 0 := by
    intro x hx
    rw [horb_τ₂_formula x hx]
    obtain ⟨_, hν1⟩ := hν₁_bds (qCoord x)
    have hterm_nonpos : ∀ i ∈ Finset.univ,
        (if qCoord x ∈ B_i i then
          μ_i i (qCoord x) * Dynamics.orbitalDeriv X (σ_i i) x else 0) ≤ 0 := by
      intro i _
      split_ifs with hxB
      · exact mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg i (qCoord x))
          (hσ_i_props i x hx hxB).2.2.1.le
      · exact le_rfl
    rcases eq_or_lt_of_le hν1 with hν_eq1 | hν_lt1
    · have hsum_μ : ∑ i : ι, μ_i i (qCoord x) = 1 := by rw [hμ_sum, hν_eq1]
      have hex_i : ∃ i : ι, 0 < μ_i i (qCoord x) := by
        by_contra hnone
        push Not at hnone
        have h0 : ∑ i : ι, μ_i i (qCoord x) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hμ_nonneg i (qCoord x))
        linarith
      obtain ⟨i₀, hi₀_pos⟩ := hex_i
      have hi₀_B : qCoord x ∈ B_i i₀ :=
        hμ_tsupport i₀ (subset_closure (mem_support.mpr hi₀_pos.ne'))
      have hi₀_neg : (if qCoord x ∈ B_i i₀ then
          μ_i i₀ (qCoord x) * Dynamics.orbitalDeriv X (σ_i i₀) x else 0) < 0 := by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi₀_B h]
        exact mul_neg_of_pos_of_neg hi₀_pos (hσ_i_props i₀ x hx hi₀_B).2.2.1
      have hsum_lt :
          ∑ i : ι, (if qCoord x ∈ B_i i then
            μ_i i (qCoord x) * Dynamics.orbitalDeriv X (σ_i i) x else 0) <
            0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest :
            ∑ i ∈ Finset.univ.erase i₀,
              (if qCoord x ∈ B_i i then
                μ_i i (qCoord x) * Dynamics.orbitalDeriv X (σ_i i) x else 0) ≤
              0 :=
          Finset.sum_nonpos fun i hi ↦ hterm_nonpos i (Finset.mem_of_mem_erase hi)
        linarith
      rw [hν_eq1, sub_self, zero_mul, zero_add]
      exact hsum_lt
    · have hsum_le :
          ∑ i : ι, (if qCoord x ∈ B_i i then
            μ_i i (qCoord x) * Dynamics.orbitalDeriv X (σ_i i) x else 0) ≤
            0 := Finset.sum_nonpos hterm_nonpos
      have h1_neg : (1 - ν₁ (qCoord x)) * Dynamics.orbitalDeriv X τ₁ x < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hν_lt1) (hτ₁_orb_neg x hx)
      linarith
  have hτ₂_orb_neg1_of_UM : ∀ x ∈ flowTube U X τ₀ s ∩ U_M,
      (tCoord x < -3 / 2 ∨ -5 / 4 < tCoord x ∨ qCoord x ∈ K_M) →
      Dynamics.orbitalDeriv X τ₂ x = -1 := by
    rintro x ⟨hx_tube, hx_UM⟩ hcase
    rw [horb_τ₂_formula x hx_tube]
    have hterm_eq : ∀ i : ι,
        (if qCoord x ∈ B_i i then
          μ_i i (qCoord x) * Dynamics.orbitalDeriv X (σ_i i) x else 0) =
          -(μ_i i (qCoord x)) := by
      intro i
      split_ifs with hxB
      · rw [(hσ_i_props i x hx_tube hxB).2.2.2.2 hx_UM, mul_neg_one]
      · have hμ0 : μ_i i (qCoord x) = 0 := notMem_support.mp fun h ↦
          hxB (hμ_tsupport i (subset_closure h))
        simp [hμ0]
    simp_rw [hterm_eq, Finset.sum_neg_distrib, hμ_sum]
    rcases hcase with hlt | hgt | hKM
    · rw [hτ₁_orb_lt x hx_tube hlt, hU_M_orb x hx_UM]
      ring
    · rw [hτ₁_orb_ge x hx_tube hgt]
      ring
    · rw [(hν₁_one (qCoord x)).mp hKM]
      ring
  have hτ_gap_k1 : ∀ q ∈ closure W,
      τ (ODE.localFlow U X ((k : ℝ) + 1) q) < τ₂ (ODE.localFlow U X ((k : ℝ) + 1) q) := by
    intro q hqW
    have hq_lvl := hclW_sub_lvl hqW
    have hq_diff := levelHyperSurface_subset_diff hq_lvl
    let x_k1 : EuclideanSpace ℝ (Fin n) := ODE.localFlow U X ((k : ℝ) + 1) q
    have hx_tube : x_k1 ∈ flowTube U X τ₀ s := localFlow_mem_flowTube hq_lvl ((k : ℝ) + 1)
    have ht_eq : tCoord x_k1 = (k : ℝ) + 1 :=
      flowBoxTime_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_lvl ((k : ℝ) + 1)
    have hq_eq : qCoord x_k1 = q :=
      flowBoxProj_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_lvl ((k : ℝ) + 1)
    have hk1_ge : (-5 / 4 : ℝ) ≤ (k : ℝ) + 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hτ₁_val : τ₁ x_k1 = τ_neg1 q - (k : ℝ) - 5 / 2 := by
      rw [hτ₁_ge x_k1 hx_tube (by rw [ht_eq]; exact hk1_ge), ht_eq, hq_eq]
      ring
    have hσ_lower : ∀ i : ι, q ∈ B_i i →
        τ_neg1 q - (k : ℝ) - 11 / 4 ≤ σ_i i x_k1 := by
      intro i hqB
      have hφ_mem := hφ_i_Ioo i q hqB
      have hφ_le : φ_i i (qCoord x_k1) ≤ tCoord x_k1 := by rw [hq_eq, ht_eq]; linarith [hφ_mem.2]
      have hσ_eq := (hσ_i_props i x_k1 hx_tube (by rwa [hq_eq])).2.1 hφ_le
      rw [hq_eq, ht_eq] at hσ_eq
      have hanti := strictAnti_comp_localFlow hl hU hX hc hτ.contDiffOn hneg hq_diff
      have hτ_gt : τ_neg1 q < τ (ODE.localFlow U X (φ_i i q) q) := hanti hφ_mem.2
      linarith [hφ_mem.1]
    have hτ₂_lower : τ_neg1 q - (k : ℝ) - 11 / 4 ≤ τ₂ x_k1 := by
      have hterm_ge : ∀ i : ι,
          μ_i i q * (τ_neg1 q - (k : ℝ) - 11 / 4) ≤ term_i i x_k1 := by
        intro i
        dsimp only [term_i]
        rw [hq_eq]
        split_ifs with hqB
        · exact mul_le_mul_of_nonneg_left (hσ_lower i hqB) (hμ_nonneg i q)
        · have hμ0 : μ_i i q = 0 := notMem_support.mp fun h ↦
            hqB (hμ_tsupport i (subset_closure h))
          simp [hμ0]
      have hsum_ge : ∑ i : ι, μ_i i q * (τ_neg1 q - (k : ℝ) - 11 / 4) ≤ ∑ i : ι, term_i i x_k1 :=
        Finset.sum_le_sum fun i _ ↦ hterm_ge i
      rw [← Finset.sum_mul, hμ_sum] at hsum_ge
      obtain ⟨_, hν1⟩ := hν₁_bds q
      have h1_ge : (1 - ν₁ q) * (τ_neg1 q - (k : ℝ) - 11 / 4) ≤
          (1 - ν₁ q) * (τ_neg1 q - (k : ℝ) - 5 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hν1)
      calc τ_neg1 q - (k : ℝ) - 11 / 4
          = (1 - ν₁ q) * (τ_neg1 q - (k : ℝ) - 11 / 4) +
              ν₁ q * (τ_neg1 q - (k : ℝ) - 11 / 4) := by ring
        _ ≤ (1 - ν₁ q) * (τ_neg1 q - (k : ℝ) - 5 / 2) + ∑ i : ι, term_i i x_k1 :=
              add_le_add h1_ge hsum_ge
        _ = τ₂ x_k1 := by
              dsimp only [τ₂]; rw [hq_eq, hτ₁_val]
    let f : ℝ → ℝ := fun u ↦ τ (ODE.localFlow U X u q)
    have hf_deriv : ∀ u ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        HasDerivWithinAt f (Dynamics.orbitalDeriv X τ (ODE.localFlow U X u q))
          (Icc (k : ℝ) ((k : ℝ) + 1)) u := fun u _ ↦
      (ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
        ((ODE.isCompleteOn_iff.mp hc) q hq_diff.1 u)).hasDerivWithinAt
    have hf_le_deriv : ∀ u ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
        deriv f u ≤ -(k : ℝ) - 3 := by
      intro u hu
      have hd := (ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
        ((ODE.isCompleteOn_iff.mp hc) q hq_diff.1 u)).deriv
      rw [hd]
      have hmem_im : ODE.localFlow U X u q ∈
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X p.1 p.2) ''
            (Icc (k : ℝ) ((k : ℝ) + 1) ×ˢ closure W) :=
        ⟨(u, q), ⟨Ioo_subset_Icc_self hu, hqW⟩, rfl⟩
      exact hbound _ hmem_im
    have hf_mvt : f ((k : ℝ) + 1) - f (k : ℝ) ≤ (-(k : ℝ) - 3) * (((k : ℝ) + 1) - (k : ℝ)) := by
      let g : ℝ → ℝ := fun u ↦ f u - (-(k : ℝ) - 3) * u
      have hg_cont : ContinuousOn g (Icc (k : ℝ) ((k : ℝ) + 1)) := by
        intro u hu
        exact ((hf_deriv u hu).continuousWithinAt).sub
          (continuous_const.mul continuous_id).continuousWithinAt
      have hg_anti : AntitoneOn g (Icc (k : ℝ) ((k : ℝ) + 1)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (k : ℝ) ((k : ℝ) + 1)) hg_cont
          (fun u hu ↦ ((ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
            ((ODE.isCompleteOn_iff.mp hc) q hq_diff.1 u)).sub
            ((hasDerivAt_id u).const_mul (-(k : ℝ) - 3))).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ ?_)
        have hu' : u ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := by simpa [interior_Icc] using hu
        have hg_deriv : HasDerivAt g (deriv f u - (-(k : ℝ) - 3)) u := by
          have hd_f := ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
            ((ODE.isCompleteOn_iff.mp hc) q hq_diff.1 u)
          have hd_f' : HasDerivAt f (deriv f u) u := by
            rw [hd_f.deriv]; exact hd_f
          have hd_mul : HasDerivAt (fun y : ℝ ↦ (-(k : ℝ) - 3) * y) (-(k : ℝ) - 3) u :=
            ((hasDerivAt_id u).const_mul (-(k : ℝ) - 3)).congr_deriv (mul_one _)
          exact hd_f'.sub hd_mul
        rw [hg_deriv.deriv]
        linarith [hf_le_deriv u hu']
      have hgle := hg_anti (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
        (by linarith)
      dsimp only [g] at hgle
      linarith
    have hanti := strictAnti_comp_localFlow hl hU hX hc hτ.contDiffOn hneg hq_diff
    have hf_k_lt : f (k : ℝ) < τ_neg1 q := by
      have hk1 : (-1 : ℝ) < (k : ℝ) := by
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact hanti hk1
    have hτ_upper : τ x_k1 < τ_neg1 q - (k : ℝ) - 3 := by
      change f ((k : ℝ) + 1) < τ_neg1 q - (k : ℝ) - 3
      linarith
    linarith
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ t ∈ Icc ((k : ℝ) + 1 - 2 * ε) ((k : ℝ) + 1), ∀ q ∈ closure W,
        τ (ODE.localFlow U X t q) < τ₂ (ODE.localFlow U X t q) := by
    let g_diff : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
      τ₂ (ODE.localFlow U X p.1 p.2) - τ (ODE.localFlow U X p.1 p.2)
    have hg_cont : ContinuousOn g_diff (Set.univ ×ˢ closure W) := by
      have hfl_into_tube : ∀ p ∈ Set.univ ×ˢ closure W,
          ODE.localFlow U X p.1 p.2 ∈ flowTube U X τ₀ s := fun p hp ↦
        localFlow_mem_flowTube (hclW_sub_lvl hp.2) p.1
      have hfl_u : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          ODE.localFlow U X p.1 p.2) (Set.univ ×ˢ closure W) :=
        (hc.contDiffOn_localFlow hl hU hX).continuousOn.comp continuousOn_id
          fun _ hp ↦ ⟨trivial, hclW_sub_U hp.2⟩
      exact (hτ₂_cd.continuousOn.comp hfl_u hfl_into_tube).sub
        (hτ.contDiffOn.continuousOn.comp hfl_u fun p hp ↦
          hc.localFlow_mem p.1 (hclW_sub_U hp.2))
    have hopen_pos : ∀ q ∈ closure W, ∃ δ > 0, ∀ t ∈ Metric.ball ((k : ℝ) + 1) δ,
        ∀ q' ∈ Metric.ball q δ ∩ closure W, 0 < g_diff (t, q') := by
      intro q hq
      have hpos0 : 0 < g_diff ((k : ℝ) + 1, q) := sub_pos.mpr (hτ_gap_k1 q hq)
      have hnhds : g_diff ⁻¹' Ioi 0 ∈ 𝓝[Set.univ ×ˢ closure W] ((k : ℝ) + 1, q) :=
        (hg_cont ((k : ℝ) + 1, q) ⟨trivial, hq⟩).preimage_mem_nhdsWithin
          (isOpen_Ioi.mem_nhds hpos0)
      rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hnhds
      obtain ⟨I_t, hI_t, V_q, hV_q, hIV_sub⟩ := hnhds
      have hI_t' : I_t ∈ 𝓝 ((k : ℝ) + 1) := by rwa [nhdsWithin_univ] at hI_t
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hI_t'
      obtain ⟨O, hO_open, hq_O, hO_sub⟩ := mem_nhdsWithin.mp hV_q
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp hO_open q hq_O
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht q' hq' ↦ ?_⟩
      exact hIV_sub ⟨hδ₁_sub (Metric.ball_subset_ball (min_le_left _ _) ht),
        hO_sub ⟨hδ₂_sub (Metric.ball_subset_ball (min_le_right _ _) hq'.1), hq'.2⟩⟩
    choose δ_f hδ_pos hδ_sub using hopen_pos
    have hcov_W : closure W ⊆ ⋃ p : {q // q ∈ closure W}, Metric.ball p.1 (δ_f p.1 p.2) :=
      fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hδ_pos q hq)⟩
    obtain ⟨F_W, hF_W⟩ := hclW_compact.elim_finite_subcover
      (fun p : {q // q ∈ closure W} ↦ Metric.ball p.1 (δ_f p.1 p.2))
      (fun _ ↦ Metric.isOpen_ball) hcov_W
    rcases F_W.eq_empty_or_nonempty with rfl | hFW_ne
    · refine ⟨1 / 4, by norm_num, by norm_num, fun t _ q hq ↦ ?_⟩
      have hmem := hF_W hq
      simp at hmem
    · let ε₀ : ℝ := F_W.inf' hFW_ne fun p ↦ δ_f p.1 p.2
      have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hFW_ne).mpr fun p _ ↦ hδ_pos p.1 p.2
      let ε : ℝ := min (ε₀ / 3) (1 / 4)
      have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
      have hε_lt : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
      refine ⟨ε, hε_pos, hε_lt, fun t ht q hq ↦ ?_⟩
      obtain ⟨p, hpF, hqp⟩ := mem_iUnion₂.mp (hF_W hq)
      have hδ_ge : ε₀ ≤ δ_f p.1 p.2 := Finset.inf'_le _ hpF
      have ht_ball : t ∈ Metric.ball ((k : ℝ) + 1) (δ_f p.1 p.2) := by
        rw [Metric.mem_ball, Real.dist_eq]
        have h1 : (k : ℝ) + 1 - 2 * ε ≤ t := ht.1
        have h2 : t ≤ (k : ℝ) + 1 := ht.2
        have h3 : 2 * ε < δ_f p.1 p.2 := by
          have hle1 : ε ≤ ε₀ / 3 := min_le_left _ _
          linarith
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
        linarith
      have hpos_g := hδ_sub p.1 p.2 t ht_ball q ⟨hqp, hq⟩
      exact sub_pos.mp hpos_g
  obtain ⟨ε, hε_pos, hε_lt, hτ_lt_τ₂⟩ := hε_exists
  let μ₃ : ℝ → ℝ := smoothCutoffIcc ((k : ℝ) + 1 - 2 * ε) ((k : ℝ) + 1 - ε)
  have hμ₃_hab : (k : ℝ) + 1 - 2 * ε < (k : ℝ) + 1 - ε := by linarith
  have hμ₃_cd : ContDiff ℝ (⊤ : ℕ∞) μ₃ := smoothCutoffIcc_contDiff _ _
  have hμ₃_zero : ∀ t ≤ (k : ℝ) + 1 - 2 * ε, μ₃ t = 0 := fun _ ht ↦
    smoothCutoffIcc_zero_of_le hμ₃_hab ht
  have hμ₃_one : ∀ t, (k : ℝ) + 1 - ε ≤ t → μ₃ t = 1 := fun _ ht ↦
    smoothCutoffIcc_one_of_le hμ₃_hab ht
  have hμ₃_bds : ∀ t, 0 ≤ μ₃ t ∧ μ₃ t ≤ 1 := fun t ↦
    ⟨smoothCutoffIcc_nonneg _ _ t, smoothCutoffIcc_le_one _ _ t⟩
  have hμ₃_deriv_nonneg : ∀ t, 0 ≤ deriv μ₃ t :=
    smoothCutoffIcc_deriv_nonneg hμ₃_hab
  let τ₃ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 - μ₃ (tCoord x)) * τ₂ x + μ₃ (tCoord x) * τ x
  have hτ₃_cd : ContDiffOn ℝ l τ₃ (flowTube U X τ₀ s) := by
    have h1 : ContDiffOn ℝ l (fun x ↦ 1 - μ₃ (tCoord x)) (flowTube U X τ₀ s) :=
      contDiffOn_const.sub ((hμ₃_cd.of_le (by exact_mod_cast (le_top : l ≤ ⊤))).contDiffOn.comp
        ht_cd fun _ _ ↦ mem_univ _)
    have h2 : ContDiffOn ℝ l (fun x ↦ μ₃ (tCoord x)) (flowTube U X τ₀ s) :=
      (hμ₃_cd.of_le (by exact_mod_cast (le_top : l ≤ ⊤))).contDiffOn.comp ht_cd
        fun _ _ ↦ mem_univ _
    have h3 : ContDiffOn ℝ l τ (flowTube U X τ₀ s) :=
      hτ.contDiffOn.comp contDiffOn_id fun _ hx ↦ (flowTube_subset hl hU hX hc τ₀ s hx).1
    exact (h1.mul hτ₂_cd).add (h2.mul h3)
  have hτ₃_diff : DifferentiableOn ℝ τ₃ (flowTube U X τ₀ s) :=
    (hτ₃_cd.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  have hτ₃_eq_τ₂ : ∀ x ∈ flowTube U X τ₀ s, tCoord x ≤ (k : ℝ) + 1 - 2 * ε → τ₃ x = τ₂ x := by
    intro x _ ht
    dsimp only [τ₃]
    rw [hμ₃_zero _ ht, sub_zero, one_mul, zero_mul, add_zero]
  have hτ₃_eq_τ : ∀ x ∈ flowTube U X τ₀ s, (k : ℝ) + 1 - ε ≤ tCoord x → τ₃ x = τ x := by
    intro x _ ht
    dsimp only [τ₃]
    rw [hμ₃_one _ ht, sub_self, zero_mul, zero_add, one_mul]
  have hτ₃_orb_lt : ∀ x ∈ flowTube U X τ₀ s, tCoord x < (k : ℝ) + 1 - 2 * ε →
      Dynamics.orbitalDeriv X τ₃ x = Dynamics.orbitalDeriv X τ₂ x := by
    intro x hx hlt
    have hev : τ₃ =ᶠ[𝓝 x] τ₂ := by
      filter_upwards [hopen_tube.mem_nhds hx,
        (ht_at_tube x hx).tendsto.eventually (Iio_mem_nhds hlt)] with y hy hy_lt
      exact hτ₃_eq_τ₂ y hy hy_lt.le
    exact Dynamics.orbitalDeriv_congr_nhds rfl hev
  have hτ₃_orb_gt : ∀ x ∈ flowTube U X τ₀ s, (k : ℝ) + 1 - ε < tCoord x →
      Dynamics.orbitalDeriv X τ₃ x = Dynamics.orbitalDeriv X τ x := by
    intro x hx hgt
    have hev : τ₃ =ᶠ[𝓝 x] τ := by
      filter_upwards [hopen_tube.mem_nhds hx,
        (ht_at_tube x hx).tendsto.eventually (Ioi_mem_nhds hgt)] with y hy hy_gt
      exact hτ₃_eq_τ y hy hy_gt.le
    exact Dynamics.orbitalDeriv_congr_nhds rfl hev
  have hτ₃_orb_neg : ∀ x ∈ flowTube U X τ₀ s, qCoord x ∈ closure W →
      Dynamics.orbitalDeriv X τ₃ x < 0 := by
    intro x hx hqW
    have hx_diff := flowTube_subset hl hU hX hc τ₀ s hx
    have hq_mem := flowBoxProj_mem_levelHyperSurface hx
    have hq_diff := levelHyperSurface_subset_diff hq_mem
    have hτ₃_at : DifferentiableAt ℝ τ₃ x := hτ₃_diff.differentiableAt (hopen_tube.mem_nhds hx)
    rcases lt_or_ge (tCoord x) ((k : ℝ) + 1 - 2 * ε) with hlt | hge
    · rw [hτ₃_orb_lt x hx hlt]
      exact hτ₂_orb_neg x hx
    · rcases lt_or_ge ((k : ℝ) + 1 - ε) (tCoord x) with hgt | hle
      · rw [hτ₃_orb_gt x hx hgt]
        exact hneg x hx_diff
      · have hcomp_deriv : HasDerivAt (fun u : ℝ ↦ τ₃ (ODE.localFlow U X u (qCoord x)))
            ((1 - μ₃ (tCoord x)) * Dynamics.orbitalDeriv X τ₂ x +
              μ₃ (tCoord x) * Dynamics.orbitalDeriv X τ x +
              deriv μ₃ (tCoord x) * (τ x - τ₂ x)) (tCoord x) := by
          let f₂ : ℝ → ℝ := fun u ↦ τ₂ (ODE.localFlow U X u (qCoord x))
          let f_τ : ℝ → ℝ := fun u ↦ τ (ODE.localFlow U X u (qCoord x))
          have hf₂ : HasDerivAt f₂ (Dynamics.orbitalDeriv X τ₂ x) (tCoord x) := by
            have hrec := localFlow_flowBoxTime_flowBoxProj hx
            have hτ₂_at := hτ₂_diff.differentiableAt (hopen_tube.mem_nhds hx)
            have hτ₂_at' : HasFDerivAt τ₂ (fderiv ℝ τ₂ x)
                (ODE.localFlow U X (tCoord x) (qCoord x)) := by
              rw [hrec]; exact hτ₂_at.hasFDerivAt
            have hd := hτ₂_at'.comp_hasDerivAt (tCoord x)
              (hc.hasDerivAt_localFlow hU hX1 (tCoord x) hq_diff.1)
            rw [hrec] at hd
            exact hd.congr_deriv (Dynamics.orbitalDeriv_def X τ₂ x).symm
          have hf_τ : HasDerivAt f_τ (Dynamics.orbitalDeriv X τ x) (tCoord x) := by
            have hrec := localFlow_flowBoxTime_flowBoxProj hx
            have hd := ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
              ((ODE.isCompleteOn_iff.mp hc) (qCoord x) hq_diff.1 (tCoord x))
            rwa [hrec] at hd
          have hμ_at : HasDerivAt μ₃ (deriv μ₃ (tCoord x)) (tCoord x) :=
            (differentiable_smoothCutoffIcc _ _ (tCoord x)).hasDerivAt
          have h1μ : HasDerivAt (fun u ↦ 1 - μ₃ u) (-deriv μ₃ (tCoord x)) (tCoord x) :=
            ((hasDerivAt_const (tCoord x) (1 : ℝ)).sub hμ_at).congr_deriv (by ring)
          have hsum := (h1μ.mul hf₂).add (hμ_at.mul hf_τ)
          have hfn_eq : (fun u : ℝ ↦ τ₃ (ODE.localFlow U X u (qCoord x))) =
              fun u ↦ (1 - μ₃ u) * f₂ u + μ₃ u * f_τ u := by
            funext u
            dsimp only [τ₃, f₂, f_τ, tCoord]
            rw [flowBoxTime_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_mem u]
          rw [hfn_eq]
          refine hsum.congr_deriv ?_
          have hrec := localFlow_flowBoxTime_flowBoxProj hx
          dsimp only [f₂, f_τ]
          rw [hrec]
          ring
        have horb_eq : Dynamics.orbitalDeriv X τ₃ x =
            (1 - μ₃ (tCoord x)) * Dynamics.orbitalDeriv X τ₂ x +
              μ₃ (tCoord x) * Dynamics.orbitalDeriv X τ x +
              deriv μ₃ (tCoord x) * (τ x - τ₂ x) := by
          have hrec := localFlow_flowBoxTime_flowBoxProj hx
          have hτ₃_at' : HasFDerivAt τ₃ (fderiv ℝ τ₃ x)
              (ODE.localFlow U X (tCoord x) (qCoord x)) := by
            rw [hrec]; exact hτ₃_at.hasFDerivAt
          have hd := hτ₃_at'.comp_hasDerivAt (tCoord x)
            (hc.hasDerivAt_localFlow hU hX1 (tCoord x) hq_diff.1)
          rw [hrec] at hd
          exact (hd.congr_deriv (Dynamics.orbitalDeriv_def X τ₃ x).symm).unique hcomp_deriv
        rw [horb_eq]
        obtain ⟨hμ0, hμ1⟩ := hμ₃_bds (tCoord x)
        have hconv_neg :
            (1 - μ₃ (tCoord x)) * Dynamics.orbitalDeriv X τ₂ x +
              μ₃ (tCoord x) * Dynamics.orbitalDeriv X τ x < 0 := by
          rcases eq_or_lt_of_le hμ1 with h_eq1 | h_lt1
          · rw [h_eq1, sub_self, zero_mul, zero_add, one_mul]
            exact hneg x hx_diff
          · have hpos : 0 < 1 - μ₃ (tCoord x) := sub_pos.mpr h_lt1
            have h1 : (1 - μ₃ (tCoord x)) * Dynamics.orbitalDeriv X τ₂ x < 0 :=
              mul_neg_of_pos_of_neg hpos (hτ₂_orb_neg x hx)
            have h2 : μ₃ (tCoord x) * Dynamics.orbitalDeriv X τ x ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hμ0 (hneg x hx_diff).le
            linarith
        have hdiff_le : τ x - τ₂ x ≤ 0 := by
          have ht_mem : tCoord x ∈ Icc ((k : ℝ) + 1 - 2 * ε) ((k : ℝ) + 1) :=
            ⟨hge, by linarith⟩
          have hgap := hτ_lt_τ₂ (tCoord x) ht_mem (qCoord x) hqW
          rw [localFlow_flowBoxTime_flowBoxProj hx] at hgap
          linarith
        have hterm2 : deriv μ₃ (tCoord x) * (τ x - τ₂ x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hμ₃_deriv_nonneg (tCoord x)) hdiff_le
        linarith
  have hW_rel : ∃ O_W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen O_W ∧ W = O_W ∩ levelHyperSurface U X τ₀ s :=
    hW.exists_isOpen_inter
  obtain ⟨O_W, hO_W_open, hW_eq⟩ := hW_rel
  have hclV_sub_OW : closure V ⊆ O_W := fun q hq ↦ by
    have hqW : q ∈ W := hVW hq
    rw [hW_eq] at hqW
    exact hqW.1
  have hshrink_between : ∀ (C O : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact C → IsOpen O → C ⊆ O →
      ∃ U' : Set (EuclideanSpace ℝ (Fin n)), IsOpen U' ∧ C ⊆ U' ∧ closure U' ⊆ O := by
    intro C O hC hO hCO
    have hball_ex : ∀ q ∈ C, ∃ r_q : ℝ, 0 < r_q ∧ Metric.closedBall q r_q ⊆ O := by
      intro q hq
      obtain ⟨r_q, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO q (hCO hq)
      exact ⟨r_q / 2, half_pos hr_pos,
        (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub⟩
    choose r_f hr_pos hr_sub using hball_ex
    obtain ⟨F_C, hF_C⟩ := hC.elim_finite_subcover
      (fun p : {q // q ∈ C} ↦ Metric.ball p.1 (r_f p.1 p.2))
      (fun _ ↦ Metric.isOpen_ball)
      fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr_pos q hq)⟩
    refine ⟨⋃ p ∈ F_C, Metric.ball p.1 (r_f p.1 p.2),
      isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hF_C, ?_⟩
    rw [F_C.closure_biUnion]
    intro x hx
    obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.mp hx
    exact hr_sub p.1 p.2 (Metric.closure_ball_subset_closedBall hxp)
  obtain ⟨O_V, hO_V_open, hclV_sub_OV, hclOV_sub_OW⟩ :=
    hshrink_between (closure V) O_W hclV_compact hO_W_open hclV_sub_OW
  obtain ⟨U_V, hU_V_open, hclV_sub_UV, hclUV_sub_OV⟩ :=
    hshrink_between (closure V) O_V hclV_compact hO_V_open hclV_sub_OV
  have hM_disj_slab : Disjoint M
      ((fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X p.1 p.2) ''
        (Icc (k : ℝ) ((k : ℝ) + 1) ×ˢ closure W)) := by
    rw [disjoint_left]
    intro p hpM hpS
    have h1 := hU_M_orb p (hMU_M hpM)
    have h2 := hbound p hpS
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨ν₂, hν₂_cd, hν₂_bds, hν₂_supp, hν₂_one⟩ :=
    exists_contDiff_ambient_cutoff isClosed_closure hO_V_open hclUV_sub_OV
  let K_W : Set (EuclideanSpace ℝ (Fin n)) := closure O_V ∩ closure W
  have hK_W_closed : IsClosed K_W := isClosed_closure.inter hclW_compact.isClosed
  have hK_W_compact : IsCompact K_W :=
    hclW_compact.of_isClosed_subset hK_W_closed inter_subset_right
  have hK_W_sub_W : K_W ⊆ W := by
    intro q ⟨hq_OV, hq_W⟩
    rw [hW_eq]
    exact ⟨hclOV_sub_OW hq_OV, hclW_sub_lvl hq_W⟩
  let T_supp : ℝ := (k : ℝ) + 1 - ε / 2
  let K_supp : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X p.1 p.2) ''
      (Icc (-T_supp) T_supp ×ˢ K_W)
  have hK_supp_compact : IsCompact K_supp := by
    have hΦ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ODE.localFlow U X p.1 p.2) (Icc (-T_supp) T_supp ×ˢ K_W) :=
      (hc.contDiffOn_localFlow hl hU hX).continuousOn.comp continuousOn_id
        fun p hp ↦ ⟨trivial, hclW_sub_U hp.2.2⟩
    exact (isCompact_Icc.prod hK_W_compact).image_of_continuousOn hΦ_cont
  have hK_supp_sub_boxW : K_supp ⊆ flowBox U X W ((k : ℝ) + 1) := by
    rintro x ⟨⟨t, q⟩, ⟨ht, hqK⟩, rfl⟩
    have ht1 : -T_supp ≤ t := ht.1
    have ht2 : t ≤ T_supp := ht.2
    have hlt : |t| < (k : ℝ) + 1 := by
      rw [abs_lt]
      dsimp only [T_supp] at ht1 ht2
      constructor <;> linarith
    exact mem_flowBox_iff.mpr ⟨t, abs_lt.mp hlt, q, hK_W_sub_W hqK, rfl⟩
  let τ_tilde : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if x ∈ flowBox U X W ((k : ℝ) + 1) then
      ν₂ (qCoord x) * τ₃ x + (1 - ν₂ (qCoord x)) * τ x
    else τ x
  have hτ_tilde_eq_out : EqOn τ_tilde τ (U \ flowBox U X W ((k : ℝ) + 1)) := by
    intro x hx
    dsimp only [τ_tilde]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.2
  have hτ_tilde_eq_out_K : EqOn τ_tilde τ (U \ K_supp) := by
    intro x hx
    by_cases hx_box : x ∈ flowBox U X W ((k : ℝ) + 1)
    · obtain ⟨t, _, q, hqW, rfl⟩ := mem_flowBox_iff.mp hx_box
      have hq_lvl := hW.subset_levelHyperSurface hqW
      have hx_tube : ODE.localFlow U X t q ∈ flowTube U X τ₀ s :=
        localFlow_mem_flowTube hq_lvl t
      have ht_eq : tCoord (ODE.localFlow U X t q) = t :=
        flowBoxTime_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_lvl t
      have hq_eq : qCoord (ODE.localFlow U X t q) = q :=
        flowBoxProj_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_lvl t
      have hnot_in : ¬(t ∈ Icc (-T_supp) T_supp ∧ q ∈ K_W) := fun h ↦
        hx.2 ⟨(t, q), h, rfl⟩
      dsimp only [τ_tilde]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_box h, hq_eq]
      rcases not_and_or.mp hnot_in with ht_not | hq_not
      · have ht_or : t < -T_supp ∨ T_supp < t := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht_not
          exact ht_not
        rcases ht_or with ht_lo | ht_hi
        · have h_le : t ≤ -3 / 2 := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            dsimp only [T_supp] at ht_lo
            linarith
          have hτ₁_eq : τ₁ (ODE.localFlow U X t q) = τ (ODE.localFlow U X t q) :=
            hτ₁_lt _ hx_tube (by rw [ht_eq]; exact h_le)
          have hσ_eq : ∀ i : ι, q ∈ B_i i →
              σ_i i (ODE.localFlow U X t q) = τ (ODE.localFlow U X t q) :=
            fun i hqB ↦ by
              have hφ_gt : (-7 / 4 : ℝ) < φ_i i q := (hφ_i_Ioo i q hqB).1
              have ht_le_φ : t ≤ φ_i i q := by
                have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                dsimp only [T_supp] at ht_lo
                linarith
              exact (hσ_i_props i _ hx_tube (by rw [hq_eq]; exact hqB)).1
                (by rw [ht_eq, hq_eq]; exact ht_le_φ)
          have hτ₂_eq : τ₂ (ODE.localFlow U X t q) = τ (ODE.localFlow U X t q) := by
            dsimp only [τ₂, term_i]
            rw [hq_eq, hτ₁_eq]
            have hterm_eq : ∀ i : ι,
                (if q ∈ B_i i then μ_i i q * σ_i i (ODE.localFlow U X t q) else 0) =
                  μ_i i q * τ (ODE.localFlow U X t q) := by
              intro i
              split_ifs with hqB
              · rw [hσ_eq i hqB]
              · have hμ0 : μ_i i q = 0 := notMem_support.mp fun h ↦
                  hqB (hμ_tsupport i (subset_closure h))
                simp [hμ0]
            simp_rw [hterm_eq, ← Finset.sum_mul, hμ_sum]
            ring
          have hτ₃_eq : τ₃ (ODE.localFlow U X t q) = τ (ODE.localFlow U X t q) := by
            have hle3 : tCoord (ODE.localFlow U X t q) ≤ (k : ℝ) + 1 - 2 * ε := by
              rw [ht_eq]
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              dsimp only [T_supp] at ht_lo
              linarith
            rw [hτ₃_eq_τ₂ _ hx_tube hle3, hτ₂_eq]
          rw [hτ₃_eq]
          ring
        · have hge3 : (k : ℝ) + 1 - ε ≤ tCoord (ODE.localFlow U X t q) := by
            rw [ht_eq]
            dsimp only [T_supp] at ht_hi
            linarith
          rw [hτ₃_eq_τ _ hx_tube hge3]
          ring
      · have hnot_OV : q ∉ closure O_V := fun h ↦ hq_not ⟨h, subset_closure hqW⟩
        have hν0 : ν₂ q = 0 := notMem_support.mp fun h ↦
          hnot_OV (subset_closure (by rwa [hν₂_supp] at h))
        rw [hν0]
        ring
    · dsimp only [τ_tilde]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hx_box
  have hτ_tilde_cd : ContDiffOn ℝ l τ_tilde U := by
    intro x hx
    by_cases hx_K : x ∈ K_supp
    · have hx_box : x ∈ flowBox U X W ((k : ℝ) + 1) := hK_supp_sub_boxW hx_K
      have hev : τ_tilde =ᶠ[𝓝 x] fun y ↦ ν₂ (qCoord y) * τ₃ y + (1 - ν₂ (qCoord y)) * τ y := by
        filter_upwards [hboxW_open.mem_nhds hx_box] with y hy
        dsimp only [τ_tilde]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
      have hcd_box : ContDiffOn ℝ l (fun y ↦ ν₂ (qCoord y) * τ₃ y + (1 - ν₂ (qCoord y)) * τ y)
          (flowBox U X W ((k : ℝ) + 1)) := by
        have hνq : ContDiffOn ℝ l (fun y ↦ ν₂ (qCoord y)) (flowBox U X W ((k : ℝ) + 1)) :=
          (hν₂_cd.of_le (by exact_mod_cast (le_top : l ≤ ⊤))).contDiffOn.comp
            (hq_cd.mono hboxW_sub_tube) fun _ _ ↦ mem_univ _
        have h1νq : ContDiffOn ℝ l (fun y ↦ 1 - ν₂ (qCoord y)) (flowBox U X W ((k : ℝ) + 1)) :=
          contDiffOn_const.sub hνq
        have hτ₃_box : ContDiffOn ℝ l τ₃ (flowBox U X W ((k : ℝ) + 1)) :=
          hτ₃_cd.mono hboxW_sub_tube
        have hτ_box : ContDiffOn ℝ l τ (flowBox U X W ((k : ℝ) + 1)) :=
          hτ.contDiffOn.mono (hboxW_sub_diff.trans sdiff_subset)
        exact (hνq.mul hτ₃_box).add (h1νq.mul hτ_box)
      exact ((hcd_box.contDiffAt (hboxW_open.mem_nhds hx_box)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hopen_out : IsOpen (U \ K_supp) := hU.sdiff hK_supp_compact.isClosed
      have hev : τ_tilde =ᶠ[𝓝 x] τ :=
        Filter.eventually_of_mem (hopen_out.mem_nhds ⟨hx, hx_K⟩) fun y hy ↦ hτ_tilde_eq_out_K hy
      exact ((hτ.contDiffOn.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
        hev).contDiffWithinAt
  have hτ_tilde_diff : DifferentiableOn ℝ τ_tilde U :=
    (hτ_tilde_cd.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  have horb_τ_tilde_box : ∀ x ∈ flowBox U X W ((k : ℝ) + 1),
      Dynamics.orbitalDeriv X τ_tilde x =
        ν₂ (qCoord x) * Dynamics.orbitalDeriv X τ₃ x +
          (1 - ν₂ (qCoord x)) * Dynamics.orbitalDeriv X τ x := by
    intro x hx
    have hx_tube := hboxW_sub_tube hx
    have hx_diff := hboxW_sub_diff hx
    have hev : τ_tilde =ᶠ[𝓝 x] fun y ↦ ν₂ (qCoord y) * τ₃ y + (1 - ν₂ (qCoord y)) * τ y := by
      filter_upwards [hboxW_open.mem_nhds hx] with y hy
      dsimp only [τ_tilde]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have hνq_at : DifferentiableAt ℝ (fun y ↦ ν₂ (qCoord y)) x :=
      ((hν₂_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt.comp x
        ((hq_cd.contDiffAt (hopen_tube.mem_nhds hx_tube)).of_le
          (by exact_mod_cast hl))).differentiableAt one_ne_zero
    have h1νq_at : DifferentiableAt ℝ (fun y ↦ 1 - ν₂ (qCoord y)) x :=
      (differentiableAt_const 1).fun_sub hνq_at
    have hτ₃_at : DifferentiableAt ℝ τ₃ x :=
      hτ₃_diff.differentiableAt (hopen_tube.mem_nhds hx_tube)
    have hτ_at : DifferentiableAt ℝ τ x := hτ_diff.differentiableAt (hU.mem_nhds hx_diff.1)
    have horb_νq : Dynamics.orbitalDeriv X (fun y ↦ ν₂ (qCoord y)) x = 0 :=
      horb_qConst ν₂ hν₂_cd hx_tube
    have horb_1νq : Dynamics.orbitalDeriv X (fun y ↦ 1 - ν₂ (qCoord y)) x = 0 := by
      rw [Dynamics.orbitalDeriv_sub X (differentiableAt_const 1) hνq_at,
        Dynamics.orbitalDeriv_const, horb_νq, sub_zero]
    rw [Dynamics.orbitalDeriv_congr_nhds rfl hev,
      Dynamics.orbitalDeriv_add X (hνq_at.fun_mul hτ₃_at) (h1νq_at.fun_mul hτ_at),
      Dynamics.orbitalDeriv_mul X hνq_at hτ₃_at, Dynamics.orbitalDeriv_mul X h1νq_at hτ_at,
      horb_νq, horb_1νq, mul_zero, mul_zero, add_zero, add_zero]
  have hτ_tilde_neg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X,
      Dynamics.orbitalDeriv X τ_tilde p < 0 := by
    intro p hp
    by_cases hpK : p ∈ K_supp
    · have hp_box := hK_supp_sub_boxW hpK
      have hp_tube := hboxW_sub_tube hp_box
      obtain ⟨⟨t, q⟩, ⟨_, hqK⟩, rfl⟩ := hpK
      have hq_lvl := hW.subset_levelHyperSurface (hK_W_sub_W hqK)
      have hq_clW : q ∈ closure W := hqK.2
      have hq_eq : qCoord (ODE.localFlow U X t q) = q :=
        flowBoxProj_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_lvl t
      rw [horb_τ_tilde_box _ hp_box]
      obtain ⟨hν0, hν1⟩ := hν₂_bds (qCoord (ODE.localFlow U X t q))
      have horb3 : Dynamics.orbitalDeriv X τ₃ (ODE.localFlow U X t q) < 0 :=
        hτ₃_orb_neg _ hp_tube (by rw [hq_eq]; exact hq_clW)
      rcases eq_or_lt_of_le hν1 with hν_eq1 | hν_lt1
      · rw [hν_eq1, sub_self, zero_mul, add_zero, one_mul]
        exact horb3
      · have h1 : ν₂ (qCoord (ODE.localFlow U X t q)) *
            Dynamics.orbitalDeriv X τ₃ (ODE.localFlow U X t q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hν0 horb3.le
        have h2 : (1 - ν₂ (qCoord (ODE.localFlow U X t q))) *
            Dynamics.orbitalDeriv X τ (ODE.localFlow U X t q) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hν_lt1) (hneg _ hp)
        linarith
    · have hopen_out : IsOpen (U \ K_supp) := hU.sdiff hK_supp_compact.isClosed
      have hev : τ_tilde =ᶠ[𝓝 p] τ :=
        Filter.eventually_of_mem (hopen_out.mem_nhds ⟨hp.1, hpK⟩) fun y hy ↦ hτ_tilde_eq_out_K hy
      rw [Dynamics.orbitalDeriv_congr_nhds rfl hev]
      exact hneg p hp
  let U_tilde : Set (EuclideanSpace ℝ (Fin n)) :=
    interior {p ∈ U | Dynamics.orbitalDeriv X τ_tilde p = -1}
  have hU_tilde_open : IsOpen U_tilde := isOpen_interior
  have hU_tilde_sub : U_tilde ⊆ U := interior_subset.trans fun _ h ↦ h.1
  have hU_tilde_orb : ∀ p ∈ U_tilde, Dynamics.orbitalDeriv X τ_tilde p = -1 :=
    fun _ hp ↦ (interior_subset hp).2
  have hboxV_in_U_tilde : closedFlowBox U X V 1 ⊆ U_tilde := by
    intro x hx
    rw [mem_interior]
    obtain ⟨t, ht, q, hqV, rfl⟩ := mem_closedFlowBox_iff.mp hx
    have hq_lvl := hV.closure_subset_levelHyperSurface hτ₀_1 hqV
    have hx_box : ODE.localFlow U X t q ∈ flowBox U X W ((k : ℝ) + 1) :=
      hboxV_sub_boxW (mem_closedFlowBox_iff.mpr ⟨t, ht, q, hqV, rfl⟩)
    have hx_tube : ODE.localFlow U X t q ∈ flowTube U X τ₀ s := hboxW_sub_tube hx_box
    have ht_eq : tCoord (ODE.localFlow U X t q) = t :=
      flowBoxTime_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_lvl t
    have hq_eq : qCoord (ODE.localFlow U X t q) = q :=
      flowBoxProj_localFlow hl hU hX hc hτ₀_cd hneg₀ hq_lvl t
    have hnhds_prop : ∀ᶠ y in 𝓝 (ODE.localFlow U X t q),
        y ∈ {p ∈ U | Dynamics.orbitalDeriv X τ_tilde p = -1} := by
      have hν_nhds : ∀ᶠ y in 𝓝 (ODE.localFlow U X t q), ν₂ (qCoord y) = 1 := by
        have hq_UV : qCoord (ODE.localFlow U X t q) ∈ U_V := by
          rw [hq_eq]; exact hclV_sub_UV hqV
        filter_upwards [(hq_at_tube _ hx_tube).tendsto.eventually (hU_V_open.mem_nhds hq_UV)]
          with y hy
        exact (hν₂_one (qCoord y)).mp (subset_closure hy)
      have ht_lt_nhds : ∀ᶠ y in 𝓝 (ODE.localFlow U X t q),
          tCoord y < (k : ℝ) + 1 - 2 * ε := by
        have hlt3 : tCoord (ODE.localFlow U X t q) < (k : ℝ) + 1 - 2 * ε := by
          rw [ht_eq]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith [ht.2]
        exact (ht_at_tube _ hx_tube).tendsto.eventually (Iio_mem_nhds hlt3)
      have ht_gt_nhds : ∀ᶠ y in 𝓝 (ODE.localFlow U X t q), -5 / 4 < tCoord y := by
        have hgt1 : (-5 / 4 : ℝ) < tCoord (ODE.localFlow U X t q) := by
          rw [ht_eq]
          linarith [ht.1]
        exact (ht_at_tube _ hx_tube).tendsto.eventually (Ioi_mem_nhds hgt1)
      have hφ_lt_nhds : ∀ i : ι, ∀ᶠ y in 𝓝 (ODE.localFlow U X t q),
          qCoord y ∉ tsupport (μ_i i) ∨
            (qCoord y ∈ B_i i ∧ φ_i i (qCoord y) < tCoord y) := by
        intro i
        by_cases hqB : q ∈ B_i i
        · have hqB' : qCoord (ODE.localFlow U X t q) ∈ B_i i := by rwa [hq_eq]
          have hφ_at : ContinuousAt (fun y ↦ φ_i i (qCoord y)) (ODE.localFlow U X t q) :=
            ((((hφ_cd (q_i i) (hq_i i)).contDiffAt ((hB_i_open i).mem_nhds hqB')).of_le
              (by exact_mod_cast hl : (1 : ℕ∞ω) ≤ l)).continuousAt).comp
                (hq_at_tube _ hx_tube)
          have hlt_φ : φ_i i (qCoord (ODE.localFlow U X t q)) <
              tCoord (ODE.localFlow U X t q) := by
            rw [hq_eq, ht_eq]
            linarith [(hφ_i_Ioo i q hqB).2, ht.1]
          have hdiff_lt : ∀ᶠ y in 𝓝 (ODE.localFlow U X t q),
              φ_i i (qCoord y) < tCoord y := by
            have hneg0 : φ_i i (qCoord (ODE.localFlow U X t q)) -
                tCoord (ODE.localFlow U X t q) < 0 := sub_neg.mpr hlt_φ
            exact ((hφ_at.sub (ht_at_tube _ hx_tube)).tendsto.eventually
              (Iio_mem_nhds hneg0)).mono fun y hy ↦ sub_neg.mp hy
          filter_upwards [(hq_at_tube _ hx_tube).tendsto.eventually ((hB_i_open i).mem_nhds hqB'),
            hdiff_lt] with y hyB hy_lt
          exact Or.inr ⟨hyB, hy_lt⟩
        · have hnot_tsupp : qCoord (ODE.localFlow U X t q) ∉ tsupport (μ_i i) := by
            rw [hq_eq]; exact fun h ↦ hqB (hμ_tsupport i h)
          filter_upwards [(hq_at_tube _ hx_tube).tendsto.eventually
            (isClosed_closure.isOpen_compl.mem_nhds hnot_tsupp)] with y hy
          exact Or.inl hy
      have hfin_nhds : ∀ᶠ y in 𝓝 (ODE.localFlow U X t q),
          ∀ i : ι, qCoord y ∉ tsupport (μ_i i) ∨
            (qCoord y ∈ B_i i ∧ φ_i i (qCoord y) < tCoord y) :=
        Filter.eventually_all.mpr hφ_lt_nhds
      filter_upwards [hboxW_open.mem_nhds hx_box, hν_nhds, ht_lt_nhds, ht_gt_nhds, hfin_nhds]
        with y hy_box hy_ν hy_lt hy_gt hy_fin
      have hy_tube := hboxW_sub_tube hy_box
      have hy_diff := hboxW_sub_diff hy_box
      refine ⟨hy_diff.1, ?_⟩
      rw [horb_τ_tilde_box y hy_box, hy_ν, sub_self, zero_mul, add_zero, one_mul,
        hτ₃_orb_lt y hy_tube hy_lt, horb_τ₂_formula y hy_tube,
        hτ₁_orb_ge y hy_tube hy_gt]
      have hterm_eq : ∀ i : ι,
          (if qCoord y ∈ B_i i then
            μ_i i (qCoord y) * Dynamics.orbitalDeriv X (σ_i i) y else 0) =
            -(μ_i i (qCoord y)) := by
        intro i
        rcases hy_fin i with hnot | ⟨hyB, hφ_lt⟩
        · have hμ0 : μ_i i (qCoord y) = 0 := notMem_support.mp fun h ↦ hnot (subset_closure h)
          split_ifs <;> simp [hμ0]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyB h,
            (hσ_i_props i y hy_tube hyB).2.2.2.1 hφ_lt.le, mul_neg_one]
      simp_rw [hterm_eq, Finset.sum_neg_distrib, hμ_sum]
      ring
    obtain ⟨O_x, hO_x_sub, hO_x_open, hx_O_x⟩ := _root_.mem_nhds_iff.mp hnhds_prop
    exact ⟨O_x, hO_x_sub, hO_x_open, hx_O_x⟩
  have hM_in_U_tilde : M ⊆ U_tilde := by
    intro x hxM
    rw [mem_interior]
    by_cases hx_K : x ∈ K_supp
    · have hx_box : x ∈ flowBox U X W ((k : ℝ) + 1) := hK_supp_sub_boxW hx_K
      have hx_tube : x ∈ flowTube U X τ₀ s := hboxW_sub_tube hx_box
      obtain ⟨⟨t₀, q₀⟩, ⟨ht₀, hq₀K⟩, hfl_eq⟩ := hx_K
      have hq₀_lvl := hW.subset_levelHyperSurface (hK_W_sub_W hq₀K)
      have ht_eq : tCoord x = t₀ := by
        rw [← hfl_eq]
        exact flowBoxTime_localFlow hl hU hX hc hτ₀_cd hneg₀ hq₀_lvl t₀
      have hq_eq : qCoord x = q₀ := by
        rw [← hfl_eq]
        exact flowBoxProj_localFlow hl hU hX hc hτ₀_cd hneg₀ hq₀_lvl t₀
      have ht₀_lt_k : t₀ < (k : ℝ) := by
        by_contra hge
        push Not at hge
        apply (disjoint_left.mp hM_disj_slab hxM)
        have hT_lt : T_supp < (k : ℝ) + 1 := by dsimp only [T_supp]; linarith
        exact ⟨(t₀, q₀), ⟨⟨hge, by linarith [ht₀.2, hT_lt]⟩,
          hq₀K.2⟩, hfl_eq⟩
      have ht_lt_nhds : ∀ᶠ y in 𝓝 x, tCoord y < (k : ℝ) + 1 - 2 * ε := by
        have hlt3 : tCoord x < (k : ℝ) + 1 - 2 * ε := by
          rw [ht_eq]
          linarith
        exact (ht_at_tube x hx_tube).tendsto.eventually (Iio_mem_nhds hlt3)
      have hcase_nhds : ∀ᶠ y in 𝓝 x,
          tCoord y < -3 / 2 ∨ -5 / 4 < tCoord y ∨ qCoord y ∈ K_M := by
        rcases lt_or_ge (tCoord x) (-3 / 2) with hlt | hge
        · exact ((ht_at_tube x hx_tube).tendsto.eventually (Iio_mem_nhds hlt)).mono
            fun _ h ↦ Or.inl h
        · rcases lt_or_ge (-5 / 4) (tCoord x) with hgt | hle
          · exact ((ht_at_tube x hx_tube).tendsto.eventually (Ioi_mem_nhds hgt)).mono
              fun _ h ↦ Or.inr (Or.inl h)
          · have hq₀_Ms : q₀ ∈ M_s := ⟨hq₀K.2, t₀, ⟨by linarith, by linarith⟩, by
              change (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X p.1 p.2)
                (t₀, q₀) ∈ M
              rwa [hfl_eq]⟩
            have hq_KM : qCoord x ∈ ⋃ i : ι, Metric.ball (q_i i) (r_i i / 2) := by
              rw [hq_eq]
              exact hM_s_sub_int_K_M hq₀_Ms
            have hopen_intKM : IsOpen (⋃ i : ι, Metric.ball (q_i i) (r_i i / 2)) :=
              isOpen_iUnion fun _ ↦ Metric.isOpen_ball
            refine ((hq_at_tube x hx_tube).tendsto.eventually
              (hopen_intKM.mem_nhds hq_KM)).mono fun y hy ↦ Or.inr (Or.inr ?_)
            exact iUnion_mono (fun _ ↦ Metric.ball_subset_closedBall) hy
      have hnhds_prop : ∀ᶠ y in 𝓝 x,
          y ∈ {p ∈ U | Dynamics.orbitalDeriv X τ_tilde p = -1} := by
        filter_upwards [hboxW_open.mem_nhds hx_box, hU_M_open.mem_nhds (hMU_M hxM),
          ht_lt_nhds, hcase_nhds] with y hy_box hy_UM hy_lt hy_case
        have hy_tube := hboxW_sub_tube hy_box
        have hy_diff := hboxW_sub_diff hy_box
        refine ⟨hy_diff.1, ?_⟩
        rw [horb_τ_tilde_box y hy_box, hτ₃_orb_lt y hy_tube hy_lt,
          hτ₂_orb_neg1_of_UM y ⟨hy_tube, hy_UM⟩ hy_case, hU_M_orb y hy_UM]
        ring
      obtain ⟨O_x, hO_x_sub, hO_x_open, hx_O_x⟩ := _root_.mem_nhds_iff.mp hnhds_prop
      exact ⟨O_x, hO_x_sub, hO_x_open, hx_O_x⟩
    · have hopen_out : IsOpen (U \ K_supp) := hU.sdiff hK_supp_compact.isClosed
      have hnhds_prop : ∀ᶠ y in 𝓝 x,
          y ∈ {p ∈ U | Dynamics.orbitalDeriv X τ_tilde p = -1} := by
        have hxU : x ∈ U := hU_M_U (hMU_M hxM)
        filter_upwards [hopen_out.mem_nhds ⟨hxU, hx_K⟩, hU_M_open.mem_nhds (hMU_M hxM)]
          with y hy_out hy_UM
        refine ⟨hy_out.1, ?_⟩
        have hev : τ_tilde =ᶠ[𝓝 y] τ :=
          Filter.eventually_of_mem (hopen_out.mem_nhds hy_out) fun z hz ↦ hτ_tilde_eq_out_K hz
        rw [Dynamics.orbitalDeriv_congr_nhds rfl hev, hU_M_orb y hy_UM]
      obtain ⟨O_x, hO_x_sub, hO_x_open, hx_O_x⟩ := _root_.mem_nhds_iff.mp hnhds_prop
      exact ⟨O_x, hO_x_sub, hO_x_open, hx_O_x⟩
  have hK_supp_sub_diff : K_supp ⊆ U \ ODE.chainRecurrentSetOn U X :=
    hK_supp_sub_boxW.trans hboxW_sub_diff
  have hτ_tilde_eq_R : EqOn τ_tilde τ (ODE.chainRecurrentSetOn U X) := by
    intro p hp
    apply hτ_tilde_eq_out_K
    have hpU : p ∈ U := ODE.chainRecurrentSetOn_subset (U := U) (X := X) hp
    exact ⟨hpU, fun hpK ↦ (hK_supp_sub_diff hpK).2 hp⟩
  have hgradR : ∀ p ∈ ODE.chainRecurrentSetOn U X, ∇ τ_tilde p = 0 := by
    intro p hp
    have hpU : p ∈ U := ODE.chainRecurrentSetOn_subset (U := U) (X := X) hp
    have hopen_out : IsOpen (U \ K_supp) := hU.sdiff hK_supp_compact.isClosed
    have hp_out : p ∈ U \ K_supp := ⟨hpU, fun hpK ↦ (hK_supp_sub_diff hpK).2 hp⟩
    have hev : τ_tilde =ᶠ[𝓝 p] τ :=
      Filter.eventually_of_mem (hopen_out.mem_nhds hp_out) fun z hz ↦ hτ_tilde_eq_out_K hz
    have hgrad_eq : ∇ τ_tilde p = ∇ τ p := by
      simp only [gradient, hev.fderiv_eq]
    rw [hgrad_eq]
    exact hτ.gradient_eq_zero_of_mem_chainRecurrentSetOn hl hU hX1 hp
  have hτ_tilde_lyap : ODE.IsCompleteLyapunovOn l U X τ_tilde :=
    ODE.isCompleteLyapunovOn_of_eqOn_chainRecurrentSetOn hl hU hX1 hc hτ hτ_tilde_eq_R
      hτ_tilde_cd hgradR hτ_tilde_neg
  exact ⟨τ_tilde, U_tilde, hτ_tilde_lyap, hτ_tilde_eq_out, hU_tilde_open,
    union_subset hboxV_in_U_tilde hM_in_U_tilde, hU_tilde_sub, hU_tilde_orb, hτ_tilde_neg⟩


/-- Single-flow-box modification of a complete $C^l$-Lyapunov function: given a complete $C^l$
vector field $X$ on open $U \subseteq \mathbb{R}^n$, a complete $C^l$-Lyapunov function $\tau$
($1 \le l$) with $\dot{\tau}_X < 0$ on $U \setminus \mathcal{R}_X$, a subset
$M \subseteq U \setminus \mathcal{R}_X$ closed in $U \setminus \mathcal{R}_X$ on an open
neighborhood $U_M \subseteq U$ of which $\dot{\tau}_X \equiv -1$, nested transverse level sections
$\overline{V_s} \subseteq W_s$ at level $s$, and $k \ge 1$ such that $\dot{\tau}_X < -k - 3$ on
$\Phi([k, k + 1] \times \overline{W_s})$, there exist a complete $C^l$-Lyapunov function
$\tilde{\tau}$ for $X$ on $U$ and an open neighborhood $\tilde{U} \subseteq U$ of
$\overline{\mathcal{V}_{s, 1}} \cup M$ such that:
1. $\tilde{\tau} = \tau$ on $U \setminus \mathcal{W}_{s, k + 1}$,
2. $\dot{\tilde{\tau}}_X = -1$ on $\tilde{U}$, and
3. $\dot{\tilde{\tau}}_X < 0$ everywhere on $U \setminus \mathcal{R}_X$. -/
theorem exists_modified_lyapunov_single_flowBox {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ODE.IsCompleteLyapunovOn l U X τ)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {M U_M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed ((Subtype.val : ↥(U \ ODE.chainRecurrentSetOn U X) →
      EuclideanSpace ℝ (Fin n)) ⁻¹' M))
    (hU_M_open : IsOpen U_M) (hMU_M : M ⊆ U_M) (hU_M_U : U_M ⊆ U)
    (hU_M_orb : ∀ p ∈ U_M, Dynamics.orbitalDeriv X τ p = -1)
    {s : ℝ} {V W : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsLevelSection U X τ s V) (hW : IsLevelSection U X τ s W)
    (hVW : closure V ⊆ W) {k : ℕ} (hk : 1 ≤ k)
    (hbound : ∀ p ∈
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2) ''
        (Icc (k : ℝ) ((k : ℝ) + 1) ×ˢ closure W),
      Dynamics.orbitalDeriv X τ p < -(k : ℝ) - 3) :
    ∃ (τ_tilde : EuclideanSpace ℝ (Fin n) → ℝ) (U_tilde : Set (EuclideanSpace ℝ (Fin n))),
      ODE.IsCompleteLyapunovOn l U X τ_tilde ∧
      EqOn τ_tilde τ (U \ flowBox U X W ((k : ℝ) + 1)) ∧
      IsOpen U_tilde ∧
      closedFlowBox U X V 1 ∪ M ⊆ U_tilde ∧
      U_tilde ⊆ U ∧
      (∀ p ∈ U_tilde, Dynamics.orbitalDeriv X τ_tilde p = -1) ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_tilde p < 0) :=
  exists_modified_lyapunov_single_flowBox_coords hl hU hX hc hτ.contDiffOn hneg hτ hneg
    hM_closed hU_M_open hMU_M hU_M_U hU_M_orb hV hW hVW hk fun p hp ↦ (hbound p hp).le

end SingleFlowBox

end Papers.arxiv_2107_00634
