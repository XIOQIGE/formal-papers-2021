module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Clarke Regularity and Proposition 3 (`arXiv:2103.03606v1`)

This module formalizes Clarke regularity, one-sided directional derivative criteria, Proposition 3
($\mathbf{C}^1$ and convex maps are Clarke regular), positive homogeneity and finite-sum closure,
and the finite-dimensional Hahn–Banach characterization of Clarke subdifferentials for Fatras,
Séjourné, Courty, and Flamary, *Unbalanced minibatch Optimal Transport; applications to Domain
Adaptation* (`arXiv:2103.03606v1`, Section 3.3 and Appendix B.2.2), under standard Lean axioms.

## Main declarations

- `IsClarkeRegularAt`, `isClarkeRegularAt_def`, `isClarkeRegularAt_iff`: Clarke regularity of
  $f : E \to \mathbb{R}$ at $x \in E$ (Clarke [1990], Definition 2.3.4).
- `isLocallyLipschitzAt_congr_nhds`, `clarkeDirDeriv_congr_nhds`, `clarkeSubdiff_congr_nhds`,
  `IsClarkeRegularAt.congr_nhds`: local congruence under eventual equality on $\mathcal{N}(x)$.
- `isClarkeRegularAt_and_toReal_clarkeDirDeriv_eq_of_le_of_eventually_gt`: directional criterion
  for Clarke regularity and identification of `(clarkeDirDeriv f x v).toReal`.
- `isClarkeRegularAt_of_hasStrictFDerivAt`, `isClarkeRegularAt_of_contDiffAt`,
  `isClarkeRegularAt_of_convexOn_open`, `isClarkeRegularAt_of_convexOn`: **Proposition 3**
  (`optimization.tex:23`, `appendix.tex:438-443`; Clarke [1990], Proposition 2.3.6).
- `toReal_clarkeDirDeriv_smul_of_pos`, `IsClarkeRegularAt.const_smul_of_nonneg`,
  `IsClarkeRegularAt.add_and_toReal_clarkeDirDeriv_eq`, `IsClarkeRegularAt.add`: closure under
  nonnegative scalar multiples and finite sums.
- `clarkeSubdiff_eq_of_isClosed_of_convex_of_sSup_eq`,
  `clarkeSubdiff_eq_singleton_of_toReal_clarkeDirDeriv_eq`: Hahn–Banach characterization of
  $\partial_C f(x)$ in finite-dimensional and general normed spaces.
-/

@[expose] public section

open Filter NormedSpace Real Set VariationalAnalysis
open scoped ENNReal Topology

namespace Papers.arxiv_2103_03606

section ClarkeRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convergence of the ray $t \mapsto x + t v$ to $x$ as $t \to 0^+$. -/
theorem tendsto_line_nhdsGT_zero (x v : E) :
    Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hc : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by simpa using hc.tendsto 0
  exact h0.mono_left nhdsWithin_le_nhds

/-- Strict Fréchet derivative of the affine ray $t \mapsto x + t v$ at $t = 0$. -/
theorem hasStrictFDerivAt_line_zero (x v : E) :
    HasStrictFDerivAt (fun t : ℝ ↦ x + t • v)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) (0 : ℝ) := by
  have h1 := (hasStrictFDerivAt_const (𝕜 := ℝ) x (0 : ℝ)).add
    ((hasStrictFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v)
  rwa [zero_add] at h1

private lemma ereal_limsup_le_const {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ a in l, u a ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-- A function $f : E \to \mathbb{R}$ is Clarke regular at $x \in E$ if $f$ is locally Lipschitz at
$x$ and for every direction $v \in E$, $(f(x + t v) - f(x)) / t$ converges as $t \to 0^+$ to
`(clarkeDirDeriv f x v).toReal` (`optimization.tex:23`, `appendix.tex:438-443`). -/
def IsClarkeRegularAt (f : E → ℝ) (x : E) : Prop :=
  IsLocallyLipschitzAt f x ∧
    ∀ v : E, Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv f x v).toReal)

/-- Definitional unfolding of `IsClarkeRegularAt`. -/
theorem isClarkeRegularAt_def (f : E → ℝ) (x : E) :
    IsClarkeRegularAt f x ↔
      IsLocallyLipschitzAt f x ∧
        ∀ v : E, Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv f x v).toReal) := Iff.rfl

/-- Logical characterization of `IsClarkeRegularAt`. -/
@[simp, grind =]
theorem isClarkeRegularAt_iff {f : E → ℝ} {x : E} :
    IsClarkeRegularAt f x ↔
      IsLocallyLipschitzAt f x ∧
        ∀ v : E, Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv f x v).toReal) := Iff.rfl

/-- A function that is Clarke regular at $x$ is locally Lipschitz at $x$. -/
theorem IsClarkeRegularAt.isLocallyLipschitzAt {f : E → ℝ} {x : E}
    (hf : IsClarkeRegularAt f x) : IsLocallyLipschitzAt f x := hf.1

/-- Right-hand directional difference quotient convergence for a Clarke regular function. -/
theorem IsClarkeRegularAt.tendsto_div {f : E → ℝ} {x : E}
    (hf : IsClarkeRegularAt f x) (v : E) :
    Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv f x v).toReal) := hf.2 v

omit [NormedSpace ℝ E] in
/-- Local congruence of `IsLocallyLipschitzAt` under eventual equality on `𝓝 x`. -/
theorem isLocallyLipschitzAt_congr_nhds {f g : E → ℝ} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) (hf : IsLocallyLipschitzAt f x) :
    IsLocallyLipschitzAt g x := by
  rw [isLocallyLipschitzAt_iff] at hf ⊢
  rcases hf with ⟨K, hK⟩
  rcases isLocallyLipschitzWithAt_iff.mp hK with ⟨hK0, U, hU, hlip⟩
  refine ⟨K, isLocallyLipschitzWithAt_iff.mpr ⟨hK0, U ∩ {y | f y = g y},
    Filter.inter_mem hU hfg, fun y hy z hz ↦ ?_⟩⟩
  rw [← hy.2, ← hz.2]; exact hlip y hy.1 z hz.1

/-- Local congruence of `clarkeDirDeriv` under eventual equality on `𝓝 x`. -/
theorem clarkeDirDeriv_congr_nhds {f g : E → ℝ} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) (v : E) :
    clarkeDirDeriv f x v = clarkeDirDeriv g x v := by
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  refine Filter.limsup_congr ?_
  have hshift : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hc : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have h0 : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
      simpa using hc.tendsto (x, 0)
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  filter_upwards [hshift.eventually hfg, tendsto_fst.eventually hfg] with p hp1 hp2
  change (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) =
    (((g (p.1 + p.2 • v) - g p.1) / p.2 : ℝ) : EReal)
  rw [hp1, hp2]

/-- Local congruence of `clarkeSubdiff` under eventual equality on `𝓝 x`. -/
theorem clarkeSubdiff_congr_nhds {f g : E → ℝ} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    clarkeSubdiff f x = clarkeSubdiff g x := by
  ext ξ; simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_congr_nhds hfg]

/-- Local congruence of `IsClarkeRegularAt` under eventual equality on `𝓝 x`. -/
theorem IsClarkeRegularAt.congr_nhds {f g : E → ℝ} {x : E}
    (hf : IsClarkeRegularAt f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsClarkeRegularAt g x := by
  refine ⟨isLocallyLipschitzAt_congr_nhds hfg hf.1, fun v ↦ ?_⟩
  rw [← clarkeDirDeriv_congr_nhds hfg v]
  refine (hf.tendsto_div v).congr' ?_
  filter_upwards [(tendsto_line_nhdsGT_zero x v).eventually hfg] with t ht
  rw [ht, hfg.self_of_nhds]

/-- Along the ray $t \mapsto x + t v$, $(f(x + t v) - f(x)) / t$ is eventually bounded above by
`(clarkeDirDeriv f x v).toReal + ε` for every $\varepsilon > 0$. -/
theorem eventually_div_lt_toReal_clarkeDirDeriv_add {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (f (x + t • v) - f x) / t < (clarkeDirDeriv f x v).toReal + ε := by
  rcases isLocallyLipschitzAt_iff.mp hf with ⟨K, hK⟩
  have hlt : clarkeDirDeriv f x v < (((clarkeDirDeriv f x v).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← hK.coe_toReal_clarkeDirDeriv v]
    rw [EReal.coe_lt_coe_iff]; linarith
  have hev := Filter.eventually_lt_of_limsup_lt hlt
  have hslice : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_const_nhds.prodMk tendsto_id
  filter_upwards [hslice.eventually hev] with t ht
  exact EReal.coe_lt_coe_iff.1 ht

/-- Directional criterion for Clarke regularity from a difference-quotient lower bound. -/
theorem tendsto_div_and_toReal_clarkeDirDeriv_eq_of_le_of_eventually_gt {f : E → ℝ} {x v : E}
    {L : ℝ} (hf : IsLocallyLipschitzAt f x) (hub : (clarkeDirDeriv f x v).toReal ≤ L)
    (hlb : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), L - ε < (f (x + t • v) - f x) / t) :
    Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (clarkeDirDeriv f x v).toReal) ∧ (clarkeDirDeriv f x v).toReal = L := by
  have heq : (clarkeDirDeriv f x v).toReal = L := by
    refine le_antisymm hub (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨t, ht1, ht2⟩ := ((hlb (ε / 2) (half_pos hε)).and
      (eventually_div_lt_toReal_clarkeDirDeriv_add hf v (half_pos hε))).exists
    linarith
  refine ⟨?_, heq⟩
  rw [heq, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlb ε hε, eventually_div_lt_toReal_clarkeDirDeriv_add hf v hε] with t ht1 ht2
  rw [heq] at ht2; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Pointwise criterion for `IsClarkeRegularAt` from an upper bound on `clarkeDirDeriv` and a
directional difference-quotient lower bound. -/
theorem isClarkeRegularAt_and_toReal_clarkeDirDeriv_eq_of_le_of_eventually_gt
    {f : E → ℝ} {x : E} {d : E → ℝ} (hf : IsLocallyLipschitzAt f x)
    (hub : ∀ v : E, (clarkeDirDeriv f x v).toReal ≤ d v)
    (hlb : ∀ v : E, ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), d v - ε < (f (x + t • v) - f x) / t) :
    IsClarkeRegularAt f x ∧ ∀ v : E, (clarkeDirDeriv f x v).toReal = d v := by
  have h := fun v ↦
    tendsto_div_and_toReal_clarkeDirDeriv_eq_of_le_of_eventually_gt hf (hub v) (hlb v)
  exact ⟨⟨hf, fun v ↦ (h v).1⟩, fun v ↦ (h v).2⟩

/-- Any function $f : E \to \mathbb{R}$ strictly Fréchet differentiable at $x$ is locally Lipschitz
at $x$. -/
theorem isLocallyLipschitzAt_of_hasStrictFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) : IsLocallyLipschitzAt f x := by
  obtain ⟨K, U, hU, hlip⟩ := hf.exists_lipschitzOnWith
  exact isLocallyLipschitzAt_iff.mpr
    ⟨(K : ℝ), isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr ⟨U, hU, hlip⟩⟩

/-- **Proposition 3 (strict Fréchet differentiability case)** (`appendix.tex:438-443`):
Any function $f : E \to \mathbb{R}$ strictly Fréchet differentiable at $x$ is Clarke regular at
$x$. -/
theorem isClarkeRegularAt_of_hasStrictFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) : IsClarkeRegularAt f x := by
  refine ⟨isLocallyLipschitzAt_of_hasStrictFDerivAt hf, fun v ↦ ?_⟩
  rw [hf.clarkeDirDeriv_eq v, EReal.toReal_coe]
  have hf0 : HasFDerivAt f f' (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (f' v) (0 : ℝ) := by
    simpa [Function.comp_def] using
      (hf0.comp (0 : ℝ) (hasStrictFDerivAt_line_zero x v).hasFDerivAt).hasDerivAt
  simpa [smul_eq_mul, div_eq_inv_mul] using hcomp.tendsto_slope_zero_right

/-- **Proposition 3 ($\mathbf{C}^1$ case)** (`appendix.tex:438-443`, Clarke [1990] Prop. 2.3.6):
Every map $f : E \to \mathbb{R}$ that is $\mathbf{C}^1$ at $x$ (`ContDiffAt ℝ 1 f x`) is Clarke
regular at $x$. -/
theorem isClarkeRegularAt_of_contDiffAt {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 1 f x) : IsClarkeRegularAt f x :=
  isClarkeRegularAt_of_hasStrictFDerivAt (hf.hasStrictFDerivAt_fderiv one_ne_zero)

/-- **Proposition 3 (convex on open set case)** (`appendix.tex:438-443`, Clarke [1990] Prop. 2.3.6):
Every function $f : E \to \mathbb{R}$ convex on an open set $U \subseteq E$ containing $x$ and
continuous at $x$ is Clarke regular at $x$. -/
theorem isClarkeRegularAt_of_convexOn_open {U : Set E} {f : E → ℝ} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ConvexOn ℝ U f) (hcont : ContinuousAt f x) :
    IsClarkeRegularAt f x := by
  have hlipOn : LocallyLipschitzOn U f := by
    refine ((hf.continuousOn_tfae hU ⟨x, hx⟩).out 3 1).mp ?_
    exact ⟨x, hx, hcont⟩
  have hcontOn : ContinuousOn f U := hlipOn.continuousOn
  obtain ⟨K, V, hV_nhdsW, hlipV⟩ := hlipOn hx
  rw [hU.nhdsWithin_eq hx] at hV_nhdsW
  have hK_lip : IsLocallyLipschitzWithAt (K : ℝ) f x :=
    isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr ⟨V, hV_nhdsW, hlipV⟩
  refine (isClarkeRegularAt_and_toReal_clarkeDirDeriv_eq_of_le_of_eventually_gt
    hK_lip.isLocallyLipschitzAt (fun _ ↦ le_rfl) (fun v ε hε ↦ ?_)).1
  filter_upwards [(tendsto_line_nhdsGT_zero x v).eventually (hU.mem_nhds hx),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hxsv (hs : 0 < s)
  suffices hle : (clarkeDirDeriv f x v).toReal ≤ (f (x + s • v) - f x) / s by linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [← EReal.coe_le_coe_iff, hK_lip.coe_toReal_clarkeDirDeriv v, clarkeDirDeriv_def]
  have hcont_xsv : ContinuousAt f (x + s • v) := hcontOn.continuousAt (hU.mem_nhds hxsv)
  have hshift : ContinuousAt (fun y : E ↦ y + s • v) x :=
    (continuous_id.add continuous_const).continuousAt
  have hquot_cont : ContinuousAt (fun y : E ↦ (f (y + s • v) - f y) / s) x :=
    ((hcont_xsv.comp_of_eq hshift rfl).sub hcont).div_const s
  have hy_ev : ∀ᶠ y : E in 𝓝 x,
      y ∈ U ∧ y + s • v ∈ U ∧ (f (y + s • v) - f y) / s < (f (x + s • v) - f x) / s + δ :=
    Filter.inter_mem (hU.mem_nhds hx)
      (Filter.inter_mem (hshift.eventually (hU.mem_nhds hxsv))
        (hquot_cont.eventually (gt_mem_nhds (by linarith))))
  refine ereal_limsup_le_const ?_
  filter_upwards [prod_mem_prod hy_ev (Ioo_mem_nhdsGT hs)] with p ⟨⟨hyU, hysU, hy_lt⟩, ht0, hts⟩
  rw [EReal.coe_le_coe_iff]
  let θ : ℝ := p.2 / s
  have hθ0 : 0 < θ := div_pos ht0 hs
  have hθ1 : θ < 1 := (div_lt_one hs).mpr hts
  have hcomb : (1 - θ) • p.1 + θ • (p.1 + s • v) = p.1 + p.2 • v := by
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ p.2 hs.ne']; abel
  have hcvx := hf.2 hyU hysU (by linarith) hθ0.le (sub_add_cancel 1 θ)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
  have hstep : (f (p.1 + p.2 • v) - f p.1) / p.2 ≤ (f (p.1 + s • v) - f p.1) / s := by
    rw [div_le_iff₀ ht0]
    have h1 : f (p.1 + p.2 • v) - f p.1 ≤ (p.2 / s) * (f (p.1 + s • v) - f p.1) := by linarith
    exact h1.trans_eq (by ring)
  exact hstep.trans hy_lt.le

/-- **Proposition 3 (globally convex case)** (`appendix.tex:438-443`, Clarke [1990] Prop. 2.3.6):
Every function $f : E \to \mathbb{R}$ convex on $E$ and continuous at $x$ is Clarke regular at
$x$. -/
theorem isClarkeRegularAt_of_convexOn
    {f : E → ℝ} {x : E} (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    IsClarkeRegularAt f x :=
  isClarkeRegularAt_of_convexOn_open isOpen_univ (Set.mem_univ x) hf hcont

/-- Positive homogeneity of `(clarkeDirDeriv · x v).toReal` under left multiplication by $c > 0$. -/
theorem toReal_clarkeDirDeriv_smul_of_pos {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) {c : ℝ} (hc : 0 < c) (v : E) :
    (clarkeDirDeriv (c • f) x v).toReal = c * (clarkeDirDeriv f x v).toReal := by
  rcases isLocallyLipschitzAt_iff.mp hf with ⟨K, hK⟩
  conv_lhs =>
    rw [clarkeDirDeriv_smul_left_of_pos hc x v, ← hK.coe_toReal_clarkeDirDeriv v,
      ← EReal.coe_mul, EReal.toReal_coe]

/-- Nonnegative scalar multiplication preserves `IsClarkeRegularAt`. -/
theorem IsClarkeRegularAt.const_smul_of_nonneg {f : E → ℝ} {x : E}
    (hf : IsClarkeRegularAt f x) {c : ℝ} (hc : 0 ≤ c) :
    IsClarkeRegularAt (c • f) x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]
    exact isClarkeRegularAt_of_hasStrictFDerivAt (hasStrictFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)
  · rcases isLocallyLipschitzAt_iff.mp hf.isLocallyLipschitzAt with ⟨K, hK⟩
    rcases isLocallyLipschitzWithAt_iff.mp hK with ⟨hK0, U, hU, hU_lip⟩
    have hlip_c : IsLocallyLipschitzAt (c • f) x := by
      refine isLocallyLipschitzAt_iff.mpr ⟨c * K, isLocallyLipschitzWithAt_iff.mpr
        ⟨mul_nonneg hc_pos.le hK0, U, hU, fun y hy z hz ↦ ?_⟩⟩
      change |c * f y - c * f z| ≤ c * K * ‖y - z‖
      rw [← mul_sub, abs_mul, abs_of_pos hc_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hU_lip y hy z hz) hc_pos.le
    refine ⟨hlip_c, fun v ↦ ?_⟩
    rw [toReal_clarkeDirDeriv_smul_of_pos hf.isLocallyLipschitzAt hc_pos v]
    refine ((hf.tendsto_div v).const_mul c).congr fun t ↦ ?_
    change c * ((f (x + t • v) - f x) / t) = (c * f (x + t • v) - c * f x) / t; ring

/-- Addition preserves `IsClarkeRegularAt` and makes `(clarkeDirDeriv · x v).toReal` additive. -/
theorem IsClarkeRegularAt.add_and_toReal_clarkeDirDeriv_eq {f g : E → ℝ} {x : E}
    (hf : IsClarkeRegularAt f x) (hg : IsClarkeRegularAt g x) :
    IsClarkeRegularAt (f + g) x ∧
      ∀ v : E, (clarkeDirDeriv (f + g) x v).toReal =
        (clarkeDirDeriv f x v).toReal + (clarkeDirDeriv g x v).toReal := by
  refine isClarkeRegularAt_and_toReal_clarkeDirDeriv_eq_of_le_of_eventually_gt
    (hf.isLocallyLipschitzAt.add hg.isLocallyLipschitzAt)
    (fun v ↦ toReal_clarkeDirDeriv_add_le_add hf.isLocallyLipschitzAt hg.isLocallyLipschitzAt v)
    (fun v ε hε ↦ ?_)
  have hsum : Tendsto (fun t : ℝ ↦ ((f + g) (x + t • v) - (f + g) x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ((clarkeDirDeriv f x v).toReal + (clarkeDirDeriv g x v).toReal)) :=
    ((hf.tendsto_div v).add (hg.tendsto_div v)).congr fun t ↦ by
      change (f (x + t • v) - f x) / t + (g (x + t • v) - g x) / t =
        (f (x + t • v) + g (x + t • v) - (f x + g x)) / t; ring
  filter_upwards [Metric.tendsto_nhds.1 hsum ε hε] with t ht
  rw [Real.dist_eq, abs_lt] at ht; linarith

/-- The sum of two functions Clarke regular at $x$ is Clarke regular at $x$. -/
theorem IsClarkeRegularAt.add {f g : E → ℝ} {x : E}
    (hf : IsClarkeRegularAt f x) (hg : IsClarkeRegularAt g x) :
    IsClarkeRegularAt (f + g) x :=
  (hf.add_and_toReal_clarkeDirDeriv_eq hg).1

/-- In a finite-dimensional real normed space $E$, if $f$ is locally Lipschitz at $x$ and
$S \subseteq \partial_C f(x)$ is closed and convex and attains `(clarkeDirDeriv f x v).toReal` in
every direction $v \in E$, then $\partial_C f(x) = S$. -/
theorem clarkeSubdiff_eq_of_isClosed_of_convex_of_sSup_eq
    [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} {S : Set (E →L[ℝ] ℝ)}
    (hf : IsLocallyLipschitzAt f x) (hS_closed : IsClosed S) (hS_convex : Convex ℝ S)
    (hS_sub : S ⊆ clarkeSubdiff f x)
    (hS_max : ∀ v : E, ∃ η ∈ S, η v = (clarkeDirDeriv f x v).toReal) :
    clarkeSubdiff f x = S := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_) hS_sub
  by_contra hξ_not
  obtain ⟨Φ, u, hΦ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hS_convex hS_closed hξ_not
  obtain ⟨v, hv⟩ :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := E) Φ
  obtain ⟨η, hηS, hηv⟩ := hS_max v
  have hη_lt : η v < u := by have h := hΦ_lt η hηS; rwa [← hv, NormedSpace.dual_def] at h
  have hu_ξ : u < ξ v := by rwa [← hv, NormedSpace.dual_def] at hu_lt
  rcases isLocallyLipschitzAt_iff.mp hf with ⟨K, hK⟩
  have hξ_le : ξ v ≤ (clarkeDirDeriv f x v).toReal := by
    have h := mem_clarkeSubdiff_iff.mp hξ v
    rwa [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at h
  linarith

/-- If $f : E \to \mathbb{R}$ is locally Lipschitz at $x$ and `(clarkeDirDeriv f x v).toReal = ξ₀ v`
for a continuous linear functional $\xi_0 : E \to_L[\mathbb{R}] \mathbb{R}$ and all $v \in E$, then
`clarkeSubdiff f x = {ξ₀}` in any real normed space $E$. -/
theorem clarkeSubdiff_eq_singleton_of_toReal_clarkeDirDeriv_eq
    {f : E → ℝ} {x : E} {ξ₀ : E →L[ℝ] ℝ} (hf : IsLocallyLipschitzAt f x)
    (hdir : ∀ v : E, (clarkeDirDeriv f x v).toReal = ξ₀ v) :
    clarkeSubdiff f x = {ξ₀} := by
  rcases isLocallyLipschitzAt_iff.mp hf with ⟨K, hK⟩
  ext ξ; rw [mem_clarkeSubdiff_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · ext v
    have hpos : ξ v ≤ ξ₀ v := by
      have hv := h v; rwa [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff, hdir v] at hv
    have hneg : -ξ v ≤ -ξ₀ v := by
      have hv := h (-v)
      rwa [← hK.coe_toReal_clarkeDirDeriv (-v), EReal.coe_le_coe_iff, hdir (-v),
        ξ.map_neg, ξ₀.map_neg] at hv
    linarith
  · rw [h, ← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff, hdir v]

end ClarkeRegularity

end Papers.arxiv_2103_03606
