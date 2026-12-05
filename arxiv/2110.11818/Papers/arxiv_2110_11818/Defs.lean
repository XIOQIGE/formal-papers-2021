module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Thera, Jen-Chih Yao,
   "Characterizations of Stability of Error Bounds for Convex Inequality Constraint Systems",
   arXiv:2110.11818, https://arxiv.org/abs/2110.11818. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Analysis.Convex.PolyhedralProximal
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Inv
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Core Definitions and Calculus for Convex Inequality Error Bounds

Definitions and foundational API for solution sets $S_f = \{x \mid f(x) \le 0\}$, extended-real
directional derivatives, unit-sphere directional slopes, global and local error bounds and moduli,
and Azé–Corvellec subdifferential regularity moduli on real inner product spaces, built over
`TauCeti.InGamma0` and `EReal.abs`.

## Main declarations

- `Papers.arxiv_2110_11818.solSet`: solution set $S_f = \{x \mid f(x) \le 0\}$.
- `Papers.arxiv_2110_11818.dirDeriv` and `Papers.arxiv_2110_11818.sphereMinDirDeriv`:
  extended-real directional derivative $f'(x, h)$ and unit-sphere infimum
  $\inf_{\|h\| = 1} f'(x, h)$.
- `Papers.arxiv_2110_11818.HasGlobalErrorBoundWith`, `HasGlobalErrorBound`,
  `globalErrorBoundModulus`, `HasLocalErrorBoundWithAt`, `HasLocalErrorBoundAt`,
  `localErrorBoundModulus`: global and local error bounds and their moduli.
- `Papers.arxiv_2110_11818.etaGlobal`, `etaLocal`: Azé–Corvellec subdifferential moduli.

## Source correspondence

Formalizes Section 2 (`Preliminaries`, lines 149–185) and the error-bound definitions of
Section 3 (`lines 246–286`) of `ojmo-sample.tex` (`arXiv:2110.11818v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2110_11818

/-! ### Solution sets and properties of $\Gamma_0(E)$ functionals -/

section SolSet

variable {E : Type*}

/-- Solution set $S_f := \{x \in E \mid f(x) \le 0\}$ of a single inequality $f(x) \le 0$. -/
def solSet (f : E → EReal) : Set E := {x : E | f x ≤ 0}

/-- Definitional unfolding of `solSet`. -/
theorem solSet_def (f : E → EReal) : solSet f = {x : E | f x ≤ 0} := (rfl)

/-- Membership characterization for `solSet`. -/
@[simp, grind =]
theorem mem_solSet_iff {f : E → EReal} {x : E} : x ∈ solSet f ↔ f x ≤ 0 := (Iff.rfl)

/-- For `f ∈ Γ₀(E)`, `solSet f` is closed. -/
theorem isClosed_solSet_of_isGammaZero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : TauCeti.InGamma0 f) : IsClosed (solSet f) :=
  hf.lowerSemicontinuous.isClosed_preimage 0

/-- For `f ∈ Γ₀(E)`, `solSet f` is convex. -/
theorem convex_solSet_of_isGammaZero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : TauCeti.InGamma0 f) : Convex ℝ (solSet f) := by
  intro x hx y hy a b ha hb hab
  have hx' : (x, (0 : ℝ)) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by simpa using hx
  have hy' : (y, (0 : ℝ)) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by simpa using hy
  simpa using hf.convex_epigraph hx' hy' ha hb hab

/-- For a continuous functional `f : E → ℝ`, the topological boundary of `solSet` is contained in
the zero level set. -/
theorem frontier_solSet_coe_subset_zero [TopologicalSpace E] {f : E → ℝ}
    (hf : Continuous f) :
    frontier (solSet (fun x ↦ (f x : EReal))) ⊆ {x : E | f x = 0} := by
  intro x hx
  have hS : solSet (fun z ↦ (f z : EReal)) = {z : E | f z ≤ 0} := by ext z; simp
  have hcl : IsClosed {z : E | f z ≤ 0} := isClosed_le hf continuous_const
  rw [hS, hcl.frontier_eq] at hx
  have hle : f x ≤ 0 := hx.1
  have hnot_int : x ∉ interior {z : E | f z ≤ 0} := hx.2
  by_contra hne
  have hlt : f x < 0 := lt_of_le_of_ne hle hne
  have hopen : IsOpen {z : E | f z < 0} := isOpen_lt hf continuous_const
  have hmem : x ∈ interior {z : E | f z < 0} := by rwa [hopen.interior_eq]
  have hsub : {z : E | f z < 0} ⊆ {z : E | f z ≤ 0} := fun z hz ↦ le_of_lt (show f z < 0 from hz)
  exact hnot_int (interior_mono hsub hmem)

end SolSet

/-! ### Extended-real directional derivatives and sphere minimum -/

section DirDeriv

variable {E : Type*}

/-- Order isomorphism `x ↦ (c : EReal) * x` for `0 < c`. -/
private def mulPosOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun x := (c : EReal) * x
  invFun x := ((c⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    dsimp only
    induction x with
    | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
    | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      field_simp [hc.ne']
  right_inv x := by
    dsimp only
    induction x with
    | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.2 hc), EReal.coe_mul_bot_of_pos hc]
    | top => rw [EReal.coe_mul_top_of_pos (inv_pos.2 hc), EReal.coe_mul_top_of_pos hc]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      field_simp [hc.ne']
  map_rel_iff' := @fun a b ↦ EReal.coe_mul_le_coe_mul_iff hc a b

private lemma ereal_coe_mul_iInf {ι : Sort*} {c : ℝ} (hc : 0 < c) (g : ι → EReal) :
    (c : EReal) * (⨅ i, g i) = ⨅ i, (c : EReal) * g i := by
  change (mulPosOrderIso hc) (⨅ i, g i) = ⨅ i, (mulPosOrderIso hc) (g i)
  exact OrderIso.map_iInf (mulPosOrderIso hc) g

/-- Extended-real directional derivative $f'(x, h) = \inf_{t > 0} \frac{f(x + t h) - f(x)}{t}$
for $f : E \to \mathbb{R} \cup \{+\infty\}$. -/
def dirDeriv [AddCommGroup E] [Module ℝ E] (f : E → EReal) (x h : E) : EReal :=
  ⨅ (t : ℝ) (_ : 0 < t), ((t⁻¹ : ℝ) : EReal) * (f (x + t • h) - f x)

/-- Definitional unfolding of `dirDeriv`. -/
theorem dirDeriv_def [AddCommGroup E] [Module ℝ E] (f : E → EReal) (x h : E) :
    dirDeriv f x h =
      ⨅ (t : ℝ) (_ : 0 < t), ((t⁻¹ : ℝ) : EReal) * (f (x + t • h) - f x) := (rfl)

/-- Unit-sphere infimum $\inf_{\|h\| = 1} f'(x, h)$ of the directional derivative. -/
def sphereMinDirDeriv [NormedAddCommGroup E] [Module ℝ E] (f : E → EReal) (x : E) : EReal :=
  ⨅ h ∈ Metric.sphere (0 : E) 1, dirDeriv f x h

/-- Definitional unfolding of `sphereMinDirDeriv`. -/
theorem sphereMinDirDeriv_def [NormedAddCommGroup E] [Module ℝ E] (f : E → EReal) (x : E) :
    sphereMinDirDeriv f x = ⨅ h ∈ Metric.sphere (0 : E) 1, dirDeriv f x h := (rfl)

/-- Lower-bound characterization of `sphereMinDirDeriv`. -/
@[simp, grind =]
theorem le_sphereMinDirDeriv_iff [NormedAddCommGroup E] [Module ℝ E] {f : E → EReal}
    {x : E} {a : EReal} :
    a ≤ sphereMinDirDeriv f x ↔ ∀ h ∈ Metric.sphere (0 : E) 1, a ≤ dirDeriv f x h := by
  simp [sphereMinDirDeriv_def]

/-- Pointwise bound `sphereMinDirDeriv f x ≤ dirDeriv f x h` on the unit sphere. -/
theorem sphereMinDirDeriv_le [NormedAddCommGroup E] [Module ℝ E] (f : E → EReal) (x : E)
    {h : E} (hh : h ∈ Metric.sphere (0 : E) 1) :
    sphereMinDirDeriv f x ≤ dirDeriv f x h :=
  iInf₂_le h hh

/-- Directional derivative along the zero direction vanishes at every finite point. -/
@[simp, grind =]
theorem dirDeriv_zero_right [AddCommGroup E] [Module ℝ E] {f : E → EReal} {x : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) :
    dirDeriv f x 0 = 0 := by
  rw [dirDeriv_def]
  have hsub : f x - f x = 0 := by
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  refine le_antisymm ?_ (le_iInf₂ fun t _ ↦ ?_)
  · exact iInf₂_le_of_le 1 zero_lt_one (by simp [hsub])
  · simp [hsub]

/-- Positive homogeneity of `dirDeriv` in the direction argument (`0 < c`). -/
theorem dirDeriv_smul_of_pos [AddCommGroup E] [Module ℝ E] (f : E → EReal) (x h : E)
    {c : ℝ} (hc : 0 < c) :
    dirDeriv f x (c • h) = (c : EReal) * dirDeriv f x h := by
  rw [dirDeriv_def, dirDeriv_def, ereal_coe_mul_iInf hc]
  simp_rw [ereal_coe_mul_iInf hc]
  refine le_antisymm (le_iInf₂ fun s hs ↦ ?_) (le_iInf₂ fun t ht ↦ ?_)
  · have hsc : 0 < s / c := div_pos hs hc
    refine (iInf₂_le (s / c) hsc).trans_eq ?_
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']
    set d := f (x + s • h) - f x
    by_cases htop : d = ⊤
    · rw [htop, EReal.coe_mul_top_of_pos (inv_pos.2 hsc),
        EReal.coe_mul_top_of_pos (inv_pos.2 hs), EReal.coe_mul_top_of_pos hc]
    by_cases hbot : d = ⊥
    · rw [hbot, EReal.coe_mul_bot_of_pos (inv_pos.2 hsc),
        EReal.coe_mul_bot_of_pos (inv_pos.2 hs), EReal.coe_mul_bot_of_pos hc]
    have hd : d = ((d.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hd, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    field_simp [hc.ne', hs.ne']
  · have htc : 0 < t * c := mul_pos ht hc
    refine (iInf₂_le (t * c) htc).trans_eq ?_
    rw [mul_smul]
    set d := f (x + t • c • h) - f x
    by_cases htop : d = ⊤
    · rw [htop, EReal.coe_mul_top_of_pos (inv_pos.2 htc), EReal.coe_mul_top_of_pos hc,
        EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
    by_cases hbot : d = ⊥
    · rw [hbot, EReal.coe_mul_bot_of_pos (inv_pos.2 htc), EReal.coe_mul_bot_of_pos hc,
        EReal.coe_mul_bot_of_pos (inv_pos.2 ht)]
    have hd : d = ((d.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hd, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    field_simp [hc.ne', ht.ne']

/-- Nonnegative homogeneity of `dirDeriv` in the direction argument (`0 ≤ c`) at a finite
point. -/
theorem dirDeriv_smul_of_nonneg [AddCommGroup E] [Module ℝ E] {f : E → EReal} {x : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) (h : E) {c : ℝ} (hc : 0 ≤ c) :
    dirDeriv f x (c • h) = (c : EReal) * dirDeriv f x h := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp [dirDeriv_zero_right hx_top hx_bot]
  · exact dirDeriv_smul_of_pos f x h hpos

/-- Lower bound on forward secant slopes by `dirDeriv`: `(t : EReal) * dirDeriv f x h ≤
f (x + t • h) - f x` for `t > 0`. -/
theorem coe_mul_dirDeriv_le_sub [AddCommGroup E] [Module ℝ E] (f : E → EReal) (x h : E)
    {t : ℝ} (ht : 0 < t) :
    (t : EReal) * dirDeriv f x h ≤ f (x + t • h) - f x := by
  rw [dirDeriv_def]
  have hle := iInf₂_le (f := fun s _ ↦ ((s⁻¹ : ℝ) : EReal) * (f (x + s • h) - f x)) t ht
  have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 ht.le)
  refine hmul.trans_eq ?_
  set d := f (x + t • h) - f x
  by_cases htop : d = ⊤
  · rw [htop, EReal.coe_mul_top_of_pos (inv_pos.2 ht), EReal.coe_mul_top_of_pos ht]
  by_cases hbot : d = ⊥
  · rw [hbot, EReal.coe_mul_bot_of_pos (inv_pos.2 ht), EReal.coe_mul_bot_of_pos ht]
  have hd : d = ((d.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hd, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- Basic subgradient-like inequality `dirDeriv f x (y - x) ≤ f y - f x`. -/
theorem dirDeriv_sub_le_sub [AddCommGroup E] [Module ℝ E] (f : E → EReal) (x y : E) :
    dirDeriv f x (y - x) ≤ f y - f x := by
  simpa using coe_mul_dirDeriv_le_sub f x (y - x) zero_lt_one

/-- Lower bound `(dist y x : EReal) * sphereMinDirDeriv f x ≤ f y - f x` for any `x, y : E`. -/
theorem dist_mul_sphereMinDirDeriv_le_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) {x y : E} (hyx : y ≠ x) :
    (dist y x : EReal) * sphereMinDirDeriv f x ≤ f y - f x := by
  have hd_pos : 0 < dist y x := dist_pos.2 hyx
  set d := dist y x
  set h : E := d⁻¹ • (y - x)
  have hh : h ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le),
      ← dist_eq_norm, inv_mul_cancel₀ hd_pos.ne']
  have hle : sphereMinDirDeriv f x ≤ dirDeriv f x h := sphereMinDirDeriv_le f x hh
  calc (d : EReal) * sphereMinDirDeriv f x
      ≤ (d : EReal) * dirDeriv f x h :=
        mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 hd_pos.le)
    _ ≤ f (x + d • h) - f x := coe_mul_dirDeriv_le_sub f x h hd_pos
    _ = f y - f x := by
        rw [show x + d • h = y by
          simp only [h, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]]

/-- For `f ∈ Γ₀(E)` and `f x ≠ ⊤`, forward secant quotients along `h` are monotone in `t > 0`. -/
theorem secant_mono_of_isGammaZero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : TauCeti.InGamma0 f) {x : E} (hx : f x ≠ ⊤) (h : E)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ((s⁻¹ : ℝ) : EReal) * (f (x + s • h) - f x) ≤
      ((t⁻¹ : ℝ) : EReal) * (f (x + t • h) - f x) := by
  have ht : 0 < t := hs.trans_le hst
  rcases eq_or_ne (f (x + t • h)) ⊤ with hft | hft
  · have hsub : f (x + t • h) - f x = ⊤ := by rw [hft, EReal.top_sub hx]
    rw [hsub, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
    exact le_top
  · have hcomb : (1 - s / t) • x + (s / t) • (x + t • h) = x + s • h := by
      rw [smul_add, smul_smul, div_mul_cancel₀ s ht.ne', sub_smul, one_smul]; abel
    have hepi := TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hx hft
      (sub_nonneg.2 ((div_le_one ht).2 hst)) (div_nonneg hs.le ht.le) (sub_add_cancel 1 (s / t))
    rw [hcomb] at hepi
    have hfs_top : f (x + s • h) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hepi
    have hfs : f (x + s • h) = (((f (x + s • h)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hfs_top (hf.isProper.ne_bot _)).symm
    have hft' : f (x + t • h) = (((f (x + t • h)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hft (hf.isProper.ne_bot _)).symm
    have hfx : f x = (((f x).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hx (hf.isProper.ne_bot _)).symm
    have hle_real : (f (x + s • h)).toReal ≤
        (1 - s / t) * (f x).toReal + (s / t) * (f (x + t • h)).toReal := by
      rwa [hfs, EReal.coe_le_coe_iff] at hepi
    rw [hfs, hft', hfx, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
      EReal.coe_le_coe_iff, inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hs ht]
    have h1 : (f (x + s • h)).toReal - (f x).toReal ≤
        (s / t) * ((f (x + t • h)).toReal - (f x).toReal) := by linarith
    have hmul := mul_le_mul_of_nonneg_right h1 ht.le
    calc ((f (x + s • h)).toReal - (f x).toReal) * t
        ≤ (s / t * ((f (x + t • h)).toReal - (f x).toReal)) * t := hmul
      _ = ((f (x + t • h)).toReal - (f x).toReal) * s := by field_simp [ht.ne']

/-- Right-hand limit formula for `dirDeriv` when `f ∈ Γ₀(E)` and `f x ≠ ⊤`. -/
theorem tendsto_dirDeriv_of_isGammaZero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : TauCeti.InGamma0 f) {x : E} (hx : f x ≠ ⊤) (h : E) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x + t • h) - f x))
      (𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv f x h)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (iInf₂_le t ht)
  · rw [dirDeriv_def] at hb
    obtain ⟨t₀, ht₀_lt⟩ := iInf_lt_iff.1 hb
    obtain ⟨ht₀, hsec_lt⟩ := iInf_lt_iff.1 ht₀_lt
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    exact (secant_mono_of_isGammaZero hf hx h ht.1 ht.2.le).trans_lt hsec_lt

/-- For a finite convex function `f : E → ℝ`, `dirDeriv` agrees with `TauCeti.rightDirDeriv`. -/
theorem dirDeriv_coe_eq_rightDirDeriv [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x h : E) :
    dirDeriv (fun z ↦ (f z : EReal)) x h = (TauCeti.rightDirDeriv f x h : EReal) := by
  have hne : ((fun t : ℝ ↦ (f (x + t • h) - f x) / t) '' Ioi (0 : ℝ)).Nonempty :=
    ⟨_, ⟨1, zero_lt_one, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    rw [EReal.coe_lt_coe_iff, TauCeti.rightDirDeriv_def] at hr1
    obtain ⟨_, ⟨t, ht, rfl⟩, hsec⟩ := exists_lt_of_csInf_lt hne hr1
    have hle : dirDeriv (fun z ↦ (f z : EReal)) x h ≤ (r : EReal) := by
      refine (iInf₂_le t ht).trans ?_
      rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff, inv_mul_eq_div]
      exact hsec.le
    exact (hr2.trans_le hle).false
  · refine le_iInf₂ fun t ht ↦ ?_
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff, inv_mul_eq_div]
    simpa [TauCeti.rightDirDerivOn_univ] using
      TauCeti.rightDirDerivOn_le_secant hf ⟨1, zero_lt_one, mem_univ _⟩ ht (mem_univ _)

/-- Subdifferential characterization `(2.3)` via `dirDeriv`: for `f ∈ Γ₀(E)` and `f x ≠ ⊤`,
`v ∈ ∂f(x) ↔ ∀ h, ⟨v, h⟩ ≤ dirDeriv f x h`. -/
theorem mem_subdifferential_iff_forall_le_dirDeriv [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : TauCeti.InGamma0 f) {x : E} (hx : f x ≠ ⊤) {v : E} :
    v ∈ TauCeti.subdifferential (innerₗ E) f x ↔ ∀ h : E, (⟪v, h⟫_ℝ : EReal) ≤ dirDeriv f x h := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨fun ⟨hx_bot, _, hsub⟩ h ↦ ?_, fun hdir ↦ ⟨hf.isProper.ne_bot x, hx, fun x' ↦ ?_⟩⟩
  · rw [dirDeriv_def]
    refine le_iInf₂ fun t ht ↦ ?_
    have hineq := hsub (x + t • h)
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_comm, real_inner_smul_right] at hineq
    rcases eq_or_ne (f (x + t • h)) ⊤ with hft | hft
    · rw [hft, EReal.top_sub hx, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
      exact le_top
    · have hbot := hf.isProper.ne_bot (x + t • h)
      have hfx : f x = (((f x).toReal : ℝ) : EReal) := (EReal.coe_toReal hx hx_bot).symm
      have hft' : f (x + t • h) = (((f (x + t • h)).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hft hbot).symm
      rw [hfx, hft', ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
      rw [hfx, hft', ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff, le_inv_mul_iff₀ ht]
      linarith
  · have hle := (hdir (x' - x)).trans (dirDeriv_sub_le_sub f x x')
    rw [innerₗ_apply_apply, real_inner_comm]
    rcases eq_or_ne (f x') ⊤ with hx' | hx'
    · rw [hx']; exact le_top
    · have hfx : f x = (((f x).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hx (hf.isProper.ne_bot x)).symm
      have hfx' : f x' = (((f x').toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hx' (hf.isProper.ne_bot x')).symm
      rw [hfx, hfx', ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      rw [hfx, hfx', ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Any subgradient `v ∈ ∂f(x)` bounds `dirDeriv f x h` and `sphereMinDirDeriv f x` below by
`-‖v‖`. -/
theorem neg_norm_le_sphereMinDirDeriv_of_mem_subdifferential [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {x v : E}
    (hv : v ∈ TauCeti.subdifferential (innerₗ E) f x) :
    ((-‖v‖ : ℝ) : EReal) ≤ sphereMinDirDeriv f x := by
  have hv_mem : v ∈ TauCeti.subdifferential (innerₗ E) f x := hv
  rw [TauCeti.mem_subdifferential_iff] at hv
  rw [le_sphereMinDirDeriv_iff]
  intro h hh
  have hnorm : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh
  have hcs : ((-‖v‖ : ℝ) : EReal) ≤ (⟪v, h⟫_ℝ : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have habs : |⟪v, h⟫_ℝ| ≤ ‖v‖ := by
      simpa [hnorm, mul_one] using abs_real_inner_le_norm v h
    exact (abs_le.1 habs).1
  refine hcs.trans (le_iInf₂ fun t ht ↦ ?_)
  have hineq := hv.2.2 (x + t • h)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_comm, real_inner_smul_right] at hineq
  rcases eq_or_ne (f (x + t • h)) ⊤ with hft | hft
  · rw [hft, EReal.top_sub hv.2.1, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
    exact le_top
  · have hbot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ E) hv_mem (x + t • h)
    have hfx : f x = (((f x).toReal : ℝ) : EReal) := (EReal.coe_toReal hv.2.1 hv.1).symm
    have hft' : f (x + t • h) = (((f (x + t • h)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hft hbot).symm
    rw [hfx, hft', ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    rw [hfx, hft', ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff, le_inv_mul_iff₀ ht]
    linarith

end DirDeriv

/-! ### Extended-real magnitude bridges, error bounds, and regularity moduli -/

section ERealAbsHelpers

/-- For `a ≤ 0`, `a.abs = (-a).toENNReal`. -/
theorem ereal_abs_of_nonpos {a : EReal} (ha : a ≤ 0) : a.abs = (-a).toENNReal := by
  induction a with
  | bot => simp
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top 0) ha)
  | coe r =>
    have hr : r ≤ 0 := EReal.coe_nonpos.1 ha
    rw [EReal.abs_def, abs_of_nonpos hr, ← EReal.coe_neg, EReal.real_coe_toENNReal]

/-- For `0 ≤ a`, `a.abs = a.toENNReal`. -/
theorem ereal_abs_of_nonneg {a : EReal} (ha : 0 ≤ a) : a.abs = a.toENNReal := by
  induction a with
  | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe 0) ha)
  | top => simp
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.1 ha
    rw [EReal.abs_def, abs_of_nonneg hr, EReal.real_coe_toENNReal]

/-- Lower bound `ENNReal.ofReal r ≤ a.abs` from `(r : EReal) ≤ a` (`0 ≤ r`). -/
theorem ofReal_le_ereal_abs_of_coe_le {r : ℝ} {a : EReal} (hr : 0 ≤ r)
    (ha : (r : EReal) ≤ a) : ENNReal.ofReal r ≤ a.abs := by
  rw [ereal_abs_of_nonneg ((EReal.coe_nonneg.2 hr).trans ha)]
  induction a with
  | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe r) ha)
  | top => simp
  | coe s =>
    rw [EReal.coe_le_coe_iff] at ha
    rw [EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal ha

/-- Lower bound `ENNReal.ofReal r ≤ a.abs` from `a ≤ (-r : EReal)` (`0 ≤ r`). -/
theorem ofReal_le_ereal_abs_of_le_neg_coe {r : ℝ} {a : EReal} (hr : 0 ≤ r)
    (ha : a ≤ ((-r : ℝ) : EReal)) : ENNReal.ofReal r ≤ a.abs := by
  rw [ereal_abs_of_nonpos (ha.trans (EReal.coe_le_coe_iff.2 (by linarith)))]
  induction a with
  | bot => simp
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top (-r)) ha)
  | coe s =>
    rw [EReal.coe_le_coe_iff] at ha
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Extracting `(τ : EReal) ≤ a` from `ENNReal.ofReal τ ≤ a.abs` when `0 < a`. -/
theorem coe_le_of_ofReal_le_ereal_abs_of_pos {τ : ℝ} {a : EReal} (hpos : 0 < a)
    (habs : ENNReal.ofReal τ ≤ a.abs) : (τ : EReal) ≤ a := by
  rw [ereal_abs_of_nonneg hpos.le] at habs
  induction a with
  | bot => exact False.elim (not_lt_of_ge bot_le hpos)
  | top => exact le_top
  | coe s =>
    have hs : 0 ≤ s := EReal.coe_nonneg.1 hpos.le
    rw [EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hs] at habs
    exact EReal.coe_le_coe_iff.2 habs

/-- Extracting `a ≤ (-τ : EReal)` from `ENNReal.ofReal τ ≤ a.abs` when `a < 0`. -/
theorem le_neg_coe_of_ofReal_le_ereal_abs_of_neg {τ : ℝ} {a : EReal} (hneg : a < 0)
    (habs : ENNReal.ofReal τ ≤ a.abs) : a ≤ ((-τ : ℝ) : EReal) := by
  rw [ereal_abs_of_nonpos hneg.le] at habs
  induction a with
  | bot => exact bot_le
  | top => exact False.elim (not_lt_of_ge le_top hneg)
  | coe s =>
    have hs : s ≤ 0 := EReal.coe_nonpos.1 hneg.le
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal,
      ENNReal.ofReal_le_ofReal_iff (neg_nonneg.2 hs)] at habs
    exact EReal.coe_le_coe_iff.2 (by linarith)

end ERealAbsHelpers

section GlobalModuli

variable {E : Type*} [PseudoEMetricSpace E]

/-- A functional `f : E → EReal` has a global error bound with constant `τ > 0` if
`d(x, S_f) ≤ τ [f(x)]_+` holds for all `x : E`. -/
def HasGlobalErrorBoundWith (f : E → EReal) (τ : ℝ) : Prop :=
  ∀ x : E, Metric.infEDist x (solSet f) ≤ ENNReal.ofReal τ * (max (f x) 0).toENNReal

/-- Definitional unfolding of `HasGlobalErrorBoundWith`. -/
theorem hasGlobalErrorBoundWith_def (f : E → EReal) (τ : ℝ) :
    HasGlobalErrorBoundWith f τ =
      (∀ x : E, Metric.infEDist x (solSet f) ≤ ENNReal.ofReal τ * (max (f x) 0).toENNReal) :=
  (rfl)

/-- Logical characterization of `HasGlobalErrorBoundWith`. -/
@[simp, grind =]
theorem hasGlobalErrorBoundWith_iff {f : E → EReal} {τ : ℝ} :
    HasGlobalErrorBoundWith f τ ↔
      ∀ x : E, Metric.infEDist x (solSet f) ≤ ENNReal.ofReal τ * (max (f x) 0).toENNReal :=
  (Iff.rfl)

/-- Monotonicity of `HasGlobalErrorBoundWith` in `τ`. -/
theorem HasGlobalErrorBoundWith.mono {f : E → EReal} {τ τ' : ℝ}
    (h : HasGlobalErrorBoundWith f τ) (hτ : τ ≤ τ') : HasGlobalErrorBoundWith f τ' := fun x ↦
  (h x).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hτ) zero_le)

/-- Nonemptiness of `solSet f` from `HasGlobalErrorBoundWith` for a proper functional `f`. -/
theorem HasGlobalErrorBoundWith.nonempty_solSet {f : E → EReal} {τ : ℝ}
    (h : HasGlobalErrorBoundWith f τ) (hx : ∃ x₀ : E, f x₀ ≠ ⊤) : (solSet f).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hx
  have hlt : Metric.infEDist x₀ (solSet f) < ⊤ := by
    refine (h x₀).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 ?_))
    rcases le_total (f x₀) 0 with h0 | h0
    · rw [max_eq_right h0]; simp
    · rw [max_eq_left h0, ne_eq, EReal.toENNReal_eq_top_iff]; exact hx₀
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  simp [hemp] at hlt

/-- Predicate stating that `f(x) ≤ 0` has a global error bound. -/
def HasGlobalErrorBound (f : E → EReal) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ HasGlobalErrorBoundWith f τ

/-- Definitional unfolding of `HasGlobalErrorBound`. -/
theorem hasGlobalErrorBound_def (f : E → EReal) :
    HasGlobalErrorBound f = ∃ τ : ℝ, 0 < τ ∧ HasGlobalErrorBoundWith f τ := (rfl)

/-- Logical equivalence unfolding `HasGlobalErrorBound`. -/
@[simp, grind =]
theorem hasGlobalErrorBound_iff {f : E → EReal} :
    HasGlobalErrorBound f ↔ ∃ τ : ℝ, 0 < τ ∧ HasGlobalErrorBoundWith f τ := (Iff.rfl)

/-- Global error bound modulus
$\tau_{\min}(f) := \inf \{\tau > 0 : d(x, S_f) \le \tau [f(x)]_+\}$. -/
def globalErrorBoundModulus (f : E → EReal) : ℝ≥0∞ :=
  ⨅ (τ : ℝ) (_ : 0 < τ) (_ : HasGlobalErrorBoundWith f τ), ENNReal.ofReal τ

/-- Definitional unfolding of `globalErrorBoundModulus`. -/
theorem globalErrorBoundModulus_def (f : E → EReal) :
    globalErrorBoundModulus f =
      ⨅ (τ : ℝ) (_ : 0 < τ) (_ : HasGlobalErrorBoundWith f τ), ENNReal.ofReal τ := (rfl)

/-- Upper bound on `globalErrorBoundModulus f` from an explicit global error bound constant. -/
theorem globalErrorBoundModulus_le {f : E → EReal} {τ : ℝ} (hτ : 0 < τ)
    (h : HasGlobalErrorBoundWith f τ) :
    globalErrorBoundModulus f ≤ ENNReal.ofReal τ :=
  iInf_le_of_le τ (iInf_le_of_le hτ (iInf_le_of_le h le_rfl))

/-- `HasGlobalErrorBound f` holds iff `globalErrorBoundModulus f < ⊤`. -/
theorem hasGlobalErrorBound_iff_modulus_lt_top {f : E → EReal} :
    HasGlobalErrorBound f ↔ globalErrorBoundModulus f < ⊤ := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    exact (globalErrorBoundModulus_le hτ h).trans_lt ENNReal.ofReal_lt_top
  · intro hlt
    rw [globalErrorBoundModulus_def] at hlt
    obtain ⟨τ, hτ_lt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hτ_pos, hτ_lt'⟩ := iInf_lt_iff.1 hτ_lt
    obtain ⟨hbound, -⟩ := iInf_lt_iff.1 hτ_lt'
    exact ⟨τ, hτ_pos, hbound⟩

end GlobalModuli

section LocalModuli

variable {E : Type*} [PseudoMetricSpace E]

/-- A functional `f : E → EReal` satisfies a local error bound at `x₀` with `(τ, δ)` if
`d(x, S_f) ≤ τ [f(x)]_+` for all `x ∈ B(x₀, δ)`. -/
def HasLocalErrorBoundWithAt (f : E → EReal) (x₀ : E) (τ δ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball x₀ δ, Metric.infEDist x (solSet f) ≤ ENNReal.ofReal τ * (max (f x) 0).toENNReal

/-- Definitional unfolding of `HasLocalErrorBoundWithAt`. -/
theorem hasLocalErrorBoundWithAt_def (f : E → EReal) (x₀ : E) (τ δ : ℝ) :
    HasLocalErrorBoundWithAt f x₀ τ δ =
      (∀ x ∈ Metric.ball x₀ δ,
        Metric.infEDist x (solSet f) ≤ ENNReal.ofReal τ * (max (f x) 0).toENNReal) := (rfl)

/-- Monotonicity of `HasLocalErrorBoundWithAt` in `τ` and antitoneness in `δ`. -/
theorem HasLocalErrorBoundWithAt.mono {f : E → EReal} {x₀ : E}
    {τ τ' δ δ' : ℝ} (h : HasLocalErrorBoundWithAt f x₀ τ δ) (hτ : τ ≤ τ') (hδ : δ' ≤ δ) :
    HasLocalErrorBoundWithAt f x₀ τ' δ' := fun x hx ↦
  (h x (Metric.ball_subset_ball hδ hx)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hτ) zero_le)

/-- Predicate stating that `f(x) ≤ 0` has a local error bound at `x₀`. -/
def HasLocalErrorBoundAt (f : E → EReal) (x₀ : E) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧ HasLocalErrorBoundWithAt f x₀ τ δ

/-- Definitional unfolding of `HasLocalErrorBoundAt`. -/
theorem hasLocalErrorBoundAt_def (f : E → EReal) (x₀ : E) :
    HasLocalErrorBoundAt f x₀ =
      ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧ HasLocalErrorBoundWithAt f x₀ τ δ := (rfl)

/-- Logical characterization of `HasLocalErrorBoundAt`. -/
@[simp, grind =]
theorem hasLocalErrorBoundAt_iff {f : E → EReal} {x₀ : E} :
    HasLocalErrorBoundAt f x₀ ↔
      ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧ HasLocalErrorBoundWithAt f x₀ τ δ := (Iff.rfl)

/-- Local error bound modulus $\tau_{\min}(f, \bar x)$. -/
def localErrorBoundModulus (f : E → EReal) (x₀ : E) : ℝ≥0∞ :=
  ⨅ (τ : ℝ) (_ : 0 < τ) (_ : ∃ δ : ℝ, 0 < δ ∧ HasLocalErrorBoundWithAt f x₀ τ δ), ENNReal.ofReal τ

/-- Definitional unfolding of `localErrorBoundModulus`. -/
theorem localErrorBoundModulus_def (f : E → EReal) (x₀ : E) :
    localErrorBoundModulus f x₀ =
      ⨅ (τ : ℝ) (_ : 0 < τ) (_ : ∃ δ : ℝ, 0 < δ ∧ HasLocalErrorBoundWithAt f x₀ τ δ),
        ENNReal.ofReal τ := (rfl)

/-- Upper bound on `localErrorBoundModulus f x₀` from explicit `(τ, δ)`. -/
theorem localErrorBoundModulus_le {f : E → EReal} {x₀ : E} {τ δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ) (h : HasLocalErrorBoundWithAt f x₀ τ δ) :
    localErrorBoundModulus f x₀ ≤ ENNReal.ofReal τ :=
  iInf_le_of_le τ (iInf_le_of_le hτ (iInf_le_of_le ⟨δ, hδ, h⟩ le_rfl))

/-- `HasLocalErrorBoundAt f x₀` holds iff `localErrorBoundModulus f x₀ < ⊤`. -/
theorem hasLocalErrorBoundAt_iff_modulus_lt_top {f : E → EReal} {x₀ : E} :
    HasLocalErrorBoundAt f x₀ ↔ localErrorBoundModulus f x₀ < ⊤ := by
  constructor
  · rintro ⟨τ, hτ, δ, hδ, h⟩
    exact (localErrorBoundModulus_le hτ hδ h).trans_lt ENNReal.ofReal_lt_top
  · intro hlt
    rw [localErrorBoundModulus_def] at hlt
    obtain ⟨τ, hτ_lt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hτ_pos, hτ_lt'⟩ := iInf_lt_iff.1 hτ_lt
    obtain ⟨⟨δ, hδ, h⟩, -⟩ := iInf_lt_iff.1 hτ_lt'
    exact ⟨τ, hτ_pos, δ, hδ, h⟩

/-- Every global error bound modulus dominates the local error bound modulus at every point. -/
theorem localErrorBoundModulus_le_globalErrorBoundModulus (f : E → EReal) (x₀ : E) :
    localErrorBoundModulus f x₀ ≤ globalErrorBoundModulus f := by
  refine le_iInf₂ fun τ hτ ↦ le_iInf fun hglob ↦ ?_
  exact localErrorBoundModulus_le hτ zero_lt_one fun x _ ↦ hglob x

end LocalModuli

section EtaModuli

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Azé–Corvellec global subdifferential modulus
$\eta(f) := \inf \{ d(0, \partial f(x)) : f(x) > 0 \}$. -/
def etaGlobal (f : E → EReal) : ℝ≥0∞ :=
  ⨅ (x : E) (_ : 0 < f x), Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x)

/-- Definitional unfolding of `etaGlobal`. -/
theorem etaGlobal_def (f : E → EReal) :
    etaGlobal f =
      ⨅ (x : E) (_ : 0 < f x), Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x) :=
  (rfl)

/-- Azé–Corvellec local subdifferential modulus
$\eta(f, \bar x) := \liminf_{x \to \bar x, f(x) > 0} d(0, \partial f(x))$. -/
def etaLocal (f : E → EReal) (x₀ : E) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ),
    ⨅ (x ∈ Metric.ball x₀ δ) (_ : 0 < f x),
      Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x)

/-- Definitional unfolding of `etaLocal`. -/
theorem etaLocal_def (f : E → EReal) (x₀ : E) :
    etaLocal f x₀ =
      ⨆ (δ : ℝ) (_ : 0 < δ),
        ⨅ (x ∈ Metric.ball x₀ δ) (_ : 0 < f x),
          Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x) := (rfl)

end EtaModuli

end Papers.arxiv_2110_11818

end

end
