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

public import Papers.arxiv_2110_11818.Defs

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Perturbation Lipschitz Measures and Directional Derivative Transfer

Affine-perturbation closure of $\Gamma_0(E)$ and global/local extended-real Lipschitz measures
governing small perturbations of convex inequalities.

## Main declarations

- `Papers.arxiv_2110_11818.isGammaZero_add_coe_continuousLinear`: adding a continuous affine
  functional preserves `TauCeti.InGamma0`.
- `Papers.arxiv_2110_11818.dirDeriv_add_coe_continuousLinear` and
  `sphereMinDirDeriv_add_coe_continuousLinear_{ge,le}`: directional derivative shifts under
  continuous affine perturbations.
- `Papers.arxiv_2110_11818.eDiffAt`, `eLipDiff`, `eLocalLipAt`: global and local extended-real
  difference Lipschitz measures $\mathrm{Lip}(f - g)$ and $\limsup_{x \to \bar x} \dots$.
- `Papers.arxiv_2110_11818.dirDeriv_sub_le_of_eLocalLipAt`: transfer of `dirDeriv` under
  local perturbation bounds.
- `Papers.arxiv_2110_11818.eLipDiff_add_inner_le`: `eLipDiff` bound for linear tilt
  perturbations $f(z) + \varepsilon \langle u, z - \bar x \rangle$.

## Source correspondence

Supports the perturbation bounds in Section 3 (`lines 288–405`, `529–761`) and Section 4
(`lines 852–1035`) of `ojmo-sample.tex` (`arXiv:2110.11818v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2110_11818

/-! ### Continuous affine perturbations -/

section GammaZeroAffine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding a continuous affine functional preserves $\Gamma_0(E)$. -/
theorem isGammaZero_add_coe_continuousLinear {f : E → EReal}
    (hf : TauCeti.InGamma0 f) (u : E →L[ℝ] ℝ) (c : ℝ) :
    TauCeti.InGamma0 (fun x ↦ f x + ((u x + c : ℝ) : EReal)) := by
  obtain ⟨x₀, hx₀⟩ := hf.isProper.exists_ne_top
  rw [TauCeti.inGamma0_iff]
  refine ⟨TauCeti.isProper_iff.2
    ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hf.isProper.ne_bot x, EReal.coe_ne_bot _⟩,
      x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩, ?_, ?_⟩
  · rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
    rcases eq_or_ne (f x) ⊤ with hxt | hxt
    · rw [hxt, EReal.top_add_coe] at hx; exact False.elim (not_le_of_gt (EReal.coe_lt_top r) hx)
    rcases eq_or_ne (f y) ⊤ with hyt | hyt
    · rw [hyt, EReal.top_add_coe] at hy; exact False.elim (not_le_of_gt (EReal.coe_lt_top s) hy)
    have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hxt (hf.isProper.ne_bot x)).symm
    have hfy_eq : f y = (((f y).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hyt (hf.isProper.ne_bot y)).symm
    have hfx : f x + ((u x + c : ℝ) : EReal) = (((f x).toReal + u x + c : ℝ) : EReal) := by
      conv_lhs => rw [hfx_eq, ← EReal.coe_add, ← add_assoc]
    have hfy : f y + ((u y + c : ℝ) : EReal) = (((f y).toReal + u y + c : ℝ) : EReal) := by
      conv_lhs => rw [hfy_eq, ← EReal.coe_add, ← add_assoc]
    rw [hfx, EReal.coe_le_coe_iff] at hx
    rw [hfy, EReal.coe_le_coe_iff] at hy
    have hepi := TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hxt hyt ha hb hab
    have hlin : u (a • x + b • y) + c = a * (u x + c) + b * (u y + c) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc a * u x + b * u y + c = a * u x + b * u y + (a + b) * c := by rw [hab, one_mul]
        _ = a * (u x + c) + b * (u y + c) := by ring
    calc f (a • x + b • y) + ((u (a • x + b • y) + c : ℝ) : EReal)
        ≤ ((a * (f x).toReal + b * (f y).toReal : ℝ) : EReal) +
            ((a * (u x + c) + b * (u y + c) : ℝ) : EReal) := by
          rw [hlin]; exact add_le_add hepi le_rfl
      _ = ((a * ((f x).toReal + u x + c) + b * ((f y).toReal + u y + c) : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
      _ ≤ ((a * r + b * s : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]
          nlinarith
  · have hcont : Continuous (fun x ↦ ((u x + c : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (u.continuous.add continuous_const)
    exact hf.lowerSemicontinuous.add' hcont.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

end GammaZeroAffine

section AffinePerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Adding a continuous affine functional shifts `dirDeriv` by the linear part (`f x ≠ ⊤, ⊥`). -/
theorem dirDeriv_add_coe_continuousLinear {f : E → EReal} {x : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) (u : E →L[ℝ] ℝ) (c : ℝ) (h : E) :
    dirDeriv (fun z ↦ f z + ((u z + c : ℝ) : EReal)) x h = dirDeriv f x h + (u h : EReal) := by
  rw [dirDeriv_def, dirDeriv_def, show (⨅ t : ℝ, ⨅ (_ : 0 < t),
      ((t⁻¹ : ℝ) : EReal) * (f (x + t • h) - f x)) + (u h : EReal) =
    (⨅ t : ℝ, ⨅ (_ : 0 < t), ((t⁻¹ : ℝ) : EReal) * (f (x + t • h) - f x)) -
      ((-u h : ℝ) : EReal) by rw [sub_eq_add_neg, ← EReal.coe_neg, neg_neg]]
  rw [← EReal.iInf_sub_coe]
  refine iInf_congr fun t ↦ ?_
  rw [← EReal.iInf_sub_coe]
  refine iInf_congr fun ht ↦ ?_
  conv_rhs => rw [sub_eq_add_neg, ← EReal.coe_neg, neg_neg]
  have hdiff : (f (x + t • h) + ((u (x + t • h) + c : ℝ) : EReal)) -
      (f x + ((u x + c : ℝ) : EReal)) =
      (f (x + t • h) - f x) + ((t * u h : ℝ) : EReal) := by
    have hlin : u (x + t • h) + c = (u x + c) + t * u h := by
      rw [map_add, map_smul, smul_eq_mul]; ring
    rw [hlin]
    rcases eq_or_ne (f (x + t • h)) ⊤ with hft | hft
    · rw [hft, EReal.top_add_coe, EReal.top_sub (EReal.add_ne_top hx_top (EReal.coe_ne_top _)),
        EReal.top_sub hx_top, EReal.top_add_coe]
    · by_cases hbot : f (x + t • h) = ⊥
      · rw [hbot, EReal.bot_add, EReal.bot_sub _, EReal.bot_sub _, EReal.bot_add]
      · have hft' : f (x + t • h) = (((f (x + t • h)).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hft hbot).symm
        have hfx' : f x = (((f x).toReal : ℝ) : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
        rw [hft', hfx']
        norm_cast; ring
  rw [hdiff]
  set d := f (x + t • h) - f x
  by_cases htop : d = ⊤
  · rw [htop, EReal.top_add_coe, EReal.coe_mul_top_of_pos (inv_pos.2 ht), EReal.top_add_coe]
  by_cases hbot : d = ⊥
  · rw [hbot, EReal.bot_add, EReal.coe_mul_bot_of_pos (inv_pos.2 ht), EReal.bot_add]
  have hd : d = ((d.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hd, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  field_simp [ht.ne']

/-- Lower bound on `sphereMinDirDeriv` after adding a continuous affine functional. -/
theorem sphereMinDirDeriv_add_coe_continuousLinear_ge {f : E → EReal} {x : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) (u : E →L[ℝ] ℝ) (c : ℝ) :
    sphereMinDirDeriv f x - (‖u‖ : EReal) ≤
      sphereMinDirDeriv (fun z ↦ f z + ((u z + c : ℝ) : EReal)) x := by
  rw [le_sphereMinDirDeriv_iff]
  intro h hh
  rw [dirDeriv_add_coe_continuousLinear hx_top hx_bot]
  have hu : -‖u‖ ≤ u h := by
    have hnorm : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh
    have h1 := abs_le.1 (by simpa [Real.norm_eq_abs, hnorm] using u.le_opNorm h)
    exact h1.1
  have hle : sphereMinDirDeriv f x - (‖u‖ : EReal) ≤ dirDeriv f x h + ((-‖u‖ : ℝ) : EReal) := by
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact add_le_add (sphereMinDirDeriv_le f x hh) le_rfl
  exact hle.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hu))

/-- Upper bound on `sphereMinDirDeriv` after adding a continuous affine functional. -/
theorem sphereMinDirDeriv_add_coe_continuousLinear_le {f : E → EReal} {x : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) (u : E →L[ℝ] ℝ) (c : ℝ) :
    sphereMinDirDeriv (fun z ↦ f z + ((u z + c : ℝ) : EReal)) x ≤
      sphereMinDirDeriv f x + (‖u‖ : EReal) := by
  rw [sphereMinDirDeriv_def, sphereMinDirDeriv_def,
    show (⨅ h ∈ Metric.sphere (0 : E) 1, dirDeriv f x h) + (‖u‖ : EReal) =
      (⨅ h ∈ Metric.sphere (0 : E) 1, dirDeriv f x h) - ((-‖u‖ : ℝ) : EReal) by
        rw [sub_eq_add_neg, ← EReal.coe_neg, neg_neg],
    ← EReal.iInf_sub_coe]
  refine iInf_mono fun h ↦ ?_
  rw [← EReal.iInf_sub_coe]
  refine iInf_mono fun hh ↦ ?_
  rw [dirDeriv_add_coe_continuousLinear hx_top hx_bot, sub_eq_add_neg, ← EReal.coe_neg, neg_neg]
  have hu : u h ≤ ‖u‖ := by
    have hnorm : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh
    exact (le_abs_self (u h)).trans (by simpa [Real.norm_eq_abs, hnorm] using u.le_opNorm h)
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.2 hu)

end AffinePerturbation

/-! ### Perturbation Lipschitz constants for extended-real functionals -/

section PerturbationLip

variable {E : Type*} [MetricSpace E]

/-- Extended-real difference quotient `|(f(x) - g(x)) - (f(y) - g(y))| / dist x y` in `ℝ≥0∞`,
returning `⊤` if domains mismatch or values hit `⊥`, and `0` where both hit `⊤` simultaneously. -/
def eDiffAt (f g : E → EReal) (x y : E) : ℝ≥0∞ :=
  if (f x = ⊤ ∧ g x ≠ ⊤) ∨ (g x = ⊤ ∧ f x ≠ ⊤) ∨
      (f y = ⊤ ∧ g y ≠ ⊤) ∨ (g y = ⊤ ∧ f y ≠ ⊤) ∨
      f x = ⊥ ∨ g x = ⊥ ∨ f y = ⊥ ∨ g y = ⊥ then ⊤
  else if f x = ⊤ ∨ f y = ⊤ then 0
  else ENNReal.ofReal
    (|((f x).toReal - (g x).toReal) - ((f y).toReal - (g y).toReal)| / dist x y)

/-- Definitional unfolding of `eDiffAt`. -/
theorem eDiffAt_def (f g : E → EReal) (x y : E) :
    eDiffAt f g x y =
      if (f x = ⊤ ∧ g x ≠ ⊤) ∨ (g x = ⊤ ∧ f x ≠ ⊤) ∨
          (f y = ⊤ ∧ g y ≠ ⊤) ∨ (g y = ⊤ ∧ f y ≠ ⊤) ∨
          f x = ⊥ ∨ g x = ⊥ ∨ f y = ⊥ ∨ g y = ⊥ then ⊤
      else if f x = ⊤ ∨ f y = ⊤ then 0
      else ENNReal.ofReal
        (|((f x).toReal - (g x).toReal) - ((f y).toReal - (g y).toReal)| / dist x y) := (rfl)

/-- `eDiffAt` on real-valued functions agrees with the real Lipschitz difference quotient. -/
@[simp]
theorem eDiffAt_coe (f g : E → ℝ) (x y : E) :
    eDiffAt (fun z ↦ (f z : EReal)) (fun z ↦ (g z : EReal)) x y =
      ENNReal.ofReal (|(f x - g x) - (f y - g y)| / dist x y) := by
  simp [eDiffAt_def]

/-- Global Lipschitz constant $\mathrm{Lip}(f - g)$ in `ℝ≥0∞`. -/
def eLipDiff (f g : E → EReal) : ℝ≥0∞ :=
  ⨆ (x : E) (y : E), eDiffAt f g x y

/-- Definitional unfolding of `eLipDiff`. -/
theorem eLipDiff_def (f g : E → EReal) :
    eLipDiff f g = ⨆ (x : E) (y : E), eDiffAt f g x y := (rfl)

/-- Local Lipschitz upper limit
$\limsup_{x \to \bar x} |(f(x)-g(x)) - (f(\bar x)-g(\bar x))| / \|x - \bar x\|$ in `ℝ≥0∞`. -/
def eLocalLipAt (f g : E → EReal) (x₀ : E) : ℝ≥0∞ :=
  Filter.limsup (fun x ↦ eDiffAt f g x x₀) (𝓝[≠] x₀)

/-- Definitional unfolding of `eLocalLipAt`. -/
theorem eLocalLipAt_def (f g : E → EReal) (x₀ : E) :
    eLocalLipAt f g x₀ = Filter.limsup (fun x ↦ eDiffAt f g x x₀) (𝓝[≠] x₀) := (rfl)

/-- When `eLipDiff f g < ENNReal.ofReal ε` for proper `f, g` (no `⊥`), `f` and `g` have the same
effective domain and satisfy `|((f x).toReal - (g x).toReal) - ((f y).toReal - (g y).toReal)| ≤
ε * dist x y` on `effDom f`. -/
theorem eLipDiff.eq_effDom_and_dist_le {f g : E → EReal} {ε : ℝ}
    (h : eLipDiff f g < ENNReal.ofReal ε) :
    (∀ x : E, (f x = ⊤ ↔ g x = ⊤) ∧ f x ≠ ⊥ ∧ g x ≠ ⊥) ∧
      ∀ ⦃x y : E⦄, f x ≠ ⊤ → f y ≠ ⊤ →
        |((f x).toReal - (g x).toReal) - ((f y).toReal - (g y).toReal)| ≤ ε * dist x y := by
  have hlt (x y : E) : eDiffAt f g x y < ENNReal.ofReal ε :=
    (le_iSup_of_le x (le_iSup (fun z ↦ eDiffAt f g x z) y)).trans_lt h
  have hdom (x : E) : (f x = ⊤ ↔ g x = ⊤) ∧ f x ≠ ⊥ ∧ g x ≠ ⊥ := by
    have hxx := hlt x x
    rw [eDiffAt_def] at hxx
    by_cases hfx : f x = ⊤ <;> by_cases hgx : g x = ⊤ <;>
      by_cases hfb : f x = ⊥ <;> by_cases hgb : g x = ⊥ <;>
      simp_all
  refine ⟨hdom, fun x y hfx hfy ↦ ?_⟩
  have hxy := hlt x y
  rcases eq_or_ne x y with rfl | hne
  · have hε : 0 ≤ ε := by
      by_contra hneg; push Not at hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le] at hxy
      exact not_lt_bot hxy
    simp
  · have hd_pos : 0 < dist x y := dist_pos.2 hne
    have hgx : g x ≠ ⊤ := fun hg ↦ hfx ((hdom x).1.2 hg)
    have hgy : g y ≠ ⊤ := fun hg ↦ hfy ((hdom y).1.2 hg)
    rw [eDiffAt_def] at hxy
    simp only [hfx, hfy, hgx, hgy, (hdom x).2.1, (hdom x).2.2, (hdom y).2.1, (hdom y).2.2,
      false_and, or_self, ↓reduceIte] at hxy
    have hε_pos : 0 < ε := by
      by_contra hle; push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hxy; exact not_lt_bot hxy
    rw [ENNReal.ofReal_lt_ofReal_iff hε_pos, div_lt_iff₀ hd_pos] at hxy
    exact hxy.le

/-- `eLipDiff f g ≤ a` implies `eLocalLipAt f g x₀ ≤ a`. -/
theorem eLocalLipAt_le_of_eLipDiff_le {f g : E → EReal} {x₀ : E} {a : ℝ≥0∞}
    (h : eLipDiff f g ≤ a) : eLocalLipAt f g x₀ ≤ a := by
  rw [eLocalLipAt_def]
  exact Filter.limsup_le_of_le (by isBoundedDefault)
    (Filter.Eventually.of_forall fun x ↦
      (le_iSup_of_le x (le_iSup (fun z ↦ eDiffAt f g x z) x₀)).trans h)

end PerturbationLip

section PerturbationNormed

/-- Transfer of `dirDeriv` under `eLocalLipAt`: if `eLocalLipAt f g x₀ ≤ ENNReal.ofReal ε`
with `0 ≤ ε` and `f x₀, g x₀` finite, then `dirDeriv f x₀ h - (ε * ‖h‖ : EReal) ≤ dirDeriv g x₀ h`
and `dirDeriv g x₀ h ≤ dirDeriv f x₀ h + (ε * ‖h‖ : EReal)`. -/
theorem dirDeriv_sub_le_of_eLocalLipAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → EReal} {x₀ : E} (hf_top : f x₀ ≠ ⊤) (hf_bot : f x₀ ≠ ⊥)
    (hg_top : g x₀ ≠ ⊤) (hg_bot : g x₀ ≠ ⊥) (hg_gamma : TauCeti.InGamma0 g)
    (hf_gamma : TauCeti.InGamma0 f) {ε : ℝ} (hε : 0 ≤ ε)
    (hlip : eLocalLipAt f g x₀ ≤ ENNReal.ofReal ε) (h : E) :
    dirDeriv f x₀ h - ((ε * ‖h‖ : ℝ) : EReal) ≤ dirDeriv g x₀ h ∧
      dirDeriv g x₀ h ≤ dirDeriv f x₀ h + ((ε * ‖h‖ : ℝ) : EReal) := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [dirDeriv_zero_right hf_top hf_bot, dirDeriv_zero_right hg_top hg_bot]
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.2 hh0
  have hstep : ∀ δ : ℝ, 0 < δ →
      dirDeriv f x₀ h - (((ε + δ) * ‖h‖ : ℝ) : EReal) ≤ dirDeriv g x₀ h ∧
        dirDeriv g x₀ h ≤ dirDeriv f x₀ h + (((ε + δ) * ‖h‖ : ℝ) : EReal) := by
    intro δ hδ
    have hlt : eLocalLipAt f g x₀ < ENNReal.ofReal (ε + δ) :=
      hlip.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    have hev : ∀ᶠ x in 𝓝[≠] x₀, eDiffAt f g x x₀ < ENNReal.ofReal (ε + δ) :=
      Filter.eventually_lt_of_limsup_lt hlt
    have ht_tend : Tendsto (fun t : ℝ ↦ x₀ + t • h) (𝓝[>] (0 : ℝ)) (𝓝[≠] x₀) := by
      have hc : Continuous (fun t : ℝ ↦ x₀ + t • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) htx
      have h0 : t • h = 0 := by rw [← add_sub_cancel_left x₀ (t • h), htx, sub_self]
      exact (smul_eq_zero.1 h0).elim ht.ne' hh0
    have hev_t := ht_tend.eventually hev
    have hlim_f := tendsto_dirDeriv_of_isGammaZero hf_gamma hf_top h
    have hlim_g := tendsto_dirDeriv_of_isGammaZero hg_gamma hg_top h
    have hlo : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • h) - f x₀) - (((ε + δ) * ‖h‖ : ℝ) : EReal) ≤
          ((t⁻¹ : ℝ) : EReal) * (g (x₀ + t • h) - g x₀) := by
      filter_upwards [self_mem_nhdsWithin, hev_t] with t (ht : 0 < t) hdiff
      rw [eDiffAt_def] at hdiff
      split_ifs at hdiff with hbad htop
      · exact absurd hdiff (not_lt_of_ge le_top)
      · have hft : f (x₀ + t • h) = ⊤ := htop.elim id (fun ht' ↦ absurd ht' hf_top)
        have hgt : g (x₀ + t • h) = ⊤ := by
          by_contra hne; exact hbad (by simp [hft, hne])
        rw [hgt, EReal.top_sub hg_top, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
        exact le_top
      · push Not at hbad htop
        have hft : f (x₀ + t • h) ≠ ⊤ := htop.1
        have hgt : g (x₀ + t • h) ≠ ⊤ := fun h' ↦ hft (hbad.2.1 h')
        have hfb : f (x₀ + t • h) ≠ ⊥ := hf_gamma.isProper.ne_bot _
        have hgb : g (x₀ + t • h) ≠ ⊥ := hg_gamma.isProper.ne_bot _
        have hd_pos : 0 < dist (x₀ + t • h) x₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
          exact mul_pos ht hnorm_pos
        rw [ENNReal.ofReal_lt_ofReal_iff (by linarith), div_lt_iff₀ hd_pos] at hdiff
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hdiff
        have hft' : f (x₀ + t • h) = (((f (x₀ + t • h)).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hft hfb).symm
        have hf0' : f x₀ = (((f x₀).toReal : ℝ) : EReal) := (EReal.coe_toReal hf_top hf_bot).symm
        have hgt' : g (x₀ + t • h) = (((g (x₀ + t • h)).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hgt hgb).symm
        have hg0' : g x₀ = (((g x₀).toReal : ℝ) : EReal) := (EReal.coe_toReal hg_top hg_bot).symm
        rw [hft', hf0', hgt', hg0'] at hdiff ⊢
        simp only [EReal.toReal_coe] at hdiff
        norm_cast
        have habs := (abs_le.1 hdiff.le).2
        rw [inv_mul_eq_div, inv_mul_eq_div, le_div_iff₀ ht]
        field_simp [ht.ne']
        linarith
    have hhi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ((t⁻¹ : ℝ) : EReal) * (g (x₀ + t • h) - g x₀) ≤
          ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • h) - f x₀) + (((ε + δ) * ‖h‖ : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin, hev_t] with t (ht : 0 < t) hdiff
      rw [eDiffAt_def] at hdiff
      split_ifs at hdiff with hbad htop
      · exact absurd hdiff (not_lt_of_ge le_top)
      · have hft : f (x₀ + t • h) = ⊤ := htop.elim id (fun ht' ↦ absurd ht' hf_top)
        rw [hft, EReal.top_sub hf_top, EReal.coe_mul_top_of_pos (inv_pos.2 ht), EReal.top_add_coe]
        exact le_top
      · push Not at hbad htop
        have hft : f (x₀ + t • h) ≠ ⊤ := htop.1
        have hgt : g (x₀ + t • h) ≠ ⊤ := fun h' ↦ hft (hbad.2.1 h')
        have hfb : f (x₀ + t • h) ≠ ⊥ := hf_gamma.isProper.ne_bot _
        have hgb : g (x₀ + t • h) ≠ ⊥ := hg_gamma.isProper.ne_bot _
        have hd_pos : 0 < dist (x₀ + t • h) x₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
          exact mul_pos ht hnorm_pos
        rw [ENNReal.ofReal_lt_ofReal_iff (by linarith), div_lt_iff₀ hd_pos] at hdiff
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hdiff
        have hft' : f (x₀ + t • h) = (((f (x₀ + t • h)).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hft hfb).symm
        have hf0' : f x₀ = (((f x₀).toReal : ℝ) : EReal) := (EReal.coe_toReal hf_top hf_bot).symm
        have hgt' : g (x₀ + t • h) = (((g (x₀ + t • h)).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hgt hgb).symm
        have hg0' : g x₀ = (((g x₀).toReal : ℝ) : EReal) := (EReal.coe_toReal hg_top hg_bot).symm
        rw [hft', hf0', hgt', hg0'] at hdiff ⊢
        simp only [EReal.toReal_coe] at hdiff
        norm_cast
        have habs := (abs_le.1 hdiff.le).1
        rw [inv_mul_eq_div, inv_mul_eq_div, div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
        linarith
    have hlim_sub : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • h) - f x₀) -
        (((ε + δ) * ‖h‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ))
        (𝓝 (dirDeriv f x₀ h - (((ε + δ) * ‖h‖ : ℝ) : EReal))) := by
      simp_rw [sub_eq_add_neg, ← EReal.coe_neg]
      have hc := EReal.continuousAt_add (p := (dirDeriv f x₀ h, ((-((ε + δ) * ‖h‖) : ℝ) : EReal)))
        (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
      exact hc.tendsto.comp
        (hlim_f.prodMk_nhds (tendsto_const_nhds (x := ((-((ε + δ) * ‖h‖) : ℝ) : EReal))))
    have hlim_add : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • h) - f x₀) +
        (((ε + δ) * ‖h‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ))
        (𝓝 (dirDeriv f x₀ h + (((ε + δ) * ‖h‖ : ℝ) : EReal))) := by
      have hc := EReal.continuousAt_add (p := (dirDeriv f x₀ h, (((ε + δ) * ‖h‖ : ℝ) : EReal)))
        (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
      exact hc.tendsto.comp
        (hlim_f.prodMk_nhds (tendsto_const_nhds (x := (((ε + δ) * ‖h‖ : ℝ) : EReal))))
    exact ⟨le_of_tendsto_of_tendsto hlim_sub hlim_g hlo,
      le_of_tendsto_of_tendsto hlim_g hlim_add hhi⟩
  constructor
  · have hlim : Tendsto (fun δ : ℝ ↦ dirDeriv f x₀ h - (((ε + δ) * ‖h‖ : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv f x₀ h - ((ε * ‖h‖ : ℝ) : EReal))) := by
      simp_rw [sub_eq_add_neg, ← EReal.coe_neg]
      have hcont_r : Tendsto (fun δ : ℝ ↦ ((-((ε + δ) * ‖h‖) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 ((-((ε * ‖h‖) : ℝ) : ℝ) : EReal)) := by
        have hc : Continuous (fun δ : ℝ ↦ ((-((ε + δ) * ‖h‖) : ℝ) : EReal)) :=
          continuous_coe_real_ereal.comp
            (((continuous_const.add continuous_id).mul continuous_const).neg)
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hc := EReal.continuousAt_add (p := (dirDeriv f x₀ h, ((-(ε * ‖h‖) : ℝ) : EReal)))
        (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
      exact hc.tendsto.comp ((tendsto_const_nhds (x := dirDeriv f x₀ h)).prodMk_nhds hcont_r)
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ ↦ (hstep δ hδ).1)
  · have hlim : Tendsto (fun δ : ℝ ↦ dirDeriv f x₀ h + (((ε + δ) * ‖h‖ : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv f x₀ h + ((ε * ‖h‖ : ℝ) : EReal))) := by
      have hcont_r : Tendsto (fun δ : ℝ ↦ (((ε + δ) * ‖h‖ : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 (((ε * ‖h‖ : ℝ) : ℝ) : EReal)) := by
        have hc : Continuous (fun δ : ℝ ↦ (((ε + δ) * ‖h‖ : ℝ) : EReal)) :=
          continuous_coe_real_ereal.comp
            ((continuous_const.add continuous_id).mul continuous_const)
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hc := EReal.continuousAt_add (p := (dirDeriv f x₀ h, ((ε * ‖h‖ : ℝ) : EReal)))
        (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
      exact hc.tendsto.comp ((tendsto_const_nhds (x := dirDeriv f x₀ h)).prodMk_nhds hcont_r)
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ ↦ (hstep δ hδ).2)

/-- An affine perturbation `z ↦ f z + (ε * ⟪u, z - x₀⟫ : EReal)` with `‖u‖ ≤ 1` satisfies
`eLipDiff ≤ ENNReal.ofReal ε`. -/
theorem eLipDiff_add_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : ∀ z, f z ≠ ⊥) (u x₀ : E) (hu : ‖u‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    eLipDiff f (fun z ↦ f z + ((ε * ⟪u, z - x₀⟫_ℝ : ℝ) : EReal)) ≤ ENNReal.ofReal ε := by
  let g : E → EReal := fun z ↦ f z + ((ε * ⟪u, z - x₀⟫_ℝ : ℝ) : EReal)
  change eLipDiff f g ≤ ENNReal.ofReal ε
  refine iSup₂_le fun x y ↦ ?_
  rw [eDiffAt_def]
  have hgbot (z : E) : g z ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hf z, EReal.coe_ne_bot _⟩
  have hgtop (z : E) : g z = ⊤ ↔ f z = ⊤ :=
    ⟨fun h ↦ by by_contra hne; exact EReal.add_ne_top hne (EReal.coe_ne_top _) h,
     fun h ↦ by dsimp only [g]; rw [h, EReal.top_add_coe]⟩
  split_ifs with hbad hxy
  · exfalso
    rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 | h1 | h1 | h1
    · exact h2 ((hgtop x).2 h1)
    · exact h2 ((hgtop x).1 h1)
    · exact h2 ((hgtop y).2 h1)
    · exact h2 ((hgtop y).1 h1)
    · exact hf x h1
    · exact hgbot x h1
    · exact hf y h1
    · exact hgbot y h1
  · exact zero_le
  · push Not at hxy
    rcases eq_or_ne x y with rfl | hne
    · simp
    · have hd_pos : 0 < dist x y := dist_pos.2 hne
      have hfx_coe : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hxy.1 (hf x)).symm
      have hfy_coe : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hxy.2 (hf y)).symm
      have hgx : (g x).toReal = (f x).toReal + ε * ⟪u, x - x₀⟫_ℝ := by
        dsimp only [g]
        conv_lhs => rw [hfx_coe, ← EReal.coe_add, EReal.toReal_coe]
      have hgy : (g y).toReal = (f y).toReal + ε * ⟪u, y - x₀⟫_ℝ := by
        dsimp only [g]
        conv_lhs => rw [hfy_coe, ← EReal.coe_add, EReal.toReal_coe]
      rw [hgx, hgy]
      have hin : ⟪u, x - y⟫_ℝ = ⟪u, x - x₀⟫_ℝ - ⟪u, y - x₀⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      have hid : ((f x).toReal - ((f x).toReal + ε * ⟪u, x - x₀⟫_ℝ)) -
          ((f y).toReal - ((f y).toReal + ε * ⟪u, y - x₀⟫_ℝ)) = -ε * ⟪u, x - y⟫_ℝ := by
        rw [hin]; ring
      rw [hid, abs_mul, abs_neg, abs_of_nonneg hε]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hd_pos]
      calc ε * |⟪u, x - y⟫_ℝ| ≤ ε * (‖u‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u (x - y)) hε
        _ ≤ ε * (1 * dist x y) := by
            rw [← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu dist_nonneg) hε
        _ = ε * dist x y := by rw [one_mul]

end PerturbationNormed

end Papers.arxiv_2110_11818

end

end
