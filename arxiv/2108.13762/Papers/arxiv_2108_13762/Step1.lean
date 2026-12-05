module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, Martin
   Schwingenheuer, "On Langmuir's periodic orbit", arXiv:2108.13762,
   https://arxiv.org/abs/2108.13762, DOI: https://doi.org/10.1007/s00013-022-01709-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13762.Dynamics

import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# First Horizontal Stopping Time and Smoothness (STEP 1)

Formalization of Section 3 (Existence of a Langmuir orbit), Subsections 3.1--3.2 (STEP 1,
lines 672--688 and 749--803) of Cieliebak--Frauenfelder--Schwingenheuer,
*On Langmuir's periodic orbit*
(`arXiv:2108.13762`):

- **Parameter-time domain `W` and horizontal velocity `F`** (`Langmuir.step1W`,
  `Langmuir.isOpen_step1W`, `Langmuir.step1F`, `Langmuir.contDiffOn_step1F`,
  `Langmuir.continuousOn_step1F`, `Langmuir.hasDerivAt_step1F_snd`): the open domain
  `W = {(h, t) | h ∈ (0, 7/2), 0 < t < t_L(h)}` and the smooth horizontal velocity
  `F(h, t) = 2 pₓ(φ_t(langmuirInit (-1) h))` satisfying `∂F/∂t(h, t) = accelX(q_h(t))`.
- **First horizontal stopping time `t_h`** (`Langmuir.tHit`, `Langmuir.tHit_pos`,
  `Langmuir.tHit_le_tMaxNegOne`, `Langmuir.tHit_mem_flowInterval`, `Langmuir.mem_step1W_tHit`,
  `Langmuir.momX_langmuirFlow_tHit`, `Langmuir.step1F_tHit`,
  `Langmuir.momX_langmuirFlow_pos_of_lt_tHit`, `Langmuir.tHit_eq_of_first_zero`,
  `Langmuir.posX_langmuirFlow_pos_of_le_tHit`, `Langmuir.accelX_tHit_neg`): well-definedness,
  uniqueness, positivity of `x_h` on `(0, t_h]`, and strict negativity of `x''_h(t_h)`.
- **Continuity, smoothness, and shooting angle `α`** (`Langmuir.continuousAt_tHit`,
  `Langmuir.continuousOn_tHit`, `Langmuir.contDiffAt_tHit`, `Langmuir.contDiffOn_tHit`,
  `Langmuir.alpha`, `Langmuir.contDiffAt_alpha`, `Langmuir.contDiffOn_alpha`,
  `Langmuir.continuousOn_alpha`): continuity of `h ↦ t_h` via upper/lower semicontinuity,
  `C^∞` smoothness via the local implicit function theorem at `(h, t_h)`, and smoothness of the
  vertical velocity map `α(h) = 2 p_y(φ_{t_h}(langmuirInit (-1) h))`.

## Main declarations

* `Langmuir.step1W`, `Langmuir.mem_step1W_iff`, `Langmuir.isOpen_step1W`
* `Langmuir.step1F`, `Langmuir.step1F_def`, `Langmuir.contDiffAt_step1F`,
  `Langmuir.contDiffOn_step1F`, `Langmuir.continuousOn_step1F`, `Langmuir.hasDerivAt_step1F_snd`
* `Langmuir.tHit`, `Langmuir.tHit_def`, `Langmuir.tHit_eq_of_first_zero`, `Langmuir.tHit_pos`,
  `Langmuir.tHit_le_tMaxNegOne`, `Langmuir.tHit_mem_flowInterval`, `Langmuir.mem_step1W_tHit`,
  `Langmuir.momX_langmuirFlow_tHit`, `Langmuir.step1F_tHit`,
  `Langmuir.momX_langmuirFlow_pos_of_lt_tHit`, `Langmuir.posX_langmuirFlow_pos_of_le_tHit`,
  `Langmuir.accelX_tHit_neg`
* `Langmuir.continuousAt_tHit`, `Langmuir.continuousOn_tHit`, `Langmuir.contDiffAt_tHit`,
  `Langmuir.contDiffOn_tHit`
* `Langmuir.alpha`, `Langmuir.alpha_def`, `Langmuir.contDiffAt_alpha`, `Langmuir.contDiffOn_alpha`,
  `Langmuir.continuousOn_alpha`, `Langmuir.isLangmuirOrbit_of_alpha_eq_zero`

## Source correspondence

* Section 3, Subsection 3.1 (lines 672--685): `Langmuir.tHit`, `Langmuir.alpha`,
  `Langmuir.isLangmuirOrbit_of_alpha_eq_zero`
* Section 3, Subsection 3.2 (STEP 1, lines 749--803): `Langmuir.step1W`,
  `Langmuir.isOpen_step1W`, `Langmuir.step1F`, `Langmuir.contDiffOn_step1F`,
  `Langmuir.hasDerivAt_step1F_snd`, `Langmuir.tHit_pos`, `Langmuir.tHit_le_tMaxNegOne`,
  `Langmuir.contDiffOn_tHit`, `Langmuir.contDiffOn_alpha`

## Formalization notes

* Subsection 3.2 (STEP 1, lines 799--801 of `arXiv:2108.13762`): the source writes that
  `∂F/∂t(h, t) = \ddot{x}_h(t) < 0` for all `(h, t) ∈ W` and applies the implicit function theorem
  to conclude that `F⁻¹(0)` is the graph of `h ↦ t_h`. In fact, `\ddot{x}_h(t) = -8 x_h(t)/‖q‖³`
  is negative only while `x_h(t) > 0`; along a trajectory surviving past `2 t_h` (such as a
  Langmuir periodic orbit, for which `t_L(h) = ∞`), `x_h` crosses back across `x = 0` and takes
  negative values, so `∂F/∂t` changes sign on `W`. Here, `STEP 1` proves continuity of `h ↦ t_h`
  directly from positivity of `\dot{x}_h` on `[0, t_h)` and `\ddot{x}_h(t_h) < 0`, and then applies
  the local implicit function theorem at `(h, t_h)`, where `x_h(t_h) > 0` guarantees
  `∂F/∂t(h, t_h) < 0` (`Langmuir.accelX_tHit_neg`). The periodic-orbit counterexample to global
  `∂F/∂t < 0` on `W` is supplied alongside the periodic orbit construction in `Step3And4.lean`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Topology

namespace Papers.arxiv_2108_13762

namespace Langmuir

/-! ### 1. Open Domain `W` and Smooth Horizontal Velocity `F` -/

private theorem posX_eq_fst_zero (z : Phase) : posX z = z.1 0 := rfl

private def paramFlowDomain : Set (ℝ × ℝ) :=
  { p | p.1 ∈ Ioo (0 : ℝ) (7 / 2) ∧ p.2 ∈ flowInterval (langmuirInit (-1) p.1) }

private theorem isOpen_paramFlowDomain : IsOpen paramFlowDomain := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨h, t⟩ ⟨hh, ht⟩
  have hinit : ContinuousAt (langmuirInit (-1)) h :=
    contDiffOn_langmuirInit_neg_one.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hh)
  have hflow_mem : (t, langmuirInit (-1) h) ∈ flowDomain := mem_flowDomain_iff.mpr ht
  have hmap : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2, langmuirInit (-1) p.1)) (h, t) :=
    continuousAt_snd.prodMk
      (by simpa only [Function.comp_def] using hinit.comp (x := (h, t)) continuousAt_fst)
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hh,
    hmap.preimage_mem_nhds (isOpen_flowDomain.mem_nhds hflow_mem)] with p hp1 hp2
  exact ⟨hp1, mem_flowDomain_iff.mp hp2⟩

/-- Open parameter-time domain
`W = { (h, t) | h ∈ (0, 7/2) ∧ 0 < t ∧ t ∈ flowInterval (langmuirInit (-1) h) }` for STEP 1. -/
def step1W : Set (ℝ × ℝ) :=
  { p | p.1 ∈ Ioo (0 : ℝ) (7 / 2) ∧ 0 < p.2 ∧ p.2 ∈ flowInterval (langmuirInit (-1) p.1) }

@[simp]
theorem mem_step1W_iff {p : ℝ × ℝ} :
    p ∈ step1W ↔
      p.1 ∈ Ioo (0 : ℝ) (7 / 2) ∧ 0 < p.2 ∧ p.2 ∈ flowInterval (langmuirInit (-1) p.1) :=
  Iff.rfl

private theorem step1W_eq_inter :
    step1W = paramFlowDomain ∩ Prod.snd ⁻¹' Ioi (0 : ℝ) := by
  ext p
  simp only [mem_step1W_iff, paramFlowDomain, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi]
  tauto

/-- The STEP 1 parameter-time domain `step1W` is open in `ℝ × ℝ`. -/
theorem isOpen_step1W : IsOpen step1W := by
  rw [step1W_eq_inter]
  exact isOpen_paramFlowDomain.inter (isOpen_Ioi.preimage continuous_snd)

/-- Horizontal velocity `F(h, t) = 2 pₓ(φ_t(langmuirInit (-1) h))` along energy `-1`
trajectories. -/
noncomputable def step1F (p : ℝ × ℝ) : ℝ :=
  2 * momX (langmuirFlow p.2 (langmuirInit (-1) p.1))

theorem step1F_def (p : ℝ × ℝ) :
    step1F p = 2 * momX (langmuirFlow p.2 (langmuirInit (-1) p.1)) := rfl

private theorem contDiffAt_step1F_param {p : ℝ × ℝ} (hp : p ∈ paramFlowDomain) :
    ContDiffAt ℝ ∞ step1F p := by
  have hinit : ContDiffAt ℝ ∞ (langmuirInit (-1)) p.1 :=
    contDiffOn_langmuirInit_neg_one.contDiffAt (isOpen_Ioo.mem_nhds hp.1)
  have hflow_mem : (p.2, langmuirInit (-1) p.1) ∈ flowDomain := mem_flowDomain_iff.mpr hp.2
  have hflow : ContDiffAt ℝ ∞ (fun q : ℝ × Phase ↦ langmuirFlow q.1 q.2)
      (p.2, langmuirInit (-1) p.1) :=
    contDiffOn_langmuirFlow.contDiffAt (isOpen_flowDomain.mem_nhds hflow_mem)
  have hcomp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ langmuirFlow q.2 (langmuirInit (-1) q.1)) p := by
    have hfst : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ langmuirInit (-1) q.1) p := by
      simpa only [Function.comp_def] using hinit.comp p contDiffAt_fst
    simpa only [Function.comp_def] using hflow.comp p (contDiffAt_snd.prodMk hfst)
  have hfun : (fun q : ℝ × ℝ ↦ 2 * momXCLM (langmuirFlow q.2 (langmuirInit (-1) q.1))) =
      step1F := by
    funext q
    simp only [momXCLM_apply, step1F_def]
  rw [← hfun]
  exact contDiffAt_const.mul ((momXCLM.contDiff (n := ∞)).contDiffAt.comp p hcomp)

/-- `step1F` is `C^∞` at every point of `step1W`. -/
theorem contDiffAt_step1F {p : ℝ × ℝ} (hp : p ∈ step1W) : ContDiffAt ℝ ∞ step1F p :=
  contDiffAt_step1F_param ⟨hp.1, hp.2.2⟩

/-- `step1F` is `C^∞` on the open domain `step1W`. -/
theorem contDiffOn_step1F : ContDiffOn ℝ ∞ step1F step1W :=
  fun _ hp ↦ (contDiffAt_step1F hp).contDiffWithinAt

/-- `step1F` is continuous on `step1W`. -/
theorem continuousOn_step1F : ContinuousOn step1F step1W :=
  contDiffOn_step1F.continuousOn

/-- Vertical-time derivative `∂F/∂t(h, t) = accelX(q_h(t))` on `step1W`. -/
theorem hasDerivAt_step1F_snd {h t : ℝ} (hp : (h, t) ∈ step1W) :
    HasDerivAt (fun r ↦ step1F (h, r)) (accelX (langmuirFlow t (langmuirInit (-1) h)).1) t := by
  have hh := (mem_step1W_iff.mp hp).1
  have ht := (mem_step1W_iff.mp hp).2.2
  have hz : langmuirInit (-1) h ∈ domain := langmuirInit_mem_domain hh.1
  have hsol := isLangmuirSolOn_langmuirFlow (langmuirInit (-1) h) hz
  have hderiv := hsol.hasDerivAt_two_mul_momX ((flowInterval_isOpen _).mem_nhds ht)
  have hfun : (fun r ↦ 2 * momX (langmuirFlow r (langmuirInit (-1) h))) =
      fun r ↦ step1F (h, r) := by
    funext r
    rw [step1F_def]
  rwa [hfun] at hderiv

/-! ### 2. First Horizontal Stopping Time `tHit` and Positivity Properties -/

/-- Time `t_h = inf { t > 0 | t ∈ flowInterval (langmuirInit (-1) h) ∧ pₓ(φ_t(z₀)) = 0 }` of first
vanishing of horizontal velocity along the energy `-1` trajectory starting at height `h`. -/
noncomputable def tHit (h : ℝ) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ t ∈ flowInterval (langmuirInit (-1) h) ∧
    momX (langmuirFlow t (langmuirInit (-1) h)) = 0 }

theorem tHit_def (h : ℝ) :
    tHit h = sInf { t : ℝ | 0 < t ∧ t ∈ flowInterval (langmuirInit (-1) h) ∧
      momX (langmuirFlow t (langmuirInit (-1) h)) = 0 } := rfl

private theorem tHit_le_of_mem {h s : ℝ} (hs_pos : 0 < s)
    (hs_mem : s ∈ flowInterval (langmuirInit (-1) h))
    (hs_zero : momX (langmuirFlow s (langmuirInit (-1) h)) = 0) : tHit h ≤ s := by
  rw [tHit_def]
  exact csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨hs_pos, hs_mem, hs_zero⟩

/-- Uniqueness characterization of `tHit h`: any positive time `t₁` in the flow interval where
`momX` vanishes for the first time equals `tHit h`. -/
theorem tHit_eq_of_first_zero {h t₁ : ℝ} (ht₁_pos : 0 < t₁)
    (ht₁_mem : t₁ ∈ flowInterval (langmuirInit (-1) h))
    (hzero : momX (langmuirFlow t₁ (langmuirInit (-1) h)) = 0)
    (hpos : ∀ t ∈ Ico 0 t₁, 0 < momX (langmuirFlow t (langmuirInit (-1) h))) :
    tHit h = t₁ := by
  rw [tHit_def]
  refine IsLeast.csInf_eq ⟨⟨ht₁_pos, ht₁_mem, hzero⟩, fun t ht ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact (hpos t ⟨ht.1.le, hlt⟩).ne' ht.2.2

private theorem exists_tHit_witness {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) :
    tHit h ∈ Ioc 0 tMaxNegOne ∧ tHit h ∈ flowInterval (langmuirInit (-1) h) ∧
      momX (langmuirFlow (tHit h) (langmuirInit (-1) h)) = 0 ∧
      ∀ t ∈ Ico 0 (tHit h), 0 < momX (langmuirFlow t (langmuirInit (-1) h)) := by
  obtain ⟨t₁, ht₁, ht₁_mem, hzero, hpos⟩ := exists_first_zero_dotX_neg_one hh
  have heq : tHit h = t₁ := tHit_eq_of_first_zero ht₁.1 ht₁_mem hzero hpos
  simpa only [heq] using And.intro ht₁ (And.intro ht₁_mem (And.intro hzero hpos))

/-- For `h ∈ (0, 7/2)`, the first `x`-velocity stopping time `tHit h` is strictly positive. -/
theorem tHit_pos {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) : 0 < tHit h :=
  (exists_tHit_witness hh).1.1

/-- For `h ∈ (0, 7/2)`, `tHit h` is bounded above by `tMaxNegOne`. -/
theorem tHit_le_tMaxNegOne {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) : tHit h ≤ tMaxNegOne :=
  (exists_tHit_witness hh).1.2

/-- For `h ∈ (0, 7/2)`, `tHit h` lies in the maximal flow interval of `langmuirInit (-1) h`. -/
theorem tHit_mem_flowInterval {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) :
    tHit h ∈ flowInterval (langmuirInit (-1) h) :=
  (exists_tHit_witness hh).2.1

/-- For `h ∈ (0, 7/2)`, `(h, tHit h)` lies in the open STEP 1 domain `step1W`. -/
theorem mem_step1W_tHit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) : (h, tHit h) ∈ step1W :=
  mem_step1W_iff.mpr ⟨hh, tHit_pos hh, tHit_mem_flowInterval hh⟩

/-- The horizontal momentum vanishes at `t = tHit h` for `h ∈ (0, 7/2)`. -/
theorem momX_langmuirFlow_tHit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) :
    momX (langmuirFlow (tHit h) (langmuirInit (-1) h)) = 0 :=
  (exists_tHit_witness hh).2.2.1

/-- `step1F` vanishes at `(h, tHit h)` for `h ∈ (0, 7/2)`. -/
theorem step1F_tHit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) : step1F (h, tHit h) = 0 := by
  rw [step1F_def, momX_langmuirFlow_tHit hh, mul_zero]

/-- Horizontal momentum stays strictly positive on `[0, tHit h)` for `h ∈ (0, 7/2)`. -/
theorem momX_langmuirFlow_pos_of_lt_tHit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) {t : ℝ}
    (ht : t ∈ Ico 0 (tHit h)) : 0 < momX (langmuirFlow t (langmuirInit (-1) h)) :=
  (exists_tHit_witness hh).2.2.2 t ht

/-- Horizontal position `x_h(t)` is strictly positive for all `t ∈ (0, tHit h]`. -/
theorem posX_langmuirFlow_pos_of_le_tHit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) {t : ℝ}
    (ht : t ∈ Ioc 0 (tHit h)) : 0 < posX (langmuirFlow t (langmuirInit (-1) h)) := by
  let z₀ := langmuirInit (-1) h
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh.1
  have hIcc := Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh)
  have hsol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIcc
  let x : ℝ → ℝ := fun r ↦ posX (langmuirFlow r z₀)
  have hx_cont : ContinuousOn x (Icc 0 (tHit h)) :=
    posXCLM.continuous.comp_continuousOn hsol.continuousOn
  have hx_mono : StrictMonoOn x (Icc 0 (tHit h)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (tHit h)) hx_cont
    intro r hr
    rw [interior_Icc] at hr
    have hr_nhds : Icc 0 (tHit h) ∈ 𝓝 r :=
      mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self
    have hderiv := (hsol.hasDerivWithinAt_posX (Ioo_subset_Icc_self hr)).hasDerivAt hr_nhds
    rw [hderiv.deriv]
    have hmom := momX_langmuirFlow_pos_of_lt_tHit hh ⟨hr.1.le, hr.2⟩
    linarith
  have hlt := hx_mono (left_mem_Icc.mpr (tHit_pos hh).le) ⟨ht.1.le, ht.2⟩ ht.1
  have hx0 : x 0 = 0 := by simp only [x, z₀, langmuirFlow_zero, posX_langmuirInit]
  linarith

/-- Horizontal acceleration `x''_h(tHit h) = accelX(q_h(tHit h))` is strictly negative. -/
theorem accelX_tHit_neg {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) :
    accelX (langmuirFlow (tHit h) (langmuirInit (-1) h)).1 < 0 := by
  let z := langmuirFlow (tHit h) (langmuirInit (-1) h)
  have hx_pos : 0 < posX z := posX_langmuirFlow_pos_of_le_tHit hh (right_mem_Ioc.mpr (tHit_pos hh))
  have hy_pos : 0 < posY z := posY_langmuirFlow_pos (langmuirInit_mem_domain hh.1)
  have hnorm_pos : 0 < ‖z.1‖ := norm_pos_of_posY hy_pos
  rw [accelX_eq, ← posX_eq_fst_zero, neg_div, neg_lt_zero]
  exact div_pos (mul_pos (by norm_num) hx_pos) (pow_pos hnorm_pos 3)

/-! ### 3. Continuity and Smoothness of `tHit` and `alpha` -/

private theorem eventually_tHit_lt_add {h₀ : ℝ} (hh₀ : h₀ ∈ Ioo (0 : ℝ) (7 / 2))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ h in 𝓝 h₀, tHit h < tHit h₀ + ε := by
  let g : ℝ → ℝ := fun t ↦ step1F (h₀, t)
  have hg_deriv : HasDerivAt g (accelX (langmuirFlow (tHit h₀) (langmuirInit (-1) h₀)).1)
      (tHit h₀) := hasDerivAt_step1F_snd (mem_step1W_tHit hh₀)
  have hslope : ∀ᶠ t in 𝓝[>] tHit h₀, slope g (tHit h₀) t < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)).eventually
      (Iio_mem_nhds (accelX_tHit_neg hh₀))
  have hW_mem : ∀ᶠ t in 𝓝[>] tHit h₀, (h₀, t) ∈ step1W :=
    nhdsWithin_le_nhds ((continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      (isOpen_step1W.mem_nhds (mem_step1W_tHit hh₀)))
  have hlt_eps : ∀ᶠ t in 𝓝[>] tHit h₀, t < tHit h₀ + ε :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  have hgt_mem : ∀ᶠ t in 𝓝[>] tHit h₀, tHit h₀ < t := eventually_mem_nhdsWithin
  obtain ⟨t₁, ht₁_gt, ht₁_lt, ht₁_W, hslope_neg⟩ :=
    (hgt_mem.and (hlt_eps.and (hW_mem.and hslope))).exists
  have hgt_sub : 0 < t₁ - tHit h₀ := sub_pos.mpr ht₁_gt
  have hF_neg : step1F (h₀, t₁) < 0 := by
    rw [slope_def_field] at hslope_neg
    have hgt : g t₁ - g (tHit h₀) < 0 :=
      (div_neg_iff.mp hslope_neg).elim (fun h ↦ (h.2.not_gt hgt_sub).elim) (fun h ↦ h.1)
    have hg0 : g (tHit h₀) = 0 := step1F_tHit hh₀
    linarith
  have hF_cont : ContinuousAt step1F (h₀, t₁) :=
    continuousOn_step1F.continuousAt (isOpen_step1W.mem_nhds ht₁_W)
  have hmap : ContinuousAt (fun h : ℝ ↦ (h, t₁)) h₀ := continuousAt_id.prodMk continuousAt_const
  have hF_comp : ContinuousAt (fun h : ℝ ↦ step1F (h, t₁)) h₀ :=
    hF_cont.comp (f := fun h : ℝ ↦ (h, t₁)) hmap
  filter_upwards [hmap.preimage_mem_nhds (isOpen_step1W.mem_nhds ht₁_W),
    hF_comp.preimage_mem_nhds (Iio_mem_nhds hF_neg)] with h hpW hpF
  have hh : h ∈ Ioo (0 : ℝ) (7 / 2) := (mem_step1W_iff.mp hpW).1
  have ht₁_pos : 0 < t₁ := (mem_step1W_iff.mp hpW).2.1
  have ht₁_flow : t₁ ∈ flowInterval (langmuirInit (-1) h) := (mem_step1W_iff.mp hpW).2.2
  have hIcc := Icc_subset_flowInterval_of_mem (langmuirInit_mem_domain hh.1) ht₁_flow
  let φ : ℝ → ℝ := fun r ↦ momX (langmuirFlow r (langmuirInit (-1) h))
  have hφ_cont : ContinuousOn φ (Icc 0 t₁) := momXCLM.continuous.comp_continuousOn
    ((isLangmuirSolOn_langmuirFlow (langmuirInit (-1) h)
      (langmuirInit_mem_domain hh.1)).mono hIcc).continuousOn
  have h1 : 1 < 7 / (2 * h) := by rw [lt_div_iff₀ (by linarith [hh.1])]; linarith [hh.2]
  have hφ0 : 0 < φ 0 := by
    simp only [φ, langmuirFlow_zero, momX_langmuirInit]
    exact Real.sqrt_pos.mpr (by linarith)
  have hφ1 : φ t₁ < 0 := by
    have hF' : 2 * φ t₁ < 0 := by simpa only [mem_preimage, mem_Iio, step1F_def] using hpF
    linarith
  obtain ⟨s, hs_mem, hs_zero⟩ :=
    intermediate_value_Icc' ht₁_pos.le hφ_cont ⟨hφ1.le, hφ0.le⟩
  have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun h0 ↦ hφ0.ne' (h0 ▸ hs_zero)
  exact (tHit_le_of_mem hs_pos (hIcc hs_mem) hs_zero).trans_lt (hs_mem.2.trans_lt ht₁_lt)

private theorem eventually_sub_lt_tHit {h₀ : ℝ} (hh₀ : h₀ ∈ Ioo (0 : ℝ) (7 / 2))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ h in 𝓝 h₀, tHit h₀ - ε < tHit h := by
  by_cases hle : tHit h₀ ≤ ε
  · filter_upwards [isOpen_Ioo.mem_nhds hh₀] with h hh
    linarith [tHit_pos hh]
  · push Not at hle
    let a := tHit h₀ - ε
    have ha_pos : 0 < a := sub_pos.mpr hle
    have ha_lt : a < tHit h₀ := sub_lt_self _ hε
    let V : Set (ℝ × ℝ) := paramFlowDomain ∩ step1F ⁻¹' Ioi (0 : ℝ)
    have hV_open : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      rintro p ⟨hpU, hpF⟩
      have hcont : ContinuousAt step1F p := (contDiffAt_step1F_param hpU).continuousAt
      exact Filter.inter_mem (isOpen_paramFlowDomain.mem_nhds hpU)
        (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpF))
    have hsub : ({h₀} : Set ℝ) ×ˢ Icc 0 a ⊆ V := by
      rintro ⟨h, t⟩ ⟨hh_eq, ht⟩
      rw [mem_singleton_iff] at hh_eq
      subst hh_eq
      have hIcc := Icc_subset_flowInterval_of_mem (langmuirInit_mem_domain hh₀.1)
        (tHit_mem_flowInterval hh₀)
      have ht_tHit : t ∈ Icc 0 (tHit h) := ⟨ht.1, ht.2.trans ha_lt.le⟩
      have hmom := momX_langmuirFlow_pos_of_lt_tHit hh₀ ⟨ht.1, ht.2.trans_lt ha_lt⟩
      refine ⟨⟨hh₀, hIcc ht_tHit⟩, ?_⟩
      change 0 < step1F (h, t)
      rw [step1F_def]
      linarith
    obtain ⟨u, _, hu_open, _, h0u, hav, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hV_open hsub
    filter_upwards [hu_open.mem_nhds (h0u rfl)] with h hu
    have h0V : (h, (0 : ℝ)) ∈ V := huv ⟨hu, hav ⟨le_rfl, ha_pos.le⟩⟩
    have hh : h ∈ Ioo (0 : ℝ) (7 / 2) := h0V.1.1
    by_contra hnot
    push Not at hnot
    have ht_V : (h, tHit h) ∈ V := huv ⟨hu, hav ⟨(tHit_pos hh).le, hnot⟩⟩
    have hpos : 0 < step1F (h, tHit h) := ht_V.2
    linarith [step1F_tHit hh]

/-- The first `x`-velocity stopping time `h ↦ tHit h` is continuous at every `h₀ ∈ (0, 7/2)`. -/
theorem continuousAt_tHit {h₀ : ℝ} (hh₀ : h₀ ∈ Ioo (0 : ℝ) (7 / 2)) : ContinuousAt tHit h₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_tHit_lt_add hh₀ hε, eventually_sub_lt_tHit hh₀ hε] with h h1 h2
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- The first `x`-velocity stopping time `h ↦ tHit h` is continuous on `(0, 7/2)`. -/
theorem continuousOn_tHit : ContinuousOn tHit (Ioo (0 : ℝ) (7 / 2)) :=
  fun _ hh ↦ (continuousAt_tHit hh).continuousWithinAt

/-- By the local implicit function theorem at `(h₀, tHit h₀)`, `h ↦ tHit h` is `C^∞` at every
`h₀ ∈ (0, 7/2)`. -/
theorem contDiffAt_tHit {h₀ : ℝ} (hh₀ : h₀ ∈ Ioo (0 : ℝ) (7 / 2)) : ContDiffAt ℝ ∞ tHit h₀ := by
  let u₀ : ℝ × ℝ := (h₀, tHit h₀)
  have hu₀ : u₀ ∈ step1W := mem_step1W_tHit hh₀
  have cdf : ContDiffAt ℝ ∞ step1F u₀ := contDiffAt_step1F hu₀
  have pn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let d : ℝ := accelX (langmuirFlow (tHit h₀) (langmuirInit (-1) h₀)).1
  have hd_neg : d < 0 := accelX_tHit_neg hh₀
  have hd_ne : d ≠ 0 := hd_neg.ne
  have hderiv_comp : HasDerivAt (fun r : ℝ ↦ step1F (h₀, r)) (fderiv ℝ step1F u₀ (0, 1))
      (tHit h₀) :=
    (cdf.differentiableAt pn).hasFDerivAt.comp_hasDerivAt (tHit h₀)
      ((hasDerivAt_const (tHit h₀) h₀).prodMk (hasDerivAt_id (tHit h₀)))
  have hderiv_eq : fderiv ℝ step1F u₀ (0, 1) = d :=
    hderiv_comp.unique (hasDerivAt_step1F_snd hu₀)
  have hinv : (fderiv ℝ step1F u₀ ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 d hd_ne), ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    have hv_smul : (0, v) = v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def,
      Units.val_mk0, smul_eq_mul]
    rw [hv_smul, map_smul, smul_eq_mul, hderiv_eq, mul_comm]
  let ψ : ℝ → ℝ := cdf.implicitFunction pn hinv
  have hψ_smooth : ContDiffAt ℝ ∞ ψ h₀ := cdf.contDiffAt_implicitFunction pn hinv
  have heq_iff := cdf.eventually_apply_eq_iff_implicitFunction pn hinv
  have htend : Tendsto (fun h ↦ (h, tHit h)) (𝓝 h₀) (𝓝 u₀) :=
    (continuousAt_id.prodMk (continuousAt_tHit hh₀)).tendsto
  have hev : tHit =ᶠ[𝓝 h₀] ψ := by
    filter_upwards [isOpen_Ioo.mem_nhds hh₀, htend.eventually heq_iff] with h hh hiff
    have hF0 : step1F (h, tHit h) = step1F u₀ := by
      rw [step1F_tHit hh, step1F_tHit hh₀]
    exact (hiff.mp hF0).symm
  exact hψ_smooth.congr_of_eventuallyEq hev

/-- The first `x`-velocity stopping time `h ↦ tHit h` is `C^∞` on `(0, 7/2)`. -/
theorem contDiffOn_tHit : ContDiffOn ℝ ∞ tHit (Ioo (0 : ℝ) (7 / 2)) :=
  fun _ hh ↦ (contDiffAt_tHit hh).contDiffWithinAt

/-- Shooting vertical-velocity map `α(h) = \dot{y}_h(t_h) = 2 p_y(φ_{t_h}(langmuirInit (-1) h))`
on `(0, 7/2)`. -/
noncomputable def alpha (h : ℝ) : ℝ :=
  2 * momY (langmuirFlow (tHit h) (langmuirInit (-1) h))

theorem alpha_def (h : ℝ) :
    alpha h = 2 * momY (langmuirFlow (tHit h) (langmuirInit (-1) h)) := rfl

/-- The vertical-velocity map `alpha` is `C^∞` at every `h ∈ (0, 7/2)`. -/
theorem contDiffAt_alpha {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) : ContDiffAt ℝ ∞ alpha h := by
  have hinit : ContDiffAt ℝ ∞ (langmuirInit (-1)) h :=
    contDiffOn_langmuirInit_neg_one.contDiffAt (isOpen_Ioo.mem_nhds hh)
  have hflow_mem : (tHit h, langmuirInit (-1) h) ∈ flowDomain :=
    mem_flowDomain_iff.mpr (tHit_mem_flowInterval hh)
  have hflow : ContDiffAt ℝ ∞ (fun q : ℝ × Phase ↦ langmuirFlow q.1 q.2)
      (tHit h, langmuirInit (-1) h) :=
    contDiffOn_langmuirFlow.contDiffAt (isOpen_flowDomain.mem_nhds hflow_mem)
  have hcomp : ContDiffAt ℝ ∞ (fun r : ℝ ↦ langmuirFlow (tHit r) (langmuirInit (-1) r)) h := by
    simpa only [Function.comp_def] using hflow.comp h ((contDiffAt_tHit hh).prodMk hinit)
  have hfun : (fun r : ℝ ↦ 2 * momYCLM (langmuirFlow (tHit r) (langmuirInit (-1) r))) = alpha := by
    funext r
    simp only [momYCLM_apply, alpha_def]
  rw [← hfun]
  exact contDiffAt_const.mul ((momYCLM.contDiff (n := ∞)).contDiffAt.comp h hcomp)

/-- The vertical-velocity map `alpha` is `C^∞` on `(0, 7/2)`. -/
theorem contDiffOn_alpha : ContDiffOn ℝ ∞ alpha (Ioo (0 : ℝ) (7 / 2)) :=
  fun _ hh ↦ (contDiffAt_alpha hh).contDiffWithinAt

/-- The vertical-velocity map `alpha` is continuous on `(0, 7/2)`. -/
theorem continuousOn_alpha : ContinuousOn alpha (Ioo (0 : ℝ) (7 / 2)) :=
  contDiffOn_alpha.continuousOn

/-- Any height `h ∈ (0, 7/2)` at which `alpha h = 0` yields an energy `-1` Langmuir orbit. -/
theorem isLangmuirOrbit_of_alpha_eq_zero {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2))
    (hα : alpha h = 0) :
    IsLangmuirOrbit (-1) (fun t ↦ langmuirFlow t (langmuirInit (-1) h)) := by
  have hz : langmuirInit (-1) h ∈ domain := langmuirInit_mem_domain hh.1
  have h1 : 1 < 7 / (2 * h) := by rw [lt_div_iff₀ (by linarith [hh.1])]; linarith [hh.2]
  have hIcc := Icc_subset_flowInterval_of_mem hz (tHit_mem_flowInterval hh)
  have hsol := (isLangmuirSolOn_langmuirFlow (langmuirInit (-1) h) hz).mono hIcc
  have hpy : momY (langmuirFlow (tHit h) (langmuirInit (-1) h)) = 0 := by
    rw [alpha_def] at hα
    linarith
  have hp0 : (langmuirFlow (tHit h) (langmuirInit (-1) h)).2 = 0 :=
    plane_ext (momX_langmuirFlow_tHit hh) hpy
  rw [isLangmuirOrbit_iff]
  exact ⟨by norm_num, h, hh.1, by linarith, tHit h, tHit_pos hh, hsol,
    langmuirFlow_zero _, hp0⟩

end Langmuir

end Papers.arxiv_2108_13762
