module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2111_04583.CornerCompatibility
public import Papers.arxiv_2111_04583.Defs
public import Papers.arxiv_2111_04583.RadialElectricEstimate
public import TauCeti.Analysis.ODE.Gronwall.Interior

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth Characteristic Flow and Joint $C^1$ Regularity

This module constructs the smooth $C^1$ phase-space cutoff extension of the relativistic
cylindrical characteristic vector field and proves joint $C^1$ regularity and $C^0$ stability
of `ODE.nonautFlow` on arbitrary Banach spaces for Jang, Strain, and Wong (`arXiv:2111.04583`)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».smoothInvR`:
  $C^\infty$ regularization of $1/r$ agreeing with $1/r$ on $[r_1/2, \infty)$.
- `Papers.«arxiv-2111.04583».clampInterval`, `Papers.«arxiv-2111.04583».spatialExt`:
  clamping projection onto $[r_1, r_2]$ and linear tangential $C^1$ extension in $r$.
- `Papers.«arxiv-2111.04583».phaseBoxCutoff`, `Papers.«arxiv-2111.04583».smoothCharField`:
  smoothly cut-off characteristic vector field with uniform $C^1$ bounds depending only on
  $(r_1, r_2, p_{\max})$ and field $C^1$ bounds, plus cancellation-clean difference bounds.
- `Papers.«arxiv-2111.04583».contDiffOn_nonautFlow_joint`:
  joint $C^1$ regularity of $(t_0, x) \mapsto \mathrm{ODE.nonautFlow}\ V\ a\ b\ t_0\ x\ s$.
- `Papers.«arxiv-2111.04583».dist_nonautFlow_along_confined_le`:
  Grönwall stability using only the difference of the vector fields along the reference trajectory.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Smooth radial reciprocal and tangential $C^1$ spatial extension -/

/-- Smooth ($C^\infty$) extension of $r \mapsto 1/r$ vanishing on $(-\infty, r_1/4]$ and
agreeing identically with $1/r$ on $[r_1/2, \infty)$. -/
def smoothInvR (r₁ r : ℝ) : ℝ :=
  Real.smoothTransition ((r - r₁ / 4) / (r₁ / 4)) / r

theorem smoothInvR_def (r₁ : ℝ) :
    smoothInvR r₁ = fun r ↦ Real.smoothTransition ((r - r₁ / 4) / (r₁ / 4)) / r := rfl

@[simp, grind =]
theorem smoothInvR_apply (r₁ r : ℝ) :
    smoothInvR r₁ r = Real.smoothTransition ((r - r₁ / 4) / (r₁ / 4)) / r := rfl

/-- On $[r_1/2, \infty)$ ($r_1 > 0$), `smoothInvR r₁ r = 1 / r`. -/
theorem smoothInvR_eq_inv {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr : r₁ / 2 ≤ r) :
    smoothInvR r₁ r = 1 / r := by
  have hge : 1 ≤ (r - r₁ / 4) / (r₁ / 4) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [smoothInvR_apply, Real.smoothTransition.one_of_one_le hge]

/-- On $(-\infty, r_1/4]$ ($r_1 > 0$), `smoothInvR r₁ r = 0`. -/
theorem smoothInvR_eq_zero {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr : r ≤ r₁ / 4) :
    smoothInvR r₁ r = 0 := by
  have hle : (r - r₁ / 4) / (r₁ / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [smoothInvR_apply, Real.smoothTransition.zero_of_nonpos hle, zero_div]

/-- Global $C^\infty$ smoothness of `smoothInvR r₁` on $\mathbb{R}$ for $r_1 > 0$. -/
theorem contDiff_smoothInvR {r₁ : ℝ} (hr₁ : 0 < r₁) : ContDiff ℝ ∞ (smoothInvR r₁) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_or_ge r (r₁ / 4) with hlt | hge
  · exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun y hy ↦ smoothInvR_eq_zero hr₁ hy.le)
  · have hr_pos : 0 < r := by linarith
    have hsmooth : ContDiffOn ℝ ∞ (smoothInvR r₁) (Ioi 0) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        ((contDiff_id.sub contDiff_const).div_const (r₁ / 4))).contDiffOn.div
          contDiffOn_id fun _ hx ↦ ne_of_gt hx
    exact hsmooth.contDiffAt (Ioi_mem_nhds hr_pos)

/-- Continuous projection clamping $r \in \mathbb{R}$ onto the closed interval $[r_1, r_2]$. -/
def clampInterval (r₁ r₂ r : ℝ) : ℝ := max r₁ (min r₂ r)

theorem clampInterval_mem {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (r : ℝ) :
    clampInterval r₁ r₂ r ∈ Icc r₁ r₂ :=
  ⟨le_max_left _ _, max_le hr (min_le_left _ _)⟩

theorem clampInterval_eq_of_mem {r₁ r₂ r : ℝ} (hr : r ∈ Icc r₁ r₂) :
    clampInterval r₁ r₂ r = r := by
  simp [clampInterval, min_eq_right hr.2, max_eq_right hr.1]

private lemma continuous_clampInterval (r₁ r₂ : ℝ) : Continuous (clampInterval r₁ r₂) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Linear tangential $C^1$ extension in $r \in \mathbb{R}$ of a function $g(t, r)$ from
$[r_1, r_2]$ to $\mathbb{R}$. -/
def spatialExt (r₁ r₂ : ℝ) (g : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  if r ≤ r₁ then g t r₁ + (r - r₁) * derivWithin (fun s ↦ g t s) (Icc r₁ r₂) r₁
  else if r₂ ≤ r then g t r₂ + (r - r₂) * derivWithin (fun s ↦ g t s) (Icc r₁ r₂) r₂
  else g t r

theorem spatialExt_eq_of_mem {r₁ r₂ : ℝ} (g : ℝ → ℝ → ℝ) (t : ℝ) {r : ℝ} (hr : r ∈ Icc r₁ r₂) :
    spatialExt r₁ r₂ g t r = g t r := by
  dsimp only [spatialExt]
  split_ifs with h1 h2
  · rw [le_antisymm h1 hr.1]; ring
  · rw [le_antisymm hr.2 h2]; ring
  · rfl

theorem spatialExt_sub {r₁ r₂ : ℝ} (hr : r₁ < r₂) {g₁ g₂ : ℝ → ℝ → ℝ} {t : ℝ}
    (hg₁ : DifferentiableOn ℝ (g₁ t) (Icc r₁ r₂)) (hg₂ : DifferentiableOn ℝ (g₂ t) (Icc r₁ r₂))
    (r : ℝ) :
    spatialExt r₁ r₂ (fun τ s ↦ g₁ τ s - g₂ τ s) t r =
      spatialExt r₁ r₂ g₁ t r - spatialExt r₁ r₂ g₂ t r := by
  have hderiv : ∀ x ∈ Icc r₁ r₂,
      derivWithin (fun s ↦ g₁ t s - g₂ t s) (Icc r₁ r₂) x =
        derivWithin (g₁ t) (Icc r₁ r₂) x - derivWithin (g₂ t) (Icc r₁ r₂) x := fun x hx ↦
    ((hg₁ x hx).hasDerivWithinAt.sub (hg₂ x hx).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hr x hx)
  dsimp only [spatialExt]
  split_ifs with h1 h2
  · rw [hderiv r₁ (left_mem_Icc.mpr hr.le)]; ring
  · rw [hderiv r₂ (right_mem_Icc.mpr hr.le)]; ring
  · rfl

theorem continuousOn_spatialExt_and_deriv {r₁ r₂ T : ℝ} (hT : 0 < T) (hr : r₁ < r₂)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ spatialExt r₁ r₂ g q.1 q.2) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun s ↦ g q.1 s) (Icc r₁ r₂) (clampInterval r₁ r₂ q.2)) (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivAt (fun s ↦ spatialExt r₁ r₂ g t s)
        (derivWithin (fun s ↦ g t s) (Icc r₁ r₂) (clampInterval r₁ r₂ r)) r) ∧
    (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun s ↦ spatialExt r₁ r₂ g t s)) := by
  obtain ⟨_, hgr_c, _, hgr_d⟩ := partials_of_contDiffOn_rect hT hr hg
  have hcl_c : Continuous (fun q : ℝ × ℝ ↦ (q.1, clampInterval r₁ r₂ q.2)) :=
    continuous_fst.prodMk ((continuous_clampInterval r₁ r₂).comp continuous_snd)
  have hgr_ext_c : ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun s ↦ g q.1 s) (Icc r₁ r₂) (clampInterval r₁ r₂ q.2)) (Icc 0 T ×ˢ univ) :=
    hgr_c.comp hcl_c.continuousOn fun q hq ↦ ⟨hq.1, clampInterval_mem hr.le q.2⟩
  have hg_cl_c : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 (clampInterval r₁ r₂ q.2))
      (Icc 0 T ×ˢ univ) :=
    hg.continuousOn.comp hcl_c.continuousOn fun q hq ↦ ⟨hq.1, clampInterval_mem hr.le q.2⟩
  have hlin_c : ∀ r₀ ∈ Icc r₁ r₂, ContinuousOn (fun q : ℝ × ℝ ↦
      g q.1 r₀ + (q.2 - r₀) * derivWithin (fun s ↦ g q.1 s) (Icc r₁ r₂) r₀)
      (Icc 0 T ×ˢ univ) := fun r₀ hr₀ ↦
    (hg.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Icc 0 T ×ˢ univ) ↦ ⟨hq.1, hr₀⟩)).add
      ((continuousOn_snd.sub continuousOn_const).mul
        (hgr_c.comp (continuous_fst.prodMk continuous_const).continuousOn
          (fun (q : ℝ × ℝ) (hq : q ∈ Icc 0 T ×ˢ univ) ↦ ⟨hq.1, hr₀⟩)))
  have hg_ext_c : ContinuousOn (fun q : ℝ × ℝ ↦ spatialExt r₁ r₂ g q.1 q.2) (Icc 0 T ×ˢ univ) := by
    let P₁ : ℝ × ℝ → ℝ := fun q ↦ g q.1 r₁ + (q.2 - r₁) * derivWithin (g q.1) (Icc r₁ r₂) r₁
    let P₂ : ℝ × ℝ → ℝ := fun q ↦ g q.1 r₂ + (q.2 - r₂) * derivWithin (g q.1) (Icc r₁ r₂) r₂
    let G : ℝ × ℝ → ℝ := fun q ↦
      if q.2 ≤ r₁ then P₁ q else if r₂ ≤ q.2 then P₂ q else g q.1 (clampInterval r₁ r₂ q.2)
    have hG_c : ContinuousOn G (Icc 0 T ×ˢ univ) := by
      let S₁ : Set (ℝ × ℝ) := Icc 0 T ×ˢ Iic r₁
      let S₂ : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc r₁ r₂
      let S₃ : Set (ℝ × ℝ) := Icc 0 T ×ˢ Ici r₂
      have hS₁ : ContinuousOn G S₁ := (hlin_c r₁ ⟨le_rfl, hr.le⟩).mono
        (Set.prod_mono Subset.rfl (subset_univ _)) |>.congr fun q hq ↦ by
          dsimp only [G, P₁]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h
      have hS₂ : ContinuousOn G S₂ := hg_cl_c.mono
        (Set.prod_mono Subset.rfl (subset_univ _)) |>.congr fun q hq ↦ by
          dsimp only [G, P₁, P₂]; split_ifs with h1 h2
          · rw [clampInterval_eq_of_mem hq.2, le_antisymm h1 hq.2.1]; ring
          · rw [clampInterval_eq_of_mem hq.2, le_antisymm hq.2.2 h2]; ring
          · rfl
      have hS₃ : ContinuousOn G S₃ := (hlin_c r₂ ⟨hr.le, le_rfl⟩).mono
        (Set.prod_mono Subset.rfl (subset_univ _)) |>.congr fun q hq ↦ by
          dsimp only [G, P₂]; split_ifs with h1 h2
          · exact absurd (hr.trans_le hq.2) (not_lt.mpr h1)
          · rfl
          · exact absurd hq.2 h2
      have hU : Icc 0 T ×ˢ univ = (S₁ ∪ S₂) ∪ S₃ := by
        ext q; simp only [S₁, S₂, S₃, mem_prod, mem_univ, and_true, mem_union, mem_Iic, mem_Icc,
          mem_Ici]
        constructor
        · intro ht
          rcases le_total q.2 r₁ with h1 | h1
          · exact Or.inl (Or.inl ⟨ht, h1⟩)
          · rcases le_total q.2 r₂ with h2 | h2
            · exact Or.inl (Or.inr ⟨ht, h1, h2⟩)
            · exact Or.inr ⟨ht, h2⟩
        · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
      have hclosed₁ : IsClosed S₁ := isClosed_Icc.prod isClosed_Iic
      have hclosed₂ : IsClosed S₂ := isClosed_Icc.prod isClosed_Icc
      have hclosed₃ : IsClosed S₃ := isClosed_Icc.prod isClosed_Ici
      rw [hU]
      exact (hS₁.union_of_isClosed hS₂ hclosed₁ hclosed₂).union_of_isClosed hS₃
        (hclosed₁.union hclosed₂) hclosed₃
    exact hG_c.congr fun q _ ↦ by
      dsimp only [G, spatialExt, P₁, P₂]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact congrArg (g q.1)
          (clampInterval_eq_of_mem ⟨(lt_of_not_ge h1).le, (lt_of_not_ge h2).le⟩).symm
  have hderiv : ∀ t ∈ Icc 0 T, ∀ r : ℝ, HasDerivAt (fun s ↦ spatialExt r₁ r₂ g t s)
      (derivWithin (fun s ↦ g t s) (Icc r₁ r₂) (clampInterval r₁ r₂ r)) r := fun t ht r ↦ by
    have hd_l : ∀ x ≤ r₁, HasDerivWithinAt (fun s ↦ spatialExt r₁ r₂ g t s)
        (derivWithin (g t) (Icc r₁ r₂) r₁) (Iic r₁) x := fun x hx ↦
      (by simpa using (((hasDerivWithinAt_id x (Iic r₁)).sub_const r₁).mul_const
        (derivWithin (g t) (Icc r₁ r₂) r₁)).const_add (g t r₁) :
        HasDerivWithinAt (fun y ↦ g t r₁ + (y - r₁) * derivWithin (g t) (Icc r₁ r₂) r₁)
          (derivWithin (g t) (Icc r₁ r₂) r₁) (Iic r₁) x).congr_of_mem
        (fun y (hy : y ≤ r₁) ↦ by
          dsimp only [spatialExt]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]) hx
    have hd_m : ∀ x ∈ Icc r₁ r₂, HasDerivWithinAt (fun s ↦ spatialExt r₁ r₂ g t s)
        (derivWithin (g t) (Icc r₁ r₂) x) (Icc r₁ r₂) x := fun x hx ↦
      (hgr_d t ht x hx).congr_of_mem (fun y hy ↦ spatialExt_eq_of_mem g t hy) hx
    have hd_r : ∀ x ≥ r₂, HasDerivWithinAt (fun s ↦ spatialExt r₁ r₂ g t s)
        (derivWithin (g t) (Icc r₁ r₂) r₂) (Ici r₂) x := fun x hx ↦
      (by simpa using (((hasDerivWithinAt_id x (Ici r₂)).sub_const r₂).mul_const
        (derivWithin (g t) (Icc r₁ r₂) r₂)).const_add (g t r₂) :
        HasDerivWithinAt (fun y ↦ g t r₂ + (y - r₂) * derivWithin (g t) (Icc r₁ r₂) r₂)
          (derivWithin (g t) (Icc r₁ r₂) r₂) (Ici r₂) x).congr_of_mem
        (fun y (hy : r₂ ≤ y) ↦ by
          dsimp only [spatialExt]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hr.trans_le hy)),
            ite_eq_left_iff.mpr fun h ↦ absurd hy h]) hx
    rcases lt_trichotomy r r₁ with hs1 | rfl | hs1
    · rw [show clampInterval r₁ r₂ r = r₁ by simp [clampInterval, (hs1.trans hr).le, hs1.le]]
      exact (hd_l r hs1.le).hasDerivAt (Iic_mem_nhds hs1)
    · rw [clampInterval_eq_of_mem ⟨le_rfl, hr.le⟩]
      exact ((show Iic r ∪ Icc r r₂ = Iic r₂ by ext y; simp; grind) ▸
        (hd_l r le_rfl).union (hd_m r ⟨le_rfl, hr.le⟩)).hasDerivAt (Iic_mem_nhds hr)
    · rcases lt_trichotomy r r₂ with hs2 | rfl | hs2
      · rw [clampInterval_eq_of_mem ⟨hs1.le, hs2.le⟩]
        exact (hd_m r ⟨hs1.le, hs2.le⟩).hasDerivAt (Icc_mem_nhds hs1 hs2)
      · rw [clampInterval_eq_of_mem ⟨hr.le, le_rfl⟩]
        exact ((show Icc r₁ r ∪ Ici r = Ici r₁ by ext y; simp; grind) ▸
          (hd_m r ⟨hr.le, le_rfl⟩).union (hd_r r le_rfl)).hasDerivAt (Ici_mem_nhds hr)
      · rw [show clampInterval r₁ r₂ r = r₂ by simp [clampInterval, hs2.le, hr.le]]
        exact (hd_r r hs2.le).hasDerivAt (Ici_mem_nhds hs2)
  refine ⟨hg_ext_c, hgr_ext_c, hderiv, fun t ht ↦ ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hderiv t ht r).differentiableAt, ?_⟩
  have hder_eq : deriv (fun s ↦ spatialExt r₁ r₂ g t s) =
      fun r ↦ derivWithin (g t) (Icc r₁ r₂) (clampInterval r₁ r₂ r) :=
    funext fun r ↦ (hderiv t ht r).deriv
  rw [hder_eq]
  exact continuousOn_univ.mp (hgr_ext_c.comp (continuousOn_const.prodMk continuousOn_id)
    fun r _ ↦ ⟨ht, mem_univ r⟩)

theorem abs_spatialExt_le_on_margin {r₁ r₂ T M₀ M₁ : ℝ} (hr₁ : 0 ≤ r₁) (hM₁ : 0 ≤ M₁)
    {g : ℝ → ℝ → ℝ} {t r : ℝ}
    (hg₀ : ∀ s ∈ Icc r₁ r₂, |g t s| ≤ M₀)
    (hg₁ : ∀ s ∈ Icc r₁ r₂, |derivWithin (fun y ↦ g t y) (Icc r₁ r₂) s| ≤ M₁)
    (hr_lt : r₁ < r₂) (_ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc (3 * r₁ / 4) (r₂ + r₁ / 4)) :
    |spatialExt r₁ r₂ g t r| ≤ M₀ + (r₁ / 4) * M₁ := by
  dsimp only [spatialExt]
  split_ifs with h1 h2
  · have hstep : |r - r₁| ≤ r₁ / 4 := abs_le.mpr ⟨by linarith [hr_mem.1], by linarith⟩
    have hd := hg₁ r₁ (left_mem_Icc.mpr hr_lt.le)
    have h0 := hg₀ r₁ (left_mem_Icc.mpr hr_lt.le)
    have hm := mul_le_mul hstep hd (abs_nonneg _) (by positivity)
    linarith [abs_add_le (g t r₁) ((r - r₁) * derivWithin (g t) (Icc r₁ r₂) r₁),
      abs_mul (r - r₁) (derivWithin (g t) (Icc r₁ r₂) r₁)]
  · have hstep : |r - r₂| ≤ r₁ / 4 := abs_le.mpr ⟨by linarith, by linarith [hr_mem.2]⟩
    have hd := hg₁ r₂ (right_mem_Icc.mpr hr_lt.le)
    have h0 := hg₀ r₂ (right_mem_Icc.mpr hr_lt.le)
    have hm := mul_le_mul hstep hd (abs_nonneg _) (by positivity)
    linarith [abs_add_le (g t r₂) ((r - r₂) * derivWithin (g t) (Icc r₁ r₂) r₂),
      abs_mul (r - r₂) (derivWithin (g t) (Icc r₁ r₂) r₂)]
  · have h0 := hg₀ r ⟨(lt_of_not_ge h1).le, (lt_of_not_ge h2).le⟩
    linarith [mul_nonneg (show 0 ≤ r₁ / 4 by positivity) hM₁]

/-! ### 2. Smoothly extended $C^1$ characteristic vector field -/

/-- Smooth ($C^\infty$) phase-space box cutoff equal to $1$ on $[r_1, r_2] \times \overline{B}(0,
p_{\max})$ and supported in $[3 r_1 / 4, r_2 + r_1 / 4] \times \overline{B}(0, p_{\max} + 1)$. -/
def phaseBoxCutoff (r₁ r₂ p_max : ℝ) (z : ℝ × Vec2) : ℝ :=
  Real.smoothTransition ((z.1 - 3 * r₁ / 4) / (r₁ / 4)) *
    Real.smoothTransition ((r₂ + r₁ / 4 - z.1) / (r₁ / 4)) *
    Real.smoothTransition ((p_max + 1) ^ 2 - ‖z.2‖ ^ 2)

private lemma contDiff_phaseBoxCutoff (r₁ r₂ p_max : ℝ) :
    ContDiff ℝ ∞ (phaseBoxCutoff r₁ r₂ p_max) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × Vec2 ↦ (z.1 - 3 * r₁ / 4) / (r₁ / 4)) :=
    (contDiff_fst.sub contDiff_const).div_const (r₁ / 4)
  have h2 : ContDiff ℝ ∞ (fun z : ℝ × Vec2 ↦ (r₂ + r₁ / 4 - z.1) / (r₁ / 4)) :=
    (contDiff_const.sub contDiff_fst).div_const (r₁ / 4)
  have hnsq : ContDiff ℝ ∞ (fun z : ℝ × Vec2 ↦ ‖z.2‖ ^ 2) := by
    have heq : (fun z : ℝ × Vec2 ↦ ‖z.2‖ ^ 2) = fun z : ℝ × Vec2 ↦ (z.2 0) ^ 2 + (z.2 1) ^ 2 :=
      funext fun z ↦ norm_sq_eq_coords z.2
    rw [heq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).pow 2)
  exact (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp h1).mul
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp h2)).mul
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub hnsq))

private lemma phaseBoxCutoff_mem_Icc (r₁ r₂ p_max : ℝ) (z : ℝ × Vec2) :
    0 ≤ phaseBoxCutoff r₁ r₂ p_max z ∧ phaseBoxCutoff r₁ r₂ p_max z ≤ 1 := by
  refine ⟨mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.nonneg _), ?_⟩
  calc phaseBoxCutoff r₁ r₂ p_max z ≤ (1 * 1) * 1 :=
        mul_le_mul (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) (by positivity)
    _ = 1 := by ring

private lemma phaseBoxCutoff_eq_one {r₁ r₂ p_max : ℝ} (hr₁ : 0 < r₁) (hp : 0 ≤ p_max)
    {z : ℝ × Vec2} (hz_r : z.1 ∈ Icc r₁ r₂) (hz_p : ‖z.2‖ ≤ p_max) :
    phaseBoxCutoff r₁ r₂ p_max z = 1 := by
  have h1 : Real.smoothTransition ((z.1 - 3 * r₁ / 4) / (r₁ / 4)) = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by linarith [hz_r.1]))
  have h2 : Real.smoothTransition ((r₂ + r₁ / 4 - z.1) / (r₁ / 4)) = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by linarith [hz_r.2]))
  have hsq : ‖z.2‖ ^ 2 ≤ p_max ^ 2 := sq_le_sq' (by linarith [norm_nonneg z.2]) hz_p
  have h3 : Real.smoothTransition ((p_max + 1) ^ 2 - ‖z.2‖ ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith)
  rw [phaseBoxCutoff, h1, h2, h3, mul_one, mul_one]

private lemma phaseBoxCutoff_support {r₁ r₂ p_max : ℝ} (hr₁ : 0 < r₁) (hp : 0 ≤ p_max)
    {z : ℝ × Vec2} (hz : phaseBoxCutoff r₁ r₂ p_max z ≠ 0) :
    z.1 ∈ Icc (3 * r₁ / 4) (r₂ + r₁ / 4) ∧ ‖z.2‖ ≤ p_max + 1 := by
  dsimp only [phaseBoxCutoff] at hz
  have h12 : Real.smoothTransition ((z.1 - 3 * r₁ / 4) / (r₁ / 4)) *
      Real.smoothTransition ((r₂ + r₁ / 4 - z.1) / (r₁ / 4)) ≠ 0 := left_ne_zero_of_mul hz
  have h1 : Real.smoothTransition ((z.1 - 3 * r₁ / 4) / (r₁ / 4)) ≠ 0 := left_ne_zero_of_mul h12
  have h2 : Real.smoothTransition ((r₂ + r₁ / 4 - z.1) / (r₁ / 4)) ≠ 0 := right_ne_zero_of_mul h12
  have h3 : Real.smoothTransition ((p_max + 1) ^ 2 - ‖z.2‖ ^ 2) ≠ 0 := right_ne_zero_of_mul hz
  have hpos1 : 0 < (z.1 - 3 * r₁ / 4) / (r₁ / 4) := by
    by_contra hle; exact h1 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  have hpos2 : 0 < (r₂ + r₁ / 4 - z.1) / (r₁ / 4) := by
    by_contra hle; exact h2 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  have hpos3 : 0 < (p_max + 1) ^ 2 - ‖z.2‖ ^ 2 := by
    by_contra hle; exact h3 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  have hr_l : 3 * r₁ / 4 < z.1 := by
    have := (lt_div_iff₀ (show 0 < r₁ / 4 by positivity)).mp hpos1; linarith
  have hr_r : z.1 < r₂ + r₁ / 4 := by
    have := (lt_div_iff₀ (show 0 < r₁ / 4 by positivity)).mp hpos2; linarith
  have hp_le : ‖z.2‖ ≤ p_max + 1 := by
    have hsq : ‖z.2‖ ^ 2 < (p_max + 1) ^ 2 := by linarith
    nlinarith [norm_nonneg z.2]
  exact ⟨⟨hr_l.le, hr_r.le⟩, hp_le⟩

/-- Smooth ($C^1$) compactly supported characteristic vector field agreeing with the relativistic
cylindrical characteristic field on $[r_1, r_2] \times \overline{B}(0, p_{\max})$ and vanishing
outside $[3 r_1 / 4, r_2 + r_1 / 4] \times \overline{B}(0, p_{\max} + 1)$. -/
def smoothCharField (r₁ r₂ p_max : ℝ) (Er Eθ Bbar : ℝ → ℝ → ℝ) (s : ℝ) (z : ℝ × Vec2) :
    ℝ × Vec2 :=
  let Er_e := spatialExt r₁ r₂ Er s z.1
  let Eθ_e := spatialExt r₁ r₂ Eθ s z.1
  let B_e := spatialExt r₁ r₂ Bbar s z.1
  let χ := phaseBoxCutoff r₁ r₂ p_max z
  let invR := smoothInvR r₁ z.1
  let g0 := MeasureTheory.lorentzFactor z.2
  χ • (relVelR z.2,
    vec2 (Er_e + relVelTheta z.2 * B_e + (z.2 1) ^ 2 * invR / g0)
      (Eθ_e - relVelR z.2 * B_e - z.2 0 * z.2 1 * invR / g0))

theorem smoothCharField_eq_of_mem {r₁ r₂ p_max : ℝ} (hr₁ : 0 < r₁) (hp : 0 ≤ p_max)
    (Er Eθ Bbar : ℝ → ℝ → ℝ) (s : ℝ) {z : ℝ × Vec2}
    (hz_r : z.1 ∈ Icc r₁ r₂) (hz_p : ‖z.2‖ ≤ p_max) :
    smoothCharField r₁ r₂ p_max Er Eθ Bbar s z =
      (relVelR z.2,
        vec2 (radialForce (Er s z.1) (Bbar s z.1) z.1 z.2)
          (angularForce (Eθ s z.1) (Bbar s z.1) z.1 z.2)) := by
  have hEr : spatialExt r₁ r₂ Er s z.1 = Er s z.1 := spatialExt_eq_of_mem Er s hz_r
  have hEθ : spatialExt r₁ r₂ Eθ s z.1 = Eθ s z.1 := spatialExt_eq_of_mem Eθ s hz_r
  have hB : spatialExt r₁ r₂ Bbar s z.1 = Bbar s z.1 := spatialExt_eq_of_mem Bbar s hz_r
  have hχ : phaseBoxCutoff r₁ r₂ p_max z = 1 := phaseBoxCutoff_eq_one hr₁ hp hz_r hz_p
  have hinv : smoothInvR r₁ z.1 = 1 / z.1 := smoothInvR_eq_inv hr₁ (by linarith [hz_r.1])
  rw [smoothCharField, hEr, hEθ, hB, hχ, hinv, one_smul, radialForce_eq_div_lorentzFactor,
    angularForce_eq_div_lorentzFactor]
  congr 1; ext i; fin_cases i <;> simp [vec2_ofLp_zero, vec2_ofLp_one] <;> ring

private def smoothCharBase (r₁ r₂ p_max : ℝ) (z : ℝ × Vec2) : ℝ × Vec2 :=
  let χ := phaseBoxCutoff r₁ r₂ p_max z
  let invR := smoothInvR r₁ z.1
  let g0 := MeasureTheory.lorentzFactor z.2
  χ • (relVelR z.2,
    vec2 ((z.2 1) ^ 2 * invR / g0) (-(z.2 0 * z.2 1 * invR / g0)))

private def smoothCharBasisEr (r₁ r₂ p_max : ℝ) (z : ℝ × Vec2) : ℝ × Vec2 :=
  (0, vec2 (phaseBoxCutoff r₁ r₂ p_max z) 0)

private def smoothCharBasisEθ (r₁ r₂ p_max : ℝ) (z : ℝ × Vec2) : ℝ × Vec2 :=
  (0, vec2 0 (phaseBoxCutoff r₁ r₂ p_max z))

private def smoothCharBasisB (r₁ r₂ p_max : ℝ) (z : ℝ × Vec2) : ℝ × Vec2 :=
  let χ := phaseBoxCutoff r₁ r₂ p_max z
  (0, vec2 (χ * relVelTheta z.2) (-(χ * relVelR z.2)))

private lemma smoothCharField_decomp (r₁ r₂ p_max : ℝ) (Er Eθ Bbar : ℝ → ℝ → ℝ)
    (s : ℝ) (z : ℝ × Vec2) :
    smoothCharField r₁ r₂ p_max Er Eθ Bbar s z =
      smoothCharBase r₁ r₂ p_max z +
        spatialExt r₁ r₂ Er s z.1 • smoothCharBasisEr r₁ r₂ p_max z +
        spatialExt r₁ r₂ Eθ s z.1 • smoothCharBasisEθ r₁ r₂ p_max z +
        spatialExt r₁ r₂ Bbar s z.1 • smoothCharBasisB r₁ r₂ p_max z := by
  dsimp only [smoothCharField, smoothCharBase, smoothCharBasisEr, smoothCharBasisEθ,
    smoothCharBasisB]
  refine Prod.ext (by simp) ?_
  ext i; fin_cases i <;> simp [vec2_ofLp_zero, vec2_ofLp_one] <;> ring

private lemma contDiff_smoothCharBasis {r₁ r₂ p_max : ℝ} (hr₁ : 0 < r₁) :
    ContDiff ℝ ∞ (smoothCharBase r₁ r₂ p_max) ∧
    ContDiff ℝ ∞ (smoothCharBasisEr r₁ r₂ p_max) ∧
    ContDiff ℝ ∞ (smoothCharBasisEθ r₁ r₂ p_max) ∧
    ContDiff ℝ ∞ (smoothCharBasisB r₁ r₂ p_max) := by
  have hχ := contDiff_phaseBoxCutoff r₁ r₂ p_max
  have hinv := (contDiff_smoothInvR hr₁).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × Vec2 → ℝ))
  have hg0 := contDiff_lorentzFactor_vec2.comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Vec2 → Vec2))
  have hg0_ne : ∀ z : ℝ × Vec2, MeasureTheory.lorentzFactor z.2 ≠ 0 :=
    fun z ↦ (MeasureTheory.lorentzFactor_pos z.2).ne'
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Vec2 → Vec2))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Vec2 → Vec2))
  have hvr := contDiff_relVelR.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Vec2 → Vec2))
  have hvθ := contDiff_relVelTheta.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Vec2 → Vec2))
  have hvec2 : ∀ {f g : ℝ × Vec2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ (fun z ↦ vec2 (f z) (g z)) := fun {f g} hf hg ↦ by
    have heq : (fun z ↦ vec2 (f z) (g z)) =
        fun z ↦ f z • vec2 1 0 + g z • vec2 0 1 := funext fun z ↦ vec2_eq_smul_add_smul _ _
    rw [heq]; exact (hf.smul contDiff_const).add (hg.smul contDiff_const)
  refine ⟨hχ.smul (hvr.prodMk (hvec2 (((hp1.pow 2).mul hinv).div hg0 hg0_ne)
      (((hp0.mul hp1).mul hinv).div hg0 hg0_ne).neg)),
    contDiff_const.prodMk (hvec2 hχ contDiff_const),
    contDiff_const.prodMk (hvec2 contDiff_const hχ),
    contDiff_const.prodMk (hvec2 (hχ.mul hvθ) (hχ.mul hvr).neg)⟩

private lemma compact_bound_of_phaseSupport {r₁ r₂ p_max : ℝ} {F : Type*}
    [NormedAddCommGroup F] {g : ℝ × Vec2 → F} (hg : Continuous g)
    (hsupp : ∀ z : ℝ × Vec2,
      z ∉ Icc (3 * r₁ / 4) (r₂ + r₁ / 4) ×ˢ closedBall (0 : Vec2) (p_max + 1) → g z = 0) :
    ∃ M ≥ 0, ∀ z : ℝ × Vec2, ‖g z‖ ≤ M := by
  let K : Set (ℝ × Vec2) := Icc (3 * r₁ / 4) (r₂ + r₁ / 4) ×ˢ closedBall (0 : Vec2) (p_max + 1)
  have hK_cp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 (p_max + 1))
  obtain ⟨M, hM⟩ := hK_cp.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ K
  · exact (hM z hz).trans (le_max_left _ _)
  · rw [hsupp z hz, norm_zero]; exact le_max_right _ _

private lemma box_fderiv_zero {r₁ r₂ p_max : ℝ} {f : ℝ × Vec2 → ℝ × Vec2}
    (hf_0 : ∀ z ∉ Icc (3 * r₁ / 4) (r₂ + r₁ / 4) ×ˢ closedBall (0 : Vec2) (p_max + 1), f z = 0)
    (_hf_s : ContDiff ℝ ∞ f)
    {z : ℝ × Vec2}
    (hz : z ∉ Icc (3 * r₁ / 4) (r₂ + r₁ / 4) ×ˢ closedBall (0 : Vec2) (p_max + 1)) :
    fderiv ℝ f z = 0 := by
  have hBox_cl : IsClosed (Icc (3 * r₁ / 4) (r₂ + r₁ / 4) ×ˢ closedBall (0 : Vec2) (p_max + 1)) :=
    isClosed_Icc.prod isClosed_closedBall
  have hev : f =ᶠ[𝓝 z] fun _ ↦ 0 := Eventually.mono (hBox_cl.isOpen_compl.mem_nhds hz) hf_0
  rw [hev.fderiv_eq, fderiv_const_apply]

private lemma smoothCharBasis_bounds {r₁ r₂ p_max : ℝ} (hr₁ : 0 < r₁) (hp : 0 ≤ p_max) :
    ∃ M₀d MEr₀ MEr₁ MEθ₀ MEθ₁ MB₀ MB₁ : ℝ,
      0 ≤ M₀d ∧ 0 ≤ MEr₀ ∧ 0 ≤ MEr₁ ∧ 0 ≤ MEθ₀ ∧ 0 ≤ MEθ₁ ∧ 0 ≤ MB₀ ∧ 0 ≤ MB₁ ∧
      (∀ z : ℝ × Vec2, ‖fderiv ℝ (smoothCharBase r₁ r₂ p_max) z‖ ≤ M₀d) ∧
      (∀ z : ℝ × Vec2, ‖smoothCharBasisEr r₁ r₂ p_max z‖ ≤ MEr₀) ∧
      (∀ z : ℝ × Vec2, ‖fderiv ℝ (smoothCharBasisEr r₁ r₂ p_max) z‖ ≤ MEr₁) ∧
      (∀ z : ℝ × Vec2, ‖smoothCharBasisEθ r₁ r₂ p_max z‖ ≤ MEθ₀) ∧
      (∀ z : ℝ × Vec2, ‖fderiv ℝ (smoothCharBasisEθ r₁ r₂ p_max) z‖ ≤ MEθ₁) ∧
      (∀ z : ℝ × Vec2, ‖smoothCharBasisB r₁ r₂ p_max z‖ ≤ MB₀) ∧
      (∀ z : ℝ × Vec2, ‖fderiv ℝ (smoothCharBasisB r₁ r₂ p_max) z‖ ≤ MB₁) := by
  obtain ⟨hV0_s, hEr_s, hEθ_s, hB_s⟩ := contDiff_smoothCharBasis (r₁ := r₁) (r₂ := r₂)
    (p_max := p_max) hr₁
  let Box : Set (ℝ × Vec2) := Icc (3 * r₁ / 4) (r₂ + r₁ / 4) ×ˢ closedBall (0 : Vec2) (p_max + 1)
  have hχ_0 : ∀ z ∉ Box, phaseBoxCutoff r₁ r₂ p_max z = 0 := fun z hz ↦ by
    by_contra hne
    have hsp := phaseBoxCutoff_support hr₁ hp hne
    exact hz (mem_prod.mpr ⟨hsp.1, mem_closedBall_zero_iff.mpr hsp.2⟩)
  have hV0_0 : ∀ z ∉ Box, smoothCharBase r₁ r₂ p_max z = 0 := fun z hz ↦ by
    simp [smoothCharBase, hχ_0 z hz]
  have hEr_0 : ∀ z ∉ Box, smoothCharBasisEr r₁ r₂ p_max z = 0 := fun z hz ↦ by
    simp [smoothCharBasisEr, hχ_0 z hz]
  have hEθ_0 : ∀ z ∉ Box, smoothCharBasisEθ r₁ r₂ p_max z = 0 := fun z hz ↦ by
    simp [smoothCharBasisEθ, hχ_0 z hz]
  have hB_0 : ∀ z ∉ Box, smoothCharBasisB r₁ r₂ p_max z = 0 := fun z hz ↦ by
    simp [smoothCharBasisB, hχ_0 z hz]
  obtain ⟨M₀d, hM₀d_nn, hM₀d⟩ := compact_bound_of_phaseSupport
    (hV0_s.continuous_fderiv (by simp)) fun z hz ↦ box_fderiv_zero hV0_0 hV0_s hz
  obtain ⟨MEr₀, hMEr₀_nn, hMEr₀⟩ := compact_bound_of_phaseSupport hEr_s.continuous hEr_0
  obtain ⟨MEr₁, hMEr₁_nn, hMEr₁⟩ := compact_bound_of_phaseSupport
    (hEr_s.continuous_fderiv (by simp)) fun z hz ↦ box_fderiv_zero hEr_0 hEr_s hz
  obtain ⟨MEθ₀, hMEθ₀_nn, hMEθ₀⟩ := compact_bound_of_phaseSupport hEθ_s.continuous hEθ_0
  obtain ⟨MEθ₁, hMEθ₁_nn, hMEθ₁⟩ := compact_bound_of_phaseSupport
    (hEθ_s.continuous_fderiv (by simp)) fun z hz ↦ box_fderiv_zero hEθ_0 hEθ_s hz
  obtain ⟨MB₀, hMB₀_nn, hMB₀⟩ := compact_bound_of_phaseSupport hB_s.continuous hB_0
  obtain ⟨MB₁, hMB₁_nn, hMB₁⟩ := compact_bound_of_phaseSupport
    (hB_s.continuous_fderiv (by simp)) fun z hz ↦ box_fderiv_zero hB_0 hB_s hz
  exact ⟨M₀d, MEr₀, MEr₁, MEθ₀, MEθ₁, MB₀, MB₁,
    hM₀d_nn, hMEr₀_nn, hMEr₁_nn, hMEθ₀_nn, hMEθ₁_nn, hMB₀_nn, hMB₁_nn,
    hM₀d, hMEr₀, hMEr₁, hMEθ₀, hMEθ₁, hMB₀, hMB₁⟩

private lemma hasFDerivAt_spatialExt_smul {r₁ r₂ T : ℝ} {g : ℝ → ℝ → ℝ}
    {w : ℝ × Vec2 → ℝ × Vec2}
    (hg_hd : ∀ τ ∈ Icc 0 T, ∀ r : ℝ, HasDerivAt (fun s ↦ spatialExt r₁ r₂ g τ s)
      (derivWithin (g τ) (Icc r₁ r₂) (clampInterval r₁ r₂ r)) r)
    (hw : ContDiff ℝ ∞ w) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (z : ℝ × Vec2) :
    HasFDerivAt (fun y : ℝ × Vec2 ↦ spatialExt r₁ r₂ g τ y.1 • w y)
      (spatialExt r₁ r₂ g τ z.1 • fderiv ℝ w z +
        derivWithin (g τ) (Icc r₁ r₂) (clampInterval r₁ r₂ z.1) •
          (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (w z)) z := by
  have hg_fd : HasFDerivAt (fun y : ℝ × Vec2 ↦ spatialExt r₁ r₂ g τ y.1)
      (derivWithin (g τ) (Icc r₁ r₂) (clampInterval r₁ r₂ z.1) •
        ContinuousLinearMap.fst ℝ ℝ Vec2) z := by
    refine ((hg_hd τ hτ z.1).hasFDerivAt.comp z (hasFDerivAt_fst (p := z))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]
  refine (hg_fd.smul (hw.differentiable (by simp) z).hasFDerivAt).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v ↦ by simp [smul_smul]

private lemma smoothCharField_fderiv_eq {r₁ r₂ p_max T : ℝ} (hr₁ : 0 < r₁)
    {Er Eθ Bbar : ℝ → ℝ → ℝ}
    (hEr_hd : ∀ τ ∈ Icc 0 T, ∀ r : ℝ, HasDerivAt (fun s ↦ spatialExt r₁ r₂ Er τ s)
      (derivWithin (Er τ) (Icc r₁ r₂) (clampInterval r₁ r₂ r)) r)
    (hEθ_hd : ∀ τ ∈ Icc 0 T, ∀ r : ℝ, HasDerivAt (fun s ↦ spatialExt r₁ r₂ Eθ τ s)
      (derivWithin (Eθ τ) (Icc r₁ r₂) (clampInterval r₁ r₂ r)) r)
    (hB_hd : ∀ τ ∈ Icc 0 T, ∀ r : ℝ, HasDerivAt (fun s ↦ spatialExt r₁ r₂ Bbar τ s)
      (derivWithin (Bbar τ) (Icc r₁ r₂) (clampInterval r₁ r₂ r)) r) :
    ∀ τ ∈ Icc 0 T, ∀ z : ℝ × Vec2,
      fderiv ℝ (smoothCharField r₁ r₂ p_max Er Eθ Bbar τ) z =
        fderiv ℝ (smoothCharBase r₁ r₂ p_max) z +
        (spatialExt r₁ r₂ Er τ z.1 • fderiv ℝ (smoothCharBasisEr r₁ r₂ p_max) z +
          derivWithin (Er τ) (Icc r₁ r₂) (clampInterval r₁ r₂ z.1) •
            (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (smoothCharBasisEr r₁ r₂ p_max z)) +
        (spatialExt r₁ r₂ Eθ τ z.1 • fderiv ℝ (smoothCharBasisEθ r₁ r₂ p_max) z +
          derivWithin (Eθ τ) (Icc r₁ r₂) (clampInterval r₁ r₂ z.1) •
            (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (smoothCharBasisEθ r₁ r₂ p_max z)) +
        (spatialExt r₁ r₂ Bbar τ z.1 • fderiv ℝ (smoothCharBasisB r₁ r₂ p_max) z +
          derivWithin (Bbar τ) (Icc r₁ r₂) (clampInterval r₁ r₂ z.1) •
            (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (smoothCharBasisB r₁ r₂ p_max z)) := by
  obtain ⟨hV0_s, hEr_s, hEθ_s, hB_s⟩ := contDiff_smoothCharBasis (r₁ := r₁) (r₂ := r₂)
    (p_max := p_max) hr₁
  intro τ hτ z
  have h0 : HasFDerivAt (smoothCharBase r₁ r₂ p_max)
      (fderiv ℝ (smoothCharBase r₁ r₂ p_max) z) z :=
    (hV0_s.differentiable (by simp) z).hasFDerivAt
  have h1 := hasFDerivAt_spatialExt_smul hEr_hd hEr_s hτ z
  have h2 := hasFDerivAt_spatialExt_smul hEθ_hd hEθ_s hτ z
  have h3 := hasFDerivAt_spatialExt_smul hB_hd hB_s hτ z
  have hfd : HasFDerivAt (smoothCharField r₁ r₂ p_max Er Eθ Bbar τ) _ z :=
    (((h0.add h1).add h2).add h3).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ smoothCharField_decomp r₁ r₂ p_max Er Eθ Bbar τ y)
  exact hfd.fderiv

/-- Regularity, joint continuity of $D_z V$, and uniform global Lipschitz constant $K$
(depending only on $r_1, r_2, p_{\max}, M_{EB}, L_{EB}$, independent of $T$) for `smoothCharField`.
-/
theorem smoothCharField_reg_bounds {r₁ r₂ p_max M_EB L_EB : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hp : 0 ≤ p_max) (hM : 0 ≤ M_EB) (hL : 0 ≤ L_EB) :
    ∃ K ≥ 0, ∀ {T : ℝ} (_hT : 0 < T) {Er Eθ Bbar : ℝ → ℝ → ℝ},
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bbar q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        |Er t r| ≤ M_EB ∧ |Eθ t r| ≤ M_EB ∧ |Bbar t r| ≤ M_EB) →
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        |derivWithin (Er t) (Icc r₁ r₂) r| ≤ L_EB ∧
        |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ L_EB ∧
        |derivWithin (Bbar t) (Icc r₁ r₂) r| ≤ L_EB) →
      let V := smoothCharField r₁ r₂ p_max Er Eθ Bbar
      ContinuousOn (uncurry V) (Icc 0 T ×ˢ univ) ∧
      (∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ)) ∧
      ContinuousOn (fun p : ℝ × (ℝ × Vec2) ↦ fderiv ℝ (V p.1) p.2) (Icc 0 T ×ˢ univ) ∧
      (∀ τ ∈ Icc 0 T, ∀ z : ℝ × Vec2, ‖fderiv ℝ (V τ) z‖ ≤ K) ∧
      (∀ τ ∈ Icc 0 T, ∀ z₁ z₂ : ℝ × Vec2, ‖V τ z₁ - V τ z₂‖ ≤ K * ‖z₁ - z₂‖) := by
  obtain ⟨hV0_s, hEr_s, hEθ_s, hB_s⟩ := contDiff_smoothCharBasis (r₁ := r₁) (r₂ := r₂)
    (p_max := p_max) hr₁
  obtain ⟨M₀d, MEr₀, MEr₁, MEθ₀, MEθ₁, MB₀, MB₁,
    hM₀d_nn, hMEr₀_nn, hMEr₁_nn, hMEθ₀_nn, hMEθ₁_nn, hMB₀_nn, hMB₁_nn,
    hM₀d, hMEr₀, hMEr₁, hMEθ₀, hMEθ₁, hMB₀, hMB₁⟩ :=
    smoothCharBasis_bounds (r₂ := r₂) hr₁ hp
  let Box : Set (ℝ × Vec2) := Icc (3 * r₁ / 4) (r₂ + r₁ / 4) ×ˢ closedBall (0 : Vec2) (p_max + 1)
  have hχ_0 : ∀ z ∉ Box, phaseBoxCutoff r₁ r₂ p_max z = 0 := fun z hz ↦ by
    by_contra hne
    have hsp := phaseBoxCutoff_support hr₁ hp hne
    exact hz (mem_prod.mpr ⟨hsp.1, mem_closedBall_zero_iff.mpr hsp.2⟩)
  let Mext : ℝ := M_EB + (r₁ / 4) * L_EB
  let K : ℝ := M₀d + Mext * (MEr₁ + MEθ₁ + MB₁) + L_EB * (MEr₀ + MEθ₀ + MB₀)
  have hK_nn : 0 ≤ K := by dsimp [K, Mext]; positivity
  refine ⟨K, hK_nn, ?_⟩
  intro T hT Er Eθ Bbar hEr_c1 hEθ_c1 hBbar_c1 hbd0 hbd1
  obtain ⟨hEr_ec, hEr_dc, hEr_hd, hEr_cs⟩ := continuousOn_spatialExt_and_deriv hT hr hEr_c1
  obtain ⟨hEθ_ec, hEθ_dc, hEθ_hd, hEθ_cs⟩ := continuousOn_spatialExt_and_deriv hT hr hEθ_c1
  obtain ⟨hB_ec, hB_dc, hB_hd, hB_cs⟩ := continuousOn_spatialExt_and_deriv hT hr hBbar_c1
  intro V
  have hV_eq := smoothCharField_decomp r₁ r₂ p_max Er Eθ Bbar
  have hmaps_12 : MapsTo (fun p : ℝ × (ℝ × Vec2) ↦ (p.1, p.2.1))
      (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hproj_12 : Continuous (fun p : ℝ × (ℝ × Vec2) ↦ (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hV_cont : ContinuousOn (uncurry V) (Icc 0 T ×ˢ univ) := by
    have hsum : ContinuousOn (fun p : ℝ × (ℝ × Vec2) ↦
        smoothCharBase r₁ r₂ p_max p.2 +
          spatialExt r₁ r₂ Er p.1 p.2.1 • smoothCharBasisEr r₁ r₂ p_max p.2 +
          spatialExt r₁ r₂ Eθ p.1 p.2.1 • smoothCharBasisEθ r₁ r₂ p_max p.2 +
          spatialExt r₁ r₂ Bbar p.1 p.2.1 • smoothCharBasisB r₁ r₂ p_max p.2) (Icc 0 T ×ˢ univ) :=
      (((hV0_s.continuous.comp continuous_snd).continuousOn.fun_add
        ((hEr_ec.comp hproj_12.continuousOn hmaps_12).fun_smul
          (hEr_s.continuous.comp continuous_snd).continuousOn)).fun_add
        ((hEθ_ec.comp hproj_12.continuousOn hmaps_12).fun_smul
          (hEθ_s.continuous.comp continuous_snd).continuousOn)).fun_add
        ((hB_ec.comp hproj_12.continuousOn hmaps_12).fun_smul
          (hB_s.continuous.comp continuous_snd).continuousOn)
    exact hsum.congr fun p _ ↦ hV_eq p.1 p.2
  have hV_sm : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ) := fun τ hτ ↦ by
    have heq : V τ = fun z ↦ smoothCharBase r₁ r₂ p_max z +
        spatialExt r₁ r₂ Er τ z.1 • smoothCharBasisEr r₁ r₂ p_max z +
        spatialExt r₁ r₂ Eθ τ z.1 • smoothCharBasisEθ r₁ r₂ p_max z +
        spatialExt r₁ r₂ Bbar τ z.1 • smoothCharBasisB r₁ r₂ p_max z := funext (hV_eq τ)
    rw [heq]
    exact ((((hV0_s.of_le (by simp)).add
      (((hEr_cs τ hτ).comp contDiff_fst).smul (hEr_s.of_le (by simp)))).add
      (((hEθ_cs τ hτ).comp contDiff_fst).smul (hEθ_s.of_le (by simp)))).add
      (((hB_cs τ hτ).comp contDiff_fst).smul (hB_s.of_le (by simp))))
  have hV_fd_eq := smoothCharField_fderiv_eq (p_max := p_max) hr₁ hEr_hd hEθ_hd hB_hd
  have hsm_c : ∀ {d : ℝ × (ℝ × Vec2) → ℝ} {w : ℝ × Vec2 → ℝ × Vec2},
      ContinuousOn d (Icc 0 T ×ˢ univ) → ContDiff ℝ ∞ w →
      ContinuousOn (fun p : ℝ × (ℝ × Vec2) ↦
        d p • (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (w p.2)) (Icc 0 T ×ˢ univ) := by
    intro d w hd hw
    have hL : Continuous (fun z : ℝ × Vec2 ↦
        (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (w z)) :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ × Vec2) (ℝ × Vec2)
        (ContinuousLinearMap.fst ℝ ℝ Vec2)).continuous.comp hw.continuous
    exact hd.fun_smul (hL.comp continuous_snd).continuousOn
  have hV_fd_c : ContinuousOn (fun p : ℝ × (ℝ × Vec2) ↦ fderiv ℝ (V p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
    have hsum : ContinuousOn (fun p : ℝ × (ℝ × Vec2) ↦
        fderiv ℝ (smoothCharBase r₁ r₂ p_max) p.2 +
        (spatialExt r₁ r₂ Er p.1 p.2.1 • fderiv ℝ (smoothCharBasisEr r₁ r₂ p_max) p.2 +
          derivWithin (Er p.1) (Icc r₁ r₂) (clampInterval r₁ r₂ p.2.1) •
            (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (smoothCharBasisEr r₁ r₂ p_max p.2)) +
        (spatialExt r₁ r₂ Eθ p.1 p.2.1 • fderiv ℝ (smoothCharBasisEθ r₁ r₂ p_max) p.2 +
          derivWithin (Eθ p.1) (Icc r₁ r₂) (clampInterval r₁ r₂ p.2.1) •
            (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (smoothCharBasisEθ r₁ r₂ p_max p.2)) +
        (spatialExt r₁ r₂ Bbar p.1 p.2.1 • fderiv ℝ (smoothCharBasisB r₁ r₂ p_max) p.2 +
          derivWithin (Bbar p.1) (Icc r₁ r₂) (clampInterval r₁ r₂ p.2.1) •
            (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight
              (smoothCharBasisB r₁ r₂ p_max p.2))) (Icc 0 T ×ˢ univ) :=
      (((hV0_s.continuous_fderiv (by simp)).comp continuous_snd).continuousOn.fun_add
        (((hEr_ec.comp hproj_12.continuousOn hmaps_12).fun_smul
          ((hEr_s.continuous_fderiv (by simp)).comp continuous_snd).continuousOn).fun_add
          (hsm_c (hEr_dc.comp hproj_12.continuousOn hmaps_12) hEr_s))).fun_add
        (((hEθ_ec.comp hproj_12.continuousOn hmaps_12).fun_smul
          ((hEθ_s.continuous_fderiv (by simp)).comp continuous_snd).continuousOn).fun_add
          (hsm_c (hEθ_dc.comp hproj_12.continuousOn hmaps_12) hEθ_s)) |>.fun_add
        (((hB_ec.comp hproj_12.continuousOn hmaps_12).fun_smul
          ((hB_s.continuous_fderiv (by simp)).comp continuous_snd).continuousOn).fun_add
          (hsm_c (hB_dc.comp hproj_12.continuousOn hmaps_12) hB_s))
    exact hsum.congr fun p hp ↦ hV_fd_eq p.1 hp.1 p.2
  have hV_fd_bd : ∀ τ ∈ Icc 0 T, ∀ z : ℝ × Vec2, ‖fderiv ℝ (V τ) z‖ ≤ K := fun τ hτ z ↦ by
    rw [hV_fd_eq τ hτ z]
    by_cases hz : z ∈ Box
    · have hz_r : z.1 ∈ Icc (3 * r₁ / 4) (r₂ + r₁ / 4) := hz.1
      have hg0_bd := hbd0 τ hτ
      have hg1_bd := hbd1 τ hτ
      have hEr_eb : |spatialExt r₁ r₂ Er τ z.1| ≤ Mext :=
        abs_spatialExt_le_on_margin hr₁.le hL (fun s hs ↦ (hg0_bd s hs).1)
          (fun s hs ↦ (hg1_bd s hs).1) hr hτ hz_r
      have hEθ_eb : |spatialExt r₁ r₂ Eθ τ z.1| ≤ Mext :=
        abs_spatialExt_le_on_margin hr₁.le hL (fun s hs ↦ (hg0_bd s hs).2.1)
          (fun s hs ↦ (hg1_bd s hs).2.1) hr hτ hz_r
      have hB_eb : |spatialExt r₁ r₂ Bbar τ z.1| ≤ Mext :=
        abs_spatialExt_le_on_margin hr₁.le hL (fun s hs ↦ (hg0_bd s hs).2.2)
          (fun s hs ↦ (hg1_bd s hs).2.2) hr hτ hz_r
      have hcl_m := clampInterval_mem hr.le z.1
      have hfst_bd : ‖(ContinuousLinearMap.fst ℝ ℝ Vec2 : ℝ × Vec2 →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [ContinuousLinearMap.coe_fst', one_mul]
          exact norm_fst_le v
      have hterm_bd : ∀ {a d M₀ M₁ : ℝ} {w : ℝ × Vec2 → ℝ × Vec2},
          |a| ≤ Mext → |d| ≤ L_EB → ‖w z‖ ≤ M₀ → ‖fderiv ℝ w z‖ ≤ M₁ → 0 ≤ M₀ → 0 ≤ M₁ →
          ‖a • fderiv ℝ w z + d • (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (w z)‖ ≤
            Mext * M₁ + L_EB * M₀ := fun {a d M₀ M₁} {w} ha hd hw₀ hw₁ hM₀' hM₁' ↦ by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ha hw₁ (norm_nonneg _) (by positivity)
        · rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
          have h1 : ‖(ContinuousLinearMap.fst ℝ ℝ Vec2 : ℝ × Vec2 →L[ℝ] ℝ)‖ * ‖w z‖ ≤ 1 * M₀ :=
            mul_le_mul hfst_bd hw₀ (norm_nonneg _) zero_le_one
          rw [one_mul] at h1
          exact mul_le_mul hd h1 (by positivity) hL
      have h0 := hM₀d z
      have h1 := hterm_bd (a := spatialExt r₁ r₂ Er τ z.1)
        (d := derivWithin (Er τ) (Icc r₁ r₂) (clampInterval r₁ r₂ z.1))
        hEr_eb (hg1_bd _ hcl_m).1 (hMEr₀ z) (hMEr₁ z) hMEr₀_nn hMEr₁_nn
      have h2 := hterm_bd (a := spatialExt r₁ r₂ Eθ τ z.1)
        (d := derivWithin (Eθ τ) (Icc r₁ r₂) (clampInterval r₁ r₂ z.1))
        hEθ_eb (hg1_bd _ hcl_m).2.1 (hMEθ₀ z) (hMEθ₁ z) hMEθ₀_nn hMEθ₁_nn
      have h3 := hterm_bd (a := spatialExt r₁ r₂ Bbar τ z.1)
        (d := derivWithin (Bbar τ) (Icc r₁ r₂) (clampInterval r₁ r₂ z.1))
        hB_eb (hg1_bd _ hcl_m).2.2 (hMB₀ z) (hMB₁ z) hMB₀_nn hMB₁_nn
      have htri := (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h0 h1)) h2)) h3)
      dsimp only [K]; linarith
    · have hV0_0 : ∀ y ∉ Box, smoothCharBase r₁ r₂ p_max y = 0 := fun y hy ↦ by
        simp [smoothCharBase, hχ_0 y hy]
      have hEr_0 : ∀ y ∉ Box, smoothCharBasisEr r₁ r₂ p_max y = 0 := fun y hy ↦ by
        simp [smoothCharBasisEr, hχ_0 y hy]
      have hEθ_0 : ∀ y ∉ Box, smoothCharBasisEθ r₁ r₂ p_max y = 0 := fun y hy ↦ by
        simp [smoothCharBasisEθ, hχ_0 y hy]
      have hB_0 : ∀ y ∉ Box, smoothCharBasisB r₁ r₂ p_max y = 0 := fun y hy ↦ by
        simp [smoothCharBasisB, hχ_0 y hy]
      rw [box_fderiv_zero hV0_0 hV0_s hz, box_fderiv_zero hEr_0 hEr_s hz, hEr_0 z hz,
        box_fderiv_zero hEθ_0 hEθ_s hz, hEθ_0 z hz, box_fderiv_zero hB_0 hB_s hz, hB_0 z hz]
      simp [hK_nn]
  have hV_lip : ∀ τ ∈ Icc 0 T, ∀ z₁ z₂ : ℝ × Vec2, ‖V τ z₁ - V τ z₂‖ ≤ K * ‖z₁ - z₂‖ :=
    fun τ hτ z₁ z₂ ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hV_sm τ hτ).differentiable one_ne_zero z) (fun z _ ↦ hV_fd_bd τ hτ z)
      (mem_univ z₂) (mem_univ z₁)
  exact ⟨hV_cont, hV_sm, hV_fd_c, hV_fd_bd, hV_lip⟩

/-- Momentum norm bound along any characteristic flow of `smoothCharField`, valid across the
entire phase-space cutoff zone thanks to exact cancellation of magnetic, centrifugal, and
Coriolis forces even under the scalar multiplier $\chi_r \chi_p \in [0, 1]$. -/
theorem smoothCharField_momentum_bound {r₁ r₂ T p_max ME_ext t : ℝ}
    (hr₁ : 0 < r₁) (hp : 0 ≤ p_max) (hME : 0 ≤ ME_ext) (ht : t ∈ Icc 0 T)
    {Er Eθ Bbar : ℝ → ℝ → ℝ}
    (hE_bd : ∀ τ ∈ Icc 0 T, ∀ r ∈ Icc (3 * r₁ / 4) (r₂ + r₁ / 4),
      Real.sqrt (spatialExt r₁ r₂ Er τ r ^ 2 + spatialExt r₁ r₂ Eθ τ r ^ 2) ≤ ME_ext)
    {V : ℝ → ℝ × Vec2 → ℝ × Vec2}
    (hV_eq : V = smoothCharField r₁ r₂ p_max Er Eθ Bbar)
    (hV_cont : ContinuousOn (uncurry V) (Icc 0 T ×ˢ univ))
    {K : ℝ} (hV_lip : ∀ τ ∈ Icc 0 T, ∀ z₁ z₂, ‖V τ z₁ - V τ z₂‖ ≤ K * ‖z₁ - z₂‖)
    (z : ℝ × Vec2) {u : ℝ} (hu : u ∈ Icc 0 T) :
    ‖(ODE.nonautFlow V 0 T t z u).2‖ ≤ ‖z.2‖ + 2 * ME_ext * |t - u| := by
  let γ : ℝ → ℝ × Vec2 := ODE.nonautFlow V 0 T t z
  let P : ℝ → Vec2 := fun τ ↦ (γ τ).2
  have hγ_cont : ContinuousOn γ (Icc 0 T) := ODE.continuousOn_nonautFlow ht hV_cont hV_lip z
  have hP_cont : ContinuousOn P (Icc 0 T) := continuous_snd.comp_continuousOn hγ_cont
  have hnorm_cont : ContinuousOn (fun τ ↦ ‖P τ‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn hP_cont
  let I : Set ℝ := uIcc t u
  have hI_sub : I ⊆ Icc 0 T := uIcc_subset_Icc ht hu
  have hne : ((fun τ ↦ ‖P τ‖) '' I).Nonempty := ⟨‖P t‖, t, left_mem_uIcc, rfl⟩
  obtain ⟨τ₀, hτ₀, hmax⟩ :=
    isCompact_uIcc.exists_isMaxOn ⟨t, left_mem_uIcc⟩ (hnorm_cont.mono hI_sub)
  let MP : ℝ := ‖P τ₀‖
  have hle_MP : ∀ τ ∈ I, ‖P τ‖ ≤ MP := fun τ hτ ↦ hmax hτ
  have hP_hd : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ ‖P s‖ ^ 2)
      (2 * ⟪P τ, (V τ (γ τ)).2⟫) (Icc 0 T) τ := fun τ hτ ↦ by
    have hdγ := ODE.hasDerivWithinAt_nonautFlow ht hV_cont hV_lip z hτ
    have hdP : HasDerivWithinAt P (V τ (γ τ)).2 (Icc 0 T) τ :=
      (ContinuousLinearMap.snd ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt τ hdγ
    have hd0 : HasDerivWithinAt (fun s ↦ P s 0) ((V τ (γ τ)).2 0) (Icc 0 T) τ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ hdP
    have hd1 : HasDerivWithinAt (fun s ↦ P s 1) ((V τ (γ τ)).2 1) (Icc 0 T) τ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ hdP
    have hsq := ((hd0.pow 2).add (hd1.pow 2)).congr (fun s _ ↦ norm_sq_eq_coords (P s))
      (norm_sq_eq_coords (P τ))
    refine hsq.congr_deriv ?_
    rw [inner_vec2_eq]; ring
  have hsq_deriv_bd : ∀ τ ∈ I,
      ‖2 * ⟪P τ, (V τ (γ τ)).2⟫‖ ≤ 2 * ME_ext * MP := fun τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T := hI_sub hτ
    rw [hV_eq, smoothCharField]
    by_cases hχ0 : phaseBoxCutoff r₁ r₂ p_max (γ τ) = 0
    · simp only [hχ0, zero_smul, Prod.snd_zero, inner_zero_right, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hME) (norm_nonneg _)
    · have hsupp := phaseBoxCutoff_support hr₁ hp hχ0
      have hχ_bd := phaseBoxCutoff_mem_Icc r₁ r₂ p_max (γ τ)
      have hinv : smoothInvR r₁ (γ τ).1 = 1 / (γ τ).1 :=
        smoothInvR_eq_inv hr₁ (by linarith [hsupp.1.1])
      have hinner : ⟪P τ, (phaseBoxCutoff r₁ r₂ p_max (γ τ) •
            (relVelR (P τ),
              vec2 (spatialExt r₁ r₂ Er τ (γ τ).1 + relVelTheta (P τ) *
                  spatialExt r₁ r₂ Bbar τ (γ τ).1 +
                  (P τ 1) ^ 2 * smoothInvR r₁ (γ τ).1 / MeasureTheory.lorentzFactor (P τ))
                (spatialExt r₁ r₂ Eθ τ (γ τ).1 - relVelR (P τ) *
                  spatialExt r₁ r₂ Bbar τ (γ τ).1 -
                  P τ 0 * P τ 1 * smoothInvR r₁ (γ τ).1 /
                    MeasureTheory.lorentzFactor (P τ)))).2⟫ =
          phaseBoxCutoff r₁ r₂ p_max (γ τ) *
            (P τ 0 * spatialExt r₁ r₂ Er τ (γ τ).1 +
              P τ 1 * spatialExt r₁ r₂ Eθ τ (γ τ).1) := by
        rw [Prod.smul_snd, real_inner_smul_right, inner_vec2_eq, relVelR_apply, relVelTheta_apply,
          vec2_zero_apply, vec2_one_apply, hinv]
        have hg_ne : MeasureTheory.lorentzFactor (P τ) ≠ 0 :=
          (MeasureTheory.lorentzFactor_pos (P τ)).ne'
        have hr_ne : (γ τ).1 ≠ 0 := by linarith [hr₁, hsupp.1.1]
        field_simp [hg_ne, hr_ne]; ring
      rw [hinner, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two,
        abs_of_nonneg hχ_bd.1]
      have hcs := abs_real_inner_le_norm
        (vec2 (spatialExt r₁ r₂ Er τ (γ τ).1) (spatialExt r₁ r₂ Eθ τ (γ τ).1)) (P τ)
      rw [inner_vec2_eq, vec2_zero_apply, vec2_one_apply, mul_comm (spatialExt r₁ r₂ Er τ _),
        mul_comm (spatialExt r₁ r₂ Eθ τ _)] at hcs
      have hEn : ‖vec2 (spatialExt r₁ r₂ Er τ (γ τ).1) (spatialExt r₁ r₂ Eθ τ (γ τ).1)‖ ≤
          ME_ext := by
        rw [norm_vec2]; exact hE_bd τ hτT (γ τ).1 hsupp.1
      have hprod : |P τ 0 * spatialExt r₁ r₂ Er τ (γ τ).1 +
          P τ 1 * spatialExt r₁ r₂ Eθ τ (γ τ).1| ≤ ME_ext * MP :=
        hcs.trans (mul_le_mul hEn (hle_MP τ hτ) (norm_nonneg _) hME)
      have h1 : phaseBoxCutoff r₁ r₂ p_max (γ τ) *
          |P τ 0 * spatialExt r₁ r₂ Er τ (γ τ).1 +
            P τ 1 * spatialExt r₁ r₂ Eθ τ (γ τ).1| ≤ 1 * (ME_ext * MP) :=
        mul_le_mul hχ_bd.2 hprod (abs_nonneg _) zero_le_one
      linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ ‖P s‖ ^ 2)
    (s := I) (C := 2 * ME_ext * MP) (fun τ hτ ↦ (hP_hd τ (hI_sub hτ)).mono hI_sub)
    hsq_deriv_bd (convex_uIcc t u) left_mem_uIcc hτ₀
  have hPt : P t = z.2 := congrArg Prod.snd (ODE.nonautFlow_init V ht z)
  rw [hPt, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hsq_le : MP ^ 2 ≤ ‖z.2‖ ^ 2 + 2 * ME_ext * MP * |u - t| := by
    have hdiff := (le_abs_self (‖P τ₀‖ ^ 2 - ‖z.2‖ ^ 2)).trans hmvt
    have hlen : |τ₀ - t| ≤ |u - t| := abs_sub_left_of_mem_uIcc hτ₀
    have hm := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 2 * ME_ext * MP by positivity)
    linarith
  have hMP_le : MP ≤ ‖z.2‖ + 2 * ME_ext * |t - u| := by
    rw [abs_sub_comm] at hsq_le
    by_cases hle0 : MP ≤ ‖z.2‖
    · have : 0 ≤ 2 * ME_ext * |t - u| := by positivity
      linarith
    · push Not at hle0
      have hMP_pos : 0 < MP := (norm_nonneg _).trans_lt hle0
      have hquad : MP * MP ≤ (‖z.2‖ + 2 * ME_ext * |t - u|) * MP := by
        have hlt : ‖z.2‖ ^ 2 ≤ ‖z.2‖ * MP := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hle0.le (norm_nonneg _)
        nlinarith
      exact le_of_mul_le_mul_right hquad hMP_pos
  exact (hle_MP u right_mem_uIcc).trans hMP_le

theorem smoothCharField_sub_norm_le {r₁ r₂ p_max : ℝ} (Er₁ Eθ₁ Bbar₁ Er₂ Eθ₂ Bbar₂ : ℝ → ℝ → ℝ)
    (s : ℝ) (z : ℝ × Vec2) :
    ‖smoothCharField r₁ r₂ p_max Er₁ Eθ₁ Bbar₁ s z -
        smoothCharField r₁ r₂ p_max Er₂ Eθ₂ Bbar₂ s z‖ ≤
      |spatialExt r₁ r₂ Er₁ s z.1 - spatialExt r₁ r₂ Er₂ s z.1| +
        |spatialExt r₁ r₂ Eθ₁ s z.1 - spatialExt r₁ r₂ Eθ₂ s z.1| +
        |spatialExt r₁ r₂ Bbar₁ s z.1 - spatialExt r₁ r₂ Bbar₂ s z.1| := by
  have hχ : 0 ≤ phaseBoxCutoff r₁ r₂ p_max z := by
    refine mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg _)
  have hχ1 : phaseBoxCutoff r₁ r₂ p_max z ≤ 1 := by
    calc phaseBoxCutoff r₁ r₂ p_max z ≤ (1 * 1) * 1 :=
          mul_le_mul (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) zero_le_one) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) (by positivity)
      _ = 1 := by ring
  dsimp only [smoothCharField]
  rw [← smul_sub]
  have hvec : ‖((relVelR z.2,
      vec2 (spatialExt r₁ r₂ Er₁ s z.1 + relVelTheta z.2 * spatialExt r₁ r₂ Bbar₁ s z.1 +
          (z.2 1) ^ 2 * smoothInvR r₁ z.1 / MeasureTheory.lorentzFactor z.2)
        (spatialExt r₁ r₂ Eθ₁ s z.1 - relVelR z.2 * spatialExt r₁ r₂ Bbar₁ s z.1 -
          z.2 0 * z.2 1 * smoothInvR r₁ z.1 / MeasureTheory.lorentzFactor z.2)) -
      (relVelR z.2,
        vec2 (spatialExt r₁ r₂ Er₂ s z.1 + relVelTheta z.2 * spatialExt r₁ r₂ Bbar₂ s z.1 +
            (z.2 1) ^ 2 * smoothInvR r₁ z.1 / MeasureTheory.lorentzFactor z.2)
          (spatialExt r₁ r₂ Eθ₂ s z.1 - relVelR z.2 * spatialExt r₁ r₂ Bbar₂ s z.1 -
            z.2 0 * z.2 1 * smoothInvR r₁ z.1 / MeasureTheory.lorentzFactor z.2)) :
        ℝ × Vec2)‖ ≤
      |spatialExt r₁ r₂ Er₁ s z.1 - spatialExt r₁ r₂ Er₂ s z.1| +
        |spatialExt r₁ r₂ Eθ₁ s z.1 - spatialExt r₁ r₂ Eθ₂ s z.1| +
        |spatialExt r₁ r₂ Bbar₁ s z.1 - spatialExt r₁ r₂ Bbar₂ s z.1| := by
    rw [Prod.norm_def, Prod.fst_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _),
      Prod.snd_sub]
    set dEr := spatialExt r₁ r₂ Er₁ s z.1 - spatialExt r₁ r₂ Er₂ s z.1
    set dEθ := spatialExt r₁ r₂ Eθ₁ s z.1 - spatialExt r₁ r₂ Eθ₂ s z.1
    set dB := spatialExt r₁ r₂ Bbar₁ s z.1 - spatialExt r₁ r₂ Bbar₂ s z.1
    have hdiff_eq : vec2 (spatialExt r₁ r₂ Er₁ s z.1 + relVelTheta z.2 *
            spatialExt r₁ r₂ Bbar₁ s z.1 +
            (z.2 1) ^ 2 * smoothInvR r₁ z.1 / MeasureTheory.lorentzFactor z.2)
          (spatialExt r₁ r₂ Eθ₁ s z.1 - relVelR z.2 * spatialExt r₁ r₂ Bbar₁ s z.1 -
            z.2 0 * z.2 1 * smoothInvR r₁ z.1 / MeasureTheory.lorentzFactor z.2) -
        vec2 (spatialExt r₁ r₂ Er₂ s z.1 + relVelTheta z.2 * spatialExt r₁ r₂ Bbar₂ s z.1 +
            (z.2 1) ^ 2 * smoothInvR r₁ z.1 / MeasureTheory.lorentzFactor z.2)
          (spatialExt r₁ r₂ Eθ₂ s z.1 - relVelR z.2 * spatialExt r₁ r₂ Bbar₂ s z.1 -
            z.2 0 * z.2 1 * smoothInvR r₁ z.1 / MeasureTheory.lorentzFactor z.2) =
        vec2 dEr dEθ + dB • vec2 (relVelTheta z.2) (-relVelR z.2) := by
      ext i; fin_cases i <;> simp [dEr, dEθ, dB, vec2_ofLp_zero, vec2_ofLp_one] <;> ring
    rw [hdiff_eq]
    have h1 : ‖vec2 dEr dEθ‖ ≤ |dEr| + |dEθ| := by
      have hsq : ‖vec2 dEr dEθ‖ ^ 2 ≤ (|dEr| + |dEθ|) ^ 2 := by
        rw [norm_vec2_sq]; nlinarith [sq_abs dEr, sq_abs dEθ, abs_nonneg dEr, abs_nonneg dEθ]
      nlinarith [norm_nonneg (vec2 dEr dEθ), abs_nonneg dEr, abs_nonneg dEθ]
    have h2 : ‖vec2 (relVelTheta z.2) (-relVelR z.2)‖ ≤ 1 := by
      rw [norm_vec2]
      refine Real.sqrt_le_one.mpr ?_
      rw [neg_sq, relVelTheta_apply, relVelR_apply]
      have hg_sq : MeasureTheory.lorentzFactor z.2 ^ 2 = 1 + ‖z.2‖ ^ 2 := by
        rw [MeasureTheory.lorentzFactor_def, Real.sq_sqrt (by positivity)]
      have hn_sq : ‖z.2‖ ^ 2 = (z.2 0) ^ 2 + (z.2 1) ^ 2 := norm_sq_eq_coords z.2
      have hg_pos : 0 < MeasureTheory.lorentzFactor z.2 := MeasureTheory.lorentzFactor_pos z.2
      rw [div_pow, div_pow, ← add_div, div_le_one (pow_pos hg_pos 2), hg_sq, hn_sq]
      linarith
    calc ‖vec2 dEr dEθ + dB • vec2 (relVelTheta z.2) (-relVelR z.2)‖
        ≤ ‖vec2 dEr dEθ‖ + ‖dB • vec2 (relVelTheta z.2) (-relVelR z.2)‖ := norm_add_le _ _
      _ = ‖vec2 dEr dEθ‖ + |dB| * ‖vec2 (relVelTheta z.2) (-relVelR z.2)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|dEr| + |dEθ|) + |dB| * 1 := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = |dEr| + |dEθ| + |dB| := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ]
  exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans hvec

/-! ### 3. Joint $C^1$ flow regularity and confined stability on Banach spaces -/

/-- General MVT criterion for `ContDiffOn ℝ 1` on `Icc a b ×ˢ univ` from jointly continuous
`t`-derivative and `E`-Fréchet derivative. -/
theorem contDiffOn_one_Icc_prod_univ_of_partials {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) {u : ℝ × E → F} {ut : ℝ × E → F} {L : ℝ × E → (E →L[ℝ] F)}
    (hut : ContinuousOn ut (Icc a b ×ˢ univ)) (hL : ContinuousOn L (Icc a b ×ˢ univ))
    (hdt : ∀ t ∈ Icc a b, ∀ x : E, HasDerivWithinAt (fun τ ↦ u (τ, x)) (ut (t, x)) (Icc a b) t)
    (hdx : ∀ t ∈ Icc a b, ∀ x : E, HasFDerivAt (fun y ↦ u (t, y)) (L (t, x)) x) :
    ContDiffOn ℝ 1 u (Icc a b ×ˢ univ) := by
  let Q : Set (ℝ × E) := Icc a b ×ˢ univ
  let D : ℝ × E → (ℝ × E →L[ℝ] F) := fun q ↦
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight (ut q) +
      (L q).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hD_c : ContinuousOn D Q :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) F
      (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp_continuousOn hut).add
      (hL.clm_comp (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℝ E)))
  have hfd : ∀ q₀ ∈ Q, HasFDerivWithinAt u (D q₀) Q q₀ := by
    rintro ⟨t₀, x₀⟩ hq₀
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ₁, hδ₁, hut_c⟩ := Metric.continuousWithinAt_iff.mp (hut (t₀, x₀) hq₀) (ε / 2) hε2
    obtain ⟨δ₂, hδ₂, hx_b⟩ := Metric.mem_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hdx t₀ hq₀.1 x₀)) hε2)
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Metric.ball_mem_nhds (t₀, x₀) (lt_min hδ₁ hδ₂))] with ⟨t, x⟩ hq hd
    have hd₁ : max (dist t t₀) (dist x x₀) < δ₁ :=
      Prod.dist_eq (x := (t, x)) (y := (t₀, x₀)) ▸ hd.trans_le (min_le_left _ _)
    have hx_dist : dist x x₀ < δ₂ :=
      (le_max_right (dist t t₀) (dist x x₀)).trans_lt
        (Prod.dist_eq (x := (t, x)) (y := (t₀, x₀)) ▸ hd.trans_le (min_le_right _ _))
    have hx_bound : ‖u (t₀, x) - u (t₀, x₀) - L (t₀, x₀) (x - x₀)‖ ≤ (ε / 2) * ‖x - x₀‖ :=
      hx_b hx_dist
    have ht_bound : ‖u (t, x) - u (t₀, x) - (t - t₀) • ut (t₀, x₀)‖ ≤ (ε / 2) * ‖t - t₀‖ := by
      have hJ : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc hq₀.1 hq.1
      have hdt₁ : |t - t₀| < δ₁ := Real.dist_eq t t₀ ▸ (le_max_left _ _).trans_lt hd₁
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ ↦ u (τ, x) - (τ - t₀) • ut (t₀, x₀))
        (fun τ hτ ↦ ((hdt τ (hJ hτ) x).mono hJ).sub
          (by simpa using ((hasDerivWithinAt_id τ _).sub_const t₀).smul_const (ut (t₀, x₀))))
        (fun τ hτ ↦ by
          rw [← dist_eq_norm]
          refine (@hut_c (τ, x) ⟨hJ hτ, mem_univ _⟩ ?_).le
          rw [Prod.dist_eq]
          refine max_lt ?_ ((le_max_right _ _).trans_lt hd₁)
          rw [Real.dist_eq]
          exact (abs_sub_left_of_mem_uIcc hτ).trans_lt hdt₁)
        (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
      rw [sub_right_comm] at hmvt
      simpa only [sub_self, zero_smul, sub_zero] using hmvt
    have hsplit : u (t, x) - u (t₀, x₀) - D (t₀, x₀) ((t, x) - (t₀, x₀)) =
        (u (t, x) - u (t₀, x) - (t - t₀) • ut (t₀, x₀)) +
        (u (t₀, x) - u (t₀, x₀) - L (t₀, x₀) (x - x₀)) := by
      simp [D]
      abel
    have hnorm_p : ‖(t, x) - (t₀, x₀)‖ = max ‖t - t₀‖ ‖x - x₀‖ := rfl
    rw [hsplit, hnorm_p]
    linarith [norm_add_le (u (t, x) - u (t₀, x) - (t - t₀) • ut (t₀, x₀))
      (u (t₀, x) - u (t₀, x₀) - L (t₀, x₀) (x - x₀)),
      mul_le_mul_of_nonneg_left (le_max_left ‖t - t₀‖ ‖x - x₀‖) hε2.le,
      mul_le_mul_of_nonneg_left (le_max_right ‖t - t₀‖ ‖x - x₀‖) hε2.le]
  exact contDiffOn_succ_of_fderivWithin (n := (0 : ℕ∞ω))
    (fun q hq ↦ (hfd q hq).differentiableWithinAt) (by simp)
    (contDiffOn_zero.mpr (hD_c.congr fun q hq ↦
      (hfd q hq).fderivWithin (((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) q hq)))

/-- Joint $C^1$ regularity $(t, x) \mapsto \mathrm{ODE.nonautFlow}\ V\ a\ b\ t\ x\ s$ on
$[a, b] \times E$ for any Banach space $E$ and time-dependent $C^1$ Lipschitz vector field $V$. -/
theorem contDiffOn_nonautFlow_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : ℝ → E → E} {a b K s : ℝ} (hab : a < b) (hs : s ∈ Icc a b)
    (hV_cont : ContinuousOn (uncurry V) (Icc a b ×ˢ univ))
    (hV_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 1 (V τ))
    (hV_fd_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (V p.1) p.2) (Icc a b ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖V τ x - V τ y‖ ≤ K * ‖x - y‖) :
    ContDiffOn ℝ 1 (fun q : ℝ × E ↦ ODE.nonautFlow V a b q.1 q.2 s) (Icc a b ×ˢ univ) := by
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hV_lip' : ∀ τ ∈ Icc a b, ∀ x y, ‖V τ x - V τ y‖ ≤ K' * ‖x - y‖ := fun τ hτ x y ↦
    (hV_lip τ hτ x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hV_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (V p.1) p.2) (Icc a b ×ˢ univ) := by
    intro k hk
    have hk_le : k ≤ 1 := by exact_mod_cast hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
    · have heq : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (V p.1) p.2) =
          fun p ↦ (continuousMultilinearCurryFin0 ℝ E E).symm (V p.1 p.2) := by
        funext p; ext v; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_continuousOn hV_cont
    · have heq : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 1 (V p.1) p.2) =
          fun p ↦ (continuousMultilinearCurryFin1 ℝ E E).symm (fderiv ℝ (V p.1) p.2) := by
        funext p; ext v; simp [iteratedFDeriv_one_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin1 ℝ E E).symm.continuous.comp_continuousOn hV_fd_cont
  have hflow_c1 : ∀ t ∈ Icc a b, ContDiff ℝ 1 (fun x : E ↦ ODE.nonautFlow V a b t x s) :=
    fun t ht ↦ by
      simpa using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht hs
        (by simpa using hV_smooth) hV_iter hV_lip'
  have hG_lip : ∀ t' ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x y : E,
      ‖(ODE.nonautFlow V a b t' x t - x) - (ODE.nonautFlow V a b t' y t - y)‖ ≤
        (K' * Real.exp (K' * (b - a)) * |t - t'|) * ‖x - y‖ := by
    intro t' ht' t ht x y
    have hint1 : IntervalIntegrable (fun s ↦ V s (ODE.nonautFlow V a b t' x s)) volume t' t :=
      ((hV_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht' hV_cont hV_lip' x))
        fun _ hτ ↦ ⟨hτ, mem_univ _⟩).mono (uIcc_subset_Icc ht' ht)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ V s (ODE.nonautFlow V a b t' y s)) volume t' t :=
      ((hV_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht' hV_cont hV_lip' y))
        fun _ hτ ↦ ⟨hτ, mem_univ _⟩).mono (uIcc_subset_Icc ht' ht)).intervalIntegrable
    rw [ODE.nonautFlow_eq_integral ht' hV_cont hV_lip' x ht,
      ODE.nonautFlow_eq_integral ht' hV_cont hV_lip' y ht, add_sub_cancel_left,
      add_sub_cancel_left, ← intervalIntegral.integral_sub hint1 hint2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K' * Real.exp (K' * (b - a)) * ‖x - y‖) fun τ hτ ↦ ?_).trans_eq (by ring)
    have hτ_Icc := uIcc_subset_Icc ht' ht (uIoc_subset_uIcc hτ)
    have hd := ODE.dist_nonautFlow_self_le ht' hτ_Icc hV_cont hV_lip' x y
    rw [dist_eq_norm, dist_eq_norm] at hd
    have hτ_diff : |τ - t'| ≤ b - a := abs_le.mpr ⟨by linarith [hτ_Icc.1, ht'.2],
      by linarith [hτ_Icc.2, ht'.1]⟩
    have hexp : Real.exp (K' * |τ - t'|) ≤ Real.exp (K' * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_diff hK')
    calc ‖V τ (ODE.nonautFlow V a b t' x τ) - V τ (ODE.nonautFlow V a b t' y τ)‖
        ≤ K' * ‖ODE.nonautFlow V a b t' x τ - ODE.nonautFlow V a b t' y τ‖ := hV_lip' τ hτ_Icc _ _
      _ ≤ K' * (‖x - y‖ * Real.exp (K' * |τ - t'|)) := mul_le_mul_of_nonneg_left hd hK'
      _ ≤ K' * (‖x - y‖ * Real.exp (K' * (b - a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) hK'
      _ = K' * Real.exp (K' * (b - a)) * ‖x - y‖ := by ring
  have hG_fd_id : ∀ t' ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z : E,
      ‖fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b t' y t) z - ContinuousLinearMap.id ℝ E‖ ≤
        K' * Real.exp (K' * (b - a)) * |t - t'| := by
    intro t' ht' t ht z
    let C : ℝ := K' * Real.exp (K' * (b - a)) * |t - t'|
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hG_sm : ContDiff ℝ 1 (fun y : E ↦ ODE.nonautFlow V a b t' y t) := by
      simpa using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht' ht
        (by simpa using hV_smooth) hV_iter hV_lip'
    have hdiff_sub : HasFDerivAt (fun y : E ↦ ODE.nonautFlow V a b t' y t - y)
        (fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b t' y t) z - ContinuousLinearMap.id ℝ E) z :=
      (hG_sm.differentiable one_ne_zero z).hasFDerivAt.sub (hasFDerivAt_id z)
    have hlip : LipschitzWith C.toNNReal (fun y : E ↦ ODE.nonautFlow V a b t' y t - y) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.coe_toNNReal _ hC_nn, dist_eq_norm, dist_eq_norm]
      exact hG_lip t' ht' t ht x y
    simpa only [Real.coe_toNNReal _ hC_nn, hdiff_sub.fderiv] using
      norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hlip
  have hG_cont_pair : ∀ (t₀ : ℝ) (_ht₀ : t₀ ∈ Icc a b) (x₀ : E),
      ContinuousWithinAt (fun q : ℝ × E ↦ ODE.nonautFlow V a b q.1 x₀ t₀) (Icc a b ×ˢ univ)
        (t₀, x₀) := by
    intro t₀ ht₀ x₀
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hV_cont.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
    let M₁ : ℝ := max M₀ 0 + K' * gronwallBound 0 K' (max M₀ 0) (b - a)
    have hM₁_nn : 0 ≤ M₁ := by
      have hgb : 0 ≤ gronwallBound 0 K' (max M₀ 0) (b - a) :=
        (gronwallBound_x0 0 K' (max M₀ 0)).symm.trans_le
          (gronwallBound_mono le_rfl (le_max_right _ _) hK' (sub_nonneg.mpr hab.le))
      dsimp [M₁]; positivity
    have hgr_bd : ∀ t' ∈ Icc a b, ‖ODE.nonautFlow V a b t' x₀ t₀ - x₀‖ ≤ M₁ * |t₀ - t'| := by
      intro t' ht'
      rw [ODE.nonautFlow_eq_integral ht' hV_cont hV_lip' x₀ ht₀, add_sub_cancel_left]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      have hτ_Icc := uIcc_subset_Icc ht' ht₀ (uIoc_subset_uIcc hτ)
      have hgr_τ : ‖ODE.nonautFlow V a b t' x₀ τ - x₀‖ ≤
          gronwallBound 0 K' (max M₀ 0) (b - a) := by
        have hg := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
          (f := fun u ↦ ODE.nonautFlow V a b t' x₀ u - x₀)
          (f' := fun u ↦ V u (ODE.nonautFlow V a b t' x₀ u)) (δ := 0) (K := K')
          (ε := max M₀ 0) ht'
          ((ODE.continuousOn_nonautFlow ht' hV_cont hV_lip' x₀).sub continuousOn_const)
          (fun u hu ↦ (ODE.hasDerivAt_nonautFlow ht' hV_cont hV_lip' x₀ hu).sub_const x₀)
          (by simp [ODE.nonautFlow_init V ht'])
          (fun u hu ↦ by
            rw [← sub_add_cancel (V u (ODE.nonautFlow V a b t' x₀ u)) (V u x₀)]
            exact (norm_add_le _ _).trans (add_le_add (hV_lip' u (Ioo_subset_Icc_self hu) _ _)
              ((hM₀ u (Ioo_subset_Icc_self hu)).trans (le_max_left _ _)))) τ hτ_Icc
        have hlen : |τ - t'| ≤ b - a := abs_le.mpr ⟨by linarith [hτ_Icc.1, ht'.2],
          by linarith [hτ_Icc.2, ht'.1]⟩
        exact hg.trans (gronwallBound_mono le_rfl (le_max_right _ _) hK' hlen)
      rw [← sub_add_cancel (V τ (ODE.nonautFlow V a b t' x₀ τ)) (V τ x₀)]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖V τ (ODE.nonautFlow V a b t' x₀ τ) - V τ x₀‖ ≤
          K' * gronwallBound 0 K' (max M₀ 0) (b - a) :=
        (hV_lip' τ hτ_Icc _ _).trans (mul_le_mul_of_nonneg_left hgr_τ hK')
      have h2 : ‖V τ x₀‖ ≤ max M₀ 0 := by
        have hm := hM₀ τ hτ_Icc
        dsimp only [Function.comp_apply, Function.uncurry, id_eq] at hm
        exact hm.trans (le_max_left _ _)
      dsimp only [M₁]; linarith
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (M₁ + 1), by positivity, fun q hq hd ↦ ?_⟩
    rw [ODE.nonautFlow_init V ht₀ x₀, dist_eq_norm]
    have hd_t : |t₀ - q.1| < ε / (M₁ + 1) := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (le_max_left (dist q.1 t₀) (dist q.2 x₀)).trans_lt
        (Prod.dist_eq (x := q) (y := (t₀, x₀)) ▸ hd)
    calc ‖ODE.nonautFlow V a b q.1 x₀ t₀ - x₀‖ ≤ M₁ * |t₀ - q.1| := hgr_bd q.1 hq.1
      _ ≤ M₁ * (ε / (M₁ + 1)) := mul_le_mul_of_nonneg_left hd_t.le hM₁_nn
      _ < (M₁ + 1) * (ε / (M₁ + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by field_simp
  have hL_cont : ContinuousOn
      (fun q : ℝ × E ↦ fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b q.1 y s) q.2)
      (Icc a b ×ˢ univ) := by
    intro ⟨t₀, x₀⟩ hq₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let Φ₀ : E → E := fun y ↦ ODE.nonautFlow V a b t₀ y s
    have hΦ₀_c1 : ContDiff ℝ 1 Φ₀ := hflow_c1 t₀ hq₀.1
    have hA_c : ContinuousAt (fderiv ℝ Φ₀) x₀ :=
      (hΦ₀_c1.continuous_fderiv one_ne_zero).continuousAt
    obtain ⟨δ_A, hδ_A, hA_near⟩ := Metric.continuousAt_iff.mp hA_c (ε / 2) (half_pos hε)
    have hG_c : ContinuousWithinAt (fun q : ℝ × E ↦ ODE.nonautFlow V a b q.1 q.2 t₀)
        (Icc a b ×ˢ univ) (t₀, x₀) := by
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousWithinAt_iff.mp (hG_cont_pair t₀ hq₀.1 x₀)
        (η / 2) (half_pos hη)
      let E₀ : ℝ := Real.exp (K' * (b - a))
      have hE₀_pos : 0 < E₀ := Real.exp_pos _
      refine ⟨min δ₁ (η / (2 * E₀)), lt_min hδ₁ (by positivity), fun q hq hd ↦ ?_⟩
      have h1 := hδ₁_bd hq (hd.trans_le (min_le_left _ _))
      have h2 := ODE.dist_nonautFlow_self_le hq.1 hq₀.1 hV_cont hV_lip' q.2 x₀
      have hlen : |t₀ - q.1| ≤ b - a := abs_le.mpr ⟨by linarith [hq₀.1.1, hq.1.2],
        by linarith [hq₀.1.2, hq.1.1]⟩
      have hexp : Real.exp (K' * |t₀ - q.1|) ≤ E₀ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hlen hK')
      have hdx : dist q.2 x₀ < η / (2 * E₀) :=
        (le_max_right (dist q.1 t₀) (dist q.2 x₀)).trans_lt
          (Prod.dist_eq (x := q) (y := (t₀, x₀)) ▸ hd.trans_le (min_le_right _ _))
      have h2' : dist (ODE.nonautFlow V a b q.1 q.2 t₀) (ODE.nonautFlow V a b q.1 x₀ t₀) <
          η / 2 := by
        calc dist (ODE.nonautFlow V a b q.1 q.2 t₀) (ODE.nonautFlow V a b q.1 x₀ t₀)
            ≤ dist q.2 x₀ * Real.exp (K' * |t₀ - q.1|) := h2
          _ ≤ dist q.2 x₀ * E₀ := mul_le_mul_of_nonneg_left hexp dist_nonneg
          _ < (η / (2 * E₀)) * E₀ := mul_lt_mul_of_pos_right hdx hE₀_pos
          _ = η / 2 := by field_simp [hE₀_pos.ne']
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    obtain ⟨δ_G, hδ_G, hG_near⟩ := Metric.continuousWithinAt_iff.mp hG_c δ_A hδ_A
    let E₀ : ℝ := Real.exp (K' * (b - a))
    let C_t : ℝ := E₀ * (K' * E₀) + 1
    have hC_t_pos : 0 < C_t := by dsimp [C_t, E₀]; positivity
    refine ⟨min δ_G (ε / (2 * C_t)), lt_min hδ_G (by positivity), fun q hq hd ↦ ?_⟩
    have hcomp_eq : (fun y : E ↦ ODE.nonautFlow V a b q.1 y s) =
        fun y : E ↦ Φ₀ (ODE.nonautFlow V a b q.1 y t₀) := funext fun y ↦
      (ODE.nonautFlow_comp hq.1 hq₀.1 hs hV_cont hV_lip' y).symm
    have hG_sm : ContDiff ℝ 1 (fun y : E ↦ ODE.nonautFlow V a b q.1 y t₀) := by
      simpa using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) hq.1 hq₀.1
        (by simpa using hV_smooth) hV_iter hV_lip'
    have hfd_comp : fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b q.1 y s) q.2 =
        (fderiv ℝ Φ₀ (ODE.nonautFlow V a b q.1 q.2 t₀)).comp
          (fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b q.1 y t₀) q.2) := by
      rw [hcomp_eq]
      exact ((hΦ₀_c1.differentiable one_ne_zero _).hasFDerivAt.comp q.2
        (hG_sm.differentiable one_ne_zero _).hasFDerivAt).fderiv
    have hA_bd : ‖fderiv ℝ Φ₀ (ODE.nonautFlow V a b q.1 q.2 t₀)‖ ≤ E₀ := by
      have hs0 : |s - t₀| ≤ b - a := abs_le.mpr ⟨by linarith [hs.1, hq₀.1.2],
        by linarith [hs.2, hq₀.1.1]⟩
      exact (ODE.norm_fderiv_nonautFlow_le hq₀.1 hs hV_cont hV_lip' _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs0 hK'))
    have hB_bd := hG_fd_id q.1 hq.1 t₀ hq₀.1 q.2
    have hd_G : dist (ODE.nonautFlow V a b q.1 q.2 t₀) x₀ < δ_A := by
      simpa only [ODE.nonautFlow_init V hq₀.1 x₀] using hG_near hq (hd.trans_le (min_le_left _ _))
    have hd_A : ‖fderiv ℝ Φ₀ (ODE.nonautFlow V a b q.1 q.2 t₀) - fderiv ℝ Φ₀ x₀‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hA_near hd_G
    have hd_t : |t₀ - q.1| < ε / (2 * C_t) := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (le_max_left (dist q.1 t₀) (dist q.2 x₀)).trans_lt
        (Prod.dist_eq (x := q) (y := (t₀, x₀)) ▸ hd.trans_le (min_le_right _ _))
    have hcomp_diff : fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b q.1 y s) q.2 - fderiv ℝ Φ₀ x₀ =
        (fderiv ℝ Φ₀ (ODE.nonautFlow V a b q.1 q.2 t₀)).comp
          (fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b q.1 y t₀) q.2 - ContinuousLinearMap.id ℝ E) +
        (fderiv ℝ Φ₀ (ODE.nonautFlow V a b q.1 q.2 t₀) - fderiv ℝ Φ₀ x₀) := by
      ext v; simp [hfd_comp]
    have hnorm1 : ‖(fderiv ℝ Φ₀ (ODE.nonautFlow V a b q.1 q.2 t₀)).comp
        (fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b q.1 y t₀) q.2 -
          ContinuousLinearMap.id ℝ E)‖ < ε / 2 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
      have h1 : ‖fderiv ℝ Φ₀ (ODE.nonautFlow V a b q.1 q.2 t₀)‖ *
          ‖fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b q.1 y t₀) q.2 -
            ContinuousLinearMap.id ℝ E‖ ≤ E₀ * (K' * E₀ * |t₀ - q.1|) :=
        mul_le_mul hA_bd hB_bd (norm_nonneg _) (Real.exp_pos _).le
      have h2 : E₀ * (K' * E₀ * |t₀ - q.1|) < C_t * (ε / (2 * C_t)) := by
        have hlt : E₀ * (K' * E₀) < C_t := by dsimp [C_t]; linarith
        rcases eq_or_lt_of_le (abs_nonneg (t₀ - q.1)) with h0 | hpos
        · rw [← h0, mul_zero, mul_zero]; positivity
        · nlinarith [hd_t]
      have h3 : C_t * (ε / (2 * C_t)) = ε / 2 := by field_simp [hC_t_pos.ne']
      linarith
    rw [dist_eq_norm, hcomp_diff]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hut_c : ContinuousOn (fun q : ℝ × E ↦
      fderiv ℝ (fun y : E ↦ ODE.nonautFlow V a b q.1 y s) q.2 (-V q.1 q.2)) (Icc a b ×ˢ univ) :=
    ContinuousOn.clm_apply hL_cont hV_cont.neg
  exact contDiffOn_one_Icc_prod_univ_of_partials hab hut_c hL_cont
    (fun t ht x ↦ ODE.hasDerivWithinAt_nonautFlow_initTime ht hs hV_cont hV_lip'
      ((hflow_c1 t ht).differentiable one_ne_zero x))
    (fun t ht x ↦ ((hflow_c1 t ht).differentiable one_ne_zero x).hasFDerivAt)

/-- Grönwall stability along a confined reference trajectory using only the difference
$\|V_1(\tau, \gamma_1(\tau)) - V_2(\tau, \gamma_1(\tau))\|$ evaluated along $\gamma_1$,
avoiding external spatial derivative differences. -/
theorem dist_nonautFlow_along_confined_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V₁ V₂ : ℝ → E → E} {a b K₁ K₂ ε t u : ℝ}
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a b)
    (hV₁_c : ContinuousOn (uncurry V₁) (Icc a b ×ˢ univ))
    (hV₁_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖V₁ τ x - V₁ τ y‖ ≤ K₁ * ‖x - y‖)
    (hV₂_c : ContinuousOn (uncurry V₂) (Icc a b ×ˢ univ))
    (hV₂_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖V₂ τ x - V₂ τ y‖ ≤ K₂ * ‖x - y‖)
    (z : E)
    (hdiff : ∀ τ ∈ uIcc t u, ‖V₁ τ (ODE.nonautFlow V₁ a b t z τ) -
      V₂ τ (ODE.nonautFlow V₁ a b t z τ)‖ ≤ ε) :
    ‖ODE.nonautFlow V₁ a b t z u - ODE.nonautFlow V₂ a b t z u‖ ≤
      gronwallBound 0 K₂ ε |u - t| := by
  let a' := min t u
  let b' := max t u
  have hsub : Icc a' b' ⊆ Icc a b := uIcc_subset_Icc ht hu
  have ht_ab : t ∈ Icc a' b' := ⟨min_le_left _ _, le_max_left _ _⟩
  have hu_ab : u ∈ Icc a' b' := ⟨min_le_right _ _, le_max_right _ _⟩
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ ODE.nonautFlow V₁ a b t z τ - ODE.nonautFlow V₂ a b t z τ)
    (f' := fun τ ↦ V₁ τ (ODE.nonautFlow V₁ a b t z τ) - V₂ τ (ODE.nonautFlow V₂ a b t z τ))
    (δ := 0) (K := K₂) (ε := ε) ht_ab
    ((ODE.continuousOn_nonautFlow ht hV₁_c hV₁_lip z).sub
      (ODE.continuousOn_nonautFlow ht hV₂_c hV₂_lip z) |>.mono hsub)
    (fun τ hτ ↦
      (((ODE.hasDerivWithinAt_nonautFlow ht hV₁_c hV₁_lip z (hsub (Ioo_subset_Icc_self hτ))).sub
        (ODE.hasDerivWithinAt_nonautFlow ht hV₂_c hV₂_lip z (hsub (Ioo_subset_Icc_self hτ)))).mono
        hsub).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (by simp [ODE.nonautFlow_init V₁ ht, ODE.nonautFlow_init V₂ ht])
    (fun τ hτ ↦ by
      have hτ_u : τ ∈ uIcc t u := Ioo_subset_Icc_self hτ
      have hτ_ab := hsub (Ioo_subset_Icc_self hτ)
      rw [← sub_add_sub_cancel _ (V₂ τ (ODE.nonautFlow V₁ a b t z τ))]
      exact (norm_add_le _ _).trans (add_le_add (hdiff τ hτ_u) (hV₂_lip τ hτ_ab _ _)) |>.trans_eq
        (add_comm _ _))
    u hu_ab
  exact hgr

end Papers.arxiv_2111_04583
