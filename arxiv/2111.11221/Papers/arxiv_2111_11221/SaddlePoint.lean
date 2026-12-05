module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.PhaseFunction
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Topology.Order.IntermediateValue

/-!
# Temme's Change of Variables and Saddle-Point Derivatives

This module formalizes Temme's branch-preserving bijection $z \leftrightarrow t$ between
$\phi(z) - \phi(z_0)$ and $\chi(t) - \chi(t_0)$ on $(0, \infty)$ under the sign condition
$\mathrm{sign}(z - z_0) = \mathrm{sign}(t - t_0)$, the parameter $\tau = t(\theta)$, the off-saddle
and saddle-point derivatives of $t \mapsto z(t)$, and Remark 3.6 relating the incomplete-beta mean
approximation $x = p / (p + q)$ to the saddle point $t_0$ from Section 3.1 of Swaine L. Chen and
Nico M. Temme (`arXiv:2111.11221v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_11221.existsUnique_temmeZOfT` / `existsUnique_temmeTOfZ` /
  `temmeZOfT` / `temmeTOfZ` / `tauParam`: Temme's branch-preserving bijection solving
  $\phi(z) - \phi(z_0) = \chi(t) - \chi(t_0)$ with
  $\mathrm{sign}(z - z_0) = \mathrm{sign}(t - t_0)$, and $\tau = t(\theta)$.
* `Papers.arxiv_2111_11221.hasDerivAt_temmeZOfT_of_ne` /
  `hasDerivAt_temmeZOfT_saddlePointT0`: off-saddle and saddle-point derivatives of $z(t)$.
* `Papers.arxiv_2111_11221.betaMeanTau` / `betaMeanTau_approx_saddlePointT0`: Remark 3.6
  mean-ratio coordinate $\tau_{\mathrm{mean}} = m / (n - m + 1)$ solving
  $\tau / (1 + \tau) = p / (p + q) = m / (n + 1)$ and its $O(1 / (n - m))$ proximity to
  $t_0 = m / (n - m)$.

## Source correspondence

* `SumAsy02-Rev.tex`, ``, ``,
  `` (item 3), ``, ``, ``
  (`arXiv:2111.11221v1`).

## Formalization Notes

* In `` (`SumAsy02-Rev.tex`, line 372), substituting $x = p / (p + q)$ with
  $p = m$ and $q = n - m + 1$ into $x = \tau / (1 + \tau)$ gives $\tau = m / (n - m + 1)$ and
  compares it with $t_0 = m / (n - m)$, whereas the prose prints `+ m` instead of `- m`
  ($\tau = m / (n + m + 1)$ and $t_0 = m / (n + m)$); see
  `not_betaMeanTau_or_chi_deriv_zero_unrepaired` and `betaMeanTau_approx_saddlePointT0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Filter Topology

/-! ### Branch-preserving Temme bijection (`z(t)`, `t(z)`, and `τ`) -/

private lemma sign_sub_eq_sign_sub_iff {a a₀ b b₀ : ℝ} :
    Real.sign (a - a₀) = Real.sign (b - b₀) ↔
      (a < a₀ ∧ b < b₀) ∨ (a = a₀ ∧ b = b₀) ∨ (a₀ < a ∧ b₀ < b) := by
  rcases lt_trichotomy a a₀ with ha | rfl | ha <;>
    rcases lt_trichotomy b b₀ with hb | rfl | hb
  · simp [ha, hb, not_lt.mpr ha.le, not_lt.mpr hb.le, ha.ne, hb.ne,
      Real.sign_of_neg (sub_neg.mpr ha), Real.sign_of_neg (sub_neg.mpr hb)]
  · simp [ha, ha.ne, Real.sign_of_neg (sub_neg.mpr ha), Real.sign_zero]
  · rw [Real.sign_of_neg (sub_neg.mpr ha), Real.sign_of_pos (sub_pos.mpr hb)]
    exact iff_of_false (by norm_num) fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · simp [hb, hb.ne, Real.sign_zero, Real.sign_of_neg (sub_neg.mpr hb)]
  · simp [Real.sign_zero]
  · simp [hb, hb.ne', Real.sign_zero, Real.sign_of_pos (sub_pos.mpr hb)]
  · rw [Real.sign_of_pos (sub_pos.mpr ha), Real.sign_of_neg (sub_neg.mpr hb)]
    exact iff_of_false (by norm_num) fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  · simp [ha, ha.ne', Real.sign_of_pos (sub_pos.mpr ha), Real.sign_zero]
  · simp [ha, hb, not_lt.mpr ha.le, not_lt.mpr hb.le, ha.ne', hb.ne',
      Real.sign_of_pos (sub_pos.mpr ha), Real.sign_of_pos (sub_pos.mpr hb)]

private lemma existsUnique_valley_branch {F : ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hcont : ContinuousOn F (Set.Ioi 0))
    (hanti : StrictAntiOn F (Set.Ioc 0 x₀)) (hmono : StrictMonoOn F (Set.Ici x₀))
    (h0 : Tendsto F (𝓝[>] 0) atTop) (htop : Tendsto F atTop atTop)
    {G : ℝ → ℝ} {y₀ : ℝ}
    (hg_anti : StrictAntiOn G (Set.Ioc 0 y₀)) (hg_mono : StrictMonoOn G (Set.Ici y₀))
    {y : ℝ} (hy : 0 < y) :
    ∃! x : ℝ, 0 < x ∧ F x - F x₀ = G y - G y₀ ∧ Real.sign (x - x₀) = Real.sign (y - y₀) := by
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · have hv : F x₀ < F x₀ + (G y - G y₀) := by
      linarith [hg_anti ⟨hy, hlt.le⟩ ⟨hy.trans hlt, le_rfl⟩ hlt]
    obtain ⟨a, ha_gt, ha_mem⟩ :=
      ((h0.eventually (eventually_gt_atTop (F x₀ + (G y - G y₀)))).and (Ioo_mem_nhdsGT hx₀)).exists
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' ha_mem.2.le
      (hcont.mono fun _ hx ↦ ha_mem.1.trans_le hx.1) ⟨hv.le, ha_gt.le⟩
    have hx_pos : 0 < x := ha_mem.1.trans_le hx_mem.1
    have hx_lt : x < x₀ := lt_of_le_of_ne hx_mem.2 fun h ↦ by subst h; linarith
    refine ⟨x, ⟨hx_pos, by linarith, sign_sub_eq_sign_sub_iff.mpr (Or.inl ⟨hx_lt, hlt⟩)⟩,
      fun x' hx' ↦ ?_⟩
    rcases sign_sub_eq_sign_sub_iff.mp hx'.2.2 with ⟨hx'_lt, -⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact hanti.injOn ⟨hx'.1, hx'_lt.le⟩ ⟨hx_pos, hx_lt.le⟩ (by linarith [hx'.2.1])
    · exact absurd h hlt.ne
    · exact absurd h (not_lt.mpr hlt.le)
  · refine ⟨x₀, ⟨hx₀, by ring, by simp⟩, fun x' hx' ↦ ?_⟩
    rcases sign_sub_eq_sign_sub_iff.mp hx'.2.2 with ⟨_, h⟩ | ⟨h, -⟩ | ⟨_, h⟩ <;> linarith
  · have hv : F x₀ < F x₀ + (G y - G y₀) := by
      linarith [hg_mono (le_rfl : y₀ ∈ Set.Ici y₀) hgt.le hgt]
    obtain ⟨b, hb_gt, hb_lt⟩ := ((htop.eventually (eventually_gt_atTop
      (F x₀ + (G y - G y₀)))).and (eventually_gt_atTop x₀)).exists
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hb_lt.le
      (hcont.mono fun _ hx ↦ hx₀.trans_le hx.1) ⟨hv.le, hb_gt.le⟩
    have hx_gt : x₀ < x := lt_of_le_of_ne hx_mem.1 fun h ↦ by subst h; linarith
    refine ⟨x, ⟨hx₀.trans hx_gt, by linarith,
      sign_sub_eq_sign_sub_iff.mpr (Or.inr (Or.inr ⟨hx_gt, hgt⟩))⟩, fun x' hx' ↦ ?_⟩
    rcases sign_sub_eq_sign_sub_iff.mp hx'.2.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hx'_gt, -⟩
    · exact absurd h (not_lt.mpr hgt.le)
    · exact absurd h hgt.ne'
    · exact hmono.injOn hx'_gt.le hx_gt.le (by linarith [hx'.2.1])

/-- Existence and uniqueness of `z > 0` solving `φ(z) - φ(z_0) = χ(t) - χ(t_0)` with
`sign (z - z_0) = sign (t - t_0)` for `1 ≤ m < n` and `t > 0`. -/
theorem existsUnique_temmeZOfT {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    ∃! z : ℝ, 0 < z ∧
      phi n m z - phi n m (saddlePointZ0 n m) = chi n m t - chi n m (saddlePointT0 n m) ∧
      Real.sign (z - saddlePointZ0 n m) = Real.sign (t - saddlePointT0 n m) :=
  existsUnique_valley_branch (saddlePointZ0_pos hm hmn) (continuousOn_phi n m)
    (strictAntiOn_phi_Ioc hm hmn) (strictMonoOn_phi_Ici hm hmn)
    (tendsto_phi_nhdsGT_zero_atTop hm) (tendsto_phi_atTop hmn)
    (strictAntiOn_chi_Ioc hmn) (strictMonoOn_chi_Ici hm hmn) ht

/-- Existence and uniqueness of `t > 0` solving `φ(z) - φ(z_0) = χ(t) - χ(t_0)` with
`sign (z - z_0) = sign (t - t_0)` for `1 ≤ m < n` and `z > 0`. -/
theorem existsUnique_temmeTOfZ {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {z : ℝ} (hz : 0 < z) :
    ∃! t : ℝ, 0 < t ∧
      phi n m z - phi n m (saddlePointZ0 n m) = chi n m t - chi n m (saddlePointT0 n m) ∧
      Real.sign (z - saddlePointZ0 n m) = Real.sign (t - saddlePointT0 n m) := by
  simpa only [eq_comm (a := chi n m _ - chi n m (saddlePointT0 n m)),
    eq_comm (a := Real.sign (_ - saddlePointT0 n m))] using
    existsUnique_valley_branch (saddlePointT0_pos hm hmn) (continuousOn_chi n m)
      (strictAntiOn_chi_Ioc hmn) (strictMonoOn_chi_Ici hm hmn)
      (tendsto_chi_nhdsGT_zero_atTop hm) (tendsto_chi_atTop hmn)
      (strictAntiOn_phi_Ioc hm hmn) (strictMonoOn_phi_Ici hm hmn) hz

/-- Forward Temme map `z(t) > 0` solving `φ(z) - φ(z_0) = χ(t) - χ(t_0)` with
`sign (z - z_0) = sign (t - t_0)` for `1 ≤ m < n` and `t > 0`, totalized by `0` outside. -/
def temmeZOfT (n m : ℕ) (t : ℝ) : ℝ :=
  if h : 1 ≤ m ∧ m < n ∧ 0 < t then
    Classical.choose (existsUnique_temmeZOfT h.1 h.2.1 h.2.2).exists
  else 0

theorem temmeZOfT_def (n m : ℕ) (t : ℝ) :
    temmeZOfT n m t =
      if h : 1 ≤ m ∧ m < n ∧ 0 < t then
        Classical.choose (existsUnique_temmeZOfT h.1 h.2.1 h.2.2).exists
      else 0 := by rfl

@[simp]
theorem temmeZOfT_zero (n m : ℕ) : temmeZOfT n m 0 = 0 := by
  rw [temmeZOfT_def]
  exact dite_eq_right fun h ↦ absurd h.2.2 (lt_irrefl 0)

/-- Inverse Temme map `t(z) > 0` solving `φ(z) - φ(z_0) = χ(t) - χ(t_0)` with
`sign (z - z_0) = sign (t - t_0)` for `1 ≤ m < n` and `z > 0`, totalized by `0` outside. -/
def temmeTOfZ (n m : ℕ) (z : ℝ) : ℝ :=
  if h : 1 ≤ m ∧ m < n ∧ 0 < z then
    Classical.choose (existsUnique_temmeTOfZ h.1 h.2.1 h.2.2).exists
  else 0

theorem temmeTOfZ_def (n m : ℕ) (z : ℝ) :
    temmeTOfZ n m z =
      if h : 1 ≤ m ∧ m < n ∧ 0 < z then
        Classical.choose (existsUnique_temmeTOfZ h.1 h.2.1 h.2.2).exists
      else 0 := by rfl

/-- The special parameter `τ = t(θ)` corresponding to `z = θ` under Temme's change of variables. -/
def tauParam (n m : ℕ) (θ : ℝ) : ℝ := temmeTOfZ n m θ

theorem tauParam_def (n m : ℕ) (θ : ℝ) : tauParam n m θ = temmeTOfZ n m θ := by rfl

private lemma temmeZOfT_spec_aux {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    0 < temmeZOfT n m t ∧
      phi n m (temmeZOfT n m t) - phi n m (saddlePointZ0 n m) =
        chi n m t - chi n m (saddlePointT0 n m) ∧
      Real.sign (temmeZOfT n m t - saddlePointZ0 n m) = Real.sign (t - saddlePointT0 n m) := by
  rw [temmeZOfT, dite_eq_left ⟨hm, hmn, ht⟩]
  exact Classical.choose_spec (existsUnique_temmeZOfT hm hmn ht).exists

/-- Positivity and defining equations `φ(θ) - φ(z_0) = χ(τ) - χ(t_0)` and
`sign (θ - z_0) = sign (τ - t_0)` for `τ = tauParam n m θ` when `1 ≤ m < n` and `θ > 0`. -/
theorem tauParam_spec {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ) :
    0 < tauParam n m θ ∧
      phi n m θ - phi n m (saddlePointZ0 n m) =
        chi n m (tauParam n m θ) - chi n m (saddlePointT0 n m) ∧
      Real.sign (θ - saddlePointZ0 n m) = Real.sign (tauParam n m θ - saddlePointT0 n m) := by
  rw [tauParam_def, temmeTOfZ, dite_eq_left ⟨hm, hmn, hθ⟩]
  exact Classical.choose_spec (existsUnique_temmeTOfZ hm hmn hθ).exists

/-- Strict positivity `0 < z(t)` for `1 ≤ m < n` and `t > 0`. -/
theorem temmeZOfT_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    0 < temmeZOfT n m t := (temmeZOfT_spec_aux hm hmn ht).1

/-- Defining phase identity `φ(z(t)) - φ(z_0) = χ(t) - χ(t_0)` for `1 ≤ m < n` and `t > 0`. -/
theorem phi_temmeZOfT_sub_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    phi n m (temmeZOfT n m t) - phi n m (saddlePointZ0 n m) =
      chi n m t - chi n m (saddlePointT0 n m) := (temmeZOfT_spec_aux hm hmn ht).2.1

/-- Branch-matching condition `sign (z(t) - z_0) = sign (t - t_0)` for `1 ≤ m < n` and `t > 0`. -/
theorem sign_temmeZOfT_sub_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    Real.sign (temmeZOfT n m t - saddlePointZ0 n m) = Real.sign (t - saddlePointT0 n m) :=
  (temmeZOfT_spec_aux hm hmn ht).2.2

/-- Strict positivity `0 < t(z)` for `1 ≤ m < n` and `z > 0`. -/
theorem temmeTOfZ_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {z : ℝ} (hz : 0 < z) :
    0 < temmeTOfZ n m z := (tauParam_spec hm hmn hz).1

/-- Defining phase identity `φ(z) - φ(z_0) = χ(t(z)) - χ(t_0)` for `1 ≤ m < n` and `z > 0`. -/
theorem phi_sub_eq_chi_temmeTOfZ_sub {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {z : ℝ} (hz : 0 < z) :
    phi n m z - phi n m (saddlePointZ0 n m) =
      chi n m (temmeTOfZ n m z) - chi n m (saddlePointT0 n m) := (tauParam_spec hm hmn hz).2.1

/-- Branch-matching condition `sign (z - z_0) = sign (t(z) - t_0)` for `1 ≤ m < n` and `z > 0`. -/
theorem sign_sub_eq_sign_temmeTOfZ_sub {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {z : ℝ} (hz : 0 < z) :
    Real.sign (z - saddlePointZ0 n m) = Real.sign (temmeTOfZ n m z - saddlePointT0 n m) :=
  (tauParam_spec hm hmn hz).2.2

@[simp]
theorem temmeZOfT_temmeTOfZ {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {z : ℝ} (hz : 0 < z) :
    temmeZOfT n m (temmeTOfZ n m z) = z :=
  let ht := tauParam_spec hm hmn hz
  (existsUnique_temmeZOfT hm hmn ht.1).unique (temmeZOfT_spec_aux hm hmn ht.1) ⟨hz, ht.2.1, ht.2.2⟩

@[simp]
theorem temmeTOfZ_temmeZOfT {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    temmeTOfZ n m (temmeZOfT n m t) = t :=
  let hz := temmeZOfT_spec_aux hm hmn ht
  (existsUnique_temmeTOfZ hm hmn hz.1).unique (tauParam_spec hm hmn hz.1) ⟨ht, hz.2.1, hz.2.2⟩

@[simp]
theorem temmeZOfT_saddlePointT0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    temmeZOfT n m (saddlePointT0 n m) = saddlePointZ0 n m :=
  let ht₀ := saddlePointT0_pos hm hmn
  (existsUnique_temmeZOfT hm hmn ht₀).unique (temmeZOfT_spec_aux hm hmn ht₀)
    ⟨saddlePointZ0_pos hm hmn, by ring, by simp⟩

@[simp]
theorem temmeTOfZ_saddlePointZ0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    temmeTOfZ n m (saddlePointZ0 n m) = saddlePointT0 n m := by
  simpa using (congrArg (temmeTOfZ n m) (temmeZOfT_saddlePointT0 hm hmn).symm).trans
    (temmeTOfZ_temmeZOfT hm hmn (saddlePointT0_pos hm hmn))

@[simp]
theorem tauParam_saddlePointZ0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    tauParam n m (saddlePointZ0 n m) = saddlePointT0 n m :=
  temmeTOfZ_saddlePointZ0 hm hmn

private lemma temmeZOfT_lt_gt_iff {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    (temmeZOfT n m t < saddlePointZ0 n m ↔ t < saddlePointT0 n m) ∧
      (saddlePointZ0 n m < temmeZOfT n m t ↔ saddlePointT0 n m < t) := by
  rcases sign_sub_eq_sign_sub_iff.mp (sign_temmeZOfT_sub_eq hm hmn ht) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩

/-- Strict monotonicity of `t ↦ z(t)` on `(0, ∞)` for `1 ≤ m < n`. -/
theorem strictMonoOn_temmeZOfT {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    StrictMonoOn (temmeZOfT n m) (Set.Ioi 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
  rw [Set.mem_Ioi] at ht₁ ht₂
  have heq₁ := phi_temmeZOfT_sub_eq hm hmn ht₁; have heq₂ := phi_temmeZOfT_sub_eq hm hmn ht₂
  rcases le_or_gt t₂ (saddlePointT0 n m) with ht₂_le | ht₂_gt
  · have ht₁_lt : t₁ < saddlePointT0 n m := hlt.trans_le ht₂_le
    have hz₁_lt := (temmeZOfT_lt_gt_iff hm hmn ht₁).1.mpr ht₁_lt
    have hz₂_le := not_lt.mp (mt (temmeZOfT_lt_gt_iff hm hmn ht₂).2.mp (not_lt.mpr ht₂_le))
    have hchi := strictAntiOn_chi_Ioc hmn ⟨ht₁, ht₁_lt.le⟩ ⟨ht₂, ht₂_le⟩ hlt
    by_contra hge
    linarith [(strictAntiOn_phi_Ioc hm hmn).antitoneOn
      ⟨temmeZOfT_pos hm hmn ht₂, hz₂_le⟩ ⟨temmeZOfT_pos hm hmn ht₁, hz₁_lt.le⟩ (not_lt.mp hge)]
  · rcases lt_or_ge t₁ (saddlePointT0 n m) with ht₁_lt | ht₁_ge
    · exact ((temmeZOfT_lt_gt_iff hm hmn ht₁).1.mpr ht₁_lt).trans
        ((temmeZOfT_lt_gt_iff hm hmn ht₂).2.mpr ht₂_gt)
    · have hz₁_ge := not_lt.mp (mt (temmeZOfT_lt_gt_iff hm hmn ht₁).1.mp (not_lt.mpr ht₁_ge))
      have hz₂_gt := (temmeZOfT_lt_gt_iff hm hmn ht₂).2.mpr ht₂_gt
      have hchi := strictMonoOn_chi_Ici hm hmn ht₁_ge ht₂_gt.le hlt
      by_contra hge
      linarith [(strictMonoOn_phi_Ici hm hmn).monotoneOn hz₂_gt.le hz₁_ge (not_lt.mp hge)]

/-- Strict monotonicity of `z ↦ t(z)` on `(0, ∞)` for `1 ≤ m < n`. -/
theorem strictMonoOn_temmeTOfZ {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    StrictMonoOn (temmeTOfZ n m) (Set.Ioi 0) := fun z₁ hz₁ z₂ hz₂ hlt ↦ by
  by_contra hge
  have hmono := (strictMonoOn_temmeZOfT hm hmn).monotoneOn
    (temmeTOfZ_pos hm hmn hz₂) (temmeTOfZ_pos hm hmn hz₁) (not_lt.mp hge)
  rw [temmeZOfT_temmeTOfZ hm hmn hz₂, temmeZOfT_temmeTOfZ hm hmn hz₁] at hmono
  exact not_le_of_gt hlt hmono

private lemma continuousAt_of_strictMonoOn_rightInv {g h : ℝ → ℝ}
    (hg_pos : ∀ {t}, 0 < t → 0 < g t) (hh_pos : ∀ {z}, 0 < z → 0 < h z)
    (hgh : ∀ {z}, 0 < z → g (h z) = z) (hmono : StrictMonoOn g (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : ContinuousAt g t := by
  rw [Metric.continuousAt_iff]; intro ε hε
  set δ := min (ε / 2) (g t / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (hg_pos ht))
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hy₁ : 0 < g t - δ := by linarith [min_le_right (ε / 2) (g t / 2)]
  have hy₂ : 0 < g t + δ := by linarith
  set a := h (g t - δ); set b := h (g t + δ)
  have ha : 0 < a := hh_pos hy₁; have hb : 0 < b := hh_pos hy₂
  have hga : g a = g t - δ := hgh hy₁; have hgb : g b = g t + δ := hgh hy₂
  have hat : a < t := by by_contra hle; linarith [hmono.monotoneOn ht ha (not_lt.mp hle)]
  have htb : t < b := by by_contra hle; linarith [hmono.monotoneOn hb ht (not_lt.mp hle)]
  refine ⟨min (t - a) (b - t), lt_min (sub_pos.mpr hat) (sub_pos.mpr htb), fun {s} hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have has : a < s := by linarith [(abs_lt.mp hs).1, min_le_left (t - a) (b - t)]
  have hsb : s < b := by linarith [(abs_lt.mp hs).2, min_le_right (t - a) (b - t)]
  rw [abs_lt]
  exact ⟨by linarith [hmono ha (ha.trans has) has], by linarith [hmono (ha.trans has) hb hsb]⟩

/-- Continuity of `t ↦ z(t)` on `(0, ∞)` for `1 ≤ m < n`. -/
theorem continuousOn_temmeZOfT {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ContinuousOn (temmeZOfT n m) (Set.Ioi 0) := fun _ ht ↦
  (continuousAt_of_strictMonoOn_rightInv (temmeZOfT_pos hm hmn) (temmeTOfZ_pos hm hmn)
    (temmeZOfT_temmeTOfZ hm hmn) (strictMonoOn_temmeZOfT hm hmn) ht).continuousWithinAt

/-- Continuity of `z ↦ t(z)` on `(0, ∞)` for `1 ≤ m < n`. -/
theorem continuousOn_temmeTOfZ {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ContinuousOn (temmeTOfZ n m) (Set.Ioi 0) := fun _ hz ↦
  (continuousAt_of_strictMonoOn_rightInv (temmeTOfZ_pos hm hmn) (temmeZOfT_pos hm hmn)
    (temmeTOfZ_temmeZOfT hm hmn) (strictMonoOn_temmeTOfZ hm hmn) hz).continuousWithinAt

/-! ### Off-saddle and saddle-point derivatives of `temmeZOfT` -/

private lemma tendsto_temmeZOfT_nhdsNE {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    Tendsto (temmeZOfT n m) (𝓝[≠] t) (𝓝[≠] (temmeZOfT n m t)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(continuousAt_of_strictMonoOn_rightInv (temmeZOfT_pos hm hmn) (temmeTOfZ_pos hm hmn)
        (temmeZOfT_temmeTOfZ hm hmn) (strictMonoOn_temmeZOfT hm hmn) ht).tendsto.mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with s hs hne
         exact fun heq ↦ hne ((strictMonoOn_temmeZOfT hm hmn).injOn hs ht heq)⟩

/-- Off-saddle derivative `z'(t) = χ'(t) / φ'(z(t))` for `1 ≤ m < n`, `t > 0`, and `t ≠ t_0`. -/
theorem hasDerivAt_temmeZOfT_of_ne {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t)
    (hne : t ≠ saddlePointT0 n m) :
    HasDerivAt (temmeZOfT n m) (deriv (chi n m) t / deriv (phi n m) (temmeZOfT n m t)) t := by
  let z := temmeZOfT n m t
  have hz : 0 < z := temmeZOfT_pos hm hmn ht
  have hz_ne : z ≠ saddlePointZ0 n m := fun h ↦ hne <| by
    have := congrArg (temmeTOfZ n m) h
    rwa [temmeTOfZ_temmeZOfT hm hmn ht, temmeTOfZ_saddlePointZ0 hm hmn] at this
  have hphi_ne : deriv (phi n m) z ≠ 0 :=
    hz_ne.lt_or_gt.elim (fun h ↦ (deriv_phi_neg_of_lt hm hmn hz h).ne)
      fun h ↦ (deriv_phi_pos_of_gt hm hmn h).ne'
  have hchi_ne : deriv (chi n m) t ≠ 0 := by
    rw [deriv_chi_eq hmn ht]
    exact div_ne_zero (mul_ne_zero (sub_pos.mpr (Nat.cast_lt.mpr hmn)).ne' (sub_ne_zero.mpr hne))
      (mul_pos ht (by linarith)).ne'
  rw [hasDerivAt_iff_tendsto_slope]
  have hchi_sl := hasDerivAt_iff_tendsto_slope.mp (deriv_chi_eq hmn ht ▸ hasDerivAt_chi hmn ht)
  have hphi_sl := (hasDerivAt_iff_tendsto_slope.mp
    (deriv_phi_eq_sum n m hz ▸ hasDerivAt_phi n m hz)).comp (tendsto_temmeZOfT_nhdsNE hm hmn ht)
  refine (hchi_sl.div hphi_sl hphi_ne).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin,
    hchi_sl.eventually_ne hchi_ne] with s hs hst hsl_ne
  have hzs_ne : temmeZOfT n m s - z ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hst ((strictMonoOn_temmeZOfT hm hmn).injOn hs ht heq)
  have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hst
  have hdiff : phi n m (temmeZOfT n m s) - phi n m z = chi n m s - chi n m t := by
    linarith [phi_temmeZOfT_sub_eq hm hmn hs, phi_temmeZOfT_sub_eq hm hmn ht]
  simp only [Pi.div_apply, Function.comp_apply, slope_def_field] at hsl_ne ⊢
  have hnum_ne : chi n m s - chi n m t ≠ 0 := fun h0 ↦ hsl_ne (by simp [h0])
  rw [hdiff]; field_simp

private lemma tendsto_sub_div_sq_nhdsNE {F : ℝ → ℝ} {x₀ d₂ : ℝ}
    (hd : ∀ᶠ x in 𝓝 x₀, HasDerivAt F (deriv F x) x)
    (hd₀ : deriv F x₀ = 0) (hd₂ : HasDerivAt (deriv F) d₂ x₀) :
    Tendsto (fun x ↦ (F x - F x₀) / (x - x₀) ^ 2) (𝓝[≠] x₀) (𝓝 (d₂ / 2)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f := fun x ↦ F x - F x₀) (f' := deriv F)
    (g := fun x ↦ (x - x₀) ^ 2) (g' := fun x ↦ 2 * (x - x₀))
    ((hd.mono fun _ hx ↦ hx.sub_const (F x₀)).filter_mono nhdsWithin_le_nhds)
    (Eventually.of_forall fun x ↦ by
      simpa [mul_one] using ((hasDerivAt_id' x).sub_const x₀).fun_pow 2)
    (by filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)) ?_ ?_ ?_
  · have h0 : Tendsto (fun x ↦ F x - F x₀) (𝓝 x₀) (𝓝 (F x₀ - F x₀)) :=
      hd.self_of_nhds.continuousAt.tendsto.sub tendsto_const_nhds
    rw [sub_self] at h0; exact h0.mono_left nhdsWithin_le_nhds
  · have h0 : Tendsto (fun x : ℝ ↦ (x - x₀) ^ 2) (𝓝 x₀) (𝓝 ((x₀ - x₀) ^ 2)) :=
      ((continuous_id.sub continuous_const).pow 2).continuousAt.tendsto
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · have hmul := (hasDerivAt_iff_tendsto_slope.mp hd₂).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * d₂ = d₂ / 2 by ring] at hmul; refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
    simp only [slope_def_field, hd₀, sub_zero]; field_simp

/-- Saddle-point derivative `z'(t_0) = √(χ''(t_0) / φ''(z_0))` for `1 ≤ m < n`. -/
theorem hasDerivAt_temmeZOfT_saddlePointT0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    HasDerivAt (temmeZOfT n m)
      (Real.sqrt (iteratedDeriv 2 (chi n m) (saddlePointT0 n m) /
        iteratedDeriv 2 (phi n m) (saddlePointZ0 n m)))
      (saddlePointT0 n m) := by
  let z₀ := saddlePointZ0 n m; let t₀ := saddlePointT0 n m
  have hz₀ : 0 < z₀ := saddlePointZ0_pos hm hmn
  have ht₀ : 0 < t₀ := saddlePointT0_pos hm hmn
  have hphi_lim : Tendsto (fun z ↦ (phi n m z - phi n m z₀) / (z - z₀) ^ 2) (𝓝[≠] z₀)
      (𝓝 (iteratedDeriv 2 (phi n m) z₀ / 2)) := by
    refine tendsto_sub_div_sq_nhdsNE ?_ (deriv_phi_saddlePointZ0 hm hmn) ?_
    · filter_upwards [Ioi_mem_nhds hz₀] with z hz
      exact deriv_phi_eq_sum n m hz ▸ hasDerivAt_phi n m hz
    · simpa [iteratedDeriv_two_phi n m hz₀] using hasDerivAt_deriv_phi n m hz₀
  have hchi_lim : Tendsto (fun t ↦ (chi n m t - chi n m t₀) / (t - t₀) ^ 2) (𝓝[≠] t₀)
      (𝓝 (iteratedDeriv 2 (chi n m) t₀ / 2)) := by
    refine tendsto_sub_div_sq_nhdsNE ?_ (deriv_chi_saddlePointT0 hm hmn) ?_
    · filter_upwards [Ioi_mem_nhds ht₀] with t ht
      exact deriv_chi_eq hmn ht ▸ hasDerivAt_chi hmn ht
    · simpa [iteratedDeriv_two_chi n m ht₀] using hasDerivAt_deriv_chi n m ht₀
  have hzt_nhds : Tendsto (temmeZOfT n m) (𝓝[≠] t₀) (𝓝[≠] z₀) := by
    have h := tendsto_temmeZOfT_nhdsNE hm hmn ht₀; rwa [temmeZOfT_saddlePointT0 hm hmn] at h
  have hquot := hchi_lim.div (hphi_lim.comp hzt_nhds)
    (half_pos (iteratedDeriv_two_phi_saddlePointZ0_pos hm hmn)).ne'
  rw [show (iteratedDeriv 2 (chi n m) t₀ / 2) / (iteratedDeriv 2 (phi n m) z₀ / 2) =
    iteratedDeriv 2 (chi n m) t₀ / iteratedDeriv 2 (phi n m) z₀ by field_simp] at hquot
  have hsq : Tendsto (fun t ↦ (slope (temmeZOfT n m) t₀ t) ^ 2) (𝓝[≠] t₀)
      (𝓝 (iteratedDeriv 2 (chi n m) t₀ / iteratedDeriv 2 (phi n m) z₀)) := by
    refine hquot.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀), self_mem_nhdsWithin] with t ht hne
    have hval_pos : 0 < chi n m t - chi n m t₀ :=
      (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ sub_pos.mpr (strictAntiOn_chi_Ioc hmn ⟨ht, hlt.le⟩ ⟨ht₀, le_rfl⟩ hlt))
        fun hgt ↦ sub_pos.mpr (strictMonoOn_chi_Ici hm hmn (le_rfl : _ ∈ Set.Ici _) hgt.le hgt)
    have hzt_ne : temmeZOfT n m t - z₀ ≠ 0 := by
      dsimp only [z₀]; rw [← temmeZOfT_saddlePointT0 hm hmn]
      exact sub_ne_zero.mpr fun h ↦ hne ((strictMonoOn_temmeZOfT hm hmn).injOn ht ht₀ h)
    have ht_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
    have hnum_ne : chi n m t - chi n m t₀ ≠ 0 := hval_pos.ne'
    simp only [Pi.div_apply, Function.comp_apply, slope_def_field, t₀, z₀,
      temmeZOfT_saddlePointT0 hm hmn] at hzt_ne ht_ne hnum_ne ⊢
    rw [phi_temmeZOfT_sub_eq hm hmn ht]; field_simp
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((Real.continuous_sqrt.tendsto _).comp hsq).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀), self_mem_nhdsWithin] with t ht hne
  dsimp only [Function.comp_apply]
  have hsl_pos : 0 < slope (temmeZOfT n m) t₀ t := by
    simp only [slope_def_field, t₀, temmeZOfT_saddlePointT0 hm hmn]
    rcases sign_sub_eq_sign_sub_iff.mp (sign_temmeZOfT_sub_eq hm hmn ht) with
      ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact div_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
    · exact absurd h2 hne
    · exact div_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  exact Real.sqrt_sq hsl_pos.le

/-! ### Remark 3.6: Incomplete-beta mean coordinate vs. saddle point `t_0` -/

/-- The coordinate `τ_{\mathrm{mean}} = m / (n - m + 1)` solving `τ / (1 + τ) = p / (p + q)` for
`p = m` and `q = n - m + 1` in Remark 3.6 (``). -/
def betaMeanTau (n m : ℕ) : ℝ := (m : ℝ) / ((n : ℝ) - (m : ℝ) + 1)

theorem betaMeanTau_def (n m : ℕ) :
    betaMeanTau n m = (m : ℝ) / ((n : ℝ) - (m : ℝ) + 1) := by rfl

/-- Repaired Remark 3.6 (``): with `p = m` and `q = n - m + 1`, the beta mean
`x = p / (p + q) = m / (n + 1)` corresponds via `x = τ / (1 + τ)` to
`betaMeanTau n m = m / (n - m + 1)`, which lies strictly below `t_0 = m / (n - m)` at distance
`m / ((n - m) (n - m + 1))` for `1 ≤ m < n`. -/
theorem betaMeanTau_approx_saddlePointT0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    betaMeanTau n m / (1 + betaMeanTau n m) = (m : ℝ) / ((n : ℝ) + 1) ∧
      saddlePointT0 n m - betaMeanTau n m =
        (m : ℝ) / (((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) + 1)) ∧
      0 < saddlePointT0 n m - betaMeanTau n m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) + 1 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have htau_pos : 0 < 1 + betaMeanTau n m := by
    rw [betaMeanTau_def]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [betaMeanTau_def]
    have hden1 : (n : ℝ) - (m : ℝ) + 1 ≠ 0 := hnm1_pos.ne'
    have hden2 : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
    have hden3 : 1 + (m : ℝ) / ((n : ℝ) - (m : ℝ) + 1) ≠ 0 := htau_pos.ne'
    field_simp; ring
  · rw [saddlePointT0_def, betaMeanTau_def]
    have hden1 : (n : ℝ) - (m : ℝ) ≠ 0 := hnm_pos.ne'
    have hden2 : (n : ℝ) - (m : ℝ) + 1 ≠ 0 := hnm1_pos.ne'
    field_simp; ring
  · rw [saddlePointT0_def, betaMeanTau_def]
    have hden1 : (n : ℝ) - (m : ℝ) ≠ 0 := hnm_pos.ne'
    have hden2 : (n : ℝ) - (m : ℝ) + 1 ≠ 0 := hnm1_pos.ne'
    have hdiff : (m : ℝ) / ((n : ℝ) - (m : ℝ)) - (m : ℝ) / ((n : ℝ) - (m : ℝ) + 1) =
        (m : ℝ) / (((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) + 1)) := by field_simp; ring
    rw [hdiff]
    positivity

/-- Counterexample for `(n, m) = (2, 1)` (`1 ≤ m < n`) showing that the literal `+ m` denominators
`τ = m / (n + m + 1)` and `t_0 = m / (n + m)` printed in `` fail both
`τ / (1 + τ) = m / (n + 1)` and `χ'(t_0) = 0`. -/
theorem not_betaMeanTau_or_chi_deriv_zero_unrepaired :
    ((1 : ℝ) / ((2 : ℝ) + 1 + 1)) / (1 + (1 : ℝ) / ((2 : ℝ) + 1 + 1)) ≠ (1 : ℝ) / ((2 : ℝ) + 1) ∧
      deriv (chi 2 1) ((1 : ℝ) / ((2 : ℝ) + 1)) ≠ 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [deriv_chi_eq (by omega : 1 < 2) (by norm_num : (0 : ℝ) < (1 : ℝ) / ((2 : ℝ) + 1)),
    saddlePointT0_def]
  norm_num

end Papers.arxiv_2111_11221
