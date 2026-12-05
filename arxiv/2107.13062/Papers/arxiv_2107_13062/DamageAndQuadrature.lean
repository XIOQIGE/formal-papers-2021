module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Behzadinasab, Mert Alaydin,
   Nathaniel Trask, Yuri Bazilevs, "A General-Purpose, Inelastic, Rotation-Free Kirchhoff-Love
   Shell Formulation for Peridynamics", arXiv:2107.13062v1, https://arxiv.org/abs/2107.13062v1, DOI:
   https://doi.org/10.1016/j.cma.2021.114422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Peridynamic Bond-Associative Damage Modeling and Through-Thickness Quadrature

Formalization of bond-associative continuum damage degradation, the radial cubic B-spline influence
kernel, the normalized peridynamic influence state, Griffith brittle critical bond stretch, the
plasticity-driven ductile fracture ramp, and three-point Gauss–Legendre through-thickness
quadrature for rotation-free Kirchhoff–Love peridynamic shells.

## Main declarations

* `Papers.arxiv_2107_13062.damagedInfluence`, `Papers.arxiv_2107_13062.IsDamageDegradation`,
  `Papers.arxiv_2107_13062.nodalAverageDamage`: multiplicative bond degradation, $[0, 1]$ bounds,
  undamaged recovery, broken-bond annihilation, irreversibility monotonicity, and nodal average
  damage with $[0, 1]$ bounds and endpoint characterizations on nonempty neighbor sets.
* `Papers.arxiv_2107_13062.normalizedBondDist`, `Papers.arxiv_2107_13062.cubicBSplineKernel`,
  `Papers.arxiv_2107_13062.cubicBSplineKernelDeriv`,
  `Papers.arxiv_2107_13062.cubicBSplineKernelDeriv2`:
  normalized bond distance in $\mathbb{R}^3$ and cubic B-spline kernel with right-hand limit $2 / 3$
  at $0^+$, factored upper branch $\frac{4}{3}(1 - \hat{\eta})^3$, sharp $C^2$ regularity on
  $(0, \infty)$, and strict decrease on $(0, 1]$.
* `Papers.arxiv_2107_13062.undamagedHorizonMassCont`,
  `Papers.arxiv_2107_13062.normalizedInfluenceCont`,
  `Papers.arxiv_2107_13062.undamagedHorizonMassDisc`,
  `Papers.arxiv_2107_13062.normalizedInfluenceDisc`:
  continuous and discrete undamaged horizon masses and normalized influence states, recovering unit
  weight when undamaged and $[0, 1]$ bounds under partial damage.
* `Papers.arxiv_2107_13062.brittleDamageParam`, `Papers.arxiv_2107_13062.criticalBondStretch`,
  `Papers.arxiv_2107_13062.linearDamageDegradation`,
  `Papers.arxiv_2107_13062.ductileDamageParam`:
  brittle bond-break indicator, Griffith critical stretch $s_0 = \sqrt{5 \pi G_0 / (9 E \delta)}$
  with exact $G_0$ inversion, linear degradation $\omega_D(D) = 1 - D$, and ductile plastic-strain
  ramp with continuity, monotonicity, and calibration checks at $(0.1, 0.3)$ and $(0.23, 0.27)$.
* `Papers.arxiv_2107_13062.gaussLegendre3Node`, `Papers.arxiv_2107_13062.gaussLegendre3Weight`,
  `Papers.arxiv_2107_13062.gaussLegendre3Quad`: three-point Gauss–Legendre rule on $[-1, 1]$,
  monomial
  moments up to degree $5$ (matching rotational inertia $1 / 12$), exactness on $\mathbb{R}[X]$
  for degree $\le 5$, and degree-$6$ sharpness ($6 / 25 \ne 2 / 7$).

## Source correspondence

* `main.tex`: Section 3.7 (`\label{sec:damage_modeling}`, lines
  1071–1130; `\label{eqn:damagedOmega}`),
  Section 4 preamble (lines 1136–1145, recovering line 411 and `\label{eqn:K_P}` line 435), and
  Sections 4.3.3–4.3.5 (`\label{sec:crack_branching}` line 1522, `\label{sec:plastic_fracture}`
  line 1564, `\label{sec:tearing_fracture}` line 1634).

## Formalization notes

None.
-/

@[expose] public section

open scoped ContDiff Polynomial

namespace Papers.arxiv_2107_13062

/-! ### 1. Bond-Associative Influence Degradation and Nodal Average Damage -/

section BondDamage

/-- Bond-associative degraded influence state $\omega_\eta(|\boldsymbol{\eta}|)\,\omega_D(D)$. -/
noncomputable def damagedInfluence (omegaEta omegaD : ℝ → ℝ) (etaNorm dmg : ℝ) : ℝ :=
  omegaEta etaNorm * omegaD dmg
theorem damagedInfluence_def (omegaEta omegaD : ℝ → ℝ) (etaNorm dmg : ℝ) :
    damagedInfluence omegaEta omegaD etaNorm dmg = omegaEta etaNorm * omegaD dmg := rfl
@[simp, grind =] theorem damagedInfluence_of_zero_left (omegaD : ℝ → ℝ) {omegaEta : ℝ → ℝ} {r : ℝ}
    (hr : omegaEta r = 0) (dmg : ℝ) : damagedInfluence omegaEta omegaD r dmg = 0 := by
  rw [damagedInfluence_def, hr, zero_mul]

/-- Admissibility predicate for a scalar bond-damage degradation function $\omega_D$:
non-increasing on $[0, 1]$ with $\omega_D(0) = 1$ and $\omega_D(1) = 0$. -/
def IsDamageDegradation (omegaD : ℝ → ℝ) : Prop :=
  AntitoneOn omegaD (Set.Icc 0 1) ∧ omegaD 0 = 1 ∧ omegaD 1 = 0
@[simp, grind =] theorem isDamageDegradation_iff (omegaD : ℝ → ℝ) :
    IsDamageDegradation omegaD ↔
      AntitoneOn omegaD (Set.Icc 0 1) ∧ omegaD 0 = 1 ∧ omegaD 1 = 0 := Iff.rfl

/-- Every admissible damage degradation function takes values in $[0, 1]$ on $[0, 1]$. -/
theorem IsDamageDegradation.bounds {omegaD : ℝ → ℝ} (h : IsDamageDegradation omegaD) {d : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ omegaD d ∧ omegaD d ≤ 1 :=
  ⟨by simpa [h.2.2] using h.1 hd ⟨zero_le_one, le_rfl⟩ hd.2,
    by simpa [h.2.1] using h.1 ⟨le_rfl, zero_le_one⟩ hd hd.1⟩

/-- At zero damage ($D = 0$), `damagedInfluence` recovers the undamaged radial influence. -/
theorem IsDamageDegradation.damagedInfluence_zero {omegaD : ℝ → ℝ}
    (h : IsDamageDegradation omegaD) (omegaEta : ℝ → ℝ) (r : ℝ) :
    damagedInfluence omegaEta omegaD r 0 = omegaEta r := by
  rw [damagedInfluence_def, h.2.1, mul_one]

/-- At full damage ($D = 1$), `damagedInfluence` annihilates the bond interaction. -/
theorem IsDamageDegradation.damagedInfluence_one {omegaD : ℝ → ℝ}
    (h : IsDamageDegradation omegaD) (omegaEta : ℝ → ℝ) (r : ℝ) :
    damagedInfluence omegaEta omegaD r 1 = 0 := by rw [damagedInfluence_def, h.2.2, mul_zero]

/-- Bounds $0 \le \omega_{\langle\eta\rangle} \le \omega_\eta(r)$ for $\omega_\eta(r) \ge 0$ and
$d \in [0, 1]$. -/
theorem IsDamageDegradation.damagedInfluence_bounds {omegaD : ℝ → ℝ}
    (h : IsDamageDegradation omegaD) {omegaEta : ℝ → ℝ} {r d : ℝ} (hr : 0 ≤ omegaEta r)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ damagedInfluence omegaEta omegaD r d ∧ damagedInfluence omegaEta omegaD r d ≤ omegaEta r :=
  ⟨mul_nonneg hr (h.bounds hd).1, mul_le_of_le_one_right hr (h.bounds hd).2⟩

/-- Irreversibility monotonicity: increasing bond damage on $[0, 1]$ cannot increase a nonnegative
bond influence weight. -/
theorem IsDamageDegradation.damagedInfluence_antitone {omegaD : ℝ → ℝ}
    (h : IsDamageDegradation omegaD) {omegaEta : ℝ → ℝ} {r d₁ d₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₁₂ : d₁ ≤ d₂) (hd₂ : d₂ ≤ 1) (hr : 0 ≤ omegaEta r) :
    damagedInfluence omegaEta omegaD r d₂ ≤ damagedInfluence omegaEta omegaD r d₁ :=
  mul_le_mul_of_nonneg_left (h.1 ⟨hd₁, hd₁₂.trans hd₂⟩ ⟨hd₁.trans hd₁₂, hd₂⟩ hd₁₂) hr

/-- Node-associated average damage $D_{(P)} = |s|^{-1} \sum_{Q \in s} D_{\langle P - Q \rangle}$. -/
noncomputable def nodalAverageDamage {α : Type*} (s : Finset α) (dmg : α → α → ℝ) (p : α) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ q ∈ s, dmg p q
theorem nodalAverageDamage_def {α : Type*} (s : Finset α) (dmg : α → α → ℝ) (p : α) :
    nodalAverageDamage s dmg p = (s.card : ℝ)⁻¹ * ∑ q ∈ s, dmg p q := rfl
@[simp, grind =] theorem nodalAverageDamage_empty {α : Type*} (dmg : α → α → ℝ) (p : α) :
    nodalAverageDamage ∅ dmg p = 0 := by simp [nodalAverageDamage_def]
@[simp, grind =] theorem nodalAverageDamage_singleton {α : Type*} (q : α) (dmg : α → α → ℝ)
    (p : α) : nodalAverageDamage {q} dmg p = dmg p q := by simp [nodalAverageDamage_def]

/-- Nonnegativity of `nodalAverageDamage` when all neighbor bond damages are nonnegative. -/
theorem nodalAverageDamage_nonneg {α : Type*} {s : Finset α} {dmg : α → α → ℝ} {p : α}
    (h : ∀ q ∈ s, 0 ≤ dmg p q) : 0 ≤ nodalAverageDamage s dmg p :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s.card)) (Finset.sum_nonneg h)

/-- Upper bound `nodalAverageDamage s dmg p ≤ 1` when all neighbor bond damages are at most $1$. -/
theorem nodalAverageDamage_le_one {α : Type*} {s : Finset α} {dmg : α → α → ℝ} {p : α}
    (h : ∀ q ∈ s, dmg p q ≤ 1) : nodalAverageDamage s dmg p ≤ 1 := by
  rw [nodalAverageDamage_def]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hsum : ∑ q ∈ s, dmg p q ≤ (s.card : ℝ) := by
      simpa using Finset.sum_le_card_nsmul s (fun q ↦ dmg p q) 1 h
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)).trans_eq
      (inv_mul_cancel₀ hcard.ne')

/-- When all neighbor bond damages lie in $[0, 1]$, `nodalAverageDamage` lies in $[0, 1]$. -/
theorem nodalAverageDamage_mem_Icc {α : Type*} {s : Finset α} {dmg : α → α → ℝ} {p : α}
    (h : ∀ q ∈ s, dmg p q ∈ Set.Icc (0 : ℝ) 1) : nodalAverageDamage s dmg p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨nodalAverageDamage_nonneg fun q hq ↦ (h q hq).1, nodalAverageDamage_le_one fun q hq ↦ (h q hq).2⟩

/-- On a nonempty neighbor set $s$ with bond damages in $[0, 1]$, `nodalAverageDamage` vanishes iff
every neighbor bond in $s$ is undamaged. -/
theorem nodalAverageDamage_eq_zero_iff {α : Type*} {s : Finset α} {dmg : α → α → ℝ} {p : α}
    (hs : s.Nonempty) (h : ∀ q ∈ s, dmg p q ∈ Set.Icc (0 : ℝ) 1) :
    nodalAverageDamage s dmg p = 0 ↔ ∀ q ∈ s, dmg p q = 0 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [nodalAverageDamage_def, mul_eq_zero, inv_eq_zero]; simp only [hcard, false_or]
  exact Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦ (h q hq).1

/-- On a nonempty neighbor set $s$ with bond damages in $[0, 1]$, `nodalAverageDamage` equals $1$
iff every neighbor bond in $s$ is completely broken. -/
theorem nodalAverageDamage_eq_one_iff {α : Type*} {s : Finset α} {dmg : α → α → ℝ} {p : α}
    (hs : s.Nonempty) (h : ∀ q ∈ s, dmg p q ∈ Set.Icc (0 : ℝ) 1) :
    nodalAverageDamage s dmg p = 1 ↔ ∀ q ∈ s, dmg p q = 1 := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [nodalAverageDamage_def]
  refine ⟨fun hone ↦ ?_, fun hall ↦ by rw [Finset.sum_congr rfl hall]; simp [hcard.ne']⟩
  have hsum : ∑ q ∈ s, dmg p q = ∑ _q ∈ s, (1 : ℝ) := by
    have hm := congr_arg ((s.card : ℝ) * ·) hone
    rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul, mul_one] at hm; simpa using hm
  have hdiff : ∑ q ∈ s, (1 - dmg p q) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦ sub_nonneg.mpr (h q hq).2).mp hdiff
  exact fun q hq ↦ (sub_eq_zero.mp (hall q hq)).symm

end BondDamage

/-! ### 2. Normalized Bond Distance and Cubic B-Spline Radial Influence Function -/

section CubicBSplineKernel

/-- Normalized reference bond distance $\|X_{(Q)} - X_{(P)}\| / \delta$ in $\mathbb{R}^3$. -/
noncomputable def normalizedBondDist (delta : ℝ) (xP xQ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖xQ - xP‖ / delta
theorem normalizedBondDist_def (delta : ℝ) (xP xQ : EuclideanSpace ℝ (Fin 3)) :
    normalizedBondDist delta xP xQ = ‖xQ - xP‖ / delta := rfl
@[simp, grind =] theorem normalizedBondDist_self (delta : ℝ) (xP : EuclideanSpace ℝ (Fin 3)) :
    normalizedBondDist delta xP xP = 0 := by simp [normalizedBondDist_def]

/-- Symmetry of normalized bond distance in its endpoints $(x_P, x_Q)$. -/
theorem normalizedBondDist_comm (delta : ℝ) (xP xQ : EuclideanSpace ℝ (Fin 3)) :
    normalizedBondDist delta xP xQ = normalizedBondDist delta xQ xP := by
  rw [normalizedBondDist_def, normalizedBondDist_def, norm_sub_rev]

/-- For $\delta > 0$, `normalizedBondDist` is nonnegative. -/
theorem normalizedBondDist_nonneg {delta : ℝ} (hdelta : 0 < delta)
    (xP xQ : EuclideanSpace ℝ (Fin 3)) : 0 ≤ normalizedBondDist delta xP xQ :=
  div_nonneg (norm_nonneg _) hdelta.le

/-- For $\delta > 0$, `normalizedBondDist delta xP xQ = 0` holds iff $x_P = x_Q$. -/
theorem normalizedBondDist_eq_zero_iff {delta : ℝ} (hdelta : 0 < delta)
    (xP xQ : EuclideanSpace ℝ (Fin 3)) : normalizedBondDist delta xP xQ = 0 ↔ xP = xQ := by
  rw [normalizedBondDist_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ (h.resolve_right hdelta.ne').symm, fun h ↦ Or.inl h.symm⟩

/-- Radial cubic B-spline influence kernel $\omega_\eta(\hat{\eta})$ supported on $(0, 1)$,
vanishing at self-bonds ($\hat{\eta} = 0$) and outside the unit horizon ($\hat{\eta} \ge 1$). -/
noncomputable def cubicBSplineKernel (eta : ℝ) : ℝ :=
  if 0 < eta ∧ eta ≤ 1 / 2 then 2 / 3 - 4 * eta ^ 2 + 4 * eta ^ 3
  else if 1 / 2 < eta ∧ eta ≤ 1 then 4 / 3 - 4 * eta + 4 * eta ^ 2 - (4 / 3) * eta ^ 3
  else 0
theorem cubicBSplineKernel_def (eta : ℝ) : cubicBSplineKernel eta =
    if 0 < eta ∧ eta ≤ 1 / 2 then 2 / 3 - 4 * eta ^ 2 + 4 * eta ^ 3
    else if 1 / 2 < eta ∧ eta ≤ 1 then 4 / 3 - 4 * eta + 4 * eta ^ 2 - (4 / 3) * eta ^ 3
    else 0 := rfl

/-- `cubicBSplineKernel` vanishes for all $\hat{\eta} \le 0$. -/
theorem cubicBSplineKernel_of_nonpos {eta : ℝ} (heta : eta ≤ 0) : cubicBSplineKernel eta = 0 := by
  rw [cubicBSplineKernel_def, ite_eq_right (fun h ↦ not_lt_of_ge heta h.1),
    ite_eq_right (fun h ↦ by linarith [h.1])]
@[simp, grind =] theorem cubicBSplineKernel_zero : cubicBSplineKernel 0 = 0 :=
  cubicBSplineKernel_of_nonpos le_rfl

theorem cubicBSplineKernel_of_mem_Ioc_half {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    cubicBSplineKernel eta = 2 / 3 - 4 * eta ^ 2 + 4 * eta ^ 3 := by
  rw [cubicBSplineKernel_def, ite_eq_left ⟨heta.1, heta.2⟩]
/-- Interior knot value $\omega_\eta(1 / 2) = 1 / 6$. -/
@[grind =] theorem cubicBSplineKernel_half : cubicBSplineKernel (1 / 2) = 1 / 6 := by
  rw [cubicBSplineKernel_of_mem_Ioc_half ⟨by norm_num, le_rfl⟩]; norm_num
@[simp, grind =] theorem cubicBSplineKernel_inv_two : cubicBSplineKernel 2⁻¹ = 1 / 6 := by
  simpa only [one_div] using cubicBSplineKernel_half

/-- Factored form $\omega_\eta(\hat{\eta}) = \frac{4}{3}(1 - \hat{\eta})^3$ on $(1 / 2, 1]$. -/
theorem cubicBSplineKernel_eq_factored {eta : ℝ} (heta : eta ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    cubicBSplineKernel eta = (4 / 3) * (1 - eta) ^ 3 := by
  rw [cubicBSplineKernel_def, ite_eq_right (fun h ↦ not_lt_of_ge h.2 heta.1),
    ite_eq_left ⟨heta.1, heta.2⟩]; ring

/-- Exterior vanishing: $\omega_\eta(\hat{\eta}) = 0$ for all $\hat{\eta} \ge 1$. -/
theorem cubicBSplineKernel_of_one_le {eta : ℝ} (heta : 1 ≤ eta) : cubicBSplineKernel eta = 0 := by
  rcases eq_or_lt_of_le heta with rfl | hgt
  · rw [cubicBSplineKernel_eq_factored ⟨by norm_num, le_rfl⟩]; norm_num
  · rw [cubicBSplineKernel_def, ite_eq_right (fun h ↦ by linarith [h.2]),
      ite_eq_right (fun h ↦ not_lt_of_ge h.2 hgt)]
@[simp, grind =] theorem cubicBSplineKernel_one : cubicBSplineKernel 1 = 0 :=
  cubicBSplineKernel_of_one_le le_rfl

/-- Right-hand limit $\lim_{\hat{\eta} \to 0^+} \omega_\eta(\hat{\eta}) = 2 / 3$, exhibiting the
jump discontinuity of size $2 / 3$ relative to $\omega_\eta(0) = 0$. -/
theorem tendsto_cubicBSplineKernel_nhdsWithin_zero_right :
    Filter.Tendsto cubicBSplineKernel (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3)) := by
  have hcont : Continuous (fun eta : ℝ ↦ 2 / 3 - 4 * eta ^ 2 + 4 * eta ^ 3) := by fun_prop
  have hlim : Filter.Tendsto (fun eta : ℝ ↦ 2 / 3 - 4 * eta ^ 2 + 4 * eta ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 - 4 * (0 : ℝ) ^ 2 + 4 * (0 : ℝ) ^ 3)) :=
    hcont.continuousWithinAt.tendsto
  rw [show (2 : ℝ) / 3 - 4 * (0 : ℝ) ^ 2 + 4 * (0 : ℝ) ^ 3 = 2 / 3 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with eta heta
  exact (cubicBSplineKernel_of_mem_Ioc_half ⟨heta.1, heta.2.le⟩).symm

/-- Explicit first derivative of `cubicBSplineKernel` on $(0, \infty)$. -/
noncomputable def cubicBSplineKernelDeriv (eta : ℝ) : ℝ :=
  if eta ≤ 1 / 2 then -8 * eta + 12 * eta ^ 2 else if eta ≤ 1 then -4 * (1 - eta) ^ 2 else 0
theorem cubicBSplineKernelDeriv_def (eta : ℝ) : cubicBSplineKernelDeriv eta =
    if eta ≤ 1 / 2 then -8 * eta + 12 * eta ^ 2 else if eta ≤ 1 then -4 * (1 - eta) ^ 2
    else 0 := rfl
/-- Interior knot first derivative $\omega_\eta'(1 / 2) = -1$. -/
@[grind =] theorem cubicBSplineKernelDeriv_half : cubicBSplineKernelDeriv (1 / 2) = -1 := by
  norm_num [cubicBSplineKernelDeriv_def]
@[simp, grind =] theorem cubicBSplineKernelDeriv_inv_two : cubicBSplineKernelDeriv 2⁻¹ = -1 := by
  simpa only [one_div] using cubicBSplineKernelDeriv_half
@[simp, grind =] theorem cubicBSplineKernelDeriv_one : cubicBSplineKernelDeriv 1 = 0 := by
  norm_num [cubicBSplineKernelDeriv_def]

/-- Explicit second derivative of `cubicBSplineKernel` on $(0, \infty)$. -/
noncomputable def cubicBSplineKernelDeriv2 (eta : ℝ) : ℝ :=
  if eta ≤ 1 / 2 then -8 + 24 * eta else if eta ≤ 1 then 8 * (1 - eta) else 0
theorem cubicBSplineKernelDeriv2_def (eta : ℝ) : cubicBSplineKernelDeriv2 eta =
    if eta ≤ 1 / 2 then -8 + 24 * eta else if eta ≤ 1 then 8 * (1 - eta) else 0 := rfl
/-- Interior knot second derivative $\omega_\eta''(1 / 2) = 4$. -/
@[grind =] theorem cubicBSplineKernelDeriv2_half : cubicBSplineKernelDeriv2 (1 / 2) = 4 := by
  norm_num [cubicBSplineKernelDeriv2_def]
@[simp, grind =] theorem cubicBSplineKernelDeriv2_inv_two : cubicBSplineKernelDeriv2 2⁻¹ = 4 := by
  simpa only [one_div] using cubicBSplineKernelDeriv2_half
@[simp, grind =] theorem cubicBSplineKernelDeriv2_one : cubicBSplineKernelDeriv2 1 = 0 := by
  norm_num [cubicBSplineKernelDeriv2_def]

private lemma hasDerivAt_if_le {g₁ g₂ g₁' g₂' : ℝ → ℝ} {a : ℝ}
    (hd1 : ∀ x, HasDerivAt g₁ (g₁' x) x) (hd2 : ∀ x, HasDerivAt g₂ (g₂' x) x)
    (hval : g₁ a = g₂ a) (hder : g₁' a = g₂' a) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ a then g₁ t else g₂ t) (if x ≤ a then g₁' x else g₂' x) x := by
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]; refine (hd1 x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht using ite_eq_left ht.le
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
    refine HasDerivWithinAt.union
      ((hd1 x).hasDerivWithinAt.congr (fun t ht ↦ ite_eq_left ht) (ite_eq_left le_rfl)) ?_
    rw [hder]
    refine (hd2 x).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by rw [ite_eq_left le_rfl, hval])
    rcases eq_or_lt_of_le ht with htx | hgt
    · rw [← htx, ite_eq_left le_rfl, hval]
    · exact ite_eq_right (not_le.mpr hgt)
  · rw [ite_eq_right (not_le.mpr hgt)]; refine (hd2 x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht using ite_eq_right (not_le.mpr ht)

/-- Pointwise first derivative of `cubicBSplineKernel` everywhere on $(0, \infty)$, including
across $\hat{\eta} = 1 / 2$ (slope $-1$) and $\hat{\eta} = 1$ (slope $0$). -/
theorem hasDerivAt_cubicBSplineKernel {eta : ℝ} (heta : 0 < eta) :
    HasDerivAt cubicBSplineKernel (cubicBSplineKernelDeriv eta) eta := by
  have hdL : ∀ x : ℝ, HasDerivAt (fun t ↦ 2 / 3 - 4 * t ^ 2 + 4 * t ^ 3) (-8 * x + 12 * x ^ 2) x :=
    fun x ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ 2 / 3 - 4 * t ^ 2 + 4 * t ^ 3)
          (0 - 4 * (2 * x ^ 1) + 4 * (3 * x ^ 2)) x :=
        ((hasDerivAt_const x (2 / 3 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 4)).add
          ((hasDerivAt_pow 3 x).const_mul 4)
      convert hd using 1; ring
  have hdU : ∀ x : ℝ, HasDerivAt (fun t ↦ (4 / 3) * (1 - t) ^ 3) (-4 * (1 - x) ^ 2) x := fun x ↦ by
    have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    convert (hs.pow 3).const_mul (4 / 3 : ℝ) using 1; ring
  have hup := hasDerivAt_if_le (a := 1) hdU (fun x ↦ hasDerivAt_const x (0 : ℝ))
    (by norm_num) (by norm_num)
  refine (hasDerivAt_if_le (a := 1 / 2) hdL hup (by norm_num) (by norm_num) eta)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds heta] with x hx
  rcases le_or_gt x (1 / 2) with hhalf | hgt
  · rw [cubicBSplineKernel_of_mem_Ioc_half ⟨hx, hhalf⟩, ite_eq_left hhalf]
  · rw [ite_eq_right (not_le.mpr hgt)]
    rcases le_or_gt x 1 with hone | hgt1
    · rw [cubicBSplineKernel_eq_factored ⟨hgt, hone⟩, ite_eq_left hone]
    · rw [cubicBSplineKernel_of_one_le hgt1.le, ite_eq_right (not_le.mpr hgt1)]

theorem deriv_cubicBSplineKernel {eta : ℝ} (heta : 0 < eta) :
    deriv cubicBSplineKernel eta = cubicBSplineKernelDeriv eta :=
  (hasDerivAt_cubicBSplineKernel heta).deriv

/-- Pointwise second derivative of `cubicBSplineKernel` everywhere on $(0, \infty)$, including
across $\hat{\eta} = 1 / 2$ (value $4$) and $\hat{\eta} = 1$ (value $0$). -/
theorem hasDerivAt_cubicBSplineKernelDeriv (eta : ℝ) :
    HasDerivAt cubicBSplineKernelDeriv (cubicBSplineKernelDeriv2 eta) eta := by
  have hdL : ∀ x : ℝ, HasDerivAt (fun t ↦ -8 * t + 12 * t ^ 2) (-8 + 24 * x) x := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -8 * t + 12 * t ^ 2) (-8 * 1 + 12 * (2 * x ^ 1)) x :=
      ((hasDerivAt_id x).const_mul (-8)).add ((hasDerivAt_pow 2 x).const_mul 12)
    convert hd using 1; ring
  have hdU : ∀ x : ℝ, HasDerivAt (fun t ↦ -4 * (1 - t) ^ 2) (8 * (1 - x)) x := fun x ↦ by
    have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    convert (hs.pow 2).const_mul (-4 : ℝ) using 1; ring
  have hup := hasDerivAt_if_le (a := 1) hdU (fun x ↦ hasDerivAt_const x (0 : ℝ))
    (by norm_num) (by norm_num)
  exact hasDerivAt_if_le (a := 1 / 2) hdL hup (by norm_num) (by norm_num) eta

theorem deriv_cubicBSplineKernelDeriv (eta : ℝ) :
    deriv cubicBSplineKernelDeriv eta = cubicBSplineKernelDeriv2 eta :=
  (hasDerivAt_cubicBSplineKernelDeriv eta).deriv

/-- Continuity of `cubicBSplineKernelDeriv2` on $\mathbb{R}$. -/
theorem continuous_cubicBSplineKernelDeriv2 : Continuous cubicBSplineKernelDeriv2 := by
  unfold cubicBSplineKernelDeriv2
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const
    (by rintro _ rfl; norm_num)
  exact Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
    (by rintro _ rfl; norm_num)

/-- `cubicBSplineKernel` is $C^2$ on $(0, \infty)$, smoothly pasting across $\hat{\eta} = 1 / 2$ and
$\hat{\eta} = 1$. -/
theorem contDiffOn_cubicBSplineKernel_Ioi : ContDiffOn ℝ 2 cubicBSplineKernel (Set.Ioi 0) := by
  have hc1_deriv : ContDiffOn ℝ 1 cubicBSplineKernelDeriv (Set.Ioi 0) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x _ ↦
      (hasDerivAt_cubicBSplineKernelDeriv x).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_zero.mpr continuous_cubicBSplineKernelDeriv2.continuousOn).congr
      fun x _ ↦ deriv_cubicBSplineKernelDeriv x
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx ↦ (hasDerivAt_cubicBSplineKernel hx).differentiableAt.differentiableWithinAt,
    by simp, hc1_deriv.congr fun x hx ↦ deriv_cubicBSplineKernel hx⟩

/-- Sharpness of $C^2$ regularity: `cubicBSplineKernel` is not $C^3$ on $(0, \infty)$. -/
theorem not_contDiffOn_three_cubicBSplineKernel_Ioi :
    ¬ ContDiffOn ℝ 3 cubicBSplineKernel (Set.Ioi 0) := by
  intro hc3
  have hc2 : ContDiffOn ℝ 2 cubicBSplineKernelDeriv (Set.Ioi 0) :=
    (hc3.deriv_of_isOpen isOpen_Ioi (by norm_num)).congr
      fun x hx ↦ (deriv_cubicBSplineKernel hx).symm
  have hc1 : ContDiffOn ℝ 1 cubicBSplineKernelDeriv2 (Set.Ioi 0) :=
    (hc2.deriv_of_isOpen isOpen_Ioi (by norm_num)).congr
      fun x _ ↦ (deriv_cubicBSplineKernelDeriv x).symm
  have hd := ((hc1.contDiffAt (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)))
    |>.differentiableAt (by norm_num)).hasDerivAt
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 (1 / 2) := hasDerivAt_id (1 / 2 : ℝ)
  have hL : HasDerivWithinAt cubicBSplineKernelDeriv2 24 (Set.Iio (1 / 2)) (1 / 2) := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -8 + 24 * x) 24 (1 / 2) := by
      convert (hid.const_mul (24 : ℝ)).const_add (-8 : ℝ) using 1; norm_num
    refine hlin.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (by rw [cubicBSplineKernelDeriv2_half]; norm_num)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    rw [cubicBSplineKernelDeriv2_def, ite_eq_left hx.2.le]
  have hR : HasDerivWithinAt cubicBSplineKernelDeriv2 (-8) (Set.Ioi (1 / 2)) (1 / 2) := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 8 * (1 - x)) (-8) (1 / 2) := by
      convert ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub hid).const_mul (8 : ℝ) using 1; norm_num
    refine hlin.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (by rw [cubicBSplineKernelDeriv2_half]; norm_num)
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    rw [cubicBSplineKernelDeriv2_def, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2.le]
  linarith [hL.derivWithin (uniqueDiffWithinAt_Iio (1 / 2)),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (1 / 2)),
    hR.derivWithin (uniqueDiffWithinAt_Ioi (1 / 2)),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (1 / 2))]

/-- `cubicBSplineKernel` is strictly decreasing on $(0, 1]$. -/
theorem strictAntiOn_cubicBSplineKernel_Ioc : StrictAntiOn cubicBSplineKernel (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (contDiffOn_cubicBSplineKernel_Ioi.continuousOn.mono Set.Ioc_subset_Ioi_self) fun x hx ↦ ?_
  rw [interior_Ioc] at hx; rw [deriv_cubicBSplineKernel hx.1, cubicBSplineKernelDeriv_def]
  split_ifs with hhalf hone
  · nlinarith [hx.1]
  · nlinarith [sq_pos_of_pos (sub_pos.mpr hx.2)]
  · exact absurd hx.2.le hone

/-- `cubicBSplineKernel` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_cubicBSplineKernel_Ioo : StrictAntiOn cubicBSplineKernel (Set.Ioo 0 1) :=
  strictAntiOn_cubicBSplineKernel_Ioc.mono Set.Ioo_subset_Ioc_self

/-- Strict positivity characterization: $\omega_\eta(\hat{\eta}) > 0 \iff \hat{\eta} \in (0, 1)$. -/
theorem cubicBSplineKernel_pos_iff (eta : ℝ) :
    0 < cubicBSplineKernel eta ↔ eta ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨fun hpos ↦ ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · rw [cubicBSplineKernel_of_nonpos (not_lt.mp hle)] at hpos; exact lt_irrefl 0 hpos
  · rw [cubicBSplineKernel_of_one_le (not_lt.mp hge)] at hpos; exact lt_irrefl 0 hpos
  · simpa using strictAntiOn_cubicBSplineKernel_Ioc ⟨h0, h1.le⟩ ⟨zero_lt_one, le_rfl⟩ h1

/-- Global nonnegativity $0 \le \omega_\eta(\hat{\eta})$ for all $\hat{\eta} \in \mathbb{R}$. -/
theorem cubicBSplineKernel_nonneg (eta : ℝ) : 0 ≤ cubicBSplineKernel eta := by
  rcases le_or_gt eta 0 with hle | hpos
  · simp [cubicBSplineKernel_of_nonpos hle]
  · rcases lt_or_ge eta 1 with hlt | hge
    · exact ((cubicBSplineKernel_pos_iff eta).mpr ⟨hpos, hlt⟩).le
    · simp [cubicBSplineKernel_of_one_le hge]

/-- `cubicBSplineKernel` is non-increasing on all of $(0, \infty)$. -/
theorem antitoneOn_cubicBSplineKernel_Ioi : AntitoneOn cubicBSplineKernel (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · rcases le_or_gt y 1 with hy1 | hy_gt1
    · exact (strictAntiOn_cubicBSplineKernel_Ioc ⟨hx, hxy.trans hy1⟩ ⟨hy, hy1⟩ hlt).le
    · rw [cubicBSplineKernel_of_one_le hy_gt1.le]; exact cubicBSplineKernel_nonneg x

/-- Global strict upper bound $\omega_\eta(\hat{\eta}) < 2 / 3$ for all $\hat{\eta}$. -/
theorem cubicBSplineKernel_lt_two_thirds (eta : ℝ) : cubicBSplineKernel eta < 2 / 3 := by
  rcases le_or_gt eta 0 with hle | hpos
  · rw [cubicBSplineKernel_of_nonpos hle]; norm_num
  · rcases le_or_gt eta (1 / 2) with hhalf | hgt
    · rw [cubicBSplineKernel_of_mem_Ioc_half ⟨hpos, hhalf⟩]; nlinarith [sq_pos_of_pos hpos]
    · exact (antitoneOn_cubicBSplineKernel_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hpos hgt.le).trans_lt
        (by rw [cubicBSplineKernel_half]; norm_num)

end CubicBSplineKernel

/-! ### 3. Normalized Peridynamic Influence State (Continuous and Discrete) -/

section NormalizedInfluence

/-- Continuous undamaged horizon mass at reference point $p$. -/
noncomputable def undamagedHorizonMassCont {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (omegaEta : ℝ → ℝ) (delta : ℝ)
    (X : α → EuclideanSpace ℝ (Fin 3)) (p : α) : ℝ :=
  ∫ q, omegaEta (normalizedBondDist delta (X p) (X q)) ∂μ
theorem undamagedHorizonMassCont_def {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (omegaEta : ℝ → ℝ) (delta : ℝ)
    (X : α → EuclideanSpace ℝ (Fin 3)) (p : α) : undamagedHorizonMassCont μ omegaEta delta X p =
      ∫ q, omegaEta (normalizedBondDist delta (X p) (X q)) ∂μ := rfl

/-- Continuous normalized influence state $\omega_{\langle P - Q \rangle} / \omega_{0(P)}$. -/
noncomputable def normalizedInfluenceCont {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (omegaEta omegaD : ℝ → ℝ) (delta : ℝ)
    (X : α → EuclideanSpace ℝ (Fin 3)) (dmg : α → α → ℝ) (p q : α) : ℝ :=
  damagedInfluence omegaEta omegaD (normalizedBondDist delta (X p) (X q)) (dmg p q) /
    undamagedHorizonMassCont μ omegaEta delta X p
theorem normalizedInfluenceCont_def {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (omegaEta omegaD : ℝ → ℝ) (delta : ℝ)
    (X : α → EuclideanSpace ℝ (Fin 3)) (dmg : α → α → ℝ) (p q : α) :
    normalizedInfluenceCont μ omegaEta omegaD delta X dmg p q =
      damagedInfluence omegaEta omegaD (normalizedBondDist delta (X p) (X q)) (dmg p q) /
        undamagedHorizonMassCont μ omegaEta delta X p := rfl

/-- In the undamaged configuration ($D = 0$, $\omega_D(0) = 1$) with $\omega_{0(P)} > 0$,
`normalizedInfluenceCont` integrates to $1$. -/
theorem integral_normalizedInfluenceCont_eq_one {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {omegaEta omegaD : ℝ → ℝ} {delta : ℝ}
    {X : α → EuclideanSpace ℝ (Fin 3)} {dmg : α → α → ℝ} {p : α}
    (hPos : 0 < undamagedHorizonMassCont μ omegaEta delta X p)
    (hZero : ∀ q, dmg p q = 0) (hOmega0 : omegaD 0 = 1) :
    (∫ q, normalizedInfluenceCont μ omegaEta omegaD delta X dmg p q ∂μ) = 1 := by
  have hcongr : (fun q ↦ normalizedInfluenceCont μ omegaEta omegaD delta X dmg p q) =
      fun q ↦ omegaEta (normalizedBondDist delta (X p) (X q)) /
        undamagedHorizonMassCont μ omegaEta delta X p := by
    ext q; rw [normalizedInfluenceCont_def, damagedInfluence_def, hZero q, hOmega0, mul_one]
  rw [hcongr, MeasureTheory.integral_div, ← undamagedHorizonMassCont_def, div_self hPos.ne']

/-- Under partial damage $D \in [0, 1]$ with $\omega_\eta \ge 0$ and $\omega_{0(P)} > 0$, the
integral of `normalizedInfluenceCont` lies in $[0, 1]$. -/
theorem integral_normalizedInfluenceCont_mem_Icc {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {omegaEta omegaD : ℝ → ℝ} {delta : ℝ}
    {X : α → EuclideanSpace ℝ (Fin 3)} {dmg : α → α → ℝ} {p : α}
    (hDeg : IsDamageDegradation omegaD) (hPos : 0 < undamagedHorizonMassCont μ omegaEta delta X p)
    (hEta : ∀ q, 0 ≤ omegaEta (normalizedBondDist delta (X p) (X q)))
    (hDmg : ∀ q, dmg p q ∈ Set.Icc (0 : ℝ) 1)
    (hIntDmg : MeasureTheory.Integrable (fun q ↦
      damagedInfluence omegaEta omegaD (normalizedBondDist delta (X p) (X q)) (dmg p q)) μ) :
    (∫ q, normalizedInfluenceCont μ omegaEta omegaD delta X dmg p q ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hIntUndmg : MeasureTheory.Integrable
      (fun q ↦ omegaEta (normalizedBondDist delta (X p) (X q))) μ := by
    by_contra hni
    linarith [show undamagedHorizonMassCont μ omegaEta delta X p = 0 by
      rw [undamagedHorizonMassCont_def, MeasureTheory.integral_undef hni]]
  simp_rw [normalizedInfluenceCont_def, MeasureTheory.integral_div]
  refine ⟨div_nonneg (MeasureTheory.integral_nonneg
    fun q ↦ (hDeg.damagedInfluence_bounds (hEta q) (hDmg q)).1) hPos.le, ?_⟩
  rw [div_le_one hPos, undamagedHorizonMassCont_def]
  exact MeasureTheory.integral_mono hIntDmg hIntUndmg
    fun q ↦ (hDeg.damagedInfluence_bounds (hEta q) (hDmg q)).2

/-- Discrete undamaged horizon mass $\sum_{Q \in s} \omega_\eta(\hat{\eta}_{\langle P - Q
\rangle})\,A_{(Q)}$. -/
noncomputable def undamagedHorizonMassDisc {α : Type*} (s : Finset α) (omegaEta : ℝ → ℝ)
    (delta : ℝ) (X : α → EuclideanSpace ℝ (Fin 3)) (area : α → ℝ) (p : α) : ℝ :=
  ∑ q ∈ s, omegaEta (normalizedBondDist delta (X p) (X q)) * area q
theorem undamagedHorizonMassDisc_def {α : Type*} (s : Finset α) (omegaEta : ℝ → ℝ) (delta : ℝ)
    (X : α → EuclideanSpace ℝ (Fin 3)) (area : α → ℝ) (p : α) :
    undamagedHorizonMassDisc s omegaEta delta X area p =
      ∑ q ∈ s, omegaEta (normalizedBondDist delta (X p) (X q)) * area q := rfl

/-- Discrete normalized influence state $\omega_{\langle P - Q \rangle} / \omega_{0(P)}$. -/
noncomputable def normalizedInfluenceDisc {α : Type*} (s : Finset α) (omegaEta omegaD : ℝ → ℝ)
    (delta : ℝ) (X : α → EuclideanSpace ℝ (Fin 3)) (area : α → ℝ) (dmg : α → α → ℝ) (p q : α) : ℝ :=
  damagedInfluence omegaEta omegaD (normalizedBondDist delta (X p) (X q)) (dmg p q) /
    undamagedHorizonMassDisc s omegaEta delta X area p
theorem normalizedInfluenceDisc_def {α : Type*} (s : Finset α) (omegaEta omegaD : ℝ → ℝ) (delta : ℝ)
    (X : α → EuclideanSpace ℝ (Fin 3)) (area : α → ℝ) (dmg : α → α → ℝ) (p q : α) :
    normalizedInfluenceDisc s omegaEta omegaD delta X area dmg p q =
      damagedInfluence omegaEta omegaD (normalizedBondDist delta (X p) (X q)) (dmg p q) /
        undamagedHorizonMassDisc s omegaEta delta X area p := rfl

/-- Discrete partition of unity in the undamaged state ($D = 0$, $\omega_D(0) = 1$,
$\omega_{0(P)} > 0$). -/
theorem sum_normalizedInfluenceDisc_eq_one {α : Type*} {s : Finset α} {omegaEta omegaD : ℝ → ℝ}
    {delta : ℝ} {X : α → EuclideanSpace ℝ (Fin 3)} {area : α → ℝ} {dmg : α → α → ℝ} {p : α}
    (hPos : 0 < undamagedHorizonMassDisc s omegaEta delta X area p)
    (hZero : ∀ q ∈ s, dmg p q = 0) (hOmega0 : omegaD 0 = 1) :
    ∑ q ∈ s, normalizedInfluenceDisc s omegaEta omegaD delta X area dmg p q * area q = 1 := by
  have hsum : ∑ q ∈ s, normalizedInfluenceDisc s omegaEta omegaD delta X area dmg p q * area q =
      (∑ q ∈ s, omegaEta (normalizedBondDist delta (X p) (X q)) * area q) /
        undamagedHorizonMassDisc s omegaEta delta X area p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [normalizedInfluenceDisc_def, damagedInfluence_def, hZero q hq, hOmega0, mul_one,
      div_mul_eq_mul_div]
  rw [hsum, ← undamagedHorizonMassDisc_def, div_self hPos.ne']

/-- Under partial damage $D \in [0, 1]$ with $\omega_\eta \ge 0$, $A_{(Q)} \ge 0$, and
$\omega_{0(P)} > 0$, the area-weighted sum of `normalizedInfluenceDisc` lies in $[0, 1]$. -/
theorem sum_normalizedInfluenceDisc_mem_Icc {α : Type*} {s : Finset α} {omegaEta omegaD : ℝ → ℝ}
    {delta : ℝ} {X : α → EuclideanSpace ℝ (Fin 3)} {area : α → ℝ} {dmg : α → α → ℝ} {p : α}
    (hDeg : IsDamageDegradation omegaD)
    (hPos : 0 < undamagedHorizonMassDisc s omegaEta delta X area p)
    (hEta : ∀ q ∈ s, 0 ≤ omegaEta (normalizedBondDist delta (X p) (X q)))
    (hArea : ∀ q ∈ s, 0 ≤ area q) (hDmg : ∀ q ∈ s, dmg p q ∈ Set.Icc (0 : ℝ) 1) :
    (∑ q ∈ s, normalizedInfluenceDisc s omegaEta omegaD delta X area dmg p q * area q) ∈
      Set.Icc (0 : ℝ) 1 := by
  have hrew : ∑ q ∈ s, normalizedInfluenceDisc s omegaEta omegaD delta X area dmg p q * area q =
      (∑ q ∈ s, damagedInfluence omegaEta omegaD
        (normalizedBondDist delta (X p) (X q)) (dmg p q) * area q) /
        undamagedHorizonMassDisc s omegaEta delta X area p := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [normalizedInfluenceDisc_def, div_mul_eq_mul_div]
  rw [hrew]
  refine ⟨div_nonneg (Finset.sum_nonneg fun q hq ↦ mul_nonneg
    (hDeg.damagedInfluence_bounds (hEta q hq) (hDmg q hq)).1 (hArea q hq)) hPos.le, ?_⟩
  rw [div_le_one hPos, undamagedHorizonMassDisc_def]
  exact Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right
    (hDeg.damagedInfluence_bounds (hEta q hq) (hDmg q hq)).2 (hArea q hq)

end NormalizedInfluence

/-! ### 4. Brittle Critical Stretch and Plasticity-Driven Ductile Damage -/

section BrittleAndDuctileDamage

/-- Sudden-bond-break brittle damage parameter: $0$ for `val ≤ critVal`, $1$ for `critVal < val`. -/
noncomputable def brittleDamageParam (critVal val : ℝ) : ℝ := if critVal < val then 1 else 0
theorem brittleDamageParam_def (critVal val : ℝ) :
    brittleDamageParam critVal val = if critVal < val then 1 else 0 := rfl
@[simp, grind =] theorem brittleDamageParam_self (critVal : ℝ) :
    brittleDamageParam critVal critVal = 0 := ite_eq_right (lt_irrefl critVal)

/-- `brittleDamageParam` always takes values in $[0, 1]$. -/
theorem brittleDamageParam_mem_Icc (critVal val : ℝ) :
    brittleDamageParam critVal val ∈ Set.Icc (0 : ℝ) 1 := by
  rw [brittleDamageParam_def]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩

theorem brittleDamageParam_eq_zero_iff (critVal val : ℝ) :
    brittleDamageParam critVal val = 0 ↔ val ≤ critVal := by
  rw [brittleDamageParam_def]; split_ifs with h
  · exact ⟨by norm_num, fun hle ↦ absurd h (not_lt.mpr hle)⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

theorem brittleDamageParam_eq_one_iff (critVal val : ℝ) :
    brittleDamageParam critVal val = 1 ↔ critVal < val := by
  rw [brittleDamageParam_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨by norm_num, fun hlt ↦ absurd hlt h⟩

/-- `brittleDamageParam critVal` is monotone in `val`. -/
theorem monotone_brittleDamageParam (critVal : ℝ) : Monotone (brittleDamageParam critVal) := by
  intro x y hxy; rw [brittleDamageParam_def, brittleDamageParam_def]
  split_ifs with hx hy hy
  · exact le_rfl
  · exact absurd (hx.trans_le hxy) hy
  · exact zero_le_one
  · exact le_rfl

/-- Griffith-peridynamic critical bond stretch $s_0 = \sqrt{\frac{5 \pi G_0}{9 E \delta}}$. -/
noncomputable def criticalBondStretch (G0 E delta : ℝ) : ℝ :=
  Real.sqrt ((5 * Real.pi * G0) / (9 * E * delta))
theorem criticalBondStretch_def (G0 E delta : ℝ) :
    criticalBondStretch G0 E delta = Real.sqrt ((5 * Real.pi * G0) / (9 * E * delta)) := rfl

/-- Strict positivity $s_0 > 0$ for $G_0 > 0$, $E > 0$, and $\delta > 0$. -/
theorem criticalBondStretch_pos {G0 E delta : ℝ} (hG0 : 0 < G0) (hE : 0 < E) (hdelta : 0 < delta) :
    0 < criticalBondStretch G0 E delta := by
  rw [criticalBondStretch_def, Real.sqrt_pos]; have := Real.pi_pos; positivity

/-- Exact inversion $G_0 = \frac{9 E \delta s_0^2}{5 \pi}$ for $G_0 > 0$, $E > 0$, $\delta > 0$. -/
theorem energyReleaseRate_eq_of_criticalBondStretch {G0 E delta : ℝ}
    (hG0 : 0 < G0) (hE : 0 < E) (hdelta : 0 < delta) :
    G0 = 9 * E * delta * (criticalBondStretch G0 E delta) ^ 2 / (5 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [criticalBondStretch_def, Real.sq_sqrt (by positivity)]
  have : 9 * E * delta ≠ 0 := by positivity
  have : 5 * Real.pi ≠ 0 := by positivity
  field_simp

/-- Quartering $\delta \mapsto \delta / 4$ doubles `criticalBondStretch`. -/
theorem criticalBondStretch_div_four_delta (G0 E delta : ℝ) :
    criticalBondStretch G0 E (delta / 4) = 2 * criticalBondStretch G0 E delta := by
  rw [criticalBondStretch_def, criticalBondStretch_def,
    show (5 * Real.pi * G0) / (9 * E * (delta / 4)) =
      4 * ((5 * Real.pi * G0) / (9 * E * delta)) by ring,
    Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Linear bond-damage degradation function $\omega_D(D) = 1 - D$. -/
noncomputable def linearDamageDegradation (d : ℝ) : ℝ := 1 - d
theorem linearDamageDegradation_def (d : ℝ) : linearDamageDegradation d = 1 - d := rfl
@[simp, grind =] theorem linearDamageDegradation_zero : linearDamageDegradation 0 = 1 := by
  simp [linearDamageDegradation_def]
@[simp, grind =] theorem linearDamageDegradation_one : linearDamageDegradation 1 = 0 := by
  simp [linearDamageDegradation_def]

/-- `linearDamageDegradation` satisfies `IsDamageDegradation` on $[0, 1]$. -/
theorem isDamageDegradation_linearDamageDegradation :
    IsDamageDegradation linearDamageDegradation :=
  ⟨fun _ _ _ _ hxy ↦ by rw [linearDamageDegradation_def, linearDamageDegradation_def]; linarith,
    linearDamageDegradation_zero, linearDamageDegradation_one⟩

/-- Plasticity-driven ductile bond damage parameter $D(\bar\epsilon^P)$, ramping linearly from $0$
at threshold equivalent plastic strain `epsTh` to $1$ at critical strain `epsCr`. -/
noncomputable def ductileDamageParam (epsTh epsCr epsP : ℝ) : ℝ :=
  if epsP ≤ epsTh then 0 else if epsP < epsCr then (epsP - epsTh) / (epsCr - epsTh) else 1
theorem ductileDamageParam_def (epsTh epsCr epsP : ℝ) : ductileDamageParam epsTh epsCr epsP =
    if epsP ≤ epsTh then 0 else if epsP < epsCr then (epsP - epsTh) / (epsCr - epsTh) else 1 := rfl
@[simp, grind =] theorem ductileDamageParam_left (epsTh epsCr : ℝ) :
    ductileDamageParam epsTh epsCr epsTh = 0 := by rw [ductileDamageParam_def, ite_eq_left le_rfl]
theorem ductileDamageParam_of_mem_Ioo {epsTh epsCr epsP : ℝ} (h : epsP ∈ Set.Ioo epsTh epsCr) :
    ductileDamageParam epsTh epsCr epsP = (epsP - epsTh) / (epsCr - epsTh) := by
  rw [ductileDamageParam_def, ite_eq_right (not_le.mpr h.1), ite_eq_left h.2]
theorem ductileDamageParam_right {epsTh epsCr : ℝ} (hThCr : epsTh < epsCr) :
    ductileDamageParam epsTh epsCr epsCr = 1 := by
  rw [ductileDamageParam_def, ite_eq_right (not_le.mpr hThCr), ite_eq_right (lt_irrefl epsCr)]

/-- Clamp representation `min 1 (max 0 ((epsP - epsTh) / (epsCr - epsTh)))` for `epsTh < epsCr`. -/
theorem ductileDamageParam_eq_min_max {epsTh epsCr : ℝ} (hThCr : epsTh < epsCr) (epsP : ℝ) :
    ductileDamageParam epsTh epsCr epsP = min 1 (max 0 ((epsP - epsTh) / (epsCr - epsTh))) := by
  have hden : 0 < epsCr - epsTh := sub_pos.mpr hThCr
  rw [ductileDamageParam_def]; split_ifs with hle hlt
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hden.le),
      min_eq_right zero_le_one]
  · rw [max_eq_right (div_nonneg (sub_nonneg.mpr (not_le.mp hle).le) hden.le),
      min_eq_right ((div_le_one hden).mpr (sub_le_sub_right hlt.le epsTh))]
  · have hq1 : 1 ≤ (epsP - epsTh) / (epsCr - epsTh) :=
      (one_le_div hden).mpr (sub_le_sub_right (not_lt.mp hlt) epsTh)
    rw [max_eq_right (zero_le_one.trans hq1), min_eq_left hq1]

/-- For `epsTh < epsCr`, `ductileDamageParam epsTh epsCr epsP` lies in $[0, 1]$ for all `epsP`. -/
theorem ductileDamageParam_mem_Icc {epsTh epsCr : ℝ} (hThCr : epsTh < epsCr) (epsP : ℝ) :
    ductileDamageParam epsTh epsCr epsP ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ductileDamageParam_eq_min_max hThCr]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- For `epsTh < epsCr`, `ductileDamageParam epsTh epsCr` is monotone on $\mathbb{R}$. -/
theorem monotone_ductileDamageParam {epsTh epsCr : ℝ} (hThCr : epsTh < epsCr) :
    Monotone (ductileDamageParam epsTh epsCr) := fun _ _ hxy ↦ by
  rw [ductileDamageParam_eq_min_max hThCr, ductileDamageParam_eq_min_max hThCr]
  exact min_le_min_left 1
    (max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hThCr).le))

/-- For `epsTh < epsCr`, `ductileDamageParam epsTh epsCr` is continuous on $\mathbb{R}$. -/
theorem continuous_ductileDamageParam {epsTh epsCr : ℝ} (hThCr : epsTh < epsCr) :
    Continuous (ductileDamageParam epsTh epsCr) := by
  rw [funext (ductileDamageParam_eq_min_max hThCr)]; fun_prop

/-- Exact undamaged characterization: `ductileDamageParam epsTh epsCr epsP = 0 ↔ epsP ≤ epsTh`. -/
theorem ductileDamageParam_eq_zero_iff {epsTh epsCr : ℝ} (hThCr : epsTh < epsCr) (epsP : ℝ) :
    ductileDamageParam epsTh epsCr epsP = 0 ↔ epsP ≤ epsTh := by
  have hden : 0 < epsCr - epsTh := sub_pos.mpr hThCr
  rw [ductileDamageParam_def]; split_ifs with hle hlt
  · exact ⟨fun _ ↦ hle, fun _ ↦ rfl⟩
  · exact ⟨fun hz ↦ absurd hz (div_pos (sub_pos.mpr (not_le.mp hle)) hden).ne',
      fun hle' ↦ absurd hle' hle⟩
  · exact ⟨by norm_num, fun hle' ↦ absurd hle' hle⟩

/-- Exact saturation characterization: `ductileDamageParam epsTh epsCr epsP = 1 ↔ epsCr ≤ epsP`. -/
theorem ductileDamageParam_eq_one_iff {epsTh epsCr : ℝ} (hThCr : epsTh < epsCr) (epsP : ℝ) :
    ductileDamageParam epsTh epsCr epsP = 1 ↔ epsCr ≤ epsP := by
  have hden : 0 < epsCr - epsTh := sub_pos.mpr hThCr
  rw [ductileDamageParam_def]; split_ifs with hle hlt
  · exact ⟨by norm_num, fun hge ↦ absurd (hThCr.trans_le hge) (not_lt.mpr hle)⟩
  · exact ⟨fun ho ↦ absurd ho ((div_lt_one hden).mpr (sub_lt_sub_right hlt epsTh)).ne,
      fun hge ↦ absurd hlt (not_lt.mpr hge)⟩
  · exact ⟨fun _ ↦ not_lt.mp hlt, fun _ ↦ rfl⟩

/-- Calibration check for the notched cylinder benchmark ($\bar\epsilon^P_{\mathrm{th}} = 0.1$,
$\bar\epsilon^P_{\mathrm{cr}} = 0.3$). -/
theorem ductileDamageParam_notchedCylinder_mem_Icc (epsP : ℝ) :
    ductileDamageParam (0.1 : ℝ) (0.3 : ℝ) epsP ∈ Set.Icc (0 : ℝ) 1 ∧
      ductileDamageParam (0.1 : ℝ) (0.3 : ℝ) (0.1 : ℝ) = 0 ∧
      ductileDamageParam (0.1 : ℝ) (0.3 : ℝ) (0.2 : ℝ) = 1 / 2 ∧
      ductileDamageParam (0.1 : ℝ) (0.3 : ℝ) (0.3 : ℝ) = 1 := by
  refine ⟨ductileDamageParam_mem_Icc (by norm_num) epsP, ductileDamageParam_left _ _, ?_,
    ductileDamageParam_right (by norm_num)⟩
  rw [ductileDamageParam_of_mem_Ioo ⟨by norm_num, by norm_num⟩]; norm_num

/-- Calibration check for the 6061-T6 aluminum tearing benchmark
($\bar\epsilon^P_{\mathrm{th}} = 0.23$, $\bar\epsilon^P_{\mathrm{cr}} = 0.27$). -/
theorem ductileDamageParam_tearingPlate_mem_Icc (epsP : ℝ) :
    ductileDamageParam (0.23 : ℝ) (0.27 : ℝ) epsP ∈ Set.Icc (0 : ℝ) 1 ∧
      ductileDamageParam (0.23 : ℝ) (0.27 : ℝ) (0.23 : ℝ) = 0 ∧
      ductileDamageParam (0.23 : ℝ) (0.27 : ℝ) (0.25 : ℝ) = 1 / 2 ∧
      ductileDamageParam (0.23 : ℝ) (0.27 : ℝ) (0.27 : ℝ) = 1 := by
  refine ⟨ductileDamageParam_mem_Icc (by norm_num) epsP, ductileDamageParam_left _ _, ?_,
    ductileDamageParam_right (by norm_num)⟩
  rw [ductileDamageParam_of_mem_Ioo ⟨by norm_num, by norm_num⟩]; norm_num

end BrittleAndDuctileDamage

/-! ### 5. Three-Point Gauss–Legendre Through-Thickness Quadrature -/

section GaussLegendreThreePoint

/-- Three-point Gauss–Legendre nodes $(0, -\sqrt{3 / 5}, \sqrt{3 / 5})$ on $[-1, 1]$. -/
noncomputable def gaussLegendre3Node : Fin 3 → ℝ := ![0, -Real.sqrt (3 / 5), Real.sqrt (3 / 5)]
theorem gaussLegendre3Node_def :
    gaussLegendre3Node = ![0, -Real.sqrt (3 / 5), Real.sqrt (3 / 5)] := rfl
@[simp, grind =] theorem gaussLegendre3Node_zero : gaussLegendre3Node 0 = 0 := rfl
@[simp, grind =] theorem gaussLegendre3Node_one : gaussLegendre3Node 1 = -Real.sqrt (3 / 5) := rfl
@[simp, grind =] theorem gaussLegendre3Node_two : gaussLegendre3Node 2 = Real.sqrt (3 / 5) := rfl

/-- Three-point Gauss–Legendre weights $(8 / 9, 5 / 9, 5 / 9)$ on $[-1, 1]$. -/
noncomputable def gaussLegendre3Weight : Fin 3 → ℝ := ![8 / 9, 5 / 9, 5 / 9]
theorem gaussLegendre3Weight_def : gaussLegendre3Weight = ![8 / 9, 5 / 9, 5 / 9] := rfl
@[simp, grind =] theorem gaussLegendre3Weight_zero : gaussLegendre3Weight 0 = 8 / 9 := rfl
@[simp, grind =] theorem gaussLegendre3Weight_one : gaussLegendre3Weight 1 = 5 / 9 := rfl
@[simp, grind =] theorem gaussLegendre3Weight_two : gaussLegendre3Weight 2 = 5 / 9 := rfl

/-- Three-point Gauss–Legendre quadrature functional $\sum_{I = 0}^{2} w^I g(\xi_3^I)$. -/
noncomputable def gaussLegendre3Quad (g : ℝ → ℝ) : ℝ :=
  ∑ I : Fin 3, gaussLegendre3Weight I * g (gaussLegendre3Node I)
theorem gaussLegendre3Quad_def (g : ℝ → ℝ) :
    gaussLegendre3Quad g = ∑ I : Fin 3, gaussLegendre3Weight I * g (gaussLegendre3Node I) := rfl
theorem gaussLegendre3Quad_expand (g : ℝ → ℝ) : gaussLegendre3Quad g =
    (8 / 9) * g 0 + (5 / 9) * g (-Real.sqrt (3 / 5)) + (5 / 9) * g (Real.sqrt (3 / 5)) := by
  rw [gaussLegendre3Quad_def, Fin.sum_univ_three]; simp [add_assoc]

/-- Every three-point Gauss–Legendre node lies strictly inside $(-1, 1)$. -/
theorem gaussLegendre3Node_mem_Ioo (I : Fin 3) : gaussLegendre3Node I ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hlt : Real.sqrt (3 / 5) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt (3 / 5) := Real.sqrt_pos.mpr (by norm_num)
  fin_cases I
  · simp only [Fin.zero_eta, gaussLegendre3Node_zero, Set.mem_Ioo]; norm_num
  · simp only [Fin.mk_one, gaussLegendre3Node_one, Set.mem_Ioo]; constructor <;> linarith
  · simp only [Fin.reduceFinMk, gaussLegendre3Node_two, Set.mem_Ioo]; constructor <;> linarith

/-- Every three-point Gauss–Legendre node lies in $[-1, 1]$. -/
theorem gaussLegendre3Node_mem_Icc (I : Fin 3) : gaussLegendre3Node I ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussLegendre3Node_mem_Ioo I)

/-- Strict positivity of all three Gauss–Legendre weights. -/
theorem gaussLegendre3Weight_pos (I : Fin 3) : 0 < gaussLegendre3Weight I := by
  fin_cases I <;> norm_num [gaussLegendre3Weight]

/-- Total weight sum $\sum_{I = 0}^{2} w^I = 2$ matching the length of $[-1, 1]$. -/
theorem sum_gaussLegendre3Weight : ∑ I : Fin 3, gaussLegendre3Weight I = 2 := by
  rw [Fin.sum_univ_three]; norm_num

theorem gaussLegendre3Quad_const_mul (c : ℝ) (g : ℝ → ℝ) :
    gaussLegendre3Quad (fun x ↦ c * g x) = c * gaussLegendre3Quad g := by
  rw [gaussLegendre3Quad_def, gaussLegendre3Quad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem gaussLegendre3Quad_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    gaussLegendre3Quad (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, gaussLegendre3Quad (f i) := by
  rw [gaussLegendre3Quad_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl

/-- Symmetry cancellation: `gaussLegendre3Quad` vanishes on every odd integrand. -/
theorem gaussLegendre3Quad_odd {g : ℝ → ℝ} (hodd : ∀ x, g (-x) = -g x) :
    gaussLegendre3Quad g = 0 := by
  have hg0 : g 0 = 0 := by have h0 := hodd 0; simp only [neg_zero] at h0; linarith
  rw [gaussLegendre3Quad_expand, hg0, hodd (Real.sqrt (3 / 5))]; ring

theorem gaussLegendre3Quad_const (c : ℝ) : gaussLegendre3Quad (fun _ ↦ c) = 2 * c := by
  rw [gaussLegendre3Quad_expand]; ring

/-- Monomial moments $m = 0, 1, 2, 3, 4, 5$ of `gaussLegendre3Quad`. -/
theorem gaussLegendre3Quad_pow_zero : gaussLegendre3Quad (fun x ↦ x ^ 0) = 2 := by
  simpa using gaussLegendre3Quad_const 1
theorem gaussLegendre3Quad_pow_one : gaussLegendre3Quad (fun x ↦ x ^ 1) = 0 :=
  gaussLegendre3Quad_odd fun x ↦ by ring
theorem gaussLegendre3Quad_pow_two : gaussLegendre3Quad (fun x ↦ x ^ 2) = 2 / 3 := by
  rw [gaussLegendre3Quad_expand, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
theorem gaussLegendre3Quad_pow_three : gaussLegendre3Quad (fun x ↦ x ^ 3) = 0 :=
  gaussLegendre3Quad_odd fun x ↦ by ring
theorem gaussLegendre3Quad_pow_four : gaussLegendre3Quad (fun x ↦ x ^ 4) = 2 / 5 := by
  have hsq : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt (3 / 5) ^ 4 = (Real.sqrt (3 / 5) ^ 2) ^ 2 := by ring
  rw [gaussLegendre3Quad_expand, show (-Real.sqrt (3 / 5)) ^ 4 = Real.sqrt (3 / 5) ^ 4 by ring,
    h4, hsq]; norm_num
theorem gaussLegendre3Quad_pow_five : gaussLegendre3Quad (fun x ↦ x ^ 5) = 0 :=
  gaussLegendre3Quad_odd fun x ↦ by ring

/-- Exact through-thickness rotational inertia factor for Kirchhoff–Love shells:
$\frac{\rho^{\mathrm{2D}}}{2} \sum_{I = 0}^{2} w^I \left(\frac{h}{2} \xi_3^I\right)^2 =
\frac{\rho^{\mathrm{2D}} h^2}{12}$. -/
theorem rotationalInertia_gaussLegendre3Quad (rho2D h : ℝ) :
    (rho2D / 2) * gaussLegendre3Quad (fun xi3 ↦ (h / 2 * xi3) ^ 2) = rho2D * h ^ 2 / 12 := by
  have hrew : (fun xi3 : ℝ ↦ (h / 2 * xi3) ^ 2) = fun xi3 ↦ (h ^ 2 / 4) * xi3 ^ 2 := by
    ext xi3; ring
  rw [hrew, gaussLegendre3Quad_const_mul, gaussLegendre3Quad_pow_two]; ring

/-- Monomial quadrature exactness on $[-1, 1]$ for all exponents $0 \le m \le 5$. -/
theorem gaussLegendre3Quad_pow_eq_integral {m : ℕ} (hm : m ≤ 5) :
    gaussLegendre3Quad (fun x ↦ x ^ m) = ∫ x in (-1 : ℝ)..1, x ^ m := by
  rw [integral_pow]
  interval_cases m
  · rw [gaussLegendre3Quad_pow_zero]; norm_num
  · rw [gaussLegendre3Quad_pow_one]; norm_num
  · rw [gaussLegendre3Quad_pow_two]; norm_num
  · rw [gaussLegendre3Quad_pow_three]; norm_num
  · rw [gaussLegendre3Quad_pow_four]; norm_num
  · rw [gaussLegendre3Quad_pow_five]; norm_num

/-- Three-point Gauss–Legendre polynomial exactness on $\mathbb{R}[X]$: every polynomial $P$ with
`P.natDegree ≤ 5` is integrated without error over $[-1, 1]$ by `gaussLegendre3Quad`. -/
theorem gaussLegendre3Quad_eval_eq_integral {P : ℝ[X]} (hP : P.natDegree ≤ 5) :
    gaussLegendre3Quad (fun x ↦ P.eval x) = ∫ x in (-1 : ℝ)..1, P.eval x := by
  have heval : (fun x : ℝ ↦ P.eval x) =
      fun x ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i :=
    funext P.eval_eq_sum_range
  rw [heval, gaussLegendre3Quad_sum, intervalIntegral.integral_finsetSum
    (fun i _ ↦ (by fun_prop : Continuous fun x : ℝ ↦ P.coeff i * x ^ i).intervalIntegrable (-1) 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ 5 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hP
  rw [gaussLegendre3Quad_const_mul, intervalIntegral.integral_const_mul,
    gaussLegendre3Quad_pow_eq_integral hi_le]

/-- Degree-guarded (`P.degree ≤ 5`) formulation of three-point Gauss–Legendre polynomial exactness
on $\mathbb{R}[X]$. -/
theorem gaussLegendre3Quad_eval_eq_integral_of_degree_le {P : ℝ[X]} (hP : P.degree ≤ 5) :
    gaussLegendre3Quad (fun x ↦ P.eval x) = ∫ x in (-1 : ℝ)..1, P.eval x :=
  gaussLegendre3Quad_eval_eq_integral (Polynomial.natDegree_le_of_degree_le hP)

/-- Sixth monomial quadrature evaluation: $\sum_I w^I (\xi_3^I)^6 = 6 / 25$. -/
theorem gaussLegendre3Quad_pow_six : gaussLegendre3Quad (fun x ↦ x ^ 6) = 6 / 25 := by
  have hsq : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt (3 / 5) ^ 6 = (Real.sqrt (3 / 5) ^ 2) ^ 3 := by ring
  rw [gaussLegendre3Quad_expand, show (-Real.sqrt (3 / 5)) ^ 6 = Real.sqrt (3 / 5) ^ 6 by ring,
    h6, hsq]; norm_num

private lemma integral_pow_six_neg_one_to_one : (∫ x in (-1 : ℝ)..1, x ^ 6) = 2 / 7 := by
  rw [integral_pow]; norm_num

/-- Degree-$6$ sharpness of three-point Gauss–Legendre quadrature:
`gaussLegendre3Quad (fun x ↦ x ^ 6) = 6 / 25`, `∫ x in (-1 : ℝ)..1, x ^ 6 = 2 / 7`, and
`gaussLegendre3Quad (fun x ↦ x ^ 6) ≠ ∫ x in (-1 : ℝ)..1, x ^ 6`. -/
theorem gaussLegendre3Quad_pow_six_sharp :
    gaussLegendre3Quad (fun x ↦ x ^ 6) = 6 / 25 ∧
      (∫ x in (-1 : ℝ)..1, x ^ 6) = 2 / 7 ∧
      gaussLegendre3Quad (fun x ↦ x ^ 6) ≠ ∫ x in (-1 : ℝ)..1, x ^ 6 := by
  refine ⟨gaussLegendre3Quad_pow_six, integral_pow_six_neg_one_to_one, ?_⟩
  rw [gaussLegendre3Quad_pow_six, integral_pow_six_neg_one_to_one]; norm_num

/-- Inequality form of degree-$6$ sharpness for `gaussLegendre3Quad`. -/
theorem gaussLegendre3Quad_pow_six_ne_integral :
    gaussLegendre3Quad (fun x ↦ x ^ 6) ≠ ∫ x in (-1 : ℝ)..1, x ^ 6 :=
  gaussLegendre3Quad_pow_six_sharp.2.2

end GaussLegendreThreePoint

end Papers.arxiv_2107_13062
