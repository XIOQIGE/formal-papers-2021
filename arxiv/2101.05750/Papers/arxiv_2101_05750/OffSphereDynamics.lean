module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, "$p$-adic dynamical systems
   of the function $a x^{-2}$", arXiv:2101.05750 (v1), https://arxiv.org/abs/2101.05750.
   Original paper copyright (c) 2021 U. A. Rozikov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2101_05750.Preliminaries

/-!
# Off-Sphere $p$-Adic Dynamics of $a x^{-2}$ and $a x^{-q}$

This module formalizes Subsection 2.1 (*Dynamics on $\mathbb{C}_p \setminus S_\alpha(0)$*) of
U. A. Rozikov, *"$p$-adic dynamical systems of the function $a x^{-2}$"*, arXiv:2101.05750v1,
under standard Lean axioms.

For $a \in \mathbb{C}_p \setminus \{0\}$ and invariant sphere radius $\alpha = |a|_p^{1/3}$, we
establish how $f(x) = a / x^2$ maps the sphere $S_\alpha(0)$, the punctured open ball
$U_\alpha(0) \setminus \{0\}$, and the exterior $\mathbb{C}_p \setminus V_\alpha(0)$; prove that
$f$ has no periodic points outside $S_\alpha(0)$; compute the even- and odd-iterate limits of the
sphere-radius sequence $r_n = \alpha^{1 - (-2)^n} r^{(-2)^n}$; prove the full asymptotic trichotomy
on $U_\alpha(0) \setminus \{0\}$, $S_\alpha(0)$, and $\mathbb{C}_p \setminus V_\alpha(0)$; and
extend the entire off-sphere dynamical classification to the general power map $f_q(x) = a / x^q$
for $q \ge 2$ together with universal $2$-periodicity on $\mathbb{C}_p \setminus \{0\}$ at $q = 1$.

## Main declarations

* `PadicComplex.mapsTo_invSqMap_sphere`, `PadicComplex.invSqMap_mem_compl_closedBall_of_mem_ball`,
  `PadicComplex.invSqMap_mem_ball_of_mem_compl_closedBall`: invariance of $S_\alpha(0)$ and mutual
  exchange of $U_\alpha(0) \setminus \{0\}$ and $\mathbb{C}_p \setminus V_\alpha(0)$.
* `PadicComplex.zpow_one_sub_neg_two_pow_mul_ne`,
  `PadicComplex.not_isPeriodicPt_invSqMap_of_not_mem_sphere`,
  `PadicComplex.mem_sphere_of_isPeriodicPt_invSqMap`: non-existence of periodic points outside
  $S_\alpha(0)$.
* `PadicComplex.sphereRadiusSeq`, `PadicComplex.iterate_invSqMap_mem_sphere_sphereRadiusSeq`,
  `PadicComplex.tendsto_sphereRadiusSeq_even_of_lt`,
  `PadicComplex.tendsto_sphereRadiusSeq_even_of_gt`,
  `PadicComplex.tendsto_sphereRadiusSeq_odd_of_lt`,
  `PadicComplex.tendsto_sphereRadiusSeq_odd_of_gt`: the sphere-radius route $r_n$ and its even/odd
  asymptotic trichotomies.
* `PadicComplex.tendsto_iterate_invSqMap_even_of_mem_ball`,
  `PadicComplex.tendsto_norm_iterate_invSqMap_odd_of_mem_ball`,
  `PadicComplex.iterate_invSqMap_mem_sphere`,
  `PadicComplex.tendsto_norm_iterate_invSqMap_even_of_mem_compl_closedBall`,
  `PadicComplex.tendsto_iterate_invSqMap_odd_of_mem_compl_closedBall`,
  `PadicComplex.offSphere_dynamics_trichotomy`: complete asymptotic dynamics on
  $U_\alpha(0) \setminus \{0\}$, $S_\alpha(0)$, and $\mathbb{C}_p \setminus V_\alpha(0)$.
* `PadicComplex.invPowMap`, `PadicComplex.powScaleRadius`,
  `PadicComplex.offSphere_dynamics_trichotomy_invPowMap`,
  `PadicComplex.isPeriodicPt_invPowMap_one_two`: generalization to $f_q(x) = a / x^q$ ($q \ge 2$)
  and $2$-periodicity for $q = 1$.

## Source correspondence

* Subsection 2.1 mapping lemma: `PadicComplex.mapsTo_invSqMap_sphere`,
  `PadicComplex.image_invSqMap_sphere_subset`,
  `PadicComplex.invSqMap_mem_compl_closedBall_of_mem_ball`,
  `PadicComplex.image_invSqMap_punctured_ball_subset`,
  `PadicComplex.invSqMap_mem_ball_of_mem_compl_closedBall`,
  `PadicComplex.invSqMap_ne_zero_of_mem_compl_closedBall`,
  `PadicComplex.image_invSqMap_compl_closedBall_subset`.
* Subsection 2.1 non-periodicity lemma and Equation ``:
  `PadicComplex.zpow_one_sub_neg_two_pow_mul_ne`,
  `PadicComplex.not_isPeriodicPt_invSqMap_of_not_mem_sphere`,
  `PadicComplex.mem_sphere_of_isPeriodicPt_invSqMap`.
* Subsection 2.1 sphere-radius sequence $r_n$ and even/odd limits:
  `PadicComplex.sphereRadiusSeq`, `PadicComplex.iterate_invSqMap_mem_sphere_sphereRadiusSeq`,
  `PadicComplex.tendsto_sphereRadiusSeq_even_of_lt`, `PadicComplex.sphereRadiusSeq_even_of_eq`,
  `PadicComplex.tendsto_sphereRadiusSeq_even_of_eq`,
  `PadicComplex.tendsto_sphereRadiusSeq_even_of_gt`,
  `PadicComplex.tendsto_sphereRadiusSeq_two_mul_add_one_of_lt`,
  `PadicComplex.tendsto_sphereRadiusSeq_odd_of_lt`,
  `PadicComplex.sphereRadiusSeq_two_mul_add_one_of_eq`,
  `PadicComplex.tendsto_sphereRadiusSeq_two_mul_add_one_of_eq`,
  `PadicComplex.tendsto_sphereRadiusSeq_odd_of_eq`,
  `PadicComplex.tendsto_sphereRadiusSeq_two_mul_add_one_of_gt`,
  `PadicComplex.tendsto_sphereRadiusSeq_odd_of_gt`.
* `` (asymptotic trichotomy of `invSqMap a`):
  `PadicComplex.tendsto_iterate_invSqMap_even_of_mem_ball`,
  `PadicComplex.tendsto_norm_iterate_invSqMap_two_mul_add_one_of_mem_ball`,
  `PadicComplex.tendsto_norm_iterate_invSqMap_odd_of_mem_ball`,
  `PadicComplex.iterate_invSqMap_mem_sphere`,
  `PadicComplex.tendsto_norm_iterate_invSqMap_even_of_mem_compl_closedBall`,
  `PadicComplex.tendsto_iterate_invSqMap_two_mul_add_one_of_mem_compl_closedBall`,
  `PadicComplex.tendsto_iterate_invSqMap_odd_of_mem_compl_closedBall`,
  `PadicComplex.offSphere_dynamics_trichotomy`.
* Subsection 2.1 concluding remark ($f_q(x) = a / x^q$): `PadicComplex.invPowMap`,
  `PadicComplex.powScaleRadius`, `PadicComplex.iterate_invPowMap`,
  `PadicComplex.norm_iterate_invPowMap`, `PadicComplex.offSphere_dynamics_trichotomy_invPowMap`,
  `PadicComplex.iterate_two_invPowMap_one`, `PadicComplex.isPeriodicPt_invPowMap_one_two`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_05750

namespace PadicComplex

/-! ### Shared real-sequence helpers for exponent `(-q) ^ n` -/

section RealRadiusHelpers

private noncomputable def genRadiusSeq (q : ℕ) (α r : ℝ) (n : ℕ) : ℝ :=
  α ^ (1 - (-q : ℤ) ^ n) * r ^ ((-q : ℤ) ^ n)

private lemma genRadiusSeq_eq_mul_div_zpow {q : ℕ} {α : ℝ} (hα : α ≠ 0) (r : ℝ) (n : ℕ) :
    genRadiusSeq q α r n = α * (r / α) ^ ((-q : ℤ) ^ n) := by
  dsimp only [genRadiusSeq]
  rw [zpow_sub₀ hα, zpow_one, div_zpow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    mul_comm ((α ^ ((-q : ℤ) ^ n))⁻¹)]

private lemma genRadiusSeq_even_eq {q : ℕ} {α : ℝ} (hα : α ≠ 0) (r : ℝ) (k : ℕ) :
    genRadiusSeq q α r (2 * k) = α * (r / α) ^ (q ^ (2 * k)) := by
  rw [genRadiusSeq_eq_mul_div_zpow hα]
  have hexp : (-q : ℤ) ^ (2 * k) = ((q ^ (2 * k) : ℕ) : ℤ) := by
    rw [pow_mul, pow_mul, neg_sq, Nat.cast_pow, Nat.cast_pow]
  rw [hexp, zpow_natCast]

private lemma genRadiusSeq_odd_eq {q : ℕ} {α : ℝ} (hα : α ≠ 0) (r : ℝ) (k : ℕ) :
    genRadiusSeq q α r (2 * k + 1) = α * (α / r) ^ (q ^ (2 * k + 1)) := by
  rw [genRadiusSeq_eq_mul_div_zpow hα]
  have hexp : (-q : ℤ) ^ (2 * k + 1) = -((q ^ (2 * k + 1) : ℕ) : ℤ) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_succ]
  rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, inv_div]

private lemma tendsto_pow_linear_atTop {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (ha : 1 ≤ a) :
    Filter.Tendsto (fun k : ℕ ↦ q ^ (a * k + b)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun k ↦ ?_) Filter.tendsto_id
  have h1 : k ≤ a * k + b := by nlinarith
  exact h1.trans (Nat.lt_pow_self (by omega : 1 < q)).le

private lemma tendsto_const_mul_pow_comp_zero {α c : ℝ} {u : ℕ → ℕ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k : ℕ ↦ α * c ^ u k) Filter.atTop (nhds 0) := by
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp hu).const_mul α

private lemma tendsto_const_mul_pow_comp_atTop {α c : ℝ} {u : ℕ → ℕ} (hα : 0 < α) (hc1 : 1 < c)
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k : ℕ ↦ α * c ^ u k) Filter.atTop Filter.atTop :=
  Filter.Tendsto.const_mul_atTop hα ((tendsto_pow_atTop_atTop_of_one_lt hc1).comp hu)

private lemma tendsto_genRadiusSeq_even_of_lt {q : ℕ} (hq : 2 ≤ q) {α r : ℝ} (hr : 0 < r)
    (hlt : r < α) :
    Filter.Tendsto (fun k : ℕ ↦ genRadiusSeq q α r (2 * k)) Filter.atTop (nhds 0) := by
  have hα : 0 < α := hr.trans hlt
  simp_rw [genRadiusSeq_even_eq hα.ne']
  exact tendsto_const_mul_pow_comp_zero (div_nonneg hr.le hα.le) ((div_lt_one hα).mpr hlt)
    (tendsto_pow_linear_atTop hq (a := 2) (b := 0) (by decide))

private lemma tendsto_genRadiusSeq_even_of_gt {q : ℕ} (hq : 2 ≤ q) {α r : ℝ} (hα : 0 < α)
    (hgt : α < r) :
    Filter.Tendsto (fun k : ℕ ↦ genRadiusSeq q α r (2 * k)) Filter.atTop Filter.atTop := by
  simp_rw [genRadiusSeq_even_eq hα.ne']
  exact tendsto_const_mul_pow_comp_atTop hα ((one_lt_div hα).mpr hgt)
    (tendsto_pow_linear_atTop hq (a := 2) (b := 0) (by decide))

private lemma tendsto_genRadiusSeq_two_mul_add_one_of_lt {q : ℕ} (hq : 2 ≤ q) {α r : ℝ}
    (hr : 0 < r) (hlt : r < α) :
    Filter.Tendsto (fun k : ℕ ↦ genRadiusSeq q α r (2 * k + 1)) Filter.atTop Filter.atTop := by
  have hα : 0 < α := hr.trans hlt
  simp_rw [genRadiusSeq_odd_eq hα.ne']
  exact tendsto_const_mul_pow_comp_atTop hα ((one_lt_div hr).mpr hlt)
    (tendsto_pow_linear_atTop hq (a := 2) (b := 1) (by decide))

private lemma tendsto_genRadiusSeq_two_mul_add_one_of_gt {q : ℕ} (hq : 2 ≤ q) {α r : ℝ}
    (hα : 0 < α) (hgt : α < r) :
    Filter.Tendsto (fun k : ℕ ↦ genRadiusSeq q α r (2 * k + 1)) Filter.atTop (nhds 0) := by
  have hr : 0 < r := hα.trans hgt
  simp_rw [genRadiusSeq_odd_eq hα.ne']
  exact tendsto_const_mul_pow_comp_zero (div_nonneg hα.le hr.le) ((div_lt_one hr).mpr hgt)
    (tendsto_pow_linear_atTop hq (a := 2) (b := 1) (by decide))

private lemma tendsto_two_mul_sub_one_of_two_mul_add_one {β : Type*} {g : ℕ → β} {l : Filter β}
    (h : Filter.Tendsto (fun k : ℕ ↦ g (2 * k + 1)) Filter.atTop l) :
    Filter.Tendsto (fun k : ℕ ↦ g (2 * k - 1)) Filter.atTop l := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  simpa only [show ∀ k : ℕ, 2 * (k + 1) - 1 = 2 * k + 1 by omega] using h

private lemma genRadiusSeq_ne_self_of_ne {q : ℕ} (hq : 2 ≤ q) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hne : r ≠ α) {m : ℕ} (hm : 1 ≤ m) :
    genRadiusSeq q α r m ≠ r := by
  rw [genRadiusSeq_eq_mul_div_zpow hα.ne']
  intro heq
  have hzpow : (r / α) ^ ((-q : ℤ) ^ m) = (r / α) ^ (1 : ℤ) := by
    rw [zpow_one, eq_div_iff hα.ne', mul_comm]
    exact heq
  have hexp : (-q : ℤ) ^ m = 1 :=
    (zpow_right_inj₀ (div_pos hr hα) (fun h1 ↦ hne ((div_eq_one_iff_eq hα.ne').mp h1))).mp hzpow
  have habs := congr_arg abs hexp
  rw [abs_pow, abs_neg, abs_of_nonneg (Nat.cast_nonneg q), abs_one] at habs
  have hge : (2 : ℤ) ≤ (q : ℤ) ^ m := by
    calc
      (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) hm
      _ ≤ (q : ℤ) ^ m := pow_le_pow_left₀ (by decide) (by exact_mod_cast hq) m
  omega

end RealRadiusHelpers

/-! ### Mapping of the invariant sphere, punctured open ball, and exterior -/

section MappingProperties

variable {p : ℕ} [Fact p.Prime]

/-- For `a ≠ 0`, the sphere `Metric.sphere 0 (scaleRadius a)` is invariant under `invSqMap a`. -/
theorem mapsTo_invSqMap_sphere {a : ℂ_[p]} (ha : a ≠ 0) :
    Set.MapsTo (invSqMap a)
      (Metric.sphere 0 (scaleRadius a)) (Metric.sphere 0 (scaleRadius a)) := by
  intro x hx
  have hnorm : ‖x‖ = scaleRadius a := by simpa using hx
  have hα : scaleRadius a ≠ 0 := (scaleRadius_pos ha).ne'
  simp only [mem_sphere_iff_norm, sub_zero, invSqMap_apply, norm_div, norm_pow, hnorm,
    ← scaleRadius_pow_three a]
  field_simp [hα]

/-- Set-image form of the invariance of `Metric.sphere 0 (scaleRadius a)` under `invSqMap a`. -/
theorem image_invSqMap_sphere_subset {a : ℂ_[p]} (ha : a ≠ 0) :
    invSqMap a '' Metric.sphere 0 (scaleRadius a) ⊆ Metric.sphere 0 (scaleRadius a) :=
  (mapsTo_invSqMap_sphere ha).image_subset

/-- Any nonzero point `x` inside `Metric.ball 0 (scaleRadius a)` is mapped by `invSqMap a`
(`a ≠ 0`) strictly outside `Metric.closedBall 0 (scaleRadius a)`. -/
theorem invSqMap_mem_compl_closedBall_of_mem_ball {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.ball (0 : ℂ_[p]) (scaleRadius a)) (hx0 : x ≠ 0) :
    invSqMap a x ∈ (Metric.closedBall (0 : ℂ_[p]) (scaleRadius a))ᶜ := by
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  have hlt : ‖x‖ < scaleRadius a := by simpa using hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hα_pos : 0 < scaleRadius a := scaleRadius_pos ha
  have hsq : ‖x‖ ^ 2 < (scaleRadius a) ^ 2 := pow_lt_pow_left₀ hlt hx_pos.le (by decide)
  rw [invSqMap_apply, norm_div, norm_pow, ← scaleRadius_pow_three a]
  calc
    scaleRadius a = (scaleRadius a) ^ 3 / (scaleRadius a) ^ 2 := by
      field_simp [hα_pos.ne']
    _ < (scaleRadius a) ^ 3 / ‖x‖ ^ 2 :=
      div_lt_div_of_pos_left (pow_pos hα_pos 3) (pow_pos hx_pos 2) hsq

/-- Set-image inclusion `invSqMap a '' (U_α(0) \ {0}) ⊆ (V_α(0))ᶜ` for `a ≠ 0`. -/
theorem image_invSqMap_punctured_ball_subset {a : ℂ_[p]} (ha : a ≠ 0) :
    invSqMap a '' (Metric.ball (0 : ℂ_[p]) (scaleRadius a) \ {0}) ⊆
      (Metric.closedBall (0 : ℂ_[p]) (scaleRadius a))ᶜ := by
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
  exact invSqMap_mem_compl_closedBall_of_mem_ball ha hx (by simpa using hx0)

/-- Every point `x` outside `Metric.closedBall 0 (scaleRadius a)` is mapped by `invSqMap a`
(`a ≠ 0`) into `Metric.ball 0 (scaleRadius a)`. -/
theorem invSqMap_mem_ball_of_mem_compl_closedBall {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ (Metric.closedBall (0 : ℂ_[p]) (scaleRadius a))ᶜ) :
    invSqMap a x ∈ Metric.ball (0 : ℂ_[p]) (scaleRadius a) := by
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp only [Metric.mem_ball, dist_zero_right]
  have hα_pos : 0 < scaleRadius a := scaleRadius_pos ha
  have hx_pos : 0 < ‖x‖ := hα_pos.trans hx
  have hsq : (scaleRadius a) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx hα_pos.le (by decide)
  rw [invSqMap_apply, norm_div, norm_pow, ← scaleRadius_pow_three a]
  calc
    (scaleRadius a) ^ 3 / ‖x‖ ^ 2 < (scaleRadius a) ^ 3 / (scaleRadius a) ^ 2 :=
      div_lt_div_of_pos_left (pow_pos hα_pos 3) (pow_pos hα_pos 2) hsq
    _ = scaleRadius a := by field_simp [hα_pos.ne']

/-- Every point `x` outside `Metric.closedBall 0 (scaleRadius a)` has nonzero image under
`invSqMap a` (`a ≠ 0`). -/
theorem invSqMap_ne_zero_of_mem_compl_closedBall {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ (Metric.closedBall (0 : ℂ_[p]) (scaleRadius a))ᶜ) :
    invSqMap a x ≠ 0 := by
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact invSqMap_ne_zero ha (norm_ne_zero_iff.mp ((scaleRadius_pos ha).trans hx).ne')

/-- Set-image inclusion `invSqMap a '' (V_α(0))ᶜ ⊆ U_α(0)` for `a ≠ 0`. -/
theorem image_invSqMap_compl_closedBall_subset {a : ℂ_[p]} (ha : a ≠ 0) :
    invSqMap a '' (Metric.closedBall (0 : ℂ_[p]) (scaleRadius a))ᶜ ⊆
      Metric.ball (0 : ℂ_[p]) (scaleRadius a) := by
  rintro _ ⟨x, hx, rfl⟩
  exact invSqMap_mem_ball_of_mem_compl_closedBall ha hx

end MappingProperties

/-! ### Non-existence of periodic points outside $S_\alpha(0)$ -/

section NoOffSpherePeriodicPoints

/-- For `0 < α`, `0 < r`, `r ≠ α`, and `1 ≤ m`, `α ^ (1 - (-2) ^ m) * r ^ ((-2) ^ m) ≠ r`. -/
theorem zpow_one_sub_neg_two_pow_mul_ne {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (hne : r ≠ α)
    {m : ℕ} (hm : 1 ≤ m) :
    α ^ (1 - (-2 : ℤ) ^ m) * r ^ ((-2 : ℤ) ^ m) ≠ r :=
  genRadiusSeq_ne_self_of_ne (q := 2) (by decide) hα hr hne hm

variable {p : ℕ} [Fact p.Prime]

/-- For `a ≠ 0`, `invSqMap a` has no nonzero periodic point of period `m ≥ 1` outside the sphere
`Metric.sphere 0 (scaleRadius a)`. -/
theorem not_isPeriodicPt_invSqMap_of_not_mem_sphere {a x : ℂ_[p]} (ha : a ≠ 0) (hx0 : x ≠ 0)
    (hx : x ∉ Metric.sphere (0 : ℂ_[p]) (scaleRadius a)) {m : ℕ} (hm : 1 ≤ m) :
    ¬ Function.IsPeriodicPt (invSqMap a) m x := by
  intro hper
  have hnorm_ne : ‖x‖ ≠ scaleRadius a := by simpa using hx
  have hnorm_eq : ‖(invSqMap a)^[m] x‖ = ‖x‖ := congr_arg norm hper.eq
  rw [norm_iterate_invSqMap ha (norm_pos_iff.mpr hx0) (by simp) m] at hnorm_eq
  exact zpow_one_sub_neg_two_pow_mul_ne (scaleRadius_pos ha) (norm_pos_iff.mpr hx0)
    hnorm_ne hm hnorm_eq

/-- Every nonzero periodic point of `invSqMap a` (`a ≠ 0`) of period `m ≥ 1` lies on
`Metric.sphere 0 (scaleRadius a)`. -/
theorem mem_sphere_of_isPeriodicPt_invSqMap {a x : ℂ_[p]} (ha : a ≠ 0) (hx0 : x ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hper : Function.IsPeriodicPt (invSqMap a) m x) :
    x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) := by
  by_contra hx
  exact not_isPeriodicPt_invSqMap_of_not_mem_sphere ha hx0 hx hm hper

end NoOffSpherePeriodicPoints

/-! ### Sphere-radius trajectory $r_n$ and even/odd limit trichotomies -/

section SphereRadiusTrajectory

/-- The sequence of sphere radii $r_n = \alpha^{1 - (-2)^n} r^{(-2)^n}$ along an orbit starting on
$S_r(0)$. -/
noncomputable def sphereRadiusSeq (α r : ℝ) (n : ℕ) : ℝ :=
  α ^ (1 - (-2 : ℤ) ^ n) * r ^ ((-2 : ℤ) ^ n)

/-- Function-level unfolding of `sphereRadiusSeq α r`. -/
theorem sphereRadiusSeq_def (α r : ℝ) :
    sphereRadiusSeq α r = fun n ↦ α ^ (1 - (-2 : ℤ) ^ n) * r ^ ((-2 : ℤ) ^ n) := rfl

@[grind =]
theorem sphereRadiusSeq_apply (α r : ℝ) (n : ℕ) :
    sphereRadiusSeq α r n = α ^ (1 - (-2 : ℤ) ^ n) * r ^ ((-2 : ℤ) ^ n) := rfl

@[simp, grind =]
theorem sphereRadiusSeq_zero (α r : ℝ) : sphereRadiusSeq α r 0 = r := by
  simp [sphereRadiusSeq_apply]

@[simp, grind =]
theorem sphereRadiusSeq_self {α : ℝ} (hα : 0 < α) (n : ℕ) : sphereRadiusSeq α α n = α := by
  rw [sphereRadiusSeq_apply, ← zpow_add₀ hα.ne', sub_add_cancel, zpow_one]

/-- Route of spheres: if `a ≠ 0`, `0 < r`, and `x ∈ Metric.sphere 0 r`, then `(invSqMap a)^[n] x`
lies on `Metric.sphere 0 (sphereRadiusSeq (scaleRadius a) r n)`. -/
theorem iterate_invSqMap_mem_sphere_sphereRadiusSeq {p : ℕ} [Fact p.Prime] {a x : ℂ_[p]} {r : ℝ}
    (ha : a ≠ 0) (hr : 0 < r) (hx : x ∈ Metric.sphere (0 : ℂ_[p]) r) (n : ℕ) :
    (invSqMap a)^[n] x ∈ Metric.sphere (0 : ℂ_[p]) (sphereRadiusSeq (scaleRadius a) r n) := by
  simp [sphereRadiusSeq_apply, norm_iterate_invSqMap ha hr hx n]

/-- Even-iterate sphere-radius limit for `0 < r < α`: `sphereRadiusSeq α r (2 * k) → 0`. -/
theorem tendsto_sphereRadiusSeq_even_of_lt {α r : ℝ} (hr : 0 < r) (hlt : r < α) :
    Filter.Tendsto (fun k : ℕ ↦ sphereRadiusSeq α r (2 * k)) Filter.atTop (nhds 0) :=
  tendsto_genRadiusSeq_even_of_lt (q := 2) (by decide) hr hlt

/-- Even-iterate sphere-radius constancy for `r = α > 0`: `sphereRadiusSeq α r (2 * k) = α`. -/
theorem sphereRadiusSeq_even_of_eq {α r : ℝ} (hα : 0 < α) (heq : r = α) (k : ℕ) :
    sphereRadiusSeq α r (2 * k) = α := heq ▸ sphereRadiusSeq_self hα (2 * k)

/-- Even-iterate sphere-radius limit for `r = α > 0`: `sphereRadiusSeq α r (2 * k) → α`. -/
theorem tendsto_sphereRadiusSeq_even_of_eq {α r : ℝ} (hα : 0 < α) (heq : r = α) :
    Filter.Tendsto (fun k : ℕ ↦ sphereRadiusSeq α r (2 * k)) Filter.atTop (nhds α) := by
  simp_rw [sphereRadiusSeq_even_of_eq hα heq]; exact tendsto_const_nhds

/-- Even-iterate sphere-radius divergence (`0 < α < r`): `sphereRadiusSeq α r (2 * k) → +∞`. -/
theorem tendsto_sphereRadiusSeq_even_of_gt {α r : ℝ} (hα : 0 < α) (hgt : α < r) :
    Filter.Tendsto (fun k : ℕ ↦ sphereRadiusSeq α r (2 * k)) Filter.atTop Filter.atTop :=
  tendsto_genRadiusSeq_even_of_gt (q := 2) (by decide) hα hgt

/-- Odd-iterate (`2 * k + 1`) divergence (`0 < r < α`): `sphereRadiusSeq α r (2 * k + 1) → +∞`. -/
theorem tendsto_sphereRadiusSeq_two_mul_add_one_of_lt {α r : ℝ} (hr : 0 < r) (hlt : r < α) :
    Filter.Tendsto (fun k : ℕ ↦ sphereRadiusSeq α r (2 * k + 1)) Filter.atTop Filter.atTop :=
  tendsto_genRadiusSeq_two_mul_add_one_of_lt (q := 2) (by decide) hr hlt

/-- Odd-iterate (`2 * k - 1`) divergence (`0 < r < α`): `sphereRadiusSeq α r (2 * k - 1) → +∞`. -/
theorem tendsto_sphereRadiusSeq_odd_of_lt {α r : ℝ} (hr : 0 < r) (hlt : r < α) :
    Filter.Tendsto (fun k : ℕ ↦ sphereRadiusSeq α r (2 * k - 1)) Filter.atTop Filter.atTop :=
  tendsto_two_mul_sub_one_of_two_mul_add_one (tendsto_sphereRadiusSeq_two_mul_add_one_of_lt hr hlt)

/-- Odd-iterate (`2 * k + 1`) constancy (`r = α > 0`): `sphereRadiusSeq α r (2 * k + 1) = α`. -/
theorem sphereRadiusSeq_two_mul_add_one_of_eq {α r : ℝ} (hα : 0 < α) (heq : r = α) (k : ℕ) :
    sphereRadiusSeq α r (2 * k + 1) = α := heq ▸ sphereRadiusSeq_self hα (2 * k + 1)

/-- Odd-iterate (`2 * k + 1`) limit (`r = α > 0`): `sphereRadiusSeq α r (2 * k + 1) → α`. -/
theorem tendsto_sphereRadiusSeq_two_mul_add_one_of_eq {α r : ℝ} (hα : 0 < α) (heq : r = α) :
    Filter.Tendsto (fun k : ℕ ↦ sphereRadiusSeq α r (2 * k + 1)) Filter.atTop (nhds α) := by
  simp_rw [sphereRadiusSeq_two_mul_add_one_of_eq hα heq]; exact tendsto_const_nhds

/-- Odd-iterate (`2 * k - 1`) limit (`r = α > 0`): `sphereRadiusSeq α r (2 * k - 1) → α`. -/
theorem tendsto_sphereRadiusSeq_odd_of_eq {α r : ℝ} (hα : 0 < α) (heq : r = α) :
    Filter.Tendsto (fun k : ℕ ↦ sphereRadiusSeq α r (2 * k - 1)) Filter.atTop (nhds α) :=
  tendsto_two_mul_sub_one_of_two_mul_add_one (tendsto_sphereRadiusSeq_two_mul_add_one_of_eq hα heq)

/-- Odd-iterate (`2 * k + 1`) limit (`0 < α < r`): `sphereRadiusSeq α r (2 * k + 1) → 0`. -/
theorem tendsto_sphereRadiusSeq_two_mul_add_one_of_gt {α r : ℝ} (hα : 0 < α) (hgt : α < r) :
    Filter.Tendsto (fun k : ℕ ↦ sphereRadiusSeq α r (2 * k + 1)) Filter.atTop (nhds 0) :=
  tendsto_genRadiusSeq_two_mul_add_one_of_gt (q := 2) (by decide) hα hgt

/-- Odd-iterate (`2 * k - 1`) limit (`0 < α < r`): `sphereRadiusSeq α r (2 * k - 1) → 0`. -/
theorem tendsto_sphereRadiusSeq_odd_of_gt {α r : ℝ} (hα : 0 < α) (hgt : α < r) :
    Filter.Tendsto (fun k : ℕ ↦ sphereRadiusSeq α r (2 * k - 1)) Filter.atTop (nhds 0) :=
  tendsto_two_mul_sub_one_of_two_mul_add_one (tendsto_sphereRadiusSeq_two_mul_add_one_of_gt hα hgt)

end SphereRadiusTrajectory

/-! ### Asymptotic trichotomy of `invSqMap a` outside and on $S_\alpha(0)$ -/

section OffSphereTrichotomy

variable {p : ℕ} [Fact p.Prime]

/-- For `a ≠ 0` and any nonzero `x ∈ Metric.ball 0 (scaleRadius a)`, the even iterates
`(invSqMap a)^[2 * k] x` converge to `0` as `k → ∞`. -/
theorem tendsto_iterate_invSqMap_even_of_mem_ball {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.ball (0 : ℂ_[p]) (scaleRadius a)) (hx0 : x ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ (invSqMap a)^[2 * k] x) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  simp_rw [norm_iterate_invSqMap (x := x) ha hr (by simp), ← sphereRadiusSeq_apply]
  exact tendsto_sphereRadiusSeq_even_of_lt hr (by simpa using hx)

/-- For `a ≠ 0` and any nonzero `x ∈ Metric.ball 0 (scaleRadius a)`, the odd-iterate norms
`‖(invSqMap a)^[2 * k + 1] x‖` diverge to `+∞` as `k → ∞`. -/
theorem tendsto_norm_iterate_invSqMap_two_mul_add_one_of_mem_ball {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.ball (0 : ℂ_[p]) (scaleRadius a)) (hx0 : x ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ ‖(invSqMap a)^[2 * k + 1] x‖) Filter.atTop Filter.atTop := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  simp_rw [norm_iterate_invSqMap (x := x) ha hr (by simp), ← sphereRadiusSeq_apply]
  exact tendsto_sphereRadiusSeq_two_mul_add_one_of_lt hr (by simpa using hx)

/-- For `a ≠ 0` and any nonzero `x ∈ Metric.ball 0 (scaleRadius a)`, the odd-iterate norms
`‖(invSqMap a)^[2 * k - 1] x‖` diverge to `+∞` as `k → ∞`. -/
theorem tendsto_norm_iterate_invSqMap_odd_of_mem_ball {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.ball (0 : ℂ_[p]) (scaleRadius a)) (hx0 : x ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ ‖(invSqMap a)^[2 * k - 1] x‖) Filter.atTop Filter.atTop :=
  tendsto_two_mul_sub_one_of_two_mul_add_one (g := fun n ↦ ‖(invSqMap a)^[n] x‖)
    (tendsto_norm_iterate_invSqMap_two_mul_add_one_of_mem_ball ha hx hx0)

/-- For `a ≠ 0` and `x ∈ Metric.sphere 0 (scaleRadius a)`, every iterate `(invSqMap a)^[n] x`
remains in `Metric.sphere 0 (scaleRadius a)`. -/
theorem iterate_invSqMap_mem_sphere {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a)) (n : ℕ) :
    (invSqMap a)^[n] x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) :=
  (mapsTo_invSqMap_sphere ha).iterate n hx

/-- For `a ≠ 0` and `x ∈ (Metric.closedBall 0 (scaleRadius a))ᶜ`, the even-iterate norms
`‖(invSqMap a)^[2 * k] x‖` diverge to `+∞` as `k → ∞`. -/
theorem tendsto_norm_iterate_invSqMap_even_of_mem_compl_closedBall {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ (Metric.closedBall (0 : ℂ_[p]) (scaleRadius a))ᶜ) :
    Filter.Tendsto (fun k : ℕ ↦ ‖(invSqMap a)^[2 * k] x‖) Filter.atTop Filter.atTop := by
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hα : 0 < scaleRadius a := scaleRadius_pos ha
  simp_rw [norm_iterate_invSqMap (x := x) ha (hα.trans hx) (by simp), ← sphereRadiusSeq_apply]
  exact tendsto_sphereRadiusSeq_even_of_gt hα hx

/-- For `a ≠ 0` and `x ∈ (Metric.closedBall 0 (scaleRadius a))ᶜ`, the odd iterates
`(invSqMap a)^[2 * k + 1] x` converge to `0` as `k → ∞`. -/
theorem tendsto_iterate_invSqMap_two_mul_add_one_of_mem_compl_closedBall {a x : ℂ_[p]}
    (ha : a ≠ 0) (hx : x ∈ (Metric.closedBall (0 : ℂ_[p]) (scaleRadius a))ᶜ) :
    Filter.Tendsto (fun k : ℕ ↦ (invSqMap a)^[2 * k + 1] x) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hα : 0 < scaleRadius a := scaleRadius_pos ha
  simp_rw [norm_iterate_invSqMap (x := x) ha (hα.trans hx) (by simp), ← sphereRadiusSeq_apply]
  exact tendsto_sphereRadiusSeq_two_mul_add_one_of_gt hα hx

/-- For `a ≠ 0` and `x ∈ (Metric.closedBall 0 (scaleRadius a))ᶜ`, the odd iterates
`(invSqMap a)^[2 * k - 1] x` converge to `0` as `k → ∞`. -/
theorem tendsto_iterate_invSqMap_odd_of_mem_compl_closedBall {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ (Metric.closedBall (0 : ℂ_[p]) (scaleRadius a))ᶜ) :
    Filter.Tendsto (fun k : ℕ ↦ (invSqMap a)^[2 * k - 1] x) Filter.atTop (nhds 0) :=
  tendsto_two_mul_sub_one_of_two_mul_add_one (g := fun n ↦ (invSqMap a)^[n] x)
    (tendsto_iterate_invSqMap_two_mul_add_one_of_mem_compl_closedBall ha hx)

/-- Complete asymptotic trichotomy for `invSqMap a` (`a ≠ 0`) across the punctured open ball
`U_α(0) \ {0}`, the invariant sphere `S_α(0)`, and the exterior `(V_α(0))ᶜ`. -/
theorem offSphere_dynamics_trichotomy {a : ℂ_[p]} (ha : a ≠ 0) :
    (∀ x ∈ Metric.ball (0 : ℂ_[p]) (scaleRadius a), x ≠ 0 →
      Filter.Tendsto (fun k : ℕ ↦ (invSqMap a)^[2 * k] x) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ ‖(invSqMap a)^[2 * k - 1] x‖) Filter.atTop Filter.atTop) ∧
    (∀ x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a), ∀ n : ℕ,
      (invSqMap a)^[n] x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a)) ∧
    (∀ x ∈ (Metric.closedBall (0 : ℂ_[p]) (scaleRadius a))ᶜ,
      Filter.Tendsto (fun k : ℕ ↦ ‖(invSqMap a)^[2 * k] x‖) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun k : ℕ ↦ (invSqMap a)^[2 * k - 1] x) Filter.atTop (nhds 0)) :=
  ⟨fun _ hx hx0 ↦ ⟨tendsto_iterate_invSqMap_even_of_mem_ball ha hx hx0,
      tendsto_norm_iterate_invSqMap_odd_of_mem_ball ha hx hx0⟩,
    fun _ hx n ↦ iterate_invSqMap_mem_sphere ha hx n,
    fun _ hx ↦ ⟨tendsto_norm_iterate_invSqMap_even_of_mem_compl_closedBall ha hx,
      tendsto_iterate_invSqMap_odd_of_mem_compl_closedBall ha hx⟩⟩

end OffSphereTrichotomy

/-! ### Generalization to $f_q(x) = a / x^q$ for $q \ge 2$ and $2$-periodicity at $q = 1$ -/

section GeneralPowerMap

/-- Divisibility `(q + 1) ∣ 1 - (-q) ^ n` in `ℤ` for all `q n : ℕ`. -/
private lemma natCast_add_one_dvd_one_sub_neg_pow (q n : ℕ) :
    ((q : ℤ) + 1) ∣ 1 - (-q : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + (-q : ℤ) ^ n, ?_⟩
    rw [pow_succ]
    linear_combination hk

private lemma ediv_natCast_add_one_one_sub_neg_pow_succ (q n : ℕ) :
    (1 - (-q : ℤ) ^ (n + 1)) / ((q : ℤ) + 1) =
      (1 - (-q : ℤ) ^ n) / ((q : ℤ) + 1) + (-q : ℤ) ^ n := by
  have hq1 : ((q : ℤ) + 1) ≠ 0 := by omega
  obtain ⟨k, hk⟩ := natCast_add_one_dvd_one_sub_neg_pow q n
  have hsucc : 1 - (-q : ℤ) ^ (n + 1) = ((q : ℤ) + 1) * (k + (-q : ℤ) ^ n) := by
    rw [pow_succ]
    linear_combination hk
  rw [hk, hsucc, Int.mul_ediv_cancel_left _ hq1, Int.mul_ediv_cancel_left _ hq1]

variable {p : ℕ} [Fact p.Prime]

/-- The general negative-power rational map $f_q(x) = a / x^q$ on `ℂ_[p]`. -/
noncomputable def invPowMap (a : ℂ_[p]) (q : ℕ) (x : ℂ_[p]) : ℂ_[p] := a / x ^ q

/-- Function-level unfolding of `invPowMap a q`. -/
theorem invPowMap_def (a : ℂ_[p]) (q : ℕ) : invPowMap a q = fun x ↦ a / x ^ q := rfl

@[simp, grind =]
theorem invPowMap_apply (a : ℂ_[p]) (q : ℕ) (x : ℂ_[p]) : invPowMap a q x = a / x ^ q := rfl

@[simp]
theorem invPowMap_two (a : ℂ_[p]) : invPowMap a 2 = invSqMap a := by
  ext x
  rw [invPowMap_apply, invSqMap_apply]

/-- For `a ≠ 0` and `x ≠ 0`, `invPowMap a q x` is nonzero. -/
theorem invPowMap_ne_zero {a x : ℂ_[p]} (ha : a ≠ 0) (hx0 : x ≠ 0) (q : ℕ) :
    invPowMap a q x ≠ 0 :=
  div_ne_zero ha (pow_ne_zero q hx0)

/-- The invariant sphere radius $\alpha_q = |a|_p^{1 / (q + 1)}$ for `invPowMap a q`. -/
noncomputable def powScaleRadius (a : ℂ_[p]) (q : ℕ) : ℝ :=
  ‖a‖ ^ ((1 : ℝ) / ((q : ℝ) + 1))

/-- Function-level unfolding of `powScaleRadius`. -/
theorem powScaleRadius_def (a : ℂ_[p]) :
    powScaleRadius a = fun q : ℕ ↦ ‖a‖ ^ ((1 : ℝ) / ((q : ℝ) + 1)) := rfl

@[grind =]
theorem powScaleRadius_apply (a : ℂ_[p]) (q : ℕ) :
    powScaleRadius a q = ‖a‖ ^ ((1 : ℝ) / ((q : ℝ) + 1)) := rfl

@[simp]
theorem powScaleRadius_two (a : ℂ_[p]) : powScaleRadius a 2 = scaleRadius a := by
  rw [powScaleRadius_apply, scaleRadius_def]
  norm_num

/-- For nonzero `a : ℂ_[p]`, `powScaleRadius a q` is strictly positive. -/
theorem powScaleRadius_pos {a : ℂ_[p]} (ha : a ≠ 0) (q : ℕ) : 0 < powScaleRadius a q :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _

/-- Raising `powScaleRadius a q` to the `(q + 1)`-th power recovers `‖a‖`. -/
theorem powScaleRadius_pow_succ (a : ℂ_[p]) (q : ℕ) :
    (powScaleRadius a q) ^ (q + 1) = ‖a‖ := by
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  rw [powScaleRadius_apply, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg a), Nat.cast_add,
    Nat.cast_one, one_div_mul_cancel hq1, Real.rpow_one]

/-- Explicit closed-form formula for the $n$-fold iterate of `invPowMap a q` on `ℂ_[p] \ {0}`. -/
theorem iterate_invPowMap {a x : ℂ_[p]} {q : ℕ} (ha : a ≠ 0) (hx0 : x ≠ 0) (n : ℕ) :
    (invPowMap a q)^[n] x =
      a ^ ((1 - (-q : ℤ) ^ n) / ((q : ℤ) + 1)) * x ^ ((-q : ℤ) ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (invPowMap_ne_zero ha hx0 q), invPowMap_apply, div_zpow,
      div_eq_mul_inv, ← mul_assoc, ← zpow_add₀ ha, ediv_natCast_add_one_one_sub_neg_pow_succ]
    congr 1
    rw [← zpow_natCast x q, ← zpow_mul, ← zpow_neg, pow_succ]
    congr 1
    ring

/-- Norm of the $n$-fold iterate of `invPowMap a q` (`a ≠ 0`) on `Metric.sphere 0 r` (`r > 0`). -/
theorem norm_iterate_invPowMap {a x : ℂ_[p]} {q : ℕ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r)
    (hx : x ∈ Metric.sphere (0 : ℂ_[p]) r) (n : ℕ) :
    ‖(invPowMap a q)^[n] x‖ =
      (powScaleRadius a q) ^ (1 - (-q : ℤ) ^ n) * r ^ ((-q : ℤ) ^ n) := by
  have hnorm : ‖x‖ = r := by simpa using hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ hr.ne')
  rw [iterate_invPowMap ha hx0 n, norm_mul, norm_zpow, norm_zpow, hnorm]
  congr 1
  obtain ⟨k, hk⟩ := natCast_add_one_dvd_one_sub_neg_pow q n
  have hq1 : ((q : ℤ) + 1) ≠ 0 := by omega
  rw [hk, Int.mul_ediv_cancel_left _ hq1, ← powScaleRadius_pow_succ a q,
    ← zpow_natCast (powScaleRadius a q) (q + 1), ← zpow_mul, Nat.cast_add, Nat.cast_one]

/-- For `2 ≤ q`, `a ≠ 0`, and any nonzero `x ∈ Metric.ball 0 (powScaleRadius a q)`, the even
iterates `(invPowMap a q)^[2 * k] x` converge to `0` as `k → ∞`. -/
theorem tendsto_iterate_invPowMap_even_of_mem_ball {a x : ℂ_[p]} {q : ℕ} (hq : 2 ≤ q) (ha : a ≠ 0)
    (hx : x ∈ Metric.ball (0 : ℂ_[p]) (powScaleRadius a q)) (hx0 : x ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ (invPowMap a q)^[2 * k] x) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  simp_rw [norm_iterate_invPowMap (x := x) ha hr (by simp)]
  exact tendsto_genRadiusSeq_even_of_lt hq hr (by simpa using hx)

/-- For `2 ≤ q`, `a ≠ 0`, and any nonzero `x ∈ Metric.ball 0 (powScaleRadius a q)`, the odd-iterate
norms `‖(invPowMap a q)^[2 * k + 1] x‖` diverge to `+∞` as `k → ∞`. -/
theorem tendsto_norm_iterate_invPowMap_two_mul_add_one_of_mem_ball {a x : ℂ_[p]} {q : ℕ}
    (hq : 2 ≤ q) (ha : a ≠ 0) (hx : x ∈ Metric.ball (0 : ℂ_[p]) (powScaleRadius a q))
    (hx0 : x ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ ‖(invPowMap a q)^[2 * k + 1] x‖) Filter.atTop Filter.atTop := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  simp_rw [norm_iterate_invPowMap (x := x) ha hr (by simp)]
  exact tendsto_genRadiusSeq_two_mul_add_one_of_lt hq hr (by simpa using hx)

/-- For `2 ≤ q`, `a ≠ 0`, and any nonzero `x ∈ Metric.ball 0 (powScaleRadius a q)`, the odd-iterate
norms `‖(invPowMap a q)^[2 * k - 1] x‖` diverge to `+∞` as `k → ∞`. -/
theorem tendsto_norm_iterate_invPowMap_odd_of_mem_ball {a x : ℂ_[p]} {q : ℕ} (hq : 2 ≤ q)
    (ha : a ≠ 0) (hx : x ∈ Metric.ball (0 : ℂ_[p]) (powScaleRadius a q)) (hx0 : x ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ ‖(invPowMap a q)^[2 * k - 1] x‖) Filter.atTop Filter.atTop :=
  tendsto_two_mul_sub_one_of_two_mul_add_one (g := fun n ↦ ‖(invPowMap a q)^[n] x‖)
    (tendsto_norm_iterate_invPowMap_two_mul_add_one_of_mem_ball hq ha hx hx0)

/-- For `a ≠ 0` and `x ∈ Metric.sphere 0 (powScaleRadius a q)`, every iterate
`(invPowMap a q)^[n] x` remains in `Metric.sphere 0 (powScaleRadius a q)`. -/
theorem iterate_invPowMap_mem_sphere {a x : ℂ_[p]} {q : ℕ} (ha : a ≠ 0)
    (hx : x ∈ Metric.sphere (0 : ℂ_[p]) (powScaleRadius a q)) (n : ℕ) :
    (invPowMap a q)^[n] x ∈ Metric.sphere (0 : ℂ_[p]) (powScaleRadius a q) := by
  have hα : 0 < powScaleRadius a q := powScaleRadius_pos ha q
  rw [mem_sphere_zero_iff_norm, norm_iterate_invPowMap ha hα hx n, ← zpow_add₀ hα.ne',
    sub_add_cancel, zpow_one]

/-- For `2 ≤ q`, `a ≠ 0`, and `x ∈ (Metric.closedBall 0 (powScaleRadius a q))ᶜ`, the even-iterate
norms `‖(invPowMap a q)^[2 * k] x‖` diverge to `+∞` as `k → ∞`. -/
theorem tendsto_norm_iterate_invPowMap_even_of_mem_compl_closedBall {a x : ℂ_[p]} {q : ℕ}
    (hq : 2 ≤ q) (ha : a ≠ 0)
    (hx : x ∈ (Metric.closedBall (0 : ℂ_[p]) (powScaleRadius a q))ᶜ) :
    Filter.Tendsto (fun k : ℕ ↦ ‖(invPowMap a q)^[2 * k] x‖) Filter.atTop Filter.atTop := by
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hα : 0 < powScaleRadius a q := powScaleRadius_pos ha q
  simp_rw [norm_iterate_invPowMap (x := x) ha (hα.trans hx) (by simp)]
  exact tendsto_genRadiusSeq_even_of_gt hq hα hx

/-- For `2 ≤ q`, `a ≠ 0`, and `x ∈ (Metric.closedBall 0 (powScaleRadius a q))ᶜ`, the odd iterates
`(invPowMap a q)^[2 * k + 1] x` converge to `0` as `k → ∞`. -/
theorem tendsto_iterate_invPowMap_two_mul_add_one_of_mem_compl_closedBall {a x : ℂ_[p]} {q : ℕ}
    (hq : 2 ≤ q) (ha : a ≠ 0)
    (hx : x ∈ (Metric.closedBall (0 : ℂ_[p]) (powScaleRadius a q))ᶜ) :
    Filter.Tendsto (fun k : ℕ ↦ (invPowMap a q)^[2 * k + 1] x) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hα : 0 < powScaleRadius a q := powScaleRadius_pos ha q
  simp_rw [norm_iterate_invPowMap (x := x) ha (hα.trans hx) (by simp)]
  exact tendsto_genRadiusSeq_two_mul_add_one_of_gt hq hα hx

/-- For `2 ≤ q`, `a ≠ 0`, and `x ∈ (Metric.closedBall 0 (powScaleRadius a q))ᶜ`, the odd iterates
`(invPowMap a q)^[2 * k - 1] x` converge to `0` as `k → ∞`. -/
theorem tendsto_iterate_invPowMap_odd_of_mem_compl_closedBall {a x : ℂ_[p]} {q : ℕ} (hq : 2 ≤ q)
    (ha : a ≠ 0) (hx : x ∈ (Metric.closedBall (0 : ℂ_[p]) (powScaleRadius a q))ᶜ) :
    Filter.Tendsto (fun k : ℕ ↦ (invPowMap a q)^[2 * k - 1] x) Filter.atTop (nhds 0) :=
  tendsto_two_mul_sub_one_of_two_mul_add_one (g := fun n ↦ (invPowMap a q)^[n] x)
    (tendsto_iterate_invPowMap_two_mul_add_one_of_mem_compl_closedBall hq ha hx)

/-- Complete asymptotic trichotomy for `invPowMap a q` (`2 ≤ q`, `a ≠ 0`) across the punctured open
ball, invariant sphere, and exterior of radius `powScaleRadius a q`. -/
theorem offSphere_dynamics_trichotomy_invPowMap {a : ℂ_[p]} {q : ℕ} (hq : 2 ≤ q) (ha : a ≠ 0) :
    (∀ x ∈ Metric.ball (0 : ℂ_[p]) (powScaleRadius a q), x ≠ 0 →
      Filter.Tendsto (fun k : ℕ ↦ (invPowMap a q)^[2 * k] x) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ ‖(invPowMap a q)^[2 * k - 1] x‖) Filter.atTop Filter.atTop) ∧
    (∀ x ∈ Metric.sphere (0 : ℂ_[p]) (powScaleRadius a q), ∀ n : ℕ,
      (invPowMap a q)^[n] x ∈ Metric.sphere (0 : ℂ_[p]) (powScaleRadius a q)) ∧
    (∀ x ∈ (Metric.closedBall (0 : ℂ_[p]) (powScaleRadius a q))ᶜ,
      Filter.Tendsto (fun k : ℕ ↦ ‖(invPowMap a q)^[2 * k] x‖) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun k : ℕ ↦ (invPowMap a q)^[2 * k - 1] x) Filter.atTop (nhds 0)) :=
  ⟨fun _ hx hx0 ↦ ⟨tendsto_iterate_invPowMap_even_of_mem_ball hq ha hx hx0,
      tendsto_norm_iterate_invPowMap_odd_of_mem_ball hq ha hx hx0⟩,
    fun _ hx n ↦ iterate_invPowMap_mem_sphere ha hx n,
    fun _ hx ↦ ⟨tendsto_norm_iterate_invPowMap_even_of_mem_compl_closedBall hq ha hx,
      tendsto_iterate_invPowMap_odd_of_mem_compl_closedBall hq ha hx⟩⟩

/-- At `q = 1`, `f_1(x) = a / x` satisfies `f_1(f_1(x)) = x` for all `a ≠ 0` and `x ≠ 0`. -/
theorem iterate_two_invPowMap_one {a x : ℂ_[p]} (ha : a ≠ 0) (hx0 : x ≠ 0) :
    (invPowMap a 1)^[2] x = x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, invPowMap_apply, pow_one]
  field_simp [ha, hx0]

/-- At `q = 1`, every nonzero point `x : ℂ_[p]` is `2`-periodic under `invPowMap a 1` (`a ≠ 0`). -/
theorem isPeriodicPt_invPowMap_one_two {a x : ℂ_[p]} (ha : a ≠ 0) (hx0 : x ≠ 0) :
    Function.IsPeriodicPt (invPowMap a 1) 2 x :=
  iterate_two_invPowMap_one ha hx0

end GeneralPowerMap

end PadicComplex

end Papers.arxiv_2101_05750
