module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabil Mlaiki, Nihal Özgür, and Nihal Taş,
   "New fixed-circle results related to $F_{c}$-contractive and $F_{c}$-expanding mappings on
   metric spaces", arXiv:2101.10770 (v1), https://arxiv.org/abs/2101.10770. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2101_10770.Defs
public import Papers.arxiv_2101_10770.ContractiveCircles
public import PaperLib.Topology.FixedPoint.Wardowski

/-!
# Activation Functions, Common Fixed Circles, and $M_s$-Metric Spaces (`arXiv:2101.10770`)

Formalization of Sections 4 and 5 (lines 1094–1268) of Mlaiki,
Özgür, and Taş (`Fixed_disc_first.tex`, `arXiv:2101.10770v1`) in
`namespace Papers.arxiv_2101_10770`, reusing the shared carriers and predicates from
`Papers.arxiv_2101_10770.Defs` and contractive fixed-circle results from
`Papers.arxiv_2101_10770.ContractiveCircles`.

## Main declarations

- `Papers.arxiv_2101_10770.leakyRelu`, `Papers.arxiv_2101_10770.leakyRelu_satisfies_thm21`,
  `Papers.arxiv_2101_10770.isFixedCircle_leakyRelu`,
  `Papers.arxiv_2101_10770.isFixedDisc_leakyRelu`,
  `Papers.arxiv_2101_10770.leakyRelu_apply_center`,
  `Papers.arxiv_2101_10770.isFixedCircle_relu`,
  `Papers.arxiv_2101_10770.leakyRelu_ne_id_of_lt_one`,
  `Papers.arxiv_2101_10770.relu_ne_id`: fixed-circle and fixed-disc results for Leaky ReLU and
  ReLU activation functions on $\mathbb{R}$ together with nontriviality for $k \in [0, 1)$.
- `Papers.arxiv_2101_10770.exampleF13`, `Papers.arxiv_2101_10770.exampleF14`,
  `Papers.arxiv_2101_10770.isFixedCircle_exampleF13`,
  `Papers.arxiv_2101_10770.isFixedCircle_exampleF14`,
  `Papers.arxiv_2101_10770.commonFixedCircle_exampleF13_exampleF14`: common fixed circle
  $\{-1, 1\}$ on $\mathbb{R}$ for two distinct self-maps.
- `Papers.arxiv_2101_10770.msMin_self`, `Papers.arxiv_2101_10770.msMax_self`,
  `Papers.arxiv_2101_10770.IsMsMetric.nonneg`,
  `Papers.arxiv_2101_10770.IsMsMetric.eq_diag_iff`,
  `Papers.arxiv_2101_10770.IsMsMetric.eq_of_eq_diag`,
  `Papers.arxiv_2101_10770.IsMsMetric.msMin_le`,
  `Papers.arxiv_2101_10770.IsMsMetric.symm_diag`,
  `Papers.arxiv_2101_10770.IsMsMetric.triangle`,
  `Papers.arxiv_2101_10770.IsMsFixedCircle.apply_eq`,
  `Papers.arxiv_2101_10770.realTripleSum`,
  `Papers.arxiv_2101_10770.isMsMetric_realTripleSum`,
  `Papers.arxiv_2101_10770.nonnegMax`,
  `Papers.arxiv_2101_10770.isMsMetric_nonnegMax`,
  `Papers.arxiv_2101_10770.not_isMsMetric_const_zero`: $M_s$-metric projection API, concrete
  $M_s$-metric witnesses on $\mathbb{R}$ and $[0, \infty)$, and non-tautology separation.
- `Papers.arxiv_2101_10770.not_msLinearContractiveQuestion`,
  `Papers.arxiv_2101_10770.expCounterDist`,
  `Papers.arxiv_2101_10770.expCounterMsMetric`,
  `Papers.arxiv_2101_10770.isMsMetric_expCounterMsMetric`,
  `Papers.arxiv_2101_10770.not_msFExpandingQuestion`: counterexamples refuting both open
  $M_s$-metric fixed-circle questions (Questions 5.4 and 5.5, formalized as
  `MsLinearContractiveQuestion` on $\mathbb{R}$ and `MsFExpandingQuestion` on $\mathbb{Z}$).
-/

namespace Papers.arxiv_2101_10770

public section

section LeakyRelu

/-- The Leaky ReLU activation function $x \mapsto \max(kx, x)$ on $\mathbb{R}$. -/
@[expose] def leakyRelu (k x : ℝ) : ℝ :=
  max (k * x) x

/-- Defining equation for `leakyRelu`. -/
lemma leakyRelu_def (k x : ℝ) : leakyRelu k x = max (k * x) x := rfl

/-- Evaluation of `leakyRelu`. -/
@[simp, grind =]
lemma leakyRelu_apply (k x : ℝ) : leakyRelu k x = max (k * x) x := rfl

/-- For `k ∈ [0, 1]` and `x ≤ 0`, `leakyRelu k x = k * x`. -/
lemma leakyRelu_of_nonpos {k x : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) (hx : x ≤ 0) :
    leakyRelu k x = k * x := by
  rw [leakyRelu_apply, max_eq_left]
  nlinarith [hk.2]

/-- For `k ∈ [0, 1]` and `0 ≤ x`, `leakyRelu k x = x`. -/
lemma leakyRelu_of_nonneg {k x : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    leakyRelu k x = x := by
  rw [leakyRelu_apply, max_eq_right]
  nlinarith [hk.2]

/-- Piecewise form of `leakyRelu k` for `k ∈ [0, 1]`. -/
lemma leakyRelu_eq_ite {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    leakyRelu k x = if x ≤ 0 then k * x else x := by
  split_ifs with hx
  · exact leakyRelu_of_nonpos hk hx
  · exact leakyRelu_of_nonneg hk (not_le.mp hx).le

/-- For `0 < u₀`, the Euclidean sphere `Metric.sphere u₀ u₀` in $\mathbb{R}$ equals
`{0, 2 * u₀}`. -/
theorem sphere_self_eq_zero_two_mul {u₀ : ℝ} (hu₀ : 0 < u₀) :
    Metric.sphere u₀ u₀ = {0, 2 * u₀} := by
  ext x
  rw [Metric.mem_sphere, Real.dist_eq, abs_eq hu₀.le, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inr (by ring)
    · exact Or.inl (by ring)

/-- For `k ∈ [0, 1]` and `0 < u₀`, `leakyRelu k` satisfies all four contractive fixed-circle
hypotheses with center `u₀`, radius `u₀`, and parameter `L = 0`. -/
theorem leakyRelu_satisfies_thm21 {k u₀ : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) (hu₀ : 0 < u₀) :
    (∀ u : ℝ, dist (leakyRelu k u) u₀ ≤
      thetaRadius u₀ (dist u u₀) + (0 : ℝ) * dist u (leakyRelu k u)) ∧
    (∀ u ∈ Metric.sphere u₀ u₀, u₀ ≤ dist (leakyRelu k u) u₀) ∧
    (∀ u ∈ Metric.sphere u₀ u₀, ∀ v ∈ Metric.sphere u₀ u₀,
      u ≠ v → 2 * u₀ ≤ dist (leakyRelu k u) (leakyRelu k v)) ∧
    (∀ u ∈ Metric.sphere u₀ u₀, ∀ v ∈ Metric.sphere u₀ u₀,
      u ≠ v → dist (leakyRelu k u) (leakyRelu k v) < u₀ + dist v (leakyRelu k u)) := by
  have hsphere_nonneg : ∀ u ∈ Metric.sphere u₀ u₀, 0 ≤ u := by
    intro u hu
    rw [sphere_self_eq_zero_two_mul hu₀] at hu
    rcases hu with rfl | rfl <;> linarith
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_, fun u hu v hv _ ↦ ?_⟩
  · rw [zero_mul, add_zero]
    by_cases hu : 0 ≤ u
    · rw [leakyRelu_of_nonneg hk hu]
      exact le_thetaRadius hu₀.le
    · have hu_lt : u < 0 := lt_of_not_ge hu
      have hne : dist u u₀ ≠ u₀ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith
      rw [leakyRelu_of_nonpos hk hu_lt.le, thetaRadius_of_ne hne, Real.dist_eq, Real.dist_eq]
      have hku : k * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.1 hu_lt.le
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      nlinarith [hk.2]
  · rw [leakyRelu_of_nonneg hk (hsphere_nonneg u hu), Metric.mem_sphere.mp hu]
  · rw [leakyRelu_of_nonneg hk (hsphere_nonneg u hu),
      leakyRelu_of_nonneg hk (hsphere_nonneg v hv)]
    rw [sphere_self_eq_zero_two_mul hu₀] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    · exact absurd rfl huv
  · rw [leakyRelu_of_nonneg hk (hsphere_nonneg u hu),
      leakyRelu_of_nonneg hk (hsphere_nonneg v hv), dist_comm v u]
    linarith [hu₀]

/-- For `k ∈ [0, 1]` and `0 < u₀`, `leakyRelu k` fixes the sphere `Metric.sphere u₀ u₀`. -/
theorem isFixedCircle_leakyRelu {k u₀ : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) (hu₀ : 0 < u₀) :
    Function.IsFixedCircle (leakyRelu k) u₀ u₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := leakyRelu_satisfies_thm21 hk hu₀
  exact isFixedCircle_of_thetaRadius_le hu₀.le le_rfl h1 h2 h3 h4

/-- For `k ∈ [0, 1]` and any `u₀ : ℝ`, `leakyRelu k` fixes the closed disc
`Metric.closedBall u₀ u₀`. -/
theorem isFixedDisc_leakyRelu {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) (u₀ : ℝ) :
    Function.IsFixedDisc (leakyRelu k) u₀ u₀ := by
  rw [Function.isFixedDisc_iff]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  exact leakyRelu_of_nonneg hk (by linarith)

/-- For `k ∈ [0, 1]` and `0 ≤ u₀`, `leakyRelu k` fixes the center `u₀`. -/
lemma leakyRelu_apply_center {k u₀ : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) (hu₀ : 0 ≤ u₀) :
    leakyRelu k u₀ = u₀ :=
  leakyRelu_of_nonneg hk hu₀

/-- Specialization to ReLU (`k = 0`): for `0 < u₀`, `leakyRelu 0` fixes `Metric.sphere u₀ u₀`. -/
theorem isFixedCircle_relu {u₀ : ℝ} (hu₀ : 0 < u₀) :
    Function.IsFixedCircle (leakyRelu 0) u₀ u₀ :=
  isFixedCircle_leakyRelu ⟨le_rfl, zero_le_one⟩ hu₀

/-- For `k ∈ [0, 1)`, `leakyRelu k` is distinct from the identity map on $\mathbb{R}$. -/
theorem leakyRelu_ne_id_of_lt_one {k : ℝ} (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    leakyRelu k ≠ id := by
  intro h
  have h1 := congrFun h (-1)
  rw [leakyRelu_of_nonpos ⟨hk.1, hk.2.le⟩ (by norm_num)] at h1
  simp only [id_eq] at h1
  linarith [hk.2]

/-- The ReLU activation function `leakyRelu 0` is distinct from the identity map on $\mathbb{R}$. -/
theorem relu_ne_id : leakyRelu 0 ≠ id :=
  leakyRelu_ne_id_of_lt_one ⟨le_rfl, zero_lt_one⟩

end LeakyRelu

section CommonFixedCircle

/-- Self-map on $\mathbb{R}$ sending $\pm 1$ to $x^{-1}$ and all other points to $0$. -/
@[expose] noncomputable def exampleF13 (x : ℝ) : ℝ :=
  if x = -1 ∨ x = 1 then x⁻¹ else 0

/-- Defining equation for `exampleF13`. -/
lemma exampleF13_def (x : ℝ) :
    exampleF13 x = if x = -1 ∨ x = 1 then x⁻¹ else 0 := rfl

@[simp] lemma exampleF13_neg_one : exampleF13 (-1) = -1 := by norm_num [exampleF13_def]
@[simp] lemma exampleF13_one : exampleF13 1 = 1 := by norm_num [exampleF13_def]

@[simp]
lemma exampleF13_of_ne {x : ℝ} (hx1 : x ≠ -1) (hx2 : x ≠ 1) : exampleF13 x = 0 := by
  simp [exampleF13_def, hx1, hx2]

/-- Rational self-map $x \mapsto (5x + 3)/(3x + 5)$ on $\mathbb{R}$ (totalized at $-5/3$). -/
@[expose] noncomputable def exampleF14 (x : ℝ) : ℝ :=
  (5 * x + 3) / (3 * x + 5)

/-- Defining equation for `exampleF14`. -/
lemma exampleF14_def (x : ℝ) : exampleF14 x = (5 * x + 3) / (3 * x + 5) := rfl

@[simp] lemma exampleF14_neg_one : exampleF14 (-1) = -1 := by norm_num [exampleF14_def]
@[simp] lemma exampleF14_one : exampleF14 1 = 1 := by norm_num [exampleF14_def]

private lemma mem_sphere_zero_one_iff {x : ℝ} :
    x ∈ Metric.sphere (0 : ℝ) 1 ↔ x = -1 ∨ x = 1 := by
  rw [Metric.mem_sphere, Real.dist_eq, sub_zero, abs_eq zero_le_one]
  exact ⟨fun h ↦ h.elim Or.inr Or.inl, fun h ↦ h.elim Or.inr Or.inl⟩

/-- On `Metric.sphere (0 : ℝ) 1`, the denominator `3 * x + 5` of `exampleF14` is nonzero. -/
lemma exampleF14_denom_ne_zero_of_mem_sphere {x : ℝ} (hx : x ∈ Metric.sphere (0 : ℝ) 1) :
    3 * x + 5 ≠ 0 := by
  rw [mem_sphere_zero_one_iff] at hx
  rcases hx with rfl | rfl <;> norm_num

/-- `exampleF13` fixes the unit circle `Metric.sphere (0 : ℝ) 1`. -/
theorem isFixedCircle_exampleF13 : Function.IsFixedCircle exampleF13 0 1 := by
  rw [Function.isFixedCircle_iff]
  intro x hx
  rw [mem_sphere_zero_one_iff] at hx
  rcases hx with rfl | rfl <;> simp only [exampleF13_neg_one, exampleF13_one]

/-- `exampleF14` fixes the unit circle `Metric.sphere (0 : ℝ) 1`. -/
theorem isFixedCircle_exampleF14 : Function.IsFixedCircle exampleF14 0 1 := by
  rw [Function.isFixedCircle_iff]
  intro x hx
  rw [mem_sphere_zero_one_iff] at hx
  rcases hx with rfl | rfl <;> simp only [exampleF14_neg_one, exampleF14_one]

/-- `exampleF13` and `exampleF14` share `Metric.sphere (0 : ℝ) 1` as a common fixed circle while
being distinct maps on $\mathbb{R}$, with `exampleF14` having nonzero denominator on the sphere. -/
theorem commonFixedCircle_exampleF13_exampleF14 :
    Function.IsFixedCircle exampleF13 0 1 ∧
    Function.IsFixedCircle exampleF14 0 1 ∧
    (∀ x ∈ Metric.sphere (0 : ℝ) 1, 3 * x + 5 ≠ 0) ∧
    exampleF13 ≠ exampleF14 := by
  refine ⟨isFixedCircle_exampleF13, isFixedCircle_exampleF14,
    fun x hx ↦ exampleF14_denom_ne_zero_of_mem_sphere hx, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  norm_num [exampleF13_def, exampleF14_def] at h0

end CommonFixedCircle

section MsMetricSpaces

/-- Diagonal evaluation of `msMin`. -/
lemma msMin_self {Y : Type*} (m : Y → Y → Y → ℝ) (u : Y) : msMin m u u u = m u u u := by
  simp

/-- Diagonal evaluation of `msMax`. -/
lemma msMax_self {Y : Type*} (m : Y → Y → Y → ℝ) (u : Y) : msMax m u u u = m u u u := by
  simp

/-- Every $M_s$-metric takes nonnegative values. -/
lemma IsMsMetric.nonneg {Y : Type*} {m : Y → Y → Y → ℝ} (hm : IsMsMetric m) (u v z : Y) :
    0 ≤ m u v z :=
  hm.1 u v z

/-- Indiscernibility equivalence for an $M_s$-metric. -/
lemma IsMsMetric.eq_diag_iff {Y : Type*} {m : Y → Y → Y → ℝ} (hm : IsMsMetric m) (u v z : Y) :
    (m u u u = m v v v ∧ m v v v = m z z z ∧ m z z z = m u v z) ↔ (u = v ∧ v = z) :=
  hm.2.1 u v z

/-- Equality of `u, v, z` from equality of the diagonal values and `m u v z`. -/
lemma IsMsMetric.eq_of_eq_diag {Y : Type*} {m : Y → Y → Y → ℝ} (hm : IsMsMetric m)
    {u v z : Y} (h1 : m u u u = m v v v) (h2 : m v v v = m z z z) (h3 : m z z z = m u v z) :
    u = v ∧ v = z :=
  (hm.2.1 u v z).mp ⟨h1, h2, h3⟩

/-- Lower bound `msMin m u v z ≤ m u v z` for an $M_s$-metric. -/
lemma IsMsMetric.msMin_le {Y : Type*} {m : Y → Y → Y → ℝ} (hm : IsMsMetric m) (u v z : Y) :
    msMin m u v z ≤ m u v z :=
  hm.2.2.1 u v z

/-- Diagonal symmetry `m u u v = m v v u` for an $M_s$-metric. -/
lemma IsMsMetric.symm_diag {Y : Type*} {m : Y → Y → Y → ℝ} (hm : IsMsMetric m) (u v : Y) :
    m u u v = m v v u :=
  hm.2.2.2.1 u v

/-- Modified triangle inequality for an $M_s$-metric. -/
lemma IsMsMetric.triangle {Y : Type*} {m : Y → Y → Y → ℝ} (hm : IsMsMetric m) (u v z t : Y) :
    m u v z - msMin m u v z ≤
      (m u u t - msMin m u u t) + (m v v t - msMin m v v t) + (m z z t - msMin m z z t) :=
  hm.2.2.2.2 u v z t

/-- Application of an $M_s$-fixed circle at a point on `msSphere m u₀ ρ`. -/
lemma IsMsFixedCircle.apply_eq {Y : Type*} {m : Y → Y → Y → ℝ} {f : Y → Y} {u₀ : Y} {ρ : ℝ}
    (h : IsMsFixedCircle m f u₀ ρ) {u : Y} (hu : u ∈ msSphere m u₀ ρ) : f u = u :=
  h u hu

/-- Standard perimeter $M_s$-metric on $\mathbb{R}$: `|u - v| + |v - z| + |z - u|`. -/
@[expose] def realTripleSum (u v z : ℝ) : ℝ :=
  |u - v| + |v - z| + |z - u|

/-- Defining equation for `realTripleSum`. -/
lemma realTripleSum_def (u v z : ℝ) :
    realTripleSum u v z = |u - v| + |v - z| + |z - u| := rfl

/-- Evaluation of `realTripleSum`. -/
@[simp, grind =]
lemma realTripleSum_apply (u v z : ℝ) :
    realTripleSum u v z = |u - v| + |v - z| + |z - u| := rfl

/-- Diagonal vanishing of `realTripleSum`. -/
lemma realTripleSum_self (u : ℝ) : realTripleSum u u u = 0 := by
  simp

/-- `realTripleSum` is an $M_s$-metric on $\mathbb{R}$ with zero self-distance. -/
theorem isMsMetric_realTripleSum : IsMsMetric realTripleSum := by
  refine ⟨fun u v z ↦ ?_, fun u v z ↦ ?_, fun u v z ↦ ?_, fun u v ↦ ?_,
    fun u v z t ↦ ?_⟩
  · dsimp only [realTripleSum]
    positivity
  · simp only [realTripleSum_apply, sub_self, abs_zero, add_zero]
    constructor
    · rintro ⟨_, _, h⟩
      have h1 : |u - v| = 0 := by
        linarith [abs_nonneg (u - v), abs_nonneg (v - z), abs_nonneg (z - u)]
      have h2 : |v - z| = 0 := by
        linarith [abs_nonneg (u - v), abs_nonneg (v - z), abs_nonneg (z - u)]
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h1), sub_eq_zero.mp (abs_eq_zero.mp h2)⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · simp only [msMin_apply, realTripleSum_apply, sub_self, abs_zero, add_zero, min_self]
    positivity
  · simp only [realTripleSum_apply, sub_self, abs_zero, zero_add, abs_sub_comm]
  · simp only [msMin_apply, realTripleSum_apply, sub_self, abs_zero, add_zero, zero_add,
      min_self, sub_zero]
    have h1 : |u - v| ≤ |u - t| + |v - t| := by
      simpa only [abs_sub_comm v t] using abs_sub_le u t v
    have h2 : |v - z| ≤ |v - t| + |z - t| := by
      simpa only [abs_sub_comm z t] using abs_sub_le v t z
    have h3 : |z - u| ≤ |z - t| + |u - t| := by
      simpa only [abs_sub_comm u t] using abs_sub_le z t u
    have h4 : |u - v| + |v - z| + |z - u| ≤
        2 * |u - t| + 2 * |v - t| + 2 * |z - t| := by
      linarith
    have h5 : |u - t| + |t - u| = 2 * |u - t| := by
      rw [abs_sub_comm t u]; ring
    have h6 : |v - t| + |t - v| = 2 * |v - t| := by
      rw [abs_sub_comm t v]; ring
    have h7 : |z - t| + |t - z| = 2 * |z - t| := by
      rw [abs_sub_comm t z]; ring
    linarith

/-- Nonzero-self-distance $M_s$-metric $(u, v, z) \mapsto \max\{u, v, z\}$ on $[0, \infty)$. -/
@[expose] def nonnegMax (u v z : Set.Ici (0 : ℝ)) : ℝ :=
  max u.1 (max v.1 z.1)

/-- Defining equation for `nonnegMax`. -/
lemma nonnegMax_def (u v z : Set.Ici (0 : ℝ)) :
    nonnegMax u v z = max u.1 (max v.1 z.1) := rfl

/-- Evaluation of `nonnegMax`. -/
@[simp, grind =]
lemma nonnegMax_apply (u v z : Set.Ici (0 : ℝ)) :
    nonnegMax u v z = max u.1 (max v.1 z.1) := rfl

/-- Diagonal evaluation of `nonnegMax`, showing nonzero self-distance `nonnegMax u u u = u.1`. -/
lemma nonnegMax_self (u : Set.Ici (0 : ℝ)) : nonnegMax u u u = u.1 := by
  simp

private lemma max_sub_min_three_le {a b c d : ℝ} :
    max a (max b c) - min a (min b c) ≤
      (max a d - min a d) + (max b d - min b d) + (max c d - min c d) := by
  have hab : max a d - min a d = |a - d| := by rw [max_sub_min_eq_abs, abs_sub_comm]
  have hbc : max b d - min b d = |b - d| := by rw [max_sub_min_eq_abs, abs_sub_comm]
  have hcd : max c d - min c d = |c - d| := by rw [max_sub_min_eq_abs, abs_sub_comm]
  rw [hab, hbc, hcd, sub_le_iff_le_add, add_min, add_min]
  have htri (x y : ℝ) : x - y ≤ |x - d| + |y - d| :=
    (le_abs_self (x - y)).trans (by simpa only [abs_sub_comm y d] using abs_sub_le x d y)
  have hnn : 0 ≤ |a - d| + |b - d| + |c - d| := by positivity
  refine max_le (le_min ?_ (le_min ?_ ?_))
    (max_le (le_min ?_ (le_min ?_ ?_)) (le_min ?_ (le_min ?_ ?_)))
  · linarith [hnn]
  · linarith [htri a b, abs_nonneg (c - d)]
  · linarith [htri a c, abs_nonneg (b - d)]
  · linarith [htri b a, abs_nonneg (c - d)]
  · linarith [hnn]
  · linarith [htri b c, abs_nonneg (a - d)]
  · linarith [htri c a, abs_nonneg (b - d)]
  · linarith [htri c b, abs_nonneg (a - d)]
  · linarith [hnn]

/-- `nonnegMax` is an $M_s$-metric on $[0, \infty)$ with nonzero self-distance. -/
theorem isMsMetric_nonnegMax : IsMsMetric nonnegMax := by
  refine ⟨fun u v z ↦ ?_, fun u v z ↦ ?_, fun u v z ↦ ?_, fun u v ↦ ?_, fun u v z t ↦ ?_⟩
  · exact le_trans u.2 (le_max_left _ _)
  · simp only [nonnegMax_apply, max_self]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · simp only [msMin_apply, nonnegMax_apply, max_self]
    exact (min_le_left _ _).trans (le_max_left _ _)
  · simp only [nonnegMax_apply]
    rw [← max_assoc u.1 u.1 v.1, max_self, ← max_assoc v.1 v.1 u.1, max_self, max_comm]
  · simp only [msMin_apply, nonnegMax_apply, max_self]
    rw [← min_assoc u.1 u.1 t.1, min_self, ← min_assoc v.1 v.1 t.1, min_self,
      ← min_assoc z.1 z.1 t.1, min_self, ← max_assoc u.1 u.1 t.1, max_self,
      ← max_assoc v.1 v.1 t.1, max_self, ← max_assoc z.1 z.1 t.1, max_self]
    exact max_sub_min_three_le

/-- The identically zero ternary map on $\mathbb{R}$ is not an $M_s$-metric (failing
indiscernibility). -/
theorem not_isMsMetric_const_zero : ¬ IsMsMetric (fun _ _ _ : ℝ ↦ (0 : ℝ)) := by
  intro hm
  have h := (hm.eq_of_eq_diag (u := (0 : ℝ)) (v := 1) (z := 0) rfl rfl rfl).1
  norm_num at h

end MsMetricSpaces

section OpenQuestions

/-- Negative answer to `MsLinearContractiveQuestion`: on `ℝ` with `m = realTripleSum`, `k = 2`,
`u₀ = 0`, and `f x = x + 1`, the map `f` is surjective and satisfies
`realTripleSum u (f u) (f (f u)) = 4 ≤ 2 * realTripleSum 0 u (f u)` for all `u`, yet `f` has no
fixed points and hence no nonempty fixed circle. -/
theorem not_msLinearContractiveQuestion : ¬ MsLinearContractiveQuestion := by
  intro hQ
  let f : ℝ → ℝ := fun x ↦ x + 1
  have hsurj : f.Surjective := fun y ↦ ⟨y - 1, by dsimp [f]; ring⟩
  have hcond : ∃ u₀ : ℝ, ∀ u : ℝ,
      realTripleSum u (f u) (f (f u)) ≤ (2 : ℝ) * realTripleSum u₀ u (f u) := by
    refine ⟨0, fun u ↦ ?_⟩
    have hlhs : realTripleSum u (f u) (f (f u)) = 4 := by
      simp only [realTripleSum_apply, f]
      have h1 : |u - (u + 1)| = 1 := by
        rw [show u - (u + 1) = -1 by ring, abs_neg, abs_one]
      have h2 : |u + 1 - (u + 1 + 1)| = 1 := by
        rw [show u + 1 - (u + 1 + 1) = -1 by ring, abs_neg, abs_one]
      have h3 : |u + 1 + 1 - u| = 2 := by
        rw [show u + 1 + 1 - u = 2 by ring, abs_of_pos (by norm_num)]
      linarith
    have hrhs : 2 ≤ realTripleSum 0 u (f u) := by
      simp only [realTripleSum_apply, f, zero_sub, abs_neg, sub_zero]
      have h1 : |u - (u + 1)| = 1 := by
        rw [show u - (u + 1) = -1 by ring, abs_neg, abs_one]
      have htri : (1 : ℝ) ≤ |u| + |u + 1| := by
        simpa [abs_neg] using abs_add_le (-u) (u + 1)
      linarith
    linarith
  obtain ⟨c, ρ, _, ⟨x, hx⟩, hfix⟩ :=
    hQ ℝ realTripleSum isMsMetric_realTripleSum 2 one_lt_two f hsurj hcond
  have hfx : f x = x := hfix x hx
  dsimp [f] at hfx
  linarith

/-- Auxiliary bounded metric on $\mathbb{Z}$ taking value $0$ on the diagonal, $1$ between $0$
and $\pm 1$, and $2$ on all other distinct pairs. -/
@[expose] def expCounterDist (x y : ℤ) : ℝ :=
  if x = y then 0
  else if (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)) then 1
  else 2

/-- Defining equation for `expCounterDist`. -/
lemma expCounterDist_def (x y : ℤ) :
    expCounterDist x y =
      if x = y then 0
      else if (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)) then 1
      else 2 := rfl

private lemma expCounterDist_self (x : ℤ) : expCounterDist x x = 0 := by
  rw [expCounterDist_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma expCounterDist_symm (x y : ℤ) : expCounterDist x y = expCounterDist y x := by
  rw [expCounterDist_def, expCounterDist_def]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := fun h ↦ hxy h.symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hyx)]
    simp only [or_comm]

private lemma expCounterDist_nonneg (x y : ℤ) : 0 ≤ expCounterDist x y := by
  rw [expCounterDist_def]; split_ifs <;> norm_num

private lemma one_le_expCounterDist {x y : ℤ} (hxy : x ≠ y) : 1 ≤ expCounterDist x y := by
  rw [expCounterDist_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
  split_ifs <;> norm_num

private lemma expCounterDist_le_two (x y : ℤ) : expCounterDist x y ≤ 2 := by
  rw [expCounterDist_def]; split_ifs <;> norm_num

private lemma expCounterDist_triangle (x y z : ℤ) :
    expCounterDist x z ≤ expCounterDist x y + expCounterDist y z := by
  by_cases hxz : x = z
  · subst hxz; rw [expCounterDist_self]
    linarith [expCounterDist_nonneg x y, expCounterDist_nonneg y x]
  · by_cases hxy : x = y
    · subst hxy; rw [expCounterDist_self, zero_add]
    · by_cases hyz : y = z
      · subst hyz; rw [expCounterDist_self, add_zero]
      · linarith [expCounterDist_le_two x z, one_le_expCounterDist hxy, one_le_expCounterDist hyz]

private lemma expCounterDist_eq_two {x y : ℤ} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0) :
    expCounterDist x y = 2 := by
  rw [expCounterDist_def]
  split_ifs with h1 h2
  · exact absurd h1 hxy
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact absurd rfl hx
    · exact absurd rfl hy
  · rfl

private lemma expCounterDist_zero_eq_two {y : ℤ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hym1 : y ≠ -1) :
    expCounterDist 0 y = 2 := by
  rw [expCounterDist_def]
  split_ifs with h1 h2
  · exact absurd h1.symm hy0
  · rcases h2 with ⟨_, rfl | rfl⟩ | ⟨rfl, _⟩
    · exact absurd rfl hy1
    · exact absurd rfl hym1
    · exact absurd rfl hy0
  · rfl

/-- Counterexample $M_s$-metric on $\mathbb{Z}$ refuting `MsFExpandingQuestion`. -/
@[expose] noncomputable def expCounterMsMetric (u v z : ℤ) : ℝ :=
  if u = v ∧ v = z then 0
  else if u = v then expCounterDist u z
  else if v = z then expCounterDist u v
  else if u = z then expCounterDist u v
  else if u = 0 then (expCounterDist 0 v + expCounterDist 0 z) / 2
  else (expCounterDist u v + expCounterDist v z + expCounterDist z u) / 2

/-- Defining equation for `expCounterMsMetric`. -/
lemma expCounterMsMetric_def (u v z : ℤ) :
    expCounterMsMetric u v z =
      if u = v ∧ v = z then 0
      else if u = v then expCounterDist u z
      else if v = z then expCounterDist u v
      else if u = z then expCounterDist u v
      else if u = 0 then (expCounterDist 0 v + expCounterDist 0 z) / 2
      else (expCounterDist u v + expCounterDist v z + expCounterDist z u) / 2 := rfl

private lemma expCounterMsMetric_self (u : ℤ) : expCounterMsMetric u u u = 0 := by
  rw [expCounterMsMetric_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h

private lemma expCounterMsMetric_eq_diag (u v : ℤ) :
    expCounterMsMetric u u v = expCounterDist u v := by
  by_cases huv : u = v
  · subst huv; rw [expCounterMsMetric_self, expCounterDist_self]
  · rw [expCounterMsMetric_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 huv)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma one_le_expCounterMsMetric {u v z : ℤ} (hne : ¬ (u = v ∧ v = z)) :
    1 ≤ expCounterMsMetric u v z := by
  rw [expCounterMsMetric_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  split_ifs with huv hvz huz hu0
  · exact one_le_expCounterDist fun h ↦ hne ⟨huv, huv.symm.trans h⟩
  · exact one_le_expCounterDist fun h ↦ hne ⟨h, hvz⟩
  · exact one_le_expCounterDist fun h ↦ hne ⟨h, h.symm.trans huz⟩
  · have h0v : (0 : ℤ) ≠ v := fun h ↦ huv (hu0.trans h)
    have h0z : (0 : ℤ) ≠ z := fun h ↦ huz (hu0.trans h)
    linarith [one_le_expCounterDist h0v, one_le_expCounterDist h0z]
  · linarith [one_le_expCounterDist huv, one_le_expCounterDist hvz,
      one_le_expCounterDist (fun h : z = u ↦ huz h.symm)]

private lemma expCounterMsMetric_nonneg (u v z : ℤ) : 0 ≤ expCounterMsMetric u v z := by
  by_cases h : u = v ∧ v = z
  · rcases h with ⟨rfl, rfl⟩; rw [expCounterMsMetric_self]
  · linarith [one_le_expCounterMsMetric h]

/-- `expCounterMsMetric` is an $M_s$-metric on $\mathbb{Z}$ with zero self-distance. -/
theorem isMsMetric_expCounterMsMetric : IsMsMetric expCounterMsMetric := by
  refine ⟨expCounterMsMetric_nonneg, fun u v z ↦ ?_, fun u v z ↦ ?_, fun u v ↦ ?_,
    fun u v z t ↦ ?_⟩
  · simp only [expCounterMsMetric_self]
    constructor
    · rintro ⟨_, _, h⟩; by_contra hne; linarith [one_le_expCounterMsMetric hne]
    · rintro ⟨rfl, rfl⟩; simp only [expCounterMsMetric_self, and_self]
  · simp only [msMin_apply, expCounterMsMetric_self, min_self]
    exact expCounterMsMetric_nonneg u v z
  · rw [expCounterMsMetric_eq_diag, expCounterMsMetric_eq_diag, expCounterDist_symm]
  · simp only [msMin_apply, expCounterMsMetric_self, min_self, sub_zero,
      expCounterMsMetric_eq_diag]
    have h1 : expCounterDist u v ≤ expCounterDist u t + expCounterDist v t := by
      rw [expCounterDist_symm v t]; exact expCounterDist_triangle u t v
    have h2 : expCounterDist v z ≤ expCounterDist v t + expCounterDist z t := by
      rw [expCounterDist_symm z t]; exact expCounterDist_triangle v t z
    have h3 : expCounterDist z u ≤ expCounterDist z t + expCounterDist u t := by
      rw [expCounterDist_symm u t]; exact expCounterDist_triangle z t u
    have h3' : expCounterDist 0 z ≤ expCounterDist 0 t + expCounterDist z t := by
      rw [expCounterDist_symm z t]; exact expCounterDist_triangle 0 t z
    have hnu : 0 ≤ expCounterDist u t := expCounterDist_nonneg u t
    have hnv : 0 ≤ expCounterDist v t := expCounterDist_nonneg v t
    have hnz : 0 ≤ expCounterDist z t := expCounterDist_nonneg z t
    rw [expCounterMsMetric_def]
    split_ifs with huvz huv hvz huz hu0
    · linarith
    · subst huv; linarith
    · linarith
    · linarith
    · subst hu0; linarith
    · linarith

private lemma expCounterMsMetric_step_bound (u : ℤ) :
    1 ≤ expCounterMsMetric 0 u (u + 1) ∧
      (3 / 2 : ℝ) * expCounterMsMetric 0 u (u + 1) ≤ expCounterMsMetric u (u + 1) (u + 2) := by
  by_cases h0 : u = 0
  · subst h0; norm_num [expCounterMsMetric_def, expCounterDist_def]
  · by_cases hm1 : u = -1
    · subst hm1; norm_num [expCounterMsMetric_def, expCounterDist_def]
    · by_cases hm2 : u = -2
      · subst hm2; norm_num [expCounterMsMetric_def, expCounterDist_def]
      · by_cases h1 : u = 1
        · subst h1; norm_num [expCounterMsMetric_def, expCounterDist_def]
        · have h0u : expCounterDist 0 u = 2 := expCounterDist_zero_eq_two h0 h1 hm1
          have h0u1 : expCounterDist 0 (u + 1) = 2 :=
            expCounterDist_zero_eq_two (by omega) (by omega) (by omega)
          have hu1 : expCounterDist u (u + 1) = 2 :=
            expCounterDist_eq_two (by omega) h0 (by omega)
          have h12 : expCounterDist (u + 1) (u + 2) = 2 :=
            expCounterDist_eq_two (by omega) (by omega) (by omega)
          have h2u : expCounterDist (u + 2) u = 2 :=
            expCounterDist_eq_two (by omega) (by omega) h0
          have hlhs : expCounterMsMetric 0 u (u + 1) = 2 := by
            rw [expCounterMsMetric_def]
            split_ifs
            all_goals first | omega | (rw [h0u, h0u1]; norm_num)
          have hrhs : expCounterMsMetric u (u + 1) (u + 2) = 3 := by
            rw [expCounterMsMetric_def]
            split_ifs
            all_goals first | omega | (rw [hu1, h12, h2u]; norm_num)
          rw [hlhs, hrhs]; norm_num

/-- Negative answer to `MsFExpandingQuestion`: on `ℤ` with `m = expCounterMsMetric`,
`t = Real.log (3 / 2) > 0`, `F = Real.log`, `u₀ = 0`, and `f u = u + 1`, the map `f` is surjective
and satisfies `1 ≤ m 0 u (u + 1)` and `(3 / 2) * m 0 u (u + 1) ≤ m u (u + 1) (u + 2)` (hence
`Real.log (m 0 u (u + 1)) + Real.log (3 / 2) ≤ Real.log (m u (u + 1) (u + 2))`) for all `u`, yet
`f` has no fixed points and hence no nonempty fixed circle. -/
theorem not_msFExpandingQuestion : ¬ MsFExpandingQuestion := by
  intro hQ
  let f : ℤ → ℤ := fun u ↦ u + 1
  have hsurj : f.Surjective := fun y ↦ ⟨y - 1, by dsimp [f]; omega⟩
  have ht : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hcond : ∃ u₀ : ℤ, ∀ u : ℤ,
      0 < expCounterMsMetric u (f u) (f (f u)) →
        0 < expCounterMsMetric u₀ u (f u) ∧
          Real.log (expCounterMsMetric u₀ u (f u)) + Real.log (3 / 2) ≤
            Real.log (expCounterMsMetric u (f u) (f (f u))) := by
    refine ⟨0, fun u _ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := expCounterMsMetric_step_bound u
    have hpos : 0 < expCounterMsMetric 0 u (u + 1) := by linarith
    have hu2 : (u + 1 + 1 : ℤ) = u + 2 := by omega
    refine ⟨hpos, ?_⟩
    change Real.log (expCounterMsMetric 0 u (u + 1)) + Real.log (3 / 2) ≤
      Real.log (expCounterMsMetric u (u + 1) (u + 1 + 1))
    rw [hu2, ← Real.log_mul hpos.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  obtain ⟨c, ρ, _, ⟨x, hx⟩, hfix⟩ :=
    hQ ℤ expCounterMsMetric isMsMetric_expCounterMsMetric (Real.log (3 / 2)) Real.log ht
      isWardowskiFunction_real_log f hsurj hcond
  have hfx : f x = x := hfix x hx
  dsimp [f] at hfx
  omega

end OpenQuestions

end

end Papers.arxiv_2101_10770
