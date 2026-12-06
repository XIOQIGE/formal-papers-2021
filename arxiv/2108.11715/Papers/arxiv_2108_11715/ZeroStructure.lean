module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Son Doan, Peter E. Kloeden,
   "Attractors of Caputo fractional differential equations with triangular vector fields",
   arXiv:2108.11715 (v1), https://arxiv.org/abs/2108.11715. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11715.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Finset.Sort

/-!
# Zero-Set Structure for Scalar and Product-Triangular Dissipative Vector Fields

This module establishes the zero-set structure of $C^1$ dissipative non-degenerate scalar vector
fields (odd number of isolated zeros with alternating signs of $g$ and $g'$), local linear and
quadratic comparison bounds near zeros, and the sign/regularity/dissipativity factorization of
product-triangular vector fields in $\mathbb{R}^d$.

## Source correspondence

- Section 2, Remark 2.1 and Eqs. \eqref{New_Eq1}–\eqref{New_Eq2}
  (`AttractorFDE_Revision.tex:164-182`):
  `zeroSet_subset_Icc`, `pos_of_lt_neg_sqrt`, `neg_of_gt_sqrt`, `zeroSet_finite`,
  `zeroSet_nonempty`, `zeroSet_sign_flip_at_zero`, `exists_odd_enum_zeroSet`.
- Section 2, linear and quadratic lower/upper comparison bounds used in Propositions 2.3–2.5
  and Eq. \eqref{Step1} (`AttractorFDE_Revision.tex:275-286, 347-357, 392-405`):
  `exists_linear_lower_bound_left`, `exists_linear_upper_bound_right`,
  `exists_quad_lower_bound_heteroclinic_left`, `exists_quad_upper_bound_heteroclinic_right`.
- Section 3, structural properties of product-triangular vector fields
  Eq. \eqref{CaputoFDE_Triangularform} (`AttractorFDE_Revision.tex:532-555`):
  `triangular_h_ne_zero`, `triangular_f_not_all_zero`, `triangular_h_contDiff`,
  `triangular_f_contDiff`, `triangular_h_const_sign`, `normH`, `normF`,
  `isProductTriangular_norm`, `normH_pos`, `normH_contDiff`, `normF_contDiff`,
  `zeroSet_normF`, `isNonDegenerateZeros_normF`, `isDissipativeScalar_normF`,
  `zeroSetVec_eq_pi`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2108_11715

open Set Filter Topology

/-! ### Part 1: Scalar dissipative non-degenerate vector fields -/

/-- Under the scalar dissipativity bound $g(x) x \le a - b x^2$ with $a, b > 0$, every zero of
$g$ lies in $[-\sqrt{a / b}, \sqrt{a / b}]$. -/
theorem zeroSet_subset_Icc {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdiss : ∀ x : ℝ, g x * x ≤ a - b * x ^ 2) :
    zeroSet g ⊆ Icc (-Real.sqrt (a / b)) (Real.sqrt (a / b)) := by
  intro x hx
  rw [mem_zeroSet] at hx
  have h1 : 0 ≤ a - b * x ^ 2 := by simpa [hx] using hdiss x
  have h2 : x ^ 2 ≤ a / b := by
    rw [le_div_iff₀ hb]
    linarith
  have hsq : Real.sqrt (a / b) ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha.le hb.le)
  have h3 : |x| ≤ Real.sqrt (a / b) := by
    nlinarith [sq_abs x, Real.sqrt_nonneg (a / b), hsq, h2]
  exact abs_le.mp h3

/-- Under $g(x) x \le a - b x^2$ with $a, b > 0$, $g(x) > 0$ whenever $x < -\sqrt{a / b}$. -/
theorem pos_of_lt_neg_sqrt {g : ℝ → ℝ} {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdiss : ∀ y : ℝ, g y * y ≤ a - b * y ^ 2) (hx : x < -Real.sqrt (a / b)) :
    0 < g x := by
  have hR : 0 < Real.sqrt (a / b) := Real.sqrt_pos.mpr (div_pos ha hb)
  have hx_neg : x < 0 := by linarith
  have hsq : a / b < x ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg ha.le hb.le)]
    nlinarith
  have hab : a < b * x ^ 2 := by
    have := (div_lt_iff₀ hb).mp hsq
    linarith
  have hgx : g x * x < 0 := by linarith [hdiss x]
  nlinarith

/-- Under $g(x) x \le a - b x^2$ with $a, b > 0$, $g(x) < 0$ whenever $\sqrt{a / b} < x$. -/
theorem neg_of_gt_sqrt {g : ℝ → ℝ} {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdiss : ∀ y : ℝ, g y * y ≤ a - b * y ^ 2) (hx : Real.sqrt (a / b) < x) :
    g x < 0 := by
  have hR : 0 < Real.sqrt (a / b) := Real.sqrt_pos.mpr (div_pos ha hb)
  have hx_pos : 0 < x := by linarith
  have hsq : a / b < x ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg ha.le hb.le)]
    nlinarith
  have hab : a < b * x ^ 2 := by
    have := (div_lt_iff₀ hb).mp hsq
    linarith
  have hgx : g x * x < 0 := by linarith [hdiss x]
  nlinarith

private lemma exists_delta_slope_gt {g : ℝ → ℝ} {x c : ℝ}
    (hg : DifferentiableAt ℝ g x) (hx : g x = 0) (hc : c < deriv g x) :
    ∃ δ > 0, ∀ y : ℝ, y ≠ x → |y - x| < δ → c < g y / (y - x) := by
  have hlim : Tendsto (slope g x) (𝓝[≠] x) (𝓝 (deriv g x)) :=
    hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
  have hev : ∀ᶠ y in 𝓝[≠] x, c < slope g x y :=
    hlim.eventually (Ioi_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
  have h1 := h (by rwa [Real.dist_eq]) hy
  rwa [slope_def_field, hx, sub_zero] at h1

private lemma exists_delta_slope_lt {g : ℝ → ℝ} {x c : ℝ}
    (hg : DifferentiableAt ℝ g x) (hx : g x = 0) (hc : deriv g x < c) :
    ∃ δ > 0, ∀ y : ℝ, y ≠ x → |y - x| < δ → g y / (y - x) < c := by
  have hlim : Tendsto (slope g x) (𝓝[≠] x) (𝓝 (deriv g x)) :=
    hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
  have hev : ∀ᶠ y in 𝓝[≠] x, slope g x y < c :=
    hlim.eventually (Iio_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
  have h1 := h (by rwa [Real.dist_eq]) hy
  rwa [slope_def_field, hx, sub_zero] at h1

/-- Local sign change of a differentiable scalar function across a non-degenerate zero: if
$g'(x) > 0$, then $g < 0$ immediately to the left of $x$ and $g > 0$ immediately to the right;
if $g'(x) < 0$, then $g > 0$ immediately to the left and $g < 0$ immediately to the right. -/
theorem zeroSet_sign_flip_at_zero {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (hx : x ∈ zeroSet g) :
    (0 < deriv g x →
      ∃ δ > 0, (∀ y ∈ Ioo (x - δ) x, g y < 0) ∧ (∀ y ∈ Ioo x (x + δ), 0 < g y)) ∧
    (deriv g x < 0 →
      ∃ δ > 0, (∀ y ∈ Ioo (x - δ) x, 0 < g y) ∧ (∀ y ∈ Ioo x (x + δ), g y < 0)) := by
  rw [mem_zeroSet] at hx
  constructor
  · intro hd
    obtain ⟨δ, hδ, hslope⟩ := exists_delta_slope_gt hg hx (by linarith : 0 < deriv g x)
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro y hy
      have hdist : |y - x| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsub : y - x < 0 := sub_neg.mpr hy.2
      have := (lt_div_iff_of_neg hsub).mp (hslope y hy.2.ne hdist)
      linarith
    · intro y hy
      have hdist : |y - x| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsub : 0 < y - x := sub_pos.mpr hy.1
      have := (lt_div_iff₀ hsub).mp (hslope y hy.1.ne' hdist)
      linarith
  · intro hd
    obtain ⟨δ, hδ, hslope⟩ := exists_delta_slope_lt hg hx (by linarith : deriv g x < 0)
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro y hy
      have hdist : |y - x| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsub : y - x < 0 := sub_neg.mpr hy.2
      have := (div_lt_iff_of_neg hsub).mp (hslope y hy.2.ne hdist)
      linarith
    · intro y hy
      have hdist : |y - x| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsub : 0 < y - x := sub_pos.mpr hy.1
      have := (div_lt_iff₀ hsub).mp (hslope y hy.1.ne' hdist)
      linarith

/-- The zero set of a $C^1$ dissipative non-degenerate scalar vector field is finite. -/
theorem zeroSet_finite {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g) :
    (zeroSet g).Finite := by
  classical
  rw [isDissipativeScalar_iff] at hdiss
  rw [isNonDegenerateZeros_iff] at hnd
  rcases hdiss with ⟨a, ha, b, hb, hbd⟩
  have hsub : zeroSet g ⊆ Icc (-Real.sqrt (a / b)) (Real.sqrt (a / b)) :=
    zeroSet_subset_Icc ha hb hbd
  have hclosed : IsClosed (zeroSet g) := by
    have heq : zeroSet g = g ⁻¹' {0} := by ext x; simp [mem_zeroSet]
    rw [heq]
    exact isClosed_singleton.preimage hg.continuous
  have hcompact : IsCompact (zeroSet g) :=
    isCompact_Icc.of_isClosed_subset hclosed hsub
  have hisol : ∀ x ∈ zeroSet g, ∃ δ > 0, Metric.ball x δ ∩ zeroSet g ⊆ {x} := by
    intro x hx
    have hdiff : DifferentiableAt ℝ g x := (hg.differentiable one_ne_zero) x
    rcases lt_or_gt_of_ne (hnd x hx) with hlt | hgt
    · obtain ⟨δ, hδ, hL, hR⟩ := (zeroSet_sign_flip_at_zero hdiff hx).2 hlt
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      by_contra hyx
      have hdist : |y - x| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy.1
      have hgy : g y = 0 := mem_zeroSet.mp hy.2
      rcases lt_or_gt_of_ne hyx with hylt | hygt
      · linarith [hL y ⟨by linarith [(abs_lt.mp hdist).1], hylt⟩]
      · linarith [hR y ⟨hygt, by linarith [(abs_lt.mp hdist).2]⟩]
    · obtain ⟨δ, hδ, hL, hR⟩ := (zeroSet_sign_flip_at_zero hdiff hx).1 hgt
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      by_contra hyx
      have hdist : |y - x| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy.1
      have hgy : g y = 0 := mem_zeroSet.mp hy.2
      rcases lt_or_gt_of_ne hyx with hylt | hygt
      · linarith [hL y ⟨by linarith [(abs_lt.mp hdist).1], hylt⟩]
      · linarith [hR y ⟨hygt, by linarith [(abs_lt.mp hdist).2]⟩]
  let U : ℝ → Set ℝ := fun x ↦
    if hx : x ∈ zeroSet g then Metric.ball x (hisol x hx).choose else univ
  have hU : ∀ x ∈ zeroSet g, U x ∈ 𝓝 x := by
    intro x hx
    have hUx : U x = Metric.ball x (hisol x hx).choose := by
      dsimp only [U]
      split_ifs
      rfl
    rw [hUx]
    exact Metric.ball_mem_nhds x (hisol x hx).choose_spec.1
  obtain ⟨t, ht_sub, ht_cov⟩ := hcompact.elim_nhds_subcover U hU
  have hcov_fin : zeroSet g ⊆ (t : Set ℝ) := by
    intro y hy
    have hmem := ht_cov hy
    simp only [mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨x, hxt, hyU⟩
    have hx : x ∈ zeroSet g := ht_sub x hxt
    have hUx : U x = Metric.ball x (hisol x hx).choose := by
      dsimp only [U]
      split_ifs
      rfl
    rw [hUx] at hyU
    have hyx : y = x := mem_singleton_iff.mp ((hisol x hx).choose_spec.2 ⟨hyU, hy⟩)
    simpa [hyx] using hxt
  exact t.finite_toSet.subset hcov_fin

/-- Every $C^1$ dissipative scalar vector field has at least one zero. -/
theorem zeroSet_nonempty {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) :
    (zeroSet g).Nonempty := by
  rw [isDissipativeScalar_iff] at hdiss
  rcases hdiss with ⟨a, ha, b, hb, hbd⟩
  set R : ℝ := Real.sqrt (a / b) + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [Real.sqrt_nonneg (a / b)]
  have hpos : 0 < g (-R) := pos_of_lt_neg_sqrt ha hb hbd (by dsimp only [R]; linarith)
  have hneg : g R < 0 := neg_of_gt_sqrt ha hb hbd (by dsimp only [R]; linarith)
  have h0 : (0 : ℝ) ∈ Icc (g R) (g (-R)) := ⟨hneg.le, hpos.le⟩
  obtain ⟨x, _, hgx⟩ := intermediate_value_Icc' (by linarith) hg.continuous.continuousOn h0
  exact ⟨x, mem_zeroSet.mpr hgx⟩

private lemma const_sign_of_ne_zero_Ioo {g : ℝ → ℝ} (hg : Continuous g) {a b y : ℝ}
    (hne : ∀ x ∈ Ioo a b, g x ≠ 0) (hy : y ∈ Ioo a b) :
    (0 < g y → ∀ x ∈ Ioo a b, 0 < g x) ∧ (g y < 0 → ∀ x ∈ Ioo a b, g x < 0) := by
  constructor
  · intro hgy x hx
    by_contra hle
    push Not at hle
    rcases le_total x y with hxy | hyx
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hxy hg.continuousOn ⟨hle, hgy.le⟩
      exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩ hgz
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hyx hg.continuousOn ⟨hle, hgy.le⟩
      exact hne z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hgz
  · intro hgy x hx
    by_contra hge
    push Not at hge
    rcases le_total x y with hxy | hyx
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hxy hg.continuousOn ⟨hgy.le, hge⟩
      exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩ hgz
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hyx hg.continuousOn ⟨hgy.le, hge⟩
      exact hne z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hgz

private lemma exists_mem_Ioo_right {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ y : ℝ, y ∈ Ioo a b ∧ y ∈ Ioo a (a + δ) := by
  refine ⟨(a + min (a + δ) b) / 2, ?_, ?_⟩
  · have hlt : a < min (a + δ) b := lt_min (by linarith) hab
    exact ⟨by linarith, by linarith [min_le_right (a + δ) b]⟩
  · have hlt : a < min (a + δ) b := lt_min (by linarith) hab
    exact ⟨by linarith, by linarith [min_le_left (a + δ) b]⟩

private lemma exists_mem_Ioo_left {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ y : ℝ, y ∈ Ioo a b ∧ y ∈ Ioo (b - δ) b := by
  refine ⟨(max a (b - δ) + b) / 2, ?_, ?_⟩
  · have hlt : max a (b - δ) < b := max_lt hab (by linarith)
    exact ⟨by linarith [le_max_left a (b - δ)], by linarith⟩
  · have hlt : max a (b - δ) < b := max_lt hab (by linarith)
    exact ⟨by linarith [le_max_right a (b - δ)], by linarith⟩

/-- Structure of the zero set of a $C^1$ dissipative non-degenerate scalar vector field: there
exists $k \in \mathbb{N}$ and a strictly increasing enumeration `xs : Fin (2 * k + 1) → ℝ` of
`zeroSet g` with `xs 0 = sInf (zeroSet g)` and `xs (2 * k) = sSup (zeroSet g)`, such that $g$
alternates sign on all $2k + 2$ complementary intervals (positive on $(-\infty, x_0)$ and
$(x_{2i+1}, x_{2i+2})$, negative on $(x_{2i}, x_{2i+1})$ and $(x_{2k}, \infty)$), and $g'$
alternates sign at the zeros (negative at even 0-based indices `2 * i`, positive at odd 0-based
indices `2 * i + 1`).

Index correspondence with 1-based notation $x_1 < x_2 < \dots < x_{2k+1}$:
- Stable zeros $x_{2i+1}$ ($i = 0, \dots, k$, $g' < 0$) correspond to `xs ⟨2 * i, _⟩`.
- Unstable zeros $x_{2j+2}$ ($j = 0, \dots, k - 1$, $g' > 0$) correspond to `xs ⟨2 * j + 1, _⟩`.
- Positive intervals: $(-\infty, x_0)$ and $(x_{2j+1}, x_{2j+2})$ for $j = 0, \dots, k - 1$.
- Negative intervals: $(x_{2j}, x_{2j+1})$ for $j = 0, \dots, k - 1$ and $(x_{2k}, \infty)$. -/
theorem exists_odd_enum_zeroSet {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g) :
    ∃ (k : ℕ) (xs : Fin (2 * k + 1) → ℝ),
      StrictMono xs ∧
      Set.range xs = zeroSet g ∧
      xs ⟨0, by omega⟩ = sInf (zeroSet g) ∧
      xs ⟨2 * k, by omega⟩ = sSup (zeroSet g) ∧
      (∀ x < xs ⟨0, by omega⟩, 0 < g x) ∧
      (∀ x > xs ⟨2 * k, by omega⟩, g x < 0) ∧
      (∀ i : Fin k, ∀ x ∈ Ioo (xs ⟨2 * i.1, by omega⟩) (xs ⟨2 * i.1 + 1, by omega⟩), g x < 0) ∧
      (∀ i : Fin k, ∀ x ∈ Ioo (xs ⟨2 * i.1 + 1, by omega⟩) (xs ⟨2 * i.1 + 2, by omega⟩), 0 < g x) ∧
      (∀ i : Fin (k + 1), deriv g (xs ⟨2 * i.1, by omega⟩) < 0) ∧
      (∀ i : Fin k, 0 < deriv g (xs ⟨2 * i.1 + 1, by omega⟩)) := by
  have hfin : (zeroSet g).Finite := zeroSet_finite hg hdiss hnd
  have hne : (zeroSet g).Nonempty := zeroSet_nonempty hg hdiss
  rw [isDissipativeScalar_iff] at hdiss
  rw [isNonDegenerateZeros_iff] at hnd
  set S : Finset ℝ := hfin.toFinset
  have hS_coe : (S : Set ℝ) = zeroSet g := hfin.coe_toFinset
  set n : ℕ := S.card
  have hn0 : 0 < n := by
    rw [Finset.card_pos]
    rcases hne with ⟨x, hx⟩
    exact ⟨x, by rwa [← Finset.mem_coe, hS_coe]⟩
  set e : Fin n ↪o ℝ := S.orderEmbOfFin rfl
  have he_range : Set.range e = zeroSet g := by
    rw [Finset.range_orderEmbOfFin, hS_coe]
  have he_mem : ∀ j : Fin n, e j ∈ zeroSet g := fun j ↦ by
    rw [← he_range]; exact mem_range_self j
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ g x := hg.differentiable one_ne_zero
  have hno_zero_Ioo : ∀ j (hj1 : j + 1 < n),
      ∀ x ∈ Ioo (e ⟨j, by omega⟩) (e ⟨j + 1, hj1⟩), g x ≠ 0 := by
    intro j hj1 x hx hgx
    have hxmem : x ∈ Set.range e := by rw [he_range, mem_zeroSet]; exact hgx
    rcases hxmem with ⟨m, rfl⟩
    have hm1 : j < m.1 := (e.strictMono.lt_iff_lt).mp hx.1
    have hm2 : m.1 < j + 1 := (e.strictMono.lt_iff_lt).mp hx.2
    omega
  have hpos_left : ∀ x < e ⟨0, hn0⟩, 0 < g x := by
    rcases hdiss with ⟨a, ha, b, hb, hbd⟩
    intro x hx
    set R : ℝ := max (Real.sqrt (a / b) + 1) (|x| + 1)
    have hR1 : Real.sqrt (a / b) + 1 ≤ R := le_max_left _ _
    have hR2 : |x| + 1 ≤ R := le_max_right _ _
    have hnegR_lt : -R < x := by linarith [neg_abs_le x]
    have hposR : 0 < g (-R) := pos_of_lt_neg_sqrt ha hb hbd (by linarith)
    by_contra hle
    push Not at hle
    obtain ⟨z, hz, hgz⟩ :=
      intermediate_value_Icc' hnegR_lt.le hg.continuous.continuousOn ⟨hle, hposR.le⟩
    have hzmem : z ∈ Set.range e := by rw [he_range, mem_zeroSet]; exact hgz
    rcases hzmem with ⟨m, rfl⟩
    have hm0 : e ⟨0, hn0⟩ ≤ e m := e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m.1))
    linarith [hz.2]
  have hneg_right : ∀ x > e ⟨n - 1, by omega⟩, g x < 0 := by
    rcases hdiss with ⟨a, ha, b, hb, hbd⟩
    intro x hx
    set R : ℝ := max (Real.sqrt (a / b) + 1) (|x| + 1)
    have hR1 : Real.sqrt (a / b) + 1 ≤ R := le_max_left _ _
    have hR2 : |x| + 1 ≤ R := le_max_right _ _
    have hx_lt_R : x < R := by linarith [le_abs_self x]
    have hnegR : g R < 0 := neg_of_gt_sqrt ha hb hbd (by linarith)
    by_contra hge
    push Not at hge
    obtain ⟨z, hz, hgz⟩ :=
      intermediate_value_Icc' hx_lt_R.le hg.continuous.continuousOn ⟨hnegR.le, hge⟩
    have hzmem : z ∈ Set.range e := by rw [he_range, mem_zeroSet]; exact hgz
    rcases hzmem with ⟨m, rfl⟩
    have hmlast : e m ≤ e ⟨n - 1, by omega⟩ :=
      e.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt m.2))
    linarith [hz.1]
  have hind : ∀ j (hj : j < n),
      (Even j → deriv g (e ⟨j, hj⟩) < 0 ∧
        ∀ (hj1 : j + 1 < n), ∀ x ∈ Ioo (e ⟨j, hj⟩) (e ⟨j + 1, hj1⟩), g x < 0) ∧
      (Odd j → 0 < deriv g (e ⟨j, hj⟩) ∧
        ∀ (hj1 : j + 1 < n), ∀ x ∈ Ioo (e ⟨j, hj⟩) (e ⟨j + 1, hj1⟩), 0 < g x) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨fun _ ↦ ?_, fun hodd ↦ False.elim (Nat.not_odd_zero hodd)⟩
      have hd_neg : deriv g (e ⟨0, hj⟩) < 0 := by
        rcases lt_or_gt_of_ne (hnd _ (he_mem ⟨0, hj⟩)) with hlt | hgt
        · exact hlt
        · obtain ⟨δ, hδ, hL, _⟩ :=
            (zeroSet_sign_flip_at_zero (hdiff _) (he_mem ⟨0, hj⟩)).1 hgt
          linarith [hL (e ⟨0, hj⟩ - δ / 2) ⟨by linarith, by linarith⟩,
            hpos_left (e ⟨0, hj⟩ - δ / 2) (by linarith)]
      refine ⟨hd_neg, fun hj1 ↦ ?_⟩
      obtain ⟨δ, hδ, _, hR⟩ :=
        (zeroSet_sign_flip_at_zero (hdiff _) (he_mem ⟨0, hj⟩)).2 hd_neg
      have hlt : e ⟨0, hj⟩ < e ⟨1, hj1⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      obtain ⟨y, hy1, hy2⟩ := exists_mem_Ioo_right hlt hδ
      exact (const_sign_of_ne_zero_Ioo hg.continuous (hno_zero_Ioo 0 hj1) hy1).2 (hR y hy2)
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      have hlt_prev : e ⟨j, hj'⟩ < e ⟨j + 1, hj⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      constructor
      · intro heven
        have hprev_pos : ∀ x ∈ Ioo (e ⟨j, hj'⟩) (e ⟨j + 1, hj⟩), 0 < g x :=
          ((ih hj').2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven))).2 hj
        have hd_neg : deriv g (e ⟨j + 1, hj⟩) < 0 := by
          rcases lt_or_gt_of_ne (hnd _ (he_mem ⟨j + 1, hj⟩)) with hlt | hgt
          · exact hlt
          · obtain ⟨δ, hδ, hL, _⟩ :=
              (zeroSet_sign_flip_at_zero (hdiff _) (he_mem ⟨j + 1, hj⟩)).1 hgt
            obtain ⟨y, hy1, hy2⟩ := exists_mem_Ioo_left hlt_prev hδ
            linarith [hprev_pos y hy1, hL y hy2]
        refine ⟨hd_neg, fun hj1 ↦ ?_⟩
        obtain ⟨δ, hδ, _, hR⟩ :=
          (zeroSet_sign_flip_at_zero (hdiff _) (he_mem ⟨j + 1, hj⟩)).2 hd_neg
        have hlt_next : e ⟨j + 1, hj⟩ < e ⟨j + 2, hj1⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr (by omega))
        obtain ⟨y, hy1, hy2⟩ := exists_mem_Ioo_right hlt_next hδ
        exact (const_sign_of_ne_zero_Ioo hg.continuous
          (hno_zero_Ioo (j + 1) hj1) hy1).2 (hR y hy2)
      · intro hodd
        have hprev_neg : ∀ x ∈ Ioo (e ⟨j, hj'⟩) (e ⟨j + 1, hj⟩), g x < 0 :=
          ((ih hj').1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))).2 hj
        have hd_pos : 0 < deriv g (e ⟨j + 1, hj⟩) := by
          rcases lt_or_gt_of_ne (hnd _ (he_mem ⟨j + 1, hj⟩)) with hlt | hgt
          · obtain ⟨δ, hδ, hL, _⟩ :=
              (zeroSet_sign_flip_at_zero (hdiff _) (he_mem ⟨j + 1, hj⟩)).2 hlt
            obtain ⟨y, hy1, hy2⟩ := exists_mem_Ioo_left hlt_prev hδ
            linarith [hprev_neg y hy1, hL y hy2]
          · exact hgt
        refine ⟨hd_pos, fun hj1 ↦ ?_⟩
        obtain ⟨δ, hδ, _, hR⟩ :=
          (zeroSet_sign_flip_at_zero (hdiff _) (he_mem ⟨j + 1, hj⟩)).1 hd_pos
        have hlt_next : e ⟨j + 1, hj⟩ < e ⟨j + 2, hj1⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr (by omega))
        obtain ⟨y, hy1, hy2⟩ := exists_mem_Ioo_right hlt_next hδ
        exact (const_sign_of_ne_zero_Ioo hg.continuous
          (hno_zero_Ioo (j + 1) hj1) hy1).1 (hR y hy2)
  have hlast_deriv_neg : deriv g (e ⟨n - 1, by omega⟩) < 0 := by
    rcases lt_or_gt_of_ne (hnd _ (he_mem ⟨n - 1, by omega⟩)) with hlt | hgt
    · exact hlt
    · obtain ⟨δ, hδ, _, hR⟩ :=
        (zeroSet_sign_flip_at_zero (hdiff _) (he_mem ⟨n - 1, by omega⟩)).1 hgt
      linarith [hR (e ⟨n - 1, by omega⟩ + δ / 2) ⟨by linarith, by linarith⟩,
        hneg_right (e ⟨n - 1, by omega⟩ + δ / 2) (by linarith)]
  have heven_last : Even (n - 1) := by
    rcases Nat.even_or_odd (n - 1) with hev | hodd
    · exact hev
    · linarith [((hind (n - 1) (by omega)).2 hodd).1]
  rcases heven_last with ⟨k, hk⟩
  have hn_eq : n = 2 * k + 1 := by omega
  let xs : Fin (2 * k + 1) → ℝ := fun i ↦ e ⟨i.1, by omega⟩
  refine ⟨k, xs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  · rw [← he_range]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.1, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.1, by omega⟩, rfl⟩
  · have hleast : IsLeast (zeroSet g) (xs ⟨0, by omega⟩) := by
      refine ⟨he_mem ⟨0, by omega⟩, fun y hy ↦ ?_⟩
      rw [← he_range] at hy
      rcases hy with ⟨m, rfl⟩
      exact e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m.1))
    exact hleast.csInf_eq.symm
  · have hgreatest : IsGreatest (zeroSet g) (xs ⟨2 * k, by omega⟩) := by
      refine ⟨he_mem ⟨2 * k, by omega⟩, fun y hy ↦ ?_⟩
      rw [← he_range] at hy
      rcases hy with ⟨m, rfl⟩
      have hm : m.1 ≤ 2 * k := by omega
      exact e.monotone (Fin.mk_le_mk.mpr hm)
    exact hgreatest.csSup_eq.symm
  · exact fun x hx ↦ hpos_left x hx
  · intro x hx
    have hidx : (⟨n - 1, by omega⟩ : Fin n) = ⟨2 * k, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    exact hneg_right x (by simpa [xs, hidx] using hx)
  · intro i x hx
    exact ((hind (2 * i.1) (by omega)).1 ⟨i.1, by ring⟩).2 (by omega) x hx
  · intro i x hx
    exact ((hind (2 * i.1 + 1) (by omega)).2 ⟨i.1, by ring⟩).2 (by omega) x hx
  · intro i
    exact ((hind (2 * i.1) (by omega)).1 ⟨i.1, by ring⟩).1
  · intro i
    exact ((hind (2 * i.1 + 1) (by omega)).2 ⟨i.1, by ring⟩).1

/-! ### Local linear and quadratic comparison bounds near zeros -/

/-- If $f \in C^1(\mathbb{R})$ satisfies $f(0) = 0$, $f'(0) < 0$, and $f > 0$ on $[\zeta, 0)$ for
some $\zeta < 0$, then there exists $\gamma > 0$ such that $\gamma |y| \le f(y)$ for all
$y \in [\zeta, 0]$. -/
theorem exists_linear_lower_bound_left {f : ℝ → ℝ} {ζ : ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hd0 : deriv f 0 < 0)
    (hζ : ζ < 0) (hpos : ∀ y ∈ Ico ζ 0, 0 < f y) :
    ∃ γ > 0, ∀ y ∈ Icc ζ 0, γ * |y| ≤ f y := by
  have hdiff0 : DifferentiableAt ℝ f 0 := (hf.differentiable one_ne_zero) 0
  obtain ⟨δ₀, hδ₀, hslope⟩ :=
    exists_delta_slope_lt hdiff0 hf0 (by linarith : deriv f 0 < deriv f 0 / 2)
  set δ : ℝ := min δ₀ (-ζ / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ_le1 : δ ≤ δ₀ := min_le_left _ _
  have hδ_le2 : δ ≤ -ζ / 2 := min_le_right _ _
  have hne : (Icc ζ (-δ)).Nonempty := ⟨ζ, left_mem_Icc.mpr (by linarith)⟩
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := isCompact_Icc.exists_isMinOn hne hf.continuous.continuousOn
  have hm_pos : 0 < f y₀ := hpos y₀ ⟨hy₀_mem.1, by linarith [hy₀_mem.2]⟩
  set c₁ : ℝ := -deriv f 0 / 2
  set c₂ : ℝ := f y₀ / (-ζ)
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; linarith
  have hc₂ : 0 < c₂ := div_pos hm_pos (by linarith)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy.2 with rfl | hy_neg
  · simp [hf0]
  · rw [abs_of_neg hy_neg]
    rcases le_or_gt y (-δ) with hy_le | hy_gt
    · have hmin : f y₀ ≤ f y := hy₀_min ⟨hy.1, hy_le⟩
      have h1 : c₂ * (-y) ≤ f y₀ := by
        have hle_neg : -y ≤ -ζ := by linarith [hy.1]
        calc c₂ * (-y) ≤ c₂ * (-ζ) := by gcongr
          _ = f y₀ := div_mul_cancel₀ _ (by linarith)
      calc min c₁ c₂ * (-y) ≤ c₂ * (-y) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ ≤ f y₀ := h1
        _ ≤ f y := hmin
    · have hdist : |y - 0| < δ₀ := by rw [sub_zero, abs_of_neg hy_neg]; linarith
      have hdiv : f y / y < deriv f 0 / 2 := by simpa [sub_zero] using hslope y hy_neg.ne hdist
      have hfy : c₁ * (-y) < f y := by
        have := (div_lt_iff_of_neg hy_neg).mp hdiv
        dsimp only [c₁]
        linarith
      calc min c₁ c₂ * (-y) ≤ c₁ * (-y) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ ≤ f y := hfy.le

/-- If $f \in C^1(\mathbb{R})$ satisfies $f(0) = 0$, $f'(0) < 0$, and $f < 0$ on $(0, \zeta]$ for
some $\zeta > 0$, then there exists $\gamma > 0$ such that $f(y) \le -\gamma y$ for all
$y \in [0, \zeta]$. -/
theorem exists_linear_upper_bound_right {f : ℝ → ℝ} {ζ : ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hd0 : deriv f 0 < 0)
    (hζ : 0 < ζ) (hneg : ∀ y ∈ Ioc 0 ζ, f y < 0) :
    ∃ γ > 0, ∀ y ∈ Icc 0 ζ, f y ≤ -(γ * y) := by
  let f' : ℝ → ℝ := fun y ↦ -f (-y)
  have hf' : ContDiff ℝ 1 f' := (hf.comp contDiff_neg).neg
  have hf'0 : f' 0 = 0 := by simp [f', hf0]
  have hd'0 : deriv f' 0 < 0 := by
    have hdiff0 : DifferentiableAt ℝ f (-(0 : ℝ)) := by
      simpa using (hf.differentiable one_ne_zero) (0 : ℝ)
    have h1 : HasDerivAt (fun y : ℝ ↦ f (-y)) (deriv f (-(0 : ℝ)) * (-1)) (0 : ℝ) :=
      hdiff0.hasDerivAt.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have h2 : HasDerivAt f' (-(deriv f (-(0 : ℝ)) * (-1))) (0 : ℝ) := h1.neg
    rw [h2.deriv, neg_zero]
    linarith
  have hpos' : ∀ y ∈ Ico (-ζ) 0, 0 < f' y := by
    intro y hy
    have := hneg (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simp only [f']
    linarith
  obtain ⟨γ, hγ, hbd⟩ := exists_linear_lower_bound_left hf' hf'0 hd'0 (by linarith) hpos'
  refine ⟨γ, hγ, fun y hy ↦ ?_⟩
  have h1 := hbd (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simp only [f', neg_neg, abs_neg, abs_of_nonneg hy.1] at h1
  linarith

/-- If $g \in C^1(\mathbb{R})$ satisfies $g(a) = g(0) = 0$ with $a < 0$, $g'(a) > 0$, $g'(0) < 0$,
and $g > 0$ on $(a, 0)$, then there exists $\gamma > 0$ such that
$\gamma (y - a) |y| \le g(y)$ for all $y \in [a, 0]$. -/
theorem exists_quad_lower_bound_heteroclinic_left {g : ℝ → ℝ} {a : ℝ}
    (hg : ContDiff ℝ 1 g) (ha : a < 0) (hga : g a = 0) (hg0 : g 0 = 0)
    (hda : 0 < deriv g a) (hd0 : deriv g 0 < 0) (hpos : ∀ y ∈ Ioo a 0, 0 < g y) :
    ∃ γ > 0, ∀ y ∈ Icc a 0, γ * (y - a) * |y| ≤ g y := by
  have hdiffa : DifferentiableAt ℝ g a := (hg.differentiable one_ne_zero) a
  have hdiff0 : DifferentiableAt ℝ g 0 := (hg.differentiable one_ne_zero) 0
  obtain ⟨δ₁₀, hδ₁₀, hslope_a⟩ :=
    exists_delta_slope_gt hdiffa hga (by linarith : deriv g a / 2 < deriv g a)
  obtain ⟨δ₂₀, hδ₂₀, hslope_0⟩ :=
    exists_delta_slope_lt hdiff0 hg0 (by linarith : deriv g 0 < deriv g 0 / 2)
  set δ₁ : ℝ := min δ₁₀ (-a / 3)
  set δ₂ : ℝ := min δ₂₀ (-a / 3)
  have hδ₁ : 0 < δ₁ := lt_min hδ₁₀ (by linarith)
  have hδ₂ : 0 < δ₂ := lt_min hδ₂₀ (by linarith)
  have hδ₁_le1 : δ₁ ≤ δ₁₀ := min_le_left _ _
  have hδ₁_le2 : δ₁ ≤ -a / 3 := min_le_right _ _
  have hδ₂_le1 : δ₂ ≤ δ₂₀ := min_le_left _ _
  have hδ₂_le2 : δ₂ ≤ -a / 3 := min_le_right _ _
  have hne_mid : (Icc (a + δ₁) (-δ₂)).Nonempty := ⟨a + δ₁, left_mem_Icc.mpr (by linarith)⟩
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne_mid hg.continuous.continuousOn
  have hm_pos : 0 < g y₀ := hpos y₀ ⟨by linarith [hy₀_mem.1], by linarith [hy₀_mem.2]⟩
  set c₁ : ℝ := (deriv g a / 2) / (-a)
  set c₂ : ℝ := (-deriv g 0 / 2) / (-a)
  set c₃ : ℝ := g y₀ / (a ^ 2)
  have hc₁ : 0 < c₁ := div_pos (by linarith) (by linarith)
  have hc₂ : 0 < c₂ := div_pos (by linarith) (by linarith)
  have hc₃ : 0 < c₃ := div_pos hm_pos (sq_pos_of_neg ha)
  set γ : ℝ := min (min c₁ c₂) c₃
  have hγ_pos : 0 < γ := lt_min (lt_min hc₁ hc₂) hc₃
  refine ⟨γ, hγ_pos, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy.1 with rfl | hya
  · simp [hga]
  rcases eq_or_lt_of_le hy.2 with rfl | hy0
  · simp [hg0]
  rw [abs_of_neg hy0]
  have hya_pos : 0 < y - a := by linarith
  have hny_pos : 0 < -y := by linarith
  have hya_le : y - a ≤ -a := by linarith
  have hny_le : -y ≤ -a := by linarith
  have hna_pos : 0 < -a := by linarith
  by_cases hleft : y < a + δ₁
  · have hdist : |y - a| < δ₁₀ := by rw [abs_of_pos hya_pos]; linarith
    have hgy : (deriv g a / 2) * (y - a) < g y :=
      (lt_div_iff₀ hya_pos).mp (hslope_a y hya.ne' hdist)
    have hγ_le : γ ≤ c₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    calc γ * (y - a) * (-y)
        ≤ c₁ * (y - a) * (-a) := by gcongr
      _ = c₁ * (-a) * (y - a) := by ring
      _ = (deriv g a / 2) * (y - a) := by
          simp only [c₁]
          rw [div_mul_cancel₀ _ hna_pos.ne']
      _ ≤ g y := hgy.le
  · push Not at hleft
    by_cases hright : -δ₂ < y
    · have hdist : |y - 0| < δ₂₀ := by rw [sub_zero, abs_of_neg hy0]; linarith
      have hdiv : g y / y < deriv g 0 / 2 := by simpa [sub_zero] using hslope_0 y hy0.ne hdist
      have hgy : (-deriv g 0 / 2) * (-y) < g y := by
        have := (div_lt_iff_of_neg hy0).mp hdiv
        linarith
      have hγ_le : γ ≤ c₂ := le_trans (min_le_left _ _) (min_le_right _ _)
      calc γ * (y - a) * (-y)
          ≤ c₂ * (-a) * (-y) := by gcongr
        _ = (-deriv g 0 / 2) * (-y) := by
            simp only [c₂]
            rw [div_mul_cancel₀ _ hna_pos.ne']
        _ ≤ g y := hgy.le
    · push Not at hright
      have hmin : g y₀ ≤ g y := hy₀_min ⟨hleft, hright⟩
      have hγ_le : γ ≤ c₃ := min_le_right _ _
      have hc3a : 0 ≤ c₃ * (-a) := mul_nonneg hc₃.le hna_pos.le
      calc γ * (y - a) * (-y)
          ≤ c₃ * (-a) * (-a) := by gcongr
        _ = g y₀ := by
            simp only [c₃]
            have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne
            rw [mul_assoc, neg_mul_neg, ← sq, div_mul_cancel₀ _ ha2]
        _ ≤ g y := hmin

/-- If $g \in C^1(\mathbb{R})$ satisfies $g(0) = g(b) = 0$ with $b > 0$, $g'(0) < 0$, $g'(b) > 0$,
and $g < 0$ on $(0, b)$, then there exists $\gamma > 0$ such that
$g(y) \le -\gamma (b - y) y$ for all $y \in [0, b]$. -/
theorem exists_quad_upper_bound_heteroclinic_right {g : ℝ → ℝ} {b : ℝ}
    (hg : ContDiff ℝ 1 g) (hb : 0 < b) (hg0 : g 0 = 0) (hgb : g b = 0)
    (hd0 : deriv g 0 < 0) (hdb : 0 < deriv g b) (hneg : ∀ y ∈ Ioo 0 b, g y < 0) :
    ∃ γ > 0, ∀ y ∈ Icc 0 b, g y ≤ -(γ * (b - y) * y) := by
  let g' : ℝ → ℝ := fun y ↦ -g (-y)
  have hg' : ContDiff ℝ 1 g' := (hg.comp contDiff_neg).neg
  have hg'a : g' (-b) = 0 := by simp [g', hgb]
  have hg'0 : g' 0 = 0 := by simp [g', hg0]
  have hderiv_g' : ∀ x : ℝ, deriv g' x = deriv g (-x) := by
    intro x
    have hdiff : DifferentiableAt ℝ g (-x) := (hg.differentiable one_ne_zero) (-x)
    have h1 : HasDerivAt (fun y : ℝ ↦ g (-y)) (deriv g (-x) * (-1)) x :=
      hdiff.hasDerivAt.comp x (hasDerivAt_neg x)
    have h2 : HasDerivAt g' (-(deriv g (-x) * (-1))) x := h1.neg
    rw [h2.deriv]
    ring
  have hda' : 0 < deriv g' (-b) := by simpa [hderiv_g'] using hdb
  have hd0' : deriv g' 0 < 0 := by simpa [hderiv_g'] using hd0
  have hpos' : ∀ y ∈ Ioo (-b) 0, 0 < g' y := by
    intro y hy
    have := hneg (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simp only [g']
    linarith
  obtain ⟨γ, hγ, hbd⟩ :=
    exists_quad_lower_bound_heteroclinic_left hg' (by linarith) hg'a hg'0 hda' hd0' hpos'
  refine ⟨γ, hγ, fun y hy ↦ ?_⟩
  have h1 := hbd (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simp only [g', neg_neg, abs_neg, abs_of_nonneg hy.1] at h1
  have hsub : -y - -b = b - y := by ring
  rw [hsub] at h1
  linarith

/-! ### Part 2: Product-triangular vector field structural lemmas -/

private noncomputable def embedVec {d : ℕ} (i : Fin d) (v : Fin i.1 → ℝ) (u : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun j : Fin d ↦
    if hlt : j.1 < i.1 then v ⟨j.1, hlt⟩
    else if j = i then u
    else 0

private lemma embedVec_apply_lt {d : ℕ} (i : Fin d) (v : Fin i.1 → ℝ) (u : ℝ)
    (j : Fin d) (hj : j.1 < i.1) :
    embedVec i v u j = v ⟨j.1, hj⟩ := by
  have hj' : j < i := hj
  simp [embedVec, hj']

private lemma embedVec_apply_self {d : ℕ} (i : Fin d) (v : Fin i.1 → ℝ) (u : ℝ) :
    embedVec i v u i = u := by
  simp [embedVec]

private lemma embedVec_apply_gt {d : ℕ} (i : Fin d) (v : Fin i.1 → ℝ) (u : ℝ)
    (j : Fin d) (hj : i.1 < j.1) :
    embedVec i v u j = 0 := by
  have hnotlt : ¬ j < i := not_lt.mpr (le_of_lt hj)
  have hne : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hj
  simp [embedVec, hnotlt, hne]

private lemma embedVec_zero_zero {d : ℕ} (i : Fin d) :
    embedVec i 0 0 = 0 := by
  ext j
  simp only [embedVec, PiLp.zero_apply]
  change (if hlt : j.1 < i.1 then (0 : Fin i.1 → ℝ) ⟨j.1, hlt⟩ else if j = i then 0 else 0) = 0
  split_ifs <;> rfl

private lemma norm_sq_embedVec_zero {d : ℕ} (i : Fin d) (u : ℝ) :
    ‖embedVec i 0 u‖ ^ 2 = u ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_eq_single i]
  · simp [embedVec_apply_self]
  · intro j _ hji
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
    · simp [embedVec_apply_lt i 0 u j hlt]
    · simp [embedVec_apply_gt i 0 u j hgt]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma inner_embedVec_eq {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (htri : IsProductTriangular g h f) (i : Fin d) (v : Fin i.1 → ℝ) (u : ℝ) :
    inner ℝ (embedVec i v u) (g (embedVec i v u)) =
      inner ℝ (embedVec i v 0) (g (embedVec i v 0)) + u * (h i v * f i u) := by
  rw [isProductTriangular_iff] at htri
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsplit : ∀ w : ℝ,
      (∑ j : Fin d, g (embedVec i v w) j * embedVec i v w j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1),
          g (embedVec i v w) j * embedVec i v w j) +
        g (embedVec i v w) i * embedVec i v w i := by
    intro w
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.1 < i.1)]
    congr 1
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      have hnotlt : ¬ j.1 < i.1 := (Finset.mem_filter.mp hj).2
      have hgt : i.1 < j.1 := by
        have hne : j.1 ≠ i.1 := fun hval ↦ hji (Fin.ext hval)
        omega
      rw [embedVec_apply_gt i v w j hgt, mul_zero]
    · intro hi
      exfalso
      exact hi (by simp)
  rw [hsplit u, hsplit 0]
  have hprefix :
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1),
        g (embedVec i v u) j * embedVec i v u j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1),
        g (embedVec i v 0) j * embedVec i v 0 j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
    have hxj : embedVec i v u j = embedVec i v 0 j := by
      rw [embedVec_apply_lt i v u j hjlt, embedVec_apply_lt i v 0 j hjlt]
    have hgj : g (embedVec i v u) j = g (embedVec i v 0) j := by
      rw [htri (embedVec i v u) j, htri (embedVec i v 0) j, hxj]
      congr 2
      ext k
      rw [embedVec_apply_lt i v u ⟨k.1, k.2.trans j.2⟩ (lt_trans k.2 hjlt),
          embedVec_apply_lt i v 0 ⟨k.1, k.2.trans j.2⟩ (lt_trans k.2 hjlt)]
    rw [hxj, hgj]
  rw [hprefix]
  have h0 : g (embedVec i v 0) i * embedVec i v 0 i = 0 := by
    rw [embedVec_apply_self, mul_zero]
  have hu : g (embedVec i v u) i * embedVec i v u i = u * (h i v * f i u) := by
    rw [htri (embedVec i v u) i, embedVec_apply_self]
    have harg : (fun j : Fin i.1 ↦ embedVec i v u ⟨j.1, j.2.trans i.2⟩) = v := by
      ext k
      exact embedVec_apply_lt i v u ⟨k.1, k.2.trans i.2⟩ k.2
    rw [harg, mul_comm]
  rw [h0, add_zero, hu]

private lemma sq_le_norm_sq_embedVec {d : ℕ} (i : Fin d) (v : Fin i.1 → ℝ) (u : ℝ) :
    u ^ 2 ≤ ‖embedVec i v u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hle := Finset.single_le_sum (f := fun j : Fin d ↦ ‖embedVec i v u j‖ ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa [embedVec_apply_self, Real.norm_eq_abs, sq_abs] using hle

/-- In a dissipative product-triangular vector field, every triangular coefficient $h_i(v)$ is
everywhere nonzero. -/
theorem triangular_h_ne_zero {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g) :
    ∀ (i : Fin d) (v : Fin i.1 → ℝ), h i v ≠ 0 := by
  rw [isDissipativeVec_iff] at hdiss
  rcases hdiss with ⟨a, _, b, hb, hbd⟩
  intro i v hzero
  set C : ℝ := inner ℝ (embedVec i v 0) (g (embedVec i v 0))
  have hle : ∀ u : ℝ, C ≤ a - b * u ^ 2 := by
    intro u
    have h1 := hbd (embedVec i v u)
    rw [inner_embedVec_eq htri i v u, hzero, zero_mul, mul_zero, add_zero] at h1
    have h2 : u ^ 2 ≤ ‖embedVec i v u‖ ^ 2 := sq_le_norm_sq_embedVec i v u
    nlinarith
  set M : ℝ := max 0 ((a - C) / b) + 1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hcontr := hle (Real.sqrt M)
  rw [Real.sq_sqrt hM] at hcontr
  have hM_gt : (a - C) / b < M := by dsimp only [M]; linarith [le_max_right (0 : ℝ) ((a - C) / b)]
  have hbM : a - C < b * M := by have := (div_lt_iff₀ hb).mp hM_gt; linarith
  linarith

/-- In a dissipative product-triangular vector field, no diagonal factor $f_i$ vanishes
identically. -/
theorem triangular_f_not_all_zero {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g) :
    ∀ i : Fin d, ∃ u : ℝ, f i u ≠ 0 := by
  rw [isDissipativeVec_iff] at hdiss
  rcases hdiss with ⟨a, _, b, hb, hbd⟩
  intro i
  by_contra hall
  push Not at hall
  set C : ℝ := inner ℝ (embedVec i 0 0) (g (embedVec i 0 0))
  have hle : ∀ u : ℝ, C ≤ a - b * u ^ 2 := by
    intro u
    have h1 := hbd (embedVec i 0 u)
    rw [inner_embedVec_eq htri i 0 u, hall u, mul_zero, mul_zero, add_zero] at h1
    have h2 : u ^ 2 ≤ ‖embedVec i 0 u‖ ^ 2 := sq_le_norm_sq_embedVec i 0 u
    nlinarith
  set M : ℝ := max 0 ((a - C) / b) + 1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hcontr := hle (Real.sqrt M)
  rw [Real.sq_sqrt hM] at hcontr
  have hM_gt : (a - C) / b < M := by dsimp only [M]; linarith [le_max_right (0 : ℝ) ((a - C) / b)]
  have hbM : a - C < b * M := by have := (div_lt_iff₀ hb).mp hM_gt; linarith
  linarith

/-- Every triangular coefficient $h_i$ of a $C^1$ dissipative product-triangular vector field is
$C^1$. -/
theorem triangular_h_contDiff {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g) :
    ∀ i : Fin d, ContDiff ℝ 1 (h i) := by
  intro i
  obtain ⟨u₀, hu₀⟩ := triangular_f_not_all_zero htri hdiss i
  have htri' := isProductTriangular_iff.mp htri
  have heq : h i = fun v ↦
      (f i u₀)⁻¹ * ((EuclideanSpace.equiv (Fin d) ℝ) (g (embedVec i v u₀)) i) := by
    ext v
    change h i v = (f i u₀)⁻¹ * g (embedVec i v u₀) i
    rw [htri' (embedVec i v u₀) i, embedVec_apply_self]
    have harg : (fun j : Fin i.1 ↦ embedVec i v u₀ ⟨j.1, j.2.trans i.2⟩) = v := by
      ext k
      exact embedVec_apply_lt i v u₀ ⟨k.1, k.2.trans i.2⟩ k.2
    rw [harg]
    field_simp [hu₀]
  rw [heq]
  have hembed_pi : ContDiff ℝ 1
      (fun v : Fin i.1 → ℝ ↦ fun j : Fin d ↦
        if hlt : j.1 < i.1 then v ⟨j.1, hlt⟩ else if j = i then u₀ else 0) := by
    refine contDiff_pi.mpr fun j ↦ ?_
    by_cases hlt : j.1 < i.1
    · simpa [hlt] using contDiff_apply ℝ (fun _ : Fin i.1 ↦ ℝ) ⟨j.1, hlt⟩
    · simpa [hlt] using contDiff_const
  have hembed : ContDiff ℝ 1 (fun v : Fin i.1 → ℝ ↦ embedVec i v u₀) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff.comp hembed_pi
  have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.equiv (Fin d) ℝ) x i) :=
    (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.contDiff
  exact contDiff_const.mul (hproj.comp (hg.comp hembed))

/-- Every diagonal scalar factor $f_i$ of a $C^1$ dissipative product-triangular vector field is
$C^1$. -/
theorem triangular_f_contDiff {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g) :
    ∀ i : Fin d, ContDiff ℝ 1 (f i) := by
  intro i
  have hh0 : h i 0 ≠ 0 := triangular_h_ne_zero htri hdiss i 0
  have htri' := isProductTriangular_iff.mp htri
  have heq : f i = fun u ↦
      (h i 0)⁻¹ * ((EuclideanSpace.equiv (Fin d) ℝ) (g (embedVec i 0 u)) i) := by
    ext u
    change f i u = (h i 0)⁻¹ * g (embedVec i 0 u) i
    rw [htri' (embedVec i 0 u) i, embedVec_apply_self]
    have harg : (fun j : Fin i.1 ↦ embedVec i 0 u ⟨j.1, j.2.trans i.2⟩) = 0 := by
      ext k
      exact embedVec_apply_lt i 0 u ⟨k.1, k.2.trans i.2⟩ k.2
    rw [harg]
    field_simp [hh0]
  rw [heq]
  have hembed_pi : ContDiff ℝ 1
      (fun u : ℝ ↦ fun j : Fin d ↦
        if hlt : j.1 < i.1 then (0 : Fin i.1 → ℝ) ⟨j.1, hlt⟩ else if j = i then u else 0) := by
    refine contDiff_pi.mpr fun j ↦ ?_
    by_cases hlt : j.1 < i.1
    · simpa [hlt] using contDiff_const
    · by_cases hji : j = i
      · have hfun :
            (fun u : ℝ ↦ if hlt' : j.1 < i.1 then (0 : Fin i.1 → ℝ) ⟨j.1, hlt'⟩
              else if j = i then u else 0) = id := by
          ext u
          simp [hji]
        rw [hfun]
        exact contDiff_id
      · simpa [hlt, hji] using contDiff_const
  have hembed : ContDiff ℝ 1 (fun u : ℝ ↦ embedVec i 0 u) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff.comp hembed_pi
  have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.equiv (Fin d) ℝ) x i) :=
    (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.contDiff
  exact contDiff_const.mul (hproj.comp (hg.comp hembed))

/-- Each triangular coefficient $h_i$ has constant strict sign on $\mathbb{R}^{i-1}$. -/
theorem triangular_h_const_sign {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g)
    (i : Fin d) :
    (∀ v : Fin i.1 → ℝ, 0 < h i v) ∨ (∀ v : Fin i.1 → ℝ, h i v < 0) := by
  have hne : ∀ v : Fin i.1 → ℝ, h i v ≠ 0 := triangular_h_ne_zero htri hdiss i
  have hcont : Continuous (h i) := (triangular_h_contDiff hg htri hdiss i).continuous
  have hpre : IsPreconnected (univ : Set (Fin i.1 → ℝ)) := isPreconnected_univ
  rcases lt_or_gt_of_ne (hne 0) with h0_neg | h0_pos
  · right
    intro v
    by_contra hge
    push Not at hge
    have hsub := hpre.intermediate_value (mem_univ 0) (mem_univ v) hcont.continuousOn
    rcases hsub ⟨h0_neg.le, hge⟩ with ⟨w, _, hw⟩
    exact hne w hw
  · left
    intro v
    by_contra hle
    push Not at hle
    have hsub := hpre.intermediate_value (mem_univ v) (mem_univ 0) hcont.continuousOn
    rcases hsub ⟨hle, h0_pos.le⟩ with ⟨w, _, hw⟩
    exact hne w hw

/-- Sign-normalized triangular coefficient $\tilde{h}_i(v) = \mathrm{sgn}(h_i(0)) h_i(v)$,
which is strictly positive everywhere when $g$ is $C^1$ and dissipative. -/
noncomputable def normH {d : ℕ} (h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ)
    (i : Fin d) (v : Fin i.1 → ℝ) : ℝ := by
  classical exact if 0 < h i 0 then h i v else -(h i v)

/-- Evaluation of `normH` when $h_i(0) > 0$. -/
lemma normH_of_pos {d : ℕ} {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ}
    {i : Fin d} {v : Fin i.1 → ℝ} (h0 : 0 < h i 0) :
    normH h i v = h i v := by
  classical
  change (if 0 < h i 0 then h i v else -(h i v)) = h i v
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot

/-- Evaluation of `normH` when $h_i(0) \le 0$. -/
lemma normH_of_nonpos {d : ℕ} {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ}
    {i : Fin d} {v : Fin i.1 → ℝ} (h0 : h i 0 ≤ 0) :
    normH h i v = -(h i v) := by
  classical
  change (if 0 < h i 0 then h i v else -(h i v)) = -(h i v)
  exact ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr h0)

/-- Evaluation lemma for `normH`. -/
@[simp]
lemma normH_apply {d : ℕ} (h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ)
    (i : Fin d) (v : Fin i.1 → ℝ) [Decidable (0 < h i 0)] :
    normH h i v = if 0 < h i 0 then h i v else -(h i v) := by
  by_cases h0 : 0 < h i 0
  · rw [normH_of_pos h0, ite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot]
  · rw [normH_of_nonpos (not_lt.mp h0), ite_eq_right_iff.mpr fun hpos ↦ absurd hpos h0]

/-- Sign-normalized diagonal scalar factor $\tilde{f}_i(u) = \mathrm{sgn}(h_i(0)) f_i(u)$. -/
noncomputable def normF {d : ℕ} (h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ)
    (f : Fin d → ℝ → ℝ) (i : Fin d) (u : ℝ) : ℝ := by
  classical exact if 0 < h i 0 then f i u else -(f i u)

/-- Evaluation of `normF` when $h_i(0) > 0$. -/
lemma normF_of_pos {d : ℕ} {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ}
    {f : Fin d → ℝ → ℝ} {i : Fin d} {u : ℝ} (h0 : 0 < h i 0) :
    normF h f i u = f i u := by
  classical
  change (if 0 < h i 0 then f i u else -(f i u)) = f i u
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot

/-- Evaluation of `normF` when $h_i(0) \le 0$. -/
lemma normF_of_nonpos {d : ℕ} {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ}
    {f : Fin d → ℝ → ℝ} {i : Fin d} {u : ℝ} (h0 : h i 0 ≤ 0) :
    normF h f i u = -(f i u) := by
  classical
  change (if 0 < h i 0 then f i u else -(f i u)) = -(f i u)
  exact ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr h0)

/-- Evaluation lemma for `normF`. -/
@[simp]
lemma normF_apply {d : ℕ} (h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ)
    (f : Fin d → ℝ → ℝ) (i : Fin d) (u : ℝ) [Decidable (0 < h i 0)] :
    normF h f i u = if 0 < h i 0 then f i u else -(f i u) := by
  by_cases h0 : 0 < h i 0
  · rw [normF_of_pos h0, ite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot]
  · rw [normF_of_nonpos (not_lt.mp h0), ite_eq_right_iff.mpr fun hpos ↦ absurd hpos h0]

/-- Sign normalization preserves the product-triangular factorization. -/
theorem isProductTriangular_norm {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (htri : IsProductTriangular g h f) :
    IsProductTriangular g (normH h) (normF h f) := by
  classical
  rw [isProductTriangular_iff] at htri ⊢
  intro x i
  rw [htri x i, normH_apply, normF_apply]
  split_ifs <;> ring

/-- Each normalized triangular factor `normH h i` is strictly positive everywhere. -/
theorem normH_pos {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g) :
    ∀ (i : Fin d) (v : Fin i.1 → ℝ), 0 < normH h i v := by
  classical
  intro i v
  rw [normH_apply]
  rcases triangular_h_const_sign hg htri hdiss i with hpos | hneg
  · split_ifs with h0
    · exact hpos v
    · exact absurd (hpos 0) h0
  · split_ifs with h0
    · linarith [hneg 0]
    · exact neg_pos.mpr (hneg v)

/-- Each normalized triangular factor `normH h i` is $C^1$. -/
theorem normH_contDiff {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g) :
    ∀ i : Fin d, ContDiff ℝ 1 (normH h i) := by
  classical
  intro i
  have hh := triangular_h_contDiff hg htri hdiss i
  by_cases h0 : 0 < h i 0
  · have heq : normH h i = h i := by ext v; simp [h0]
    rwa [heq]
  · have heq : normH h i = fun v ↦ -(h i v) := by ext v; simp [h0]
    rw [heq]
    exact hh.neg

/-- Each normalized diagonal factor `normF h f i` is $C^1$. -/
theorem normF_contDiff {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g) :
    ∀ i : Fin d, ContDiff ℝ 1 (normF h f i) := by
  classical
  intro i
  have hf := triangular_f_contDiff hg htri hdiss i
  by_cases h0 : 0 < h i 0
  · have heq : normF h f i = f i := by ext u; simp [h0]
    rwa [heq]
  · have heq : normF h f i = fun u ↦ -(f i u) := by ext u; simp [h0]
    rw [heq]
    exact hf.neg

/-- Sign normalization preserves the zero set of each diagonal factor $f_i$. -/
theorem zeroSet_normF {d : ℕ}
    (h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ) (f : Fin d → ℝ → ℝ) :
    ∀ i : Fin d, zeroSet (normF h f i) = zeroSet (f i) := by
  classical
  intro i
  ext u
  simp only [mem_zeroSet, normF_apply]
  split_ifs <;> simp

/-- Sign normalization preserves non-degeneracy of zeros of the diagonal factors. -/
theorem isNonDegenerateZeros_normF {d : ℕ}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hnd : IsTriangularNonDegenerate f) :
    IsTriangularNonDegenerate (normF h f) := by
  classical
  rw [isTriangularNonDegenerate_iff] at hnd ⊢
  intro i
  rw [isNonDegenerateZeros_iff]
  intro u hu
  rw [zeroSet_normF] at hu
  have hne : deriv (f i) u ≠ 0 := (isNonDegenerateZeros_iff.mp (hnd i)) u hu
  by_cases h0 : 0 < h i 0
  · have heq : normF h f i = f i := by ext w; simp [h0]
    rwa [heq]
  · have heq : normF h f i = -(f i) := by ext w; simp [h0]
    rw [heq, deriv.neg]
    exact neg_ne_zero.mpr hne

/-- Each normalized diagonal factor `normF h f i` of a $C^1$ dissipative product-triangular vector
field satisfies the scalar dissipativity condition. -/
theorem isDissipativeScalar_normF {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g) :
    ∀ i : Fin d, IsDissipativeScalar (normF h f i) := by
  have htri' : IsProductTriangular g (normH h) (normF h f) := isProductTriangular_norm htri
  have hdiss' := isDissipativeVec_iff.mp hdiss
  rcases hdiss' with ⟨a, ha, b, hb, hbd⟩
  intro i
  rw [isDissipativeScalar_iff]
  have hc : 0 < normH h i 0 := normH_pos hg htri hdiss i 0
  refine ⟨a / normH h i 0, div_pos ha hc, b / normH h i 0, div_pos hb hc, fun u ↦ ?_⟩
  have h1 := hbd (embedVec i 0 u)
  have hinner : inner ℝ (embedVec i 0 u) (g (embedVec i 0 u)) =
      normH h i 0 * (normF h f i u * u) := by
    rw [inner_embedVec_eq htri' i 0 u, embedVec_zero_zero, inner_zero_left, zero_add]
    ring
  rw [hinner, norm_sq_embedVec_zero] at h1
  have hdiv : normH h i 0 * (normF h f i u * u) / normH h i 0 ≤
      (a - b * u ^ 2) / normH h i 0 :=
    div_le_div_of_nonneg_right h1 hc.le
  rw [mul_div_cancel_left₀ _ hc.ne', sub_div, mul_div_right_comm] at hdiv
  exact hdiv

/-- The zero set of a dissipative product-triangular vector field is the Cartesian product of the
zero sets of its diagonal factors $f_i$. -/
theorem zeroSetVec_eq_pi {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (htri : IsProductTriangular g h f) (hdiss : IsDissipativeVec g) :
    zeroSetVec g = {x | ∀ i : Fin d, x i ∈ zeroSet (f i)} := by
  have htri' := isProductTriangular_iff.mp htri
  ext x
  simp only [mem_zeroSetVec, mem_ofPred_eq, mem_zeroSet]
  constructor
  · intro hx i
    have hi : g x i = 0 := by simp [hx]
    rw [htri' x i] at hi
    have hh : h i (fun j ↦ x ⟨j.1, j.2.trans i.2⟩) ≠ 0 :=
      triangular_h_ne_zero htri hdiss i _
    exact (mul_eq_zero.mp hi).resolve_left hh
  · intro hf
    ext i
    rw [htri' x i, hf i, mul_zero, PiLp.zero_apply]

end Papers.arxiv_2108_11715
