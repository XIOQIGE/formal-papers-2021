module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, Péter Maga, "Generic power
   series on subsets of the unit disk", arXiv:2101.08654, https://arxiv.org/abs/2101.08654.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08654.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real Lines, Half-Planes, and Convex Surround Geometry

Geometric lemmas on real lines, closed real half-planes, origin-centered half-planes, evasion under
shifts and scalings, and convex-hull/argument surround properties for coefficient sets `Λ ⊆ ℂ`.

## Main declarations

* `Papers.arxiv_2101_08654.isRealLine_iff`,
  `Papers.arxiv_2101_08654.isClosedRealHalfPlane_iff`: explicit characterizations of real lines
  and closed real half-planes in terms of `z ↦ (w * z).re`.
* `Papers.arxiv_2101_08654.isClosedRealHalfPlane_smul`,
  `Papers.arxiv_2101_08654.isClosedRealHalfPlane_translate`: invariance under nonzero complex
  scaling and translation.
* `Papers.arxiv_2101_08654.translate_add_evade`,
  `Papers.arxiv_2101_08654.translate_mul_evade`: evasion of a closed real half-plane is
  preserved under additive shifts when `1 ∉ closure U` and under nonzero multiplicative scalings.
* `Papers.arxiv_2101_08654.originHalfPlane_eq_im_nonneg_rotate`,
  `Papers.arxiv_2101_08654.isClosedRealHalfPlane_originHalfPlane`,
  `Papers.arxiv_2101_08654.originHalfPlane_zero`,
  `Papers.arxiv_2101_08654.originHalfPlane_neg_pi_div_two`: rotational description and basic
  cases of `originHalfPlane`.
* `Papers.arxiv_2101_08654.not_contained_in_realLine_iff`: characterization for `0, 1 ∈ Λ`.
* `Papers.arxiv_2101_08654.exists_get_around_convexHull`,
  `Papers.arxiv_2101_08654.exists_get_around_angles`,
  `Papers.arxiv_2101_08654.exists_reduce_absolute_value`,
  `Papers.arxiv_2101_08654.exists_small_absolute_value`: angular surround, norm reduction, and
  uniformly bounded lacunary power series when `Λ` lies in no `originHalfPlane α`.

## Source correspondence

Corresponds to `lemma:translate_add_evade` (`main.tex` line 144) and lines 241--283
(`lemma:get_around`, `lemma:reduce_absolute_value`, `lemma:small_absolute_value`) of
`arXiv:2101.08654`.
-/

public section

namespace Papers.arxiv_2101_08654

open Bornology Filter Metric Set Topology

/-! ### Real lines and closed real half-planes -/

private lemma mem_realSpan_iff_re_mul_eq_zero {v z : ℂ} (hv : v ≠ 0) :
    z ∈ Submodule.span ℝ {v} ↔ ((Complex.I * v⁻¹) * z).re = 0 := by
  rw [Submodule.mem_span_singleton]
  have hI : -Complex.I * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  constructor
  · rintro ⟨r, rfl⟩
    rw [Algebra.smul_def, Complex.coe_algebraMap]
    have hmul : Complex.I * v⁻¹ * ((r : ℂ) * v) = (r : ℂ) * Complex.I := by
      calc
        Complex.I * v⁻¹ * ((r : ℂ) * v) = (r : ℂ) * Complex.I * (v⁻¹ * v) := by ring
        _ = (r : ℂ) * Complex.I := by rw [inv_mul_cancel₀ hv, mul_one]
    rw [hmul]
    simp
  · intro hre
    refine ⟨((Complex.I * v⁻¹) * z).im, ?_⟩
    have hEq : (Complex.I * v⁻¹) * z = (((Complex.I * v⁻¹) * z).im : ℂ) * Complex.I :=
      Complex.ext (by simp [hre]) (by simp)
    rw [Algebra.smul_def, Complex.coe_algebraMap]
    calc
      (((Complex.I * v⁻¹) * z).im : ℂ) * v
          = (-Complex.I * ((((Complex.I * v⁻¹) * z).im : ℂ) * Complex.I)) * v := by
            calc
              (((Complex.I * v⁻¹) * z).im : ℂ) * v
                  = (((Complex.I * v⁻¹) * z).im : ℂ) * (-Complex.I * Complex.I) * v := by
                    rw [hI, mul_one]
              _ = (-Complex.I * ((((Complex.I * v⁻¹) * z).im : ℂ) * Complex.I)) * v := by ring
      _ = (-Complex.I * ((Complex.I * v⁻¹) * z)) * v := by rw [← hEq]
      _ = z := by
            calc
              (-Complex.I * ((Complex.I * v⁻¹) * z)) * v
                  = (-Complex.I * Complex.I) * (v⁻¹ * v) * z := by ring
              _ = z := by rw [hI, inv_mul_cancel₀ hv, one_mul, one_mul]

private lemma inv_I_mul_inv (w : ℂ) : Complex.I * (Complex.I * w⁻¹)⁻¹ = w := by
  rw [mul_inv, inv_inv, Complex.inv_I]
  calc
    Complex.I * (-Complex.I * w) = -(Complex.I * Complex.I) * w := by ring
    _ = w := by rw [Complex.I_mul_I, neg_neg, one_mul]

/-- A subset of `ℂ` is a real line if and only if it is the locus $\{z : \mathrm{Re}(wz) = b\}$
for some nonzero $w \in \mathbb{C}$ and $b \in \mathbb{R}$. -/
theorem isRealLine_iff {L : Set ℂ} :
    IsRealLine L ↔ ∃ (w : ℂ) (b : ℝ), w ≠ 0 ∧ L = {z : ℂ | (w * z).re = b} := by
  rw [isRealLine_def]
  constructor
  · rintro ⟨S, hdim, rfl⟩
    have hSne : (S : Set ℂ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hSbot : S = ⊥ := SetLike.coe_injective (by simpa using hempty)
      rw [hSbot, AffineSubspace.direction_bot, finrank_bot] at hdim
      exact one_ne_zero hdim.symm
    obtain ⟨p, hp⟩ := hSne
    have hSdir_ne : S.direction ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      exact one_ne_zero hdim.symm
    obtain ⟨v, hv, hv0⟩ := S.direction.ne_bot_iff.mp hSdir_ne
    have hspan : S.direction = ℝ ∙ v :=
      eq_span_singleton_of_mem_of_finrank_eq_one hdim hv hv0
    refine ⟨Complex.I * v⁻¹, ((Complex.I * v⁻¹) * p).re, mul_ne_zero Complex.I_ne_zero
      (inv_ne_zero hv0), ?_⟩
    ext z
    have hmem : z ∈ (S : Set ℂ) ↔ z - p ∈ S.direction := by
      nth_rw 1 [← AffineSubspace.mk'_eq hp]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    rw [hmem, hspan, mem_realSpan_iff_re_mul_eq_zero hv0, Set.mem_ofPred_eq, mul_sub,
      Complex.sub_re, sub_eq_zero]
  · rintro ⟨w, b, hw, rfl⟩
    let v : ℂ := Complex.I * w⁻¹
    have hv : v ≠ 0 := mul_ne_zero Complex.I_ne_zero (inv_ne_zero hw)
    let p : ℂ := (b : ℂ) * w⁻¹
    let S : AffineSubspace ℝ ℂ := AffineSubspace.mk' p (ℝ ∙ v)
    refine ⟨S, ?_, ?_⟩
    · rw [AffineSubspace.direction_mk', finrank_span_singleton hv]
    · ext z
      have hwp : (w * p).re = b := by
        dsimp [p]
        rw [← mul_assoc, mul_comm w (b : ℂ), mul_assoc, mul_inv_cancel₀ hw, mul_one,
          Complex.ofReal_re]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        mem_realSpan_iff_re_mul_eq_zero hv, inv_I_mul_inv, mul_sub, Complex.sub_re, hwp,
        sub_eq_zero, Set.mem_ofPred_eq]

private lemma convex_setOf_re_mul_lt (w : ℂ) (b : ℝ) :
    Convex ℝ {z : ℂ | (w * z).re < b} := by
  intro x hx y hy a c ha hc hac
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  simp only [Complex.real_smul, mul_add, Complex.add_re]
  rw [mul_left_comm w (a : ℂ) x, mul_left_comm w (c : ℂ) y, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hc1 : c = 1 := by linarith
    subst hc1
    simpa using hy
  · have hxa : a * (w * x).re < a * b := mul_lt_mul_of_pos_left hx ha_pos
    have hyc : c * (w * y).re ≤ c * b := mul_le_mul_of_nonneg_left hy.le hc
    calc
      a * (w * x).re + c * (w * y).re < a * b + c * b := add_lt_add_of_lt_of_le hxa hyc
      _ = (a + c) * b := by ring
      _ = b := by rw [hac, one_mul]

private lemma connectedComponentIn_compl_realLine_eq {w : ℂ} {b : ℝ} {x : ℂ}
    (hx : (w * x).re < b) :
    connectedComponentIn ({z : ℂ | (w * z).re = b}ᶜ) x = {z : ℂ | (w * z).re < b} := by
  let L : Set ℂ := {z : ℂ | (w * z).re = b}
  let U₁ : Set ℂ := {z : ℂ | (w * z).re < b}
  let U₂ : Set ℂ := {z : ℂ | b < (w * z).re}
  have hcont : Continuous fun z : ℂ ↦ (w * z).re :=
    Complex.continuous_re.comp (continuous_const.mul continuous_id)
  have hU₁_open : IsOpen U₁ := isOpen_lt hcont continuous_const
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const hcont
  have hU₁_sub : U₁ ⊆ Lᶜ := fun _ hz ↦ ne_of_lt hz
  have hU₁_pre : IsPreconnected U₁ := (convex_setOf_re_mul_lt w b).isPreconnected
  refine Subset.antisymm ?_ (hU₁_pre.subset_connectedComponentIn hx hU₁_sub)
  exact IsPreconnected.subset_left_of_subset_union hU₁_open hU₂_open
    (Set.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Set.mem_ofPred_eq.mp h1) (Set.mem_ofPred_eq.mp h2))
    (fun _ hz ↦ lt_or_gt_of_ne (connectedComponentIn_subset Lᶜ x hz))
    ⟨x, mem_connectedComponentIn (hU₁_sub hx), hx⟩ isPreconnected_connectedComponentIn

private lemma closure_setOf_re_mul_lt {w : ℂ} (hw : w ≠ 0) (b : ℝ) :
    closure {z : ℂ | (w * z).re < b} = {z : ℂ | (w * z).re ≤ b} := by
  refine Subset.antisymm ?_ ?_
  · have hclosed : IsClosed {z : ℂ | (w * z).re ≤ b} :=
      isClosed_le (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const
    exact closure_minimal (fun _ (hz : (w * _).re < b) ↦ hz.le) hclosed
  · intro z hz
    rw [Set.mem_ofPred_eq] at hz
    let seq : ℕ → ℂ := fun n ↦ z - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * w⁻¹
    have htend0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto seq atTop (𝓝 z) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * w⁻¹) atTop (𝓝 0) := by
        have hc := (Complex.continuous_ofReal.tendsto 0).comp htend0
        simpa using hc.mul_const w⁻¹
      simpa [seq] using tendsto_const_nhds.sub h0
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    rw [Set.mem_ofPred_eq]
    have hre : (w * seq n).re = (w * z).re - 1 / ((n : ℝ) + 1) := by
      dsimp [seq]
      rw [mul_sub, Complex.sub_re, ← mul_assoc, mul_comm w ((1 / ((n : ℝ) + 1) : ℝ) : ℂ),
        mul_assoc, mul_inv_cancel₀ hw, mul_one, Complex.ofReal_re]
    rw [hre]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- A subset of `ℂ` is a closed real half-plane if and only if it is of the form
$\{z : \mathrm{Re}(wz) \le b\}$ for some nonzero $w \in \mathbb{C}$ and $b \in \mathbb{R}$. -/
theorem isClosedRealHalfPlane_iff {H : Set ℂ} :
    IsClosedRealHalfPlane H ↔ ∃ (w : ℂ) (b : ℝ), w ≠ 0 ∧ H = {z : ℂ | (w * z).re ≤ b} := by
  rw [isClosedRealHalfPlane_def]
  constructor
  · rintro ⟨S, x, hdim, hx, rfl⟩
    have hline : IsRealLine (S : Set ℂ) := by
      rw [isRealLine_def]
      exact ⟨S, hdim, rfl⟩
    obtain ⟨w, b, hw, hS⟩ := isRealLine_iff.mp hline
    have hx_ne : (w * x).re ≠ b := fun heq ↦ hx (hS ▸ heq)
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · refine ⟨w, b, hw, ?_⟩
      rw [hS, connectedComponentIn_compl_realLine_eq hlt, closure_setOf_re_mul_lt hw b]
    · refine ⟨-w, -b, neg_ne_zero.mpr hw, ?_⟩
      have hS' : (S : Set ℂ) = {z : ℂ | ((-w) * z).re = -b} := by
        rw [hS]
        ext z
        simp only [Set.mem_ofPred_eq, neg_mul, Complex.neg_re, neg_inj]
      have hlt' : ((-w) * x).re < -b := by
        simp only [neg_mul, Complex.neg_re]
        linarith
      rw [hS', connectedComponentIn_compl_realLine_eq hlt',
        closure_setOf_re_mul_lt (neg_ne_zero.mpr hw) (-b)]
  · rintro ⟨w, b, hw, rfl⟩
    let v : ℂ := Complex.I * w⁻¹
    have hv : v ≠ 0 := mul_ne_zero Complex.I_ne_zero (inv_ne_zero hw)
    let p : ℂ := (b : ℂ) * w⁻¹
    let S : AffineSubspace ℝ ℂ := AffineSubspace.mk' p (ℝ ∙ v)
    let x : ℂ := ((b - 1 : ℝ) : ℂ) * w⁻¹
    have hS : (S : Set ℂ) = {z : ℂ | (w * z).re = b} := by
      ext z
      have hwp : (w * p).re = b := by
        dsimp [p]
        rw [← mul_assoc, mul_comm w (b : ℂ), mul_assoc, mul_inv_cancel₀ hw, mul_one,
          Complex.ofReal_re]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        mem_realSpan_iff_re_mul_eq_zero hv, inv_I_mul_inv, mul_sub, Complex.sub_re, hwp,
        sub_eq_zero, Set.mem_ofPred_eq]
    have hwx : (w * x).re = b - 1 := by
      dsimp [x]
      rw [← mul_assoc, mul_comm w ((b - 1 : ℝ) : ℂ), mul_assoc, mul_inv_cancel₀ hw, mul_one,
        Complex.ofReal_re]
    refine ⟨S, x, ?_, ?_, ?_⟩
    · rw [AffineSubspace.direction_mk', finrank_span_singleton hv]
    · rw [hS, Set.mem_ofPred_eq, hwx]
      linarith
    · rw [hS, connectedComponentIn_compl_realLine_eq (by rw [hwx]; linarith),
        closure_setOf_re_mul_lt hw b]

/-- Scaling a closed real half-plane by a nonzero complex number yields a closed real
half-plane. -/
theorem isClosedRealHalfPlane_smul {H : Set ℂ} (hH : IsClosedRealHalfPlane H) {c : ℂ}
    (hc : c ≠ 0) : IsClosedRealHalfPlane ((c * ·) '' H) := by
  obtain ⟨w, b, hw, rfl⟩ := isClosedRealHalfPlane_iff.mp hH
  refine isClosedRealHalfPlane_iff.mpr ⟨w * c⁻¹, b, mul_ne_zero hw (inv_ne_zero hc), ?_⟩
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [mul_assoc, ← mul_assoc c⁻¹ c y, inv_mul_cancel₀ hc, one_mul]
  · intro hz
    refine ⟨c⁻¹ * z, ?_, ?_⟩
    · rwa [← mul_assoc]
    · rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Translating a closed real half-plane yields a closed real half-plane. -/
theorem isClosedRealHalfPlane_translate {H : Set ℂ} (hH : IsClosedRealHalfPlane H) (c : ℂ) :
    IsClosedRealHalfPlane ((· + c) '' H) := by
  obtain ⟨w, b, hw, rfl⟩ := isClosedRealHalfPlane_iff.mp hH
  refine isClosedRealHalfPlane_iff.mpr ⟨w, b + (w * c).re, hw, ?_⟩
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mul_add, Complex.add_re]
    linarith
  · intro hz
    refine ⟨z - c, ?_, sub_add_cancel z c⟩
    rw [mul_sub, Complex.sub_re]
    linarith

/-! ### Half-plane evasion under shifts and scalings -/

/-- If $f_\Lambda(U)$ evades a closed real half-plane on $U \subseteq D$ with
$1 \notin \overline{U}$, then $f_{\Lambda + c}(U)$ also evades a closed real half-plane for any
$c \in \mathbb{C}$. -/
theorem translate_add_evade {Λ U : Set ℂ} (hΛ : Bornology.IsBounded Λ) (hU_sub : U ⊆ unitDisk)
    (h1 : (1 : ℂ) ∉ closure U)
    (hev : ∃ H : Set ℂ, IsClosedRealHalfPlane H ∧
      Disjoint (⋃ a : ℕ → Λ, powerSeriesEval a '' U) H)
    (c : ℂ) :
    ∃ H' : Set ℂ, IsClosedRealHalfPlane H' ∧
      Disjoint (⋃ a : ℕ → ((· + c) '' Λ), powerSeriesEval a '' U) H' := by
  classical
  obtain ⟨H, hH, hdisj⟩ := hev
  obtain ⟨w, b, hw, rfl⟩ := isClosedRealHalfPlane_iff.mp hH
  have hcl_sub : closure U ⊆ Metric.closedBall (0 : ℂ) 1 := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro z hz
    exact Metric.ball_subset_closedBall (unitDisk_def ▸ hU_sub hz)
  have hcl_cpt : IsCompact (closure U) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hcl_sub
  have hg_cont : ContinuousOn (fun z : ℂ ↦ c / (1 - z)) (closure U) := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.div (continuousAt_const.sub continuousAt_id) ?_
    intro hzero
    exact h1 ((sub_eq_zero.mp hzero).symm ▸ hz)
  obtain ⟨B, _, hB⟩ := exists_norm_le_of_isBounded (hcl_cpt.image_of_continuousOn hg_cont).isBounded
  refine ⟨{z : ℂ | (w * z).re ≤ b - ‖w‖ * B},
    isClosedRealHalfPlane_iff.mpr ⟨w, b - ‖w‖ * B, hw, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro y hy hyH'
  rw [Set.mem_iUnion] at hy
  obtain ⟨a', z, hzU, rfl⟩ := hy
  have ha'_mem : ∀ n : ℕ, ∃ x : Λ, (x : ℂ) + c = (a' n : ℂ) := by
    intro n
    obtain ⟨x, hxΛ, hxc⟩ := (a' n).2
    exact ⟨⟨x, hxΛ⟩, hxc⟩
  let a : ℕ → Λ := fun n ↦ Classical.choose (ha'_mem n)
  have ha_spec : ∀ n : ℕ, (a n : ℂ) + c = (a' n : ℂ) :=
    fun n ↦ Classical.choose_spec (ha'_mem n)
  have hzD : z ∈ unitDisk := hU_sub hzU
  have hz_lt : ‖z‖ < 1 := mem_unitDisk_iff.mp hzD
  have hs_a : Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n := summable_powerSeriesEval hΛ a hzD
  have hs_c : Summable fun n : ℕ ↦ c * z ^ n :=
    (summable_geometric_of_norm_lt_one hz_lt).mul_left c
  have heval : powerSeriesEval a' z = powerSeriesEval a z + c / (1 - z) := by
    rw [powerSeriesEval_def, powerSeriesEval_def]
    have hfun : (fun n : ℕ ↦ (a' n : ℂ) * z ^ n) =
        fun n : ℕ ↦ (a n : ℂ) * z ^ n + c * z ^ n := by
      funext n
      rw [← ha_spec n, add_mul]
    rw [hfun, hs_a.tsum_add hs_c, tsum_mul_left, tsum_geometric_of_norm_lt_one hz_lt,
      div_eq_mul_inv]
  have hnot : powerSeriesEval a z ∉ {z : ℂ | (w * z).re ≤ b} :=
    Set.disjoint_left.mp hdisj (Set.mem_iUnion.mpr ⟨a, z, hzU, rfl⟩)
  rw [Set.mem_ofPred_eq, not_le] at hnot
  rw [Set.mem_ofPred_eq, heval, mul_add, Complex.add_re] at hyH'
  have hbound : -(w * (c / (1 - z))).re ≤ ‖w‖ * B := by
    have h1' : -(w * (c / (1 - z))).re ≤ ‖w * (c / (1 - z))‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2' : ‖w * (c / (1 - z))‖ = ‖w‖ * ‖c / (1 - z)‖ := norm_mul w _
    have h3' : ‖c / (1 - z)‖ ≤ B := hB _ (Set.mem_image_of_mem _ (subset_closure hzU))
    exact h1'.trans (h2' ▸ mul_le_mul_of_nonneg_left h3' (norm_nonneg w))
  linarith

/-- If $f_\Lambda(U)$ evades a closed real half-plane on $U \subseteq D$, then $f_{c\Lambda}(U)$
also evades a closed real half-plane for any $c \ne 0$. -/
theorem translate_mul_evade {Λ U : Set ℂ} (hΛ : Bornology.IsBounded Λ) (hU_sub : U ⊆ unitDisk)
    (hev : ∃ H : Set ℂ, IsClosedRealHalfPlane H ∧
      Disjoint (⋃ a : ℕ → Λ, powerSeriesEval a '' U) H)
    {c : ℂ} (hc : c ≠ 0) :
    ∃ H' : Set ℂ, IsClosedRealHalfPlane H' ∧
      Disjoint (⋃ a : ℕ → ((c * ·) '' Λ), powerSeriesEval a '' U) H' := by
  classical
  obtain ⟨H, hH, hdisj⟩ := hev
  refine ⟨(c * ·) '' H, isClosedRealHalfPlane_smul hH hc, ?_⟩
  rw [Set.disjoint_left]
  rintro y hy ⟨w, hwH, hw_eq⟩
  rw [Set.mem_iUnion] at hy
  obtain ⟨a', z, hzU, rfl⟩ := hy
  have ha'_mem : ∀ n : ℕ, ∃ x : Λ, c * (x : ℂ) = (a' n : ℂ) := by
    intro n
    obtain ⟨x, hxΛ, hcx⟩ := (a' n).2
    exact ⟨⟨x, hxΛ⟩, hcx⟩
  let a : ℕ → Λ := fun n ↦ Classical.choose (ha'_mem n)
  have ha_spec : ∀ n : ℕ, c * (a n : ℂ) = (a' n : ℂ) :=
    fun n ↦ Classical.choose_spec (ha'_mem n)
  have heval : powerSeriesEval a' z = c * powerSeriesEval a z := by
    rw [powerSeriesEval_def, powerSeriesEval_def]
    have hfun : (fun n : ℕ ↦ (a' n : ℂ) * z ^ n) =
        fun n : ℕ ↦ c * ((a n : ℂ) * z ^ n) := by
      funext n
      rw [← ha_spec n, mul_assoc]
    rw [hfun, (summable_powerSeriesEval hΛ a (hU_sub hzU)).tsum_mul_left c]
  dsimp at hw_eq
  have hcw : powerSeriesEval a z = w := mul_left_cancel₀ hc (heval.symm.trans hw_eq.symm)
  exact Set.disjoint_left.mp hdisj (Set.mem_iUnion.mpr ⟨a, z, hzU, rfl⟩) (hcw ▸ hwH)

/-! ### Origin-centered half-planes and real-line containment -/

/-- The half-plane `originHalfPlane α` consists of all `z : ℂ` whose rotation by `exp (-α i)`
has nonnegative imaginary part. -/
theorem originHalfPlane_eq_im_nonneg_rotate (α : ℝ) :
    originHalfPlane α = {z : ℂ | 0 ≤ (z * Complex.exp (-(α : ℂ) * Complex.I)).im} := by
  ext z
  rw [originHalfPlane_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, θ, ⟨hθ1, hθ2⟩, rfl⟩
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I) =
        Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_assoc, hexp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg hr
      (Real.sin_nonneg_of_mem_Icc ⟨sub_nonneg.mpr hθ1, sub_le_iff_le_add'.mpr hθ2⟩)
  · intro him
    let w : ℂ := z * Complex.exp (-(α : ℂ) * Complex.I)
    have harg_nonneg : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr him
    have harg_le : w.arg ≤ Real.pi := Complex.arg_le_pi w
    refine ⟨‖w‖, norm_nonneg w, α + w.arg, ⟨by linarith, by linarith⟩, ?_⟩
    have hexp_inv : w * Complex.exp ((α : ℂ) * Complex.I) = z := by
      dsimp [w]
      rw [mul_assoc, ← Complex.exp_add]
      have h0 : -(α : ℂ) * Complex.I + (α : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero, mul_one]
    calc
      z = w * Complex.exp ((α : ℂ) * Complex.I) := hexp_inv.symm
      _ = ((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I)) *
            Complex.exp ((α : ℂ) * Complex.I) := by
          rw [Complex.norm_mul_exp_arg_mul_I w]
      _ = (‖w‖ : ℂ) * Complex.exp (((α + w.arg : ℝ) : ℂ) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring

/-- Every `originHalfPlane α` is a closed real half-plane. -/
theorem isClosedRealHalfPlane_originHalfPlane (α : ℝ) :
    IsClosedRealHalfPlane (originHalfPlane α) := by
  rw [originHalfPlane_eq_im_nonneg_rotate α, isClosedRealHalfPlane_iff]
  refine ⟨Complex.I * Complex.exp (-(α : ℂ) * Complex.I), 0,
    mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _), ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  have hre : (Complex.I * Complex.exp (-(α : ℂ) * Complex.I) * z).re =
      -(z * Complex.exp (-(α : ℂ) * Complex.I)).im := by
    have hcomm : Complex.I * Complex.exp (-(α : ℂ) * Complex.I) * z =
        Complex.I * (z * Complex.exp (-(α : ℂ) * Complex.I)) := by ring
    rw [hcomm, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  rw [hre, neg_nonpos]

private lemma exists_originHalfPlane_eq_setOf_re_nonneg {w : ℂ} (hw : w ≠ 0) :
    ∃ α : ℝ, originHalfPlane α = {z : ℂ | 0 ≤ (w * z).re} := by
  refine ⟨-(w.arg + Real.pi / 2), ?_⟩
  rw [originHalfPlane_eq_im_nonneg_rotate]
  have hexp : Complex.exp (-((-(w.arg + Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
      (w / (‖w‖ : ℂ)) * Complex.I := by
    have h1 : -((-(w.arg + Real.pi / 2) : ℝ) : ℂ) * Complex.I =
        (w.arg : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have hnorm : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have hpolar : (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) = w :=
      Complex.norm_mul_exp_arg_mul_I w
    calc
      Complex.exp ((w.arg : ℂ) * Complex.I) * Complex.I
          = (((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I)) / (‖w‖ : ℂ)) * Complex.I := by
            rw [mul_div_cancel_left₀ _ hnorm]
      _ = (w / (‖w‖ : ℂ)) * Complex.I := by rw [hpolar]
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hexp]
  have him : (z * (w / (‖w‖ : ℂ) * Complex.I)).im = (w * z).re / ‖w‖ := by
    have hmul : z * (w / (‖w‖ : ℂ) * Complex.I) = ((w * z) / (‖w‖ : ℂ)) * Complex.I := by ring
    rw [hmul, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      Complex.div_ofReal_re]
  rw [him, le_div_iff₀ (norm_pos_iff.mpr hw), zero_mul]

/-- `originHalfPlane 0` is the upper closed half-plane $\{z : \mathrm{Im}(z) \ge 0\}$. -/
theorem originHalfPlane_zero : originHalfPlane 0 = {z : ℂ | 0 ≤ z.im} := by
  rw [originHalfPlane_eq_im_nonneg_rotate]
  simp

/-- `originHalfPlane (-π / 2)` is the right closed half-plane $\{z : \mathrm{Re}(z) \ge 0\}$. -/
theorem originHalfPlane_neg_pi_div_two :
    originHalfPlane (-Real.pi / 2) = {z : ℂ | 0 ≤ z.re} := by
  rw [originHalfPlane_eq_im_nonneg_rotate]
  have hexp : Complex.exp (-((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have h : -((-Real.pi / 2 : ℝ) : ℂ) * Complex.I = ((Real.pi : ℂ) / 2) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  ext z
  simp only [Set.mem_ofPred_eq]
  rw [hexp]
  simp

/-- When $0, 1 \in \Lambda$, $\Lambda$ fails to lie in any real line if and only if $\Lambda$
contains an element with nonzero imaginary part. -/
theorem not_contained_in_realLine_iff {Λ : Set ℂ} (h0 : (0 : ℂ) ∈ Λ) (h1 : (1 : ℂ) ∈ Λ) :
    (¬ ∃ L : Set ℂ, IsRealLine L ∧ Λ ⊆ L) ↔ ∃ μ ∈ Λ, μ.im ≠ 0 := by
  constructor
  · intro hnot
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨{z : ℂ | (Complex.I * z).re = 0},
      isRealLine_iff.mpr ⟨Complex.I, 0, Complex.I_ne_zero, rfl⟩, ?_⟩
    intro μ hμ
    simp [hall μ hμ]
  · rintro ⟨μ, hμ, hμ_im⟩ ⟨L, hL, hsub⟩
    obtain ⟨w, b, hw, rfl⟩ := isRealLine_iff.mp hL
    have hb : b = 0 := by
      have h0L := hsub h0
      simp only [Set.mem_ofPred_eq, mul_zero, Complex.zero_re] at h0L
      exact h0L.symm
    subst hb
    have hw_re : w.re = 0 := by
      have h1L := hsub h1
      simpa using h1L
    have hw_im : w.im ≠ 0 := fun him ↦ hw (Complex.ext hw_re him)
    have hμL := hsub hμ
    rw [Set.mem_ofPred_eq, Complex.mul_re, hw_re, zero_mul, zero_sub, neg_eq_zero,
      mul_eq_zero] at hμL
    exact hμ_im (hμL.resolve_left hw_im)

/-! ### Convex hull surround, angular ordering, and norm reduction -/

private lemma zero_mem_interior_convexHull_sdiff_zero {Λ : Set ℂ}
    (hΛ : ¬ ∃ α : ℝ, Λ ⊆ originHalfPlane α) :
    (0 : ℂ) ∈ interior (convexHull ℝ (Λ \ {0})) := by
  let Λ₀ : Set ℂ := Λ \ {0}
  have hΛ₀ : ¬ ∃ α : ℝ, Λ₀ ⊆ originHalfPlane α := by
    rintro ⟨α, hsub⟩
    refine hΛ ⟨α, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · exact hz0 ▸ zero_mem_originHalfPlane α
    · exact hsub ⟨hz, hz0⟩
  have hΛ₀_ne : Λ₀.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hΛ₀ ⟨0, by simp [hempty]⟩
  have hint_ne : (interior (convexHull ℝ Λ₀)).Nonempty := by
    by_contra hint_empty
    rw [Set.not_nonempty_iff_eq_empty] at hint_empty
    have hspan_ne : affineSpan ℝ Λ₀ ≠ ⊤ := by
      intro htop
      obtain ⟨y, hy⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr htop
      rw [hint_empty] at hy
      exact hy
    let A : AffineSubspace ℝ ℂ := affineSpan ℝ Λ₀
    obtain ⟨z₀, hz₀⟩ := hΛ₀_ne
    have hz₀A : z₀ ∈ A := subset_affineSpan ℝ Λ₀ hz₀
    have hdir_ne : A.direction ≠ ⊤ := by
      intro htop
      apply hspan_ne
      change A = ⊤
      rw [← AffineSubspace.mk'_eq hz₀A, htop]
      ext z
      simp
    have hfin_lt : Module.finrank ℝ A.direction < 2 := by
      have hlt : A.direction < ⊤ := lt_top_iff_ne_top.mpr hdir_ne
      simpa [Complex.finrank_real_complex] using Submodule.finrank_lt_finrank_of_lt hlt
    have hfin_le : Module.finrank ℝ A.direction ≤ 1 := Nat.lt_succ_iff.mp hfin_lt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfin_le with hdim0 | hdim1
    · have hbot : A.direction = ⊥ := Submodule.finrank_eq_zero.mp hdim0
      have hA_sub : (A : Set ℂ) = {z₀} := by
        rw [← AffineSubspace.mk'_eq hz₀A, hbot]
        ext z
        simp [sub_eq_zero]
      have hz₀_ne : z₀ ≠ 0 := hz₀.2
      obtain ⟨α, hα⟩ := exists_originHalfPlane_eq_setOf_re_nonneg (inv_ne_zero hz₀_ne)
      apply hΛ₀
      refine ⟨α, fun z hz ↦ ?_⟩
      have hz_eq : z = z₀ := by
        have hzA : z ∈ (A : Set ℂ) := subset_affineSpan ℝ Λ₀ hz
        rw [hA_sub, Set.mem_singleton_iff] at hzA
        exact hzA
      rw [hα, Set.mem_ofPred_eq, hz_eq, inv_mul_cancel₀ hz₀_ne]
      simp
    · have hline : IsRealLine (A : Set ℂ) := by
        rw [isRealLine_def]
        exact ⟨A, hdim1, rfl⟩
      obtain ⟨w, b, hw, hA_eq⟩ := isRealLine_iff.mp hline
      rcases le_total 0 b with hb | hb
      · obtain ⟨α, hα⟩ := exists_originHalfPlane_eq_setOf_re_nonneg hw
        apply hΛ₀
        refine ⟨α, fun z hz ↦ ?_⟩
        have hzA : z ∈ (A : Set ℂ) := subset_affineSpan ℝ Λ₀ hz
        rw [hA_eq, Set.mem_ofPred_eq] at hzA
        rw [hα, Set.mem_ofPred_eq, hzA]
        exact hb
      · obtain ⟨α, hα⟩ := exists_originHalfPlane_eq_setOf_re_nonneg (neg_ne_zero.mpr hw)
        apply hΛ₀
        refine ⟨α, fun z hz ↦ ?_⟩
        have hzA : z ∈ (A : Set ℂ) := subset_affineSpan ℝ Λ₀ hz
        rw [hA_eq, Set.mem_ofPred_eq] at hzA
        rw [hα, Set.mem_ofPred_eq, neg_mul, Complex.neg_re, hzA]
        linarith
  by_contra h0
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
    (convex_convexHull ℝ Λ₀).interior isOpen_interior h0
  have hf_lt : ∀ a ∈ interior (convexHull ℝ Λ₀), f a < 0 := fun a ha ↦ by simpa using hf a ha
  have hcl_eq : closure (interior (convexHull ℝ Λ₀)) = closure (convexHull ℝ Λ₀) :=
    (convex_convexHull ℝ Λ₀).closure_interior_eq_closure_of_nonempty_interior hint_ne
  have hf_le : ∀ a ∈ Λ₀, f a ≤ 0 := by
    intro a ha
    have hacl : a ∈ closure (interior (convexHull ℝ Λ₀)) :=
      hcl_eq ▸ subset_closure (subset_convexHull ℝ Λ₀ ha)
    have hclosed : IsClosed (f ⁻¹' Set.Iic 0) := isClosed_Iic.preimage f.continuous
    exact closure_minimal (fun x hx ↦ (hf_lt x hx).le) hclosed hacl
  let w : ℂ := -((f 1 : ℂ) - Complex.I * (f Complex.I : ℂ))
  have hw_apply : ∀ z : ℂ, (w * z).re = -f z := by
    intro z
    have hfz : f z = z.re * f 1 + z.im * f Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z]
      have hz1 : (z.re : ℂ) = z.re • (1 : ℂ) := by simp [Complex.real_smul]
      have hz2 : (z.im : ℂ) * Complex.I = z.im • Complex.I := by simp [Complex.real_smul]
      rw [hz1, hz2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hfz]
    dsimp [w]
    simp [Complex.mul_re]
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨a, ha⟩ := hint_ne
    have hlt := hf_lt a ha
    have h0' : (w * a).re = 0 := by rw [hw0, zero_mul, Complex.zero_re]
    rw [hw_apply] at h0'
    linarith
  obtain ⟨α, hα⟩ := exists_originHalfPlane_eq_setOf_re_nonneg hw_ne
  apply hΛ₀
  refine ⟨α, fun z hz ↦ ?_⟩
  rw [hα, Set.mem_ofPred_eq, hw_apply]
  linarith [hf_le z hz]

/-- If `Λ` is not contained in any closed half-plane `originHalfPlane α`, then there exists a
finite subset `T ⊆ Λ \ {0}` whose convex hull contains `0` in its interior. -/
theorem exists_get_around_convexHull {Λ : Set ℂ} (hΛ : ¬ ∃ α : ℝ, Λ ⊆ originHalfPlane α) :
    ∃ T : Finset ℂ, (T : Set ℂ) ⊆ Λ \ {0} ∧ (0 : ℂ) ∈ interior (convexHull ℝ (T : Set ℂ)) := by
  classical
  have h0 := zero_mem_interior_convexHull_sdiff_zero hΛ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let s : ℝ := r / 2
  have hs : 0 < s := half_pos hr
  let q : Fin 4 → ℂ := ![(s : ℂ), (s : ℂ) * Complex.I, -(s : ℂ), -(s : ℂ) * Complex.I]
  have hq_mem : ∀ k : Fin 4, q k ∈ convexHull ℝ (Λ \ {0}) := fun k ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right]
    fin_cases k <;> simp [q, s, abs_of_pos hr] <;> linarith
  have hfin : ∀ k : Fin 4,
      ∃ T : Finset ℂ, (T : Set ℂ) ⊆ Λ \ {0} ∧ q k ∈ convexHull ℝ (T : Set ℂ) := fun k ↦ by
    have hk := hq_mem k
    rw [convexHull_eq_union_convexHull_finite_subsets] at hk
    simpa [Set.mem_iUnion] using hk
  choose Ts hTs_sub hTs_mem using hfin
  let T : Finset ℂ := Ts 0 ∪ Ts 1 ∪ Ts 2 ∪ Ts 3
  have hT_sub : (T : Set ℂ) ⊆ Λ \ {0} := by
    intro z hz
    simp only [T, Finset.coe_union, Set.mem_union] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact hTs_sub 0 hz
    · exact hTs_sub 1 hz
    · exact hTs_sub 2 hz
    · exact hTs_sub 3 hz
  have hq_T : ∀ k : Fin 4, q k ∈ convexHull ℝ (T : Set ℂ) := fun k ↦ by
    refine convexHull_mono ?_ (hTs_mem k)
    intro z hz
    simp only [T, Finset.coe_union, Set.mem_union]
    fin_cases k
    · exact Or.inl (Or.inl (Or.inl hz))
    · exact Or.inl (Or.inl (Or.inr hz))
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hz
  refine ⟨T, hT_sub, mem_interior_iff_mem_nhds.mpr ?_⟩
  refine Metric.mem_nhds_iff.mpr ⟨s / 2, half_pos hs, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hre_abs : |z.re| < s / 2 := (Complex.abs_re_le_norm z).trans_lt hz
  have him_abs : |z.im| < s / 2 := (Complex.abs_im_le_norm z).trans_lt hz
  let a0 : ℝ := max (z.re / s) 0
  let a2 : ℝ := max (-z.re / s) 0
  let a1 : ℝ := max (z.im / s) 0
  let a3 : ℝ := max (-z.im / s) 0
  have ha02_sum : a0 + a2 = |z.re| / s := by
    dsimp [a0, a2]
    rcases le_total 0 z.re with h | h
    · rw [abs_of_nonneg h, max_eq_left (div_nonneg h hs.le),
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hs.le), add_zero]
    · rw [abs_of_nonpos h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hs.le),
        max_eq_left (div_nonneg (neg_nonneg.mpr h) hs.le), zero_add]
  have ha13_sum : a1 + a3 = |z.im| / s := by
    dsimp [a1, a3]
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h, max_eq_left (div_nonneg h hs.le),
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hs.le), add_zero]
    · rw [abs_of_nonpos h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hs.le),
        max_eq_left (div_nonneg (neg_nonneg.mpr h) hs.le), zero_add]
  have ha02_sub : a0 - a2 = z.re / s := by
    dsimp [a0, a2]
    rcases le_total 0 z.re with h | h
    · rw [max_eq_left (div_nonneg h hs.le),
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hs.le), sub_zero]
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hs.le),
        max_eq_left (div_nonneg (neg_nonneg.mpr h) hs.le), zero_sub, neg_div, neg_neg]
  have ha13_sub : a1 - a3 = z.im / s := by
    dsimp [a1, a3]
    rcases le_total 0 z.im with h | h
    · rw [max_eq_left (div_nonneg h hs.le),
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hs.le), sub_zero]
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hs.le),
        max_eq_left (div_nonneg (neg_nonneg.mpr h) hs.le), zero_sub, neg_div, neg_neg]
  have hsum_lt : a0 + a1 + a2 + a3 < 1 := by
    have hsum_eq : a0 + a1 + a2 + a3 = (|z.re| + |z.im|) / s := by
      linarith [ha02_sum, ha13_sum, add_div |z.re| |z.im| s]
    rw [hsum_eq, div_lt_one hs]
    linarith
  let slack : ℝ := (1 - (a0 + a1 + a2 + a3)) / 2
  have hslack : 0 ≤ slack := by dsimp [slack]; linarith
  let w : Fin 4 → ℝ := ![a0 + slack, a1, a2 + slack, a3]
  have hw0 : ∀ k : Fin 4, 0 ≤ w k := fun k ↦ by
    fin_cases k <;> dsimp [w] <;> positivity
  have hw1 : ∑ k : Fin 4, w k = 1 := by
    simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [slack]
    ring
  have hcomb : ∑ k : Fin 4, w k • q k = z := by
    simp only [Fin.sum_univ_four, w, q, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.real_smul]
    apply Complex.ext
    · calc
        ((a0 + slack : ℝ) * (s : ℂ) + (a1 : ℝ) * ((s : ℂ) * Complex.I) +
            (a2 + slack : ℝ) * -(s : ℂ) + (a3 : ℝ) * (-(s : ℂ) * Complex.I)).re
            = (a0 - a2) * s := by simp; ring
        _ = z.re := by rw [ha02_sub, div_mul_cancel₀ _ hs.ne']
    · calc
        ((a0 + slack : ℝ) * (s : ℂ) + (a1 : ℝ) * ((s : ℂ) * Complex.I) +
            (a2 + slack : ℝ) * -(s : ℂ) + (a3 : ℝ) * (-(s : ℂ) * Complex.I)).im
            = (a1 - a3) * s := by simp; ring
        _ = z.im := by rw [ha13_sub, div_mul_cancel₀ _ hs.ne']
  rw [← hcomb]
  exact (convex_convexHull ℝ (T : Set ℂ)).sum_mem (fun k _ ↦ hw0 k) hw1 (fun k _ ↦ hq_T k)

private lemma arg_mem_Ico_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 ≤ z.arg ∧ z.arg < Real.pi :=
  ⟨Complex.arg_nonneg_iff.mpr hz.le, Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

private lemma not_subset_halfPlane_of_zero_mem_interior {T : Finset ℂ}
    (h0 : (0 : ℂ) ∈ interior (convexHull ℝ (T : Set ℂ))) (w : ℂ) (hw : w ≠ 0) :
    ∃ z ∈ T, 0 < (w * z).re := by
  by_contra hall
  push Not at hall
  have hsub : convexHull ℝ (T : Set ℂ) ⊆ {z : ℂ | (w * z).re ≤ 0} := by
    refine convexHull_min (fun z hz ↦ hall z hz) ?_
    intro x hx y hy a b ha hb _
    simp only [Set.mem_ofPred_eq, Complex.real_smul, mul_add, Complex.add_re] at hx hy ⊢
    rw [mul_left_comm w (a : ℂ) x, mul_left_comm w (b : ℂ) y, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    nlinarith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let x : ℂ := ((r / 2 * ‖w‖ : ℝ) : ℂ) * w⁻¹
  have hx_norm : ‖x‖ = r / 2 := by
    dsimp [x]
    rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg (half_pos hr).le hw_norm.le), norm_inv,
      mul_assoc, mul_inv_cancel₀ hw_norm.ne', mul_one]
  have hx_ball : x ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, hx_norm]
    exact half_lt_self hr
  have hx_le := hsub (hball hx_ball)
  rw [Set.mem_ofPred_eq] at hx_le
  have hx_re : (w * x).re = r / 2 * ‖w‖ := by
    dsimp [x]
    rw [← mul_assoc, mul_comm w ((r / 2 * ‖w‖ : ℝ) : ℂ), mul_assoc, mul_inv_cancel₀ hw,
      mul_one, Complex.ofReal_re]
  have hpos : 0 < r / 2 * ‖w‖ := mul_pos (half_pos hr) hw_norm
  linarith

private lemma interior_convexHull_image_mul {T : Finset ℂ} {c : ℂ} (hc : c ≠ 0)
    (h0 : (0 : ℂ) ∈ interior (convexHull ℝ (T : Set ℂ))) :
    (0 : ℂ) ∈ interior (convexHull ℝ ((T.image (c * ·) : Finset ℂ) : Set ℂ)) := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨r * ‖c‖, mul_pos hr hc_norm, fun z hz ↦ ?_⟩)
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hcz : c⁻¹ * z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv]
    exact (inv_mul_lt_iff₀ hc_norm).mpr (by simpa [mul_comm] using hz)
  have hmem := hball hcz
  rw [Finset.mem_convexHull'] at hmem
  obtain ⟨w, hw0, hw1, hsum⟩ := hmem
  have H : ∑ t ∈ T, w t • (c * t) ∈
      convexHull ℝ ((T.image (c * ·) : Finset ℂ) : Set ℂ) :=
    (convex_convexHull ℝ ((T.image (c * ·) : Finset ℂ) : Set ℂ)).sum_mem
      (fun t ht ↦ hw0 t ht) hw1
      (fun t ht ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht)))
  have heq : ∑ t ∈ T, w t • (c * t) = z := by
    have h1 : ∑ t ∈ T, w t • (c * t) = c * ∑ t ∈ T, w t • t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Complex.real_smul]
      ring
    rw [h1, hsum, mul_inv_cancel_left₀ hc]
  exact heq ▸ H

private lemma interior_convexHull_four_case2 {p1 p2 p3 : ℂ} (hp1 : 0 < p1.im)
    (hp2_im : p2.im = 0) (hp2_re : p2.re < 0) (hp3 : p3.im < 0) :
    (0 : ℂ) ∈ interior (convexHull ℝ ({(1 : ℂ), p1, p2, p3} : Set ℂ)) := by
  let r : ℝ := -p2.re
  have hr : 0 < r := neg_pos.mpr hp2_re
  let t1 : ℂ → ℝ := fun z ↦ max (z.im / p1.im) 0
  let t3 : ℂ → ℝ := fun z ↦ max (z.im / p3.im) 0
  let u : ℂ → ℝ := fun z ↦ z.re - t1 z * p1.re - t3 z * p3.re
  let t2 : ℂ → ℝ := fun z ↦ ((1 - t1 z - t3 z) - u z) / (1 + r)
  let t0 : ℂ → ℝ := fun z ↦ ((1 - t1 z - t3 z) * r + u z) / (1 + r)
  have ht0_cont : Continuous t0 := by dsimp [t0, u, t1, t3]; fun_prop
  have ht2_cont : Continuous t2 := by dsimp [t2, u, t1, t3]; fun_prop
  have ht0_0 : 0 < t0 0 := by
    dsimp [t0, u, t1, t3]
    simp only [zero_div, max_self, zero_mul, sub_zero, one_mul, add_zero]
    positivity
  have ht2_0 : 0 < t2 0 := by
    dsimp [t2, u, t1, t3]
    simp only [zero_div, max_self, zero_mul, sub_zero]
    positivity
  let W : Set ℂ := {z : ℂ | 0 < t0 z ∧ 0 < t2 z}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const ht0_cont).inter (isOpen_lt continuous_const ht2_cont)
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hW_open.mem_nhds ⟨ht0_0, ht2_0⟩)
    fun z hz ↦ ?_)
  let w : Fin 4 → ℝ := ![t0 z, t1 z, t2 z, t3 z]
  let pts : Fin 4 → ℂ := ![(1 : ℂ), p1, p2, p3]
  refine mem_convexHull_of_exists_fintype w pts ?_ ?_ ?_ ?_
  · intro k
    fin_cases k
    · exact hz.1.le
    · exact le_max_right _ _
    · exact hz.2.le
    · exact le_max_right _ _
  · simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [t0, t2]
    have h1r : 1 + r ≠ 0 := by linarith
    field_simp [h1r]
    ring
  · intro k
    fin_cases k <;> simp [pts]
  · simp only [Fin.sum_univ_four, w, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.real_smul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_one]
      have h1r : 1 + r ≠ 0 := by linarith
      have hp2_re' : p2.re = -r := by dsimp [r]; ring
      rw [hp2_re']
      dsimp [t0, t2, u]
      field_simp [h1r]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, mul_zero, add_zero, zero_mul, hp2_im, zero_add]
      rcases le_total 0 z.im with him | him
      · have ht1_eq : t1 z = z.im / p1.im := max_eq_left (div_nonneg him hp1.le)
        have ht3_eq : t3 z = 0 := max_eq_right (div_nonpos_of_nonneg_of_nonpos him hp3.le)
        rw [ht1_eq, ht3_eq, zero_mul, add_zero, div_mul_cancel₀ _ hp1.ne']
      · have ht1_eq : t1 z = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg him hp1.le)
        have ht3_eq : t3 z = z.im / p3.im := max_eq_left (div_nonneg_of_nonpos him hp3.le)
        rw [ht1_eq, ht3_eq, zero_mul, zero_add, div_mul_cancel₀ _ hp3.ne]

private lemma interior_convexHull_three_case1 {p1 p2 : ℂ} (hp1 : 0 < p1.im) (hp2 : p2.im < 0)
    (hdet : 0 < p1.re * p2.im - p2.re * p1.im) :
    (0 : ℂ) ∈ interior (convexHull ℝ ({(1 : ℂ), p1, p2} : Set ℂ)) := by
  let a : ℝ := p1.re * p2.im - p2.re * p1.im
  let b : ℝ := -p2.im
  let c : ℝ := p1.im
  let D : ℝ := a + b + c
  have ha : 0 < a := hdet
  have hb : 0 < b := neg_pos.mpr hp2
  have hc : 0 < c := hp1
  have hD : 0 < D := by dsimp [D]; linarith
  have hD_eq : (p1.re - 1) * p2.im - (p2.re - 1) * p1.im = D := by
    dsimp [D, a, b, c]
    ring
  let t1 : ℂ → ℝ := fun z ↦ ((z.re - 1) * p2.im - (p2.re - 1) * z.im) / D
  let t2 : ℂ → ℝ := fun z ↦ ((p1.re - 1) * z.im - (z.re - 1) * p1.im) / D
  let t0 : ℂ → ℝ := fun z ↦ 1 - t1 z - t2 z
  have ht0_cont : Continuous t0 := by dsimp [t0, t1, t2]; fun_prop
  have ht1_cont : Continuous t1 := by dsimp [t1]; fun_prop
  have ht2_cont : Continuous t2 := by dsimp [t2]; fun_prop
  have ht1_val : t1 0 = b / D := by dsimp [t1, b]; simp [zero_sub]
  have ht1_0 : 0 < t1 0 := ht1_val ▸ div_pos hb hD
  have ht2_val : t2 0 = c / D := by dsimp [t2, c]; simp [zero_sub]
  have ht2_0 : 0 < t2 0 := ht2_val ▸ div_pos hc hD
  have ht0_0 : 0 < t0 0 := by
    have hval : t0 0 = a / D := by
      dsimp [t0]
      rw [ht1_val, ht2_val]
      field_simp [hD.ne']
      dsimp [D]
      ring
    rw [hval]
    exact div_pos ha hD
  let W : Set ℂ := {z : ℂ | 0 < t0 z ∧ 0 < t1 z ∧ 0 < t2 z}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const ht0_cont).inter
      ((isOpen_lt continuous_const ht1_cont).inter (isOpen_lt continuous_const ht2_cont))
  refine mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hW_open.mem_nhds ⟨ht0_0, ht1_0, ht2_0⟩) fun z hz ↦ ?_)
  let w : Fin 3 → ℝ := ![t0 z, t1 z, t2 z]
  let pts : Fin 3 → ℂ := ![(1 : ℂ), p1, p2]
  refine mem_convexHull_of_exists_fintype w pts ?_ ?_ ?_ ?_
  · intro k
    fin_cases k
    · exact hz.1.le
    · exact hz.2.1.le
    · exact hz.2.2.le
  · simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [t0]
    ring
  · intro k
    fin_cases k <;> simp [pts]
  · simp only [Fin.sum_univ_three, w, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.real_smul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_one]
      dsimp [t0, t1, t2]
      field_simp [hD.ne']
      nlinarith [hD_eq]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, mul_zero, add_zero, zero_mul, zero_add]
      dsimp [t1, t2]
      field_simp [hD.ne']
      nlinarith [hD_eq]

/-- If `Λ` is not contained in any closed half-plane `originHalfPlane α`, then there exist four
nonzero elements `Δ 0, Δ 1, Δ 2, Δ 3 ∈ Λ` (with `Δ 4 := Δ 0`) winding around the origin so
that `0 ≤ arg (Δ (j + 1) / Δ j) < π` for all `j : Fin 4` and `0` lies in the interior of
their convex hull. -/
theorem exists_get_around_angles {Λ : Set ℂ} (hΛ : ¬ ∃ α : ℝ, Λ ⊆ originHalfPlane α) :
    ∃ Δ : Fin 4 → Λ,
      (∀ j : Fin 4, (Δ j : ℂ) ≠ 0) ∧
      (∀ j : Fin 4,
        0 ≤ ((Δ (j + 1) : ℂ) / (Δ j : ℂ)).arg ∧
          ((Δ (j + 1) : ℂ) / (Δ j : ℂ)).arg < Real.pi) ∧
      (0 : ℂ) ∈ interior (convexHull ℝ (Set.range fun j : Fin 4 ↦ (Δ j : ℂ))) := by
  classical
  obtain ⟨T, hT_sub, h0T⟩ := exists_get_around_convexHull hΛ
  have hT_ne : T.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at h0T
  obtain ⟨d0, hd0T⟩ := hT_ne
  have hd0_ne : d0 ≠ 0 := (hT_sub hd0T).2
  let T' : Finset ℂ := T.image (d0⁻¹ * ·)
  have h0T' : (0 : ℂ) ∈ interior (convexHull ℝ (T' : Set ℂ)) :=
    interior_convexHull_image_mul (inv_ne_zero hd0_ne) h0T
  have hT'_ne0 : ∀ z ∈ T', z ≠ 0 := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact mul_ne_zero (inv_ne_zero hd0_ne) (hT_sub ht).2
  have h1T' : (1 : ℂ) ∈ T' := Finset.mem_image.mpr ⟨d0, hd0T, inv_mul_cancel₀ hd0_ne⟩
  let Upos : Finset ℂ := T'.filter (fun z : ℂ ↦ 0 < z.im)
  let Uneg : Finset ℂ := T'.filter (fun z : ℂ ↦ z.im < 0)
  have hUpos_ne : Upos.Nonempty := by
    obtain ⟨z, hz, hz_re⟩ := not_subset_halfPlane_of_zero_mem_interior h0T' (-Complex.I)
      (neg_ne_zero.mpr Complex.I_ne_zero)
    have him : 0 < z.im := by
      simpa [neg_mul, Complex.neg_re, Complex.I_re, Complex.I_im] using hz_re
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, him⟩⟩
  have hUneg_ne : Uneg.Nonempty := by
    obtain ⟨z, hz, hz_re⟩ := not_subset_halfPlane_of_zero_mem_interior h0T' Complex.I
      Complex.I_ne_zero
    have him : z.im < 0 := by
      have h : -z.im > 0 := by simpa [Complex.I_re, Complex.I_im] using hz_re
      linarith
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, him⟩⟩
  obtain ⟨p1, hp1_mem, hp1_max⟩ := Upos.exists_max_image Complex.arg hUpos_ne
  have hp1_T' : p1 ∈ T' := (Finset.mem_filter.mp hp1_mem).1
  have hp1_im : 0 < p1.im := (Finset.mem_filter.mp hp1_mem).2
  have hp1_ne : p1 ≠ 0 := hT'_ne0 p1 hp1_T'
  let β : ℝ := p1.arg
  have hβ_pos : 0 < β :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hp1_im.le)
      (fun h0 ↦ hp1_im.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2)
  have hβ_lt : β < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hp1_im.ne')
  let rot : ℂ := Complex.exp (-(β : ℂ) * Complex.I)
  obtain ⟨p2, hp2_T', hp2_rot⟩ := not_subset_halfPlane_of_zero_mem_interior h0T'
    (-Complex.I * rot) (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _))
  have hp2_im_rot : 0 < (p2 * rot).im := by
    have heq : (-Complex.I * rot * p2).re = (p2 * rot).im := by
      have hcomm : -Complex.I * rot * p2 = -Complex.I * (p2 * rot) := by ring
      rw [hcomm, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, neg_neg]
    exact heq ▸ hp2_rot
  have hp2_not_pos : ¬ 0 < p2.im := by
    intro him
    have hle : p2.arg ≤ β := hp1_max p2 (Finset.mem_filter.mpr ⟨hp2_T', him⟩)
    have harg_pos : 0 < p2.arg :=
      lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
        (fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2)
    have hmul : p2 * rot = (‖p2‖ : ℂ) * Complex.exp (((p2.arg - β : ℝ) : ℂ) * Complex.I) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I p2]
      dsimp [rot]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have him_eq : (p2 * rot).im = ‖p2‖ * Real.sin (p2.arg - β) := by
      rw [hmul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hsin : Real.sin (p2.arg - β) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hle) (by linarith)
    have hle0 : (p2 * rot).im ≤ 0 := him_eq ▸ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg p2) hsin
    linarith
  have hp2_not_pos_re : ¬ (p2.im = 0 ∧ 0 < p2.re) := by
    rintro ⟨him, hre⟩
    have hp2_real : p2 = (p2.re : ℂ) := Complex.ext rfl him
    have him_eq : (p2 * rot).im = -p2.re * Real.sin β := by
      rw [hp2_real]
      dsimp [rot]
      have hneg : -(β : ℂ) * Complex.I = ((-β : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hneg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
    have hlt0 : (p2 * rot).im < 0 := by rw [him_eq]; nlinarith
    linarith
  have pull : ∀ z ∈ T', ∃ x : Λ, (x : ℂ) = d0 * z := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨⟨t, (hT_sub ht).1⟩, (mul_inv_cancel_left₀ hd0_ne t).symm⟩
  rcases lt_or_eq_of_le (not_lt.mp hp2_not_pos) with hp2_neg | hp2_zero
  · obtain ⟨x0, hx0⟩ := pull 1 h1T'
    obtain ⟨x1, hx1⟩ := pull p1 hp1_T'
    obtain ⟨x2, hx2⟩ := pull p2 hp2_T'
    let Δ : Fin 4 → Λ := ![x0, x1, x2, x2]
    have hp21_im : 0 < (p2 / p1).im := by
      have hp1_polar : p1 = (‖p1‖ : ℂ) * Complex.exp ((p1.arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I p1).symm
      have hexp_ne : Complex.exp ((p1.arg : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hnorm_ne : (‖p1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp1_ne)
      have h1 : p2 * rot = (p2 / p1) * (‖p1‖ : ℂ) := by
        dsimp [rot, β]
        have hexp_inv : Complex.exp (-(p1.arg : ℂ) * Complex.I) =
            (Complex.exp ((p1.arg : ℂ) * Complex.I))⁻¹ := by
          rw [← Complex.exp_neg]
          congr 1
          ring
        calc
          p2 * Complex.exp (-(p1.arg : ℂ) * Complex.I)
              = p2 * (Complex.exp ((p1.arg : ℂ) * Complex.I))⁻¹ := by rw [hexp_inv]
          _ = (p2 / ((‖p1‖ : ℂ) * Complex.exp ((p1.arg : ℂ) * Complex.I))) * (‖p1‖ : ℂ) := by
                field_simp [hnorm_ne, hexp_ne]
          _ = (p2 / p1) * (‖p1‖ : ℂ) := by rw [← hp1_polar]
      have h2 : (p2 * rot).im = ‖p1‖ * (p2 / p1).im := by
        rw [h1, mul_comm, Complex.im_ofReal_mul]
      have hnorm_pos : 0 < ‖p1‖ := norm_pos_iff.mpr hp1_ne
      nlinarith
    have hdet : 0 < p1.re * p2.im - p2.re * p1.im := by
      have him_div : (p2 / p1).im = (p1.re * p2.im - p2.re * p1.im) / Complex.normSq p1 := by
        rw [Complex.div_im]
        ring
      have hnsq : 0 < Complex.normSq p1 := Complex.normSq_pos.mpr hp1_ne
      rwa [him_div, lt_div_iff₀ hnsq, zero_mul] at hp21_im
    have hp12_im : 0 < (1 / p2).im := by
      rw [one_div, Complex.inv_im]
      exact div_pos (neg_pos.mpr hp2_neg) (Complex.normSq_pos.mpr (hT'_ne0 p2 hp2_T'))
    refine ⟨Δ, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · simpa [Δ, hx0] using mul_ne_zero hd0_ne one_ne_zero
      · simpa [Δ, hx1] using mul_ne_zero hd0_ne hp1_ne
      · simpa [Δ, hx2] using mul_ne_zero hd0_ne (hT'_ne0 p2 hp2_T')
      · simpa [Δ, hx2] using mul_ne_zero hd0_ne (hT'_ne0 p2 hp2_T')
    · intro j
      fin_cases j
      · change 0 ≤ ((Δ 1 : ℂ) / (Δ 0 : ℂ)).arg ∧ ((Δ 1 : ℂ) / (Δ 0 : ℂ)).arg < Real.pi
        simp only [Δ, Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx1]
        rw [mul_div_mul_left _ _ hd0_ne, div_one]
        exact arg_mem_Ico_pi_of_im_pos hp1_im
      · change 0 ≤ ((Δ 2 : ℂ) / (Δ 1 : ℂ)).arg ∧ ((Δ 2 : ℂ) / (Δ 1 : ℂ)).arg < Real.pi
        simp only [Δ, Matrix.cons_val_one, Matrix.cons_val, hx1, hx2]
        rw [mul_div_mul_left _ _ hd0_ne]
        exact arg_mem_Ico_pi_of_im_pos hp21_im
      · change 0 ≤ ((Δ 3 : ℂ) / (Δ 2 : ℂ)).arg ∧ ((Δ 3 : ℂ) / (Δ 2 : ℂ)).arg < Real.pi
        simp only [Δ, Matrix.cons_val, hx2]
        rw [div_self (mul_ne_zero hd0_ne (hT'_ne0 p2 hp2_T')), Complex.arg_one]
        exact ⟨le_rfl, Real.pi_pos⟩
      · change 0 ≤ ((Δ 0 : ℂ) / (Δ 3 : ℂ)).arg ∧ ((Δ 0 : ℂ) / (Δ 3 : ℂ)).arg < Real.pi
        simp only [Δ, Matrix.cons_val_zero, Matrix.cons_val, hx0, hx2]
        rw [mul_div_mul_left _ _ hd0_ne]
        exact arg_mem_Ico_pi_of_im_pos hp12_im
    · have h0_tri := interior_convexHull_three_case1 hp1_im hp2_neg hdet
      have hS_eq : ({d0 * 1, d0 * p1, d0 * p2} : Set ℂ) =
          Set.range (fun j : Fin 4 ↦ (Δ j : ℂ)) := by
        ext z
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, by simp [Δ, hx0]⟩
          · exact ⟨1, by simp [Δ, hx1]⟩
          · exact ⟨2, by simp [Δ, hx2]⟩
        · rintro ⟨j, rfl⟩
          fin_cases j
          · exact Or.inl (by simp [Δ, hx0])
          · exact Or.inr (Or.inl (by simp [Δ, hx1]))
          · exact Or.inr (Or.inr (by simp [Δ, hx2]))
          · exact Or.inr (Or.inr (by simp [Δ, hx2]))
      rw [← hS_eq]
      have him_eq : (({1, p1, p2} : Finset ℂ).image (d0 * ·) : Finset ℂ) =
          ({d0 * 1, d0 * p1, d0 * p2} : Finset ℂ) := by
        ext z
        simp
      have h0' := interior_convexHull_image_mul hd0_ne (T := {1, p1, p2}) (by simpa using h0_tri)
      simpa [him_eq] using h0'
  · have hp2_re_neg : p2.re < 0 := by
      have hp2_ne : p2 ≠ 0 := hT'_ne0 p2 hp2_T'
      rcases lt_trichotomy p2.re 0 with hlt | heq | hgt
      · exact hlt
      · exfalso; exact hp2_ne (Complex.ext heq hp2_zero)
      · exfalso; exact hp2_not_pos_re ⟨hp2_zero, hgt⟩
    obtain ⟨p3, hp3_mem⟩ := hUneg_ne
    have hp3_T' : p3 ∈ T' := (Finset.mem_filter.mp hp3_mem).1
    have hp3_im : p3.im < 0 := (Finset.mem_filter.mp hp3_mem).2
    have hp3_ne : p3 ≠ 0 := hT'_ne0 p3 hp3_T'
    obtain ⟨x0, hx0⟩ := pull 1 h1T'
    obtain ⟨x1, hx1⟩ := pull p1 hp1_T'
    obtain ⟨x2, hx2⟩ := pull p2 hp2_T'
    obtain ⟨x3, hx3⟩ := pull p3 hp3_T'
    let Δ : Fin 4 → Λ := ![x0, x1, x2, x3]
    have hp2_real : p2 = (p2.re : ℂ) := Complex.ext rfl hp2_zero
    have hp21_im : 0 < (p2 / p1).im := by
      rw [hp2_real, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div,
        zero_sub, neg_pos]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp2_re_neg hp1_im)
        (Complex.normSq_pos.mpr hp1_ne)
    have hp32_im : 0 < (p3 / p2).im := by
      rw [hp2_real, Complex.div_ofReal_im]
      exact div_pos_of_neg_of_neg hp3_im hp2_re_neg
    have hp03_im : 0 < (1 / p3).im := by
      rw [one_div, Complex.inv_im]
      exact div_pos (neg_pos.mpr hp3_im) (Complex.normSq_pos.mpr hp3_ne)
    refine ⟨Δ, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · simpa [Δ, hx0] using mul_ne_zero hd0_ne one_ne_zero
      · simpa [Δ, hx1] using mul_ne_zero hd0_ne hp1_ne
      · simpa [Δ, hx2] using mul_ne_zero hd0_ne (hT'_ne0 p2 hp2_T')
      · simpa [Δ, hx3] using mul_ne_zero hd0_ne hp3_ne
    · intro j
      fin_cases j
      · change 0 ≤ ((Δ 1 : ℂ) / (Δ 0 : ℂ)).arg ∧ ((Δ 1 : ℂ) / (Δ 0 : ℂ)).arg < Real.pi
        simp only [Δ, Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx1]
        rw [mul_div_mul_left _ _ hd0_ne, div_one]
        exact arg_mem_Ico_pi_of_im_pos hp1_im
      · change 0 ≤ ((Δ 2 : ℂ) / (Δ 1 : ℂ)).arg ∧ ((Δ 2 : ℂ) / (Δ 1 : ℂ)).arg < Real.pi
        simp only [Δ, Matrix.cons_val_one, Matrix.cons_val, hx1, hx2]
        rw [mul_div_mul_left _ _ hd0_ne]
        exact arg_mem_Ico_pi_of_im_pos hp21_im
      · change 0 ≤ ((Δ 3 : ℂ) / (Δ 2 : ℂ)).arg ∧ ((Δ 3 : ℂ) / (Δ 2 : ℂ)).arg < Real.pi
        simp only [Δ, Matrix.cons_val, hx2, hx3]
        rw [mul_div_mul_left _ _ hd0_ne]
        exact arg_mem_Ico_pi_of_im_pos hp32_im
      · change 0 ≤ ((Δ 0 : ℂ) / (Δ 3 : ℂ)).arg ∧ ((Δ 0 : ℂ) / (Δ 3 : ℂ)).arg < Real.pi
        simp only [Δ, Matrix.cons_val_zero, Matrix.cons_val, hx0, hx3]
        rw [mul_div_mul_left _ _ hd0_ne]
        exact arg_mem_Ico_pi_of_im_pos hp03_im
    · have h0_quad := interior_convexHull_four_case2 hp1_im hp2_zero hp2_re_neg hp3_im
      have hS_eq : ({d0 * 1, d0 * p1, d0 * p2, d0 * p3} : Set ℂ) =
          Set.range (fun j : Fin 4 ↦ (Δ j : ℂ)) := by
        ext z
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, by simp [Δ, hx0]⟩
          · exact ⟨1, by simp [Δ, hx1]⟩
          · exact ⟨2, by simp [Δ, hx2]⟩
          · exact ⟨3, by simp [Δ, hx3]⟩
        · rintro ⟨j, rfl⟩
          fin_cases j
          · exact Or.inl (by simp [Δ, hx0])
          · exact Or.inr (Or.inl (by simp [Δ, hx1]))
          · exact Or.inr (Or.inr (Or.inl (by simp [Δ, hx2])))
          · exact Or.inr (Or.inr (Or.inr (by simp [Δ, hx3])))
      rw [← hS_eq]
      have him_eq : (({1, p1, p2, p3} : Finset ℂ).image (d0 * ·) : Finset ℂ) =
          ({d0 * 1, d0 * p1, d0 * p2, d0 * p3} : Finset ℂ) := by
        ext z
        simp
      have h0' := interior_convexHull_image_mul hd0_ne (T := {1, p1, p2, p3})
        (by simpa using h0_quad)
      simpa [him_eq] using h0'

/-- If `Λ` is not contained in any closed half-plane `originHalfPlane α`, then there exists
$R > 0$ such that every $z \in \mathbb{C}$ with $|z| > R$ can be shortened by adding some
$x \in \Lambda$: $|z + x| < |z|$. -/
theorem exists_reduce_absolute_value {Λ : Set ℂ} (hΛ : ¬ ∃ α : ℝ, Λ ⊆ originHalfPlane α) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → ∃ x ∈ Λ, ‖z + x‖ < ‖z‖ := by
  classical
  obtain ⟨V, hV_sub, h0V⟩ := exists_get_around_convexHull hΛ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0V)
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_isBounded V.finite_toSet.isBounded
  let R : ℝ := (M ^ 2 + 1) / (2 * r')
  have hR_pos : 0 < R := by positivity
  refine ⟨R, hR_pos, fun z hzR ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := hR_pos.trans hzR
  let u : ℂ := -((r' / ‖z‖ : ℝ) : ℂ) * z
  have hu_norm : ‖u‖ = r' := by
    dsimp [u]
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg (div_pos hr' hz_pos).le,
      div_mul_cancel₀ _ hz_pos.ne']
  have hu_mem : u ∈ convexHull ℝ (V : Set ℂ) := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, hu_norm]
    exact half_lt_self hr
  rw [Finset.mem_convexHull'] at hu_mem
  obtain ⟨w, hw0, hw1, hwu⟩ := hu_mem
  have hinner_sum : ∑ v ∈ V, w v * (z * star v).re = -r' * ‖z‖ := by
    have h1 : (∑ v ∈ V, w v * (z * star v).re) = (z * star u).re := by
      rw [← hwu]
      have hstar : star (∑ v ∈ V, w v • v) = ∑ v ∈ V, (w v : ℂ) * star v := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [Complex.real_smul, mul_comm]
      rw [hstar, Finset.mul_sum]
      symm
      calc
        (∑ i ∈ V, z * ((w i : ℂ) * star i)).re
            = Complex.reAddGroupHom (∑ i ∈ V, z * ((w i : ℂ) * star i)) := rfl
        _ = ∑ i ∈ V, Complex.reAddGroupHom (z * ((w i : ℂ) * star i)) :=
              map_sum Complex.reAddGroupHom _ V
        _ = ∑ v ∈ V, w v * (z * star v).re := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              change (z * ((w v : ℂ) * star v)).re = w v * (z * star v).re
              rw [mul_left_comm, Complex.re_ofReal_mul]
    have h2 : (z * star u).re = -r' * ‖z‖ := by
      have hstar : star u = -((r' / ‖z‖ : ℝ) : ℂ) * star z := by
        dsimp [u]
        simp
      rw [hstar]
      have hzconj : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hprod : z * (-((r' / ‖z‖ : ℝ) : ℂ) * star z) = -((r' * ‖z‖ : ℝ) : ℂ) := by
        calc
          z * (-((r' / ‖z‖ : ℝ) : ℂ) * star z)
              = -((r' / ‖z‖ : ℝ) : ℂ) * (z * star z) := by ring
          _ = -((r' / ‖z‖ : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzconj]
          _ = -((r' * ‖z‖ : ℝ) : ℂ) := by
                rw [neg_mul, ← Complex.ofReal_mul]
                congr 2
                field_simp [hz_pos.ne']
      rw [hprod, Complex.neg_re, Complex.ofReal_re]
      ring
    exact h1.trans h2
  have hexists_v : ∃ v ∈ V, (z * star v).re ≤ -r' * ‖z‖ := by
    by_contra hall
    push Not at hall
    have hV_ne : V.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hw1
    have hexists_pos : ∃ v ∈ V, 0 < w v := by
      by_contra hnp
      push Not at hnp
      have hsum0 : ∑ v ∈ V, w v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ le_antisymm (hnp v hv) (hw0 v hv)
      linarith
    obtain ⟨v0, hv0V, hv0w⟩ := hexists_pos
    have hlt_sum : ∑ v ∈ V, w v * (-r' * ‖z‖) < ∑ v ∈ V, w v * (z * star v).re :=
      Finset.sum_lt_sum (fun v hv ↦ mul_le_mul_of_nonneg_left (hall v hv).le (hw0 v hv))
        ⟨v0, hv0V, mul_lt_mul_of_pos_left (hall v0 hv0V) hv0w⟩
    have hconst : ∑ v ∈ V, w v * (-r' * ‖z‖) = -r' * ‖z‖ := by
      rw [← Finset.sum_mul, hw1, one_mul]
    linarith
  obtain ⟨v, hvV, hv_re⟩ := hexists_v
  refine ⟨v, (hV_sub hvV).1, ?_⟩
  have hsq : ‖z + v‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * star v).re + ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hv_norm : ‖v‖ ≤ M := hM v hvV
  have hM_sq : ‖v‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hv_norm
  have h2rR : 2 * r' * R = M ^ 2 + 1 := by
    dsimp [R]
    field_simp [hr'.ne']
  have hlt1 : M ^ 2 < 2 * r' * ‖z‖ := by
    have h1 : 2 * r' * R < 2 * r' * ‖z‖ := mul_lt_mul_of_pos_left hzR (by positivity)
    linarith
  have hlt_sq : ‖z + v‖ ^ 2 < ‖z‖ ^ 2 := by
    calc
      ‖z + v‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * star v).re + ‖v‖ ^ 2 := hsq
      _ ≤ ‖z‖ ^ 2 + 2 * (-r' * ‖z‖) + M ^ 2 := by linarith
      _ < ‖z‖ ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg z) hlt_sq

/-- If `Λ` is bounded and not contained in any closed half-plane `originHalfPlane α`, then there
exists $R^* > 0$ such that for every $z \in D$ and every strictly increasing sequence
$(n_j)_{j=0}^{\infty}$ in $\mathbb{N}$, there exists $(a_j)_{j=0}^{\infty} \in \Lambda^{\mathbb{N}}$
with $\left|\sum_{j=0}^{\infty} a_j z^{n_j}\right| \le R^*$. -/
theorem exists_small_absolute_value {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ)
    (hnot : ¬ ∃ α : ℝ, Λ ⊆ originHalfPlane α) :
    ∃ R_star : ℝ, 0 < R_star ∧
      ∀ z ∈ unitDisk, ∀ n : ℕ → ℕ, StrictMono n →
        ∃ a : ℕ → Λ, ‖∑' j : ℕ, (a j : ℂ) * z ^ (n j)‖ ≤ R_star := by
  classical
  have hΛ_ne : Λ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hnot ⟨0, by simp [hempty]⟩
  obtain ⟨x0, hx0⟩ := hΛ_ne
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isBounded hΛ
  obtain ⟨R, hR_pos, hR⟩ := exists_reduce_absolute_value hnot
  refine ⟨R + M, by positivity, fun z hz n hn ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  by_cases hz0 : z = 0
  · refine ⟨fun _ ↦ ⟨x0, hx0⟩, ?_⟩
    subst hz0
    have hsum : ∑' j : ℕ, (x0 : ℂ) * (0 : ℂ) ^ (n j) =
        if n 0 = 0 then (x0 : ℂ) else 0 := by
      have hzero : ∀ j : ℕ, j ≠ 0 → (x0 : ℂ) * (0 : ℂ) ^ (n j) = 0 := by
        intro j hj
        have hnpos : 0 < n j := lt_of_le_of_lt (Nat.zero_le (n 0)) (hn (Nat.pos_of_ne_zero hj))
        rw [zero_pow hnpos.ne', mul_zero]
      rw [tsum_eq_single 0 hzero]
      split_ifs with h0
      · simp [h0]
      · rw [zero_pow h0, mul_zero]
    rw [hsum]
    split_ifs
    · exact (hM x0 hx0).trans (le_add_of_nonneg_left hR_pos.le)
    · rw [norm_zero]; positivity
  · have step_exists : ∀ (k : ℕ) (s : ℂ),
        ∃ x : Λ, R < ‖s‖ → ‖s + (x : ℂ) * z ^ (n (k + 1))‖ < ‖s‖ := by
      intro k s
      by_cases hs : ‖s‖ ≤ R
      · exact ⟨⟨x0, hx0⟩, fun hlt ↦ absurd hlt (not_lt.mpr hs)⟩
      · have hs_gt : R < ‖s‖ := lt_of_not_ge hs
        let c : ℂ := z ^ (n (k + 1))
        have hc_ne : c ≠ 0 := pow_ne_zero _ hz0
        have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
        have hc_norm_le : ‖c‖ ≤ 1 := by
          dsimp [c]
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg z) hz_lt.le
        have hdiv_gt : R < ‖s / c‖ := by
          rw [norm_div]
          have hle : ‖s‖ ≤ ‖s‖ / ‖c‖ := by
            rw [le_div_iff₀ hc_norm_pos]
            exact mul_le_of_le_one_right (norm_nonneg s) hc_norm_le
          exact hs_gt.trans_le hle
        obtain ⟨x, hxΛ, hred⟩ := hR (s / c) hdiv_gt
        refine ⟨⟨x, hxΛ⟩, fun _ ↦ ?_⟩
        have heq1 : s + x * c = c * (s / c + x) := by
          field_simp [hc_ne]
        rw [heq1, norm_mul]
        calc
          ‖c‖ * ‖s / c + x‖ < ‖c‖ * ‖s / c‖ := mul_lt_mul_of_pos_left hred hc_norm_pos
          _ = ‖s‖ := by rw [norm_div, mul_div_cancel₀ _ hc_norm_pos.ne']
    let step : ℕ → ℂ → Λ := fun k s ↦ Classical.choose (step_exists k s)
    let pair : ℕ → ℂ × Λ := Nat.rec
      ((x0 : ℂ) * z ^ (n 0), ⟨x0, hx0⟩)
      (fun k p ↦ let x := step k p.1; (p.1 + (x : ℂ) * z ^ (n (k + 1)), x))
    let a : ℕ → Λ := fun k ↦ (pair k).2
    have hpair_sum : ∀ k : ℕ, (pair k).1 = ∑ j ∈ Finset.range (k + 1), (a j : ℂ) * z ^ (n j) := by
      intro k
      induction k with
      | zero => simp [pair, a]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
    have hpair_norm : ∀ k : ℕ, ‖(pair k).1‖ ≤ R + M := by
      intro k
      induction k with
      | zero =>
        change ‖x0 * z ^ (n 0)‖ ≤ R + M
        rw [norm_mul, norm_pow]
        have hz_pow : ‖z‖ ^ (n 0) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
        have h1 : ‖x0‖ * ‖z‖ ^ (n 0) ≤ M * 1 :=
          mul_le_mul (hM x0 hx0) hz_pow (pow_nonneg (norm_nonneg z) _) hM0
        linarith
      | succ k ih =>
        let s := (pair k).1
        let x := step k s
        have hspec := Classical.choose_spec (step_exists k s)
        change ‖s + (x : ℂ) * z ^ (n (k + 1))‖ ≤ R + M
        by_cases hs : ‖s‖ ≤ R
        · have hterm : ‖(x : ℂ) * z ^ (n (k + 1))‖ ≤ M := by
            rw [norm_mul, norm_pow]
            have hz_pow : ‖z‖ ^ (n (k + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
            calc
              ‖(x : ℂ)‖ * ‖z‖ ^ (n (k + 1)) ≤ M * 1 :=
                mul_le_mul (hM x.1 x.2) hz_pow (pow_nonneg (norm_nonneg z) _) hM0
              _ = M := mul_one M
          exact (norm_add_le s _).trans (add_le_add hs hterm)
        · exact (hspec (lt_of_not_ge hs)).le.trans ih
    have hs_sum : Summable fun j : ℕ ↦ (a j : ℂ) * z ^ (n j) := by
      have hgeom : Summable fun j : ℕ ↦ M * ‖z‖ ^ j :=
        (summable_geometric_of_lt_one (norm_nonneg z) hz_lt).mul_left M
      refine Summable.of_norm_bounded hgeom fun j ↦ ?_
      rw [norm_mul, norm_pow]
      have hz_pow : ‖z‖ ^ (n j) ≤ ‖z‖ ^ j :=
        pow_le_pow_of_le_one (norm_nonneg z) hz_lt.le (hn.id_le j)
      exact mul_le_mul (hM (a j) (a j).2) hz_pow (pow_nonneg (norm_nonneg z) _) hM0
    have htend : Tendsto (fun k : ℕ ↦ ‖∑ j ∈ Finset.range (k + 1), (a j : ℂ) * z ^ (n j)‖)
        atTop (𝓝 ‖∑' j : ℕ, (a j : ℂ) * z ^ (n j)‖) :=
      (hs_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm
    refine ⟨a, le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)⟩
    rw [← hpair_sum k]
    exact hpair_norm k

end Papers.arxiv_2101_08654
