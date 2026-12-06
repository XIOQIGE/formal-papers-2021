module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11205.Preorders
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Section 4.7 (Part 1): Levin Lipschitz Preorders and Finite-Dimensional Linearization

Formalizes the first half of Section 4.7 of Ok & Weaver, *Lipschitz Bernoulli utility functions*
(`arXiv:2104.11205v1`, lines 1290–1370):

1. **Levin's Lipschitz property (`main.tex:1291–1305, 1322–1330`)**:
   - `IsLevinLipschitz` and `IsLevinLipschitzOn`, equivalence with normalized `1`-Lipschitz
     separators and with basepointed `OptimalTransport.LipZero` multi-utilities.
   - `isClosed_of_isLevinLipschitz`: every `IsLevinLipschitz` relation is closed in `E × E`.
   - `isLevinLipschitz_iff_exists_single_lipschitz_of_isTotal`: for a total relation on a
     second-countable pseudometric space, Levin's Lipschitz property is equivalent to
     representation by a single Lipschitz utility.
   - `isLevinLipschitz_of_isLipschitzMultiUtility`: on `TauCeti.WassersteinSpace 1 X` with
     `w1MetricSpace X`, any preorder admitting a `IsLipschitzMultiUtility` satisfies
     `IsLevinLipschitz`.
2. **Counterexample to literal Lemma 4.12 (`levin1_false_witness`, `main.tex:1339–1357`)**:
   - Literal Lemma 4.12 fails even in dimension `1`: on `Set.Icc (-1 : ℝ) 1` with `r = (· = ·)`,
     `f t = |t|`, `x = 1`, `y = -1`, `ε = 1 / 2`, every derivative `g` within `S` at any `z ∈ S`
     satisfies `|g x - g y - (f x - f y)| = 2 ≥ ε`.
3. **Sharp repair (`levin1_repaired`) and Lemma 4.13 (`levin2_of_convex_interior`)**:
   - Proved on an arbitrary finite-dimensional real normed space `E` for any convex subset `S`
     with `(interior S).Nonempty` and weakly affine preorder `r` on `S`, approximating `f x - f y`
     by a convex combination of two interior derivatives and passing to a subsequential cluster
     point to obtain an exact affine `1`-Lipschitz `r`-increasing match at `x` and `y`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_11205

/-! ### 1. Levin's Lipschitz Property -/

section LevinLipschitz

/-- A binary relation `r` on a pseudometric space `E` is **Lipschitz in the sense of Levin** if
whenever `r y x` fails, there exists an `r`-increasing Lipschitz function `U : E → ℝ` with
`U x > U y`. -/
def IsLevinLipschitz {E : Type*} [PseudoMetricSpace E] (r : E → E → Prop) : Prop :=
  ∀ x y : E, ¬ r y x →
    ∃ (K : ℝ≥0) (U : E → ℝ), LipschitzWith K U ∧ (∀ a b : E, r a b → U a ≥ U b) ∧ U x > U y

theorem isLevinLipschitz_def {E : Type*} [PseudoMetricSpace E] (r : E → E → Prop) :
    IsLevinLipschitz r =
      (∀ x y : E, ¬ r y x → ∃ (K : ℝ≥0) (U : E → ℝ),
        LipschitzWith K U ∧ (∀ a b : E, r a b → U a ≥ U b) ∧ U x > U y) := by
  rw [IsLevinLipschitz]

@[simp]
theorem isLevinLipschitz_iff {E : Type*} [PseudoMetricSpace E] (r : E → E → Prop) :
    IsLevinLipschitz r ↔
      ∀ x y : E, ¬ r y x → ∃ (K : ℝ≥0) (U : E → ℝ),
        LipschitzWith K U ∧ (∀ a b : E, r a b → U a ≥ U b) ∧ U x > U y := by
  rw [IsLevinLipschitz]

/-- Restricted version of `IsLevinLipschitz` on a subset `S : Set E`. -/
def IsLevinLipschitzOn {E : Type*} [PseudoMetricSpace E] (S : Set E) (r : E → E → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ r y x →
    ∃ (K : ℝ≥0) (U : E → ℝ),
      LipschitzOnWith K U S ∧ (∀ a ∈ S, ∀ b ∈ S, r a b → U a ≥ U b) ∧ U x > U y

theorem isLevinLipschitzOn_def {E : Type*} [PseudoMetricSpace E] (S : Set E) (r : E → E → Prop) :
    IsLevinLipschitzOn S r =
      (∀ x ∈ S, ∀ y ∈ S, ¬ r y x → ∃ (K : ℝ≥0) (U : E → ℝ),
        LipschitzOnWith K U S ∧ (∀ a ∈ S, ∀ b ∈ S, r a b → U a ≥ U b) ∧ U x > U y) := by
  rw [IsLevinLipschitzOn]

@[simp]
theorem isLevinLipschitzOn_iff {E : Type*} [PseudoMetricSpace E] (S : Set E) (r : E → E → Prop) :
    IsLevinLipschitzOn S r ↔
      ∀ x ∈ S, ∀ y ∈ S, ¬ r y x → ∃ (K : ℝ≥0) (U : E → ℝ),
        LipschitzOnWith K U S ∧ (∀ a ∈ S, ∀ b ∈ S, r a b → U a ≥ U b) ∧ U x > U y := by
  rw [IsLevinLipschitzOn]

theorem isLevinLipschitzOn_univ_iff {E : Type*} [PseudoMetricSpace E] (r : E → E → Prop) :
    IsLevinLipschitzOn Set.univ r ↔ IsLevinLipschitz r := by
  simp only [isLevinLipschitzOn_iff, isLevinLipschitz_iff, mem_univ, forall_true_left,
    lipschitzOnWith_univ]

/-- In `IsLevinLipschitz`, the separating Lipschitz utility may always be rescaled to be
`1`-Lipschitz. -/
theorem isLevinLipschitz_iff_exists_lipschitzWith_one {E : Type*} [PseudoMetricSpace E]
    (r : E → E → Prop) :
    IsLevinLipschitz r ↔
      ∀ x y : E, ¬ r y x →
        ∃ U : E → ℝ, LipschitzWith 1 U ∧ (∀ a b : E, r a b → U a ≥ U b) ∧ U x > U y := by
  rw [isLevinLipschitz_iff]
  constructor
  · intro h x y hnyx
    obtain ⟨K, U, hK, hmono, hgt⟩ := h x y hnyx
    have hK_pos : 0 < K := by
      by_contra hK0
      have hK_eq : K = 0 := le_antisymm (not_lt.mp hK0) zero_le
      have hdist := hK.dist_le_mul x y
      simp only [hK_eq, NNReal.coe_zero, zero_mul, dist_le_zero] at hdist
      linarith
    have hK_real : (0 : ℝ) < K := NNReal.coe_pos.mpr hK_pos
    refine ⟨fun z ↦ (K : ℝ)⁻¹ * U z, ?_, fun a b hab ↦ ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hK_real)]
      calc (K : ℝ)⁻¹ * |U a - U b|
          ≤ (K : ℝ)⁻¹ * ((K : ℝ) * dist a b) := by
            gcongr; simpa [Real.dist_eq] using hK.dist_le_mul a b
        _ = dist a b := by field_simp [hK_real.ne']
    · exact mul_le_mul_of_nonneg_left (hmono a b hab) (inv_pos.mpr hK_real).le
    · exact mul_lt_mul_of_pos_left hgt (inv_pos.mpr hK_real)
  · intro h x y hnyx
    obtain ⟨U, hU, hmono, hgt⟩ := h x y hnyx
    exact ⟨1, U, hU, hmono, hgt⟩

/-- Basepointed characterization of `IsLevinLipschitz` via a family `𝒰 ⊆ LipZero E e`. -/
theorem isLevinLipschitz_iff_lipZero_multiUtility {E : Type*} [MetricSpace E]
    (r : E → E → Prop) (e : E) :
    IsLevinLipschitz r ↔
      ∃ 𝒰 : Set (OptimalTransport.LipZero E e),
        ∀ x y : E, r x y ↔ ∀ U ∈ 𝒰, U x ≥ U y := by
  rw [isLevinLipschitz_iff]
  constructor
  · intro h
    refine ⟨{U : OptimalTransport.LipZero E e | ∀ a b : E, r a b → U a ≥ U b}, fun x y ↦ ?_⟩
    refine ⟨fun hxy U hU ↦ hU x y hxy, fun hrep ↦ ?_⟩
    by_contra hnot
    obtain ⟨K, U, hK, hmono, hgt⟩ := h y x hnot
    have hV_lip : LipschitzWith K (fun z ↦ U z - U e) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Real.dist_eq, sub_sub_sub_cancel_right] using hK.dist_le_mul a b
    let V : OptimalTransport.LipZero E e := ⟨fun z ↦ U z - U e, ⟨K, hV_lip⟩, sub_self _⟩
    have hV_mem : V ∈ {W : OptimalTransport.LipZero E e | ∀ a b : E, r a b → W a ≥ W b} :=
      fun a b hab ↦ sub_le_sub_right (hmono a b hab) (U e)
    have hV_ge : V x ≥ V y := hrep V hV_mem
    have hV_lt : V x < V y := sub_lt_sub_right hgt (U e)
    exact hV_lt.not_ge hV_ge
  · rintro ⟨𝒰, h𝒰⟩ x y hnyx
    have hnot : ¬ ∀ U ∈ 𝒰, U y ≥ U x := by
      intro hforall
      exact hnyx ((h𝒰 y x).2 hforall)
    push Not at hnot
    obtain ⟨U, hU_mem, hU_gt⟩ := hnot
    exact ⟨_, U, U.lipschitzWith_lipschitzConst, fun a b hab ↦ (h𝒰 a b).1 hab U hU_mem, hU_gt⟩

/-- Every Levin-Lipschitz relation on a pseudometric space is closed in `E × E`. -/
theorem isClosed_of_isLevinLipschitz {E : Type*} [PseudoMetricSpace E]
    {r : E → E → Prop} (hr : IsLevinLipschitz r) :
    IsClosed {z : E × E | r z.1 z.2} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_
  have hnot : ¬ r z.1 z.2 := hz
  obtain ⟨K, U, hK, hmono, hgt⟩ := hr z.2 z.1 hnot
  refine ⟨{w : E × E | U w.1 < U w.2}, fun w hw hw_rel ↦ ?_, ?_, hgt⟩
  · exact (hw : U w.1 < U w.2).not_ge (hmono w.1 w.2 hw_rel)
  · exact isOpen_lt (hK.continuous.comp continuous_fst) (hK.continuous.comp continuous_snd)

/-- Restricted closedness of `IsLevinLipschitzOn S r` inside `S × S`. -/
theorem isClosed_on_of_isLevinLipschitzOn {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {r : E → E → Prop} (hr : IsLevinLipschitzOn S r) :
    IsClosed {z : S × S | r z.1.1 z.2.1} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_
  have hnot : ¬ r z.1.1 z.2.1 := hz
  obtain ⟨K, U, hK, hmono, hgt⟩ := hr z.2.1 z.2.2 z.1.1 z.1.2 hnot
  let f₀ : S → ℝ := fun p ↦ U p.1
  have hf_cont : Continuous f₀ :=
    continuousOn_iff_continuous_domRestrict.mp hK.continuousOn
  refine ⟨{w : S × S | f₀ w.1 < f₀ w.2}, fun w hw hw_rel ↦ ?_, ?_, hgt⟩
  · exact (hw : U w.1.1 < U w.2.1).not_ge (hmono w.1.1 w.1.2 w.2.1 w.2.2 hw_rel)
  · exact isOpen_lt (hf_cont.comp continuous_fst) (hf_cont.comp continuous_snd)

/-- Representation by a single Lipschitz utility immediately implies `IsLevinLipschitz`. -/
theorem isLevinLipschitz_of_single_lipschitz {E : Type*} [PseudoMetricSpace E]
    {r : E → E → Prop} {K : ℝ≥0} {U : E → ℝ} (hK : LipschitzWith K U)
    (hrep : ∀ a b : E, r a b ↔ U a ≥ U b) : IsLevinLipschitz r := by
  intro x y hnyx
  refine ⟨K, U, hK, fun a b hab ↦ (hrep a b).1 hab, ?_⟩
  by_contra hle
  exact hnyx ((hrep y x).2 (not_lt.mp hle))

private lemma lipschitzWith_one_arctan : LipschitzWith 1 Real.arctan := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hderiv : ∀ t : ℝ, t ∈ Set.univ → ‖deriv Real.arctan t‖ ≤ (1 : ℝ) := fun t _ ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [Real.deriv_arctan, Real.norm_eq_abs]
    dsimp only
    rw [abs_of_pos (one_div_pos.mpr hpos), one_div]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
  have hdiff : ∀ t : ℝ, t ∈ Set.univ → DifferentiableAt ℝ Real.arctan t := fun t _ ↦
    (Real.hasDerivAt_arctan t).differentiableAt
  have hbd := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv convex_univ (mem_univ y)
    (mem_univ x)
  simpa [Real.norm_eq_abs, one_mul, abs_sub_comm] using hbd

/-- **Levin's theorem for total preorders**: on a second-countable pseudometric space, any
total relation `r` is Levin-Lipschitz if and only if it is represented by a single Lipschitz
utility `U : E → ℝ`. -/
theorem isLevinLipschitz_iff_exists_single_lipschitz_of_isTotal {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] {r : E → E → Prop} (htot : Std.Total r) :
    IsLevinLipschitz r ↔
      ∃ (K : ℝ≥0) (U : E → ℝ), LipschitzWith K U ∧ ∀ a b : E, r a b ↔ U a ≥ U b := by
  refine ⟨fun hr ↦ ?_, fun ⟨K, U, hK, hrep⟩ ↦ isLevinLipschitz_of_single_lipschitz hK hrep⟩
  rw [isLevinLipschitz_iff_exists_lipschitzWith_one] at hr
  let W : Set (E × E) := {z : E × E | ¬ r z.2 z.1}
  by_cases hW : W = ∅
  · refine ⟨0, fun _ ↦ 0, LipschitzWith.const 0, fun a b ↦ ?_⟩
    have hnot : ¬ (b, a) ∈ W := by simp [hW]
    have hab : r a b := by
      change ¬ ¬ r a b at hnot
      exact not_not.mp hnot
    simp [hab]
  · obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hW
    have hcover : ∀ z : W, ∃ U : E → ℝ,
        LipschitzWith 1 U ∧ (∀ a b : E, r a b → U a ≥ U b) ∧ U z.1.1 > U z.1.2 := fun z ↦
      hr z.1.1 z.1.2 z.2
    choose U hU_lip hU_mono hU_gt using hcover
    let O : W → Set (E × E) := fun z ↦ {w : E × E | U z w.2 < U z w.1}
    have hO_open (z : W) : IsOpen (O z) :=
      isOpen_lt ((hU_lip z).continuous.comp continuous_snd)
        ((hU_lip z).continuous.comp continuous_fst)
    obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable O hO_open
    have hT_ne : T.Nonempty := by
      by_contra hTe
      rw [Set.not_nonempty_iff_eq_empty.mp hTe] at hT_eq
      simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hT_eq
      have hw₀_mem : w₀ ∈ ⋃ z : W, O z := mem_iUnion.mpr ⟨⟨w₀, hw₀⟩, hU_gt ⟨w₀, hw₀⟩⟩
      rw [← hT_eq] at hw₀_mem
      exact hw₀_mem
    have _inst_ne : Nonempty T := nonempty_subtype.mpr hT_ne
    have _inst_cnt : Countable T := hT_cnt.to_subtype
    obtain ⟨φ, hφ_surj⟩ := exists_surjective_nat T
    let V : ℕ → E → ℝ := fun n x ↦ Real.arctan (U (φ n).1 x)
    have hV_lip (n : ℕ) : LipschitzWith 1 (V n) :=
      (lipschitzWith_one_arctan.comp (hU_lip (φ n).1)).weaken (by norm_num)
    have hV_mono (n : ℕ) {a b : E} (hab : r a b) : V n a ≥ V n b :=
      Real.arctan_strictMono.monotone (hU_mono (φ n).1 a b hab)
    have hV_bnd (n : ℕ) (x : E) : |V n x| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have hhalf_summable : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
      have h := summable_geometric_two.mul_left (1 / 2 : ℝ)
      simpa [pow_succ'] using h
    have hhalf_tsum : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
      have h : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
        simpa [pow_succ'] using
          tsum_mul_left (f := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (a := (1 / 2 : ℝ))
      rw [h, tsum_geometric_two]
      norm_num
    have h_summable (x : E) : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * V n x) := by
      refine Summable.of_norm_bounded (hhalf_summable.mul_right (Real.pi / 2)) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hV_bnd n x) (by positivity)
    let Usum : E → ℝ := fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * V n x
    have hUsum_lip : LipschitzWith 1 Usum := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      have hsub : Usum x - Usum y =
          ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (V n x - V n y) := by
        rw [← (h_summable x).tsum_sub (h_summable y)]
        refine tsum_congr fun n ↦ ?_
        ring
      have hterm_norm (n : ℕ) :
          ‖(1 / 2 : ℝ) ^ (n + 1) * (V n x - V n y)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * dist x y := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [Real.dist_eq] using (hV_lip n).dist_le_mul x y
      have hrhs_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * dist x y) :=
        hhalf_summable.mul_right (dist x y)
      rw [← Real.norm_eq_abs, hsub]
      calc ‖∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (V n x - V n y)‖
          ≤ ∑' n : ℕ, ‖(1 / 2 : ℝ) ^ (n + 1) * (V n x - V n y)‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              hterm_norm hrhs_sum)
        _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * dist x y :=
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hrhs_sum).tsum_le_tsum
              hterm_norm hrhs_sum
        _ = dist x y := by rw [tsum_mul_right, hhalf_tsum, one_mul]
    refine ⟨1, Usum, hUsum_lip, fun a b ↦ ?_⟩
    constructor
    · intro hab
      refine (h_summable b).tsum_le_tsum (fun n ↦ ?_) (h_summable a)
      exact mul_le_mul_of_nonneg_left (hV_mono n hab) (by positivity)
    · intro hle
      by_contra hnab
      have hba : r b a := (htot.total a b).resolve_left hnab
      have hw_mem : (b, a) ∈ ⋃ z ∈ T, O z := by
        rw [hT_eq]
        exact mem_iUnion.mpr ⟨⟨(b, a), hnab⟩, hU_gt ⟨(b, a), hnab⟩⟩
      simp only [mem_iUnion, exists_prop] at hw_mem
      obtain ⟨z, hzT, hz_lt⟩ := hw_mem
      obtain ⟨n₀, hn₀⟩ := hφ_surj ⟨z, hzT⟩
      have hlt_n₀ : (1 / 2 : ℝ) ^ (n₀ + 1) * V n₀ a < (1 / 2 : ℝ) ^ (n₀ + 1) * V n₀ b := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        refine Real.arctan_strictMono ?_
        simpa [O, hn₀] using hz_lt
      have hle_all : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * V n a ≤ (1 / 2 : ℝ) ^ (n + 1) * V n b :=
        fun n ↦ mul_le_mul_of_nonneg_left (hV_mono n hba) (by positivity)
      have hlt_sum : Usum a < Usum b :=
        (h_summable a).tsum_lt_tsum hle_all hlt_n₀ (h_summable b)
      exact hlt_sum.not_ge hle

/-- For any `K`-Lipschitz `u : X → ℝ`, expectation `p ↦ ∫ x, u x ∂p` is `K`-Lipschitz on
`TauCeti.WassersteinSpace 1 X` equipped with `w1MetricSpace X`. -/
theorem lipschitzWith_integral_w1 {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {K : ℝ≥0} {u : X → ℝ} (hu : LipschitzWith K u) :
    let _inst : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
    LipschitzWith K (fun p : TauCeti.WassersteinSpace 1 X ↦ ∫ x, u x ∂(deltaOneMeasure p)) := by
  let _inst : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq, dist_w1MetricSpace_eq]
  exact abs_integral_sub_le_mul_w1Dist p q hu

/-- Every preorder on `TauCeti.WassersteinSpace 1 X` admitting a Lipschitz Bernoulli
multi-utility is Lipschitz in the sense of Levin under `w1MetricSpace X`. -/
theorem isLevinLipschitz_of_isLipschitzMultiUtility {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    {𝒰 : Set (X → ℝ)} (h𝒰 : IsLipschitzMultiUtility r 𝒰) :
    let _inst : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
    IsLevinLipschitz r := by
  let _inst : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
  rw [isLevinLipschitz_iff]
  intro p q hnqp
  rw [isLipschitzMultiUtility_iff] at h𝒰
  have hnot : ¬ ∀ u ∈ 𝒰, ∫ x, u x ∂(deltaOneMeasure q) ≥ ∫ x, u x ∂(deltaOneMeasure p) := by
    intro hforall
    exact hnqp ((h𝒰.2 q p).2 hforall)
  push Not at hnot
  obtain ⟨u, hu_mem, hu_gt⟩ := hnot
  obtain ⟨K, hu_lip⟩ := h𝒰.1 u hu_mem
  refine ⟨K, fun m ↦ ∫ x, u x ∂(deltaOneMeasure m), lipschitzWith_integral_w1 hu_lip, ?_, hu_gt⟩
  intro a b hab
  exact (h𝒰.2 a b).1 hab u hu_mem

end LevinLipschitz

/-! ### 2. Counterexample to Literal Lemma 4.12 -/

section CounterexampleLemma4_12

/-- Counterexample showing that a single Fréchet derivative cannot in general approximate a chord
increment: on `S = Set.Icc (-1 : ℝ) 1` with affine preorder `r = (· = ·)` and `1`-Lipschitz
`r`-increasing function `f t = |t|`, taking `x = 1`, `y = -1`, `ε = 1 / 2`, every derivative `g`
within `S` at any `z ∈ S` satisfies `|g x - g y - (f x - f y)| = 2 ≥ ε`. -/
theorem levin1_false_witness :
    let S : Set ℝ := Set.Icc (-1 : ℝ) 1
    let r : ℝ → ℝ → Prop := (· = ·)
    let f : ℝ → ℝ := fun t ↦ |t|
    let x : ℝ := 1
    let y : ℝ := -1
    let ε : ℝ := 1 / 2
    IsClosed S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
      IsPreorderOn S r ∧ IsTVSAffineOn S r ∧
      LipschitzWith 1 f ∧ (∀ a ∈ S, ∀ b ∈ S, r a b → f a ≥ f b) ∧
      x ∈ S ∧ y ∈ S ∧ 0 < ε ∧
      ∀ z ∈ S, ∀ g : ℝ →L[ℝ] ℝ, HasFDerivWithinAt f g S z →
        |g x - g y - (f x - f y)| = 2 ∧ ε ≤ |g x - g y - (f x - f y)| := by
  intro S r f x y ε
  have hS_closed : IsClosed S := isClosed_Icc
  have hS_conv : Convex ℝ S := convex_Icc (-1) 1
  have hS_int : (interior S).Nonempty := by
    rw [show interior S = Set.Ioo (-1 : ℝ) 1 from interior_Icc]
    exact ⟨0, by norm_num⟩
  have hpre : IsPreorderOn S r :=
    (isPreorderOn_iff S r).mpr ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ hab hbc ↦ hab.trans hbc⟩
  have haff : IsTVSAffineOn S r := by
    rw [isTVSAffineOn_iff]
    intro p q z _ _ _ t _ ht1
    have h1t : (1 - t) ≠ 0 := sub_ne_zero.mpr ht1.ne'
    simp only [r, smul_eq_mul, add_left_inj]
    exact ⟨fun hpq ↦ by rw [hpq], fun hmul ↦ mul_left_cancel₀ h1t hmul⟩
  have hlip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact abs_abs_sub_abs_le_abs_sub a b
  have hmono : ∀ a ∈ S, ∀ b ∈ S, r a b → f a ≥ f b := fun a _ b _ hab ↦ by rw [hab]
  have hx : x ∈ S := by simp [S, x]
  have hy : y ∈ S := by simp [S, y]
  have hε : 0 < ε := by norm_num [ε]
  refine ⟨hS_closed, hS_conv, hS_int, hpre, haff, hlip, hmono, hx, hy, hε, ?_⟩
  intro z hz g hg
  have hderiv : HasDerivWithinAt f (g 1) S z := hg.hasDerivWithinAt
  have h_eval : g x - g y - (f x - f y) = 2 * g 1 := by
    have hg1 : g (-1 : ℝ) = -g 1 := by simp
    simp only [x, y, f, abs_one, abs_neg, sub_self, sub_zero, hg1]
    ring
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have h_id : HasDerivAt f (-1) z := by
      have h_ev : f =ᶠ[𝓝 z] fun t : ℝ ↦ -t := by
        filter_upwards [isOpen_Iio.mem_nhds hz_neg] with t ht
        exact abs_of_neg ht
      exact (hasDerivAt_neg z).congr_of_eventuallyEq h_ev
    have hg1 : g 1 = -1 :=
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) z hz).eq_deriv S hderiv h_id.hasDerivWithinAt
    rw [h_eval, hg1]
    constructor <;> norm_num [ε]
  · exfalso
    have h_pos_side : HasDerivWithinAt f 1 (Set.Ico (0 : ℝ) 1) 0 := by
      have h_id : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Set.Ico (0 : ℝ) 1) 0 :=
        hasDerivWithinAt_id 0 (Set.Ico (0 : ℝ) 1)
      refine h_id.congr (fun t ht ↦ abs_of_nonneg ht.1) (by simp [f])
    have h_neg_side : HasDerivWithinAt f (-1) (Set.Ioc (-1 : ℝ) 0) 0 := by
      have h_neg : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Set.Ioc (-1 : ℝ) 0) 0 :=
        (hasDerivWithinAt_id 0 (Set.Ioc (-1 : ℝ) 0)).neg
      refine h_neg.congr (fun t ht ↦ abs_of_nonpos ht.2) (by simp [f])
    have hsub1 : Set.Ico (0 : ℝ) 1 ⊆ S := fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
    have hsub2 : Set.Ioc (-1 : ℝ) 0 ⊆ S := fun t ht ↦ ⟨ht.1.le, by linarith [ht.2]⟩
    have hg1 : g 1 = 1 :=
      (uniqueDiffOn_Ico 0 1 0 ⟨le_rfl, zero_lt_one⟩).eq_deriv _ (hderiv.mono hsub1) h_pos_side
    have hg2 : g 1 = -1 :=
      (uniqueDiffOn_Ioc (-1) 0 0 ⟨by norm_num, le_rfl⟩).eq_deriv _ (hderiv.mono hsub2) h_neg_side
    linarith
  · have h_id : HasDerivAt f 1 z := by
      have h_ev : f =ᶠ[𝓝 z] fun t : ℝ ↦ t := by
        filter_upwards [isOpen_Ioi.mem_nhds hz_pos] with t ht
        exact abs_of_pos ht
      exact (hasDerivAt_id z).congr_of_eventuallyEq h_ev
    have hg1 : g 1 = 1 :=
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) z hz).eq_deriv S hderiv h_id.hasDerivWithinAt
    rw [h_eval, hg1]
    constructor <;> norm_num [ε]

/-- Negation on `ℝ` of the single-derivative `∀` chord-approximation claim. -/
theorem not_levin1_literal_real :
    ¬ ∀ (S : Set ℝ) (_ : IsClosed S) (_ : Convex ℝ S) (_ : (interior S).Nonempty)
      (r : ℝ → ℝ → Prop) (_ : IsPreorderOn S r) (_ : IsTVSAffineOn S r)
      (f : ℝ → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ a ∈ S, ∀ b ∈ S, r a b → f a ≥ f b)
      (x y : ℝ) (_ : x ∈ S) (_ : y ∈ S) (ε : ℝ) (_ : 0 < ε),
      ∃ z ∈ S, ∃ g : ℝ →L[ℝ] ℝ, HasFDerivWithinAt f g S z ∧
        |g x - g y - (f x - f y)| < ε ∧ (∀ a ∈ S, ∀ b ∈ S, r a b → g a ≥ g b) := by
  intro H
  obtain ⟨hcl, hconv, hint, hpre, haff, hlip, hmono, hx, hy, hε, hcontra⟩ := levin1_false_witness
  obtain ⟨z, hz, g, hg, hlt, _⟩ :=
    H (Set.Icc (-1 : ℝ) 1) hcl hconv hint (· = ·) hpre haff (fun t ↦ |t|) hlip hmono
      1 (-1) hx hy (1 / 2) hε
  have heq := (hcontra z hz g hg).1
  simp only [abs_one, abs_neg, sub_self, sub_zero] at hlt heq
  linarith

end CounterexampleLemma4_12

/-! ### 3. Sharp Repair (`levin1_repaired`) and Lemma 4.13 (`levin2_of_convex_interior`) -/

section LevinLinearization

/-- Any Fréchet derivative of an `r`-increasing function at an interior point `z ∈ interior S`
of a convex set `S` equipped with a weakly affine preorder `r` is itself `r`-increasing on `S`. -/
theorem isMono_fderiv_of_isTVSWeaklyAffineOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS_conv : Convex ℝ S) {r : E → E → Prop} (hpre : IsPreorderOn S r)
    (hwa : IsTVSWeaklyAffineOn S r) {f : E → ℝ}
    (hf_mono : ∀ a ∈ S, ∀ b ∈ S, r a b → f a ≥ f b)
    {z : E} (hz_int : z ∈ interior S) (hz_diff : DifferentiableAt ℝ f z)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) (hab : r a b) :
    fderiv ℝ f z a ≥ fderiv ℝ f z b := by
  have hzS : z ∈ S := interior_subset hz_int
  have hineq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (f (z + t • (b - z)) - f z) / t ≤ (f (z + t • (a - z)) - f z) / t := by
    intro t ht
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have ha_t : (1 - t) • z + t • a ∈ S := hS_conv hzS ha h1t_nonneg ht.1.le hsum
    have hb_t : (1 - t) • z + t • b ∈ S := hS_conv hzS hb h1t_nonneg ht.1.le hsum
    have hr_t : r ((1 - t) • z + t • a) ((1 - t) • z + t • b) :=
      tvs_basiclemma_left hpre hwa ha hb hzS ht.1.le ht.2 hab
    have hf_t : f ((1 - t) • z + t • b) ≤ f ((1 - t) • z + t • a) := hf_mono _ ha_t _ hb_t hr_t
    have hza : z + t • (a - z) = (1 - t) • z + t • a := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hzb : z + t • (b - z) = (1 - t) • z + t • b := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hza, hzb]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hf_t (f z)) ht.1.le
  have hslope (v : E) :
      Tendsto (fun t : ℝ ↦ (f (z + t • v) - f z) / t) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f z v)) := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hfd : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • v) := by
      simpa using hz_diff.hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt 0 hline
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := ({0} : Set ℝ)ᶜ) fun _ ht ↦ ne_of_gt ht)
    exact hlim.congr fun t ↦ by simp [Function.comp_def, slope_def_field]
  have hsub_le : fderiv ℝ f z (b - z) ≤ fderiv ℝ f z (a - z) := by
    refine le_of_tendsto_of_tendsto (hslope (b - z)) (hslope (a - z)) ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact hineq t ht
  rw [map_sub, map_sub] at hsub_le
  linarith

private lemma exists_fderiv_le_and_ge_on_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS_conv : Convex ℝ S)
    {f : E → ℝ} (hf_lip : LipschitzOnWith 1 f S) {x' y' : E}
    (hx' : x' ∈ interior S) (hy' : y' ∈ interior S) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₁ ∈ interior S, ∃ z₂ ∈ interior S, ∃ u : E,
      ‖u‖ < ε ∧
      x' + u ∈ interior S ∧ y' + u ∈ interior S ∧
      DifferentiableAt ℝ f z₁ ∧ DifferentiableAt ℝ f z₂ ∧
      fderiv ℝ f z₁ (x' - y') ≤ f (x' + u) - f (y' + u) ∧
      f (x' + u) - f (y' + u) ≤ fderiv ℝ f z₂ (x' - y') := by
  let O : Set E := interior S
  have hO_open : IsOpen O := isOpen_interior
  have hO_conv : Convex ℝ O := hS_conv.interior
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hO_open.mem_nhds hx')
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hO_open.mem_nhds hy')
  set r : ℝ := min (min r₁ r₂) ε
  have hr_pos : 0 < r := lt_min (lt_min hr₁ hr₂) hε
  let instMeas : MeasurableSpace E := borel E
  have instBorel : BorelSpace E := ⟨rfl⟩
  let w := Module.Basis.ofVectorSpace ℝ E
  let μ : Measure E := w.addHaar
  have hfO : LipschitzOnWith 1 f O := hf_lip.mono interior_subset
  have hfO_loc : LocallyLipschitzOn O f := fun _ hz ↦
    ⟨1, O, nhdsWithin_le_nhds (hO_open.mem_nhds hz), hfO⟩
  have hae_diff : ∀ᵐ z ∂μ, z ∈ O → DifferentiableAt ℝ f z :=
    hfO_loc.ae_differentiableAt_of_mem hO_open
  let Bad : Set E := {z | ¬ (z ∈ O → DifferentiableAt ℝ f z)}
  obtain ⟨N, hBadN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_diff)
  let v : E := x' - y'
  let φ : E × ℝ → ℝ≥0∞ := fun p ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y' + p.1 + p.2 • v)
  have hφ_meas : Measurable φ :=
    (measurable_const.indicator hN_meas).comp
      ((continuous_const.add continuous_fst).add
        (continuous_snd.smul continuous_const)).measurable
  let μ₁ : Measure E := μ.restrict (Metric.ball (0 : E) r)
  let μ₂ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hton : ∫⁻ u, (∫⁻ s, φ (u, s) ∂μ₂) ∂μ₁ = ∫⁻ s, (∫⁻ u, φ (u, s) ∂μ₁) ∂μ₂ := by
    rw [← lintegral_prod φ hφ_meas.aemeasurable, lintegral_prod_symm φ hφ_meas.aemeasurable]
  have hinner (s : ℝ) : ∫⁻ u, φ (u, s) ∂μ₁ = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hrew : ∀ u : E, y' + u + s • v = u + (y' + s • v) := fun u ↦ by abel
    calc ∫⁻ u, φ (u, s) ∂μ₁
        ≤ ∫⁻ u, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u + (y' + s • v)) ∂μ := by
          simp_rw [φ, hrew]
          exact lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ z, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μ :=
          (measurePreserving_add_right μ (y' + s • v)).lintegral_comp
            (measurable_const.indicator hN_meas)
      _ = μ N := by rw [lintegral_indicator hN_meas, setLIntegral_one]
      _ = 0 := hN_null
  simp_rw [hinner, lintegral_zero] at hton
  have hae_u : ∀ᵐ u ∂μ₁, ∫⁻ s, φ (u, s) ∂μ₂ = 0 :=
    (lintegral_eq_zero_iff hφ_meas.lintegral_prod_right').mp hton
  have hμ₁_ne : μ₁ ≠ 0 := by
    intro h0
    have hpos : 0 < μ (Metric.ball (0 : E) r) :=
      Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self hr_pos⟩
    exact hpos.ne'
      (by simpa [μ₁, Measure.restrict_apply_univ] using congrArg (fun m ↦ m Set.univ) h0)
  have : (ae μ₁).NeBot := ae_neBot.mpr hμ₁_ne
  obtain ⟨u, hu_ball, hu_int⟩ :=
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).and hae_u).exists
  have hφ_u : Measurable (fun s : ℝ ↦ φ (u, s)) := hφ_meas.comp measurable_prodMk_left
  have hae_s_eq : ∀ᵐ s ∂μ₂, φ (u, s) = 0 := (lintegral_eq_zero_iff hφ_u).mp hu_int
  have hae_s : ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ioo (0 : ℝ) 1 → y' + u + s • v ∉ N := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_s_eq] with s hs hsIoo
    have h0 := hs hsIoo
    by_contra hmem
    simp [φ, hmem] at h0
  have hu_norm : ‖u‖ < ε := by
    have hlt : dist u 0 < r := Metric.mem_ball.mp hu_ball
    rw [dist_zero_right] at hlt
    exact hlt.trans_le (min_le_right _ _)
  have hxu : x' + u ∈ O := hball₁ <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
    exact (Metric.mem_ball.mp hu_ball).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hyu : y' + u ∈ O := hball₂ <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
    exact (Metric.mem_ball.mp hu_ball).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hseg_O : ∀ s ∈ Set.Icc (0 : ℝ) 1, y' + u + s • v ∈ O := fun s hs ↦ by
    have hrew : y' + u + s • v = (1 - s) • (y' + u) + s • (x' + u) := by
      dsimp [v]; rw [sub_smul, one_smul, smul_add, smul_add, smul_sub]; abel
    rw [hrew]
    exact hO_conv hyu hxu (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  let g₀ : ℝ → ℝ := fun s ↦ f (y' + u + s • v)
  have hg₀_lip : LipschitzOnWith ‖v‖₊ g₀ (Set.uIcc (0 : ℝ) 1) := by
    have hline : LipschitzOnWith ‖v‖₊ (fun s : ℝ ↦ y' + u + s • v) (Set.uIcc (0 : ℝ) 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun s₁ _ s₂ _ ↦ ?_
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.dist_eq,
        Real.norm_eq_abs, coe_nnNorm, mul_comm]
    refine (hf_lip.comp hline fun s hs ↦ ?_).weaken (by rw [one_mul])
    exact interior_subset (hseg_O s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs))
  have hg₀_ac : AbsolutelyContinuousOnInterval g₀ 0 1 := hg₀_lip.absolutelyContinuousOnInterval
  have hftc : ∫ s in (0 : ℝ)..1, deriv g₀ s = f (x' + u) - f (y' + u) := by
    rw [hg₀_ac.integral_deriv_eq_sub]
    have h1 : g₀ 1 = f (x' + u) := by
      simp only [g₀, one_smul, v]
      congr 1; abel
    have h0 : g₀ 0 = f (y' + u) := by simp [g₀]
    rw [h1, h0]
  have hne_zero : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := ae_iff.mpr (by simp)
  have hne_one : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := ae_iff.mpr (by simp)
  have hderiv_ae : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ (y' + u + s • v ∈ O) ∧ DifferentiableAt ℝ f (y' + u + s • v) ∧
        deriv g₀ s = fderiv ℝ f (y' + u + s • v) v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_s,
      ae_restrict_of_ae hne_zero, ae_restrict_of_ae hne_one] with s hsIoc hs_good hs0 hs1
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hs1⟩
    have hsO : y' + u + s • v ∈ O := hseg_O s ⟨hsIoc.1.le, hsIoc.2⟩
    have hnotN : y' + u + s • v ∉ N := hs_good hsIoo
    have hdiff : DifferentiableAt ℝ f (y' + u + s • v) := by
      by_contra hnot
      exact hnotN (hBadN fun h ↦ hnot (h hsO))
    have hline : HasDerivAt (fun t : ℝ ↦ y' + u + t • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add (y' + u)
    have hcomp : HasDerivAt g₀ (fderiv ℝ f (y' + u + s • v) v) s :=
      hdiff.hasFDerivAt.comp_hasDerivAt s hline
    exact ⟨hsIoo, hsO, hdiff, hcomp.deriv⟩
  let c : ℝ := f (x' + u) - f (y' + u)
  have hint_sub : ∫ s in Set.Ioc (0 : ℝ) 1, (deriv g₀ s - c) = 0 := by
    have h1 : ∫ s in Set.Ioc (0 : ℝ) 1, deriv g₀ s = c := by
      simpa [intervalIntegral.integral_of_le zero_le_one] using hftc
    have h2 : IntegrableOn (deriv g₀) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        hg₀_ac.intervalIntegrable_deriv
    have h3 : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc 0 1) :=
      integrableOn_const (by simp)
    rw [integral_sub h2 h3, h1, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_mul, sub_self]
  have hint_sub2 : ∫ s in Set.Ioc (0 : ℝ) 1, (c - deriv g₀ s) = 0 := by
    have hneg : (fun s ↦ c - deriv g₀ s) = fun s ↦ -(deriv g₀ s - c) := by ext s; ring
    rw [hneg, integral_neg, hint_sub, neg_zero]
  have hμIoc_ne : (volume.restrict (Set.Ioc (0 : ℝ) 1)) ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ≥0∞) < volume (Set.Ioc (0 : ℝ) 1) := by
      rw [Real.volume_Ioc]; norm_num
    exact hpos.ne' (by simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m Set.univ) h0)
  have hnebot : (ae (volume.restrict (Set.Ioc (0 : ℝ) 1))).NeBot := ae_neBot.mpr hμIoc_ne
  have h_le_ex : ∃ s₁ ∈ Set.Ioo (0 : ℝ) 1, y' + u + s₁ • v ∈ O ∧
      DifferentiableAt ℝ f (y' + u + s₁ • v) ∧ fderiv ℝ f (y' + u + s₁ • v) v ≤ c := by
    by_contra hnone
    push Not at hnone
    have hpos_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ deriv g₀ s - c := by
      filter_upwards [hderiv_ae] with s ⟨hsIoo, hsO, hdiff, hderiv⟩
      have hgt := hnone s hsIoo hsO hdiff
      linarith
    have hstrict_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 < deriv g₀ s - c := by
      filter_upwards [hderiv_ae] with s ⟨hsIoo, hsO, hdiff, hderiv⟩
      have hgt := hnone s hsIoo hsO hdiff
      linarith
    have hint_zero : IntegrableOn (fun s ↦ deriv g₀ s - c) (Set.Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        hg₀_ac.intervalIntegrable_deriv).sub (integrableOn_const (by simp))
    have hzero_ae : (fun s ↦ deriv g₀ s - c) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hpos_ae hint_zero).mp hint_sub
    obtain ⟨s, hs_pos, hs_zero⟩ := (hstrict_ae.and hzero_ae).exists
    change deriv g₀ s - c = 0 at hs_zero
    linarith
  have h_ge_ex : ∃ s₂ ∈ Set.Ioo (0 : ℝ) 1, y' + u + s₂ • v ∈ O ∧
      DifferentiableAt ℝ f (y' + u + s₂ • v) ∧ c ≤ fderiv ℝ f (y' + u + s₂ • v) v := by
    by_contra hnone
    push Not at hnone
    have hpos_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ c - deriv g₀ s := by
      filter_upwards [hderiv_ae] with s ⟨hsIoo, hsO, hdiff, hderiv⟩
      have hlt := hnone s hsIoo hsO hdiff
      linarith
    have hstrict_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 < c - deriv g₀ s := by
      filter_upwards [hderiv_ae] with s ⟨hsIoo, hsO, hdiff, hderiv⟩
      have hlt := hnone s hsIoo hsO hdiff
      linarith
    have hint_zero : IntegrableOn (fun s ↦ c - deriv g₀ s) (Set.Ioc 0 1) :=
      (integrableOn_const (by simp)).sub
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          hg₀_ac.intervalIntegrable_deriv)
    have hzero_ae : (fun s ↦ c - deriv g₀ s) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hpos_ae hint_zero).mp hint_sub2
    obtain ⟨s, hs_pos, hs_zero⟩ := (hstrict_ae.and hzero_ae).exists
    change c - deriv g₀ s = 0 at hs_zero
    linarith
  obtain ⟨s₁, _, hz₁O, hz₁_diff, hz₁_le⟩ := h_le_ex
  obtain ⟨s₂, _, hz₂O, hz₂_diff, hz₂_ge⟩ := h_ge_ex
  exact ⟨y' + u + s₁ • v, hz₁O, y' + u + s₂ • v, hz₂O, u, hu_norm, hxu, hyu,
    hz₁_diff, hz₂_diff, hz₁_le, hz₂_ge⟩

/-- **Convex-combination derivative approximation**: on any finite-dimensional real normed
space `E`, given a convex subset `S` with `(interior S).Nonempty`, a weakly affine preorder `r` on
`S`, a `1`-Lipschitz `r`-increasing function `f : E → ℝ` on `S`, `x, y ∈ S`, and `ε > 0`, there
exist two interior differentiability points `z₁, z₂ ∈ interior S` and a convex combination
`g = (1 - θ) • fderiv ℝ f z₁ + θ • fderiv ℝ f z₂` (`θ ∈ [0, 1]`) such that `‖g‖ ≤ 1`,
`g` is `r`-increasing on `S`, and `|g x - g y - (f x - f y)| < ε`. -/
theorem levin1_repaired {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS_conv : Convex ℝ S) (hS_int : (interior S).Nonempty)
    {r : E → E → Prop} (hpre : IsPreorderOn S r) (hwa : IsTVSWeaklyAffineOn S r)
    {f : E → ℝ} (hf_lip : LipschitzOnWith 1 f S)
    (hf_mono : ∀ a ∈ S, ∀ b ∈ S, r a b → f a ≥ f b)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₁ ∈ interior S, ∃ z₂ ∈ interior S, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ f z₁ ∧ DifferentiableAt ℝ f z₂ ∧
      let g : E →L[ℝ] ℝ := (1 - θ) • fderiv ℝ f z₁ + θ • fderiv ℝ f z₂
      ‖g‖ ≤ 1 ∧ (∀ a ∈ S, ∀ b ∈ S, r a b → g a ≥ g b) ∧
        |g x - g y - (f x - f y)| < ε := by
  obtain ⟨z₀, hz₀⟩ := hS_int
  let M : ℝ := max ‖z₀ - x‖ ‖z₀ - y‖ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (16 * M))
  have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
  let x' : E := x + δ • (z₀ - x)
  let y' : E := y + δ • (z₀ - y)
  have hx' : x' ∈ interior S := hS_conv.add_smul_sub_mem_interior hx hz₀ hδ_mem
  have hy' : y' ∈ interior S := hS_conv.add_smul_sub_mem_interior hy hz₀ hδ_mem
  have hxx' : ‖x' - x‖ < ε / 8 := by
    have hnorm : ‖x' - x‖ = δ * ‖z₀ - x‖ := by
      dsimp [x']
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_mem.1.le]
    rw [hnorm]
    have h1 : δ ≤ ε / (16 * M) := min_le_right _ _
    have h2 : ‖z₀ - x‖ < M := by dsimp [M]; linarith [le_max_left ‖z₀ - x‖ ‖z₀ - y‖]
    calc δ * ‖z₀ - x‖ ≤ (ε / (16 * M)) * M :=
          mul_le_mul h1 h2.le (norm_nonneg _) (by positivity)
      _ = ε / 16 := by field_simp [hM_pos.ne']
      _ < ε / 8 := by linarith
  have hyy' : ‖y' - y‖ < ε / 8 := by
    have hnorm : ‖y' - y‖ = δ * ‖z₀ - y‖ := by
      dsimp [y']
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_mem.1.le]
    rw [hnorm]
    have h1 : δ ≤ ε / (16 * M) := min_le_right _ _
    have h2 : ‖z₀ - y‖ < M := by dsimp [M]; linarith [le_max_right ‖z₀ - x‖ ‖z₀ - y‖]
    calc δ * ‖z₀ - y‖ ≤ (ε / (16 * M)) * M :=
          mul_le_mul h1 h2.le (norm_nonneg _) (by positivity)
      _ = ε / 16 := by field_simp [hM_pos.ne']
      _ < ε / 8 := by linarith
  obtain ⟨z₁, hz₁, z₂, hz₂, u, hu_norm, hxu, hyu, hz₁_diff, hz₂_diff, hz₁_le, hz₂_le⟩ :=
    exists_fderiv_le_and_ge_on_interior hS_conv hf_lip hx' hy' (show 0 < ε / 8 by positivity)
  let φ : ℝ → ℝ := fun θ ↦ ((1 - θ) • fderiv ℝ f z₁ + θ • fderiv ℝ f z₂) (x' - y')
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hφ0 : φ 0 ≤ f (x' + u) - f (y' + u) := by simpa [φ] using hz₁_le
  have hφ1 : f (x' + u) - f (y' + u) ≤ φ 1 := by simpa [φ] using hz₂_le
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn ⟨hφ0, hφ1⟩
  refine ⟨z₁, hz₁, z₂, hz₂, θ, hθ_mem, hz₁_diff, hz₂_diff, ?_⟩
  set g : E →L[ℝ] ℝ := (1 - θ) • fderiv ℝ f z₁ + θ • fderiv ℝ f z₂
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_mem.2
  have hθ0 : 0 ≤ θ := hθ_mem.1
  have hz₁_norm : ‖fderiv ℝ f z₁‖ ≤ 1 := by
    have hbd := norm_fderiv_le_of_lipschitzOn ℝ
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hz₁) interior_subset) hf_lip
    simpa using hbd
  have hz₂_norm : ‖fderiv ℝ f z₂‖ ≤ 1 := by
    have hbd := norm_fderiv_le_of_lipschitzOn ℝ
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hz₂) interior_subset) hf_lip
    simpa using hbd
  have hg_norm : ‖g‖ ≤ 1 := by
    calc ‖g‖ ≤ ‖(1 - θ) • fderiv ℝ f z₁‖ + ‖θ • fderiv ℝ f z₂‖ := norm_add_le _ _
      _ = (1 - θ) * ‖fderiv ℝ f z₁‖ + θ * ‖fderiv ℝ f z₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1θ, Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * 1 + θ * 1 := by gcongr
      _ = 1 := by ring
  have hg_mono : ∀ a ∈ S, ∀ b ∈ S, r a b → g a ≥ g b := fun a ha b hb hab ↦ by
    have h1 : fderiv ℝ f z₁ a ≥ fderiv ℝ f z₁ b :=
      isMono_fderiv_of_isTVSWeaklyAffineOn hS_conv hpre hwa hf_mono hz₁ hz₁_diff ha hb hab
    have h2 : fderiv ℝ f z₂ a ≥ fderiv ℝ f z₂ b :=
      isMono_fderiv_of_isTVSWeaklyAffineOn hS_conv hpre hwa hf_mono hz₂ hz₂_diff ha hb hab
    change (1 - θ) * fderiv ℝ f z₁ b + θ * fderiv ℝ f z₂ b ≤
      (1 - θ) * fderiv ℝ f z₁ a + θ * fderiv ℝ f z₂ a
    nlinarith
  have hg_eq : g (x' - y') = f (x' + u) - f (y' + u) := hθ_eq
  have hlip_bound : ∀ a ∈ S, ∀ b ∈ S, |f a - f b| ≤ ‖a - b‖ := fun a ha b hb ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hf_lip.dist_le_mul a ha b hb
  have hfx_err : |f (x' + u) - f x| ≤ ‖x' - x‖ + ‖u‖ := by
    have h1 := hlip_bound (x' + u) (interior_subset hxu) x hx
    have h2 : ‖x' + u - x‖ ≤ ‖x' - x‖ + ‖u‖ := by
      rw [show x' + u - x = (x' - x) + u by abel]
      exact norm_add_le _ _
    exact h1.trans h2
  have hfy_err : |f (y' + u) - f y| ≤ ‖y' - y‖ + ‖u‖ := by
    have h1 := hlip_bound (y' + u) (interior_subset hyu) y hy
    have h2 : ‖y' + u - y‖ ≤ ‖y' - y‖ + ‖u‖ := by
      rw [show y' + u - y = (y' - y) + u by abel]
      exact norm_add_le _ _
    exact h1.trans h2
  have hgx_err : |g (x - x')| ≤ ‖x' - x‖ := by
    calc |g (x - x')| ≤ ‖g‖ * ‖x - x'‖ := by simpa [Real.norm_eq_abs] using g.le_opNorm (x - x')
      _ ≤ 1 * ‖x - x'‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ = ‖x' - x‖ := by rw [one_mul, norm_sub_rev]
  have hgy_err : |g (y' - y)| ≤ ‖y' - y‖ := by
    calc |g (y' - y)| ≤ ‖g‖ * ‖y' - y‖ := by simpa [Real.norm_eq_abs] using g.le_opNorm (y' - y)
      _ ≤ 1 * ‖y' - y‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ = ‖y' - y‖ := one_mul _
  have hsplit : g x - g y - (f x - f y) =
      g (x - x') + g (y' - y) + (f (x' + u) - f x) - (f (y' + u) - f y) := by
    have hlin : g x - g y = g (x - x') + g (y' - y) + g (x' - y') := by
      calc g x - g y = g (x - y) := (map_sub g x y).symm
        _ = g ((x - x') + (y' - y) + (x' - y')) := by congr 1; abel
        _ = g (x - x') + g (y' - y) + g (x' - y') := by rw [map_add, map_add]
    rw [hlin, hg_eq]
    ring
  refine ⟨hg_norm, hg_mono, ?_⟩
  rw [hsplit]
  calc |g (x - x') + g (y' - y) + (f (x' + u) - f x) - (f (y' + u) - f y)|
      ≤ |g (x - x') + g (y' - y) + (f (x' + u) - f x)| + |f (y' + u) - f y| :=
        abs_sub _ _
    _ ≤ |g (x - x') + g (y' - y)| + |f (x' + u) - f x| + |f (y' + u) - f y| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |g (x - x')| + |g (y' - y)| + |f (x' + u) - f x| + |f (y' + u) - f y| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ < ε := by linarith

/-- **Exact two-point affine linearization**: under the hypotheses of `levin1_repaired`, passing
to a convergent subsequence yields `g : E →L[ℝ] ℝ` with `‖g‖ ≤ 1` and `g` `r`-increasing on `S`,
together with `c : ℝ`, such that `w ↦ g w + c` matches `f` exactly at `x` and `y`. -/
theorem levin2_of_convex_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS_conv : Convex ℝ S) (hS_int : (interior S).Nonempty)
    {r : E → E → Prop} (hpre : IsPreorderOn S r) (hwa : IsTVSWeaklyAffineOn S r)
    {f : E → ℝ} (hf_lip : LipschitzOnWith 1 f S)
    (hf_mono : ∀ a ∈ S, ∀ b ∈ S, r a b → f a ≥ f b)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ (g : E →L[ℝ] ℝ) (c : ℝ),
      ‖g‖ ≤ 1 ∧ (∀ a ∈ S, ∀ b ∈ S, r a b → g a ≥ g b) ∧ g x + c = f x ∧ g y + c = f y := by
  have hex : ∀ n : ℕ, ∃ g : StrongDual ℝ E,
      g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 ∧
      (∀ a ∈ S, ∀ b ∈ S, r a b → g a ≥ g b) ∧
      |g x - g y - (f x - f y)| < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨z₁, _, z₂, _, θ, _, _, _, hg_norm, hg_mono, hg_err⟩ :=
      levin1_repaired hS_conv hS_int hpre hwa hf_lip hf_mono hx hy
        (show 0 < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨(1 - θ) • fderiv ℝ f z₁ + θ • fderiv ℝ f z₂,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hg_norm, hg_mono, hg_err⟩
  choose gn hgn_ball hgn_mono hgn_err using hex
  have hcpt : IsCompact (Metric.closedBall (0 : StrongDual ℝ E) 1) :=
    isCompact_closedBall (0 : StrongDual ℝ E) 1
  obtain ⟨g, hg_ball, φ, hφ, hlim⟩ := hcpt.tendsto_subseq hgn_ball
  have hg_norm : ‖g‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hg_ball
  have hg_mono : ∀ a ∈ S, ∀ b ∈ S, r a b → g a ≥ g b := fun a ha b hb hab ↦ by
    have ha_lim : Tendsto (fun k ↦ gn (φ k) a) atTop (𝓝 (g a)) :=
      ((ContinuousLinearMap.apply ℝ ℝ a).continuous.tendsto g).comp hlim
    have hb_lim : Tendsto (fun k ↦ gn (φ k) b) atTop (𝓝 (g b)) :=
      ((ContinuousLinearMap.apply ℝ ℝ b).continuous.tendsto g).comp hlim
    exact le_of_tendsto_of_tendsto hb_lim ha_lim
      (Filter.Eventually.of_forall fun k ↦ hgn_mono (φ k) a ha b hb hab)
  have hxy_lim₁ : Tendsto (fun k ↦ gn (φ k) x - gn (φ k) y) atTop (𝓝 (g x - g y)) :=
    (((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto g).comp hlim).sub
      (((ContinuousLinearMap.apply ℝ ℝ y).continuous.tendsto g).comp hlim)
  have hxy_lim₂ : Tendsto (fun k ↦ gn (φ k) x - gn (φ k) y) atTop (𝓝 (f x - f y)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hk : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1
    have hdiv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk
    have hle : |(gn (φ k) x - gn (φ k) y) - (f x - f y)| ≤ ((k : ℝ) + 1)⁻¹ := by
      simpa [one_div] using (hgn_err (φ k)).le.trans hdiv
    rw [Real.dist_eq, one_div]
    exact hle
  have hxy_eq : g x - g y = f x - f y := tendsto_nhds_unique hxy_lim₁ hxy_lim₂
  refine ⟨g, f x - g x, hg_norm, hg_mono, by ring, ?_⟩
  linarith

/-- Affine-map formulation of exact two-point linearization: under the hypotheses of
`levin2_of_convex_interior`, there exists a `1`-Lipschitz `r`-increasing affine map
`h : E →ᵃ[ℝ] ℝ` matching `f` at `x` and `y`. -/
theorem levin2_affineMap_of_convex_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS_conv : Convex ℝ S) (hS_int : (interior S).Nonempty)
    {r : E → E → Prop} (hpre : IsPreorderOn S r) (hwa : IsTVSWeaklyAffineOn S r)
    {f : E → ℝ} (hf_lip : LipschitzOnWith 1 f S)
    (hf_mono : ∀ a ∈ S, ∀ b ∈ S, r a b → f a ≥ f b)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ h : E →ᵃ[ℝ] ℝ,
      LipschitzWith 1 h ∧ (∀ a ∈ S, ∀ b ∈ S, r a b → h a ≥ h b) ∧ h x = f x ∧ h y = f y := by
  obtain ⟨g, c, hg_norm, hg_mono, hgx, hgy⟩ :=
    levin2_of_convex_interior hS_conv hS_int hpre hwa hf_lip hf_mono hx hy
  let h : E →ᵃ[ℝ] ℝ := g.toLinearMap.toAffineMap + AffineMap.const ℝ E c
  have h_apply (w : E) : h w = g w + c := rfl
  refine ⟨h, LipschitzWith.of_dist_le_mul fun a b ↦ ?_, fun a ha b hb hab ↦ ?_, hgx, hgy⟩
  · have hdiff : h a - h b = g (a - b) := by
      rw [h_apply, h_apply, map_sub]
      ring
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, hdiff]
    calc |g (a - b)| ≤ ‖g‖ * ‖a - b‖ := by simpa [Real.norm_eq_abs] using g.le_opNorm (a - b)
      _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ = ‖a - b‖ := one_mul _
  · rw [h_apply, h_apply]
    linarith [hg_mono a ha b hb hab]

end LevinLinearization

attribute [nolint defsWithUnderscore] IsLevinLipschitz IsLevinLipschitzOn

end Papers.arxiv_2104_11205
