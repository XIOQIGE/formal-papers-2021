module

/- Source paper attribution (adapted work):
   Adapted from: Tobias Harz, "On smoothing of plurisubharmonic functions on
   unbounded domains", arXiv:2104.14448, https://arxiv.org/abs/2104.14448
   (DOI: https://doi.org/10.1090/proc/16237). Copyright (c) Tobias Harz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties (Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Core
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Separation of the General and Locally Bounded Cores on a Smooth Domain

This module formalizes the complex-line core separation domain on `EuclideanSpace ℂ (Fin 2)`
from Tobias Harz, "On smoothing of plurisubharmonic functions on unbounded domains"
(`arXiv:2104.14448`):

For every `C : ℝ`, the sublevel set
`Ω_C = {(z, w) ∈ ℂ² : log ‖w‖ + ‖z‖² + ‖w‖² < C}`
is a connected pseudoconvex open subset of `EuclideanSpace ℂ (Fin 2)` whose topological boundary
is smooth and strictly pseudoconvex at every point (its defining function
`r(z, w) = log ‖w‖ + ‖z‖² + ‖w‖² - C` has nonvanishing differential and positive definite Levi
form at every frontier point). The defining function `φ(z, w) = log ‖w‖ + ‖(z, w)‖² - C` is
strictly plurisubharmonic and negative on `Ω_C`, forcing `pshCore Ω_C = ∅`. On the other hand,
`Ω_C` contains the entire complex line `L = ℂ × {0}`, so every bounded-above locally bounded
plurisubharmonic function on `Ω_C` is finite and constant on `L` by Liouville's theorem, whence
`L ⊆ pshCoreLocBounded Ω_C` and `pshCore Ω_C ⊂ pshCoreLocBounded Ω_C`.

## Main declarations

* `Papers.arxiv_2104_14448.pshCore_chain_inclusions`: the chain of core inclusions
  `pshCore Ω ⊆ pshCoreLocBounded Ω ⊆ pshCoreSmooth 0 Ω ⊆ pshCoreSmooth k Ω ⊆ pshCoreSmooth m Ω`
  on any open subset `Ω` of a normed complex space for `k ≤ m` in `ℕ∞`.
* `Papers.arxiv_2104_14448.exampleCoreLineDefining`: the extended-real defining function
  `p ↦ ENNReal.log (ENNReal.ofReal ‖p 1‖) + ((‖p‖ ^ 2 - C : ℝ) : EReal)`.
* `Papers.arxiv_2104_14448.exampleCoreLineDomain`: the sublevel domain
  `{p | ENNReal.log (ENNReal.ofReal ‖p 1‖) + ((‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 : ℝ) : EReal) < C}`.
* `Papers.arxiv_2104_14448.complexLineFst`: the complex line `L = {p | p 1 = 0}` contained in
  `exampleCoreLineDomain C`.
* `Papers.arxiv_2104_14448.isOpen_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.isConnected_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.isPseudoconvex_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.exampleCoreLineDomain_smooth_strictlyPseudoconvex_boundary`: openness,
  connectedness, pseudoconvexity, and smooth strictly pseudoconvex boundary of
  `exampleCoreLineDomain C` for every `C : ℝ`.
* `Papers.arxiv_2104_14448.isStrictlyPlurisubharmonicOn_exampleCoreLineDefining`,
  `Papers.arxiv_2104_14448.pshCore_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.complexLineFst_subset_pshCoreLocBounded_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.pshCore_ssubset_pshCoreLocBounded_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.pshCore_ne_pshCoreLocBounded_exampleCoreLineDomain`: core separation
  `pshCore (exampleCoreLineDomain C) = ∅ ⊂ L ⊆ pshCoreLocBounded (exampleCoreLineDomain C)`.

## Source correspondence

In `main.tex` (Section 1, lines 210 and 216–222):

* Core inclusion chain (line 210): `Papers.arxiv_2104_14448.pshCore_chain_inclusions`.
* `` (lines 216–222):
  `Papers.arxiv_2104_14448.exampleCoreLineDefining`,
  `Papers.arxiv_2104_14448.exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.complexLineFst`,
  `Papers.arxiv_2104_14448.isOpen_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.isConnected_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.isPseudoconvex_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.exampleCoreLineDomain_smooth_strictlyPseudoconvex_boundary`,
  `Papers.arxiv_2104_14448.pshCore_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.complexLineFst_subset_pshCoreLocBounded_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.pshCore_ssubset_pshCoreLocBounded_exampleCoreLineDomain`,
  `Papers.arxiv_2104_14448.pshCore_ne_pshCoreLocBounded_exampleCoreLineDomain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14448

open Complex Set
open scoped ContDiff Topology

/-! ### Chain of core inclusions -/

section CoreInclusionChain

/-- **Chain of core inclusions.** For any open subset `Ω` of a normed complex space `V` and
regularity orders `k ≤ m` in `ℕ∞`, the plurisubharmonic cores satisfy the inclusion chain
`pshCore Ω ⊆ pshCoreLocBounded Ω ⊆ pshCoreSmooth 0 Ω ⊆ pshCoreSmooth k Ω ⊆ pshCoreSmooth m Ω`. -/
theorem pshCore_chain_inclusions {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Set V} (hΩ : IsOpen Ω) {k m : ℕ∞} (hkm : k ≤ m) :
    pshCore Ω ⊆ pshCoreLocBounded Ω ∧
    pshCoreLocBounded Ω ⊆ pshCoreSmooth 0 Ω ∧
    pshCoreSmooth 0 Ω ⊆ pshCoreSmooth k Ω ∧
    pshCoreSmooth k Ω ⊆ pshCoreSmooth m Ω :=
  ⟨pshCore_subset_pshCoreLocBounded Ω, pshCoreLocBounded_subset_pshCoreSmooth_zero hΩ,
    pshCoreSmooth_mono zero_le Ω, pshCoreSmooth_mono hkm Ω⟩

end CoreInclusionChain

/-! ### Definitions and basic membership lemmas -/

section Definitions

/-- The extended-real defining function `p ↦ log ‖p 1‖ + (‖p‖ ^ 2 - C)` on
`EuclideanSpace ℂ (Fin 2)` for parameter `C : ℝ`, taking the value `⊥` along `p 1 = 0`. -/
noncomputable def exampleCoreLineDefining (C : ℝ) (p : EuclideanSpace ℂ (Fin 2)) : EReal :=
  ENNReal.log (ENNReal.ofReal ‖p 1‖) + ((‖p‖ ^ 2 - C : ℝ) : EReal)

theorem exampleCoreLineDefining_def (C : ℝ) (p : EuclideanSpace ℂ (Fin 2)) :
    exampleCoreLineDefining C p =
      ENNReal.log (ENNReal.ofReal ‖p 1‖) + ((‖p‖ ^ 2 - C : ℝ) : EReal) := by
  rfl

/-- The unbounded domain `{(z, w) ∈ ℂ² : log ‖w‖ + ‖z‖² + ‖w‖² < C}` on
`EuclideanSpace ℂ (Fin 2)` for parameter `C : ℝ`. -/
def exampleCoreLineDomain (C : ℝ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {p | ENNReal.log (ENNReal.ofReal ‖p 1‖) + ((‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 : ℝ) : EReal) < (C : EReal)}

theorem exampleCoreLineDomain_def (C : ℝ) :
    exampleCoreLineDomain C =
      {p | ENNReal.log (ENNReal.ofReal ‖p 1‖) +
        ((‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 : ℝ) : EReal) < (C : EReal)} := by
  rfl

@[simp, grind =]
theorem mem_exampleCoreLineDomain_iff {C : ℝ} {p : EuclideanSpace ℂ (Fin 2)} :
    p ∈ exampleCoreLineDomain C ↔
      ENNReal.log (ENNReal.ofReal ‖p 1‖) + ((‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 : ℝ) : EReal) < (C : EReal) :=
  Iff.rfl

/-- The complex coordinate line `ℂ × {0} = {p | p 1 = 0}` in `EuclideanSpace ℂ (Fin 2)`. -/
def complexLineFst : Set (EuclideanSpace ℂ (Fin 2)) :=
  {p | p 1 = 0}

theorem complexLineFst_def :
    complexLineFst = {p : EuclideanSpace ℂ (Fin 2) | p 1 = 0} := by
  rfl

@[simp, grind =]
theorem mem_complexLineFst_iff {p : EuclideanSpace ℂ (Fin 2)} :
    p ∈ complexLineFst ↔ p 1 = 0 := Iff.rfl

private lemma euclidean_fin2_norm_sq (p : EuclideanSpace ℂ (Fin 2)) :
    ‖p‖ ^ 2 = ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The strict sublevel `{p | exampleCoreLineDefining C p < 0}` coincides with
`exampleCoreLineDomain C`. -/
theorem exampleCoreLineDefining_lt_zero_iff {C : ℝ} {p : EuclideanSpace ℂ (Fin 2)} :
    exampleCoreLineDefining C p < 0 ↔ p ∈ exampleCoreLineDomain C := by
  rw [exampleCoreLineDefining_def, mem_exampleCoreLineDomain_iff, euclidean_fin2_norm_sq]
  rcases eq_or_ne (p 1) 0 with h1 | h1
  · simp [h1, EReal.bot_lt_coe]
  · rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.2 h1), ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    constructor <;> intro h <;> linarith

/-- The complex line `ℂ × {0}` is contained in `exampleCoreLineDomain C` for every `C : ℝ`. -/
theorem complexLineFst_subset_exampleCoreLineDomain (C : ℝ) :
    complexLineFst ⊆ exampleCoreLineDomain C := by
  intro p hp
  rw [mem_complexLineFst_iff] at hp
  rw [mem_exampleCoreLineDomain_iff, hp]
  simp [EReal.bot_lt_coe]

end Definitions

/-! ### Domain topology, pseudoconvexity, and smooth strictly pseudoconvex boundary -/

section DomainAndBoundary

private lemma isPlurisubharmonicOn_log_snd :
    IsPlurisubharmonicOn (fun p : EuclideanSpace ℂ (Fin 2) ↦ ENNReal.log (ENNReal.ofReal ‖p 1‖))
      univ :=
  isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).differentiableOn

private lemma isPlurisubharmonicOn_log_snd_add_norm_sq :
    IsPlurisubharmonicOn
      (fun p : EuclideanSpace ℂ (Fin 2) ↦
        ENNReal.log (ENNReal.ofReal ‖p 1‖) + ((‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 : ℝ) : EReal))
      univ := by
  have hsq : IsPlurisubharmonicOn (fun p : EuclideanSpace ℂ (Fin 2) ↦ ((‖p‖ ^ 2 : ℝ) : EReal))
      univ :=
    (isStrictlyPlurisubharmonicOn_norm_sq isOpen_univ univ_nonempty).isPlurisubharmonicOn
  exact (isPlurisubharmonicOn_log_snd.add hsq).congr fun p _ ↦ by
    simp only [Pi.add_apply, euclidean_fin2_norm_sq]

private lemma exists_mem_exampleCoreLineDomain_snd_ne_zero (C : ℝ) :
    ∃ p ∈ exampleCoreLineDomain C, p 1 ≠ 0 := by
  let t : ℝ := Real.exp (min 0 (C - 2))
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_le_one : t ≤ 1 := by
    simp [t]
  let p : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (t : ℂ)
  have hp0 : p 0 = 0 := by simp [p]
  have hp1 : p 1 = (t : ℂ) := by simp [p]
  refine ⟨p, ?_, ?_⟩
  · rw [mem_exampleCoreLineDomain_iff, hp0, hp1, norm_zero, zero_pow two_ne_zero, zero_add,
      Complex.norm_of_nonneg ht_pos.le, ENNReal.log_ofReal_of_pos ht_pos, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    have hlog : Real.log t ≤ C - 2 := by
      rw [Real.log_exp]; exact min_le_right 0 (C - 2)
    have htsq : t ^ 2 ≤ 1 := by nlinarith
    linarith
  · rw [hp1]; exact ofReal_ne_zero.2 ht_pos.ne'

/-- `exampleCoreLineDomain C` is an open subset of `EuclideanSpace ℂ (Fin 2)` for every `C : ℝ`. -/
theorem isOpen_exampleCoreLineDomain (C : ℝ) : IsOpen (exampleCoreLineDomain C) := by
  simpa [exampleCoreLineDomain_def] using
    isOpen_sublevel_of_upperSemicontinuousOn isOpen_univ
      isPlurisubharmonicOn_log_snd_add_norm_sq.upperSemicontinuousOn (C : EReal)

/-- `exampleCoreLineDomain C` is connected (in fact star-shaped about `0`) for every `C : ℝ`. -/
theorem isConnected_exampleCoreLineDomain (C : ℝ) : IsConnected (exampleCoreLineDomain C) := by
  have h0 : (0 : EuclideanSpace ℂ (Fin 2)) ∈ exampleCoreLineDomain C :=
    complexLineFst_subset_exampleCoreLineDomain C (by simp)
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℂ (Fin 2)) (exampleCoreLineDomain C) := by
    intro p hp a b ha hb hab
    have hb_le : b ≤ 1 := by linarith
    rw [smul_zero, zero_add, mem_exampleCoreLineDomain_iff]
    rw [mem_exampleCoreLineDomain_iff] at hp
    have hnorm1 : ‖(b • p) 1‖ ≤ ‖p 1‖ := by
      change ‖b • p 1‖ ≤ ‖p 1‖
      rw [norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) hb_le
    have hsq_le : ‖(b • p) 0‖ ^ 2 + ‖(b • p) 1‖ ^ 2 ≤ ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 := by
      rw [← euclidean_fin2_norm_sq, ← euclidean_fin2_norm_sq, norm_smul,
        Real.norm_of_nonneg hb, mul_pow]
      have hb_sq : b ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hb_sq
    have hlog_le : ENNReal.log (ENNReal.ofReal ‖(b • p) 1‖) ≤
        ENNReal.log (ENNReal.ofReal ‖p 1‖) :=
      ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hnorm1)
    exact (add_le_add hlog_le (EReal.coe_le_coe_iff.2 hsq_le)).trans_lt hp
  exact (hstar.isPathConnected h0).isConnected

/-- `exampleCoreLineDomain C` is pseudoconvex for every `C : ℝ`. -/
theorem isPseudoconvex_exampleCoreLineDomain (C : ℝ) :
    IsPseudoconvex (exampleCoreLineDomain C) :=
  isPseudoconvex_sublevel_of_isPlurisubharmonicOn isPlurisubharmonicOn_log_snd_add_norm_sq C

private lemma mem_exampleCoreLineDomain_iff_real_of_snd_ne_zero {C : ℝ}
    {q : EuclideanSpace ℂ (Fin 2)} (hq1 : q 1 ≠ 0) :
    q ∈ exampleCoreLineDomain C ↔ Real.log ‖q 1‖ + ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 - C < 0 := by
  rw [mem_exampleCoreLineDomain_iff, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hq1),
    ← EReal.coe_add, EReal.coe_lt_coe_iff]
  constructor <;> intro h <;> linarith

private lemma defining_real_eventuallyEq_re_holo_add_norm_sq (C : ℝ)
    {p : EuclideanSpace ℂ (Fin 2)} (hp1 : p 1 ≠ 0) :
    (fun q : EuclideanSpace ℂ (Fin 2) ↦ Real.log ‖q 1‖ + ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 - C) =ᶠ[𝓝 p]
      (fun q : EuclideanSpace ℂ (Fin 2) ↦
        (Complex.log (q 1 / p 1) + ((Real.log ‖p 1‖ - C : ℝ) : ℂ)).re + ‖q‖ ^ 2) := by
  have hev : ∀ᶠ q : EuclideanSpace ℂ (Fin 2) in 𝓝 p, q 1 ≠ 0 :=
    (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).continuous.continuousAt.eventually_ne hp1
  filter_upwards [hev] with q hq1
  rw [add_re, ofReal_re, Complex.log_re, norm_div,
    Real.log_div (norm_pos_iff.2 hq1).ne' (norm_pos_iff.2 hp1).ne', euclidean_fin2_norm_sq]
  ring

private lemma contDiffAt_holo_log_div (C : ℝ) {p : EuclideanSpace ℂ (Fin 2)} (hp1 : p 1 ≠ 0)
    {n : WithTop ℕ∞} :
    ContDiffAt ℂ n
      (fun q : EuclideanSpace ℂ (Fin 2) ↦
        Complex.log (q 1 / p 1) + ((Real.log ‖p 1‖ - C : ℝ) : ℂ)) p := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
    (p 1)⁻¹ • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)
  have hL_eq : ∀ q : EuclideanSpace ℂ (Fin 2), q 1 / p 1 = L q := fun q ↦ by
    simp [L, div_eq_inv_mul]
  have hLp : L p = 1 := by simp [L, inv_mul_cancel₀ hp1]
  have hlog : ContDiffAt ℂ n Complex.log (L p) := by
    rw [hLp]; exact Complex.contDiffAt_log Complex.one_mem_slitPlane
  simp_rw [hL_eq]
  exact (hlog.comp p L.contDiff.contDiffAt).add contDiffAt_const

private lemma fderiv_defining_real_ne_zero (C : ℝ) {p : EuclideanSpace ℂ (Fin 2)} (hp1 : p 1 ≠ 0)
    (hr_diff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℂ (Fin 2) ↦ Real.log ‖q 1‖ + ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 - C) p) :
    fderiv ℝ
      (fun q : EuclideanSpace ℂ (Fin 2) ↦ Real.log ‖q 1‖ + ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 - C) p ≠ 0 := by
  let r : EuclideanSpace ℂ (Fin 2) → ℝ :=
    fun q ↦ Real.log ‖q 1‖ + ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 - C
  let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (p 1)
  let γ : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ p + (t - 1) • v
  have hγ1 : γ 1 = p := by simp [γ]
  have hγ_deriv : HasDerivAt γ v 1 := by
    simpa [γ] using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const v).const_add p
  have hcomp : HasDerivAt (fun t ↦ r (γ t)) (fderiv ℝ r p v) 1 := by
    have hfr : HasFDerivAt r (fderiv ℝ r p) (γ 1) := hγ1.symm ▸ hr_diff.hasFDerivAt
    exact hfr.comp_hasDerivAt (1 : ℝ) hγ_deriv
  have hev : (fun t ↦ r (γ t)) =ᶠ[𝓝 (1 : ℝ)]
      fun t ↦ Real.log t + Real.log ‖p 1‖ + ‖p 0‖ ^ 2 + t ^ 2 * ‖p 1‖ ^ 2 - C := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    have hγ0 : (γ t) 0 = p 0 := by simp [γ, v]
    have hγ1_t : (γ t) 1 = t • p 1 := by
      simp [γ, v, sub_smul]
    dsimp only [r]
    rw [hγ0, hγ1_t, norm_smul, Real.norm_of_nonneg ht.le,
      Real.log_mul ht.ne' (norm_pos_iff.2 hp1).ne', mul_pow]
  have hmodel : HasDerivAt
      (fun t ↦ Real.log t + Real.log ‖p 1‖ + ‖p 0‖ ^ 2 + t ^ 2 * ‖p 1‖ ^ 2 - C)
      (1 + 2 * ‖p 1‖ ^ 2) 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log t) (1 : ℝ) 1 := by
      simpa using Real.hasDerivAt_log one_ne_zero
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ‖p 1‖ ^ 2) (2 * ‖p 1‖ ^ 2) 1 := by
      simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖p 1‖ ^ 2))
    simpa using ((((h1.add_const (Real.log ‖p 1‖)).add_const (‖p 0‖ ^ 2)).add h2).sub_const C)
  have hval : fderiv ℝ r p v = 1 + 2 * ‖p 1‖ ^ 2 :=
    (hcomp.congr_of_eventuallyEq hev.symm).unique hmodel
  intro hzero
  have h0 : (0 : ℝ) = 1 + 2 * ‖p 1‖ ^ 2 := by
    rw [← hval, hzero]; rfl
  nlinarith [sq_nonneg ‖p 1‖]

/-- **Smooth strictly pseudoconvex boundary of `exampleCoreLineDomain C`.** For every `C : ℝ` and
every frontier point `p ∈ frontier (exampleCoreLineDomain C)`, we have `p 1 ≠ 0`, and the real
defining function `r q = Real.log ‖q 1‖ + ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 - C` is `C^∞` at `p`, vanishes at
`p`, defines `exampleCoreLineDomain C` locally as `{r < 0}`, has nonvanishing real differential at
`p`, and is strictly plurisubharmonic at `p` (positive definite Levi form). -/
theorem exampleCoreLineDomain_smooth_strictlyPseudoconvex_boundary (C : ℝ) :
    ∀ p ∈ frontier (exampleCoreLineDomain C),
      p 1 ≠ 0 ∧
      let r : EuclideanSpace ℂ (Fin 2) → ℝ :=
        fun q ↦ Real.log ‖q 1‖ + ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 - C
      ContDiffAt ℝ ∞ r p ∧
      r p = 0 ∧
      (∀ᶠ q in 𝓝 p, q ∈ exampleCoreLineDomain C ↔ r q < 0) ∧
      fderiv ℝ r p ≠ 0 ∧
      TauCeti.IsStrictlyPlurisubharmonicAt r p := by
  intro p hp
  rw [(isOpen_exampleCoreLineDomain C).frontier_eq] at hp
  obtain ⟨hp_cl, hp_not⟩ := hp
  have hp1 : p 1 ≠ 0 := fun h0 ↦ hp_not (complexLineFst_subset_exampleCoreLineDomain C h0)
  let r : EuclideanSpace ℂ (Fin 2) → ℝ :=
    fun q ↦ Real.log ‖q 1‖ + ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 - C
  let g : EuclideanSpace ℂ (Fin 2) → ℂ :=
    fun q ↦ Complex.log (q 1 / p 1) + ((Real.log ‖p 1‖ - C : ℝ) : ℂ)
  have heq_r : r =ᶠ[𝓝 p] fun q ↦ (g q).re + ‖q‖ ^ 2 :=
    defining_real_eventuallyEq_re_holo_add_norm_sq C hp1
  have hg_smooth : ContDiffAt ℂ ∞ g p := contDiffAt_holo_log_div C hp1
  have hre_smooth : ContDiffAt ℝ ∞ (fun q ↦ (g q).re) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p (hg_smooth.restrict_scalars ℝ)
  have hr_smooth : ContDiffAt ℝ ∞ r p :=
    (hre_smooth.add (contDiff_norm_sq ℂ).contDiffAt).congr_of_eventuallyEq heq_r
  have hloc : ∀ᶠ q in 𝓝 p, q ∈ exampleCoreLineDomain C ↔ r q < 0 := by
    have hev : ∀ᶠ q : EuclideanSpace ℂ (Fin 2) in 𝓝 p, q 1 ≠ 0 :=
      (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).continuous.continuousAt.eventually_ne hp1
    filter_upwards [hev] with q hq1
    exact mem_exampleCoreLineDomain_iff_real_of_snd_ne_zero hq1
  have hrp : r p = 0 := by
    have hge : 0 ≤ r p := not_lt.1 fun hlt ↦
      hp_not ((mem_exampleCoreLineDomain_iff_real_of_snd_ne_zero hp1).2 hlt)
    have hle : r p ≤ 0 := by
      by_contra! hpos
      have hnot_ev : ∀ᶠ q in 𝓝 p, q ∉ exampleCoreLineDomain C := by
        filter_upwards [hr_smooth.continuousAt.eventually (Ioi_mem_nhds hpos), hloc] with q hq hiff
        exact fun hqΩ ↦ hq.not_gt (hiff.1 hqΩ)
      exact (mem_closure_iff_frequently.1 hp_cl) (hnot_ev.mono fun _ h ↦ h)
    exact le_antisymm hle hge
  have hstrict : TauCeti.IsStrictlyPlurisubharmonicAt r p := by
    refine TauCeti.isStrictlyPlurisubharmonicAt_iff.2 fun v hv ↦ ?_
    have heq_add : r =ᶠ[𝓝 p] ((fun q ↦ (g q).re) + fun q : EuclideanSpace ℂ (Fin 2) ↦ ‖q‖ ^ 2) :=
      heq_r
    rw [TauCeti.leviForm_congr_of_eventuallyEq heq_add,
      TauCeti.leviForm_add (hre_smooth.of_le (by simp)) (contDiff_norm_sq ℂ).contDiffAt,
      TauCeti.leviForm_re_eq_zero (hg_smooth.of_le (by simp)), zero_add, TauCeti.leviForm_norm_sq]
    simpa [← ofReal_pow] using sq_pos_of_pos (norm_pos_iff.2 hv)
  exact ⟨hp1, hr_smooth, hrp, hloc,
    fderiv_defining_real_ne_zero C hp1 (hr_smooth.differentiableAt (by simp)), hstrict⟩

end DomainAndBoundary

/-! ### Core separation: `pshCore = ∅` vs `complexLineFst ⊆ pshCoreLocBounded` -/

section CoreSeparation

/-- The defining function `exampleCoreLineDefining C` is strictly plurisubharmonic on
`exampleCoreLineDomain C` for every `C : ℝ`. -/
theorem isStrictlyPlurisubharmonicOn_exampleCoreLineDefining (C : ℝ) :
    IsStrictlyPlurisubharmonicOn (exampleCoreLineDefining C) (exampleCoreLineDomain C) := by
  have hΩ_open : IsOpen (exampleCoreLineDomain C) := isOpen_exampleCoreLineDomain C
  have hΩ_ne : (exampleCoreLineDomain C).Nonempty := (isConnected_exampleCoreLineDomain C).nonempty
  obtain ⟨p, hpΩ, hp1⟩ := exists_mem_exampleCoreLineDomain_snd_ne_zero C
  have hlog_psh : IsPlurisubharmonicOn
      (fun q : EuclideanSpace ℂ (Fin 2) ↦ ENNReal.log (ENNReal.ofReal ‖q 1‖))
      (exampleCoreLineDomain C) :=
    isPlurisubharmonicOn_log_snd.mono (subset_univ _)
  have hlog_ne : ∃ q ∈ exampleCoreLineDomain C, ENNReal.log (ENNReal.ofReal ‖q 1‖) ≠ ⊥ :=
    ⟨p, hpΩ, by rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hp1)]; exact EReal.coe_ne_bot _⟩
  have hsq_strict : IsStrictlyPlurisubharmonicOn
      (fun q : EuclideanSpace ℂ (Fin 2) ↦ ((‖q‖ ^ 2 - C : ℝ) : EReal))
      (exampleCoreLineDomain C) :=
    ((isStrictlyPlurisubharmonicOn_norm_sq hΩ_open hΩ_ne).add_const (-C)).congr fun q _ ↦ by
      dsimp only
      rw [← EReal.coe_add, ← sub_eq_add_neg]
  exact hsq_strict.add_coe_right hlog_psh hlog_ne

/-- The general core `pshCore (exampleCoreLineDomain C)` is empty for every `C : ℝ`. -/
theorem pshCore_exampleCoreLineDomain (C : ℝ) :
    pshCore (exampleCoreLineDomain C) = ∅ := by
  have hstrict := isStrictlyPlurisubharmonicOn_exampleCoreLineDefining C
  have hdisj : Disjoint (exampleCoreLineDomain C) (pshCore (exampleCoreLineDomain C)) :=
    disjoint_pshCoreWith_of_exists_strictlyPsh (isOpen_exampleCoreLineDomain C)
      (isConnected_exampleCoreLineDomain C).isPreconnected Subset.rfl
      hstrict.isPlurisubharmonicOn trivial
      ⟨0, fun q hq ↦ (exampleCoreLineDefining_lt_zero_iff.2 hq).le⟩ hstrict
  exact eq_empty_iff_forall_notMem.2 fun p hp ↦
    disjoint_left.1 hdisj (pshCoreWith_subset _ _ hp) hp

/-- The entire complex line `complexLineFst = ℂ × {0}` lies in the locally bounded core
`pshCoreLocBounded (exampleCoreLineDomain C)` for every `C : ℝ`. -/
theorem complexLineFst_subset_pshCoreLocBounded_exampleCoreLineDomain (C : ℝ) :
    complexLineFst ⊆ pshCoreLocBounded (exampleCoreLineDomain C) := by
  intro p hp
  have hpΩ : p ∈ exampleCoreLineDomain C := complexLineFst_subset_exampleCoreLineDomain C hp
  refine ⟨hpΩ, fun φ hφ_psh hφ_lb ⟨M, hM⟩ ↦ ?_⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 : e₀ 0 = 0 := by rw [h]; rfl
    simp [e₀] at h0
  let L : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) := (ContinuousLinearMap.id ℂ ℂ).smulRight e₀
  have hL_mem : ∀ ζ : ℂ, L ζ + p ∈ exampleCoreLineDomain C := fun ζ ↦
    complexLineFst_subset_exampleCoreLineDomain C (by
      rw [mem_complexLineFst_iff] at hp ⊢
      change (ζ • e₀ + p) 1 = 0
      simp [e₀, hp])
  have hψ_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ φ (L ζ + p)) univ := by
    have hpull := hφ_psh.comp_continuousLinearMap_add_const L p
    rwa [show {ζ : ℂ | L ζ + p ∈ exampleCoreLineDomain C} = univ from
      eq_univ_iff_forall.2 hL_mem] at hpull
  have hconst_all : ∀ ζ : ℂ, φ (L ζ + p) = φ p := fun ζ ↦ by
    simpa [L] using hψ_psh.eq_const_of_bddAbove_complex (M := M) (fun w ↦ hM _ (hL_mem w)) ζ 0
  let c : ℝ := (φ p).toReal
  have hc : (c : EReal) = φ p := EReal.coe_toReal (hφ_lb.ne_top hpΩ) (hφ_lb.ne_bot hpΩ)
  refine not_isStrictlyPlurisubharmonicNear_of_constOn_complexDisc he₀_ne zero_lt_one (c := c)
    fun ζ _ ↦ ?_
  rw [hc, add_comm]
  exact hconst_all ζ

/-- Strict inclusion
`pshCore (exampleCoreLineDomain C) ⊂ pshCoreLocBounded (exampleCoreLineDomain C)`
for every `C : ℝ`. -/
theorem pshCore_ssubset_pshCoreLocBounded_exampleCoreLineDomain (C : ℝ) :
    pshCore (exampleCoreLineDomain C) ⊂ pshCoreLocBounded (exampleCoreLineDomain C) := by
  rw [pshCore_exampleCoreLineDomain]
  exact Set.empty_ssubset.2
    ⟨0, complexLineFst_subset_pshCoreLocBounded_exampleCoreLineDomain C (by simp)⟩

/-- Separation `pshCore (exampleCoreLineDomain C) ≠ pshCoreLocBounded (exampleCoreLineDomain C)`
for every `C : ℝ`. -/
theorem pshCore_ne_pshCoreLocBounded_exampleCoreLineDomain (C : ℝ) :
    pshCore (exampleCoreLineDomain C) ≠ pshCoreLocBounded (exampleCoreLineDomain C) :=
  (pshCore_ssubset_pshCoreLocBounded_exampleCoreLineDomain C).ne

end CoreSeparation

end Papers.arxiv_2104_14448
