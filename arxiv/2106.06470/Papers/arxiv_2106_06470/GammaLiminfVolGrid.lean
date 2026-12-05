module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.Defs

import PaperLib.Analysis.BoundedVariation.OneDimDecomposition
import PaperLib.Analysis.Sobolev.IntervalFlatNorm
import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Papers.arxiv_2106_06470.Compactness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Weak-`L²` Lower Semicontinuity and Grid Modification Helpers (`arXiv:2106.06470v2`)

Helper infrastructure for Proposition `VPEP` (`main.tex:996–1143`): weak-`L²` lower semicontinuity
of the elastic energy along sequences satisfying `u_k → u` in `L^q` and `γ_k → γ` in the flat
norm, `L¹ + L^∞ → L^q` convergence, and the piecewise-AC grid modification `ṽ` on `(a, b)`
whose jump count is bounded by `2 #(G \ G')`. Verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».tendsto_lq_of_tendsto_l1_memLinftyLe`: `L¹` convergence with uniform
  `‖·‖_{L^∞} ≤ K` implies `L^q` convergence for all `1 ≤ q < ∞`.
- `Papers.«arxiv-2106.06470».l2_deriv_sub_le_liminf`: weak-`L²` lower semicontinuity of
  `∫_a^b (u' - g)²`.
- `Papers.«arxiv-2106.06470».exists_gridMod_step`: construction of the piecewise-AC grid
  modification `v` agreeing with `uRep` on good cells `U` and controlling `‖D^s v + 1_U g ℒ¹‖`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec: estimate from below 1d`, Subsection
  `subsec: estimate from below volume part 1d`, Proposition `VPEP` Step 1 (`main.tex:1027–1105`).

## Formalization notes

None.
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology Distributions

namespace Papers.arxiv_2106_06470

/-! ### 1. `L^q` convergence from `L¹ + L^∞` and weak-`L²` lower semicontinuity of `∫ |u' - g|²` -/

private lemma eLpNorm_rpow_le_of_bdd {a b K : ℝ} (_hK : 0 ≤ K) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (Ioo a b), |f x| ≤ 2 * K)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) :
    eLpNorm f q (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (2 * K) ^ ((q.toReal - 1) / q.toReal) *
        (eLpNorm f 1 (volume.restrict (Ioo a b))) ^ (1 / q.toReal) := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
  have hq1_r : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
  have h01 : 0 ≤ q.toReal - 1 := sub_nonneg.mpr hq1_r
  have hp : ENNReal.ofReal (2 * K) ^ (q.toReal - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg h01 ENNReal.ofReal_ne_top
  have hlint : ∫⁻ x in Ioo a b, ‖f x‖ₑ ^ q.toReal ≤
      ENNReal.ofReal (2 * K) ^ (q.toReal - 1) * ∫⁻ x in Ioo a b, ‖f x‖ₑ := by
    rw [← lintegral_const_mul' _ _ hp]
    refine lintegral_mono_ae (hf_bdd.mono fun x hx ↦ ?_)
    have hfx : ‖f x‖ₑ ≤ ENNReal.ofReal (2 * K) := by
      simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hx
    by_cases hx0 : ‖f x‖ₑ = 0
    · rw [hx0, ENNReal.zero_rpow_of_pos hq0, mul_zero]
    · calc ‖f x‖ₑ ^ q.toReal
          = ‖f x‖ₑ ^ (q.toReal - 1 + 1) := by congr 1; ring
        _ = ‖f x‖ₑ ^ (q.toReal - 1) * ‖f x‖ₑ := by
            rw [ENNReal.rpow_add _ _ hx0 eNorm_ne_top, ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal (2 * K) ^ (q.toReal - 1) * ‖f x‖ₑ :=
            mul_le_mul' (ENNReal.rpow_le_rpow hfx h01) le_rfl
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hq1).ne' hq_top hf_meas,
    eLpNorm_one_eq_lintegral_eNorm hf_meas]
  refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    div_eq_mul_inv (q.toReal - 1) q.toReal, one_div]

/-- Strong `L¹` convergence combined with uniform `‖·‖_{L^∞} ≤ K` bounds yields `L^q` convergence
for every `1 ≤ q < ∞`. -/
theorem tendsto_lq_of_tendsto_l1_memLinftyLe {a b K : ℝ} {uSeq : ℕ → L1Ioo a b}
    {u : L1Ioo a b} (hK_u : MemLinftyLe a b K u) (hK_seq : ∀ k, MemLinftyLe a b K (uSeq k))
    (hu_l1 : Tendsto uSeq atTop (𝓝 u)) :
    ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
      Tendsto (fun k ↦ eLpNorm (fun x ↦ (uSeq k : ℝ → ℝ) x - (u : ℝ → ℝ) x) q
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
  intro q hq1 hq_top
  by_cases hIoo : volume (Ioo a b) = 0
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hbot : volume.restrict (Ioo a b) = 0 := Measure.restrict_eq_zero.mpr hIoo
    simp [hbot]
  have _ : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr (by
    simpa [Measure.restrict_eq_zero] using hIoo)
  obtain ⟨x₀, hx₀⟩ := ((memLinftyLe_iff (u : ℝ → ℝ)).mp hK_u).exists
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans hx₀
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
  have h1_tend : Tendsto (fun k ↦ eLpNorm (fun x ↦ (uSeq k : ℝ → ℝ) x - (u : ℝ → ℝ) x) 1
      (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hu_l1
    exact hu_l1
  have hpow : Tendsto (fun k ↦ ENNReal.ofReal (2 * K) ^ ((q.toReal - 1) / q.toReal) *
      (eLpNorm (fun x ↦ (uSeq k : ℝ → ℝ) x - (u : ℝ → ℝ) x) 1
        (volume.restrict (Ioo a b))) ^ (1 / q.toReal)) atTop (𝓝 0) := by
    have hr := ((ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0).comp h1_tend
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)] at hr
    have hnt : ENNReal.ofReal (2 * K) ^ ((q.toReal - 1) / q.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (div_nonneg (sub_nonneg.mpr
        (by simpa using ENNReal.toReal_mono hq_top hq1)) hq0.le) ENNReal.ofReal_ne_top
    simpa using ENNReal.Tendsto.const_mul hr (Or.inr hnt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ zero_le) fun k ↦ ?_
  refine eLpNorm_rpow_le_of_bdd hK_nn
    ((Lp.aestronglyMeasurable (uSeq k)).sub (Lp.aestronglyMeasurable u)) ?_ hq1 hq_top
  filter_upwards [(memLinftyLe_iff (uSeq k : ℝ → ℝ)).mp (hK_seq k),
    (memLinftyLe_iff (u : ℝ → ℝ)).mp hK_u] with x hx1 hx2
  exact (abs_sub _ _).trans (by linarith)

/-- Weak-`L²` lower semicontinuity of `∫_a^b (u' - g)²` along `W^{1,1}` approximations
`uSeq_k → u` in `L^q` (`1 ≤ q < ∞`) and `γSeq_k = gSeq_k ℒ¹ → γ = D^s u + g ℒ¹` in flat norm. -/
theorem l2_deriv_sub_le_liminf {a b : ℝ} (hab : a < b) {u : L1Ioo a b}
    {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ} (hu : MemBV volume (iooOpens a b) u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {uSeq : ℕ → L1Ioo a b} {γSeq : ℕ → SignedMeasure (Ioo a b)} {gSeq : ℕ → ℝ → ℝ}
    (hw_seq : ∀ k, MemW11Ioo a b (uSeq k))
    (_hg_seq : ∀ k, IntegrableOn (gSeq k) (Ioo a b) volume)
    (hγ_seq : ∀ k, γSeq k = lebesgueDensityMeasure a b (gSeq k))
    (hl2_seq : ∀ k, MemLp (fun x ↦ bvACDeriv a b (uSeq k) x - gSeq k x) 2
      (volume.restrict (Ioo a b)))
    (hu_lq : ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
      Tendsto (fun k ↦ eLpNorm (fun x ↦ (uSeq k : ℝ → ℝ) x - (u : ℝ → ℝ) x) q
        (volume.restrict (Ioo a b))) atTop (𝓝 0))
    (hγ_flat : Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γSeq k)) atTop
      (𝓝 (FlatMeasureIoo.ofSignedMeasure γ))) :
    ENNReal.ofReal (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) ≤
      liminf (fun k ↦ ENNReal.ofReal
        (∫ x in Ioo a b, (bvACDeriv a b (uSeq k) x - gSeq k x) ^ 2)) atTop := by
  let E : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (∫ x in Ioo a b, (bvACDeriv a b (uSeq k) x - gSeq k x) ^ 2)
  let L : ℝ≥0∞ := liminf E atTop
  change _ ≤ L
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  obtain ⟨idx, hidx_lim, hidx_top⟩ := exists_seq_tendsto_liminf (u := E) (f := atTop)
  obtain ⟨ψ, hψ_mono, hφ_mono⟩ := strictMono_subseq_of_tendsto_atTop hidx_top
  let φ : ℕ → ℕ := idx ∘ ψ
  have hφ_lim : Tendsto (E ∘ φ) atTop (𝓝 L) := hidx_lim.comp hψ_mono.tendsto_atTop
  have hφ_atTop : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  let C₀ : ℝ := L.toReal + 1
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_order.mp hφ_lim).2 (ENNReal.ofReal C₀)
    (ENNReal.ofReal_toReal hL ▸
      (ENNReal.ofReal_lt_ofReal_iff hC₀_pos).mpr (by dsimp [C₀]; linarith)))
  let τ : ℕ → ℕ := fun k ↦ φ (k + k₀)
  have hτ_atTop : Tendsto τ atTop atTop := hφ_atTop.comp (tendsto_add_atTop_nat k₀)
  let ξLp : ℕ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun k ↦
    (hl2_seq (τ k)).toLp (fun x ↦ bvACDeriv a b (uSeq (τ k)) x - gSeq (τ k) x)
  have hξ_norm (k : ℕ) : ‖ξLp k‖ ≤ Real.sqrt C₀ :=
    (Real.le_sqrt (norm_nonneg _) hC₀_pos.le).mpr <| by
      dsimp only [ξLp]; rw [(hl2_seq (τ k)).norm_toLp_sq]
      have hk_lt := (ENNReal.ofReal_lt_ofReal_iff hC₀_pos).mp (hk₀ (k + k₀) (Nat.le_add_left k₀ k))
      simpa only [Real.norm_eq_abs, sq_abs] using hk_lt.le
  obtain ⟨ξ₀, -, χ, hχ, hξ_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (u := ξLp) hξ_norm
  let η : ℕ → ℕ := fun k ↦ τ (χ k)
  have hη_atTop : Tendsto η atTop atTop := hτ_atTop.comp hχ.tendsto_atTop
  let g_lim : ℝ → ℝ := fun x ↦ bvACDeriv a b u x - (ξ₀ : ℝ → ℝ) x
  let γ_lim : SignedMeasure (Ioo a b) := bvSingularPart a b u + lebesgueDensityMeasure a b g_lim
  have hg_lim_int : IntegrableOn g_lim (Ioo a b) volume :=
    (integrableOn_bvACDeriv a b u).sub ((Lp.memLp ξ₀).integrable one_le_two)
  have hγ_sub_repr (k : ℕ) :
      γSeq (η k) = bvDeriv a b (uSeq (η k)) - lebesgueDensityMeasure a b (ξLp (χ k)) := by
    rw [hγ_seq (η k)]
    nth_rw 1 [show gSeq (η k) = fun x ↦ bvACDeriv a b (uSeq (η k)) x -
        (bvACDeriv a b (uSeq (η k)) x - gSeq (η k) x) by ext x; ring]
    rw [lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b (uSeq (η k)))
        ((hl2_seq (η k)).integrable one_le_two)]
    have hcae : (fun x ↦ bvACDeriv a b (uSeq (η k)) x - gSeq (η k) x) =ᵐ[volume.restrict (Ioo a b)]
        (ξLp (χ k) : ℝ → ℝ) := (hl2_seq (τ (χ k))).coeFn_toLp.symm
    rw [lebesgueDensityMeasure_congr_ae hcae, bvDeriv_eq_add_singularPart (uSeq (η k)),
      (hw_seq (η k)).bvSingularPart_eq_zero, add_zero]
  have hγ_lim_repr : γ_lim = bvDeriv a b u - lebesgueDensityMeasure a b ξ₀ := by
    dsimp only [γ_lim, g_lim]
    rw [lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u)
      ((Lp.memLp ξ₀).integrable one_le_two), bvDeriv_eq_add_singularPart u]; abel
  have hflat2 := (tendsto_negSobolev_and_flat_of_bvDeriv_sub_weakL2 hab
    (fun k ↦ (hw_seq (η k)).memBV) hu (fun q hq1 hqt ↦ (hu_lq q hq1 hqt).comp hη_atTop)
    hξ_weak hγ_sub_repr hγ_lim_repr).2
  have hγ_eq : γ = γ_lim := congrArg FlatMeasureIoo.toSignedMeasure
    (tendsto_nhds_unique (hγ_flat.comp hη_atTop) hflat2)
  have hgg : g =ᵐ[volume.restrict (Ioo a b)] g_lim :=
    ae_eq_of_bvSingularPart_add_lebesgueDensityMeasure_eq hg hg_lim_int
      (hγ.symm.trans hγ_eq)
  have hξ₀_ae : (ξ₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ bvACDeriv a b u x - g x :=
    hgg.mono fun x hx ↦ by dsimp only [g_lim] at hx; dsimp only; linarith
  have hξ₀_sq : ∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2 = ‖ξ₀‖ ^ 2 := by
    have hl2_eq : hl2.toLp (fun x ↦ bvACDeriv a b u x - g x) = ξ₀ := by
      ext1; exact hl2.coeFn_toLp.trans hξ₀_ae.symm
    rw [← hl2_eq, hl2.norm_toLp_sq]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs])
  have hξk_sq (k : ℕ) :
      ∫ x in Ioo a b, (bvACDeriv a b (uSeq (η k)) x - gSeq (η k) x) ^ 2 = ‖ξLp (χ k)‖ ^ 2 := by
    dsimp only [ξLp, η]; rw [(hl2_seq (τ (χ k))).norm_toLp_sq]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs])
  have hlim_rpow :=
    TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (p := 2) (by norm_num) hξ_weak
  simp_rw [Real.rpow_two] at hlim_rpow
  have hη_lim : Tendsto (E ∘ η) atTop (𝓝 L) :=
    hφ_lim.comp ((tendsto_add_atTop_nat k₀).comp hχ.tendsto_atTop)
  have hreal_lim : Tendsto (fun k ↦ ‖ξLp (χ k)‖ ^ 2) atTop (𝓝 L.toReal) := by
    refine ((ENNReal.tendsto_toReal hL).comp hη_lim).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, E]
    rw [hξk_sq k, ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [hreal_lim.liminf_eq] at hlim_rpow
  rw [hξ₀_sq]
  exact (ENNReal.ofReal_le_ofReal hlim_rpow).trans_eq (ENNReal.ofReal_toReal hL)

/-! ### 2. Piecewise-AC grid modification `ṽ` and its `BV` and total-variation estimates -/

private noncomputable def stepSumPts (F : Finset ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ y ∈ F, if y ≤ x then c y else 0

private lemma boundedVariationOn_singleStep (y r : ℝ) :
    BoundedVariationOn (fun x : ℝ ↦ if y ≤ x then r else 0) univ := by
  let f : ℝ → ℝ := fun x ↦ if y ≤ x then r else 0
  let ind : ℝ → ℝ := (Ici y).indicator 1
  have hind_mono : Monotone ind := fun x₁ x₂ hle ↦ by
    by_cases h₁ : y ≤ x₁
    · simp [ind, h₁, h₁.trans hle]
    · by_cases h₂ : y ≤ x₂ <;> simp [ind, h₁, h₂]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := |r|)) (iSup_le fun ⟨n, p, hp, _⟩ ↦ ?_)
  have hterm (i : ℕ) : edist (f (p (i + 1))) (f (p i)) =
      ENNReal.ofReal (|r| * (ind (p (i + 1)) - ind (p i))) := by
    have hf_eq (z : ℝ) : f z = r * ind z := by by_cases hz : y ≤ z <;> simp [f, ind, hz]
    rw [edist_dist, Real.dist_eq, hf_eq, hf_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hind_mono (hp (Nat.le_succ i))))]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (abs_nonneg r) (sub_nonneg.mpr (hind_mono (hp (Nat.le_succ i)))),
    ← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ ind (p i)) n]
  have h0 : 0 ≤ ind (p 0) := by by_cases h : y ≤ p 0 <;> simp [ind, h]
  have h1 : ind (p n) ≤ 1 := by by_cases h : y ≤ p n <;> simp [ind, h]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg r])

private lemma boundedVariationOn_stepSumPts (F : Finset ℝ) (c : ℝ → ℝ) :
    BoundedVariationOn (stepSumPts F c) univ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [show stepSumPts ∅ c = fun _ ↦ 0 from funext fun _ ↦ by simp [stepSumPts]]
    exact ne_of_eq_of_ne (eVariationOn.constant_on (fun _ ⟨_, _, h₁⟩ _ ⟨_, _, h₂⟩ ↦
      h₁.symm.trans h₂)) ENNReal.zero_ne_top
  | insert y₀ s hy₀ ih =>
    rw [show stepSumPts (insert y₀ s) c =
        fun x ↦ (if y₀ ≤ x then c y₀ else 0) + stepSumPts s c x from
      funext fun x ↦ by simp [stepSumPts, Finset.sum_insert hy₀]]
    exact BoundedVariationOn.add (boundedVariationOn_singleStep y₀ (c y₀)) ih

private lemma integrable_deriv_mul_vol {a b : ℝ} (ψ : 𝓓(iooOpens a b, ℝ)) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b) volume) : Integrable (fun x ↦ deriv ψ x * w x) volume := by
  have hd_c : Continuous (deriv (ψ : ℝ → ℝ)) := (ψ.contDiff.of_le (by simp)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.deriv.exists_bound_of_continuous hd_c
  have hind : (fun x ↦ deriv ψ x * w x) = (Ioo a b).indicator (fun x ↦ deriv ψ x * w x) :=
    funext fun x ↦ if hx : x ∈ Ioo a b then by rw [indicator_of_mem hx]
      else by rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (ψ.tsupport_subset (tsupport_deriv_subset hm)), zero_mul]
  rw [hind, integrable_indicator_iff measurableSet_Ioo]
  refine Integrable.mono' (hw.norm.const_mul C)
    (hd_c.aestronglyMeasurable.restrict.mul hw.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (deriv ψ x), ← Real.norm_eq_abs (w x)]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private lemma isPurelyAtomic_and_ms_finset_sum_dirac_vol {a b : ℝ} (S : Finset (Ioo a b))
    (r : Ioo a b → ℝ) :
    IsPurelyAtomicSignedMeasure (∑ z ∈ S, r z • (Measure.dirac z).toSignedMeasure) ∧
      (∑ z ∈ S, r z • (Measure.dirac z).toSignedMeasure) ⟂ᵥ
        (lebesgueIoo a b).toENNRealVectorMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨isPurelyAtomicSignedMeasure_zero, VectorMeasure.MutuallySingular.zero_left⟩
  | insert z₀ s hz₀ ih =>
    rw [Finset.sum_insert hz₀]
    have hdir : IsPurelyAtomicSignedMeasure (Measure.dirac z₀).toSignedMeasure :=
      ⟨{z₀}, countable_singleton z₀, by
        rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]; simp⟩
    rcases hdir.smul (r z₀) with ⟨A, hAc, hA⟩
    have hms₀ : (r z₀ • (Measure.dirac z₀).toSignedMeasure) ⟂ᵥ
        (lebesgueIoo a b).toENNRealVectorMeasure := by
      rw [SignedMeasure.mutuallySingular_ennreal_iff,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
      exact ⟨Aᶜ, hAc.measurableSet.compl, hA, by
        rw [compl_compl]; exact hAc.measure_zero (lebesgueIoo a b)⟩
    exact ⟨(hdir.smul (r z₀)).add ih.1, hms₀.add_left ih.2⟩

private lemma signedIntegralIoo_attach_dirac_vol {a b : ℝ} (F : Finset ℝ)
    (hF : ∀ y ∈ F, y ∈ Ioo a b) (c : ℝ → ℝ) {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Ioo a b))
    {M : ℝ} (hM : ∀ x ∈ Ioo a b, |φ x| ≤ M) :
    signedIntegralIoo
      (∑ y ∈ F.attach, c y.1 • (Measure.dirac (⟨y.1, hF y.1 y.2⟩ : Ioo a b)).toSignedMeasure) φ =
      ∑ y ∈ F, c y * φ y := by
  classical
  have hsub : ∀ S : Finset (Ioo a b),
      signedIntegralIoo (∑ y ∈ S, c y.1 • (Measure.dirac y).toSignedMeasure) φ =
        ∑ y ∈ S, c y.1 * φ y.1 := fun S ↦
    Finset.induction_on S (by simp [signedIntegralIoo_zero_measure]) fun y₀ s hy₀ ih ↦ by
      rw [Finset.sum_insert hy₀, Finset.sum_insert hy₀,
        signedIntegralIoo_measure_add (integrable_of_continuousOn_bounded hφc hM)
          (integrable_of_continuousOn_bounded hφc hM),
        signedIntegralIoo_measure_smul (c y₀.1) (integrable_of_continuousOn_bounded hφc hM),
        signedIntegralIoo_dirac, ih]
  let emb : {y : ℝ // y ∈ F} ↪ Ioo a b :=
    ⟨fun y ↦ ⟨y.1, hF y.1 y.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : Ioo a b ↦ z.1) h)⟩
  have hmap : (∑ y ∈ F.attach,
        c y.1 • (Measure.dirac (⟨y.1, hF y.1 y.2⟩ : Ioo a b)).toSignedMeasure) =
      ∑ z ∈ F.attach.map emb, c z.1 • (Measure.dirac z).toSignedMeasure := by
    rw [Finset.sum_map]; rfl
  rw [hmap, hsub, Finset.sum_map]; exact Finset.sum_attach F (fun y ↦ c y * φ y)

private lemma ac_add_stepSumPts_bv_props {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_ac : AbsolutelyContinuousOnInterval φ a b) (F : Finset ℝ) (hF : ∀ y ∈ F, y ∈ Ioo a b)
    (c : ℝ → ℝ) :
    let v : ℝ → ℝ := fun x ↦ φ x + stepSumPts F c x
    MemBV volume (iooOpens a b) v ∧ IntegrableOn v (Ioo a b) volume ∧
      bvACDeriv a b v =ᵐ[volume.restrict (Ioo a b)] deriv φ ∧
      bvSingularPart a b v =
        ∑ y ∈ F.attach, c y.1 • (Measure.dirac (⟨y.1, hF y.1 y.2⟩ : Ioo a b)).toSignedMeasure := by
  classical
  intro v
  let φ_ext : ℝ → ℝ := IccExtend hab.le (fun x : Icc a b ↦ φ x.1)
  have hφ_ext_bv : BoundedVariationOn φ_ext univ :=
    BoundedVariationOn.IccExtend (by simpa [uIcc_of_le hab.le] using hφ_ac.boundedVariationOn)
      hab.le
  let vR : ℝ → ℝ := fun x ↦ φ_ext x + stepSumPts F c x
  have hvR_bv : BoundedVariationOn vR univ :=
    BoundedVariationOn.add hφ_ext_bv (boundedVariationOn_stepSumPts F c)
  have hvR_ae : vR =ᵐ[volume.restrict (Ioo a b)] v :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      dsimp [vR, v, φ_ext]; rw [IccExtend_of_mem hab.le _ (Ioo_subset_Icc_self hx)]
  have hvR_int : IntegrableOn vR (Ioo a b) volume :=
    ((hvR_bv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hv_int : IntegrableOn v (Ioo a b) volume := hvR_int.congr_fun_ae hvR_ae
  have hv_bv : MemBV volume (iooOpens a b) v :=
    (memBV_congr_ae hvR_ae).mp <| memBV_iff.mpr ⟨hvR_int, hvR_bv.totalVariationOn_lt_top _⟩
  obtain ⟨hφ_bv, hφ_dint, hφ_dsm⟩ := bvDeriv_of_absolutelyContinuousOnInterval hab hφ_ac
  let σ : SignedMeasure (Ioo a b) :=
    ∑ y ∈ F.attach, c y.1 • (Measure.dirac (⟨y.1, hF y.1 y.2⟩ : Ioo a b)).toSignedMeasure
  have hdsm_v : derivSignedMeasure a b v = σ + lebesgueDensityMeasure a b (deriv φ) := by
    refine signedMeasure_ext_of_testFunction_Ioo fun ψ ↦ ?_
    obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have hbd_ioo : ∀ x ∈ Ioo a b, |ψ x| ≤ Mψ := fun x _ ↦ hMψ x
    have hRHS : ∫ᵛ z : Ioo a b, ψ z.1 ∂[mul ℝ ℝ; σ + lebesgueDensityMeasure a b (deriv φ)] =
        (∑ y ∈ F, c y * ψ y) +
          ∫ᵛ z : Ioo a b, ψ z.1 ∂[mul ℝ ℝ; lebesgueDensityMeasure a b (deriv φ)] := by
      rw [← signedIntegralIoo_eq_integral_mul
          (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo),
        signedIntegralIoo_measure_add
          (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo)
          (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo),
        signedIntegralIoo_attach_dirac_vol F hF c ψ.continuous.continuousOn hbd_ioo,
        signedIntegralIoo_eq_integral_mul
          (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo)]
    have h₁ := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hv_bv ψ
    have hφ_ibp := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hφ_bv ψ
    rw [← bvDeriv_def, hφ_dsm] at hφ_ibp
    have hdψ_int : Integrable (deriv (ψ : ℝ → ℝ)) volume :=
      ((ψ.contDiff.of_le (by simp)).continuous_deriv le_rfl).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.deriv
    have hint_step_ioo : IntegrableOn (stepSumPts F c) (Ioo a b) volume := by
      rw [show stepSumPts F c = fun x ↦ v x - φ x from funext fun x ↦ by dsimp [v]; ring]
      exact hv_int.sub hφ_bv.integrableOn
    have hstep_int : ∫ x, deriv ψ x * stepSumPts F c x = -∑ y ∈ F, c y * ψ y := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (ψ.tsupport_subset (tsupport_deriv_subset hm)), zero_mul]]
      have hcongr : ∀ x ∈ Ioo a b, deriv ψ x * stepSumPts F c x =
          ∑ y ∈ F, (Ici y).indicator (fun t ↦ c y * deriv ψ t) x := fun x _ ↦ by
        simp only [stepSumPts, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hyx
        · rw [indicator_of_mem hyx]; ring
        · rw [indicator_of_notMem hyx, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        integral_finsetSum F fun y _ ↦
          ((hdψ_int.const_mul (c y)).indicator measurableSet_Ici).integrableOn]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy_ioo := hF y hy
      have hinter : Ioo a b ∩ Ici y = Ico y b := by
        ext z; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        exact ⟨fun ⟨⟨_, hzb⟩, hyz⟩ ↦ ⟨hyz, hzb⟩,
          fun ⟨hyz, hzb⟩ ↦ ⟨⟨hy_ioo.1.trans_le hyz, hzb⟩, hyz⟩⟩
      have hψ1 : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff.of_le (by simp)
      have hftc := intervalIntegral.integral_deriv_eq_sub' (a := y) (b := b) (ψ : ℝ → ℝ) rfl
        (fun x _ ↦ hψ1.differentiable one_ne_zero x) (hψ1.continuous_deriv le_rfl).continuousOn
      have hψb : ψ b = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ (ψ.tsupport_subset hm).2.ne rfl
      rw [setIntegral_indicator measurableSet_Ici, hinter, integral_const_mul,
        setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy_ioo.2.le,
        hftc, hψb, zero_sub, mul_neg]
    have hsplit : ∫ x, deriv ψ x * v x =
        (∫ x, deriv ψ x * φ x) + ∫ x, deriv ψ x * stepSumPts F c x := by
      simp_rw [show ∀ x, deriv ψ x * v x = deriv ψ x * φ x + deriv ψ x * stepSumPts F c x from
        fun x ↦ by dsimp [v]; ring]
      exact integral_add (integrable_deriv_mul_vol ψ hφ_bv.integrableOn)
        (integrable_deriv_mul_vol ψ hint_step_ioo)
    rw [hRHS]; linarith [h₁, hφ_ibp, hstep_int, hsplit]
  have hσ_ms : σ ⟂ᵥ (lebesgueIoo a b).toENNRealVectorMeasure := by
    let emb : {y : ℝ // y ∈ F} ↪ Ioo a b :=
      ⟨fun y ↦ ⟨y.1, hF y.1 y.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : Ioo a b ↦ z.1) h)⟩
    rw [show σ = ∑ z ∈ F.attach.map emb, c z.1 • (Measure.dirac z).toSignedMeasure by
      dsimp [σ]; rw [Finset.sum_map]; rfl]
    exact (isPurelyAtomic_and_ms_finset_sum_dirac_vol _ (fun z ↦ c z.1)).2
  have hsing_props := singular_add_lebesgueDensityMeasure_props hσ_ms hφ_dint
  have hsing : bvSingularPart a b v = σ := by rw [bvSingularPart_def, hdsm_v]; exact hsing_props.1
  have hac_ae : bvACDeriv a b v =ᵐ[volume.restrict (Ioo a b)] deriv φ := by
    have h := hsing_props.2.1; rwa [← hdsm_v, ← bvDeriv_def] at h
  exact ⟨hv_bv, hv_int, hac_ae, hsing⟩

private lemma radonNorm_finset_sum_dirac_le {a b : ℝ} (F : Finset ℝ)
    (hF : ∀ y ∈ F, y ∈ Ioo a b) (c : ℝ → ℝ) :
    (∑ y ∈ F.attach,
        c y.1 • (Measure.dirac (⟨y.1, hF y.1 y.2⟩ : Ioo a b)).toSignedMeasure).radonNorm ≤
      ∑ y ∈ F, |c y| := by
  classical
  have hsub : ∀ S : Finset (Ioo a b),
      (∑ y ∈ S, c y.1 • (Measure.dirac y).toSignedMeasure).radonNorm ≤ ∑ y ∈ S, |c y.1| := fun S ↦
    Finset.induction_on S (by simp) fun y₀ s hy₀ ih ↦ by
      rw [Finset.sum_insert hy₀, Finset.sum_insert hy₀]
      refine (SignedMeasure.radonNorm_add_le _ _).trans (add_le_add ?_ ih)
      rw [SignedMeasure.radonNorm_smul, SignedMeasure.radonNorm_def,
        SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
      simp
  let emb : {y : ℝ // y ∈ F} ↪ Ioo a b :=
    ⟨fun y ↦ ⟨y.1, hF y.1 y.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : Ioo a b ↦ z.1) h)⟩
  have hmap : (∑ y ∈ F.attach,
        c y.1 • (Measure.dirac (⟨y.1, hF y.1 y.2⟩ : Ioo a b)).toSignedMeasure) =
      ∑ z ∈ F.attach.map emb, c z.1 • (Measure.dirac z).toSignedMeasure := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  refine (hsub (F.attach.map emb)).trans_eq ?_
  rw [Finset.sum_map]; exact Finset.sum_attach F (fun y ↦ |c y|)

private lemma ac_add_fun {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ f x + g x) a b := hf.add hg

private lemma clamped_subinterval_ac_and_deriv {a b p q : ℝ} (hab : a < b) (hap : a ≤ p)
    (hpq : p < q) (hqb : q ≤ b) {u : ℝ → ℝ} (hu_ac : AbsolutelyContinuousOnInterval u a b) :
    let w : ℝ → ℝ := fun x ↦ u (min (max x p) q) - u p
    AbsolutelyContinuousOnInterval w a b ∧
      deriv w =ᵐ[volume.restrict (Ioo a b)] (Ioo p q).indicator (deriv u) := by
  intro w
  have h1 : AbsolutelyContinuousOnInterval w a p :=
    (TauCeti.absolutelyContinuousOnInterval_add_smul 0 (0 : ℝ) a p).congr fun x hx ↦ by
      rw [uIcc_of_le hap] at hx; dsimp only [w]
      rw [smul_zero, add_zero, max_eq_right hx.2, min_eq_left hpq.le, sub_self]
  have h2 : AbsolutelyContinuousOnInterval w p q := by
    have h_ab := ((absolutelyContinuousOnInterval_iff_and (c := p)
      (by rw [uIcc_of_le hab.le]; exact ⟨hap, hpq.le.trans hqb⟩)).mp hu_ac).2
    have h_mid := ((absolutelyContinuousOnInterval_iff_and (c := q)
      (by rw [uIcc_of_le (hpq.le.trans hqb)]; exact ⟨hpq.le, hqb⟩)).mp h_ab).1
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ u p) p q :=
      (TauCeti.absolutelyContinuousOnInterval_add_smul (u p) (0 : ℝ) p q).congr fun _ _ ↦ by
        simp only [smul_zero, add_zero]
    exact (h_mid.sub hc).congr fun x hx ↦ by
      rw [uIcc_of_le hpq.le] at hx; dsimp only [w]
      rw [Pi.sub_apply, max_eq_left hx.1, min_eq_left hx.2]
  have h3 : AbsolutelyContinuousOnInterval w q b :=
    (TauCeti.absolutelyContinuousOnInterval_add_smul (u q - u p) (0 : ℝ) q b).congr fun x hx ↦ by
      rw [uIcc_of_le hqb] at hx; dsimp only [w]
      rw [smul_zero, add_zero, max_eq_left (hpq.le.trans hx.1), min_eq_right hx.1]
  have hw_ac : AbsolutelyContinuousOnInterval w a b := (h1.trans h2).trans h3
  refine ⟨hw_ac, ?_⟩
  have hnull : ({p, q} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioo a b)) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.toFinite _).countable.measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hnull] with x _ hne
  rcases lt_trichotomy x p with hlt | rfl | hgt
  · have hev : w =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      dsimp only [w]; rw [max_eq_right hy.le, min_eq_left hpq.le, sub_self]
    rw [hev.deriv_eq, deriv_const]
    exact (indicator_of_notMem (by rintro ⟨h1', _⟩; exact hlt.not_ge h1'.le) _).symm
  · exact False.elim (hne (Or.inl rfl))
  · rcases lt_trichotomy x q with hlt2 | rfl | hgt2
    · have hev : w =ᶠ[𝓝 x] fun y ↦ u y - u p := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with y hy
        dsimp only [w]; rw [max_eq_left hy.1.le, min_eq_left hy.2.le]
      rw [hev.deriv_eq, indicator_of_mem (⟨hgt, hlt2⟩ : x ∈ Ioo p q)]
      exact deriv_sub_const (u p)
    · exact False.elim (hne (Or.inr rfl))
    · have hev : w =ᶠ[𝓝 x] fun _ ↦ u q - u p := by
        filter_upwards [Ioi_mem_nhds hgt2] with y hy
        dsimp only [w]; rw [max_eq_left (hpq.le.trans hy.le), min_eq_right hy.le]
      rw [hev.deriv_eq, deriv_const]
      exact (indicator_of_notMem (by rintro ⟨_, h2'⟩; exact hgt2.not_ge h2'.le) _).symm

private lemma clamped_finset_sum_ac_and_deriv {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_ac : AbsolutelyContinuousOnInterval u a b) (S : Finset ℤ) {z : ℤ → ℝ}
    (hz_sub : ∀ α ∈ S, a ≤ z α ∧ z α < z (α + 1) ∧ z (α + 1) ≤ b)
    (hz_disj : (S : Set ℤ).PairwiseDisjoint fun α ↦ Ioo (z α) (z (α + 1))) :
    AbsolutelyContinuousOnInterval
        (fun x ↦ ∑ α ∈ S, (u (min (max x (z α)) (z (α + 1))) - u (z α))) a b ∧
      deriv (fun x ↦ ∑ α ∈ S, (u (min (max x (z α)) (z (α + 1))) - u (z α))) =ᵐ[
          volume.restrict (Ioo a b)]
        (⋃ α ∈ S, Ioo (z α) (z (α + 1))).indicator (deriv u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨(TauCeti.absolutelyContinuousOnInterval_add_smul 0 (0 : ℝ) a b).congr
      fun _ _ ↦ by simp, ae_of_all _ fun _ ↦ by simp⟩
  | insert α₀ s hα₀ ih =>
    have hs_sub : ∀ α ∈ s, a ≤ z α ∧ z α < z (α + 1) ∧ z (α + 1) ≤ b :=
      fun α hα ↦ hz_sub α (Finset.mem_insert_of_mem hα)
    have hs_disj : (s : Set ℤ).PairwiseDisjoint (fun α ↦ Ioo (z α) (z (α + 1))) :=
      hz_disj.subset (Finset.coe_subset.mpr (Finset.subset_insert α₀ s))
    obtain ⟨hs_ac, hs_deriv⟩ := ih hs_sub hs_disj
    have hα₀_bds := hz_sub α₀ (Finset.mem_insert_self α₀ s)
    obtain ⟨h0_ac, h0_deriv⟩ :=
      clamped_subinterval_ac_and_deriv hab hα₀_bds.1 hα₀_bds.2.1 hα₀_bds.2.2 hu_ac
    let w₀ : ℝ → ℝ := fun x ↦ u (min (max x (z α₀)) (z (α₀ + 1))) - u (z α₀)
    let ws : ℝ → ℝ := fun x ↦ ∑ α ∈ s, (u (min (max x (z α)) (z (α + 1))) - u (z α))
    have hsum_ac : AbsolutelyContinuousOnInterval (fun x ↦ w₀ x + ws x) a b :=
      ac_add_fun h0_ac hs_ac
    have hadd_eq : (fun x ↦ ∑ α ∈ insert α₀ s,
        (u (min (max x (z α)) (z (α + 1))) - u (z α))) = fun x ↦ w₀ x + ws x :=
      funext fun x ↦ Finset.sum_insert hα₀
    rw [hadd_eq]
    refine ⟨hsum_ac, ?_⟩
    have hd0 : ∀ᵐ x ∂volume.restrict (Ioo a b), DifferentiableAt ℝ w₀ x :=
      (ae_restrict_iff' measurableSet_Ioo).mpr <|
        h0_ac.ae_differentiableAt.mono fun x hx hx_ioo ↦
          hx (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hx_ioo)
    have hds : ∀ᵐ x ∂volume.restrict (Ioo a b), DifferentiableAt ℝ ws x :=
      (ae_restrict_iff' measurableSet_Ioo).mpr <|
        hs_ac.ae_differentiableAt.mono fun x hx hx_ioo ↦
          hx (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hx_ioo)
    have hdisj_union : Disjoint (Ioo (z α₀) (z (α₀ + 1)))
        (⋃ α ∈ s, Ioo (z α) (z (α + 1))) :=
      Set.disjoint_iUnion₂_right.mpr fun α hα ↦
        hz_disj (Finset.mem_insert_self α₀ s) (Finset.mem_insert_of_mem hα)
          (fun heq ↦ hα₀ (heq ▸ hα))
    filter_upwards [hd0, hds, h0_deriv, hs_deriv] with x hx0 hxs hdv0 hdvs
    change deriv (w₀ + ws) x = _
    rw [deriv_add hx0 hxs, hdv0, hdvs, Finset.set_biUnion_insert,
      Set.indicator_union_of_disjoint hdisj_union]

private lemma sum_clamped_subintervals_ac_and_deriv {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_ac : AbsolutelyContinuousOnInterval u a b) (c₀ : ℝ) (S : Finset ℤ) {z : ℤ → ℝ}
    (hz_sub : ∀ α ∈ S, a ≤ z α ∧ z α < z (α + 1) ∧ z (α + 1) ≤ b)
    (hz_disj : (S : Set ℤ).PairwiseDisjoint fun α ↦ Ioo (z α) (z (α + 1))) :
    let φ : ℝ → ℝ := fun x ↦ c₀ + ∑ α ∈ S, (u (min (max x (z α)) (z (α + 1))) - u (z α))
    AbsolutelyContinuousOnInterval φ a b ∧
      deriv φ =ᵐ[volume.restrict (Ioo a b)]
        (⋃ α ∈ S, Ioo (z α) (z (α + 1))).indicator (deriv u) := by
  obtain ⟨hsum_ac, hsum_deriv⟩ := clamped_finset_sum_ac_and_deriv hab hu_ac S hz_sub hz_disj
  have hc₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c₀) a b :=
    (TauCeti.absolutelyContinuousOnInterval_add_smul c₀ (0 : ℝ) a b).congr fun _ _ ↦ by
      simp only [smul_zero, add_zero]
  refine ⟨ac_add_fun hc₀ hsum_ac, ?_⟩
  have hae_add : deriv (fun x ↦ c₀ + ∑ α ∈ S, (u (min (max x (z α)) (z (α + 1))) - u (z α))) =
      deriv (fun x ↦ ∑ α ∈ S, (u (min (max x (z α)) (z (α + 1))) - u (z α))) := by
    ext x; simp only [deriv_const_add]
  rw [hae_add]; exact hsum_deriv

private lemma abs_setAverage_Ioo_sub_le {p q C M : ℝ} (hpq : p < q) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo p q) volume) (hbd : ∀ x ∈ Ioo p q, |f x - C| ≤ M) :
    |(q - p)⁻¹ * (∫ t in Ioo p q, f t) - C| ≤ M := by
  have : IsFiniteMeasure (volume.restrict (Ioo p q)) := Real.isFiniteMeasure_restrict_Ioo p q
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hsub : (q - p)⁻¹ * (∫ t in Ioo p q, f t) - C =
      (q - p)⁻¹ * ∫ t in Ioo p q, (f t - C) := by
    rw [integral_sub hf (integrable_const C), setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le hpq.le]; field_simp
  have hle : |∫ t in Ioo p q, (f t - C)| ≤ (q - p) * M := by
    have hc_int : IntegrableOn (fun _ ↦ M) (Ioo p q) volume :=
      integrableOn_const (by simp [Real.volume_Ioo] : volume (Ioo p q) < ⊤).ne
    have hmono := setIntegral_mono_on (hf.sub (integrable_const C)).abs hc_int measurableSet_Ioo
      hbd
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hpq.le] at hmono
    exact abs_integral_le_integral_abs.trans hmono
  rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hpq).le)]
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (sub_pos.mpr hpq).le)).trans_eq
    (by field_simp)

private lemma sum_Ico_int_sub (f : ℤ → ℝ) {m k : ℤ} (hmk : m ≤ k) :
    ∑ α ∈ Finset.Ico m k, (f (α + 1) - f α) = f k - f m := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmk)
  rw [show k = m + (n : ℤ) by omega]
  clear hmk hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m + ((n + 1 : ℕ) : ℤ) = (m + (n : ℤ)) + 1 by push_cast; ring,
      show Finset.Ico m (m + (n : ℤ) + 1) =
        insert (m + (n : ℤ)) (Finset.Ico m (m + (n : ℤ))) by ext; simp,
      Finset.sum_insert (by simp), ih]; ring

private lemma sum_Icc_shift_add_one (f : ℤ → ℝ) (m k : ℤ) :
    ∑ α ∈ Finset.Icc (m + 1) k, f α = ∑ α ∈ Finset.Ico m k, f (α + 1) :=
  Finset.sum_bij (fun α _ ↦ α - 1)
    (fun _ hα ↦ Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Icc.mp hα).1],
      by linarith [(Finset.mem_Icc.mp hα).2]⟩)
    (fun _ _ _ _ h ↦ by linarith)
    (fun β hβ ↦ ⟨β + 1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Ico.mp hβ).1],
      by linarith [(Finset.mem_Ico.mp hβ).2]⟩, by ring⟩)
    (fun α _ ↦ by ring_nf)

/-- Construction of the piecewise-AC grid modification `v` agreeing with `uRep` on good grid cells
`U` and satisfying `‖D^s v + 1_U g ℒ¹‖ ≤ 2 M #(G \ G') + ∫_U |g|` (`main.tex:1027–1060`). -/
theorem exists_gridMod_step {a b ε x₀ K M : ℝ} (hab : a < b) (hε : 0 < ε)
    (h4ε : 4 * ε < b - a) (_hK_nn : 0 ≤ K) (hM_nn : 0 ≤ M) {uRep g : ℝ → ℝ}
    (hu_ac : AbsolutelyContinuousOnInterval uRep a b)
    (hu_K : ∀ x ∈ Icc a b, |uRep x| ≤ K) (hg_int : IntegrableOn g (Ioo a b) volume)
    (hosc : ∀ x₁ ∈ Ioo a b, ∀ x₂ ∈ Ioo a b, |x₁ - x₂| < 4 * ε → |uRep x₁ - uRep x₂| ≤ M) :
    let G := gridPts a b ε x₀
    let G' := smallGridPts a b ε x₀ g
    let U := ⋃ y ∈ G', Ioo (y - ε) (y + ε)
    ∃ v : ℝ → ℝ, MemBV volume (iooOpens a b) v ∧ (∀ x ∈ U, v x = uRep x) ∧
      (∀ x ∈ Ioo a b, |v x| ≤ K) ∧
      bvACDeriv a b v =ᵐ[volume.restrict (Ioo a b)] U.indicator (deriv uRep) ∧
      (bvSingularPart a b v + lebesgueDensityMeasure a b (U.indicator g)).radonNorm ≤
        M * (2 * ((G \ G').card : ℝ)) + ∫ t in U, |g t| := by
  classical
  intro G G' U
  let α_min : ℤ := ⌊(a + ε - x₀) / (2 * ε)⌋ + 1
  let α_max : ℤ := ⌈(b - ε - x₀) / (2 * ε)⌉ - 1
  let y : ℤ → ℝ := fun α ↦ x₀ + 2 * ε * (α : ℝ)
  let z : ℤ → ℝ := fun α ↦ x₀ + 2 * ε * (α : ℝ) - ε
  have h2ε : 0 < 2 * ε := by linarith
  have hy_mem (α : ℤ) : y α ∈ G ↔ α ∈ Finset.Icc α_min α_max := by
    rw [mem_gridPts_iff]
    have hidx : (α_min ≤ α ∧ α ≤ α_max) ↔ y α ∈ Ioo (a + ε) (b - ε) := by
      dsimp only [α_min, α_max, y]
      rw [Int.add_one_le_iff, Int.floor_lt, Int.le_sub_one_iff, Int.lt_ceil,
        div_lt_iff₀ h2ε, lt_div_iff₀ h2ε, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    exact ⟨fun ⟨_, hy, _⟩ ↦ Finset.mem_Icc.mpr (hidx.mpr hy),
      fun hα ↦ ⟨hε, hidx.mp (Finset.mem_Icc.mp hα), α, rfl⟩⟩
  have hα_minmax : α_min ≤ α_max := by
    have h1 : (a + ε - x₀) / (2 * ε) < (α_min : ℝ) := by
      dsimp [α_min]; push_cast; exact Int.lt_floor_add_one _
    have h2 : (α_min : ℝ) ≤ (a + ε - x₀) / (2 * ε) + 1 := by
      dsimp [α_min]; push_cast; linarith [Int.floor_le ((a + ε - x₀) / (2 * ε))]
    have hy1 : y α_min ∈ Ioo (a + ε) (b - ε) :=
      ⟨by dsimp [y]; linarith [(div_lt_iff₀ h2ε).mp h1],
       by dsimp [y]; linarith [(le_div_iff₀ h2ε).mp (by linarith : (α_min : ℝ) - 1 ≤ _)]⟩
    exact Finset.mem_Icc.mp ((hy_mem α_min).mp (mem_gridPts_iff.mpr ⟨hε, hy1, α_min, rfl⟩)) |>.2
  have hz_step (α : ℤ) : z (α + 1) = y α + ε ∧ z α = y α - ε ∧ z (α + 1) = z α + 2 * ε := by
    dsimp [y, z]; push_cast; constructor <;> [ring; constructor <;> [rfl; ring]]
  have hz_lt_iff {α₁ α₂ : ℤ} : z α₁ < z α₂ ↔ α₁ < α₂ := by
    dsimp [z]; rw [sub_lt_sub_iff_right, add_lt_add_iff_left, mul_lt_mul_iff_right₀ h2ε,
      Int.cast_lt]
  have hz_le_iff {α₁ α₂ : ℤ} : z α₁ ≤ z α₂ ↔ α₁ ≤ α₂ := by
    dsimp [z]; rw [sub_le_sub_iff_right, add_le_add_iff_left, mul_le_mul_iff_right₀ h2ε,
      Int.cast_le]
  have hz_inj : Injective z := fun α₁ α₂ h ↦
    le_antisymm (hz_le_iff.mp h.le) (hz_le_iff.mp h.symm.le)
  have hcell_sub (α : ℤ) (hα : α ∈ Finset.Icc α_min α_max) :
      Icc (z α) (z (α + 1)) ⊆ Ioo a b := by
    rw [(hz_step α).2.1, (hz_step α).1]
    exact Icc_subset_Ioo_of_mem_gridPts ((hy_mem α).mpr hα)
  have hz_ioo (α : ℤ) (hα : α ∈ Finset.Icc α_min α_max) :
      z α ∈ Ioo a b ∧ z (α + 1) ∈ Ioo a b :=
    ⟨hcell_sub α hα ⟨le_rfl, (hz_lt_iff.mpr (lt_add_one α)).le⟩,
     hcell_sub α hα ⟨(hz_lt_iff.mpr (lt_add_one α)).le, le_rfl⟩⟩
  have hu_int : IntegrableOn uRep (Ioo a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      hu_ac.continuousOn.intervalIntegrable).mono_set Ioo_subset_Ioc_self
  let m : ℤ → ℝ := fun α ↦ (2 * ε)⁻¹ * ∫ t in Ioo (z α) (z (α + 1)), uRep t
  let cLeft : ℤ → ℝ := fun α ↦ if y α ∈ G' then uRep (z α) else m α
  let cRight : ℤ → ℝ := fun α ↦ if y α ∈ G' then uRep (z (α + 1)) else m α
  let jump : ℤ → ℝ := fun α ↦ cLeft α - cRight (α - 1)
  have hm_bd (α : ℤ) (hα : α ∈ Finset.Icc α_min α_max) : |m α| ≤ K := by
    have hlen : z (α + 1) - z α = 2 * ε := by linarith [(hz_step α).2.2]
    have hm' := abs_setAverage_Ioo_sub_le (C := 0) (M := K) (hz_lt_iff.mpr (lt_add_one α))
      (hu_int.mono_set (Ioo_subset_Icc_self.trans (hcell_sub α hα)))
      (fun t ht ↦ by
        rw [sub_zero]; exact hu_K t (Ioo_subset_Icc_self (hcell_sub α hα (Ioo_subset_Icc_self ht))))
    rwa [hlen, sub_zero] at hm'
  have hcL_bd (α : ℤ) (hα : α ∈ Finset.Icc α_min α_max) : |cLeft α| ≤ K := by
    dsimp only [cLeft]; split_ifs
    · exact hu_K _ (Ioo_subset_Icc_self (hz_ioo α hα).1)
    · exact hm_bd α hα
  have hcR_bd (α : ℤ) (hα : α ∈ Finset.Icc α_min α_max) : |cRight α| ≤ K := by
    dsimp only [cRight]; split_ifs
    · exact hu_K _ (Ioo_subset_Icc_self (hz_ioo α hα).2)
    · exact hm_bd α hα
  let I_idx := Finset.Icc α_min α_max
  let S_good := I_idx.filter (fun α ↦ y α ∈ G')
  let J_idx := (Finset.Icc (α_min + 1) α_max).filter (fun α ↦ y α ∉ G' ∨ y (α - 1) ∉ G')
  let F := J_idx.image z
  let c : ℝ → ℝ := fun w ↦ ∑ α ∈ J_idx, if z α = w then jump α else 0
  let φ : ℝ → ℝ := fun x ↦ cLeft α_min +
    ∑ α ∈ S_good, (uRep (min (max x (z α)) (z (α + 1))) - uRep (z α))
  let v : ℝ → ℝ := fun x ↦ φ x + stepSumPts F c x
  have hS_sub : ∀ α ∈ S_good, a ≤ z α ∧ z α < z (α + 1) ∧ z (α + 1) ≤ b := fun α hα ↦ by
    have hα' := (Finset.mem_filter.mp hα).1
    exact ⟨(hz_ioo α hα').1.1.le, hz_lt_iff.mpr (lt_add_one α), (hz_ioo α hα').2.2.le⟩
  have hS_disj : (S_good : Set ℤ).PairwiseDisjoint (fun α ↦ Ioo (z α) (z (α + 1))) :=
    fun α₁ _ α₂ _ hne ↦ Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : z (α₁ + 1) ≤ z α₂ := hz_le_iff.mpr (Int.add_one_le_iff.mpr hlt)
        linarith [ht₁.2, ht₂.1]
      · have hle : z (α₂ + 1) ≤ z α₁ := hz_le_iff.mpr (Int.add_one_le_iff.mpr hgt)
        linarith [ht₂.2, ht₁.1]
  have hU_eq : (⋃ α ∈ S_good, Ioo (z α) (z (α + 1))) = U := by
    ext t; simp only [U, mem_iUnion, exists_prop, Finset.mem_filter, S_good, I_idx]
    refine ⟨fun ⟨α, ⟨_, hyG'⟩, ht⟩ ↦ ⟨y α, hyG', ?_⟩, fun ⟨w, hwG', ht⟩ ↦ ?_⟩
    · rwa [← (hz_step α).2.1, ← (hz_step α).1]
    · have hw' : w ∈ G := smallGridPts_subset_gridPts a b ε x₀ g hwG'
      obtain ⟨_, _, α, rfl⟩ := mem_gridPts_iff.mp hw'
      refine ⟨α, ⟨(hy_mem α).mp hw', hwG'⟩, ?_⟩
      rwa [(hz_step α).2.1, (hz_step α).1]
  obtain ⟨hφ_ac, hφ_deriv⟩ := sum_clamped_subintervals_ac_and_deriv hab hu_ac (cLeft α_min) S_good
    hS_sub hS_disj
  have hF_ioo : ∀ w ∈ F, w ∈ Ioo a b := fun w hw ↦ by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hw
    have hα_J := Finset.mem_Icc.mp (Finset.mem_filter.mp hα).1
    exact (hz_ioo α (Finset.mem_Icc.mpr ⟨by omega, hα_J.2⟩)).1
  obtain ⟨hv_bv, -, hv_ac, hv_sing⟩ := ac_add_stepSumPts_bv_props hab hφ_ac F hF_ioo c
  have hv_ac_U : bvACDeriv a b v =ᵐ[volume.restrict (Ioo a b)] U.indicator (deriv uRep) :=
    hv_ac.trans (by rw [hU_eq] at hφ_deriv; exact hφ_deriv)
  have hc_val (α : ℤ) (hα : α ∈ J_idx) : c (z α) = jump α := by
    dsimp only [c]
    rw [Finset.sum_eq_single α (fun β _ hne ↦ ite_eq_right fun heq ↦ hne (hz_inj heq))
      (fun hnot ↦ False.elim (hnot hα)), ite_eq_left rfl]
  have hstep_eq (t : ℝ) : stepSumPts F c t =
      ∑ α ∈ Finset.Icc (α_min + 1) α_max, if z α ≤ t then jump α else 0 := by
    dsimp only [stepSumPts, F]
    rw [Finset.sum_image (f := fun w ↦ if w ≤ t then c w else 0)
      fun α₁ _ α₂ _ heq ↦ hz_inj heq]
    have hcongr : ∑ α ∈ J_idx, (if z α ≤ t then c (z α) else 0) =
        ∑ α ∈ J_idx, (if z α ≤ t then jump α else 0) :=
      Finset.sum_congr rfl fun α hα ↦ by split_ifs <;> [exact hc_val α hα; rfl]
    have hzero : ∑ α ∈ (Finset.Icc (α_min + 1) α_max).filter
        (fun α ↦ ¬(y α ∉ G' ∨ y (α - 1) ∉ G')), (if z α ≤ t then jump α else 0) = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        have hnot := (Finset.mem_filter.mp hα).2; push Not at hnot
        have hj0 : jump α = 0 := by
          dsimp only [jump, cLeft, cRight]
          rw [ite_eq_left hnot.1, ite_eq_left hnot.2,
            show (α - 1) + 1 = α by ring, sub_self]
        simp [hj0]
    rw [hcongr, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (α_min + 1) α_max)
      (fun α ↦ y α ∉ G' ∨ y (α - 1) ∉ G'), hzero, add_zero]
  let φTerm : ℤ → ℝ → ℝ := fun α t ↦
    if y α ∈ G' then uRep (min (max t (z α)) (z (α + 1))) - uRep (z α) else 0
  have hφ_eq (t : ℝ) : φ t = cLeft α_min + ∑ α ∈ I_idx, φTerm α t := by
    dsimp only [φ, S_good]
    rw [Finset.sum_filter, add_right_cancel_iff]
  have hφ_lt_z {α : ℤ} {t : ℝ} (ht : t ≤ z α) : φTerm α t = 0 := by
    dsimp only [φTerm]; split_ifs
    · rw [max_eq_right ht, min_eq_left (hz_lt_iff.mpr (lt_add_one α)).le, sub_self]
    · rfl
  have hφ_gt_z {α : ℤ} {t : ℝ} (ht : z (α + 1) ≤ t) : φTerm α t = cRight α - cLeft α := by
    dsimp only [φTerm, cRight, cLeft]; split_ifs
    · rw [max_eq_left ((hz_lt_iff.mpr (lt_add_one α)).le.trans ht), min_eq_right ht]
    · rw [sub_self]
  have hv_cell (k : ℤ) (hk : k ∈ I_idx) {t : ℝ} (ht1 : z k ≤ t) (ht2 : t < z (k + 1)) :
      v t = if y k ∈ G' then uRep t else m k := by
    have hk_bds := Finset.mem_Icc.mp hk
    have hI_split : I_idx = insert k (Finset.Ico α_min k ∪ Finset.Ioc k α_max) := by
      ext α; simp only [I_idx, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico,
        Finset.mem_Ioc]; omega
    have hk_not : k ∉ Finset.Ico α_min k ∪ Finset.Ioc k α_max := by simp
    have hdisj : Disjoint (Finset.Ico α_min k) (Finset.Ioc k α_max) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Finset.mem_Ico] at h1; rw [Finset.mem_Ioc] at h2; omega
    have hφ_split : ∑ α ∈ I_idx, φTerm α t =
        φTerm k t + ∑ α ∈ Finset.Ico α_min k, (cRight α - cLeft α) := by
      rw [hI_split, Finset.sum_insert hk_not, Finset.sum_union hdisj]
      have hL : ∑ α ∈ Finset.Ico α_min k, φTerm α t =
          ∑ α ∈ Finset.Ico α_min k, (cRight α - cLeft α) :=
        Finset.sum_congr rfl fun α hα ↦ hφ_gt_z
          ((hz_le_iff.mpr (Int.add_one_le_iff.mpr (Finset.mem_Ico.mp hα).2)).trans ht1)
      have hR : ∑ α ∈ Finset.Ioc k α_max, φTerm α t = 0 := Finset.sum_eq_zero fun α hα ↦
        hφ_lt_z (ht2.le.trans (hz_le_iff.mpr (Int.add_one_le_iff.mpr (Finset.mem_Ioc.mp hα).1)))
      rw [hL, hR, add_zero]
    have hstep_split : stepSumPts F c t =
        ∑ α ∈ Finset.Ico α_min k, (cLeft (α + 1) - cRight α) := by
      rw [hstep_eq]
      have hsub_eq : (Finset.Icc (α_min + 1) α_max).filter (fun α ↦ z α ≤ t) =
          Finset.Icc (α_min + 1) k := by
        ext α; simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨h1, _⟩, hzt⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦
          ⟨⟨h1, h2.trans hk_bds.2⟩, (hz_le_iff.mpr h2).trans ht1⟩⟩
        by_contra hgt; push Not at hgt
        exact (lt_of_lt_of_le ht2 (hz_le_iff.mpr (Int.add_one_le_iff.mpr hgt))).not_ge hzt
      rw [← Finset.sum_filter (p := fun α ↦ z α ≤ t), hsub_eq,
        sum_Icc_shift_add_one jump α_min k]
      refine Finset.sum_congr rfl fun α _ ↦ by dsimp only [jump]; rw [add_sub_cancel_right]
    have hcomb : (∑ α ∈ Finset.Ico α_min k, (cRight α - cLeft α)) +
        ∑ α ∈ Finset.Ico α_min k, (cLeft (α + 1) - cRight α) = cLeft k - cLeft α_min := by
      rw [← Finset.sum_add_distrib]
      have hs : ∀ α ∈ Finset.Ico α_min k,
          (cRight α - cLeft α) + (cLeft (α + 1) - cRight α) = cLeft (α + 1) - cLeft α :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hs, sum_Ico_int_sub cLeft hk_bds.1]
    have hφk : φTerm k t = if y k ∈ G' then uRep t - cLeft k else 0 := by
      dsimp only [φTerm, cLeft]; split_ifs
      · rw [max_eq_left ht1, min_eq_left ht2.le]
      · rfl
    change φ t + stepSumPts F c t = _
    rw [hφ_eq, hφ_split, hstep_split]
    have hlin : cLeft α_min + (φTerm k t + ∑ α ∈ Finset.Ico α_min k, (cRight α - cLeft α)) +
        ∑ α ∈ Finset.Ico α_min k, (cLeft (α + 1) - cRight α) = cLeft k + φTerm k t := by
      linarith
    rw [hlin, hφk]; dsimp only [cLeft]; split_ifs <;> ring
  have hv_on_U : ∀ x ∈ U, v x = uRep x := fun x hx ↦ by
    obtain ⟨w, hwG', hwx⟩ := mem_iUnion₂.mp hx
    have hwG := smallGridPts_subset_gridPts a b ε x₀ g hwG'
    obtain ⟨_, _, k, rfl⟩ := mem_gridPts_iff.mp hwG
    have hk_eq := (hy_mem k).mp hwG
    have hwx_z : z k ≤ x ∧ x < z (k + 1) := by
      rw [(hz_step k).2.1, (hz_step k).1]; exact ⟨hwx.1.le, hwx.2⟩
    rw [hv_cell k hk_eq hwx_z.1 hwx_z.2, ite_eq_left hwG']
  have hv_K : ∀ x ∈ Ioo a b, |v x| ≤ K := fun x _ ↦ by
    rcases lt_or_ge x (z α_min) with hx_lo | hx_lo
    · have hv_eq : v x = cLeft α_min := by
        have hφ0 : ∑ α ∈ I_idx, φTerm α x = 0 := Finset.sum_eq_zero fun α hα ↦
          hφ_lt_z (hx_lo.le.trans (hz_le_iff.mpr (Finset.mem_Icc.mp hα).1))
        have hs0 : stepSumPts F c x = 0 := by
          rw [hstep_eq]; refine Finset.sum_eq_zero fun α hα ↦ ite_eq_right fun hzx ↦ ?_
          have hle : α_min ≤ α := by linarith [(Finset.mem_Icc.mp hα).1]
          exact ((hx_lo.trans_le (hz_le_iff.mpr hle)).not_ge hzx).elim
        change φ x + stepSumPts F c x = cLeft α_min
        rw [hφ_eq, hφ0, hs0, add_zero, add_zero]
      rw [hv_eq]; exact hcL_bd α_min (Finset.mem_Icc.mpr ⟨le_rfl, hα_minmax⟩)
    · rcases lt_or_ge x (z (α_max + 1)) with hx_hi | hx_hi
      · let k : ℤ := ⌊(x + ε - x₀) / (2 * ε)⌋
        have hzk : z k ≤ x := by
          dsimp [z, k]; linarith [(le_div_iff₀ h2ε).mp (Int.floor_le ((x + ε - x₀) / (2 * ε)))]
        have hzk1 : x < z (k + 1) := by
          have hfl := Int.lt_floor_add_one ((x + ε - x₀) / (2 * ε))
          have hmul := (div_lt_iff₀ h2ε).mp hfl
          dsimp [z, k]; push_cast; linarith
        have hk_mem : k ∈ I_idx := Finset.mem_Icc.mpr
          ⟨by rw [← Int.lt_add_one_iff, ← hz_lt_iff]; exact hx_lo.trans_lt hzk1,
           by rw [← Int.lt_add_one_iff, ← hz_lt_iff]; exact hzk.trans_lt hx_hi⟩
        rw [hv_cell k hk_mem hzk hzk1]
        split_ifs
        · exact hu_K _ (Ioo_subset_Icc_self (hcell_sub k hk_mem ⟨hzk, hzk1.le⟩))
        · exact hm_bd k hk_mem
      · have hI_top : I_idx = insert α_max (Finset.Ico α_min α_max) := by
          ext α; simp only [I_idx, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        have h_not : α_max ∉ Finset.Ico α_min α_max := by simp
        have hφ_all : ∑ α ∈ I_idx, φTerm α x =
            (cRight α_max - cLeft α_max) + ∑ α ∈ Finset.Ico α_min α_max, (cRight α - cLeft α) := by
          rw [hI_top, Finset.sum_insert h_not, hφ_gt_z hx_hi]
          refine congrArg _ (Finset.sum_congr rfl fun α hα ↦ hφ_gt_z ?_)
          exact (hz_le_iff.mpr (by linarith [(Finset.mem_Ico.mp hα).2])).trans hx_hi
        have hstep_all : stepSumPts F c x =
            ∑ α ∈ Finset.Ico α_min α_max, (cLeft (α + 1) - cRight α) := by
          rw [hstep_eq]
          have hs_eq : (Finset.Icc (α_min + 1) α_max).filter (fun α ↦ z α ≤ x) =
              Finset.Icc (α_min + 1) α_max := Finset.filter_true_of_mem fun α hα ↦
            (hz_le_iff.mpr (by have := (Finset.mem_Icc.mp hα).2; omega)).trans hx_hi
          rw [← Finset.sum_filter (p := fun α ↦ z α ≤ x), hs_eq,
            sum_Icc_shift_add_one jump α_min α_max]
          exact Finset.sum_congr rfl fun α _ ↦ by dsimp only [jump]; rw [add_sub_cancel_right]
        have hcomb : (∑ α ∈ Finset.Ico α_min α_max, (cRight α - cLeft α)) +
            ∑ α ∈ Finset.Ico α_min α_max, (cLeft (α + 1) - cRight α) =
              cLeft α_max - cLeft α_min := by
          rw [← Finset.sum_add_distrib]
          have hs : ∀ α ∈ Finset.Ico α_min α_max,
              (cRight α - cLeft α) + (cLeft (α + 1) - cRight α) = cLeft (α + 1) - cLeft α :=
            fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hs, sum_Ico_int_sub cLeft hα_minmax]
        have hv_eq : v x = cRight α_max := by
          change φ x + stepSumPts F c x = cRight α_max
          rw [hφ_eq, hφ_all, hstep_all]; linarith [hcomb]
        rw [hv_eq]; exact hcR_bd α_max (Finset.mem_Icc.mpr ⟨hα_minmax, le_rfl⟩)
  have hj_bound : ∀ w ∈ F, |c w| ≤ M := by
    intro w hw
    obtain ⟨α, hαJ, rfl⟩ := Finset.mem_image.mp hw
    rw [hc_val α hαJ]
    have hα_J := Finset.mem_Icc.mp (Finset.mem_filter.mp hαJ).1
    have hα_mem : α ∈ I_idx := Finset.mem_Icc.mpr ⟨by omega, hα_J.2⟩
    have hα1_mem : α - 1 ∈ I_idx := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hIoo_prev : Ioo (z (α - 1)) (z α) ⊆ Ioo a b :=
      Ioo_subset_Icc_self.trans (by
        have h := hcell_sub (α - 1) hα1_mem; rwa [sub_add_cancel] at h)
    have hIoo_curr : Ioo (z α) (z (α + 1)) ⊆ Ioo a b :=
      Ioo_subset_Icc_self.trans (hcell_sub α hα_mem)
    have havg_R : ∀ t₀ ∈ Ioo a b, (∀ t ∈ Ioo (z (α - 1)) (z α), |t - t₀| < 4 * ε) →
        |m (α - 1) - uRep t₀| ≤ M := fun t₀ ht₀ hdist ↦ by
      have hm_eq : m (α - 1) = (z α - z (α - 1))⁻¹ * ∫ t in Ioo (z (α - 1)) (z α), uRep t := by
        dsimp only [m]; rw [sub_add_cancel, show z α - z (α - 1) = 2 * ε by
          have := (hz_step (α - 1)).2.2; rw [sub_add_cancel] at this; linarith]
      rw [hm_eq]
      exact abs_setAverage_Ioo_sub_le (hz_lt_iff.mpr (sub_lt_self α zero_lt_one))
        (hu_int.mono_set hIoo_prev) fun t ht ↦ hosc t (hIoo_prev ht) t₀ ht₀ (hdist t ht)
    have hlen_curr : z (α + 1) - z α = 2 * ε := by linarith [(hz_step α).2.2]
    have hlen_prev : z α - z (α - 1) = 2 * ε := by
      have := (hz_step (α - 1)).2.2; rw [sub_add_cancel] at this; linarith
    have hm_curr : m α = (z (α + 1) - z α)⁻¹ * ∫ t in Ioo (z α) (z (α + 1)), uRep t := by
      dsimp only [m]; rw [hlen_curr]
    dsimp only [jump, cLeft, cRight]
    by_cases hy0 : y α ∈ G' <;> by_cases hy1 : y (α - 1) ∈ G'
    · rw [ite_eq_left hy0, ite_eq_left hy1, sub_add_cancel, sub_self, abs_zero]; exact hM_nn
    · rw [ite_eq_left hy0, ite_eq_right hy1, abs_sub_comm]
      exact havg_R (z α) (hz_ioo α hα_mem).1 fun t ht ↦ by
        rw [abs_of_neg (sub_neg.mpr ht.2), neg_sub]; linarith [ht.1, hlen_prev]
    · rw [ite_eq_right hy0, ite_eq_left hy1, sub_add_cancel, hm_curr]
      exact abs_setAverage_Ioo_sub_le (hz_lt_iff.mpr (lt_add_one α))
        (hu_int.mono_set hIoo_curr) fun t ht ↦
          hosc t (hIoo_curr ht) (z α) (hz_ioo α hα_mem).1
            (by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, hlen_curr])
    · rw [ite_eq_right hy0, ite_eq_right hy1, hm_curr]
      exact abs_setAverage_Ioo_sub_le (hz_lt_iff.mpr (lt_add_one α))
        (hu_int.mono_set hIoo_curr) fun t ht ↦ by
          rw [abs_sub_comm]
          exact havg_R t (hIoo_curr ht) fun s hs ↦ by
            rw [abs_of_neg (sub_neg.mpr (hs.2.trans ht.1)), neg_sub]
            linarith [hs.1, ht.2, hlen_curr, hlen_prev]
  have hF_card : (F.card : ℝ) ≤ 2 * ((G \ G').card : ℝ) := by
    have hsub : F ⊆ (G \ G').image (fun w ↦ w - ε) ∪ (G \ G').image (fun w ↦ w + ε) := by
      intro w hw
      obtain ⟨α, hαJ, rfl⟩ := Finset.mem_image.mp hw
      have hα_f := Finset.mem_filter.mp hαJ
      have hα_J := Finset.mem_Icc.mp hα_f.1
      rcases hα_f.2 with hnot | hnot
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y α, Finset.mem_sdiff.mpr
          ⟨(hy_mem α).mpr (Finset.mem_Icc.mpr ⟨by omega, hα_J.2⟩), hnot⟩,
          ((hz_step α).2.1).symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y (α - 1), Finset.mem_sdiff.mpr
          ⟨(hy_mem (α - 1)).mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hnot⟩,
          by have := (hz_step (α - 1)).1; rw [sub_add_cancel] at this; exact this.symm⟩)
    have hnat : F.card ≤ 2 * (G \ G').card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
        have h1 := Finset.card_image_le (s := G \ G') (f := fun w ↦ w - ε)
        have h2 := Finset.card_image_le (s := G \ G') (f := fun w ↦ w + ε)
        omega))
    exact_mod_cast hnat
  have hradon_sing : (bvSingularPart a b v).radonNorm ≤ M * (2 * ((G \ G').card : ℝ)) := by
    rw [hv_sing]
    refine (radonNorm_finset_sum_dirac_le F hF_ioo c).trans ?_
    refine (Finset.sum_le_sum fun w hw ↦ hj_bound w hw).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hF_card hM_nn
  have hg_U_int : IntegrableOn (U.indicator g) (Ioo a b) volume :=
    hg_int.indicator (G'.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo)
  have hU_sub : U ⊆ Ioo a b :=
    iUnion₂_subset fun w hw ↦ Ioo_subset_Icc_self.trans
      (Icc_subset_Ioo_of_mem_gridPts (smallGridPts_subset_gridPts a b ε x₀ g hw))
  have hradon_sum : (bvSingularPart a b v + lebesgueDensityMeasure a b (U.indicator g)).radonNorm ≤
      M * (2 * ((G \ G').card : ℝ)) + ∫ t in U, |g t| := by
    rw [(bvSingularPart_add_lebesgueDensityMeasure_props v hg_U_int).2.2.2]
    refine add_le_add hradon_sing ?_
    exact le_of_eq (by
      have hind : (fun t ↦ |U.indicator g t|) = U.indicator (fun t ↦ |g t|) := by
        ext t; by_cases ht : t ∈ U <;> simp [ht]
      simp_rw [hind]
      rw [setIntegral_indicator (G'.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo),
        inter_eq_right.mpr hU_sub])
  exact ⟨v, hv_bv, hv_on_U, hv_K, hv_ac_U, hradon_sum⟩

end Papers.arxiv_2106_06470
