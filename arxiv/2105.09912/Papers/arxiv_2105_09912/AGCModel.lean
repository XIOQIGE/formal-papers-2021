module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John W. Simpson-Porco, Nima Monshizadeh,
   "Diagonal Stability of Systems with Rank-1 Interconnections and Application to Automatic
   Generation Control in Power Systems", arXiv:2105.09912v1, https://arxiv.org/abs/2105.09912.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09912.RankOneDiagonalStability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interconnected Power System Model, AGC Allocation, and Reduced Popov Dynamics

Formalizes Sections III-B–III-C and the reduced-dynamics stability analysis in the proof of
Theorem III.5 of Simpson-Porco and Monshizadeh (`arXiv:2105.09912v1`).

## Main declarations

* Core definitions & regularity (Eqs. (20), (26), (30), (35), (37), Assumption III.2):
  `areaGenChange`, `areaFRC`, `totalFRC`, `areaControlError`, `sat`, `agcAllocation`,
  `agcAreaResponse`, `agcInterconnectionMatrix`, `agcFeasibleLower`, `agcFeasibleUpper`,
  `hasDerivWithinAt_sat_comp`, `norm_agcAllocation_sub_le`, `hasDerivWithinAt_agcAllocation_comp`.
* Steady-state power balance & Lemma III.4 (Eqs. (27), (32)–(37)):
  `steadyState_reduced_area_balance`, `steadyState_zeroing_ace_iff_gen_balance`,
  `steadyState_zeroing_ace_iff_freq_interchange`, `steadyState_freq_eq`,
  `steadyState_netInterchange_eq`, `steadyState_ace_eq`, `steadyState_neg_ace_eq_mulVec`,
  `isDiagonallyStable_agcInterconnectionMatrix`.
* Saturation response `φ_k`, exact preimage `𝒫_k`, unique equilibrium, & sector bounds:
  `agcAreaResponse_mem_Ioo_iff`, `strictMonoOn_agcAreaResponse`, `existsUnique_agcAreaResponse_eq`,
  `existsUnique_agcReduced_equilibrium`, `exists_sector_bounds_agcAreaResponse`,
  `agc_zero_participation_no_equilibrium_counterexample`.
* Popov Lyapunov function & reduced AGC exponential stability (Eqs. (36), (38)–(40)):
  `agcPopovLyapunov`, `agcPopovLyapunovDeriv`, `hasFDerivAt_agcPopovLyapunov`,
  `agcPopovLyapunov_quadratic_bounds`, `norm_agcPopovLyapunovDeriv_le`,
  `agcPopovLyapunovDeriv_reduced_eq`, `agcPopovLyapunovDeriv_reduced_le`,
  `agcReduced_localExpDecay`.

## Source correspondence

- Paper: `arXiv:2105.09912v1` (`main.tex`).
- Section III-B (Assumptions III.1–III.2):
  `areaGenChange`, `areaFRC`, `totalFRC`, `agcFeasibleLower`, `agcFeasibleUpper`.
- Section III-C (Eqs. (26), (30), Lemma III.4):
  `areaControlError`, `sat`, `agcAllocation`, `agcAreaResponse`,
  `steadyState_reduced_area_balance`, `steadyState_zeroing_ace_iff_gen_balance`,
  `steadyState_zeroing_ace_iff_freq_interchange`,
  `agc_zero_participation_no_equilibrium_counterexample`.
- Section III-D reduced dynamics (Eqs. (32)–(40)):
  `steadyState_freq_eq`, `steadyState_netInterchange_eq`, `steadyState_ace_eq`,
  `steadyState_neg_ace_eq_mulVec`, `agcInterconnectionMatrix`,
  `isDiagonallyStable_agcInterconnectionMatrix`, `agcAreaResponse_mem_Ioo_iff`,
  `strictMonoOn_agcAreaResponse`, `existsUnique_agcAreaResponse_eq`,
  `existsUnique_agcReduced_equilibrium`, `exists_sector_bounds_agcAreaResponse`,
  `agcPopovLyapunov`, `agcPopovLyapunovDeriv`, `hasFDerivAt_agcPopovLyapunov`,
  `agcPopovLyapunov_quadratic_bounds`, `norm_agcPopovLyapunovDeriv_le`,
  `agcPopovLyapunovDeriv_reduced_eq`, `agcPopovLyapunovDeriv_reduced_le`,
  `agcReduced_localExpDecay`.
-/

public section

namespace Papers.arxiv_2105_09912

open Matrix Filter Topology
open scoped Matrix RealInnerProductSpace

/-! ### 1. Core AGC Definitions, Saturation Regularity, and Allocation Lipschitz/Derivative API -/

section CoreDefinitions

variable {N : ℕ} {m : Fin N → ℕ}

/-- Total generation set-point change `Δu_k = ∑ i, (u_{k,i} - u*_{k,i})` in area `k`. -/
def areaGenChange (u uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))) (k : Fin N) : ℝ :=
  ∑ i : Fin (m k), (u.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩)

/-- Definitional expansion of `areaGenChange`. -/
theorem areaGenChange_def (u uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))) (k : Fin N) :
    areaGenChange u uStar k = ∑ i : Fin (m k), (u.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) := by rfl

/-- Area frequency response characteristic `β_k = D_k + ∑ i, R_{k,i}⁻¹`. -/
noncomputable def areaFRC (D_load : Fin N → ℝ) (R : ∀ k : Fin N, Fin (m k) → ℝ) (k : Fin N) : ℝ :=
  D_load k + ∑ i : Fin (m k), (R k i)⁻¹

/-- Definitional expansion of `areaFRC`. -/
theorem areaFRC_def (D_load : Fin N → ℝ) (R : ∀ k : Fin N, Fin (m k) → ℝ) (k : Fin N) :
    areaFRC D_load R k = D_load k + ∑ i : Fin (m k), (R k i)⁻¹ := by rfl

/-- `areaFRC` is strictly positive when `D_k > 0` and `R_{k,i} > 0`. -/
theorem areaFRC_pos {D_load : Fin N → ℝ} {R : ∀ k : Fin N, Fin (m k) → ℝ} {k : Fin N}
    (hD : 0 < D_load k) (hR : ∀ i, 0 < R k i) : 0 < areaFRC D_load R k :=
  add_pos_of_pos_of_nonneg hD (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hR i).le)

/-- Total system frequency response characteristic `β = ∑ k, β_k`. -/
noncomputable def totalFRC (D_load : Fin N → ℝ) (R : ∀ k : Fin N, Fin (m k) → ℝ) : ℝ :=
  ∑ k : Fin N, areaFRC D_load R k

/-- Definitional expansion of `totalFRC`. -/
theorem totalFRC_def (D_load : Fin N → ℝ) (R : ∀ k : Fin N, Fin (m k) → ℝ) :
    totalFRC D_load R = ∑ k : Fin N, areaFRC D_load R k := by rfl

/-- `totalFRC` is strictly positive for `N ≥ 1`. -/
theorem totalFRC_pos [NeZero N] {D_load : Fin N → ℝ} {R : ∀ k : Fin N, Fin (m k) → ℝ}
    (hD : ∀ k, 0 < D_load k) (hR : ∀ k i, 0 < R k i) : 0 < totalFRC D_load R :=
  Finset.sum_pos (fun k _ ↦ areaFRC_pos (hD k) (hR k)) Finset.univ_nonempty

/-- Area control error `ACE_k = ΔNI_k + b_k Δf_k`. -/
def areaControlError (b : Fin N → ℝ) (Δf ΔNI : EuclideanSpace ℝ (Fin N)) (k : Fin N) : ℝ :=
  ΔNI.ofLp k + b k * Δf.ofLp k

/-- Definitional expansion of `areaControlError`. -/
theorem areaControlError_def (b : Fin N → ℝ) (Δf ΔNI : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    areaControlError b Δf ΔNI k = ΔNI.ofLp k + b k * Δf.ofLp k := by rfl

/-- Scalar saturation map clamping `v` to `[lo, hi]`. -/
def sat (lo hi v : ℝ) : ℝ := max lo (min hi v)

/-- Definitional expansion of `sat`. -/
theorem sat_def (lo hi v : ℝ) : sat lo hi v = max lo (min hi v) := by rfl

/-- On `[lo, hi]`, `sat lo hi` acts as the identity. -/
theorem sat_eq_of_mem_Icc {lo hi v : ℝ} (hv : v ∈ Set.Icc lo hi) : sat lo hi v = v := by
  rw [sat_def, min_eq_right hv.2, max_eq_right hv.1]

/-- Above `hi` (with `lo ≤ hi`), `sat lo hi` saturates at `hi`. -/
theorem sat_eq_hi_of_ge {lo hi v : ℝ} (hlo : lo ≤ hi) (hv : hi ≤ v) : sat lo hi v = hi := by
  rw [sat_def, min_eq_left hv, max_eq_right hlo]

/-- Below `lo`, `sat lo hi` saturates at `lo`. -/
theorem sat_eq_lo_of_le {lo hi v : ℝ} (hv : v ≤ lo) : sat lo hi v = lo := by
  rw [sat_def, max_eq_left ((min_le_right hi v).trans hv)]

/-- For `lo ≤ hi`, `sat lo hi v ∈ [lo, hi]`. -/
theorem sat_mem_Icc {lo hi : ℝ} (hlo : lo ≤ hi) (v : ℝ) : sat lo hi v ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩

/-- `sat lo hi` is monotone in its input argument. -/
theorem monotone_sat (lo hi : ℝ) : Monotone (sat lo hi) :=
  fun _ _ h ↦ max_le_max_left lo (min_le_min_left hi h)

private lemma min_eq_neg_max_neg (a b : ℝ) : min a b = -max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

private lemma abs_max_left_sub_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [max_comm c a, max_comm c b]; exact abs_max_sub_max_le_abs a b c

/-- `sat lo hi` is globally 1-Lipschitz on `ℝ`. -/
theorem abs_sat_sub_sat_le (lo hi v₁ v₂ : ℝ) : |sat lo hi v₁ - sat lo hi v₂| ≤ |v₁ - v₂| := by
  refine (abs_max_left_sub_le lo (min hi v₁) (min hi v₂)).trans ?_
  rw [min_eq_neg_max_neg hi v₁, min_eq_neg_max_neg hi v₂,
    show -max (-hi) (-v₁) - -max (-hi) (-v₂) = -(max (-hi) (-v₁) - max (-hi) (-v₂)) by ring,
    abs_neg]
  simpa only [show -v₁ - -v₂ = -(v₁ - v₂) by ring, abs_neg] using
    abs_max_left_sub_le (-hi) (-v₁) (-v₂)

/-- `sat lo hi` is continuous. -/
theorem continuous_sat (lo hi : ℝ) : Continuous (sat lo hi) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma eventually_Ici_lt_of_hasDerivWithinAt {g : ℝ → ℝ} {s v : ℝ}
    (hg : HasDerivWithinAt g v (Set.Ici s) s) (hv : v < 0) :
    ∀ᶠ t in 𝓝[Set.Ici s] s, t = s ∨ g t < g s := by
  have hneg := (hasDerivWithinAt_iff_tendsto_slope.mp hg).eventually (gt_mem_nhds hv)
  rw [eventually_nhdsWithin_iff] at hneg ⊢
  filter_upwards [hneg] with t ht hts
  refine (eq_or_ne t s).imp_right fun hne ↦ ?_
  have hsl := ht ⟨hts, hne⟩
  rwa [slope_def_field, div_lt_iff₀ (sub_pos.mpr (lt_of_le_of_ne hts hne.symm)),
    zero_mul, sub_lt_zero] at hsl

private lemma hasDerivWithinAt_max_const_comp (c : ℝ) {g : ℝ → ℝ} {s v : ℝ}
    (hg : HasDerivWithinAt g v (Set.Ici s) s) :
    ∃ w : ℝ, HasDerivWithinAt (fun t ↦ max c (g t)) w (Set.Ici s) s ∧ |w| ≤ |v| := by
  rcases lt_trichotomy (g s) c with hlt | heq | hgt
  · exact ⟨0, (hasDerivWithinAt_const s (Set.Ici s) c).congr_of_eventuallyEq
      ((hg.continuousWithinAt.eventually (gt_mem_nhds hlt)).mono fun _ ht ↦ max_eq_left ht.le)
      (max_eq_left hlt.le), by simp⟩
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · exact ⟨0, (hasDerivWithinAt_const s (Set.Ici s) c).congr_of_eventuallyEq
        ((eventually_Ici_lt_of_hasDerivWithinAt hg hv).mono fun _ ht ↦
          ht.elim (fun h ↦ h ▸ max_eq_left heq.le) fun h' ↦ max_eq_left (heq ▸ h'.le))
        (max_eq_left heq.le), by simp⟩
    · refine ⟨0, hasDerivWithinAt_iff_tendsto_slope.mpr (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_),
        by simp⟩
      filter_upwards [Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp hg) ε hε]
        with t ht
      rw [Real.dist_eq, sub_zero, slope_def_field, abs_div] at ht ⊢
      exact (div_le_div_of_nonneg_right (abs_max_left_sub_le c (g t) (g s)) (abs_nonneg _)).trans_lt
        ht
    · exact ⟨v, hg.congr_of_eventuallyEq
        ((eventually_Ici_lt_of_hasDerivWithinAt hg.neg (neg_lt_zero.mpr hv)).mono fun _ ht ↦
          ht.elim (fun h ↦ h ▸ max_eq_right heq.ge) fun h' ↦ by
            simp only [Pi.neg_apply] at h'; exact max_eq_right (by linarith))
        (max_eq_right heq.ge), le_rfl⟩
  · exact ⟨v, hg.congr_of_eventuallyEq
      ((hg.continuousWithinAt.eventually (lt_mem_nhds hgt)).mono fun _ ht ↦ max_eq_right ht.le)
      (max_eq_right hgt.le), le_rfl⟩

/-- **Right-derivative chain rule for scalar saturation**: if `g` has right-derivative `v` at `s`,
then `t ↦ sat lo hi (g t)` has a right-derivative `w` at `s` satisfying `|w| ≤ |v|`. -/
theorem hasDerivWithinAt_sat_comp (lo hi : ℝ) {g : ℝ → ℝ} {s v : ℝ}
    (hg : HasDerivWithinAt g v (Set.Ici s) s) :
    ∃ w : ℝ, HasDerivWithinAt (fun t ↦ sat lo hi (g t)) w (Set.Ici s) s ∧ |w| ≤ |v| := by
  obtain ⟨w₁, hw₁, hw₁_le⟩ := hasDerivWithinAt_max_const_comp (-hi) hg.neg
  obtain ⟨w, hw, hw_le⟩ := hasDerivWithinAt_max_const_comp lo (show HasDerivWithinAt
    (fun t ↦ min hi (g t)) (-w₁) (Set.Ici s) s by
      rw [show (fun t ↦ min hi (g t)) = fun t ↦ -max (-hi) (-g t) from
        funext fun t ↦ min_eq_neg_max_neg hi (g t)]; exact hw₁.neg)
  exact ⟨w, hw, hw_le.trans (by simpa only [abs_neg] using hw₁_le)⟩

section AllocationAndResponse

variable (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
  (uMin uMax uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)))
  (α : ∀ k : Fin N, Fin (m k) → ℝ)

/-- AGC generator set-point allocation rule: participating generators
receive `sat (uMin_{k,i}) (uMax_{k,i}) (u*_{k,i} + α_{k,i} η_k)`; others stay at `u*_{k,i}`. -/
def agcAllocation (η : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) :=
  WithLp.toLp 2 fun p ↦ if p.2 ∈ agcGen p.1 then
    sat (uMin.ofLp p) (uMax.ofLp p) (uStar.ofLp p + α p.1 p.2 * η.ofLp p.1) else uStar.ofLp p

/-- Definitional expansion of `agcAllocation`. -/
theorem agcAllocation_def (η : EuclideanSpace ℝ (Fin N)) :
    agcAllocation agcGen uMin uMax uStar α η = WithLp.toLp 2 fun p ↦
      if p.2 ∈ agcGen p.1 then
        sat (uMin.ofLp p) (uMax.ofLp p) (uStar.ofLp p + α p.1 p.2 * η.ofLp p.1)
      else uStar.ofLp p := by rfl

/-- Coordinate evaluation of `agcAllocation` at a participating AGC generator. -/
theorem agcAllocation_apply_of_mem (η : EuclideanSpace ℝ (Fin N)) {k : Fin N} {i : Fin (m k)}
    (hi : i ∈ agcGen k) :
    (agcAllocation agcGen uMin uMax uStar α η).ofLp ⟨k, i⟩ =
      sat (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩) (uStar.ofLp ⟨k, i⟩ + α k i * η.ofLp k) := by
  simp [agcAllocation_def, hi]

/-- Coordinate evaluation of `agcAllocation` at a non-participating generator. -/
theorem agcAllocation_apply_of_notMem (η : EuclideanSpace ℝ (Fin N)) {k : Fin N} {i : Fin (m k)}
    (hi : i ∉ agcGen k) :
    (agcAllocation agcGen uMin uMax uStar α η).ofLp ⟨k, i⟩ = uStar.ofLp ⟨k, i⟩ := by
  simp [agcAllocation_def, hi]

/-- Allocated generator commands lie inside `[uMin, uMax]` whenever `uStar` does. -/
theorem agcAllocation_mem_box
    (huStar : ∀ p, uMin.ofLp p ≤ uStar.ofLp p ∧ uStar.ofLp p ≤ uMax.ofLp p)
    (η : EuclideanSpace ℝ (Fin N)) (p : Σ k : Fin N, Fin (m k)) :
    (agcAllocation agcGen uMin uMax uStar α η).ofLp p ∈ Set.Icc (uMin.ofLp p) (uMax.ofLp p) := by
  rcases p with ⟨k, i⟩; by_cases hi : i ∈ agcGen k
  · rw [agcAllocation_apply_of_mem agcGen uMin uMax uStar α η hi]
    exact sat_mem_Icc ((huStar ⟨k, i⟩).1.trans (huStar ⟨k, i⟩).2) _
  · rw [agcAllocation_apply_of_notMem agcGen uMin uMax uStar α η hi]; exact huStar ⟨k, i⟩

private lemma sum_sq_le_one_of_nonneg_sum_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hsum : ∑ i ∈ s, f i = 1) : ∑ i ∈ s, f i ^ 2 ≤ 1 :=
  (Finset.sum_le_sum fun i hi ↦ by
    nlinarith [hf i hi, hsum ▸ Finset.single_le_sum hf hi]).trans_eq hsum

/-- **Global 1-Lipschitz bound for `agcAllocation`**: when participation factors are nonnegative and
sum to `1` in each area, `‖agcAllocation η₁ - agcAllocation η₂‖ ≤ ‖η₁ - η₂‖`. -/
theorem norm_agcAllocation_sub_le
    (hα_nn : ∀ k, ∀ i ∈ agcGen k, 0 ≤ α k i) (hα_sum : ∀ k, ∑ i ∈ agcGen k, α k i = 1)
    (η₁ η₂ : EuclideanSpace ℝ (Fin N)) :
    ‖agcAllocation agcGen uMin uMax uStar α η₁ - agcAllocation agcGen uMin uMax uStar α η₂‖ ≤
      ‖η₁ - η₂‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ (agcGen k)) fun i _ hi ↦ by
    simp [agcAllocation_apply_of_notMem agcGen uMin uMax uStar α _ hi]]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans ((Finset.sum_mul (agcGen k) (fun i ↦ α k i ^ 2)
    _).symm.trans_le ((mul_le_mul_of_nonneg_right
      (sum_sq_le_one_of_nonneg_sum_one (hα_nn k) (hα_sum k)) (sq_nonneg _)).trans_eq (one_mul _)))
  simp only [PiLp.sub_apply, Real.norm_eq_abs,
    agcAllocation_apply_of_mem agcGen uMin uMax uStar α _ hi]
  have hlip := abs_sat_sub_sat_le (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩)
    (uStar.ofLp ⟨k, i⟩ + α k i * η₁.ofLp k) (uStar.ofLp ⟨k, i⟩ + α k i * η₂.ofLp k)
  rw [show (uStar.ofLp ⟨k, i⟩ + α k i * η₁.ofLp k) - (uStar.ofLp ⟨k, i⟩ + α k i * η₂.ofLp k) =
    α k i * (η₁.ofLp k - η₂.ofLp k) by ring, abs_mul] at hlip
  exact (pow_le_pow_left₀ (abs_nonneg _) hlip 2).trans_eq (by rw [mul_pow, sq_abs])

/-- **Right-derivative chain rule for `agcAllocation`**: along any right-differentiable curve
`η : ℝ → EuclideanSpace ℝ (Fin N)`, `t ↦ agcAllocation ... (η t)` admits a right-derivative `w`
with `‖w‖ ≤ ‖v‖`. -/
theorem hasDerivWithinAt_agcAllocation_comp
    (hα_nn : ∀ k, ∀ i ∈ agcGen k, 0 ≤ α k i) (hα_sum : ∀ k, ∑ i ∈ agcGen k, α k i = 1)
    {η : ℝ → EuclideanSpace ℝ (Fin N)} {s : ℝ} {v : EuclideanSpace ℝ (Fin N)}
    (hη : HasDerivWithinAt η v (Set.Ici s) s) :
    ∃ w : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)),
      HasDerivWithinAt (fun t ↦ agcAllocation agcGen uMin uMax uStar α (η t)) w (Set.Ici s) s ∧
        ‖w‖ ≤ ‖v‖ := by
  have hcoord : ∀ p : Σ k : Fin N, Fin (m k), ∃ wp : ℝ,
      HasDerivWithinAt (fun t ↦ (agcAllocation agcGen uMin uMax uStar α (η t)).ofLp p) wp
        (Set.Ici s) s ∧
      |wp| ≤ (if p.2 ∈ agcGen p.1 then |α p.1 p.2| * |v.ofLp p.1| else 0) := by
    rintro ⟨k, i⟩; by_cases hi : i ∈ agcGen k
    · have hηk : HasDerivWithinAt (fun t ↦ (η t).ofLp k) (v.ofLp k) (Set.Ici s) s :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt s hη
      obtain ⟨wp, hwd, hwn⟩ := hasDerivWithinAt_sat_comp (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩)
        ((hηk.const_mul (α k i)).const_add (uStar.ofLp ⟨k, i⟩))
      exact ⟨wp, by simpa only [agcAllocation_apply_of_mem agcGen uMin uMax uStar α _ hi] using hwd,
        by simpa [hi, abs_mul] using hwn⟩
    · exact ⟨0, by simpa only [agcAllocation_apply_of_notMem agcGen uMin uMax uStar α _ hi] using
        hasDerivWithinAt_const s (Set.Ici s) (uStar.ofLp ⟨k, i⟩), by simp [hi]⟩
  choose wfun hwd hwn using hcoord
  let e : (Σ k : Fin N, Fin (m k)) → EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) :=
    fun p ↦ WithLp.toLp 2 (Pi.single p 1)
  have hdecomp (x : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))) : x = ∑ p, x.ofLp p • e p := by
    ext q; simp [e, WithLp.ofLp_sum, Pi.single_apply]
  let w : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) := WithLp.toLp 2 wfun
  have hderiv := HasDerivWithinAt.fun_sum (u := Finset.univ) fun p _ ↦ (hwd p).smul_const (e p)
  rw [show (fun t ↦ ∑ p, (agcAllocation agcGen uMin uMax uStar α (η t)).ofLp p • e p) =
      fun t ↦ agcAllocation agcGen uMin uMax uStar α (η t) from funext fun t ↦ (hdecomp _).symm,
    (hdecomp w).symm] at hderiv
  refine ⟨w, hderiv, le_of_sq_le_sq ?_ (norm_nonneg v)⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc ∑ i : Fin (m k), ‖w.ofLp ⟨k, i⟩‖ ^ 2
      ≤ ∑ i : Fin (m k), if i ∈ agcGen k then α k i ^ 2 * |v.ofLp k| ^ 2 else 0 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hi_bd := hwn ⟨k, i⟩; simp only [w, Real.norm_eq_abs]
          by_cases hi : i ∈ agcGen k <;> simp only [hi, ↓reduceIte] at hi_bd ⊢
          · exact (pow_le_pow_left₀ (abs_nonneg _) hi_bd 2).trans_eq (by rw [mul_pow, sq_abs])
          · simp [abs_nonpos_iff.mp hi_bd]
    _ = (∑ i ∈ agcGen k, α k i ^ 2) * ‖v.ofLp k‖ ^ 2 := by
        rw [Finset.sum_mul]; simp [Finset.sum_ite_mem, Real.norm_eq_abs]
    _ ≤ ‖v.ofLp k‖ ^ 2 := (mul_le_mul_of_nonneg_right
        (sum_sq_le_one_of_nonneg_sum_one (hα_nn k) (hα_sum k)) (sq_nonneg _)).trans_eq (one_mul _)

/-- Area-`k` aggregated AGC saturation response `φ_k(s)`. -/
def agcAreaResponse (k : Fin N) (s : ℝ) : ℝ :=
  ∑ i ∈ agcGen k,
    (sat (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩) (uStar.ofLp ⟨k, i⟩ + α k i * s) - uStar.ofLp ⟨k, i⟩)

/-- Definitional expansion of `agcAreaResponse`. -/
theorem agcAreaResponse_def (k : Fin N) (s : ℝ) :
    agcAreaResponse agcGen uMin uMax uStar α k s =
      ∑ i ∈ agcGen k, (sat (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩)
        (uStar.ofLp ⟨k, i⟩ + α k i * s) - uStar.ofLp ⟨k, i⟩) := by rfl

/-- Total area generation change under `agcAllocation` equals `agcAreaResponse`. -/
theorem areaGenChange_agcAllocation_eq (η : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    areaGenChange (agcAllocation agcGen uMin uMax uStar α η) uStar k =
      agcAreaResponse agcGen uMin uMax uStar α k (η.ofLp k) := by
  rw [areaGenChange_def, agcAreaResponse_def]; symm
  exact (Finset.sum_congr rfl fun i hi ↦ by
      rw [agcAllocation_apply_of_mem agcGen uMin uMax uStar α η hi]).trans
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [agcAllocation_apply_of_notMem agcGen uMin uMax uStar α η hi, sub_self])

end AllocationAndResponse

/-- Reduced AGC interconnection matrix `ℬ = -I_N + β⁻¹ (βv - b) 1ᵀ`. -/
noncomputable def agcInterconnectionMatrix (βv b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -1 + Matrix.vecMulVec ((∑ k, βv k)⁻¹ • (βv - b)) (fun _ ↦ 1)

/-- Definitional expansion of `agcInterconnectionMatrix`. -/
theorem agcInterconnectionMatrix_def (βv b : Fin N → ℝ) :
    agcInterconnectionMatrix βv b =
      -1 + Matrix.vecMulVec ((∑ k, βv k)⁻¹ • (βv - b)) (fun _ ↦ 1) := by rfl

/-- Lower endpoint of the strict local feasibility interval `𝒞_k` for area `k`. -/
def agcFeasibleLower (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
    (uMin uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))) (k : Fin N) : ℝ :=
  ∑ i ∈ agcGen k, (uMin.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩)

/-- Definitional expansion of `agcFeasibleLower`. -/
theorem agcFeasibleLower_def (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
    (uMin uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))) (k : Fin N) :
    agcFeasibleLower agcGen uMin uStar k =
      ∑ i ∈ agcGen k, (uMin.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) := by rfl

/-- Upper endpoint of the strict local feasibility interval `𝒞_k` for area `k`. -/
def agcFeasibleUpper (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
    (uMax uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))) (k : Fin N) : ℝ :=
  ∑ i ∈ agcGen k, (uMax.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩)

/-- Definitional expansion of `agcFeasibleUpper`. -/
theorem agcFeasibleUpper_def (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
    (uMax uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))) (k : Fin N) :
    agcFeasibleUpper agcGen uMax uStar k =
      ∑ i ∈ agcGen k, (uMax.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) := by rfl

end CoreDefinitions

/-! ### 2. Steady-State Power Balance, Lemma 3.4, and Diagonal Stability of `ℬ` -/

section SteadyStateAndLemma34

variable {N : ℕ} {m : Fin N → ℕ}
  {D_load b ΔPL ΔPFDL : Fin N → ℝ} {R P : ∀ k : Fin N, Fin (m k) → ℝ}
  {u uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))} {Δf ΔNI : EuclideanSpace ℝ (Fin N)}

/-- **Reduced steady-state area power balance**: substituting
droop and frequency-dependent load equations into area power balance gives
`Δu_k = ΔNI_k + β_k Δf_k + ΔP^L_k`. -/
theorem steadyState_reduced_area_balance
    (hbal : ∀ k, ∑ i : Fin (m k), (P k i - uStar.ofLp ⟨k, i⟩) =
      ΔPFDL k + ΔPL k + ΔNI.ofLp k)
    (hgov : ∀ k i, P k i = u.ofLp ⟨k, i⟩ - (R k i)⁻¹ * Δf.ofLp k)
    (hfdl : ∀ k, ΔPFDL k = D_load k * Δf.ofLp k) (k : Fin N) :
    areaGenChange u uStar k = ΔNI.ofLp k + areaFRC D_load R k * Δf.ofLp k + ΔPL k := by
  have h1 := hbal k; rw [hfdl k] at h1
  have hsum : ∑ i : Fin (m k), (P k i - uStar.ofLp ⟨k, i⟩) =
      areaGenChange u uStar k - (∑ i : Fin (m k), (R k i)⁻¹) * Δf.ofLp k := by
    rw [areaGenChange_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hgov k i]; ring
  rw [hsum] at h1; rw [areaFRC_def]; linarith

private lemma steadyState_zero_of_weighted_sum {w : Fin N → ℝ}
    (hw : ∀ k, 0 < w k) (hsync : ∀ j k, Δf.ofLp j = Δf.ofLp k)
    (hni : ∑ k : Fin N, ΔNI.ofLp k = 0)
    (hzero : ∀ k, ΔNI.ofLp k + w k * Δf.ofLp k = 0) :
    ∀ k, Δf.ofLp k = 0 ∧ ΔNI.ofLp k = 0 := fun k ↦ by
  have hsum : (∑ j : Fin N, w j) * Δf.ofLp k = 0 := by
    have h0 := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ hzero j
    rw [Finset.sum_add_distrib, hni, zero_add] at h0
    rwa [Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ by rw [← hsync j k]]
  have hf0 : Δf.ofLp k = 0 := (mul_eq_zero.mp hsum).resolve_left
    (Finset.sum_pos (fun j _ ↦ hw j) ⟨k, Finset.mem_univ k⟩).ne'
  exact ⟨hf0, by have := hzero k; rw [hf0, mul_zero, add_zero] at this; exact this⟩

/-- **Steady-state zeroing of ACE (frequency/interchange equivalence)**: under synchronism,
interchange balance, and
`b_k > 0`, `Δf_k = ΔNI_k = 0` for all areas iff `ACE_k = 0` for all areas. -/
theorem steadyState_zeroing_ace_iff_freq_interchange
    (hb : ∀ k, 0 < b k) (hsync : ∀ j k, Δf.ofLp j = Δf.ofLp k)
    (hni : ∑ k : Fin N, ΔNI.ofLp k = 0) :
    (∀ k, Δf.ofLp k = 0 ∧ ΔNI.ofLp k = 0) ↔ (∀ k, areaControlError b Δf ΔNI k = 0) :=
  ⟨fun hz k ↦ by obtain ⟨hf0, hni0⟩ := hz k; rw [areaControlError_def, hf0, hni0]; ring,
   fun ha ↦ steadyState_zero_of_weighted_sum hb hsync hni fun k ↦ by
     simpa only [areaControlError_def] using ha k⟩

section SteadyStateFormulas

variable (hD : ∀ k, 0 < D_load k) (hR : ∀ k i, 0 < R k i)
  (hsync : ∀ j k, Δf.ofLp j = Δf.ofLp k) (hni : ∑ k : Fin N, ΔNI.ofLp k = 0)
  (hbal : ∀ k, ∑ i : Fin (m k), (P k i - uStar.ofLp ⟨k, i⟩) =
    ΔPFDL k + ΔPL k + ΔNI.ofLp k)
  (hgov : ∀ k i, P k i = u.ofLp ⟨k, i⟩ - (R k i)⁻¹ * Δf.ofLp k)
  (hfdl : ∀ k, ΔPFDL k = D_load k * Δf.ofLp k)

include hD hR hsync hni hbal hgov hfdl

/-- **Steady-state zeroing of ACE (generation balance equivalence)**: in steady state,
`Δu_k = ΔP^L_k` for all areas
iff `Δf_k = 0` and `ΔNI_k = 0` for all areas. -/
theorem steadyState_zeroing_ace_iff_gen_balance :
    (∀ k, areaGenChange u uStar k = ΔPL k) ↔ (∀ k, Δf.ofLp k = 0 ∧ ΔNI.ofLp k = 0) := by
  have hred := steadyState_reduced_area_balance hbal hgov hfdl
  exact ⟨fun hgen ↦ steadyState_zero_of_weighted_sum (fun k ↦ areaFRC_pos (hD k) (hR k)) hsync hni
      fun k ↦ by linarith [hred k, hgen k],
    fun hzero k ↦ by obtain ⟨hf0, hni0⟩ := hzero k; rw [hred k, hf0, hni0]; ring⟩

/-- **Steady-state frequency formula**:
`Δf_k = β⁻¹ ∑ i, (Δu_i - ΔP^L_i)`. -/
theorem steadyState_freq_eq [NeZero N] (k : Fin N) :
    Δf.ofLp k = (totalFRC D_load R)⁻¹ * ∑ i : Fin N, (areaGenChange u uStar i - ΔPL i) := by
  have hred := steadyState_reduced_area_balance hbal hgov hfdl
  have hsum : ∑ i : Fin N, (areaGenChange u uStar i - ΔPL i) = totalFRC D_load R * Δf.ofLp k := by
    calc _ = (∑ i : Fin N, ΔNI.ofLp i) + ∑ i : Fin N, areaFRC D_load R i * Δf.ofLp i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by linarith [hred i]
      _ = totalFRC D_load R * Δf.ofLp k := by
            rw [hni, zero_add, totalFRC_def, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hsync i k]
  rw [hsum, inv_mul_cancel_left₀ (totalFRC_pos hD hR).ne']

/-- **Steady-state net interchange formula**:
`ΔNI_k = ((β - β_k) / β) (Δu_k - ΔP^L_k) - (β_k / β) ∑_{j ≠ k} (Δu_j - ΔP^L_j)`. -/
theorem steadyState_netInterchange_eq [NeZero N] (k : Fin N) :
    ΔNI.ofLp k =
      ((totalFRC D_load R - areaFRC D_load R k) / totalFRC D_load R) *
          (areaGenChange u uStar k - ΔPL k) -
        (areaFRC D_load R k / totalFRC D_load R) *
          ∑ j ∈ Finset.univ.erase k, (areaGenChange u uStar j - ΔPL j) := by
  have hred := steadyState_reduced_area_balance hbal hgov hfdl k
  have hfreq := steadyState_freq_eq hD hR hsync hni hbal hgov hfdl k
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ areaGenChange u uStar i - ΔPL i)
    (Finset.mem_univ k)] at hfreq
  have hβ : totalFRC D_load R ≠ 0 := (totalFRC_pos hD hR).ne'
  rw [show ΔNI.ofLp k = (areaGenChange u uStar k - ΔPL k) - areaFRC D_load R k * Δf.ofLp k by
    linarith, hfreq]
  field_simp [hβ]; ring

/-- **Steady-state area control error formula**:
`ACE_k = ((β + b_k - β_k) / β) (Δu_k - ΔP^L_k) + ((b_k - β_k) / β) ∑_{j ≠ k} (Δu_j - ΔP^L_j)`. -/
theorem steadyState_ace_eq [NeZero N] (k : Fin N) :
    areaControlError b Δf ΔNI k =
      ((totalFRC D_load R + b k - areaFRC D_load R k) / totalFRC D_load R) *
          (areaGenChange u uStar k - ΔPL k) +
        ((b k - areaFRC D_load R k) / totalFRC D_load R) *
          ∑ j ∈ Finset.univ.erase k, (areaGenChange u uStar j - ΔPL j) := by
  have hfreq := steadyState_freq_eq hD hR hsync hni hbal hgov hfdl k
  have hni_eq := steadyState_netInterchange_eq hD hR hsync hni hbal hgov hfdl k
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ areaGenChange u uStar i - ΔPL i)
    (Finset.mem_univ k)] at hfreq
  have hβ : totalFRC D_load R ≠ 0 := (totalFRC_pos hD hR).ne'
  rw [areaControlError_def, hni_eq, hfreq]; field_simp [hβ]; ring

/-- **Vectorized steady-state ACE identity**:
`-ACE = ℬ (Δu - ΔP^L)` where `ℬ = agcInterconnectionMatrix βv b`. -/
theorem steadyState_neg_ace_eq_mulVec [NeZero N] :
    -(fun k ↦ areaControlError b Δf ΔNI k) =
      agcInterconnectionMatrix (areaFRC D_load R) b *ᵥ
        (fun k ↦ areaGenChange u uStar k - ΔPL k) := by
  ext k
  have hace := steadyState_ace_eq (b := b) hD hR hsync hni hbal hgov hfdl k
  have hβ : totalFRC D_load R ≠ 0 := (totalFRC_pos hD hR).ne'
  rw [Pi.neg_apply, agcInterconnectionMatrix_def, add_mulVec, neg_mulVec, one_mulVec,
    vecMulVec_mulVec]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul,
    Pi.sub_apply, dotProduct, one_mul]
  rw [← totalFRC_def, hace, ← Finset.add_sum_erase Finset.univ
    (fun i ↦ areaGenChange u uStar i - ΔPL i) (Finset.mem_univ k)]
  field_simp [hβ]; ring

end SteadyStateFormulas

/-- **Diagonal stability of the AGC interconnection matrix `ℬ`**: for `βv > 0` and `b > 0`,
`ℬ = -I_N + β⁻¹ (βv - b) 1ᵀ` is diagonally stable (and hence nonsingular). -/
theorem isDiagonallyStable_agcInterconnectionMatrix [NeZero N]
    {βv : Fin N → ℝ} (hβv : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) :
    (agcInterconnectionMatrix βv b).IsDiagonallyStable := by
  rw [show agcInterconnectionMatrix βv b = -diagonal (fun _ : Fin N ↦ (1 : ℝ)) +
      vecMulVec ((∑ k, βv k)⁻¹ • (βv - b)) (fun _ ↦ 1) by rw [agcInterconnectionMatrix_def,
      diagonal_one],
    isDiagonallyStable_neg_diagonal_add_vecMulVec_iff (fun _ ↦ 1) _ (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_le_one)]
  have hsum_pos : 0 < ∑ k : Fin N, βv k :=
    Finset.sum_pos (fun k _ ↦ hβv k) Finset.univ_nonempty
  refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (g := fun k ↦ (∑ j, βv j)⁻¹ * βv k)
    fun k _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne'])
  simp only [inv_one, one_mul, mul_one, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  exact max_lt (mul_lt_mul_of_pos_left (sub_lt_self (βv k) (hb k)) (inv_pos.mpr hsum_pos))
    (mul_pos (inv_pos.mpr hsum_pos) (hβv k))

end SteadyStateAndLemma34

/-! ### 3. Saturation Response `φ_k`, Preimage `𝒫_k`, Unique Equilibrium, & Sector Bounds -/

section SaturationResponse

variable {N : ℕ} {m : Fin N → ℕ}
  (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
  (uMin uMax uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)))
  (α : ∀ k : Fin N, Fin (m k) → ℝ)

/-- `agcAreaResponse` is monotone in `s` when participation factors are nonnegative. -/
theorem monotone_agcAreaResponse (k : Fin N) (hα_nn : ∀ i ∈ agcGen k, 0 ≤ α k i) :
    Monotone (agcAreaResponse agcGen uMin uMax uStar α k) := fun _ _ hs ↦ by
  rw [agcAreaResponse_def, agcAreaResponse_def]
  exact Finset.sum_le_sum fun i hi ↦ sub_le_sub_right
    (monotone_sat _ _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (hα_nn i hi)))) _

/-- `agcAreaResponse` is 1-Lipschitz when participation factors are nonnegative and sum to `1`. -/
theorem abs_agcAreaResponse_sub_le (k : Fin N)
    (hα_nn : ∀ i ∈ agcGen k, 0 ≤ α k i) (hα_sum : ∑ i ∈ agcGen k, α k i = 1) (s₁ s₂ : ℝ) :
    |agcAreaResponse agcGen uMin uMax uStar α k s₁ -
        agcAreaResponse agcGen uMin uMax uStar α k s₂| ≤ |s₁ - s₂| := by
  rw [agcAreaResponse_def, agcAreaResponse_def, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ agcGen k, |sat (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩)
          (uStar.ofLp ⟨k, i⟩ + α k i * s₁) -
        sat (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩) (uStar.ofLp ⟨k, i⟩ + α k i * s₂)| := by
      simpa only [sub_sub_sub_cancel_right] using Finset.abs_sum_le_sum_abs _ (agcGen k)
    _ ≤ ∑ i ∈ agcGen k, α k i * |s₁ - s₂| := Finset.sum_le_sum fun i hi ↦ by
      have hlip := abs_sat_sub_sat_le (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩)
        (uStar.ofLp ⟨k, i⟩ + α k i * s₁) (uStar.ofLp ⟨k, i⟩ + α k i * s₂)
      rwa [show (uStar.ofLp ⟨k, i⟩ + α k i * s₁) - (uStar.ofLp ⟨k, i⟩ + α k i * s₂) =
        α k i * (s₁ - s₂) by ring, abs_mul, abs_of_nonneg (hα_nn i hi)] at hlip
    _ = |s₁ - s₂| := by rw [← Finset.sum_mul, hα_sum, one_mul]

/-- `agcAreaResponse` is continuous in `s`. -/
theorem continuous_agcAreaResponse (k : Fin N) :
    Continuous (agcAreaResponse agcGen uMin uMax uStar α k) := by
  unfold agcAreaResponse
  refine Finset.cons_induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s _ ih ↦ ?_) (agcGen k)
  simp only [Finset.sum_cons]
  exact (((continuous_sat _ _).comp (continuous_const.add
    (continuous_const.mul continuous_id))).sub continuous_const).add ih

/-- `agcAreaResponse` lies in `[agcFeasibleLower, agcFeasibleUpper]`. -/
theorem agcAreaResponse_mem_Icc (k : Fin N)
    (hbounds : ∀ i ∈ agcGen k, uMin.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩) (s : ℝ) :
    agcAreaResponse agcGen uMin uMax uStar α k s ∈
      Set.Icc (agcFeasibleLower agcGen uMin uStar k) (agcFeasibleUpper agcGen uMax uStar k) := by
  rw [agcAreaResponse_def, agcFeasibleLower_def, agcFeasibleUpper_def]
  exact ⟨Finset.sum_le_sum fun i hi ↦ sub_le_sub_right (sat_mem_Icc (hbounds i hi) _).1 _,
    Finset.sum_le_sum fun i hi ↦ sub_le_sub_right (sat_mem_Icc (hbounds i hi) _).2 _⟩

/-- Below the lower saturation threshold `P_lo`, `φ_k(s) = C_lo`. -/
theorem agcAreaResponse_eq_feasibleLower_of_le (k : Fin N) (hne : (agcGen k).Nonempty)
    (hα_pos : ∀ i ∈ agcGen k, 0 < α k i) {s : ℝ}
    (hs : s ≤ (agcGen k).inf' hne fun i ↦ (uMin.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i) :
    agcAreaResponse agcGen uMin uMax uStar α k s = agcFeasibleLower agcGen uMin uStar k := by
  rw [agcAreaResponse_def, agcFeasibleLower_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hmul := (le_div_iff₀ (hα_pos i hi)).mp (hs.trans (Finset.inf'_le _ hi))
  rw [sat_eq_lo_of_le (by linarith)]

/-- Above the upper saturation threshold `P_hi`, `φ_k(s) = C_hi`. -/
theorem agcAreaResponse_eq_feasibleUpper_of_ge (k : Fin N) (hne : (agcGen k).Nonempty)
    (hbounds : ∀ i ∈ agcGen k, uMin.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩)
    (hα_pos : ∀ i ∈ agcGen k, 0 < α k i) {s : ℝ}
    (hs : ((agcGen k).sup' hne fun i ↦ (uMax.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i) ≤ s) :
    agcAreaResponse agcGen uMin uMax uStar α k s = agcFeasibleUpper agcGen uMax uStar k := by
  rw [agcAreaResponse_def, agcFeasibleUpper_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hmul := (div_le_iff₀ (hα_pos i hi)).mp
    ((Finset.le_sup' (fun j ↦ (uMax.ofLp ⟨k, j⟩ - uStar.ofLp ⟨k, j⟩) / α k j) hi).trans hs)
  rw [sat_eq_hi_of_ge (hbounds i hi) (by linarith)]

private lemma exists_active_gen_on_interval (k : Fin N) (hne : (agcGen k).Nonempty)
    (huStar : ∀ i ∈ agcGen k,
      uMin.ofLp ⟨k, i⟩ ≤ uStar.ofLp ⟨k, i⟩ ∧ uStar.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩)
    (hα_pos : ∀ i ∈ agcGen k, 0 < α k i) {s : ℝ}
    (hs : s ∈ Set.Ioo
      ((agcGen k).inf' hne fun i ↦ (uMin.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i)
      ((agcGen k).sup' hne fun i ↦ (uMax.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i)) :
    (∃ i ∈ agcGen k, uMin.ofLp ⟨k, i⟩ ≤ uStar.ofLp ⟨k, i⟩ + α k i * s ∧
        uStar.ofLp ⟨k, i⟩ + α k i * s < uMax.ofLp ⟨k, i⟩) ∧
      (∃ i ∈ agcGen k, uMin.ofLp ⟨k, i⟩ < uStar.ofLp ⟨k, i⟩ + α k i * s ∧
        uStar.ofLp ⟨k, i⟩ + α k i * s ≤ uMax.ofLp ⟨k, i⟩) := by
  obtain ⟨iH, hiH, hHlt⟩ := (Finset.lt_sup'_iff hne).mp hs.2
  obtain ⟨iL, hiL, hLgt⟩ := (Finset.inf'_lt_iff hne).mp hs.1
  have hhi : uStar.ofLp ⟨k, iH⟩ + α k iH * s < uMax.ofLp ⟨k, iH⟩ := by
    linarith [(lt_div_iff₀ (hα_pos iH hiH)).mp hHlt]
  have hlo : uMin.ofLp ⟨k, iL⟩ < uStar.ofLp ⟨k, iL⟩ + α k iL * s := by
    linarith [(div_lt_iff₀ (hα_pos iL hiL)).mp hLgt]
  constructor
  · by_cases hs0 : 0 ≤ s
    · exact ⟨iH, hiH, by nlinarith [(huStar iH hiH).1, hα_pos iH hiH], hhi⟩
    · exact ⟨iL, hiL, hlo.le, by nlinarith [(huStar iL hiL).2, hα_pos iL hiL]⟩
  · by_cases hs0 : s ≤ 0
    · exact ⟨iL, hiL, hlo, by nlinarith [(huStar iL hiL).2, hα_pos iL hiL]⟩
    · exact ⟨iH, hiH, by nlinarith [(huStar iH hiH).1, hα_pos iH hiH], hhi.le⟩

/-- **Exact preimage characterization (`𝒫_k = φ_k⁻¹(𝒞_k)`)**: when `uMin ≤ uStar ≤ uMax` and
`α_{k,i} > 0`, `φ_k(s) ∈ (C_lo, C_hi)` iff `s ∈ (P_lo, P_hi)`. -/
theorem agcAreaResponse_mem_Ioo_iff (k : Fin N) (hne : (agcGen k).Nonempty)
    (huStar : ∀ i ∈ agcGen k,
      uMin.ofLp ⟨k, i⟩ ≤ uStar.ofLp ⟨k, i⟩ ∧ uStar.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩)
    (hα_pos : ∀ i ∈ agcGen k, 0 < α k i) (s : ℝ) :
    agcAreaResponse agcGen uMin uMax uStar α k s ∈
        Set.Ioo (agcFeasibleLower agcGen uMin uStar k) (agcFeasibleUpper agcGen uMax uStar k) ↔
      s ∈ Set.Ioo
        ((agcGen k).inf' hne fun i ↦ (uMin.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i)
        ((agcGen k).sup' hne fun i ↦ (uMax.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i) := by
  have hbounds : ∀ i ∈ agcGen k, uMin.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩ :=
    fun i hi ↦ (huStar i hi).1.trans (huStar i hi).2
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨lt_of_not_ge fun hle ↦ lt_irrefl _ (by
      rwa [agcAreaResponse_eq_feasibleLower_of_le agcGen uMin uMax uStar α k hne hα_pos hle]
        at hlo),
    lt_of_not_ge fun hge ↦ lt_irrefl _ (by
      rwa [agcAreaResponse_eq_feasibleUpper_of_ge agcGen uMin uMax uStar α k hne hbounds hα_pos hge]
        at hhi)⟩, fun hs ↦ ?_⟩
  obtain ⟨⟨iR, hiR, hRlo, hRhi⟩, ⟨iL, hiL, hLlo, hLhi⟩⟩ :=
    exists_active_gen_on_interval agcGen uMin uMax uStar α k hne huStar hα_pos hs
  rw [agcAreaResponse_def, agcFeasibleLower_def, agcFeasibleUpper_def]
  exact ⟨Finset.sum_lt_sum (fun i hi ↦ sub_le_sub_right (sat_mem_Icc (hbounds i hi) _).1 _)
      ⟨iL, hiL, sub_lt_sub_right (by rw [sat_eq_of_mem_Icc ⟨hLlo.le, hLhi⟩]; exact hLlo) _⟩,
    Finset.sum_lt_sum (fun i hi ↦ sub_le_sub_right (sat_mem_Icc (hbounds i hi) _).2 _)
      ⟨iR, hiR, sub_lt_sub_right (by rw [sat_eq_of_mem_Icc ⟨hRlo, hRhi.le⟩]; exact hRhi) _⟩⟩

/-- **Strict monotonicity of `φ_k` on `𝒫_k`**: when `uMin ≤ uStar ≤ uMax` and `α_{k,i} > 0`,
`agcAreaResponse` is strictly increasing on `(P_lo, P_hi)`. -/
theorem strictMonoOn_agcAreaResponse (k : Fin N) (hne : (agcGen k).Nonempty)
    (huStar : ∀ i ∈ agcGen k,
      uMin.ofLp ⟨k, i⟩ ≤ uStar.ofLp ⟨k, i⟩ ∧ uStar.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩)
    (hα_pos : ∀ i ∈ agcGen k, 0 < α k i) :
    StrictMonoOn (agcAreaResponse agcGen uMin uMax uStar α k)
      (Set.Ioo
        ((agcGen k).inf' hne fun i ↦ (uMin.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i)
        ((agcGen k).sup' hne fun i ↦ (uMax.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i)) := by
  intro s₁ hs₁ s₂ _ hlt
  obtain ⟨⟨i₀, hi₀, hlo, hhi⟩, _⟩ :=
    exists_active_gen_on_interval agcGen uMin uMax uStar α k hne huStar hα_pos hs₁
  rw [agcAreaResponse_def, agcAreaResponse_def]
  refine Finset.sum_lt_sum (fun i hi ↦ sub_le_sub_right (monotone_sat _ _
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlt.le (hα_pos i hi).le))) _)
    ⟨i₀, hi₀, sub_lt_sub_right ?_ _⟩
  rw [sat_eq_of_mem_Icc ⟨hlo, hhi.le⟩]
  have hinc := add_lt_add_of_le_of_lt (le_refl (uStar.ofLp ⟨k, i₀⟩))
    (mul_lt_mul_of_pos_left hlt (hα_pos i₀ hi₀))
  rcases lt_or_ge (uStar.ofLp ⟨k, i₀⟩ + α k i₀ * s₂) (uMax.ofLp ⟨k, i₀⟩) with h2 | h2
  · rw [sat_eq_of_mem_Icc ⟨hlo.trans hinc.le, h2.le⟩]; exact hinc
  · rw [sat_eq_hi_of_ge ((huStar i₀ hi₀).1.trans (huStar i₀ hi₀).2) h2]; exact hhi

/-- **Unique area AGC equilibrium under strict local feasibility**: for `ΔP^L_k ∈ (C_lo, C_hi)`,
`uMin ≤ uStar ≤ uMax`,
and `α_{k,i} > 0` with nonempty `agcGen k`, `φ_k(η̄_k) = ΔP^L_k` has a unique solution in `𝒫_k`. -/
theorem existsUnique_agcAreaResponse_eq (k : Fin N) (hne : (agcGen k).Nonempty)
    (huStar : ∀ i ∈ agcGen k,
      uMin.ofLp ⟨k, i⟩ ≤ uStar.ofLp ⟨k, i⟩ ∧ uStar.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩)
    (hα_pos : ∀ i ∈ agcGen k, 0 < α k i) {ΔPL_k : ℝ}
    (hfeas : agcFeasibleLower agcGen uMin uStar k < ΔPL_k ∧
      ΔPL_k < agcFeasibleUpper agcGen uMax uStar k) :
    (∃! ηBar_k : ℝ, agcAreaResponse agcGen uMin uMax uStar α k ηBar_k = ΔPL_k) ∧
      ∀ ηBar_k : ℝ, agcAreaResponse agcGen uMin uMax uStar α k ηBar_k = ΔPL_k →
        ηBar_k ∈ Set.Ioo
          ((agcGen k).inf' hne fun i ↦ (uMin.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i)
          ((agcGen k).sup' hne fun i ↦ (uMax.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i) := by
  let pLo := (agcGen k).inf' hne fun i ↦ (uMin.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i
  let pHi := (agcGen k).sup' hne fun i ↦ (uMax.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i
  have hbounds : ∀ i ∈ agcGen k, uMin.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩ :=
    fun i hi ↦ (huStar i hi).1.trans (huStar i hi).2
  have hmem : ∀ s : ℝ, agcAreaResponse agcGen uMin uMax uStar α k s = ΔPL_k → s ∈ Set.Ioo pLo pHi :=
    fun s hs ↦ (agcAreaResponse_mem_Ioo_iff agcGen uMin uMax uStar α k hne huStar hα_pos s).mp
      (hs.symm ▸ hfeas)
  have hpLo_le : pLo ≤ pHi := by
    obtain ⟨i, hi⟩ := hne
    exact (Finset.inf'_le _ hi).trans ((div_le_div_of_nonneg_right
      (sub_le_sub_right (hbounds i hi) _) (hα_pos i hi).le).trans
      (Finset.le_sup' (fun j ↦ (uMax.ofLp ⟨k, j⟩ - uStar.ofLp ⟨k, j⟩) / α k j) hi))
  obtain ⟨η₀, _, hη₀⟩ := intermediate_value_Icc hpLo_le
    (continuous_agcAreaResponse agcGen uMin uMax uStar α k).continuousOn
    (by
      rw [agcAreaResponse_eq_feasibleLower_of_le agcGen uMin uMax uStar α k hne hα_pos le_rfl,
        agcAreaResponse_eq_feasibleUpper_of_ge agcGen uMin uMax uStar α k hne hbounds hα_pos le_rfl]
      exact ⟨hfeas.1.le, hfeas.2.le⟩)
  exact ⟨⟨η₀, hη₀, fun s hs ↦ (strictMonoOn_agcAreaResponse agcGen uMin uMax uStar α k hne huStar
    hα_pos).injOn (hmem s hs) (hmem η₀ hη₀) (hs.trans hη₀.symm)⟩, hmem⟩

/-- **Unique equilibrium of the reduced AGC dynamics**: because
`ℬ` is diagonally stable (hence invertible) and each `φ_k` is strictly increasing on `𝒫_k`, the
reduced AGC ODE admits a unique equilibrium `ηBar` satisfying `φ_k(ηBar_k) = ΔP^L_k`. -/
theorem existsUnique_agcReduced_equilibrium [NeZero N] {βv b τ ΔPL : Fin N → ℝ}
    (hβv : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) (hτ : ∀ k, 0 < τ k)
    (hne : ∀ k, (agcGen k).Nonempty)
    (huStar : ∀ k, ∀ i ∈ agcGen k,
      uMin.ofLp ⟨k, i⟩ ≤ uStar.ofLp ⟨k, i⟩ ∧ uStar.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩)
    (hα_pos : ∀ k, ∀ i ∈ agcGen k, 0 < α k i)
    (hfeas : ∀ k, agcFeasibleLower agcGen uMin uStar k < ΔPL k ∧
      ΔPL k < agcFeasibleUpper agcGen uMax uStar k) :
    ∃! ηBar : EuclideanSpace ℝ (Fin N),
      (WithLp.toLp 2 fun k ↦
        (τ k)⁻¹ * (agcInterconnectionMatrix βv b *ᵥ
          fun j ↦ agcAreaResponse agcGen uMin uMax uStar α j (ηBar.ofLp j) - ΔPL j) k) = 0 := by
  choose ηBar_fun hη_sol hη_uniq using fun k ↦
    (existsUnique_agcAreaResponse_eq agcGen uMin uMax uStar α k (hne k) (huStar k) (hα_pos k)
      (hfeas k)).1
  refine ⟨WithLp.toLp 2 ηBar_fun, ?_, fun η hη ↦ ?_⟩
  · ext k; simp [show (fun j ↦ agcAreaResponse agcGen uMin uMax uStar α j (ηBar_fun j) - ΔPL j) = 0
      from funext fun j ↦ sub_eq_zero.mpr (hη_sol j)]
  · have hvec0 := eq_zero_of_mulVec_eq_zero
      (isDiagonallyStable_agcInterconnectionMatrix hβv hb).det_ne_zero (by
        ext k
        have hk := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp k) hη
        simp only [PiLp.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left (inv_ne_zero (hτ k).ne'))
    ext k; exact hη_uniq k (η.ofLp k) (sub_eq_zero.mp (congrFun hvec0 k))

/-- **Local sector bounds around `η̄_k ∈ 𝒫_k`**: around any interior point `η̄_k ∈ (P_lo, P_hi)`,
there exist `ℓ > 0` and `r > 0` such that on `[η̄_k - r, η̄_k + r]`,
`ℓ (s - η̄_k)^2 ≤ (s - η̄_k)(φ_k(s) - φ_k(η̄_k)) ≤ (s - η̄_k)^2` and
`ℓ |s - η̄_k| ≤ |φ_k(s) - φ_k(η̄_k)|`. -/
theorem exists_sector_bounds_agcAreaResponse (k : Fin N) (hne : (agcGen k).Nonempty)
    (huStar : ∀ i ∈ agcGen k,
      uMin.ofLp ⟨k, i⟩ ≤ uStar.ofLp ⟨k, i⟩ ∧ uStar.ofLp ⟨k, i⟩ ≤ uMax.ofLp ⟨k, i⟩)
    (hα_pos : ∀ i ∈ agcGen k, 0 < α k i) (hα_sum : ∑ i ∈ agcGen k, α k i = 1) {ηBar_k : ℝ}
    (hη : ηBar_k ∈ Set.Ioo
      ((agcGen k).inf' hne fun i ↦ (uMin.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i)
      ((agcGen k).sup' hne fun i ↦ (uMax.ofLp ⟨k, i⟩ - uStar.ofLp ⟨k, i⟩) / α k i)) :
    ∃ ℓ > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ s ∈ Set.Icc (ηBar_k - r) (ηBar_k + r),
        ℓ * (s - ηBar_k) ^ 2 ≤
          (s - ηBar_k) * (agcAreaResponse agcGen uMin uMax uStar α k s -
            agcAreaResponse agcGen uMin uMax uStar α k ηBar_k) ∧
        (s - ηBar_k) * (agcAreaResponse agcGen uMin uMax uStar α k s -
            agcAreaResponse agcGen uMin uMax uStar α k ηBar_k) ≤ (s - ηBar_k) ^ 2 ∧
        ℓ * |s - ηBar_k| ≤
          |agcAreaResponse agcGen uMin uMax uStar α k s -
            agcAreaResponse agcGen uMin uMax uStar α k ηBar_k| := by
  obtain ⟨⟨iR, hiR, hRlo, hRhi⟩, ⟨iL, hiL, hLlo, hLhi⟩⟩ :=
    exists_active_gen_on_interval agcGen uMin uMax uStar α k hne huStar hα_pos hη
  let rR : ℝ := (uMax.ofLp ⟨k, iR⟩ - (uStar.ofLp ⟨k, iR⟩ + α k iR * ηBar_k)) / α k iR
  let rL : ℝ := ((uStar.ofLp ⟨k, iL⟩ + α k iL * ηBar_k) - uMin.ofLp ⟨k, iL⟩) / α k iL
  have hα_nn : ∀ i ∈ agcGen k, 0 ≤ α k i := fun i hi ↦ (hα_pos i hi).le
  refine ⟨min (α k iR) (α k iL), lt_min (hα_pos iR hiR) (hα_pos iL hiL), min rR rL,
    lt_min (div_pos (sub_pos.mpr hRhi) (hα_pos iR hiR))
      (div_pos (sub_pos.mpr hLlo) (hα_pos iL hiL)), fun s hs ↦ ?_⟩
  have hmono := monotone_agcAreaResponse agcGen uMin uMax uStar α k hα_nn
  have hlip := abs_agcAreaResponse_sub_le agcGen uMin uMax uStar α k hα_nn hα_sum s ηBar_k
  have hdiff_ge : ∀ {a b : ℝ} {i₀ : Fin (m k)}, a ≤ b → i₀ ∈ agcGen k →
      uMin.ofLp ⟨k, i₀⟩ ≤ uStar.ofLp ⟨k, i₀⟩ + α k i₀ * a →
      uStar.ofLp ⟨k, i₀⟩ + α k i₀ * b ≤ uMax.ofLp ⟨k, i₀⟩ →
      α k i₀ * (b - a) ≤ agcAreaResponse agcGen uMin uMax uStar α k b -
          agcAreaResponse agcGen uMin uMax uStar α k a := fun {a b i₀} hab hi₀ ha hb ↦ by
    rw [agcAreaResponse_def, agcAreaResponse_def, ← Finset.sum_sub_distrib]
    have hsingle := Finset.single_le_sum (f := fun i ↦
        sat (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩) (uStar.ofLp ⟨k, i⟩ + α k i * b) -
        sat (uMin.ofLp ⟨k, i⟩) (uMax.ofLp ⟨k, i⟩) (uStar.ofLp ⟨k, i⟩ + α k i * a))
      (fun i hi ↦ sub_nonneg.mpr (monotone_sat _ _
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (hα_pos i hi).le)))) hi₀
    have hab_mul := mul_le_mul_of_nonneg_left hab (hα_pos i₀ hi₀).le
    rw [sat_eq_of_mem_Icc ⟨ha.trans (by linarith), hb⟩,
      sat_eq_of_mem_Icc ⟨ha, (by linarith : uStar.ofLp ⟨k, i₀⟩ + α k i₀ * a ≤ _).trans hb⟩]
      at hsingle
    simpa only [sub_sub_sub_cancel_right] using (show α k i₀ * (b - a) ≤ _ by linarith)
  have hlow_abs : min (α k iR) (α k iL) * |s - ηBar_k| ≤
      |agcAreaResponse agcGen uMin uMax uStar α k s -
        agcAreaResponse agcGen uMin uMax uStar α k ηBar_k| := by
    rcases le_total ηBar_k s with hge | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr (hmono hge))]
      have hmul := (le_div_iff₀ (hα_pos iR hiR)).mp
        (show s - ηBar_k ≤ rR by linarith [hs.2, min_le_left rR rL])
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hge)).trans
        (hdiff_ge hge hiR hRlo (by linarith))
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr (hmono hle))]
      have hmul := (le_div_iff₀ (hα_pos iL hiL)).mp
        (show ηBar_k - s ≤ rL by linarith [hs.1, min_le_right rR rL])
      linarith [(mul_le_mul_of_nonneg_right (min_le_right (α k iR) (α k iL))
        (sub_nonneg.mpr hle)).trans (hdiff_ge hle hiL (by linarith) hLhi)]
  have hprod_eq : (s - ηBar_k) * (agcAreaResponse agcGen uMin uMax uStar α k s -
        agcAreaResponse agcGen uMin uMax uStar α k ηBar_k) =
      |s - ηBar_k| * |agcAreaResponse agcGen uMin uMax uStar α k s -
        agcAreaResponse agcGen uMin uMax uStar α k ηBar_k| := by
    rw [← abs_mul, abs_of_nonneg]
    rcases le_total ηBar_k s with hge | hle
    · exact mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr (hmono hge))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hmono hle))
  refine ⟨?_, ?_, hlow_abs⟩
  · rw [hprod_eq, show min (α k iR) (α k iL) * (s - ηBar_k) ^ 2 =
      |s - ηBar_k| * (min (α k iR) (α k iL) * |s - ηBar_k|) by rw [← sq_abs]; ring]
    exact mul_le_mul_of_nonneg_left hlow_abs (abs_nonneg _)
  · rw [hprod_eq]
    exact (mul_le_mul_of_nonneg_left hlip (abs_nonneg _)).trans_eq (by rw [← sq, sq_abs])

/-- **Counterexample when nonnegative participation factors allow `α_{k,i} = 0`**: with one area,
two participating generators having bounds `[-1, 1]`, base `u* = 0`, participation factors
`α = ![1, 0]` (nonnegative and summing to `1`), and strictly feasible disturbance
`ΔP^L = 3 / 2 ∈ (-2, 2)`, no `η ∈ ℝ` satisfies `φ_0(η) = 3 / 2`. -/
theorem agc_zero_participation_no_equilibrium_counterexample :
    let m : Fin 1 → ℕ := ![2]
    let agcGen : ∀ k : Fin 1, Finset (Fin (m k)) := fun _ ↦ Finset.univ
    let uMin : EuclideanSpace ℝ (Σ k : Fin 1, Fin (m k)) := WithLp.toLp 2 fun _ ↦ -1
    let uStar : EuclideanSpace ℝ (Σ k : Fin 1, Fin (m k)) := WithLp.toLp 2 fun _ ↦ 0
    let uMax : EuclideanSpace ℝ (Σ k : Fin 1, Fin (m k)) := WithLp.toLp 2 fun _ ↦ 1
    let α : ∀ k : Fin 1, Fin (m k) → ℝ := fun k ↦ match k with | 0 => ![1, 0]
    (∀ p, uMin.ofLp p ≤ uStar.ofLp p ∧ uStar.ofLp p ≤ uMax.ofLp p) ∧
      (∀ k, ∀ i ∈ agcGen k, 0 ≤ α k i) ∧ (∀ k, ∑ i ∈ agcGen k, α k i = 1) ∧
      agcFeasibleLower agcGen uMin uStar 0 < (3 / 2 : ℝ) ∧
      (3 / 2 : ℝ) < agcFeasibleUpper agcGen uMax uStar 0 ∧
      ∀ s : ℝ, agcAreaResponse agcGen uMin uMax uStar α 0 s ≠ (3 / 2 : ℝ) := by
  intro m agcGen uMin uStar uMax α
  refine ⟨fun p ↦ by simp [uMin, uStar, uMax], ?_, ?_, ?_, ?_, ?_⟩
  · intro k i _; fin_cases k; rcases i with ⟨_ | _ | n, hn⟩
    · change 0 ≤ (![1, 0] : Fin 2 → ℝ) 0; norm_num
    · change 0 ≤ (![1, 0] : Fin 2 → ℝ) 1; norm_num
    · exact absurd hn (by change ¬ (n + 2 < 2); omega)
  · intro k; fin_cases k; change ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i = 1; simp [Fin.sum_univ_two]
  · rw [agcFeasibleLower_def]; change ∑ i : Fin 2, ((-1 : ℝ) - 0) < 3 / 2; simp; norm_num
  · rw [agcFeasibleUpper_def]; change (3 / 2 : ℝ) < ∑ i : Fin 2, ((1 : ℝ) - 0); simp; norm_num
  · intro s; rw [agcAreaResponse_def]
    have hsum : ∑ i ∈ agcGen 0, (sat (uMin.ofLp ⟨0, i⟩) (uMax.ofLp ⟨0, i⟩)
          (uStar.ofLp ⟨0, i⟩ + α 0 i * s) - uStar.ofLp ⟨0, i⟩) = sat (-1) 1 s := by
      change ∑ i : Fin 2, (sat (-1 : ℝ) 1 (0 + (![1, 0] : Fin 2 → ℝ) i * s) - 0) = sat (-1) 1 s
      rw [Fin.sum_univ_two]; simp [sat_eq_of_mem_Icc (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)]
    rw [hsum]; linarith [(sat_mem_Icc (show (-1 : ℝ) ≤ 1 by norm_num) s).2]

end SaturationResponse

/-! ### 4. Popov Lyapunov Function `V` and Reduced AGC Exponential Stability -/

section PopovLyapunov

variable {N : ℕ}

/-- **Popov Lyapunov function**:
`V(η) = ∑ k, d_k τ_k ∫_{η̄_k}^{η_k} (φ_k(ξ) - φ_k(η̄_k)) dξ`. -/
noncomputable def agcPopovLyapunov (d τ : Fin N → ℝ) (φ : Fin N → ℝ → ℝ)
    (ηBar η : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ k : Fin N, d k * τ k * ∫ ξ in ηBar.ofLp k..η.ofLp k, (φ k ξ - φ k (ηBar.ofLp k))

/-- Definitional expansion of `agcPopovLyapunov`. -/
theorem agcPopovLyapunov_def (d τ : Fin N → ℝ) (φ : Fin N → ℝ → ℝ)
    (ηBar η : EuclideanSpace ℝ (Fin N)) :
    agcPopovLyapunov d τ φ ηBar η = ∑ k : Fin N, d k * τ k *
      ∫ ξ in ηBar.ofLp k..η.ofLp k, (φ k ξ - φ k (ηBar.ofLp k)) := by rfl

/-- `agcPopovLyapunov` vanishes at the equilibrium `ηBar`. -/
theorem agcPopovLyapunov_self (d τ : Fin N → ℝ) (φ : Fin N → ℝ → ℝ)
    (ηBar : EuclideanSpace ℝ (Fin N)) : agcPopovLyapunov d τ φ ηBar ηBar = 0 := by
  simp [agcPopovLyapunov_def]

/-- Explicit Fréchet derivative functional of `agcPopovLyapunov` at `η`. -/
noncomputable def agcPopovLyapunovDeriv (d τ : Fin N → ℝ) (φ : Fin N → ℝ → ℝ)
    (ηBar η : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  ∑ k : Fin N, (d k * τ k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k))) • EuclideanSpace.proj (𝕜 := ℝ) k

/-- Evaluation of `agcPopovLyapunovDeriv` on a tangent vector `v`. -/
theorem agcPopovLyapunovDeriv_apply (d τ : Fin N → ℝ) (φ : Fin N → ℝ → ℝ)
    (ηBar η v : EuclideanSpace ℝ (Fin N)) :
    agcPopovLyapunovDeriv d τ φ ηBar η v =
      ∑ k : Fin N, d k * τ k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k)) * v.ofLp k := by
  simp [agcPopovLyapunovDeriv, mul_assoc]

/-- Evaluating `agcPopovLyapunovDeriv` on a `τ⁻¹`-scaled vector cancels `τ_k` identically. -/
theorem agcPopovLyapunovDeriv_apply_inv_mul {d τ : Fin N → ℝ} (hτ : ∀ k, τ k ≠ 0)
    (φ : Fin N → ℝ → ℝ) (ηBar η : EuclideanSpace ℝ (Fin N)) (w : Fin N → ℝ) :
    agcPopovLyapunovDeriv d τ φ ηBar η (WithLp.toLp 2 fun k ↦ (τ k)⁻¹ * w k) =
      ∑ k : Fin N, d k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k)) * w k := by
  rw [agcPopovLyapunovDeriv_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by have hτk := hτ k; field_simp [hτk]

/-- **Fréchet differentiability of the Popov Lyapunov function**: whenever each `φ_k` is
continuous, `agcPopovLyapunov` has Fréchet derivative `agcPopovLyapunovDeriv` everywhere. -/
theorem hasFDerivAt_agcPopovLyapunov (d τ : Fin N → ℝ) (φ : Fin N → ℝ → ℝ)
    (hφ : ∀ k, Continuous (φ k)) (ηBar η : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (agcPopovLyapunov d τ φ ηBar) (agcPopovLyapunovDeriv d τ φ ηBar η) η := by
  refine HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ ?_
  have hcont : Continuous fun ξ : ℝ ↦ φ k ξ - φ k (ηBar.ofLp k) := (hφ k).sub continuous_const
  have hscalar := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt (a := ηBar.ofLp k) (b := η.ofLp k)
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) η := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hcomp : HasFDerivAt ((fun s : ℝ ↦ d k * τ k *
        ∫ ξ in ηBar.ofLp k..s, (φ k ξ - φ k (ηBar.ofLp k))) ∘
      fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp k)
      ((d k * τ k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k))) • EuclideanSpace.proj (𝕜 := ℝ) k) η :=
    (hscalar.const_mul (d k * τ k)).comp_hasFDerivAt η hproj
  exact hcomp

private lemma intervalIntegral_sector_bounds {f : ℝ → ℝ} {a s ℓ L : ℝ}
    (hf : Continuous f) (hfa : f a = 0)
    (hsec : ∀ ξ ∈ Set.uIcc a s,
      ℓ * (ξ - a) ^ 2 ≤ (ξ - a) * f ξ ∧ (ξ - a) * f ξ ≤ L * (ξ - a) ^ 2) :
    (ℓ / 2) * (s - a) ^ 2 ≤ ∫ ξ in a..s, f ξ ∧ (∫ ξ in a..s, f ξ) ≤ (L / 2) * (s - a) ^ 2 := by
  have hint_f : IntervalIntegrable f MeasureTheory.volume a s := hf.intervalIntegrable a s
  have hint_lin (c : ℝ) : IntervalIntegrable (fun ξ ↦ c * (ξ - a)) MeasureTheory.volume a s :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a s
  have heval (c : ℝ) : ∫ ξ in a..s, c * (ξ - a) = (c / 2) * (s - a) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ by
      convert (by simpa using ((hasDerivAt_id ξ).sub_const a).fun_pow 2 :
        HasDerivAt (fun x ↦ (x - a) ^ 2) (2 * (ξ - a)) ξ).const_mul (c / 2) using 1; ring)
      (hint_lin c)]; ring
  rw [← heval ℓ, ← heval L]
  rcases le_total a s with hle | hge
  · have hpt (ξ : ℝ) (hξ : ξ ∈ Set.Icc a s) : ℓ * (ξ - a) ≤ f ξ ∧ f ξ ≤ L * (ξ - a) := by
      rcases eq_or_lt_of_le hξ.1 with rfl | hlt
      · simp [hfa]
      · obtain ⟨h1, h2⟩ := hsec ξ (by rwa [Set.uIcc_of_le hle])
        exact ⟨by nlinarith [sub_pos.mpr hlt], by nlinarith [sub_pos.mpr hlt]⟩
    exact ⟨intervalIntegral.integral_mono_on hle (hint_lin ℓ) hint_f fun ξ hξ ↦ (hpt ξ hξ).1,
      intervalIntegral.integral_mono_on hle hint_f (hint_lin L) fun ξ hξ ↦ (hpt ξ hξ).2⟩
  · simp only [intervalIntegral.integral_symm s a, ← intervalIntegral.integral_neg]
    have hpt (ξ : ℝ) (hξ : ξ ∈ Set.Icc s a) : -(ℓ * (ξ - a)) ≤ -f ξ ∧ -f ξ ≤ -(L * (ξ - a)) := by
      rcases eq_or_lt_of_le hξ.2 with rfl | hlt
      · simp [hfa]
      · obtain ⟨h1, h2⟩ := hsec ξ (by rwa [Set.uIcc_of_ge hge])
        exact ⟨by nlinarith [sub_neg.mpr hlt], by nlinarith [sub_neg.mpr hlt]⟩
    exact ⟨intervalIntegral.integral_mono_on hge (hint_lin ℓ).symm.neg hint_f.symm.neg
        fun ξ hξ ↦ (hpt ξ hξ).1,
      intervalIntegral.integral_mono_on hge hint_f.symm.neg (hint_lin L).symm.neg
        fun ξ hξ ↦ (hpt ξ hξ).2⟩

private lemma coord_mem_Icc_of_mem_ball {ηBar η : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hη : η ∈ Metric.ball ηBar r) (k : Fin N) :
    η.ofLp k ∈ Set.Icc (ηBar.ofLp k - r) (ηBar.ofLp k + r) := by
  rw [Metric.mem_ball, dist_eq_norm] at hη
  have := abs_le.mp (show |η.ofLp k - ηBar.ofLp k| ≤ r by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (η - ηBar) k).trans hη.le)
  constructor <;> linarith

/-- **Quadratic sandwich bounds for `agcPopovLyapunov`**: under
local sector bounds `[ℓ, L]` on `Metric.ball ηBar r`, `V` satisfies explicit quadratic bounds
`c₅ ‖η - ηBar‖² ≤ V(η) ≤ c₆ ‖η - ηBar‖²` with `c₅, c₆ > 0`. -/
theorem agcPopovLyapunov_quadratic_bounds [NeZero N]
    {d τ : Fin N → ℝ} {φ : Fin N → ℝ → ℝ} {ηBar : EuclideanSpace ℝ (Fin N)} {ℓ L r : ℝ}
    (hd : ∀ k, 0 < d k) (hτ : ∀ k, 0 < τ k) (hℓ : 0 < ℓ) (hL : 0 < L)
    (hφ : ∀ k, Continuous (φ k))
    (hsec : ∀ k, ∀ s ∈ Set.Icc (ηBar.ofLp k - r) (ηBar.ofLp k + r),
      ℓ * (s - ηBar.ofLp k) ^ 2 ≤ (s - ηBar.ofLp k) * (φ k s - φ k (ηBar.ofLp k)) ∧
      (s - ηBar.ofLp k) * (φ k s - φ k (ηBar.ofLp k)) ≤ L * (s - ηBar.ofLp k) ^ 2) :
    let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k ↦ d k * τ k
    let wMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k * τ k
    0 < (wMin * ℓ) / 2 ∧ 0 < (wMax * L) / 2 ∧
      ∀ η ∈ Metric.ball ηBar r,
        ((wMin * ℓ) / 2) * ‖η - ηBar‖ ^ 2 ≤ agcPopovLyapunov d τ φ ηBar η ∧
          agcPopovLyapunov d τ φ ηBar η ≤ ((wMax * L) / 2) * ‖η - ηBar‖ ^ 2 := by
  intro wMin wMax
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun k _ ↦ mul_pos (hd k) (hτ k)
  have hwMax_pos : 0 < wMax := (Finset.lt_sup'_iff Finset.univ_nonempty).mpr
    ⟨0, Finset.mem_univ 0, mul_pos (hd 0) (hτ 0)⟩
  refine ⟨by positivity, by positivity, fun η hη ↦ ?_⟩
  have hint (k : Fin N) := intervalIntegral_sector_bounds ((hφ k).sub continuous_const)
    (sub_self _) (a := ηBar.ofLp k) (s := η.ofLp k) (ℓ := ℓ) (L := L) fun ξ hξ ↦ hsec k ξ <| by
      have hk := coord_mem_Icc_of_mem_ball hη k
      rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hk.1, hk.2]
  rw [agcPopovLyapunov_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
  · rw [show ‖(η - ηBar).ofLp k‖ ^ 2 = (η.ofLp k - ηBar.ofLp k) ^ 2 by simp [Real.norm_eq_abs],
      show (wMin * ℓ) / 2 * (η.ofLp k - ηBar.ofLp k) ^ 2 =
        wMin * ((ℓ / 2) * (η.ofLp k - ηBar.ofLp k) ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le (fun j ↦ d j * τ j) (Finset.mem_univ k))
      (by positivity)).trans (mul_le_mul_of_nonneg_left (hint k).1 (mul_pos (hd k) (hτ k)).le)
  · rw [show ‖(η - ηBar).ofLp k‖ ^ 2 = (η.ofLp k - ηBar.ofLp k) ^ 2 by simp [Real.norm_eq_abs],
      show (wMax * L) / 2 * (η.ofLp k - ηBar.ofLp k) ^ 2 =
        wMax * ((L / 2) * (η.ofLp k - ηBar.ofLp k) ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left (hint k).2 (mul_pos (hd k) (hτ k)).le).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ d j * τ j) (Finset.mem_univ k))
        (by positivity))

/-- **Gradient norm bound for `agcPopovLyapunovDeriv`**:
`‖DV(η)‖ ≤ wMax * L * ‖η - ηBar‖` on `Metric.ball ηBar r`. -/
theorem norm_agcPopovLyapunovDeriv_le [NeZero N]
    {d τ : Fin N → ℝ} {φ : Fin N → ℝ → ℝ} {ηBar : EuclideanSpace ℝ (Fin N)} {L r : ℝ}
    (hd : ∀ k, 0 < d k) (hτ : ∀ k, 0 < τ k) (hL : 0 ≤ L)
    (hlip : ∀ k, ∀ s ∈ Set.Icc (ηBar.ofLp k - r) (ηBar.ofLp k + r),
      |φ k s - φ k (ηBar.ofLp k)| ≤ L * |s - ηBar.ofLp k|)
    {η : EuclideanSpace ℝ (Fin N)} (hη : η ∈ Metric.ball ηBar r) :
    ‖agcPopovLyapunovDeriv d τ φ ηBar η‖ ≤
      (Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k * τ k) * L * ‖η - ηBar‖ := by
  let wMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k * τ k
  have hwMax_nn : 0 ≤ wMax :=
    (mul_pos (hd 0) (hτ 0)).le.trans (Finset.le_sup' (fun k ↦ d k * τ k) (Finset.mem_univ 0))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [agcPopovLyapunovDeriv_apply, Real.norm_eq_abs]
  let g : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun k ↦
    d k * τ k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k))
  have hinner : ⟪g, v⟫ =
      ∑ k : Fin N, d k * τ k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k)) * v.ofLp k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, g]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hg_le : ‖g‖ ≤ wMax * L * ‖η - ηBar‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [g, PiLp.sub_apply, Real.norm_eq_abs]
    have habs : |d k * τ k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k))| ≤
        (wMax * L) * |η.ofLp k - ηBar.ofLp k| := by
      rw [abs_mul, abs_of_pos (mul_pos (hd k) (hτ k))]
      exact (mul_le_mul (Finset.le_sup' (fun j ↦ d j * τ j) (Finset.mem_univ k))
        (hlip k (η.ofLp k) (coord_mem_Icc_of_mem_ball hη k)) (abs_nonneg _) hwMax_nn).trans_eq
        (by ring)
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (mul_pow _ _ 2)
  exact (hinner ▸ abs_real_inner_le_norm g v).trans
    (mul_le_mul_of_nonneg_right hg_le (norm_nonneg v))

/-- **Algebraic Popov dissipation identity**: along the reduced
AGC vector field `g_red(η)_k = τ_k⁻¹ (ℬ (φ(η) - ΔP^L))_k`, the time constants `τ_k` cancel
identically, yielding `DV(η)(g_red η) = -(1 / 2) Δφᵀ (-(ℬᵀ D + D ℬ)) Δφ`. -/
theorem agcPopovLyapunovDeriv_reduced_eq
    {βv b d τ ΔPL : Fin N → ℝ} {φ : Fin N → ℝ → ℝ} {ηBar η : EuclideanSpace ℝ (Fin N)}
    (hτ : ∀ k, τ k ≠ 0) (heq : ∀ k, φ k (ηBar.ofLp k) = ΔPL k) :
    let B : Matrix (Fin N) (Fin N) ℝ := agcInterconnectionMatrix βv b
    let Δφ : Fin N → ℝ := fun k ↦ φ k (η.ofLp k) - φ k (ηBar.ofLp k)
    let g_red : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun k ↦ (τ k)⁻¹ * (B *ᵥ fun j ↦ φ j (η.ofLp j) - ΔPL j) k
    agcPopovLyapunovDeriv d τ φ ηBar η g_red =
      -(1 / 2 : ℝ) * (Δφ ⬝ᵥ ((-(Bᵀ * diagonal d + diagonal d * B)) *ᵥ Δφ)) := by
  intro B Δφ g_red
  rw [agcPopovLyapunovDeriv_apply_inv_mul hτ,
    show (fun j ↦ φ j (η.ofLp j) - ΔPL j) = Δφ from funext fun j ↦ by simp [Δφ, heq j]]
  have hcancel :
      ∑ k : Fin N, d k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k)) * (B *ᵥ Δφ) k =
        Δφ ⬝ᵥ ((diagonal d * B) *ᵥ Δφ) := by
    simp only [← mulVec_mulVec, mulVec_diagonal, dotProduct, Δφ]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcancel, neg_mulVec, dotProduct_neg, dotProduct_transpose_mul_diagonal_add_mulVec]; ring

/-- **`τ`-independent Popov Lyapunov decrease**: given a diagonal
stability certificate `d` for `ℬ = agcInterconnectionMatrix βv b`, there exists `c₈ > 0`
**independent of `τ`** such that for all `τ > 0` and all `η ∈ Metric.ball ηBar r`,
`DV(η)(g_red η) ≤ -c₈ ‖η - ηBar‖²`. -/
theorem agcPopovLyapunovDeriv_reduced_le
    {βv b d ΔPL : Fin N → ℝ} {φ : Fin N → ℝ → ℝ}
    {ηBar : EuclideanSpace ℝ (Fin N)} {ℓ r : ℝ}
    (hstab : (agcInterconnectionMatrix βv b).IsDiagonallyStableWith d)
    (hℓ : 0 < ℓ) (heq : ∀ k, φ k (ηBar.ofLp k) = ΔPL k)
    (hsec_lo : ∀ k, ∀ s ∈ Set.Icc (ηBar.ofLp k - r) (ηBar.ofLp k + r),
      ℓ * |s - ηBar.ofLp k| ≤ |φ k s - φ k (ηBar.ofLp k)|) :
    ∃ c₈ > (0 : ℝ), ∀ (τ : Fin N → ℝ), (∀ k, 0 < τ k) →
      ∀ η ∈ Metric.ball ηBar r,
        let g_red : EuclideanSpace ℝ (Fin N) :=
          WithLp.toLp 2 fun k ↦
            (τ k)⁻¹ * (agcInterconnectionMatrix βv b *ᵥ fun j ↦ φ j (η.ofLp j) - ΔPL j) k
        agcPopovLyapunovDeriv d τ φ ηBar η g_red ≤ -c₈ * ‖η - ηBar‖ ^ 2 := by
  obtain ⟨cQ, hcQ, hQ_bound⟩ := hstab.neg_posDef.exists_pos_mul_dotProduct_le
  refine ⟨(cQ / 2) * ℓ ^ 2, by positivity, fun τ hτ η hη ↦ ?_⟩; intro g_red
  rw [agcPopovLyapunovDeriv_reduced_eq (fun k ↦ (hτ k).ne') heq]
  let Δφ : Fin N → ℝ := fun k ↦ φ k (η.ofLp k) - φ k (ηBar.ofLp k)
  have hΔφ_norm : ℓ ^ 2 * ‖η - ηBar‖ ^ 2 ≤ Δφ ⬝ᵥ Δφ := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq := pow_le_pow_left₀ (by positivity)
      (hsec_lo k (η.ofLp k) (coord_mem_Icc_of_mem_ball hη k)) 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Δφ]; simpa only [sq] using hsq
  linarith [(mul_le_mul_of_nonneg_left hΔφ_norm hcQ.le).trans (hQ_bound Δφ)]

/-- **Local exponential stability of the reduced AGC ODE**:
under diagonal stability of `ℬ = agcInterconnectionMatrix βv b` and local sector bounds for `φ`
around `ηBar`, the equilibrium `ηBar` of `η' = g_red(η)` is locally exponentially stable. -/
theorem agcReduced_localExpDecay [NeZero N]
    {βv b d τ ΔPL : Fin N → ℝ} {φ : Fin N → ℝ → ℝ}
    {ηBar : EuclideanSpace ℝ (Fin N)} {ℓ L r : ℝ}
    (hstab : (agcInterconnectionMatrix βv b).IsDiagonallyStableWith d)
    (hτ : ∀ k, 0 < τ k) (hℓ : 0 < ℓ) (hL : 0 < L) (hr : 0 < r)
    (hφ : ∀ k, Continuous (φ k)) (heq : ∀ k, φ k (ηBar.ofLp k) = ΔPL k)
    (hsec : ∀ k, ∀ s ∈ Set.Icc (ηBar.ofLp k - r) (ηBar.ofLp k + r),
      ℓ * (s - ηBar.ofLp k) ^ 2 ≤ (s - ηBar.ofLp k) * (φ k s - φ k (ηBar.ofLp k)) ∧
      (s - ηBar.ofLp k) * (φ k s - φ k (ηBar.ofLp k)) ≤ L * (s - ηBar.ofLp k) ^ 2 ∧
      ℓ * |s - ηBar.ofLp k| ≤ |φ k s - φ k (ηBar.ofLp k)|) :
    let g_red : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun η ↦
      WithLp.toLp 2 fun k ↦
        (τ k)⁻¹ * (agcInterconnectionMatrix βv b *ᵥ fun j ↦ φ j (η.ofLp j) - ΔPL j) k
    ∃ δ > (0 : ℝ), ∃ M ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
      ∀ η : ℝ → EuclideanSpace ℝ (Fin N),
        ContinuousOn η (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (g_red (η t)) (Set.Ici 0) t) →
        ‖η 0 - ηBar‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖η t - ηBar‖ < r ∧ ‖η t - ηBar‖ ≤ M * Real.exp (-γ * t) * ‖η 0 - ηBar‖ := by
  intro g_red
  obtain ⟨hc5, hc6, hquad⟩ := agcPopovLyapunov_quadratic_bounds hstab.pos hτ hℓ hL hφ
    fun k s hs ↦ ⟨(hsec k s hs).1, (hsec k s hs).2.1⟩
  set c5 : ℝ := ((Finset.univ.inf' Finset.univ_nonempty fun k ↦ d k * τ k) * ℓ) / 2
  set c6 : ℝ := ((Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k * τ k) * L) / 2
  obtain ⟨c8, hc8, hdec_all⟩ := agcPopovLyapunovDeriv_reduced_le hstab hℓ heq
    fun k s hs ↦ (hsec k s hs).2.2
  have hdec := hdec_all τ hτ
  let B : ℝ := c5 * (r / 2) ^ 2; let μ : ℝ := c8 / c6
  let δ : ℝ := min (r / 2) (Real.sqrt (B / c6)); let M : ℝ := max 1 (Real.sqrt (c6 / c5))
  have hB : 0 < B := by positivity
  have hμ : 0 < μ := div_pos hc8 hc6
  have hδ : 0 < δ := lt_min (half_pos hr) (Real.sqrt_pos.mpr (div_pos hB hc6))
  refine ⟨δ, hδ, M, le_max_left _ _, μ / 2, half_pos hμ, fun η hη_cont hη_deriv hη0 ↦ ?_⟩
  let V := agcPopovLyapunov d τ φ ηBar
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦
    (hasFDerivAt_agcPopovLyapunov d τ φ hφ ηBar x).continuousAt
  have hη0_ball : η 0 ∈ Metric.ball ηBar r := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hη0.trans_le ((min_le_left _ _).trans (by linarith))
  have hV0_le_B : V (η 0) ≤ B := by
    have hδ_sq : δ ^ 2 ≤ B / c6 := by
      have h1 := pow_le_pow_left₀ hδ.le (min_le_right (r / 2) (Real.sqrt (B / c6))) 2
      rwa [Real.sq_sqrt (div_pos hB hc6).le] at h1
    calc V (η 0) ≤ c6 * ‖η 0 - ηBar‖ ^ 2 := (hquad (η 0) hη0_ball).2
      _ ≤ c6 * (B / c6) :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hη0.le 2).trans hδ_sq) hc6.le
      _ = B := mul_div_cancel₀ B hc6.ne'
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun t ↦ V (η t))
      (agcPopovLyapunovDeriv d τ φ ηBar (η s) (g_red (η s))) (Set.Ici s) s := fun s hs ↦
    (hasFDerivAt_agcPopovLyapunov d τ φ hφ ηBar (η s)).comp_hasDerivWithinAt s
      ((hη_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs))
  have hstay : ∀ t ≥ (0 : ℝ), ‖η t - ηBar‖ < r := fun t ht ↦ by
    by_contra hnot
    let S : Set ℝ := Set.Icc (0 : ℝ) t ∩ (fun u ↦ ‖η u - ηBar‖) ⁻¹' Set.Ici r
    have hcont_norm : ContinuousOn (fun u ↦ ‖η u - ηBar‖) (Set.Icc 0 t) :=
      ((hη_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const).norm
    have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
    let tstar := sInf S
    have htstar_mem : tstar ∈ S :=
      (hcont_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨t, ⟨ht, le_rfl⟩, not_lt.mp hnot⟩ hS_bdd
    have htstar_ge : r ≤ ‖η tstar - ηBar‖ := htstar_mem.2
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
      rw [← h0] at htstar_ge; rw [Metric.mem_ball, dist_eq_norm] at hη0_ball; linarith
    have hball_ico : ∀ w ∈ Set.Ico (0 : ℝ) tstar, η w ∈ Metric.ball ηBar r := fun w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_not_ge fun hge ↦ not_le_of_gt hw.2
        (csInf_le hS_bdd ⟨⟨hw.1, hw.2.le.trans htstar_mem.1.2⟩, hge⟩)
    have hV_le_B : V (η tstar) ≤ B := by
      have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := μ)
        (hV_cont.comp_continuousOn (hη_cont.mono Set.Icc_subset_Ici_self)) (fun w hw ↦ hVd w hw.1)
        (fun w hw ↦ by
          have hdiv : V (η w) / c6 ≤ ‖η w - ηBar‖ ^ 2 :=
            (div_le_iff₀ hc6).mpr (by rw [mul_comm]; exact (hquad (η w) (hball_ico w hw)).2)
          exact (hdec (η w) (hball_ico w hw)).trans ((mul_le_mul_of_nonpos_left hdiv
            (neg_nonpos.mpr hc8.le)).trans_eq (by dsimp [μ]; ring)))
        ⟨htstar_pos.le, le_rfl⟩
      exact hVt.trans ((mul_le_of_le_one_right
        ((by positivity : 0 ≤ c5 * ‖η 0 - ηBar‖ ^ 2).trans (hquad _ hη0_ball).1)
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans hV0_le_B)
    have hne_oo : (𝓝[Set.Ioo (0 : ℝ) tstar] tstar).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo htstar_pos.ne]
      exact ⟨htstar_pos.le, le_rfl⟩
    have hne_ico : (𝓝[Set.Ico (0 : ℝ) tstar] tstar).NeBot :=
      Filter.neBot_of_le (nhdsWithin_mono tstar Set.Ioo_subset_Ico_self)
    have hquad_tstar : c5 * ‖η tstar - ηBar‖ ^ 2 ≤ V (η tstar) :=
      le_of_tendsto_of_tendsto
        ((continuousWithinAt_const.mul ((hcont_norm tstar htstar_mem.1).pow 2)).mono
          (fun u (hu : u ∈ Set.Ico 0 tstar) ↦ ⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩)).tendsto
        ((hV_cont.continuousAt.comp_continuousWithinAt (hη_cont tstar htstar_mem.1.1)).mono
          (fun u (hu : u ∈ Set.Ico 0 tstar) ↦ hu.1)).tendsto
        (eventually_nhdsWithin_of_forall fun u hu ↦ (hquad (η u) (hball_ico u hu)).1)
    have htstar_le : ‖η tstar - ηBar‖ ≤ r / 2 :=
      le_of_sq_le_sq (le_of_mul_le_mul_left (hquad_tstar.trans hV_le_B) hc5) (by positivity)
    linarith
  intro t ht
  refine ⟨hstay t ht, ?_⟩
  have hball : ∀ s ∈ Set.Ici (0 : ℝ), η s ∈ Metric.ball ηBar r := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; exact hstay s hs
  have hq := (ODE.quadraticLyapunov_exp_decay (p := fun s ↦ η s - ηBar) hc5 hc6 hc8.le
    (hV_cont.comp_continuousOn hη_cont) hVd (fun s hs ↦ (hquad _ (hball s hs)).1)
    (fun s hs ↦ (hquad _ (hball s hs)).2) (fun s hs ↦ hdec _ (hball s hs)) ht).2
  rw [show -(c8 / (2 * c6)) * (t - 0) = -(μ / 2) * t by dsimp [μ]; ring] at hq
  exact hq.trans ((show Real.sqrt (c6 / c5) * ‖η 0 - ηBar‖ * Real.exp (-(μ / 2) * t) =
      Real.sqrt (c6 / c5) * Real.exp (-(μ / 2) * t) * ‖η 0 - ηBar‖ by ring).le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
      (norm_nonneg _)))

end PopovLyapunov

end Papers.arxiv_2105_09912
