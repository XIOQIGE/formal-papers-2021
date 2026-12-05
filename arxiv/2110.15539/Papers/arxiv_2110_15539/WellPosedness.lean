module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.Defs
public import «Papers».arxiv_2110_15539.Distances

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Calculus.MeanValue
import «Papers».arxiv_2110_15539.DistanceLowerBounds

/-!
# Section 2.3: Global Well-Posedness of the SIR-Flock Model

Formalizes Theorem 2.2 (`\label{T2.2}`, `SIR.tex` lines 482–487) of Ha, Park, and Yang
(`arXiv:2110.15539v1`): under non-collisional initial positions `0 < minDist x₀`, admissible
initial epidemic states `W₀ i ∈ epidemicSimplex`, and strict repulsive coupling `0 < P.κ₃`, the
SIR-flock system `\eqref{A-1}` admits a unique global classical non-collisional solution `(W, x)`
on `[0, ∞)` (and hence on every finite-time interval `[0, T]`).

## Main declarations

- `Papers.arxiv_2110_15539.theorem_2_2`: global existence and uniqueness of `IsSIRFlockSolution`.
- `Papers.arxiv_2110_15539.theorem_2_2_Icc`: restriction of uniqueness to every finite interval
  `[0, T]`.
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators

private abbrev State (N d : ℕ) : Type :=
  (Fin N → SIRCompartment) × (Fin N → EuclideanSpace ℝ (Fin d))

private lemma pi_pair_diff_norm_le {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (f g : Fin N → E) (i j : Fin N) : ‖(f j - f i) - (g j - g i)‖ ≤ 2 * ‖f - g‖ := by
  rw [show (f j - f i) - (g j - g i) = (f j - g j) - (f i - g i) by abel]
  have hj : ‖f j - g j‖ ≤ ‖f - g‖ := norm_le_pi_norm (f - g) j
  have hi : ‖f i - g i‖ ≤ ‖f - g‖ := norm_le_pi_norm (f - g) i
  exact (norm_sub_le _ _).trans (by linarith)

private lemma norm_rpow_sub_le_mvt {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a ^ q - b ^ q| ≤ |q| * max (a ^ (q - 1)) (b ^ (q - 1)) * |a - b| := by
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm (a ^ q), max_comm, abs_sub_comm a b]; exact this hb ha (not_le.mp hle).le
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ q) (Icc a b) := fun r hr ↦
    (Real.continuousAt_rpow_const r q (Or.inl (ha.trans_le hr.1).ne')).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ q)
    (fun r ↦ q * r ^ (q - 1)) hlt hcont fun r hr ↦
      Real.hasDerivAt_rpow_const (Or.inl (ha.trans hr.1).ne')
  have heq : b ^ q - a ^ q = q * c ^ (q - 1) * (b - a) :=
    ((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm
  have hc_pow : c ^ (q - 1) ≤ max (a ^ (q - 1)) (b ^ (q - 1)) := by
    rcases le_or_gt (q - 1) 0 with hq1 | hq1
    · exact (Real.rpow_le_rpow_of_nonpos ha hc.1.le hq1).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (ha.trans_le hc.1.le).le hc.2.le hq1.le).trans (le_max_right _ _)
  rw [abs_sub_comm (a ^ q), heq, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos
    (ha.trans hc.1) _), abs_sub_comm a b, abs_of_pos (sub_pos.mpr hlt)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_pow (abs_nonneg _))
    (sub_pos.mpr hlt).le

private noncomputable def regPowerSmul {d : ℕ} (p ε₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (max ‖u‖ ε₀) ^ (-p) • u

private lemma norm_regPowerSmul_le {d : ℕ} {p ε₀ : ℝ} (hp : 1 ≤ p) (hε₀ : 0 < ε₀)
    (u : EuclideanSpace ℝ (Fin d)) : ‖regPowerSmul p ε₀ u‖ ≤ ε₀ ^ (1 - p) := by
  dsimp [regPowerSmul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_of_le_right hε₀.le) _)]
  have hmax_pos : 0 < max ‖u‖ ε₀ := lt_of_lt_of_le hε₀ (le_max_right _ _)
  have hmul := mul_le_mul_of_nonneg_left (le_max_left ‖u‖ ε₀)
    (Real.rpow_pos_of_pos hmax_pos (-p)).le
  rw [← Real.rpow_add_one hmax_pos.ne', show -p + 1 = 1 - p by ring] at hmul
  exact hmul.trans (Real.rpow_le_rpow_of_nonpos hε₀ (le_max_right _ _) (sub_nonpos.mpr hp))

private lemma norm_regPowerSmul_sub_le {d : ℕ} {p ε₀ : ℝ} (hp : 1 ≤ p) (hε₀ : 0 < ε₀)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ‖regPowerSmul p ε₀ u - regPowerSmul p ε₀ v‖ ≤ (1 + p) * ε₀ ^ (-p) * ‖u - v‖ := by
  wlog huv : ‖u‖ ≤ ‖v‖ generalizing u v
  · rw [norm_sub_rev (regPowerSmul p ε₀ u), norm_sub_rev u v]; exact this v u (not_le.mp huv).le
  let a := max ‖u‖ ε₀; let b := max ‖v‖ ε₀
  have ha_pos : 0 < a := lt_of_lt_of_le hε₀ (le_max_right _ _)
  have hb_pos : 0 < b := lt_of_lt_of_le hε₀ (le_max_right _ _)
  have hab : a ≤ b := max_le_max_right ε₀ huv
  have h1 : regPowerSmul p ε₀ u - regPowerSmul p ε₀ v =
      b ^ (-p) • (u - v) + (a ^ (-p) - b ^ (-p)) • u := by
    dsimp [regPowerSmul, a, b]; rw [smul_sub, sub_smul]; abel
  have hterm1 : ‖b ^ (-p) • (u - v)‖ ≤ ε₀ ^ (-p) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb_pos.le _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hε₀ (le_max_right _ _)
      (by linarith)) (norm_nonneg _)
  have hba_le : |a - b| ≤ ‖u - v‖ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    rcases le_total ‖v‖ ε₀ with hv | hv
    · simp only [a, b, max_eq_right (huv.trans hv), max_eq_right hv, sub_self]; exact norm_nonneg _
    · have heq : b - a ≤ ‖v‖ - ‖u‖ := by
        dsimp [a, b]; rw [max_eq_left hv]; linarith [le_max_left ‖u‖ ε₀]
      exact heq.trans ((norm_sub_norm_le v u).trans_eq (norm_sub_rev v u))
  have hmvt := norm_rpow_sub_le_mvt (q := -p) ha_pos hb_pos
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hmax_pow : max (a ^ (-p - 1)) (b ^ (-p - 1)) = a ^ (-p - 1) :=
    max_eq_left (Real.rpow_le_rpow_of_nonpos ha_pos hab (by linarith))
  have hterm2 : ‖(a ^ (-p) - b ^ (-p)) • u‖ ≤ p * ε₀ ^ (-p) * ‖u - v‖ := by
    rw [hmax_pow, abs_neg, abs_of_nonneg hp0] at hmvt; rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul hmvt (le_max_left ‖u‖ ε₀) (norm_nonneg u) (by positivity)
    rw [show p * a ^ (-p - 1) * |a - b| * a = p * (a ^ (-p - 1) * a) * |a - b| by ring,
      ← Real.rpow_add_one ha_pos.ne', show -p - 1 + 1 = -p by ring] at hmul
    have ha_le : a ^ (-p) ≤ ε₀ ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hε₀ (le_max_right _ _) (by linarith)
    exact hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha_le hp0) hba_le
      (abs_nonneg _) (by positivity))
  rw [h1]; exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

private def clamp01 (r : ℝ) : ℝ := min 1 (max 0 r)

private lemma clamp01_mem_Icc (r : ℝ) : clamp01 r ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left 0 r), min_le_left 1 _⟩

private lemma clamp01_eq_self {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clamp01 r = r := by
  simp only [clamp01, max_eq_right h0, min_eq_right h1]

private lemma clamp01_eq_zero_of_le {r : ℝ} (hr : r ≤ 0) : clamp01 r = 0 := by
  simp only [clamp01, max_eq_left hr, min_eq_right zero_le_one]

private lemma abs_clamp01_sub_le (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  have h1 : |max 0 a - max 0 b| ≤ |a - b| := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · simp [max_eq_left ha, max_eq_left hb]
  have h2 : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |max 0 a - max 0 b| := by
    rcases le_total (max 0 a) 1 with ha | ha <;> rcases le_total (max 0 b) 1 with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · simp [min_eq_left ha, min_eq_left hb]
  exact h2.trans h1

private def clampSIR (W : SIRCompartment) : SIRCompartment :=
  (clamp01 W.S, clamp01 W.I, clamp01 W.R)

private lemma clampSIR_eq_self {W : SIRCompartment} (hW : W ∈ epidemicSimplex) :
    clampSIR W = W := by
  rw [mem_epidemicSimplex_iff] at hW
  rcases W with ⟨s, i, r⟩
  simp only [clampSIR, SIRCompartment.S_mk, SIRCompartment.I_mk, SIRCompartment.R_mk]
  rw [clamp01_eq_self hW.1 hW.2.1, clamp01_eq_self hW.2.2.1 hW.2.2.2.1,
    clamp01_eq_self hW.2.2.2.2.1 hW.2.2.2.2.2.1]

private lemma clampSIR_S_sub_le (U V : SIRCompartment) :
    |(clampSIR U).S - (clampSIR V).S| ≤ ‖U - V‖ :=
  (abs_clamp01_sub_le U.S V.S).trans (norm_fst_le (U - V))

private lemma clampSIR_I_sub_le (U V : SIRCompartment) :
    |(clampSIR U).I - (clampSIR V).I| ≤ ‖U - V‖ :=
  (abs_clamp01_sub_le U.I V.I).trans ((norm_fst_le (U.2 - V.2)).trans (norm_snd_le (U - V)))

private lemma clampSIR_R_sub_le (U V : SIRCompartment) :
    |(clampSIR U).R - (clampSIR V).R| ≤ ‖U - V‖ :=
  (abs_clamp01_sub_le U.R V.R).trans ((norm_snd_le (U.2 - V.2)).trans (norm_snd_le (U - V)))

private lemma abs_interactionWeight_sub_le {N d : ℕ} (P : FlockInteraction N)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    |interactionWeight P.L P.γ x i j - interactionWeight P.L P.γ y i j| ≤
      2 * P.γ * P.L ^ (-P.γ - 1) * ‖x - y‖ := by
  by_cases hij : i = j
  · subst hij; simp only [interactionWeight_self, sub_self, abs_zero]
    have := P.hL; have := P.hγ; positivity
  · simp_rw [interactionWeight_of_ne_rpow P.L P.γ _ hij]
    have ha_pos : 0 < ‖x i - x j‖ + P.L := add_pos_of_nonneg_of_pos (norm_nonneg _) P.hL
    have hb_pos : 0 < ‖y i - y j‖ + P.L := add_pos_of_nonneg_of_pos (norm_nonneg _) P.hL
    have hmvt := norm_rpow_sub_le_mvt (q := -P.γ) ha_pos hb_pos
    have hmax : max ((‖x i - x j‖ + P.L) ^ (-P.γ - 1)) ((‖y i - y j‖ + P.L) ^ (-P.γ - 1)) ≤
        P.L ^ (-P.γ - 1) := max_le
      (Real.rpow_le_rpow_of_nonpos P.hL (le_add_of_nonneg_left (norm_nonneg _))
        (by linarith [P.hγ]))
      (Real.rpow_le_rpow_of_nonpos P.hL (le_add_of_nonneg_left (norm_nonneg _))
        (by linarith [P.hγ]))
    have hdiff : |(‖x i - x j‖ + P.L) - (‖y i - y j‖ + P.L)| ≤ 2 * ‖x - y‖ := by
      rw [add_sub_add_right_eq_sub]
      exact (abs_norm_sub_norm_le _ _).trans (pi_pair_diff_norm_le x y j i)
    rw [abs_neg, abs_of_nonneg P.hγ] at hmvt
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hmax P.hγ) hdiff (abs_nonneg _)
      (mul_nonneg P.hγ (Real.rpow_nonneg P.hL.le _))
    exact hmvt.trans (h1.trans_eq (by ring))

private noncomputable def regEpidemicDeriv {N d : ℕ} (P : FlockInteraction N)
    (W : Fin N → SIRCompartment) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    SIRCompartment :=
  let flux := P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ x i j *
    (clampSIR (W i)).S * (clampSIR (W j)).I
  (-flux, flux - P.b i * (clampSIR (W i)).I, P.b i * (clampSIR (W i)).I)

private noncomputable def regPosDeriv {N d : ℕ} (P : FlockInteraction N) (ε₀ : ℝ)
    (W : Fin N → SIRCompartment) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (P.κ₂ / N) • ∑ j ∈ Finset.univ.erase i,
      (attrWeight P.ε_a (clampSIR (W i)) (clampSIR (W j))) •
        regPowerSmul P.α ε₀ (x j - x i) +
    (P.κ₃ / N) • ∑ j ∈ Finset.univ.erase i,
      (repWeight P.ε_r (clampSIR (W i)) (clampSIR (W j))) •
        regPowerSmul P.β ε₀ (x i - x j)

private noncomputable def regField {N d : ℕ} (P : FlockInteraction N) (ε₀ : ℝ) :
    State N d → State N d := fun z ↦ (regEpidemicDeriv P z.1 z.2, regPosDeriv P ε₀ z.1 z.2)

private lemma attrWeight_clampSIR_bounds {ε_a R : ℝ} (hε : 0 < ε_a)
    (ui uj vi vj : SIRCompartment)
    (hSi : |(clampSIR ui).S - (clampSIR vi).S| ≤ R)
    (hIi : |(clampSIR ui).I - (clampSIR vi).I| ≤ R)
    (hRi : |(clampSIR ui).R - (clampSIR vi).R| ≤ R)
    (hSj : |(clampSIR uj).S - (clampSIR vj).S| ≤ R)
    (hIj : |(clampSIR uj).I - (clampSIR vj).I| ≤ R)
    (hRj : |(clampSIR uj).R - (clampSIR vj).R| ≤ R) :
    0 ≤ attrWeight ε_a (clampSIR vi) (clampSIR vj) ∧
    attrWeight ε_a (clampSIR vi) (clampSIR vj) ≤ 5 + ε_a ∧
    |attrWeight ε_a (clampSIR ui) (clampSIR uj) -
      attrWeight ε_a (clampSIR vi) (clampSIR vj)| ≤ 10 * R := by
  let ci := clampSIR ui; let cj := clampSIR uj
  let di := clampSIR vi; let dj := clampSIR vj
  have hciS : ci.S ∈ Icc 0 1 := clamp01_mem_Icc _; have hciI : ci.I ∈ Icc 0 1 := clamp01_mem_Icc _
  have hciR : ci.R ∈ Icc 0 1 := clamp01_mem_Icc _
  have hcjS : cj.S ∈ Icc 0 1 := clamp01_mem_Icc _; have hcjI : cj.I ∈ Icc 0 1 := clamp01_mem_Icc _
  have hcjR : cj.R ∈ Icc 0 1 := clamp01_mem_Icc _
  have hdiS : di.S ∈ Icc 0 1 := clamp01_mem_Icc _; have hdiI : di.I ∈ Icc 0 1 := clamp01_mem_Icc _
  have hdiR : di.R ∈ Icc 0 1 := clamp01_mem_Icc _
  have hdjS : dj.S ∈ Icc 0 1 := clamp01_mem_Icc _; have hdjI : dj.I ∈ Icc 0 1 := clamp01_mem_Icc _
  have hdjR : dj.R ∈ Icc 0 1 := clamp01_mem_Icc _
  have hR_nn : 0 ≤ R := (abs_nonneg _).trans hSi
  refine ⟨?_, ?_, ?_⟩
  · rw [attrWeight_def, similarityKernel_def]
    have h1 : 0 ≤ (clampSIR vi).S + (clampSIR vi).R := add_nonneg hdiS.1 hdiR.1
    have h2 : 0 ≤ (clampSIR vj).S + (clampSIR vj).R := add_nonneg hdjS.1 hdjR.1
    have h3 : 0 ≤ (clampSIR vi).I * (clampSIR vj).I := mul_nonneg hdiI.1 hdjI.1
    linarith [mul_nonneg h1 h2, hε]
  · rw [attrWeight_def, similarityKernel_def]
    have h1 : ((clampSIR vi).S + (clampSIR vi).R) * ((clampSIR vj).S + (clampSIR vj).R) ≤ 4 :=
      (mul_le_mul (add_le_add hdiS.2 hdiR.2) (add_le_add hdjS.2 hdjR.2)
        (add_nonneg hdjS.1 hdjR.1) (by norm_num)).trans_eq (by norm_num)
    have h2 : (clampSIR vi).I * (clampSIR vj).I ≤ 1 :=
      (mul_le_of_le_one_left hdjI.1 hdiI.2).trans hdjI.2
    linarith
  have heq : attrWeight ε_a ci cj - attrWeight ε_a di dj =
      ((ci.S - di.S) + (ci.R - di.R)) * (cj.S + cj.R) +
      (di.S + di.R) * ((cj.S - dj.S) + (cj.R - dj.R)) +
      (ci.I - di.I) * cj.I + di.I * (cj.I - dj.I) := by
    rw [attrWeight_def, attrWeight_def, similarityKernel_def, similarityKernel_def]; ring
  rw [heq]
  have h1 : |((ci.S - di.S) + (ci.R - di.R)) * (cj.S + cj.R)| ≤ 4 * R := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hcjS.1 hcjR.1)]
    have hsr : |(ci.S - di.S) + (ci.R - di.R)| ≤ 2 * R :=
      (abs_add_le _ _).trans (by linarith [hSi, hRi])
    have hcj2 : cj.S + cj.R ≤ 2 := by linarith [hcjS.2, hcjR.2]
    exact (mul_le_mul hsr hcj2 (add_nonneg hcjS.1 hcjR.1) (by linarith)).trans_eq (by ring)
  have h2 : |(di.S + di.R) * ((cj.S - dj.S) + (cj.R - dj.R))| ≤ 4 * R := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hdiS.1 hdiR.1)]
    have hdi2 : di.S + di.R ≤ 2 := by linarith [hdiS.2, hdiR.2]
    have hsr : |(cj.S - dj.S) + (cj.R - dj.R)| ≤ 2 * R :=
      (abs_add_le _ _).trans (by linarith [hSj, hRj])
    exact (mul_le_mul hdi2 hsr (abs_nonneg _) zero_le_two).trans_eq (by ring)
  have h3 : |(ci.I - di.I) * cj.I| ≤ R := by
    rw [abs_mul, abs_of_nonneg hcjI.1]
    exact (mul_le_mul_of_nonneg_right hIi hcjI.1).trans (mul_le_of_le_one_right hR_nn hcjI.2)
  have h4 : |di.I * (cj.I - dj.I)| ≤ R := by
    rw [abs_mul, abs_of_nonneg hdiI.1]
    exact (mul_le_mul_of_nonneg_left hIj hdiI.1).trans (mul_le_of_le_one_left hR_nn hdiI.2)
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans (by linarith)

private lemma repWeight_clampSIR_bounds {ε_r R : ℝ} (hε : 0 < ε_r)
    (ui uj vi vj : SIRCompartment)
    (hSi : |(clampSIR ui).S - (clampSIR vi).S| ≤ R)
    (hIi : |(clampSIR ui).I - (clampSIR vi).I| ≤ R)
    (hRi : |(clampSIR ui).R - (clampSIR vi).R| ≤ R)
    (hSj : |(clampSIR uj).S - (clampSIR vj).S| ≤ R)
    (hIj : |(clampSIR uj).I - (clampSIR vj).I| ≤ R)
    (hRj : |(clampSIR uj).R - (clampSIR vj).R| ≤ R) :
    0 ≤ repWeight ε_r (clampSIR vi) (clampSIR vj) ∧
    repWeight ε_r (clampSIR vi) (clampSIR vj) ≤ 4 + ε_r ∧
    |repWeight ε_r (clampSIR ui) (clampSIR uj) -
      repWeight ε_r (clampSIR vi) (clampSIR vj)| ≤ 8 * R := by
  let ci := clampSIR ui; let cj := clampSIR uj
  let di := clampSIR vi; let dj := clampSIR vj
  have hciS : ci.S ∈ Icc 0 1 := clamp01_mem_Icc _; have hciI : ci.I ∈ Icc 0 1 := clamp01_mem_Icc _
  have hciR : ci.R ∈ Icc 0 1 := clamp01_mem_Icc _
  have hcjS : cj.S ∈ Icc 0 1 := clamp01_mem_Icc _; have hcjI : cj.I ∈ Icc 0 1 := clamp01_mem_Icc _
  have hcjR : cj.R ∈ Icc 0 1 := clamp01_mem_Icc _
  have hdiS : di.S ∈ Icc 0 1 := clamp01_mem_Icc _; have hdiI : di.I ∈ Icc 0 1 := clamp01_mem_Icc _
  have hdiR : di.R ∈ Icc 0 1 := clamp01_mem_Icc _
  have hdjS : dj.S ∈ Icc 0 1 := clamp01_mem_Icc _; have hdjI : dj.I ∈ Icc 0 1 := clamp01_mem_Icc _
  have hdjR : dj.R ∈ Icc 0 1 := clamp01_mem_Icc _
  have hR_nn : 0 ≤ R := (abs_nonneg _).trans hSi
  refine ⟨?_, ?_, ?_⟩
  · rw [repWeight_def]
    have h1 : 0 ≤ ((clampSIR vi).S + (clampSIR vi).R) * (clampSIR vj).I :=
      mul_nonneg (add_nonneg hdiS.1 hdiR.1) hdjI.1
    have h2 : 0 ≤ ((clampSIR vj).S + (clampSIR vj).R) * (clampSIR vi).I :=
      mul_nonneg (add_nonneg hdjS.1 hdjR.1) hdiI.1
    linarith [hε]
  · rw [repWeight_def]
    have h1 : ((clampSIR vi).S + (clampSIR vi).R) * (clampSIR vj).I ≤ 2 :=
      (mul_le_mul (add_le_add hdiS.2 hdiR.2) hdjI.2 hdjI.1 (by norm_num)).trans_eq (by norm_num)
    have h2 : ((clampSIR vj).S + (clampSIR vj).R) * (clampSIR vi).I ≤ 2 :=
      (mul_le_mul (add_le_add hdjS.2 hdjR.2) hdiI.2 hdiI.1 (by norm_num)).trans_eq (by norm_num)
    linarith
  have heq : repWeight ε_r ci cj - repWeight ε_r di dj =
      ((ci.S - di.S) + (ci.R - di.R)) * cj.I + (di.S + di.R) * (cj.I - dj.I) +
      ((cj.S - dj.S) + (cj.R - dj.R)) * ci.I + (dj.S + dj.R) * (ci.I - di.I) := by
    rw [repWeight_def, repWeight_def]; ring
  rw [heq]
  have h1 : |((ci.S - di.S) + (ci.R - di.R)) * cj.I| ≤ 2 * R := by
    rw [abs_mul, abs_of_nonneg hcjI.1]
    have hsr : |(ci.S - di.S) + (ci.R - di.R)| ≤ 2 * R :=
      (abs_add_le _ _).trans (by linarith [hSi, hRi])
    exact (mul_le_mul hsr hcjI.2 hcjI.1 (by linarith)).trans_eq (by ring)
  have h2 : |(di.S + di.R) * (cj.I - dj.I)| ≤ 2 * R := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hdiS.1 hdiR.1)]
    have hdi2 : di.S + di.R ≤ 2 := by linarith [hdiS.2, hdiR.2]
    exact (mul_le_mul hdi2 hIj (abs_nonneg _) zero_le_two).trans_eq (by ring)
  have h3 : |((cj.S - dj.S) + (cj.R - dj.R)) * ci.I| ≤ 2 * R := by
    rw [abs_mul, abs_of_nonneg hciI.1]
    have hsr : |(cj.S - dj.S) + (cj.R - dj.R)| ≤ 2 * R :=
      (abs_add_le _ _).trans (by linarith [hSj, hRj])
    exact (mul_le_mul hsr hciI.2 hciI.1 (by linarith)).trans_eq (by ring)
  have h4 : |(dj.S + dj.R) * (ci.I - di.I)| ≤ 2 * R := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hdjS.1 hdjR.1)]
    have hdj2 : dj.S + dj.R ≤ 2 := by linarith [hdjS.2, hdjR.2]
    exact (mul_le_mul hdj2 hIi (abs_nonneg _) zero_le_two).trans_eq (by ring)
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans (by linarith)

private lemma regField_lipschitz {N d : ℕ} (P : FlockInteraction N) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ L_vf ≥ 0, ∀ u v : State N d, ‖regField P ε₀ u - regField P ε₀ v‖ ≤ L_vf * ‖u - v‖ := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  let L_a : ℝ := 2 * P.γ * P.L ^ (-P.γ - 1)
  have hLa_nn : 0 ≤ L_a := by have := P.hγ; have := P.hL; positivity
  let B_sum : ℝ := ∑ k : Fin N, P.b k
  have hB_nn : 0 ≤ B_sum := Finset.sum_nonneg fun k _ ↦ (P.hb k).le
  let L_W : ℝ := P.κ₁ * N * (L_a + 2 * P.L ^ (-P.γ)) + B_sum
  have hLW_nn : 0 ≤ L_W := by have := P.hκ₁; have := P.hL; positivity
  let L_x : ℝ := 2 * P.κ₂ * (10 * ε₀ ^ (1 - P.α) + (5 + P.ε_a) * (1 + P.α) * ε₀ ^ (-P.α)) +
    2 * P.κ₃ * (8 * ε₀ ^ (1 - P.β) + (4 + P.ε_r) * (1 + P.β) * ε₀ ^ (-P.β))
  have hLx_nn : 0 ≤ L_x := by
    have := P.hκ₂; have := P.hκ₃; have := P.hε_a; have := P.hε_r
    have := P.hα; have := P.one_lt_β; positivity
  refine ⟨max L_W L_x, le_max_of_le_left hLW_nn, fun u v ↦ ?_⟩
  have hfst : ‖u.1 - v.1‖ ≤ ‖u - v‖ := norm_fst_le (u - v)
  have hsnd : ‖u.2 - v.2‖ ≤ ‖u - v‖ := norm_snd_le (u - v)
  have hW_comp : ∀ k : Fin N, ‖u.1 k - v.1 k‖ ≤ ‖u - v‖ := fun k ↦
    (norm_le_pi_norm (u.1 - v.1) k).trans hfst
  have hS_d : ∀ k : Fin N, |(clampSIR (u.1 k)).S - (clampSIR (v.1 k)).S| ≤ ‖u - v‖ := fun k ↦
    (clampSIR_S_sub_le _ _).trans (hW_comp k)
  have hI_d : ∀ k : Fin N, |(clampSIR (u.1 k)).I - (clampSIR (v.1 k)).I| ≤ ‖u - v‖ := fun k ↦
    (clampSIR_I_sub_le _ _).trans (hW_comp k)
  have hR_d : ∀ k : Fin N, |(clampSIR (u.1 k)).R - (clampSIR (v.1 k)).R| ≤ ‖u - v‖ := fun k ↦
    (clampSIR_R_sub_le _ _).trans (hW_comp k)
  have hW_d : ∀ i : Fin N, ‖regEpidemicDeriv P u.1 u.2 i - regEpidemicDeriv P v.1 v.2 i‖ ≤
      L_W * ‖u - v‖ := fun i ↦ by
    let f₁ := P.κ₁ * ∑ j : Fin N,
      interactionWeight P.L P.γ u.2 i j * (clampSIR (u.1 i)).S * (clampSIR (u.1 j)).I
    let f₂ := P.κ₁ * ∑ j : Fin N,
      interactionWeight P.L P.γ v.2 i j * (clampSIR (v.1 i)).S * (clampSIR (v.1 j)).I
    have hf_term : ∀ j : Fin N,
        |interactionWeight P.L P.γ u.2 i j * (clampSIR (u.1 i)).S * (clampSIR (u.1 j)).I -
          interactionWeight P.L P.γ v.2 i j * (clampSIR (v.1 i)).S * (clampSIR (v.1 j)).I| ≤
        (L_a + 2 * P.L ^ (-P.γ)) * ‖u - v‖ := fun j ↦ by
      let a₁ := interactionWeight P.L P.γ u.2 i j
      let a₂ := interactionWeight P.L P.γ v.2 i j
      let s₁ := (clampSIR (u.1 i)).S; let s₂ := (clampSIR (v.1 i)).S
      let i₁ := (clampSIR (u.1 j)).I; let i₂ := (clampSIR (v.1 j)).I
      have hs₁ : s₁ ∈ Icc 0 1 := clamp01_mem_Icc _
      have hs₂ : s₂ ∈ Icc 0 1 := clamp01_mem_Icc _
      have hi₁ : i₁ ∈ Icc 0 1 := clamp01_mem_Icc _
      have ha₂_nn : 0 ≤ a₂ := interactionWeight_nonneg P.hL P.γ v.2 i j
      have ha₂_le : a₂ ≤ P.L ^ (-P.γ) := interactionWeight_le P.hL P.hγ v.2 i j
      have heq : a₁ * s₁ * i₁ - a₂ * s₂ * i₂ =
          (a₁ - a₂) * s₁ * i₁ + a₂ * (s₁ - s₂) * i₁ + a₂ * s₂ * (i₁ - i₂) := by ring
      have ha_d : |a₁ - a₂| ≤ L_a * ‖u - v‖ :=
        (abs_interactionWeight_sub_le P u.2 v.2 i j).trans (mul_le_mul_of_nonneg_left hsnd hLa_nn)
      have h1 : |(a₁ - a₂) * s₁ * i₁| ≤ L_a * ‖u - v‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs₁.1, abs_of_nonneg hi₁.1]
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hs₁.1) hi₁.2).trans
          ((mul_le_of_le_one_right (abs_nonneg _) hs₁.2).trans ha_d)
      have h2 : |a₂ * (s₁ - s₂) * i₁| ≤ P.L ^ (-P.γ) * ‖u - v‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha₂_nn, abs_of_nonneg hi₁.1]
        exact (mul_le_of_le_one_right (mul_nonneg ha₂_nn (abs_nonneg _)) hi₁.2).trans
          (mul_le_mul ha₂_le (hS_d i) (abs_nonneg _) (Real.rpow_nonneg P.hL.le _))
      have h3 : |a₂ * s₂ * (i₁ - i₂)| ≤ P.L ^ (-P.γ) * ‖u - v‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha₂_nn, abs_of_nonneg hs₂.1]
        exact mul_le_mul ((mul_le_of_le_one_right ha₂_nn hs₂.2).trans ha₂_le) (hI_d j)
          (abs_nonneg _) (Real.rpow_nonneg P.hL.le _)
      change |a₁ * s₁ * i₁ - a₂ * s₂ * i₂| ≤ _
      calc |a₁ * s₁ * i₁ - a₂ * s₂ * i₂|
          = |(a₁ - a₂) * s₁ * i₁ + a₂ * (s₁ - s₂) * i₁ + a₂ * s₂ * (i₁ - i₂)| := by rw [heq]
        _ ≤ |(a₁ - a₂) * s₁ * i₁ + a₂ * (s₁ - s₂) * i₁| + |a₂ * s₂ * (i₁ - i₂)| := abs_add_le _ _
        _ ≤ |(a₁ - a₂) * s₁ * i₁| + |a₂ * (s₁ - s₂) * i₁| + |a₂ * s₂ * (i₁ - i₂)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (L_a + 2 * P.L ^ (-P.γ)) * ‖u - v‖ := by linarith
    have hf_d : |f₁ - f₂| ≤ P.κ₁ * N * (L_a + 2 * P.L ^ (-P.γ)) * ‖u - v‖ := by
      dsimp only [f₁, f₂]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg P.hκ₁]
      have hsum_le : ∑ j : Fin N,
          |interactionWeight P.L P.γ u.2 i j * (clampSIR (u.1 i)).S * (clampSIR (u.1 j)).I -
            interactionWeight P.L P.γ v.2 i j * (clampSIR (v.1 i)).S * (clampSIR (v.1 j)).I| ≤
          (N : ℝ) * ((L_a + 2 * P.L ^ (-P.γ)) * ‖u - v‖) :=
        (Finset.sum_le_sum fun j _ ↦ hf_term j).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hsum := (Finset.abs_sum_le_sum_abs _ _).trans hsum_le
      exact (mul_le_mul_of_nonneg_left hsum P.hκ₁).trans_eq (by ring)
    have hb_d : |P.b i * (clampSIR (u.1 i)).I - P.b i * (clampSIR (v.1 i)).I| ≤
        B_sum * ‖u - v‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos (P.hb i)]
      exact mul_le_mul (Finset.single_le_sum (fun k _ ↦ (P.hb k).le) (Finset.mem_univ i))
        (hI_d i) (abs_nonneg _) hB_nn
    rw [Prod.norm_def, Prod.norm_def]
    simp only [regEpidemicDeriv, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    have hS_bd : |-f₁ - -f₂| ≤ L_W * ‖u - v‖ := by
      rw [show -f₁ - -f₂ = -(f₁ - f₂) by ring, abs_neg]
      exact hf_d.trans (by dsimp [L_W]; linarith [mul_nonneg hB_nn (norm_nonneg (u - v))])
    have hI_bd : |(f₁ - P.b i * (clampSIR (u.1 i)).I) - (f₂ - P.b i * (clampSIR (v.1 i)).I)| ≤
        L_W * ‖u - v‖ := by
      rw [show (f₁ - P.b i * (clampSIR (u.1 i)).I) - (f₂ - P.b i * (clampSIR (v.1 i)).I) =
        (f₁ - f₂) - (P.b i * (clampSIR (u.1 i)).I - P.b i * (clampSIR (v.1 i)).I) by ring]
      exact (abs_sub _ _).trans (by dsimp [L_W]; linarith)
    have hR_bd : |P.b i * (clampSIR (u.1 i)).I - P.b i * (clampSIR (v.1 i)).I| ≤ L_W * ‖u - v‖ :=
      hb_d.trans (by
        have hrem : 0 ≤ P.κ₁ * N * (L_a + 2 * P.L ^ (-P.γ)) * ‖u - v‖ :=
          mul_nonneg (mul_nonneg (mul_nonneg P.hκ₁ hN_pos.le)
            (add_nonneg hLa_nn (mul_nonneg zero_le_two (Real.rpow_nonneg P.hL.le (-P.γ)))))
            (norm_nonneg (u - v))
        dsimp [L_W]; linarith)
    exact max_le hS_bd (max_le hI_bd hR_bd)
  have hx_d : ∀ i : Fin N, ‖regPosDeriv P ε₀ u.1 u.2 i - regPosDeriv P ε₀ v.1 v.2 i‖ ≤
      L_x * ‖u - v‖ := fun i ↦ by
    have hc_le : ((Finset.univ.erase i).card : ℝ) / N ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast (Finset.card_erase_le.trans_eq (Fintype.card_fin N))
    have hsmul_pair : ∀ (ψ₁ ψ₂ p c M : ℝ) (du dv : EuclideanSpace ℝ (Fin d)),
        0 ≤ ψ₂ → ψ₂ ≤ M → |ψ₁ - ψ₂| ≤ c * ‖u - v‖ → 1 ≤ p → ‖du - dv‖ ≤ 2 * ‖u - v‖ →
        ‖ψ₁ • regPowerSmul p ε₀ du - ψ₂ • regPowerSmul p ε₀ dv‖ ≤
          (c * ε₀ ^ (1 - p) + 2 * M * (1 + p) * ε₀ ^ (-p)) * ‖u - v‖ :=
      fun ψ₁ ψ₂ p c M du dv hψ_nn hψ_le hc hp hduv ↦ by
        have heq : ψ₁ • regPowerSmul p ε₀ du - ψ₂ • regPowerSmul p ε₀ dv =
            (ψ₁ - ψ₂) • regPowerSmul p ε₀ du + ψ₂ • (regPowerSmul p ε₀ du -
              regPowerSmul p ε₀ dv) := by rw [sub_smul, smul_sub]; abel
        rw [heq]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hψ_nn]
        have ha1 := mul_le_mul hc (norm_regPowerSmul_le hp hε₀ du) (norm_nonneg _)
          (hc.trans' (abs_nonneg _))
        have hM_nn : 0 ≤ M := hψ_nn.trans hψ_le
        have hcoef : 0 ≤ M * ((1 + p) * ε₀ ^ (-p)) := by positivity
        have ha2 := mul_le_mul hψ_le (norm_regPowerSmul_sub_le hp hε₀ du dv) (norm_nonneg _) hM_nn
        calc |ψ₁ - ψ₂| * ‖regPowerSmul p ε₀ du‖ + ψ₂ * ‖regPowerSmul p ε₀ du - regPowerSmul p ε₀ dv‖
            ≤ c * ‖u - v‖ * ε₀ ^ (1 - p) + M * ((1 + p) * ε₀ ^ (-p) * ‖du - dv‖) :=
              add_le_add ha1 ha2
          _ = c * ‖u - v‖ * ε₀ ^ (1 - p) + (M * ((1 + p) * ε₀ ^ (-p))) * ‖du - dv‖ := by ring
          _ ≤ c * ‖u - v‖ * ε₀ ^ (1 - p) + (M * ((1 + p) * ε₀ ^ (-p))) * (2 * ‖u - v‖) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hduv hcoef)
          _ = (c * ε₀ ^ (1 - p) + 2 * M * (1 + p) * ε₀ ^ (-p)) * ‖u - v‖ := by ring
    have ha_sum : ‖(P.κ₂ / N) • ∑ j ∈ Finset.univ.erase i,
          attrWeight P.ε_a (clampSIR (u.1 i)) (clampSIR (u.1 j)) •
            regPowerSmul P.α ε₀ (u.2 j - u.2 i) -
        (P.κ₂ / N) • ∑ j ∈ Finset.univ.erase i,
          attrWeight P.ε_a (clampSIR (v.1 i)) (clampSIR (v.1 j)) •
            regPowerSmul P.α ε₀ (v.2 j - v.2 i)‖ ≤
        2 * P.κ₂ * (10 * ε₀ ^ (1 - P.α) + (5 + P.ε_a) * (1 + P.α) * ε₀ ^ (-P.α)) * ‖u - v‖ := by
      rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg P.hκ₂ hN_pos.le)]
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ‖attrWeight P.ε_a (clampSIR (u.1 i)) (clampSIR (u.1 j)) •
              regPowerSmul P.α ε₀ (u.2 j - u.2 i) -
            attrWeight P.ε_a (clampSIR (v.1 i)) (clampSIR (v.1 j)) •
              regPowerSmul P.α ε₀ (v.2 j - v.2 i)‖ ≤
          (10 * ε₀ ^ (1 - P.α) + 2 * (5 + P.ε_a) * (1 + P.α) * ε₀ ^ (-P.α)) *
            ‖u - v‖ := fun j _ ↦ by
        obtain ⟨hb1, hb2, hb3⟩ := attrWeight_clampSIR_bounds P.hε_a (u.1 i) (u.1 j) (v.1 i) (v.1 j)
          (hS_d i) (hI_d i) (hR_d i) (hS_d j) (hI_d j) (hR_d j)
        exact hsmul_pair _ _ P.α 10 (5 + P.ε_a) _ _ hb1 hb2 hb3 P.hα
          ((pi_pair_diff_norm_le u.2 v.2 i j).trans (by linarith))
      have hsum := ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hmul := (mul_le_mul_of_nonneg_left hsum (div_nonneg P.hκ₂ hN_pos.le)).trans_eq
        (by ring : (P.κ₂ / N) * ((Finset.univ.erase i).card *
          ((10 * ε₀ ^ (1 - P.α) + 2 * (5 + P.ε_a) * (1 + P.α) * ε₀ ^ (-P.α)) * ‖u - v‖)) =
          ((Finset.univ.erase i).card / N) *
            (P.κ₂ * (10 * ε₀ ^ (1 - P.α) + 2 * (5 + P.ε_a) * (1 + P.α) * ε₀ ^ (-P.α)) * ‖u - v‖))
      refine (hmul.trans (mul_le_of_le_one_left
        (by have := P.hκ₂; have := P.hε_a; have := P.hα; positivity) hc_le)).trans ?_
      have hκ₂_nn : 0 ≤ P.κ₂ := P.hκ₂
      have he1 : 0 ≤ 10 * ε₀ ^ (1 - P.α) := by positivity
      linarith [mul_nonneg hκ₂_nn (mul_nonneg he1 (norm_nonneg (u - v)))]
    have hr_sum : ‖(P.κ₃ / N) • ∑ j ∈ Finset.univ.erase i,
          repWeight P.ε_r (clampSIR (u.1 i)) (clampSIR (u.1 j)) •
            regPowerSmul P.β ε₀ (u.2 i - u.2 j) -
        (P.κ₃ / N) • ∑ j ∈ Finset.univ.erase i,
          repWeight P.ε_r (clampSIR (v.1 i)) (clampSIR (v.1 j)) •
            regPowerSmul P.β ε₀ (v.2 i - v.2 j)‖ ≤
        2 * P.κ₃ * (8 * ε₀ ^ (1 - P.β) + (4 + P.ε_r) * (1 + P.β) * ε₀ ^ (-P.β)) * ‖u - v‖ := by
      rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg P.hκ₃ hN_pos.le)]
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ‖repWeight P.ε_r (clampSIR (u.1 i)) (clampSIR (u.1 j)) •
              regPowerSmul P.β ε₀ (u.2 i - u.2 j) -
            repWeight P.ε_r (clampSIR (v.1 i)) (clampSIR (v.1 j)) •
              regPowerSmul P.β ε₀ (v.2 i - v.2 j)‖ ≤
          (8 * ε₀ ^ (1 - P.β) + 2 * (4 + P.ε_r) * (1 + P.β) * ε₀ ^ (-P.β)) * ‖u - v‖ := fun j _ ↦ by
        obtain ⟨hb1, hb2, hb3⟩ := repWeight_clampSIR_bounds P.hε_r (u.1 i) (u.1 j) (v.1 i) (v.1 j)
          (hS_d i) (hI_d i) (hR_d i) (hS_d j) (hI_d j) (hR_d j)
        exact hsmul_pair _ _ P.β 8 (4 + P.ε_r) _ _ hb1 hb2 hb3 P.one_lt_β.le
          ((pi_pair_diff_norm_le u.2 v.2 j i).trans (by linarith))
      have hsum := ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hmul := (mul_le_mul_of_nonneg_left hsum (div_nonneg P.hκ₃ hN_pos.le)).trans_eq
        (by ring : (P.κ₃ / N) * ((Finset.univ.erase i).card *
          ((8 * ε₀ ^ (1 - P.β) + 2 * (4 + P.ε_r) * (1 + P.β) * ε₀ ^ (-P.β)) * ‖u - v‖)) =
          ((Finset.univ.erase i).card / N) *
            (P.κ₃ * (8 * ε₀ ^ (1 - P.β) + 2 * (4 + P.ε_r) * (1 + P.β) * ε₀ ^ (-P.β)) * ‖u - v‖))
      refine (hmul.trans (mul_le_of_le_one_left
        (by have := P.hκ₃; have := P.hε_r; have := P.one_lt_β; positivity) hc_le)).trans ?_
      have hκ₃_nn : 0 ≤ P.κ₃ := P.hκ₃
      have he1 : 0 ≤ 8 * ε₀ ^ (1 - P.β) := by positivity
      linarith [mul_nonneg hκ₃_nn (mul_nonneg he1 (norm_nonneg (u - v)))]
    change ‖(regPosDeriv P ε₀ u.1 u.2 i) - (regPosDeriv P ε₀ v.1 v.2 i)‖ ≤ L_x * ‖u - v‖
    dsimp only [regPosDeriv]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (by dsimp [L_x]; linarith)
  rw [Prod.norm_def]
  exact max_le
    ((pi_norm_le_iff_of_nonneg (mul_nonneg hLW_nn (norm_nonneg _))).mpr hW_d |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((pi_norm_le_iff_of_nonneg (mul_nonneg hLx_nn (norm_nonneg _))).mpr hx_d |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private lemma invar_nonneg_of_clamp01_deriv {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf0 : 0 ≤ f 0) (hf_d : ∀ t > (0 : ℝ), HasDerivAt f (g t) t)
    (hg_nn : ∀ t > (0 : ℝ), f t < 0 → 0 ≤ g t) : ∀ t ≥ (0 : ℝ), 0 ≤ f t := by
  intro t ht
  by_contra hlt
  have hft : f t < 0 := not_le.mp hlt
  let A : Set ℝ := {s ∈ Icc 0 t | 0 ≤ f s}
  have hA_cl : IsClosed A := (hf_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici
  let t_a := sSup A
  have hta_mem : t_a ∈ A := hA_cl.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hf0⟩ ⟨t, fun _ h ↦ h.1.2⟩
  have hta_lt : t_a < t := lt_of_le_of_ne hta_mem.1.2 fun heq ↦ by
    have := hta_mem.2; rw [heq] at this; linarith
  have hneg_on : ∀ s ∈ Ioo t_a t, f s < 0 := fun s hs ↦ by_contra fun hnn ↦
    hs.1.not_ge (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hta_mem.1.1.trans hs.1.le, hs.2.le⟩,
      not_lt.mp hnn⟩)
  have hmono : MonotoneOn f (Icc t_a t) := monotoneOn_of_deriv_nonneg (convex_Icc t_a t)
    (hf_cont.mono fun s hs ↦ hta_mem.1.1.trans hs.1)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hf_d s (hta_mem.1.1.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [interior_Icc] at hs
                   rw [(hf_d s (hta_mem.1.1.trans_lt hs.1)).deriv]
                   exact hg_nn s (hta_mem.1.1.trans_lt hs.1) (hneg_on s hs))
  have hle := hmono ⟨le_rfl, hta_lt.le⟩ ⟨hta_lt.le, le_rfl⟩ hta_lt.le
  linarith [hta_mem.2]

private lemma regEpidemicDeriv_eq_epidemicDeriv {N d : ℕ} (P : FlockInteraction N)
    {W : Fin N → SIRCompartment} (hW : ∀ j, W j ∈ epidemicSimplex)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    regEpidemicDeriv P W x i = epidemicDeriv P W x i := by
  rw [epidemicDeriv_def]
  have hsum : ∑ j : Fin N, interactionWeight P.L P.γ x i j * (clampSIR (W i)).S *
      (clampSIR (W j)).I =
      ∑ j : Fin N, interactionWeight P.L P.γ x i j * (W i).S * (W j).I := by
    rw [clampSIR_eq_self (hW i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [clampSIR_eq_self (hW j)]
  dsimp only [regEpidemicDeriv]
  rw [hsum, clampSIR_eq_self (hW i)]

private lemma regPosDeriv_eq_posDeriv {N d : ℕ} (P : FlockInteraction N) {ε₀ : ℝ}
    {W : Fin N → SIRCompartment} (hW : ∀ j, W j ∈ epidemicSimplex)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ε₀ ≤ minDist x) (i : Fin N) :
    regPosDeriv P ε₀ W x i = posDeriv P W x i := by
  rw [posDeriv_def]
  dsimp only [regPosDeriv]
  congr 2
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hge : ε₀ ≤ ‖x j - x i‖ := hx.trans (minDist_le_norm x (Finset.ne_of_mem_erase hj))
    rw [clampSIR_eq_self (hW i), clampSIR_eq_self (hW j)]
    dsimp [regPowerSmul]; rw [max_eq_left hge, smul_smul]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hge : ε₀ ≤ ‖x i - x j‖ := hx.trans (minDist_le_norm x (Finset.ne_of_mem_erase hj).symm)
    rw [clampSIR_eq_self (hW i), clampSIR_eq_self (hW j)]
    dsimp [regPowerSmul]; rw [max_eq_left hge, smul_smul]

private lemma regField_mem_simplex_Ici {N d : ℕ} (P : FlockInteraction N)
    {W₀ : Fin N → SIRCompartment} (hW₀ : ∀ i, W₀ i ∈ epidemicSimplex)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {ε₀ : ℝ} {Z : ℝ → State N d}
    (hZ_sol : ODE.IsGlobalODESolutionIci (fun _ ↦ regField P ε₀) (W₀, x₀) Z) :
    ∀ t ≥ (0 : ℝ), ∀ i, (Z t).1 i ∈ epidemicSimplex := by
  let W : ℝ → Fin N → SIRCompartment := fun t ↦ (Z t).1
  let x : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ (Z t).2
  have hW_cont : ContinuousOn W (Ici 0) :=
    continuousOn_fst.comp hZ_sol.continuousOn (mapsTo_univ _ _)
  have hW0 : W 0 = W₀ := congrArg Prod.fst hZ_sol.apply_zero
  have hW_d : ∀ t ∈ Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun s ↦ W s i) (regEpidemicDeriv P (W t) (x t) i) (Ici 0) t :=
    fun t ht i ↦ ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin N → SIRCompartment)
        (Fin N → EuclideanSpace ℝ (Fin d)))).hasFDerivAt.comp_hasDerivWithinAt t
      (hZ_sol.hasDerivWithinAt ht)
  have hS_d : ∀ t > (0 : ℝ), ∀ i,
      HasDerivAt (fun s ↦ (W s i).S) (regEpidemicDeriv P (W t) (x t) i).S t := fun t ht i ↦
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((hW_d t ht.le i).hasDerivAt (Ici_mem_nhds ht))
  have hI_d : ∀ t > (0 : ℝ), ∀ i,
      HasDerivAt (fun s ↦ (W s i).I) (regEpidemicDeriv P (W t) (x t) i).I t := fun t ht i ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
      ((hW_d t ht.le i).hasDerivAt (Ici_mem_nhds ht))
  have hR_d : ∀ t > (0 : ℝ), ∀ i,
      HasDerivAt (fun s ↦ (W s i).R) (regEpidemicDeriv P (W t) (x t) i).R t := fun t ht i ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
      ((hW_d t ht.le i).hasDerivAt (Ici_mem_nhds ht))
  have hS_cont : ∀ i, ContinuousOn (fun s ↦ (W s i).S) (Ici 0) := fun i ↦
    continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn hW_cont)
  have hI_cont : ∀ i, ContinuousOn (fun s ↦ (W s i).I) (Ici 0) := fun i ↦
    (continuous_fst.comp continuous_snd).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hW_cont)
  have hR_cont : ∀ i, ContinuousOn (fun s ↦ (W s i).R) (Ici 0) := fun i ↦
    (continuous_snd.comp continuous_snd).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hW_cont)
  have hsum_eq : ∀ t ≥ (0 : ℝ), ∀ i, (W t i).S + (W t i).I + (W t i).R = 1 := fun t ht i ↦ by
    have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
    have hd : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt (fun u ↦ (W u i).S + (W u i).I + (W u i).R) 0 (Icc 0 t) s :=
      fun s hs ↦ by
        have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
          (hW_d s hs.1 i)).mono hsub
        have h2 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
          (hW_d s hs.1 i)).mono hsub
        have h3 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
          (hW_d s hs.1 i)).mono hsub
        refine ((h1.add h2).add h3).congr_deriv ?_
        dsimp [regEpidemicDeriv]; ring
    have heq := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hd ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
    rw [heq, hW0]; exact (mem_epidemicSimplex_iff.mp (hW₀ i)).2.2.2.2.2.2
  have hS_nn : ∀ t ≥ (0 : ℝ), ∀ i, 0 ≤ (W t i).S := fun t ht i ↦
    invar_nonneg_of_clamp01_deriv (hS_cont i)
      (by rw [hW0]; exact (mem_epidemicSimplex_iff.mp (hW₀ i)).1) (fun s hs ↦ hS_d s hs i)
      (fun s _ hneg ↦ by
        dsimp [regEpidemicDeriv, clampSIR]; rw [clamp01_eq_zero_of_le hneg.le]; simp) t ht
  have hI_nn : ∀ t ≥ (0 : ℝ), ∀ i, 0 ≤ (W t i).I := fun t ht i ↦
    invar_nonneg_of_clamp01_deriv (hI_cont i)
      (by rw [hW0]; exact (mem_epidemicSimplex_iff.mp (hW₀ i)).2.2.1) (fun s hs ↦ hI_d s hs i)
      (fun s _ hneg ↦ by
        dsimp [regEpidemicDeriv, clampSIR]; rw [clamp01_eq_zero_of_le hneg.le, mul_zero, sub_zero]
        exact mul_nonneg P.hκ₁ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg
          (interactionWeight_nonneg P.hL P.γ (x s) i j) (clamp01_mem_Icc _).1)
          (clamp01_mem_Icc _).1)) t ht
  have hR_nn : ∀ t ≥ (0 : ℝ), ∀ i, 0 ≤ (W t i).R := fun t ht i ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hW0]; exact (mem_epidemicSimplex_iff.mp (hW₀ i)).2.2.2.2.1
    · have hmono : MonotoneOn (fun s ↦ (W s i).R) (Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ((hR_cont i).mono Icc_subset_Ici_self)
          (fun s hs ↦ by rw [interior_Icc] at hs
                         exact (hR_d s hs.1 i).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs; rw [(hR_d s hs.1 i).deriv]
            dsimp [regEpidemicDeriv, clampSIR]
            exact mul_nonneg (P.hb i).le (clamp01_mem_Icc _).1)
      have h0 : (W 0 i).R ≤ (W t i).R := hmono ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos.le
      rw [hW0] at h0; exact (mem_epidemicSimplex_iff.mp (hW₀ i)).2.2.2.2.1.trans h0
  exact fun t ht i ↦ mem_epidemicSimplex_of_nonneg (hS_nn t ht i) (hI_nn t ht i) (hR_nn t ht i)
    (hsum_eq t ht i)

private lemma regField_isSIRFlockSolution {N d : ℕ} (P : FlockInteraction N)
    {W₀ : Fin N → SIRCompartment} (hW₀ : ∀ i, W₀ i ∈ epidemicSimplex)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {Z : ℝ → State N d}
    (hZ_sol : ODE.IsGlobalODESolutionIci (fun _ ↦ regField P ε₀) (W₀, x₀) Z)
    (hmin : ∀ t ≥ 0, ε₀ ≤ minDist (Z t).2) :
    IsSIRFlockSolution P W₀ x₀ (fun t ↦ (Z t).1) (fun t ↦ (Z t).2) := by
  let W : ℝ → Fin N → SIRCompartment := fun t ↦ (Z t).1
  let x : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ (Z t).2
  have hW_mem := regField_mem_simplex_Ici P hW₀ hZ_sol
  have hW_cont : ContinuousOn W (Ici 0) :=
    continuousOn_fst.comp hZ_sol.continuousOn (mapsTo_univ _ _)
  have hx_cont : ContinuousOn x (Ici 0) :=
    continuousOn_snd.comp hZ_sol.continuousOn (mapsTo_univ _ _)
  have hW0 : W 0 = W₀ := congrArg Prod.fst hZ_sol.apply_zero
  have hx0 : x 0 = x₀ := congrArg Prod.snd hZ_sol.apply_zero
  have hW_d : ∀ t ∈ Ici 0, ∀ i,
      HasDerivWithinAt (fun s ↦ W s i) (regEpidemicDeriv P (W t) (x t) i) (Ici 0) t :=
    fun t ht i ↦ ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin N → SIRCompartment)
        (Fin N → EuclideanSpace ℝ (Fin d)))).hasFDerivAt.comp_hasDerivWithinAt t
      (hZ_sol.hasDerivWithinAt ht)
  have hx_d : ∀ t ∈ Ici 0, ∀ i,
      HasDerivWithinAt (fun s ↦ x s i) (regPosDeriv P ε₀ (W t) (x t) i) (Ici 0) t :=
    fun t ht i ↦ ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin N → SIRCompartment)
        (Fin N → EuclideanSpace ℝ (Fin d)))).hasFDerivAt.comp_hasDerivWithinAt t
      (hZ_sol.hasDerivWithinAt ht)
  refine (isSIRFlockSolution_iff).mpr ⟨hW₀, fun t ht ↦ (minDist_pos_iff P.hN).mp
    (hε₀.trans_le (hmin t ht)), hW_cont, hx_cont, hW0, hx0, fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
  · exact (regEpidemicDeriv_eq_epidemicDeriv P (hW_mem t ht) (x t) i) ▸ hW_d t ht i
  · exact (regPosDeriv_eq_posDeriv P (hW_mem t ht) (hmin t ht) i) ▸ hx_d t ht i

private lemma isSIRFlockSolution_isGlobalODE {N d : ℕ} {P : FlockInteraction N}
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) {ε₀ : ℝ}
    (hmin : ∀ t ≥ 0, ε₀ ≤ minDist (x t)) :
    ODE.IsGlobalODESolutionIci (fun _ ↦ regField P ε₀) (W₀, x₀) (fun t ↦ (W t, x t)) := by
  refine (ODE.isGlobalODESolutionIci_iff).mpr ⟨hSol.continuousOn_W.prodMk hSol.continuousOn_x,
    by rw [hSol.W_zero, hSol.x_zero], fun t ht ↦ ?_⟩
  have hW_t := (hasDerivWithinAt_pi.mpr fun i ↦ hSol.hasDerivWithinAt_W ht i)
  have hx_t := (hasDerivWithinAt_pi.mpr fun i ↦ hSol.hasDerivWithinAt_x ht i)
  refine (hW_t.prodMk hx_t).congr_deriv ?_
  have hW_mem := fun i ↦ hSol.mem_simplex ht i
  exact Prod.ext
    (funext fun i ↦ (regEpidemicDeriv_eq_epidemicDeriv P hW_mem (x t) i).symm)
    (funext fun i ↦ (regPosDeriv_eq_posDeriv P hW_mem (hmin t ht) i).symm)

private lemma regField_minDist_ge {N d : ℕ} (P : FlockInteraction N)
    {W₀ : Fin N → SIRCompartment} (hW₀ : ∀ i, W₀ i ∈ epidemicSimplex)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀)
    {δ₁ ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε_lt : ε₀ < δ₁)
    (hunif : ∀ {T : ℝ}, 0 ≤ T → ∀ {W : ℝ → Fin N → SIRCompartment}
      {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)},
      x 0 = x₀ →
      (∀ t ∈ Icc 0 T, ∀ i, W t i ∈ epidemicSimplex) →
      (∀ t ∈ Icc 0 T, IsNoncollisional (x t)) →
      ContinuousOn x (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) t) →
      ∀ t ∈ Icc 0 T, δ₁ ≤ minDist (x t))
    {Z : ℝ → State N d}
    (hZ_sol : ODE.IsGlobalODESolutionIci (fun _ ↦ regField P ε₀) (W₀, x₀) Z) :
    ∀ t ≥ (0 : ℝ), δ₁ ≤ minDist (Z t).2 := by
  let W : ℝ → Fin N → SIRCompartment := fun t ↦ (Z t).1
  let x : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ (Z t).2
  have hx_cont : ContinuousOn x (Ici 0) :=
    continuousOn_snd.comp hZ_sol.continuousOn (mapsTo_univ _ _)
  have hx0 : x 0 = x₀ := congrArg Prod.snd hZ_sol.apply_zero
  have hx_d : ∀ t ∈ Ici 0, ∀ i,
      HasDerivWithinAt (fun s ↦ x s i) (regPosDeriv P ε₀ (W t) (x t) i) (Ici 0) t :=
    fun t ht i ↦ ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin N → SIRCompartment)
        (Fin N → EuclideanSpace ℝ (Fin d)))).hasFDerivAt.comp_hasDerivWithinAt t
      (hZ_sol.hasDerivWithinAt ht)
  have hx₀_ge : δ₁ ≤ minDist x₀ := by
    have h0 := hunif (T := 0) le_rfl (rfl : (fun _ : ℝ ↦ x₀) 0 = x₀) (fun _ _ ↦ hW₀)
      (fun _ _ ↦ (minDist_pos_iff P.hN).mp hx₀) continuousOn_const
      (fun _ hs ↦ False.elim (lt_asymm hs.1 hs.2)) 0 ⟨le_rfl, le_rfl⟩
    exact h0
  intro t ht
  by_contra hlt
  have ht_lt : minDist (x t) < δ₁ := not_le.mp hlt
  let S_bad : Set ℝ := {s ∈ Icc 0 t | minDist (x s) ≤ ε₀}
  have hS_bdd : BddBelow S_bad := ⟨0, fun _ (h : _ ∈ S_bad) ↦ h.1.1⟩
  have hex_T : ∃ T_chk ∈ Icc 0 t, (∀ s ∈ Icc 0 T_chk, ε₀ ≤ minDist (x s)) ∧
      minDist (x T_chk) < δ₁ := by
    by_cases hne : S_bad.Nonempty
    · have hS_cl : IsClosed S_bad := ((continuous_minDist.comp_continuousOn
        (hx_cont.mono Icc_subset_Ici_self)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic)
      let T_chk := sInf S_bad
      have hT_mem : T_chk ∈ S_bad := hS_cl.csInf_mem hne hS_bdd
      have hT_pos : 0 < T_chk := lt_of_le_of_ne hT_mem.1.1 fun heq ↦ by
        have h0_le : minDist (x 0) ≤ ε₀ := heq ▸ hT_mem.2
        rw [hx0] at h0_le
        exact hε_lt.not_ge (hx₀_ge.trans h0_le)
      refine ⟨T_chk, hT_mem.1, fun s hs ↦ ?_, hT_mem.2.trans_lt hε_lt⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hlt_T
      · have h_ici_mem : Ici (0 : ℝ) ∈ 𝓝[<] T_chk :=
          mem_of_superset (Ico_mem_nhdsLT hT_pos) fun u hu ↦ hu.1
        have hlim : Tendsto (fun u ↦ minDist (x u)) (𝓝[<] T_chk) (𝓝 (minDist (x T_chk))) :=
          (continuous_minDist.comp_continuousOn hx_cont T_chk hT_mem.1.1).tendsto.mono_left
            (nhdsWithin_le_of_mem h_ici_mem)
        have hev : ∀ᶠ u in 𝓝[<] T_chk, ε₀ ≤ minDist (x u) := by
          filter_upwards [Ico_mem_nhdsLT hT_pos] with u hu
          exact le_of_lt <| by_contra fun hle ↦
            hu.2.not_ge (csInf_le hS_bdd
              (⟨⟨hu.1, hu.2.le.trans hT_mem.1.2⟩, not_lt.mp hle⟩ : u ∈ S_bad))
        exact isClosed_Ici.mem_of_tendsto hlim hev
      · exact le_of_lt <| by_contra fun hle ↦
          hlt_T.not_ge (csInf_le hS_bdd
            (⟨⟨hs.1, hs.2.trans hT_mem.1.2⟩, not_lt.mp hle⟩ : s ∈ S_bad))
    · refine ⟨t, ⟨ht, le_rfl⟩,
        fun s hs ↦ by_contra fun hlt_s ↦ hne ⟨s, hs, (not_le.mp hlt_s).le⟩, ht_lt⟩
  obtain ⟨T_chk, hT_mem, hge_eps, hT_lt⟩ := hex_T
  have hW_mem_T : ∀ s ∈ Icc 0 T_chk, ∀ i, W s i ∈ epidemicSimplex := fun s hs i ↦
    regField_mem_simplex_Ici P hW₀ hZ_sol s hs.1 i
  have hlb : δ₁ ≤ minDist (x T_chk) := hunif hT_mem.1 hx0 hW_mem_T
    (fun s hs ↦ (minDist_pos_iff P.hN).mp (hε₀.trans_le (hge_eps s hs)))
    (hx_cont.mono Icc_subset_Ici_self)
    (fun s hs i ↦ by
      rw [← regPosDeriv_eq_posDeriv P (hW_mem_T s (Ioo_subset_Icc_self hs))
        (hge_eps s (Ioo_subset_Icc_self hs)) i]
      exact (hx_d s hs.1.le i).hasDerivAt (Ici_mem_nhds hs.1)) T_chk ⟨hT_mem.1, le_rfl⟩
  exact absurd hlb hT_lt.not_ge

private lemma exists_isSIRFlockSolution {N d : ℕ} (P : FlockInteraction N) (hκ₃ : 0 < P.κ₃)
    {W₀ : Fin N → SIRCompartment} (hW₀ : ∀ i, W₀ i ∈ epidemicSimplex)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀) :
    ∃ W x, IsSIRFlockSolution P W₀ x₀ W x := by
  obtain ⟨δ₁, hδ₁, hunif⟩ := theorem_5_1_lower_uniform P hκ₃ hx₀
  let ε₀ : ℝ := δ₁ / 2
  have hε₀ : 0 < ε₀ := half_pos hδ₁
  have hε_lt : ε₀ < δ₁ := half_lt_self hδ₁
  obtain ⟨L_vf, _, hvf_lip⟩ := regField_lipschitz P (d := d) hε₀
  obtain ⟨Z, hZ_sol⟩ := ODE.exists_isGlobalODESolutionIci (f := fun _ : ℝ ↦ regField P ε₀)
    (L := fun _ : ℝ ↦ L_vf) continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ ↦ hvf_lip) (W₀, x₀)
  have hmin_ge : ∀ t ≥ (0 : ℝ), δ₁ ≤ minDist (Z t).2 :=
    regField_minDist_ge P hW₀ hx₀ hε₀ hε_lt hunif hZ_sol
  exact ⟨fun t ↦ (Z t).1, fun t ↦ (Z t).2,
    regField_isSIRFlockSolution P hW₀ hε₀ hZ_sol fun t ht ↦ hε_lt.le.trans (hmin_ge t ht)⟩

private lemma unique_isSIRFlockSolution {N d : ℕ} (P : FlockInteraction N)
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀)
    {W x W' x' : _} (hSol : IsSIRFlockSolution P W₀ x₀ W x)
    (hSol' : IsSIRFlockSolution P W₀ x₀ W' x') :
    EqOn W' W (Ici 0) ∧ EqOn x' x (Ici 0) := by
  obtain ⟨δ₁, hδ₁, hmin⟩ := theorem_5_1_lower hx₀ hSol
  obtain ⟨δ₁', hδ₁', hmin'⟩ := theorem_5_1_lower hx₀ hSol'
  let ε_u : ℝ := min δ₁ δ₁'
  have hε_u : 0 < ε_u := lt_min hδ₁ hδ₁'
  obtain ⟨L_u, _, hu_lip⟩ := regField_lipschitz P (d := d) hε_u
  have hODE1 := isSIRFlockSolution_isGlobalODE hSol (ε₀ := ε_u) fun t ht ↦
    (min_le_left δ₁ δ₁').trans (hmin t ht)
  have hODE2 := isSIRFlockSolution_isGlobalODE hSol' (ε₀ := ε_u) fun t ht ↦
    (min_le_right δ₁ δ₁').trans (hmin' t ht)
  have heq := ODE.eqOn_of_isGlobalODESolutionIci (f := fun _ : ℝ ↦ regField P ε_u)
    (L := fun _ : ℝ ↦ L_u) continuousOn_const (fun _ _ ↦ hu_lip) hODE2 hODE1
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

/-- **Theorem 2.2 (`\label{T2.2}`, `SIR.tex` lines 482–487)**: under non-collisional initial
positions `0 < minDist x₀`, admissible initial epidemic states `∀ i, W₀ i ∈ epidemicSimplex`, and
strict repulsive coupling `0 < P.κ₃`, there exists a unique global classical non-collisional
solution `(W, x)` to the SIR-flock system `\eqref{A-1}` on `[0, ∞)`. -/
theorem theorem_2_2 {N d : ℕ} (P : FlockInteraction N) (hκ₃ : 0 < P.κ₃)
    {W₀ : Fin N → SIRCompartment} (hW₀ : ∀ i, W₀ i ∈ epidemicSimplex)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀) :
    ∃ W x, IsSIRFlockSolution P W₀ x₀ W x ∧
      ∀ W' x', IsSIRFlockSolution P W₀ x₀ W' x' → EqOn W' W (Ici 0) ∧ EqOn x' x (Ici 0) := by
  obtain ⟨W, x, hSol⟩ := exists_isSIRFlockSolution P hκ₃ hW₀ hx₀
  exact ⟨W, x, hSol, fun W' x' hSol' ↦ unique_isSIRFlockSolution P hx₀ hSol hSol'⟩

/-- Finite-time uniqueness corollary of Theorem 2.2: any two global solutions on
`[0, ∞)` with the same initial state coincide on every finite interval `[0, T]`. -/
theorem theorem_2_2_Icc {N d : ℕ} (P : FlockInteraction N) (hκ₃ : 0 < P.κ₃)
    {W₀ : Fin N → SIRCompartment} (hW₀ : ∀ i, W₀ i ∈ epidemicSimplex)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀) (T : ℝ) :
    ∃ W x, IsSIRFlockSolution P W₀ x₀ W x ∧
      ∀ W' x', IsSIRFlockSolution P W₀ x₀ W' x' → EqOn W' W (Icc 0 T) ∧ EqOn x' x (Icc 0 T) := by
  obtain ⟨W, x, hSol, huniq⟩ := theorem_2_2 P hκ₃ hW₀ hx₀
  exact ⟨W, x, hSol, fun W' x' hSol' ↦ ⟨(huniq W' x' hSol').1.mono Icc_subset_Ici_self,
    (huniq W' x' hSol').2.mono Icc_subset_Ici_self⟩⟩

end Papers.arxiv_2110_15539
