module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengru Fang, Jingjing Wang, Yong Ren, Zhu
   Han, H. Vincent Poor, Lajos Hanzo, "Age of Information in Energy Harvesting Aided Massive
   Multiple Access Networks", arXiv:2112.12326 (v1), https://arxiv.org/abs/2112.12326. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_12326.AoIFoundations
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Global Log-Variable Convexity and DC Decomposition of Peak AoI

Formalizes the global log-variable convexity and Difference-of-Convex (DC) repair for the peak
AoI optimization problems of Fang et al. (`arXiv:2112.12326v1`) under the change of variables
`(u, v, τ_s) = (log λ, log τ_b, τ_s)` for `logPeakAoIMV` and
`(u, v, w) = (log λ, log τ_b, log M)` for `logPeakAoIST` on `{p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0}`:

- **MV log-transformed peak AoI**: `logPeakAoIMV` and global convexity (`convexOn_logPeakAoIMV`)
  via geometric-series expansion of the queueing term.
- **ST log-transformed peak AoI**: `logPeakAoIST`, convex/concave components `logSTConvex` and
  `logSTConcave`, exact DC identity (`logPeakAoIST_eq_add`), convexity of `logSTConvex`
  (`convexOn_logSTConvex`), global concavity of `logSTConcave` (`concaveOn_logSTConcave`), and
  direct global convexity of `logPeakAoIST` (`convexOn_logPeakAoIST`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2112_12326

open scoped Topology
open Set

public section

/-- Log-transformed MV peak AoI `logPeakAoIMV (u, v, τ_s) := peakAoIMV (exp u) (exp v) τ_s`. -/
noncomputable def logPeakAoIMV (p : ℝ × ℝ × ℝ) : ℝ :=
  peakAoIMV (Real.exp p.1) (Real.exp p.2.1) p.2.2

/-- Unapplied definitional equality for `logPeakAoIMV`. -/
theorem logPeakAoIMV_def : logPeakAoIMV = fun (p : ℝ × ℝ × ℝ) ↦
    peakAoIMV (Real.exp p.1) (Real.exp p.2.1) p.2.2 := by unfold logPeakAoIMV; rfl

/-- Pointwise evaluation of `logPeakAoIMV`. -/
@[simp, grind =]
theorem logPeakAoIMV_apply (p : ℝ × ℝ × ℝ) : logPeakAoIMV p =
    peakAoIMV (Real.exp p.1) (Real.exp p.2.1) p.2.2 := by unfold logPeakAoIMV; rfl

private lemma convex_logStabilityDomain : Convex ℝ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0} := by
  have hlin : (LinearMap.fst ℝ ℝ (ℝ × ℝ) +
      LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ⁻¹' Iio (0 : ℝ) =
      {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0} := by ext p; simp
  rw [← hlin]; exact (convex_Iio (0 : ℝ)).linear_preimage _

private lemma logQueueTerm_eq_tsum {u v : ℝ} (huv : u + v < 0) :
    Real.exp u * (Real.exp v) ^ 2 / (2 * (1 - Real.exp u * Real.exp v)) =
      (1 / 2) * ∑' m : ℕ, Real.exp (((m : ℝ) + 1) * u + ((m : ℝ) + 2) * v) := by
  have hr1 : Real.exp (u + v) < 1 := Real.exp_lt_one_iff.mpr huv
  have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left
    (Real.exp (u + 2 * v))
  have hterm : ∀ m : ℕ, Real.exp (u + 2 * v) * (Real.exp (u + v)) ^ m =
      Real.exp (((m : ℝ) + 1) * u + ((m : ℝ) + 2) * v) := fun m ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have htsum : ∑' m : ℕ, Real.exp (((m : ℝ) + 1) * u + ((m : ℝ) + 2) * v) =
      Real.exp (u + 2 * v) * (1 - Real.exp (u + v))⁻¹ := by
    simp_rw [← hterm]; exact hgeom.tsum_eq
  rw [htsum, Real.exp_add, show Real.exp (2 * v) = (Real.exp v) ^ 2 by
    rw [show (2 * v : ℝ) = (2 : ℕ) * v by norm_num, Real.exp_nat_mul], Real.exp_add]
  have hden : 1 - Real.exp u * Real.exp v ≠ 0 :=
    sub_ne_zero.mpr (by rw [← Real.exp_add]; exact hr1.ne')
  field_simp [hden]

private lemma summable_logQueueTerm {u v : ℝ} (huv : u + v < 0) :
    Summable (fun m : ℕ ↦ Real.exp (((m : ℝ) + 1) * u + ((m : ℝ) + 2) * v)) := by
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr huv)).mul_left (Real.exp (u + 2 * v))).congr fun m ↦ ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

private lemma convexOn_logQueueTerm :
    ConvexOn ℝ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0}
      (fun p ↦ Real.exp p.1 * (Real.exp p.2.1) ^ 2 /
        (2 * (1 - Real.exp p.1 * Real.exp p.2.1))) := by
  refine ⟨convex_logStabilityDomain, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hz : (a • x + b • y).1 + (a • x + b • y).2.1 < 0 := convex_logStabilityDomain hx hy ha hb hab
  dsimp only; rw [logQueueTerm_eq_tsum hx, logQueueTerm_eq_tsum hy, logQueueTerm_eq_tsum hz]
  have hsx := summable_logQueueTerm hx; have hsy := summable_logQueueTerm hy
  have hterm_le : ∀ m : ℕ,
      Real.exp (((m : ℝ) + 1) * (a • x + b • y).1 + ((m : ℝ) + 2) * (a • x + b • y).2.1) ≤
        a * Real.exp (((m : ℝ) + 1) * x.1 + ((m : ℝ) + 2) * x.2.1) +
          b * Real.exp (((m : ℝ) + 1) * y.1 + ((m : ℝ) + 2) * y.2.1) := by
    intro m
    have hcomb : ((m : ℝ) + 1) * (a • x + b • y).1 + ((m : ℝ) + 2) * (a • x + b • y).2.1 =
        a • (((m : ℝ) + 1) * x.1 + ((m : ℝ) + 2) * x.2.1) +
          b • (((m : ℝ) + 1) * y.1 + ((m : ℝ) + 2) * y.2.1) := by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
    rw [hcomb]; simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have htsum_le := (summable_logQueueTerm hz).tsum_le_tsum hterm_le
    ((hsx.mul_left a).add (hsy.mul_left b))
  rw [Summable.tsum_add (hsx.mul_left a) (hsy.mul_left b), tsum_mul_left, tsum_mul_left] at htsum_le
  simp only [smul_eq_mul]; linarith

private lemma convexOn_exp_snd :
    ConvexOn ℝ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0} (fun p : ℝ × ℝ × ℝ ↦ Real.exp p.2.1) :=
  (convexOn_exp.comp_linearMap
    (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))).subset
    (subset_univ _) convex_logStabilityDomain

private lemma convexOn_half_exp_neg_fst :
    ConvexOn ℝ univ (fun p : ℝ × ℝ × ℝ ↦ Real.exp (-p.1) / 2) := by
  refine ((convexOn_exp.comp_linearMap (-(LinearMap.fst ℝ ℝ (ℝ × ℝ)))).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr fun p _ ↦ ?_
  simp only [Function.comp_apply, LinearMap.neg_apply, LinearMap.fst_apply, smul_eq_mul]; ring

private lemma convexOn_half_exp_sub :
    ConvexOn ℝ univ (fun p : ℝ × ℝ × ℝ ↦ Real.exp (p.2.2 - p.1) / 2) := by
  refine ((convexOn_exp.comp_linearMap
    ((LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) - LinearMap.fst ℝ ℝ (ℝ × ℝ))).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr fun p _ ↦ ?_
  simp only [Function.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply, smul_eq_mul]; ring

/-- Global log-variable convexity: `logPeakAoIMV` is convex on `{p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0}`.
-/
theorem convexOn_logPeakAoIMV :
    ConvexOn ℝ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0} logPeakAoIMV := by
  have hS := convex_logStabilityDomain
  have h2 : ConvexOn ℝ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0} (fun p : ℝ × ℝ × ℝ ↦ (Real.exp p.1)⁻¹) :=
    ((convexOn_exp.comp_linearMap (-(LinearMap.fst ℝ ℝ (ℝ × ℝ)))).subset
      (subset_univ _) hS).congr fun p _ ↦ by simp [Real.exp_neg]
  have h3 : ConvexOn ℝ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0} (fun p : ℝ × ℝ × ℝ ↦ p.2.2 / 2) := by
    refine (((convexOn_id convex_univ).comp_linearMap
      ((1 / 2 : ℝ) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)))).subset
      (subset_univ _) hS).congr fun p _ ↦ ?_
    simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.snd_apply, id_eq, smul_eq_mul]; ring
  refine (((convexOn_exp_snd.add convexOn_logQueueTerm).add h2).add h3).congr fun p _ ↦ ?_
  simp only [logPeakAoIMV_apply, peakAoIMV_apply, Pi.add_apply]

/-- Log-transformed ST peak AoI `logPeakAoIST (u, v, w) := peakAoIST (exp u) (exp v) (exp w)`. -/
noncomputable def logPeakAoIST (p : ℝ × ℝ × ℝ) : ℝ :=
  peakAoIST (Real.exp p.1) (Real.exp p.2.1) (Real.exp p.2.2)

/-- Unapplied definitional equality for `logPeakAoIST`. -/
theorem logPeakAoIST_def : logPeakAoIST = fun (p : ℝ × ℝ × ℝ) ↦
    peakAoIST (Real.exp p.1) (Real.exp p.2.1) (Real.exp p.2.2) := by unfold logPeakAoIST; rfl

/-- Pointwise evaluation of `logPeakAoIST`. -/
@[simp, grind =]
theorem logPeakAoIST_apply (p : ℝ × ℝ × ℝ) : logPeakAoIST p =
    peakAoIST (Real.exp p.1) (Real.exp p.2.1) (Real.exp p.2.2) := by unfold logPeakAoIST; rfl

/-- Convex component of the log-variable DC decomposition of `logPeakAoIST`. -/
noncomputable def logSTConvex (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.exp p.2.1 +
    Real.exp p.1 * (Real.exp p.2.1) ^ 2 / (2 * (1 - Real.exp p.1 * Real.exp p.2.1)) +
    Real.exp (-p.1) + Real.exp (p.2.2 - p.1) / 2

/-- Unapplied definitional equality for `logSTConvex`. -/
theorem logSTConvex_def : logSTConvex = fun (p : ℝ × ℝ × ℝ) ↦
    Real.exp p.2.1 +
      Real.exp p.1 * (Real.exp p.2.1) ^ 2 / (2 * (1 - Real.exp p.1 * Real.exp p.2.1)) +
      Real.exp (-p.1) + Real.exp (p.2.2 - p.1) / 2 := by unfold logSTConvex; rfl

/-- Pointwise evaluation of `logSTConvex`. -/
@[simp, grind =]
theorem logSTConvex_apply (p : ℝ × ℝ × ℝ) : logSTConvex p =
    Real.exp p.2.1 +
      Real.exp p.1 * (Real.exp p.2.1) ^ 2 / (2 * (1 - Real.exp p.1 * Real.exp p.2.1)) +
      Real.exp (-p.1) + Real.exp (p.2.2 - p.1) / 2 := by unfold logSTConvex; rfl

/-- Concave component `-(exp (-p.1) / 2)` of the log-variable DC decomposition of `logPeakAoIST`. -/
noncomputable def logSTConcave (p : ℝ × ℝ × ℝ) : ℝ := -(Real.exp (-p.1) / 2)

/-- Unapplied definitional equality for `logSTConcave`. -/
theorem logSTConcave_def : logSTConcave = fun (p : ℝ × ℝ × ℝ) ↦ -(Real.exp (-p.1) / 2) := by
  unfold logSTConcave; rfl

/-- Pointwise evaluation of `logSTConcave`. -/
@[simp, grind =]
theorem logSTConcave_apply (p : ℝ × ℝ × ℝ) : logSTConcave p = -(Real.exp (-p.1) / 2) := by
  unfold logSTConcave; rfl

/-- Exact DC identity `logPeakAoIST p = logSTConvex p + logSTConcave p`. -/
theorem logPeakAoIST_eq_add (p : ℝ × ℝ × ℝ) :
    logPeakAoIST p = logSTConvex p + logSTConcave p := by
  rw [logPeakAoIST_apply, peakAoIST_apply, logSTConvex_apply, logSTConcave_apply,
    Real.exp_sub, Real.exp_neg]
  field_simp [(Real.exp_pos p.1).ne']; ring

/-- `logSTConvex` is convex on `{p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0}`. -/
theorem convexOn_logSTConvex : ConvexOn ℝ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0} logSTConvex := by
  have hS := convex_logStabilityDomain
  have h2 := (convexOn_exp.comp_linearMap (-(LinearMap.fst ℝ ℝ (ℝ × ℝ)))).subset (subset_univ _) hS
  have h3 := convexOn_half_exp_sub.subset (subset_univ _) hS
  exact (((convexOn_exp_snd.add convexOn_logQueueTerm).add h2).add h3).congr fun p _ ↦ by
    simp only [logSTConvex_apply, Pi.add_apply, Function.comp_apply, LinearMap.neg_apply,
      LinearMap.fst_apply]

/-- `logSTConcave` is globally concave on `ℝ × ℝ × ℝ`. -/
theorem concaveOn_logSTConcave : ConcaveOn ℝ univ logSTConcave :=
  convexOn_half_exp_neg_fst.neg.congr fun p _ ↦ by simp [logSTConcave_apply]

/-- `logPeakAoIST` itself is globally convex on `{p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0}`. -/
theorem convexOn_logPeakAoIST : ConvexOn ℝ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 0} logPeakAoIST := by
  have hS := convex_logStabilityDomain
  have h2 := convexOn_half_exp_neg_fst.subset (subset_univ _) hS
  have h3 := convexOn_half_exp_sub.subset (subset_univ _) hS
  refine (((convexOn_exp_snd.add convexOn_logQueueTerm).add h2).add h3).congr fun p _ ↦ ?_
  simp only [logPeakAoIST_apply, peakAoIST_apply, Pi.add_apply, Real.exp_sub, Real.exp_neg]
  field_simp [(Real.exp_pos p.1).ne']; ring

end

end Papers.arxiv_2112_12326
