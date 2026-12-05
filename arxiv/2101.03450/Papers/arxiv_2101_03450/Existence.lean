module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2101_03450.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_03450.ODETools
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Global Classical Existence for the Stuart–Landau and Perturbed LHS-AC Systems

Global classical well-posedness on `[0, ∞)` for the Stuart–Landau coupling-gain reduced
system (`IsSLSol`) and the perturbed / asymptotically Stuart–Landau system (`IsAsympSLSol`)
with initial state data on the hermitian unit sphere (`∀ j, ‖z0 j‖ = 1`), under both the
anti-Hebbian and Hebbian adaptive coupling laws.

The proof constructs a coordinatewise-clamped globally Lipschitz autonomous vector field on
the finite-dimensional real Banach space of ensemble trajectories, obtains a global `C¹`
integral curve via `ODE.globalSolution`, and closes an escape-time bootstrap using unit-sphere
invariance (`TauCeti.eq_zero_on_interval_of_deriv_le_mul`) together with linear differential
inequality comparison bounds for the coupling gains.

## Main declarations

- `exists_isAsympSLSol_of_bdd_law`: global existence for `IsAsympSLSol` with zero rotational
  forcing and any coupling law locally Lipschitz on bounded sets and bounded by `4` on the
  hermitian unit sphere.
- `exists_isSLSol_of_bdd_law`: corresponding global existence for `IsSLSol`.
- `exists_isAsympSLSol_antiHebbian`, `exists_isAsympSLSol_hebbian`: specializations of
  `exists_isAsympSLSol_of_bdd_law` to `antiHebbianLaw` and `hebbianLaw`.
- `exists_isSLSol_antiHebbian`, `exists_isSLSol_hebbian`: specializations of
  `exists_isSLSol_of_bdd_law` to `antiHebbianLaw` and `hebbianLaw`.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 2 (`L2.4`, Cauchy–Lipschitz global well-posedness)
  - Section 3 (`C-1-2`, `C-2-0`, `E-1-7`, `NE-4`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter Set Topology
open scoped NNReal

section ClampedLipschitzHelpers

private def clampR (R x : ℝ) : ℝ :=
  max (-R) (min R x)

private lemma clampR_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampR R x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  simp only [clampR, min_eq_right h2, max_eq_right h1]

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampR R x| ≤ R := by
  rw [abs_le]
  exact ⟨le_max_left (-R) (min R x), max_le (by linarith) (min_le_left R x)⟩

private lemma abs_min_sub_min_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  have hxy : x - y ≤ |x - y| := le_abs_self (x - y)
  have hyx : y - x ≤ |x - y| := by rw [← abs_sub_comm]; exact le_abs_self (y - x)
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
  · simp [min_eq_left hax, min_eq_left hay]
  · rw [min_eq_left hax, min_eq_right hya, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hxa, min_eq_left hay, abs_le]; exact ⟨by linarith, by linarith⟩
  · simp [min_eq_right hxa, min_eq_right hya]

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  have hxy : x - y ≤ |x - y| := le_abs_self (x - y)
  have hyx : y - x ≤ |x - y| := by rw [← abs_sub_comm]; exact le_abs_self (y - x)
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
  · simp [max_eq_right hax, max_eq_right hay]
  · rw [max_eq_right hax, max_eq_left hya, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left hxa, max_eq_right hay, abs_le]; exact ⟨by linarith, by linarith⟩
  · simp [max_eq_left hxa, max_eq_left hya]

private lemma lipschitzWith_clampR (R : ℝ) : LipschitzWith 1 (clampR R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clampR]
  exact (abs_max_sub_max_le (-R) (min R x) (min R y)).trans (abs_min_sub_min_le R x y)

private def clampC (R : ℝ) (z : ℂ) : ℂ :=
  ⟨clampR R z.re, clampR R z.im⟩

private lemma clampC_eq_self {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) : clampC R z = z := by
  apply Complex.ext
  · exact clampR_eq_self ((Complex.abs_re_le_norm z).trans hz)
  · exact clampR_eq_self ((Complex.abs_im_le_norm z).trans hz)

private lemma norm_clampC_sq_le {R : ℝ} (hR : 0 ≤ R) (z : ℂ) :
    ‖clampC R z‖ ^ 2 ≤ 2 * R ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : |clampR R z.re| ≤ R := abs_clampR_le hR z.re
  have him : |clampR R z.im| ≤ R := abs_clampR_le hR z.im
  have hre2 : clampR R z.re * clampR R z.re ≤ R ^ 2 := by
    have := sq_le_sq.mpr (hre.trans (le_abs_self R))
    nlinarith
  have him2 : clampR R z.im * clampR R z.im ≤ R ^ 2 := by
    have := sq_le_sq.mpr (him.trans (le_abs_self R))
    nlinarith
  dsimp [clampC]
  linarith

private lemma dist_clampC_sq_le (R : ℝ) (z w : ℂ) :
    ‖clampC R z - clampC R w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  have h1 : |clampR R z.re - clampR R w.re| ≤ |z.re - w.re| := by
    simpa [Real.dist_eq] using (lipschitzWith_clampR R).dist_le_mul z.re w.re
  have h2 : |clampR R z.im - clampR R w.im| ≤ |z.im - w.im| := by
    simpa [Real.dist_eq] using (lipschitzWith_clampR R).dist_le_mul z.im w.im
  have h1sq : (clampR R z.re - clampR R w.re) ^ 2 ≤ (z.re - w.re) ^ 2 := sq_le_sq.mpr h1
  have h2sq : (clampR R z.im - clampR R w.im) ^ 2 ≤ (z.im - w.im) ^ 2 := sq_le_sq.mpr h2
  dsimp [clampC]
  nlinarith

private noncomputable def clampVec {d : ℕ} (R : ℝ)
    (u : EuclideanSpace ℂ (Fin (d + 1))) : EuclideanSpace ℂ (Fin (d + 1)) :=
  WithLp.toLp 2 fun α ↦ clampC R (u α)

private lemma clampVec_eq_self {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {u : EuclideanSpace ℂ (Fin (d + 1))} (hu : ‖u‖ ≤ R) :
    clampVec R u = u := by
  ext α
  change clampC R (u α) = u α
  refine clampC_eq_self ?_
  have hsq : ‖u α‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun β _ ↦ sq_nonneg ‖u β‖) (Finset.mem_univ α)
  have hRsq : ‖u α‖ ^ 2 ≤ R ^ 2 := hsq.trans (by nlinarith [norm_nonneg u])
  nlinarith [norm_nonneg (u α)]

private lemma norm_clampVec_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (u : EuclideanSpace ℂ (Fin (d + 1))) :
    ‖clampVec R u‖ ≤ Real.sqrt (2 * (d + 1 : ℝ)) * R := by
  have hsq : ‖clampVec R u‖ ^ 2 ≤ (2 * (d + 1 : ℝ)) * R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ α : Fin (d + 1), ‖clampC R (u α)‖ ^ 2
        ≤ ∑ _α : Fin (d + 1), (2 * R ^ 2) :=
          Finset.sum_le_sum fun α _ ↦ norm_clampC_sq_le hR (u α)
      _ = (d + 1 : ℝ) * (2 * R ^ 2) := by simp
      _ = (2 * (d + 1 : ℝ)) * R ^ 2 := by ring
  have hrhs_nn : 0 ≤ Real.sqrt (2 * (d + 1 : ℝ)) * R := by positivity
  have hrhs_sq : (Real.sqrt (2 * (d + 1 : ℝ)) * R) ^ 2 = (2 * (d + 1 : ℝ)) * R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (clampVec R u)]

private lemma lipschitzWith_clampVec {d : ℕ} (R : ℝ) :
    LipschitzWith 1 (clampVec (d := d) R) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsq : ‖clampVec R u - clampVec R v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    exact dist_clampC_sq_le R (u α) (v α)
  nlinarith [norm_nonneg (clampVec R u - clampVec R v), norm_nonneg (u - v)]

private def IsBddLip {X F : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup F]
    (f : X → F) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K f) ∧ (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)

private lemma isBddLip_const {X F : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup F]
    (c : F) : IsBddLip (fun _ : X ↦ c) :=
  ⟨⟨0, LipschitzWith.const c⟩, ⟨‖c‖, fun _ ↦ le_rfl⟩⟩

private lemma IsBddLip.add {X F : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup F]
    {f g : X → F} (hf : IsBddLip f) (hg : IsBddLip g) :
    IsBddLip (fun x ↦ f x + g x) := by
  obtain ⟨⟨Kf, hKf⟩, ⟨Mf, hMf⟩⟩ := hf
  obtain ⟨⟨Kg, hKg⟩, ⟨Mg, hMg⟩⟩ := hg
  refine ⟨⟨Kf + Kg, hKf.add hKg⟩, ⟨Mf + Mg, fun x ↦ ?_⟩⟩
  exact (norm_add_le (f x) (g x)).trans (add_le_add (hMf x) (hMg x))

private lemma IsBddLip.sub {X F : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup F]
    {f g : X → F} (hf : IsBddLip f) (hg : IsBddLip g) :
    IsBddLip (fun x ↦ f x - g x) := by
  obtain ⟨⟨Kf, hKf⟩, ⟨Mf, hMf⟩⟩ := hf
  obtain ⟨⟨Kg, hKg⟩, ⟨Mg, hMg⟩⟩ := hg
  refine ⟨⟨Kf + Kg, ?_⟩, ⟨Mf + Mg, fun x ↦ ?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, show f x - g x - (f y - g y) = (f x - f y) - (g x - g y) by abel]
    calc ‖(f x - f y) - (g x - g y)‖
        ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_sub_le _ _
      _ = dist (f x) (f y) + dist (g x) (g y) := by rw [dist_eq_norm, dist_eq_norm]
      _ ≤ Kf * dist x y + Kg * dist x y := add_le_add (hKf.dist_le_mul x y) (hKg.dist_le_mul x y)
      _ = ↑(Kf + Kg) * dist x y := by push_cast; ring
  · exact (norm_sub_le (f x) (g x)).trans (add_le_add (hMf x) (hMg x))

private lemma IsBddLip.const_smul {X F 𝕜 : Type*} [PseudoMetricSpace X] [NormedField 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (c : 𝕜) {f : X → F} (hf : IsBddLip f) :
    IsBddLip (fun x ↦ c • f x) := by
  obtain ⟨⟨Kf, hKf⟩, ⟨Mf, hMf⟩⟩ := hf
  let M' : ℝ := max Mf 0
  refine ⟨⟨(‖c‖ * (Kf : ℝ)).toNNReal, ?_⟩, ⟨‖c‖ * M', fun x ↦ ?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hKf.dist_le_mul x y) (norm_nonneg c)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hMf x).trans (le_max_left _ _)) (norm_nonneg c)

private lemma IsBddLip.finset_sum {X F ι : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup F] (s : Finset ι) {f : ι → X → F}
    (hf : ∀ i ∈ s, IsBddLip (f i)) :
    IsBddLip (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isBddLip_const (0 : F)
  | @insert a s' ha ih =>
    have h1 : IsBddLip (f a) := hf a (Finset.mem_insert_self a s')
    have h2 : IsBddLip (fun x ↦ ∑ i ∈ s', f i x) :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a s', f i x) = fun x ↦ f a x + ∑ i ∈ s', f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma IsBddLip.smul {X F 𝕜 : Type*} [PseudoMetricSpace X] [NormedField 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : X → 𝕜} {g : X → F} (hf : IsBddLip f) (hg : IsBddLip g) :
    IsBddLip (fun x ↦ f x • g x) := by
  obtain ⟨⟨Kf, hKf⟩, ⟨Mf, hMf⟩⟩ := hf
  obtain ⟨⟨Kg, hKg⟩, ⟨Mg, hMg⟩⟩ := hg
  let Mf' : ℝ := max Mf 0
  let Mg' : ℝ := max Mg 0
  have hMf'_nn : 0 ≤ Mf' := le_max_right _ _
  have hMg'_nn : 0 ≤ Mg' := le_max_right _ _
  refine ⟨⟨((Kf : ℝ) * Mg' + Mf' * (Kg : ℝ)).toNNReal, ?_⟩, ⟨Mf' * Mg', fun x ↦ ?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    have hsplit : f x • g x - f y • g y = (f x - f y) • g x + f y • (g x - g y) := by
      rw [sub_smul, smul_sub, sub_add_sub_cancel]
    rw [hsplit]
    have hb1 : ‖(f x - f y) • g x‖ ≤ (Kf : ℝ) * Mg' * dist x y := by
      rw [norm_smul, ← dist_eq_norm]
      calc dist (f x) (f y) * ‖g x‖
          ≤ ((Kf : ℝ) * dist x y) * Mg' :=
            mul_le_mul (hKf.dist_le_mul x y) ((hMg x).trans (le_max_left _ _))
              (norm_nonneg _) (by positivity)
        _ = (Kf : ℝ) * Mg' * dist x y := by ring
    have hb2 : ‖f y • (g x - g y)‖ ≤ Mf' * (Kg : ℝ) * dist x y := by
      rw [norm_smul, ← dist_eq_norm]
      calc ‖f y‖ * dist (g x) (g y)
          ≤ Mf' * ((Kg : ℝ) * dist x y) :=
            mul_le_mul ((hMf y).trans (le_max_left _ _)) (hKg.dist_le_mul x y)
              dist_nonneg hMf'_nn
        _ = Mf' * (Kg : ℝ) * dist x y := by ring
    calc ‖(f x - f y) • g x + f y • (g x - g y)‖
        ≤ ‖(f x - f y) • g x‖ + ‖f y • (g x - g y)‖ := norm_add_le _ _
      _ ≤ (Kf : ℝ) * Mg' * dist x y + Mf' * (Kg : ℝ) * dist x y := add_le_add hb1 hb2
      _ = ((Kf : ℝ) * Mg' + Mf' * (Kg : ℝ)) * dist x y := by ring
  · rw [norm_smul]
    exact mul_le_mul ((hMf x).trans (le_max_left _ _)) ((hMg x).trans (le_max_left _ _))
      (norm_nonneg _) hMf'_nn

private lemma IsBddLip.inner_complex {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    {u w : X → EuclideanSpace ℂ (Fin (d + 1))} (hu : IsBddLip u) (hw : IsBddLip w) :
    IsBddLip (fun x ↦ inner ℂ (u x) (w x)) := by
  obtain ⟨⟨Ku, hKu⟩, ⟨Mu, hMu⟩⟩ := hu
  obtain ⟨⟨Kw, hKw⟩, ⟨Mw, hMw⟩⟩ := hw
  let Mu' : ℝ := max Mu 0
  let Mw' : ℝ := max Mw 0
  have hMu'_nn : 0 ≤ Mu' := le_max_right _ _
  have hMw'_nn : 0 ≤ Mw' := le_max_right _ _
  refine ⟨⟨((Ku : ℝ) * Mw' + Mu' * (Kw : ℝ)).toNNReal, ?_⟩, ⟨Mu' * Mw', fun x ↦ ?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    have hsplit : inner ℂ (u x) (w x) - inner ℂ (u y) (w y) =
        inner ℂ (u x - u y) (w x) + inner ℂ (u y) (w x - w y) := by
      rw [inner_sub_left, inner_sub_right, sub_add_sub_cancel]
    rw [hsplit]
    have hb1 : ‖inner ℂ (u x - u y) (w x)‖ ≤ (Ku : ℝ) * Mw' * dist x y := by
      calc ‖inner ℂ (u x - u y) (w x)‖
          ≤ ‖u x - u y‖ * ‖w x‖ := norm_inner_le_norm _ _
        _ = dist (u x) (u y) * ‖w x‖ := by rw [dist_eq_norm]
        _ ≤ ((Ku : ℝ) * dist x y) * Mw' :=
            mul_le_mul (hKu.dist_le_mul x y) ((hMw x).trans (le_max_left _ _))
              (norm_nonneg _) (by positivity)
        _ = (Ku : ℝ) * Mw' * dist x y := by ring
    have hb2 : ‖inner ℂ (u y) (w x - w y)‖ ≤ Mu' * (Kw : ℝ) * dist x y := by
      calc ‖inner ℂ (u y) (w x - w y)‖
          ≤ ‖u y‖ * ‖w x - w y‖ := norm_inner_le_norm _ _
        _ = ‖u y‖ * dist (w x) (w y) := by rw [dist_eq_norm]
        _ ≤ Mu' * ((Kw : ℝ) * dist x y) :=
            mul_le_mul ((hMu y).trans (le_max_left _ _)) (hKw.dist_le_mul x y)
              dist_nonneg hMu'_nn
        _ = Mu' * (Kw : ℝ) * dist x y := by ring
    calc ‖inner ℂ (u x - u y) (w x) + inner ℂ (u y) (w x - w y)‖
        ≤ ‖inner ℂ (u x - u y) (w x)‖ + ‖inner ℂ (u y) (w x - w y)‖ := norm_add_le _ _
      _ ≤ (Ku : ℝ) * Mw' * dist x y + Mu' * (Kw : ℝ) * dist x y := add_le_add hb1 hb2
      _ = ((Ku : ℝ) * Mw' + Mu' * (Kw : ℝ)) * dist x y := by ring
  · calc ‖inner ℂ (u x) (w x)‖
        ≤ ‖u x‖ * ‖w x‖ := norm_inner_le_norm _ _
      _ ≤ Mu' * Mw' :=
          mul_le_mul ((hMu x).trans (le_max_left _ _)) ((hMw x).trans (le_max_left _ _))
            (norm_nonneg _) hMu'_nn

private lemma isBddLip_ofReal {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} (hf : IsBddLip f) :
    IsBddLip (fun x ↦ (f x : ℂ)) := by
  obtain ⟨⟨Kf, hKf⟩, ⟨Mf, hMf⟩⟩ := hf
  refine ⟨⟨Kf, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩, ⟨Mf, fun x ↦ ?_⟩⟩
  · simpa [Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] using
      hKf.dist_le_mul x y
  · simpa [Complex.norm_real] using hMf x

private lemma exists_lipschitz_prod {X A B : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace A] [PseudoMetricSpace B] {f : X → A} {g : X → B}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (hg : ∃ K : ℝ≥0, LipschitzWith K g) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ (f x, g x)) := by
  obtain ⟨Kf, hKf⟩ := hf
  obtain ⟨Kg, hKg⟩ := hg
  exact ⟨max Kf Kg, hKf.prodMk hKg⟩

private lemma exists_lipschitz_pi {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)] {f : ∀ i, X → F i}
    (hf : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x i ↦ f i x) := by
  choose K hK using hf
  refine ⟨Finset.univ.sup K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro i
  calc dist (f i x) (f i y)
      ≤ (K i : ℝ) * dist x y := (hK i).dist_le_mul x y
    _ ≤ ↑(Finset.univ.sup K) * dist x y := by
        gcongr
        exact Finset.le_sup (Finset.mem_univ i)

end ClampedLipschitzHelpers

section NormConservationOnInterval

private lemma hasDerivAt_norm_sq_euclidean {d : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin (d + 1))} {f' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (inner ℂ (f t) f').re) t := by
  have hinner : HasDerivAt (fun s ↦ inner ℂ (f s) (f s))
      (inner ℂ (f t) f' + inner ℂ f' (f t)) t :=
    hf.inner ℂ hf
  have hre : HasDerivAt (fun s ↦ (inner ℂ (f s) (f s)).re)
      (inner ℂ (f t) f' + inner ℂ f' (f t)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have hfun : (fun s ↦ (inner ℂ (f s) (f s)).re) = fun s ↦ ‖f s‖ ^ 2 := by
    ext s
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hval : (inner ℂ (f t) f' + inner ℂ f' (f t)).re = 2 * (inner ℂ (f t) f').re := by
    rw [inner_add_swap]
    simp
  rw [hfun, hval] at hre
  exact hre

private lemma re_inner_asympSLStateRHS {N d : ℕ}
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (κ lamTilde : Fin N → Fin N → ℝ) (j : Fin N) :
    (inner ℂ (z j) (asympSLStateRHS z κ lamTilde j)).re =
      -((N : ℝ)⁻¹ * ∑ k : Fin N, κ j k * (inner ℂ (z j) (z k)).re) * (‖z j‖ ^ 2 - 1) := by
  have hself : inner ℂ (z j) (z j) = ((‖z j‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [asympSLStateRHS_def, slStateRHS_eq_rePair, inner_add_right, inner_smul_right,
    inner_smul_right, inner_sum, inner_sum]
  have hlam : ((N : ℂ)⁻¹ * ∑ k : Fin N,
      inner ℂ (z j)
        ((lamTilde j k : ℂ) • ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j))).re = 0 := by
    have hsum0 : ∀ k : Fin N,
        (inner ℂ (z j)
          ((lamTilde j k : ℂ) • ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j))).re = 0 := by
      intro k
      rw [inner_smul_right, inner_smul_right, inner_sub_swap, hself]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hcast : ((N : ℂ)⁻¹ * ∑ k : Fin N,
        inner ℂ (z j)
          ((lamTilde j k : ℂ) • ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j))).re =
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (inner ℂ (z j)
            ((lamTilde j k : ℂ) • ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j))).re := by
      simp [Complex.mul_re]
    rw [hcast, Finset.sum_eq_zero fun k _ ↦ hsum0 k, mul_zero]
  have hsl : ((N : ℂ)⁻¹ * ∑ k : Fin N,
      inner ℂ (z j) ((κ j k : ℂ) • (z k - (rePair z j k : ℂ) • z j))).re =
      -((N : ℝ)⁻¹ * ∑ k : Fin N, κ j k * (inner ℂ (z j) (z k)).re) * (‖z j‖ ^ 2 - 1) := by
    have hcast : ((N : ℂ)⁻¹ * ∑ k : Fin N,
        inner ℂ (z j) ((κ j k : ℂ) • (z k - (rePair z j k : ℂ) • z j))).re =
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (inner ℂ (z j) ((κ j k : ℂ) • (z k - (rePair z j k : ℂ) • z j))).re := by
      simp [Complex.mul_re]
    rw [hcast]
    have hterm : ∀ k : Fin N,
        (inner ℂ (z j) ((κ j k : ℂ) • (z k - (rePair z j k : ℂ) • z j))).re =
          -(κ j k * (inner ℂ (z j) (z k)).re * (‖z j‖ ^ 2 - 1)) := by
      intro k
      rw [inner_smul_right, inner_sub_right, inner_smul_right, hself, rePair_apply]
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  rw [Complex.add_re, hsl, hlam, add_zero]

private lemma norm_eq_one_on_Icc_of_asympSL {N d : ℕ} {t₁ B : ℝ} (hB : 0 ≤ B)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hz_cont : ∀ j, ContinuousOn (z j) (Icc 0 t₁))
    (hz0 : ∀ j, ‖z j 0‖ = 1)
    (hz_bdd : ∀ j, ∀ s ∈ Icc 0 t₁, ‖z j s‖ ≤ 3 / 2)
    (hκ_bdd : ∀ i j, ∀ s ∈ Icc 0 t₁, |κ i j s| ≤ B)
    (hz_deriv : ∀ j, ∀ s ∈ Ioo 0 t₁,
      HasDerivAt (z j)
        (asympSLStateRHS (fun i ↦ z i s) (fun i k ↦ κ i k s) (fun i k ↦ lamTilde i k s) j) s) :
    ∀ j, ∀ s ∈ Icc 0 t₁, ‖z j s‖ = 1 := by
  intro j
  let E : ℝ → ℝ := fun s ↦ (‖z j s‖ ^ 2 - 1) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 t₁) := by
    have hnsq : ContinuousOn (fun s ↦ ‖z j s‖ ^ 2) (Icc 0 t₁) :=
      (continuous_pow 2).comp_continuousOn (hz_cont j).norm
    exact (continuous_pow 2).comp_continuousOn (hnsq.sub continuousOn_const)
  have hE_deriv : ∀ s ∈ Ioo 0 t₁,
      HasDerivAt E
        (-4 * ((N : ℝ)⁻¹ * ∑ k : Fin N, κ j k s * (inner ℂ (z j s) (z k s)).re) * E s) s := by
    intro s hs
    have hnsq := hasDerivAt_norm_sq_euclidean (hz_deriv j s hs)
    have hre_eq :=
      re_inner_asympSLStateRHS (fun i ↦ z i s) (fun i k ↦ κ i k s) (fun i k ↦ lamTilde i k s) j
    rw [hre_eq] at hnsq
    have hsub : HasDerivAt (fun r ↦ ‖z j r‖ ^ 2 - 1)
        (2 * (-((N : ℝ)⁻¹ * ∑ k : Fin N, κ j k s * (inner ℂ (z j s) (z k s)).re) *
          (‖z j s‖ ^ 2 - 1))) s :=
      hnsq.sub_const 1
    convert hsub.pow 2 using 1
    simp only [E]
    ring
  have hE0 : E 0 = 0 := by
    simp [E, hz0 j]
  have hE_nn : ∀ s ∈ Icc 0 t₁, 0 ≤ E s := fun s _ ↦ sq_nonneg _
  have hE_le : ∀ s ∈ Ioo 0 t₁, deriv E s ≤ (12 * (N : ℝ) * B) * E s := by
    intro s hs
    have hs_Icc : s ∈ Icc 0 t₁ := Ioo_subset_Icc_self hs
    rw [(hE_deriv s hs).deriv]
    let c : ℝ := -4 * ((N : ℝ)⁻¹ * ∑ k : Fin N, κ j k s * (inner ℂ (z j s) (z k s)).re)
    have hc_abs : |c| ≤ 12 * (N : ℝ) * B := by
      have hsum_abs : |∑ k : Fin N, κ j k s * (inner ℂ (z j s) (z k s)).re| ≤
          (N : ℝ) * (3 * B) := by
        calc |∑ k : Fin N, κ j k s * (inner ℂ (z j s) (z k s)).re|
            ≤ ∑ k : Fin N, |κ j k s * (inner ℂ (z j s) (z k s)).re| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin N, (3 * B) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              have hre_abs : |(inner ℂ (z j s) (z k s)).re| ≤ 3 := by
                calc |(inner ℂ (z j s) (z k s)).re|
                    ≤ ‖inner ℂ (z j s) (z k s)‖ := Complex.abs_re_le_norm _
                  _ ≤ ‖z j s‖ * ‖z k s‖ := norm_inner_le_norm _ _
                  _ ≤ (3 / 2) * (3 / 2) :=
                      mul_le_mul (hz_bdd j s hs_Icc) (hz_bdd k s hs_Icc)
                        (norm_nonneg _) (by positivity)
                  _ ≤ 3 := by norm_num
              calc |κ j k s| * |(inner ℂ (z j s) (z k s)).re|
                  ≤ B * 3 :=
                    mul_le_mul (hκ_bdd j k s hs_Icc) hre_abs (abs_nonneg _) hB
                _ = 3 * B := by ring
          _ = (N : ℝ) * (3 * B) := by simp
      have hNinv : (N : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one N
      have hNinv_nn : 0 ≤ (N : ℝ)⁻¹ := by positivity
      calc |c|
          = 4 * ((N : ℝ)⁻¹ * |∑ k : Fin N, κ j k s * (inner ℂ (z j s) (z k s)).re|) := by
            simp only [c, abs_mul, abs_of_nonneg hNinv_nn]
            norm_num
        _ ≤ 4 * (1 * ((N : ℝ) * (3 * B))) := by
            gcongr
        _ = 12 * (N : ℝ) * B := by ring
    calc c * E s
        ≤ |c| * E s := mul_le_mul_of_nonneg_right (le_abs_self c) (hE_nn s hs_Icc)
      _ ≤ (12 * (N : ℝ) * B) * E s :=
          mul_le_mul_of_nonneg_right hc_abs (hE_nn s hs_Icc)
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun s hs ↦ (hE_deriv s hs).differentiableAt) hE0 hE_nn hE_le
  intro s hs
  have hs0 : (‖z j s‖ ^ 2 - 1) ^ 2 = 0 := hzero hs
  have hsq1 : ‖z j s‖ ^ 2 = 1 := by nlinarith [sq_eq_zero_iff.mp hs0]
  nlinarith [norm_nonneg (z j s)]

end NormConservationOnInterval

section GlobalExistence

private abbrev StateSpace (N d : ℕ) : Type :=
  (Fin N → EuclideanSpace ℂ (Fin (d + 1))) × (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)

private lemma lipschitzWith_clampVec_fst {N d : ℕ} (R : ℝ) (i : Fin N) :
    LipschitzWith 1 (fun p : StateSpace N d ↦ clampVec R (p.1 i)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  calc dist (clampVec R (p.1 i)) (clampVec R (q.1 i))
      ≤ 1 * dist (p.1 i) (q.1 i) := (lipschitzWith_clampVec R).dist_le_mul _ _
    _ = dist (p.1 i) (q.1 i) := one_mul _
    _ ≤ dist p.1 q.1 := dist_le_pi_dist p.1 q.1 i
    _ ≤ dist p q := le_max_left _ _

private lemma lipschitzWith_clampR_snd1 {N d : ℕ} (B : ℝ) (i k : Fin N) :
    LipschitzWith 1 (fun p : StateSpace N d ↦ clampR B (p.2.1 i k)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  calc dist (clampR B (p.2.1 i k)) (clampR B (q.2.1 i k))
      ≤ 1 * dist (p.2.1 i k) (q.2.1 i k) := (lipschitzWith_clampR B).dist_le_mul _ _
    _ = dist (p.2.1 i k) (q.2.1 i k) := one_mul _
    _ ≤ dist (p.2.1 i) (q.2.1 i) := dist_le_pi_dist (p.2.1 i) (q.2.1 i) k
    _ ≤ dist p.2.1 q.2.1 := dist_le_pi_dist p.2.1 q.2.1 i
    _ ≤ dist p.2 q.2 := le_max_left _ _
    _ ≤ dist p q := le_max_right _ _

private lemma lipschitzWith_clampR_snd2 {N d : ℕ} (B : ℝ) (i k : Fin N) :
    LipschitzWith 1 (fun p : StateSpace N d ↦ clampR B (p.2.2 i k)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  calc dist (clampR B (p.2.2 i k)) (clampR B (q.2.2 i k))
      ≤ 1 * dist (p.2.2 i k) (q.2.2 i k) := (lipschitzWith_clampR B).dist_le_mul _ _
    _ = dist (p.2.2 i k) (q.2.2 i k) := one_mul _
    _ ≤ dist (p.2.2 i) (q.2.2 i) := dist_le_pi_dist (p.2.2 i) (q.2.2 i) k
    _ ≤ dist p.2.2 q.2.2 := dist_le_pi_dist p.2.2 q.2.2 i
    _ ≤ dist p.2 q.2 := le_max_right _ _
    _ ≤ dist p q := le_max_right _ _

private lemma isBddLip_clamped_asympSLStateRHS {N d : ℕ} {B : ℝ} (hB : 0 ≤ B) (j : Fin N) :
    IsBddLip (fun p : StateSpace N d ↦
      asympSLStateRHS (fun i ↦ clampVec 2 (p.1 i))
        (fun i k ↦ clampR B (p.2.1 i k))
        (fun i k ↦ clampR B (p.2.2 i k)) j) := by
  have hzC : ∀ i : Fin N, IsBddLip (fun p : StateSpace N d ↦ clampVec 2 (p.1 i)) := fun i ↦
    ⟨⟨1, lipschitzWith_clampVec_fst 2 i⟩,
      ⟨Real.sqrt (2 * (d + 1 : ℝ)) * 2, fun p ↦ norm_clampVec_le (by norm_num) (p.1 i)⟩⟩
  have hκC : ∀ i k : Fin N, IsBddLip (fun p : StateSpace N d ↦ (clampR B (p.2.1 i k) : ℂ)) :=
    fun i k ↦ isBddLip_ofReal ⟨⟨1, lipschitzWith_clampR_snd1 B i k⟩,
      ⟨B, fun p ↦ abs_clampR_le hB (p.2.1 i k)⟩⟩
  have hlamC : ∀ i k : Fin N, IsBddLip (fun p : StateSpace N d ↦ (clampR B (p.2.2 i k) : ℂ)) :=
    fun i k ↦ isBddLip_ofReal ⟨⟨1, lipschitzWith_clampR_snd2 B i k⟩,
      ⟨B, fun p ↦ abs_clampR_le hB (p.2.2 i k)⟩⟩
  have hsl : IsBddLip (fun p : StateSpace N d ↦
      slStateRHS (fun i ↦ clampVec 2 (p.1 i)) (fun i k ↦ clampR B (p.2.1 i k)) j) := by
    simp only [slStateRHS_def]
    refine IsBddLip.const_smul (N : ℂ)⁻¹ ?_
    refine IsBddLip.finset_sum Finset.univ fun k _ ↦ ?_
    have hin1 := (hzC j).inner_complex (hzC k)
    have hin2 := (hzC k).inner_complex (hzC j)
    have hhalf : IsBddLip (fun p : StateSpace N d ↦
        (inner ℂ (clampVec 2 (p.1 j)) (clampVec 2 (p.1 k)) +
          inner ℂ (clampVec 2 (p.1 k)) (clampVec 2 (p.1 j))) / 2) := by
      have heq : (fun p : StateSpace N d ↦
          (inner ℂ (clampVec 2 (p.1 j)) (clampVec 2 (p.1 k)) +
            inner ℂ (clampVec 2 (p.1 k)) (clampVec 2 (p.1 j))) / 2) =
          fun p ↦ (2 : ℂ)⁻¹ • (inner ℂ (clampVec 2 (p.1 j)) (clampVec 2 (p.1 k)) +
            inner ℂ (clampVec 2 (p.1 k)) (clampVec 2 (p.1 j))) := by
        ext p
        simp [div_eq_inv_mul]
      rw [heq]
      exact (hin1.add hin2).const_smul (2 : ℂ)⁻¹
    exact (hκC j k).smul ((hzC k).sub (hhalf.smul (hzC j)))
  have hrot : IsBddLip (fun p : StateSpace N d ↦
      (N : ℂ)⁻¹ • ∑ k : Fin N, (clampR B (p.2.2 j k) : ℂ) •
        ((inner ℂ (clampVec 2 (p.1 j)) (clampVec 2 (p.1 k)) -
          inner ℂ (clampVec 2 (p.1 k)) (clampVec 2 (p.1 j))) • clampVec 2 (p.1 j))) := by
    refine IsBddLip.const_smul (N : ℂ)⁻¹ ?_
    refine IsBddLip.finset_sum Finset.univ fun k _ ↦ ?_
    have hdiff := ((hzC j).inner_complex (hzC k)).sub ((hzC k).inner_complex (hzC j))
    exact (hlamC j k).smul (hdiff.smul (hzC j))
  simp only [asympSLStateRHS_def]
  exact hsl.add hrot

/-- Global classical existence on `[0, ∞)` for the perturbed Stuart–Landau system `IsAsympSLSol`
with zero rotational coupling forcing (`Γtilde = 0`), for any coupling law `Γ₀` that is locally
Lipschitz on bounded subsets of `EuclideanSpace ℂ (Fin (d + 1))` and bounded in magnitude by `4`
on the hermitian unit sphere. -/
theorem exists_isAsympSLSol_of_bdd_law {N d : ℕ} {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (hLip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
      LipschitzOnWith K
        (fun p : EuclideanSpace ℂ (Fin (d + 1)) × EuclideanSpace ℂ (Fin (d + 1)) ↦ Γ₀ p.1 p.2)
        (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R))
    (hbdd : ∀ u v : EuclideanSpace ℂ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 → |Γ₀ u v| ≤ 4)
    (z0 : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (hz0 : ∀ j, ‖z0 j‖ = 1)
    (κ0 lamTilde0 : Fin N → Fin N → ℝ) :
    ∃ (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
      (κ lamTilde : Fin N → Fin N → ℝ → ℝ),
      IsAsympSLSol γ μ Γ₀ (fun _ _ ↦ 0) z κ lamTilde ∧
      (∀ j, z j 0 = z0 j) ∧
      (∀ i j, κ i j 0 = κ0 i j) ∧
      (∀ i j, lamTilde i j 0 = lamTilde0 i j) := by
  let B : ℝ := (∑ i : Fin N, ∑ j : Fin N, |κ0 i j|) +
    (∑ i : Fin N, ∑ j : Fin N, |lamTilde0 i j|) + 4 * μ / γ + 2
  have hκ0_sum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, |κ0 i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlam0_sum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, |lamTilde0 i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB_pos : 0 < B := by positivity
  have hκ0_le : ∀ i j : Fin N, |κ0 i j| + 4 * μ / γ ≤ B - 2 := by
    intro i j
    have h1 : |κ0 i j| ≤ ∑ b : Fin N, |κ0 i b| :=
      Finset.single_le_sum (fun b _ ↦ abs_nonneg (κ0 i b)) (Finset.mem_univ j)
    have h2 : ∑ b : Fin N, |κ0 i b| ≤ ∑ a : Fin N, ∑ b : Fin N, |κ0 a b| :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (κ0 a b))
        (Finset.mem_univ i)
    dsimp [B]
    linarith
  have hlam0_le : ∀ i j : Fin N, |lamTilde0 i j| ≤ B - 2 := by
    intro i j
    have h1 : |lamTilde0 i j| ≤ ∑ b : Fin N, |lamTilde0 i b| :=
      Finset.single_le_sum (fun b _ ↦ abs_nonneg (lamTilde0 i b)) (Finset.mem_univ j)
    have h2 : ∑ b : Fin N, |lamTilde0 i b| ≤ ∑ a : Fin N, ∑ b : Fin N, |lamTilde0 a b| :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (lamTilde0 a b))
        (Finset.mem_univ i)
    have hdiv : 0 ≤ 4 * μ / γ := by positivity
    dsimp [B]
    linarith
  let R₂ : ℝ := Real.sqrt (2 * (d + 1 : ℝ)) * 2
  obtain ⟨KΓ, hKΓ⟩ := hLip R₂ (by positivity)
  let v : StateSpace N d → StateSpace N d := fun p ↦
    (fun j ↦ asympSLStateRHS (fun i ↦ clampVec 2 (p.1 i))
        (fun i k ↦ clampR B (p.2.1 i k))
        (fun i k ↦ clampR B (p.2.2 i k)) j,
     fun j k ↦ -γ * clampR B (p.2.1 j k) + μ * Γ₀ (clampVec 2 (p.1 j)) (clampVec 2 (p.1 k)),
     fun j k ↦ -γ * clampR B (p.2.2 j k))
  have hv_lip : ∃ K : ℝ≥0, LipschitzWith K v := by
    have hv1 : ∃ K : ℝ≥0, LipschitzWith K (fun p : StateSpace N d ↦ (v p).1) :=
      exists_lipschitz_pi fun j ↦ (isBddLip_clamped_asympSLStateRHS hB_pos.le j).1
    have hv2 : ∃ K : ℝ≥0, LipschitzWith K (fun p : StateSpace N d ↦ (v p).2.1) := by
      refine exists_lipschitz_pi fun j ↦ exists_lipschitz_pi fun k ↦ ?_
      have hterm1 : LipschitzWith ((|-γ| : ℝ).toNNReal * 1)
          (fun p : StateSpace N d ↦ -γ * clampR B (p.2.1 j k)) := by
        refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
        rw [NNReal.coe_mul, NNReal.coe_one, mul_one, Real.coe_toNNReal _ (abs_nonneg _),
          Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
        have hd : dist (clampR B (p.2.1 j k)) (clampR B (q.2.1 j k)) ≤ dist p q := by
          simpa using (lipschitzWith_clampR_snd1 B j k).dist_le_mul p q
        exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      have hpair : LipschitzWith 1 (fun p : StateSpace N d ↦
          (clampVec 2 (p.1 j), clampVec 2 (p.1 k))) := by
        simpa only [max_self] using
          (lipschitzWith_clampVec_fst 2 j).prodMk (lipschitzWith_clampVec_fst 2 k)
      have hΓ_lip : LipschitzWith KΓ
          (fun p : StateSpace N d ↦ Γ₀ (clampVec 2 (p.1 j)) (clampVec 2 (p.1 k))) := by
        refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
        have hp_mem : (clampVec 2 (p.1 j), clampVec 2 (p.1 k)) ∈
            Metric.closedBall 0 R₂ ×ˢ Metric.closedBall 0 R₂ :=
          ⟨mem_closedBall_zero_iff.mpr (norm_clampVec_le (by norm_num) (p.1 j)),
           mem_closedBall_zero_iff.mpr (norm_clampVec_le (by norm_num) (p.1 k))⟩
        have hq_mem : (clampVec 2 (q.1 j), clampVec 2 (q.1 k)) ∈
            Metric.closedBall 0 R₂ ×ˢ Metric.closedBall 0 R₂ :=
          ⟨mem_closedBall_zero_iff.mpr (norm_clampVec_le (by norm_num) (q.1 j)),
           mem_closedBall_zero_iff.mpr (norm_clampVec_le (by norm_num) (q.1 k))⟩
        calc dist (Γ₀ (clampVec 2 (p.1 j)) (clampVec 2 (p.1 k)))
              (Γ₀ (clampVec 2 (q.1 j)) (clampVec 2 (q.1 k)))
            ≤ (KΓ : ℝ) * dist (clampVec 2 (p.1 j), clampVec 2 (p.1 k))
                (clampVec 2 (q.1 j), clampVec 2 (q.1 k)) :=
              hKΓ.dist_le_mul _ hp_mem _ hq_mem
          _ ≤ (KΓ : ℝ) * (1 * dist p q) :=
              mul_le_mul_of_nonneg_left (hpair.dist_le_mul p q) KΓ.coe_nonneg
          _ = (KΓ : ℝ) * dist p q := by ring
      have hterm2 : LipschitzWith (μ.toNNReal * KΓ)
          (fun p : StateSpace N d ↦ μ * Γ₀ (clampVec 2 (p.1 j)) (clampVec 2 (p.1 k))) := by
        refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ.le, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos hμ, ← Real.dist_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hΓ_lip.dist_le_mul p q) hμ.le
      exact ⟨_, hterm1.add hterm2⟩
    have hv3 : ∃ K : ℝ≥0, LipschitzWith K (fun p : StateSpace N d ↦ (v p).2.2) := by
      refine exists_lipschitz_pi fun j ↦ exists_lipschitz_pi fun k ↦ ?_
      refine ⟨(|-γ| : ℝ).toNNReal, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
      rw [Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
      have hd : dist (clampR B (p.2.2 j k)) (clampR B (q.2.2 j k)) ≤ dist p q := by
        simpa using (lipschitzWith_clampR_snd2 B j k).dist_le_mul p q
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    exact exists_lipschitz_prod hv1 (exists_lipschitz_prod hv2 hv3)
  obtain ⟨Kv, hKv⟩ := hv_lip
  let sol : ℝ → StateSpace N d := ODE.globalSolution v hKv (z0, κ0, lamTilde0)
  let z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)) := fun j t ↦ (sol t).1 j
  let κ : Fin N → Fin N → ℝ → ℝ := fun j k t ↦ (sol t).2.1 j k
  let lamTilde : Fin N → Fin N → ℝ → ℝ := fun j k t ↦ (sol t).2.2 j k
  have hsol_cont : Continuous sol :=
    ODE.continuous_globalSolution_apply v hKv (z0, κ0, lamTilde0)
  have hsol_zero : sol 0 = (z0, κ0, lamTilde0) :=
    ODE.globalSolution_zero v hKv (z0, κ0, lamTilde0)
  have hsol_deriv : ∀ t, HasDerivAt sol (v (sol t)) t :=
    ODE.hasDerivAt_globalSolution v hKv (z0, κ0, lamTilde0)
  have hz_cont : ∀ j, Continuous (z j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp hsol_cont)
  have hκ_cont : ∀ j k, Continuous (κ j k) := fun j k ↦
    (continuous_apply k).comp ((continuous_apply j).comp
      (continuous_fst.comp (continuous_snd.comp hsol_cont)))
  have hlam_cont : ∀ j k, Continuous (lamTilde j k) := fun j k ↦
    (continuous_apply k).comp ((continuous_apply j).comp
      (continuous_snd.comp (continuous_snd.comp hsol_cont)))
  have hz_init : ∀ j, z j 0 = z0 j := fun j ↦ by simp [z, hsol_zero]
  have hκ_init : ∀ i j, κ i j 0 = κ0 i j := fun i j ↦ by simp [κ, hsol_zero]
  have hlam_init : ∀ i j, lamTilde i j 0 = lamTilde0 i j := fun i j ↦ by
    simp [lamTilde, hsol_zero]
  have hz_deriv_clamped : ∀ j t, HasDerivAt (z j) ((v (sol t)).1 j) t := by
    intro j t
    let L := (ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℂ (Fin (d + 1)))
        ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)))
    exact L.hasFDerivAt.comp_hasDerivAt t (hsol_deriv t)
  have hκ_deriv_clamped : ∀ j k t, HasDerivAt (κ j k) ((v (sol t)).2.1 j k) t := by
    intro j k t
    let L := (ContinuousLinearMap.proj (R := ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) j).comp
        ((ContinuousLinearMap.fst ℝ (Fin N → Fin N → ℝ) (Fin N → Fin N → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin N → EuclideanSpace ℂ (Fin (d + 1)))
            ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)))))
    exact L.hasFDerivAt.comp_hasDerivAt t (hsol_deriv t)
  have hlam_deriv_clamped : ∀ j k t, HasDerivAt (lamTilde j k) ((v (sol t)).2.2 j k) t := by
    intro j k t
    let L := (ContinuousLinearMap.proj (R := ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) j).comp
        ((ContinuousLinearMap.snd ℝ (Fin N → Fin N → ℝ) (Fin N → Fin N → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin N → EuclideanSpace ℂ (Fin (d + 1)))
            ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)))))
    exact L.hasFDerivAt.comp_hasDerivAt t (hsol_deriv t)
  -- Escape-time bootstrap showing no trajectory component reaches the clamp threshold on `[0, ∞)`
  let S : Set ℝ := Ici 0 ∩
    (({t | ∃ j : Fin N, 3 / 2 ≤ ‖z j t‖} ∪ {t | ∃ i j : Fin N, B ≤ |κ i j t|}) ∪
      {t | ∃ i j : Fin N, B ≤ |lamTilde i j t|})
  have hS_empty : ∀ t, t ∉ S := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀⟩ := hnot
    have hS_ne : S.Nonempty := ⟨t₀, ht₀⟩
    have hS_closed : IsClosed S := by
      have hc1 : IsClosed {t | ∃ j : Fin N, 3 / 2 ≤ ‖z j t‖} := by
        have heq : {t | ∃ j : Fin N, 3 / 2 ≤ ‖z j t‖} = ⋃ j : Fin N, {t | 3 / 2 ≤ ‖z j t‖} := by
          ext t; simp
        rw [heq]
        exact isClosed_iUnion_of_finite fun j ↦ isClosed_le continuous_const (hz_cont j).norm
      have hc2 : IsClosed {t | ∃ i j : Fin N, B ≤ |κ i j t|} := by
        have heq : {t | ∃ i j : Fin N, B ≤ |κ i j t|} =
            ⋃ i : Fin N, ⋃ j : Fin N, {t | B ≤ |κ i j t|} := by
          ext t; simp
        rw [heq]
        exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
          isClosed_le continuous_const (hκ_cont i j).abs
      have hc3 : IsClosed {t | ∃ i j : Fin N, B ≤ |lamTilde i j t|} := by
        have heq : {t | ∃ i j : Fin N, B ≤ |lamTilde i j t|} =
            ⋃ i : Fin N, ⋃ j : Fin N, {t | B ≤ |lamTilde i j t|} := by
          ext t; simp
        rw [heq]
        exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
          isClosed_le continuous_const (hlam_cont i j).abs
      exact isClosed_Ici.inter ((hc1.union hc2).union hc3)
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have h0_not : (0 : ℝ) ∉ S := by
      rintro ⟨_, (⟨j, hj⟩ | ⟨i, j, hij⟩) | ⟨i, j, hij⟩⟩
      · rw [hz_init j, hz0 j] at hj
        norm_num at hj
      · rw [hκ_init i j] at hij
        have := hκ0_le i j
        have : 0 ≤ 4 * μ / γ := by positivity
        linarith
      · rw [hlam_init i j] at hij
        linarith [hlam0_le i j]
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (fun h ↦ h0_not (h ▸ ht₁_mem))
    have hbefore : ∀ s ∈ Ico 0 t₁,
        (∀ j, ‖z j s‖ < 3 / 2) ∧ (∀ i j, |κ i j s| < B) ∧ (∀ i j, |lamTilde i j s| < B) := by
      intro s hs
      have hs_not : s ∉ S := fun hsS ↦ (csInf_le hS_bdd hsS).not_gt hs.2
      refine ⟨fun j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · by_contra hge; push Not at hge
        exact hs_not ⟨hs.1, Or.inl (Or.inl ⟨j, hge⟩)⟩
      · by_contra hge; push Not at hge
        exact hs_not ⟨hs.1, Or.inl (Or.inr ⟨i, j, hge⟩)⟩
      · by_contra hge; push Not at hge
        exact hs_not ⟨hs.1, Or.inr ⟨i, j, hge⟩⟩
    have hz_Icc : ∀ j, ∀ s ∈ Icc 0 t₁, ‖z j s‖ ≤ 3 / 2 := by
      intro j s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hlim : Tendsto (fun r ↦ ‖z j r‖) (𝓝[<] t₁) (𝓝 ‖z j t₁‖) :=
          (hz_cont j).norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr
        exact (hbefore r ⟨hr.1.le, hr.2⟩).1 j |>.le
      · exact (hbefore s ⟨hs.1, hlt⟩).1 j |>.le
    have hκ_Icc : ∀ i j, ∀ s ∈ Icc 0 t₁, |κ i j s| ≤ B := by
      intro i j s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hlim : Tendsto (fun r ↦ |κ i j r|) (𝓝[<] t₁) (𝓝 |κ i j t₁|) :=
          (hκ_cont i j).abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr
        exact (hbefore r ⟨hr.1.le, hr.2⟩).2.1 i j |>.le
      · exact (hbefore s ⟨hs.1, hlt⟩).2.1 i j |>.le
    have hlam_Icc : ∀ i j, ∀ s ∈ Icc 0 t₁, |lamTilde i j s| ≤ B := by
      intro i j s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hlim : Tendsto (fun r ↦ |lamTilde i j r|) (𝓝[<] t₁) (𝓝 |lamTilde i j t₁|) :=
          (hlam_cont i j).abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr
        exact (hbefore r ⟨hr.1.le, hr.2⟩).2.2 i j |>.le
      · exact (hbefore s ⟨hs.1, hlt⟩).2.2 i j |>.le
    have hz_unclamped : ∀ j, ∀ s ∈ Ioo 0 t₁,
        HasDerivAt (z j)
          (asympSLStateRHS (fun i ↦ z i s) (fun i k ↦ κ i k s)
            (fun i k ↦ lamTilde i k s) j) s := by
      intro j s hs
      have hs_Icc : s ∈ Icc 0 t₁ := Ioo_subset_Icc_self hs
      have hcz : (fun i ↦ clampVec 2 (z i s)) = fun i ↦ z i s := by
        ext i α
        rw [clampVec_eq_self (by norm_num) ((hz_Icc i s hs_Icc).trans (by norm_num))]
      have hcκ : (fun i k ↦ clampR B (κ i k s)) = fun i k ↦ κ i k s := by
        ext i k
        exact clampR_eq_self (hκ_Icc i k s hs_Icc)
      have hclam : (fun i k ↦ clampR B (lamTilde i k s)) = fun i k ↦ lamTilde i k s := by
        ext i k
        exact clampR_eq_self (hlam_Icc i k s hs_Icc)
      simpa [v, z, κ, lamTilde, hcz, hcκ, hclam] using hz_deriv_clamped j s
    have hz_unit : ∀ j, ∀ s ∈ Icc 0 t₁, ‖z j s‖ = 1 :=
      norm_eq_one_on_Icc_of_asympSL hB_pos.le (fun j ↦ (hz_cont j).continuousOn)
        (fun j ↦ by rw [hz_init j, hz0 j]) hz_Icc hκ_Icc hz_unclamped
    have hκ_t1 : ∀ i j, |κ i j t₁| < B := by
      intro i j
      have hκ_unclamped : ∀ s ∈ Ioo 0 t₁,
          HasDerivAt (κ i j) (-γ * κ i j s + μ * Γ₀ (z i s) (z j s)) s := by
        intro s hs
        have hs_Icc : s ∈ Icc 0 t₁ := Ioo_subset_Icc_self hs
        have hci : clampVec 2 (z i s) = z i s :=
          clampVec_eq_self (by norm_num) ((hz_Icc i s hs_Icc).trans (by norm_num))
        have hcj : clampVec 2 (z j s) = z j s :=
          clampVec_eq_self (by norm_num) ((hz_Icc j s hs_Icc).trans (by norm_num))
        have hcκ : clampR B (κ i j s) = κ i j s := clampR_eq_self (hκ_Icc i j s hs_Icc)
        simpa [v, z, κ, hci, hcj, hcκ] using hκ_deriv_clamped i j s
      have hup := linear_ode_const_upper_Icc hγ.ne' (hκ_cont i j).continuousOn hκ_unclamped
        (C := 4 * μ) (fun s hs ↦ by
          have hs_Icc : s ∈ Icc 0 t₁ := Ioo_subset_Icc_self hs
          have hΓ : |Γ₀ (z i s) (z j s)| ≤ 4 :=
            hbdd (z i s) (z j s) (hz_unit i s hs_Icc) (hz_unit j s hs_Icc)
          have h1 := (abs_le.mp hΓ).2
          nlinarith) t₁ (right_mem_Icc.mpr ht₁_pos.le)
      have hlo := linear_ode_const_lower_Icc hγ.ne' (hκ_cont i j).continuousOn hκ_unclamped
        (c := -(4 * μ)) (fun s hs ↦ by
          have hs_Icc : s ∈ Icc 0 t₁ := Ioo_subset_Icc_self hs
          have hΓ : |Γ₀ (z i s) (z j s)| ≤ 4 :=
            hbdd (z i s) (z j s) (hz_unit i s hs_Icc) (hz_unit j s hs_Icc)
          have h1 := (abs_le.mp hΓ).1
          nlinarith) t₁ (right_mem_Icc.mpr ht₁_pos.le)
      rw [hκ_init i j, sub_zero] at hup
      rw [hκ_init i j, sub_zero, neg_div] at hlo
      have hexp_pos : 0 < Real.exp (-γ * t₁) := Real.exp_pos _
      have hexp_le : Real.exp (-γ * t₁) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hdiv_nn : 0 ≤ 4 * μ / γ := by positivity
      have hm_abs : |κ0 i j| * Real.exp (-γ * t₁) ≤ |κ0 i j| := by
        simpa using mul_le_mul_of_nonneg_left hexp_le (abs_nonneg (κ0 i j))
      have habs_le : |κ i j t₁| ≤ |κ0 i j| + 4 * μ / γ := by
        rw [abs_le]
        constructor
        · have h1 : -|κ0 i j| ≤ κ0 i j - -(4 * μ / γ) := by
            linarith [neg_abs_le (κ0 i j)]
          have hm1 := mul_le_mul_of_nonneg_right h1 hexp_pos.le
          linarith
        · have h1 : κ0 i j - 4 * μ / γ ≤ |κ0 i j| := by
            linarith [le_abs_self (κ0 i j)]
          have hm1 := mul_le_mul_of_nonneg_right h1 hexp_pos.le
          linarith
      linarith [hκ0_le i j]
    have hlam_t1 : ∀ i j, |lamTilde i j t₁| < B := by
      intro i j
      have hlam_unclamped : ∀ s ∈ Ioo 0 t₁,
          HasDerivAt (lamTilde i j) (-γ * lamTilde i j s) s := by
        intro s hs
        have hc : clampR B (lamTilde i j s) = lamTilde i j s :=
          clampR_eq_self (hlam_Icc i j s (Ioo_subset_Icc_self hs))
        simpa [v, lamTilde, hc] using hlam_deriv_clamped i j s
      have hup := linear_ode_const_upper_Icc hγ.ne' (hlam_cont i j).continuousOn hlam_unclamped
        (C := 0) (fun s _ ↦ by linarith) t₁ (right_mem_Icc.mpr ht₁_pos.le)
      have hlo := linear_ode_const_lower_Icc hγ.ne' (hlam_cont i j).continuousOn hlam_unclamped
        (c := 0) (fun s _ ↦ by linarith) t₁ (right_mem_Icc.mpr ht₁_pos.le)
      rw [hlam_init i j, sub_zero, zero_div, sub_zero, add_zero] at hup hlo
      have hexp_pos : 0 < Real.exp (-γ * t₁) := Real.exp_pos _
      have hexp_le : Real.exp (-γ * t₁) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hm_abs : |lamTilde0 i j| * Real.exp (-γ * t₁) ≤ |lamTilde0 i j| := by
        simpa using mul_le_mul_of_nonneg_left hexp_le (abs_nonneg (lamTilde0 i j))
      have habs_le : |lamTilde i j t₁| ≤ |lamTilde0 i j| := by
        rw [abs_le]
        constructor
        · have hm1 := mul_le_mul_of_nonneg_right (neg_abs_le (lamTilde0 i j)) hexp_pos.le
          linarith
        · have hm1 := mul_le_mul_of_nonneg_right (le_abs_self (lamTilde0 i j)) hexp_pos.le
          linarith
      linarith [hlam0_le i j]
    rcases ht₁_mem.2 with (⟨j, hj⟩ | ⟨i, j, hij⟩) | ⟨i, j, hij⟩
    · have h1 := hz_unit j t₁ (right_mem_Icc.mpr ht₁_pos.le)
      linarith
    · linarith [hκ_t1 i j]
    · linarith [hlam_t1 i j]
  have hz_all : ∀ j, ∀ t ≥ 0, clampVec 2 (z j t) = z j t := by
    intro j t ht
    have hlt : ‖z j t‖ < 3 / 2 := by
      by_contra hge; push Not at hge
      exact hS_empty t ⟨ht, Or.inl (Or.inl ⟨j, hge⟩)⟩
    exact clampVec_eq_self (by norm_num) (hlt.le.trans (by norm_num))
  have hκ_all : ∀ i j, ∀ t ≥ 0, clampR B (κ i j t) = κ i j t := by
    intro i j t ht
    have hlt : |κ i j t| < B := by
      by_contra hge; push Not at hge
      exact hS_empty t ⟨ht, Or.inl (Or.inr ⟨i, j, hge⟩)⟩
    exact clampR_eq_self hlt.le
  have hlam_all : ∀ i j, ∀ t ≥ 0, clampR B (lamTilde i j t) = lamTilde i j t := by
    intro i j t ht
    have hlt : |lamTilde i j t| < B := by
      by_contra hge; push Not at hge
      exact hS_empty t ⟨ht, Or.inr ⟨i, j, hge⟩⟩
    exact clampR_eq_self hlt.le
  refine ⟨z, κ, lamTilde, ?_, hz_init, hκ_init, hlam_init⟩
  rw [isAsympSLSol_iff]
  refine ⟨fun j ↦ (hz_cont j).continuousOn,
    fun j k ↦ (hκ_cont j k).continuousOn,
    fun j k ↦ (hlam_cont j k).continuousOn, ?_, ?_, ?_⟩
  · intro j t ht
    have hcz : (fun i ↦ clampVec 2 (z i t)) = fun i ↦ z i t := by
      ext i α; rw [hz_all i t ht.le]
    have hcκ : (fun i k ↦ clampR B (κ i k t)) = fun i k ↦ κ i k t := by
      ext i k; exact hκ_all i k t ht.le
    have hclam : (fun i k ↦ clampR B (lamTilde i k t)) = fun i k ↦ lamTilde i k t := by
      ext i k; exact hlam_all i k t ht.le
    simpa [v, z, κ, lamTilde, hcz, hcκ, hclam] using hz_deriv_clamped j t
  · intro j k t ht
    simpa [v, z, κ, hz_all j t ht.le, hz_all k t ht.le, hκ_all j k t ht.le] using
      hκ_deriv_clamped j k t
  · intro j k t ht
    simpa [v, lamTilde, hlam_all j k t ht.le] using hlam_deriv_clamped j k t

/-- Global classical existence on `[0, ∞)` for the Stuart–Landau coupling-gain reduced system
`IsSLSol`, for any coupling law `Γ₀` that is locally Lipschitz on bounded subsets of
`EuclideanSpace ℂ (Fin (d + 1))` and bounded in magnitude by `4` on the hermitian unit sphere. -/
theorem exists_isSLSol_of_bdd_law {N d : ℕ} {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (hLip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
      LipschitzOnWith K
        (fun p : EuclideanSpace ℂ (Fin (d + 1)) × EuclideanSpace ℂ (Fin (d + 1)) ↦ Γ₀ p.1 p.2)
        (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R))
    (hbdd : ∀ u v : EuclideanSpace ℂ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 → |Γ₀ u v| ≤ 4)
    (z0 : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (hz0 : ∀ j, ‖z0 j‖ = 1)
    (κ0 : Fin N → Fin N → ℝ) :
    ∃ (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
      (κ : Fin N → Fin N → ℝ → ℝ),
      IsSLSol γ μ Γ₀ z κ ∧
      (∀ j, z j 0 = z0 j) ∧
      (∀ i j, κ i j 0 = κ0 i j) := by
  obtain ⟨z, κ, lamTilde, hsol, hz_init, hκ_init, hlam_init⟩ :=
    exists_isAsympSLSol_of_bdd_law hγ hμ Γ₀ hLip hbdd z0 hz0 κ0 (fun _ _ ↦ 0)
  rw [isAsympSLSol_iff] at hsol
  obtain ⟨hz_cont, hκ_cont, hlam_cont, hz_deriv, hκ_deriv, hlam_deriv⟩ := hsol
  have hlam_zero : ∀ i j, ∀ t ≥ 0, lamTilde i j t = 0 := by
    intro i j t ht
    have hode := linear_ode_eq_exp (hlam_cont i j)
      (fun s hs ↦ by simpa using hlam_deriv i j s hs) t ht
    rw [hlam_init i j, zero_mul] at hode
    exact hode
  refine ⟨z, κ, ?_, hz_init, hκ_init⟩
  rw [isSLSol_iff]
  refine ⟨hz_cont, hκ_cont, ?_, hκ_deriv⟩
  intro j t ht
  have hrhs : asympSLStateRHS (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ lamTilde i k t) j =
      slStateRHS (fun i ↦ z i t) (fun i k ↦ κ i k t) j := by
    rw [asympSLStateRHS_def]
    have hsum0 : ∑ k : Fin N, (lamTilde j k t : ℂ) •
        ((inner ℂ (z j t) (z k t) - inner ℂ (z k t) (z j t)) • z j t) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hlam_zero j k t ht.le]
      simp
    rw [hsum0, smul_zero, add_zero]
  have hzd := hz_deriv j t ht
  rw [hrhs] at hzd
  exact hzd

private lemma lipschitzOnWith_antiHebbianLaw {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (8 * R).toNNReal
      (fun p : EuclideanSpace ℂ (Fin (d + 1)) × EuclideanSpace ℂ (Fin (d + 1)) ↦
        antiHebbianLaw p.1 p.2)
      (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, antiHebbianLaw_apply,
    antiHebbianLaw_apply]
  have hp1 : ‖p.1‖ ≤ R := mem_closedBall_zero_iff.mp hp.1
  have hp2 : ‖p.2‖ ≤ R := mem_closedBall_zero_iff.mp hp.2
  have hq1 : ‖q.1‖ ≤ R := mem_closedBall_zero_iff.mp hq.1
  have hq2 : ‖q.2‖ ≤ R := mem_closedBall_zero_iff.mp hq.2
  have hsum : ‖p.1 - p.2‖ + ‖q.1 - q.2‖ ≤ 4 * R := by
    linarith [norm_sub_le p.1 p.2, norm_sub_le q.1 q.2]
  have hdiff : |‖p.1 - p.2‖ - ‖q.1 - q.2‖| ≤ 2 * dist p q := by
    have h1 : ‖(p.1 - p.2) - (q.1 - q.2)‖ ≤ dist p.1 q.1 + dist p.2 q.2 := by
      rw [show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by abel,
        dist_eq_norm, dist_eq_norm]
      exact norm_sub_le _ _
    have h2 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h3 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    linarith [abs_norm_sub_norm_le (p.1 - p.2) (q.1 - q.2)]
  calc |‖p.1 - p.2‖ ^ 2 - ‖q.1 - q.2‖ ^ 2|
      = |(‖p.1 - p.2‖ + ‖q.1 - q.2‖) * (‖p.1 - p.2‖ - ‖q.1 - q.2‖)| := by ring_nf
    _ = (‖p.1 - p.2‖ + ‖q.1 - q.2‖) * |‖p.1 - p.2‖ - ‖q.1 - q.2‖| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (4 * R) * (2 * dist p q) :=
        mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
    _ = 8 * R * dist p q := by ring

private lemma lipschitzOnWith_hebbianLaw {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (4 * R).toNNReal
      (fun p : EuclideanSpace ℂ (Fin (d + 1)) × EuclideanSpace ℂ (Fin (d + 1)) ↦
        hebbianLaw p.1 p.2)
      (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, hebbianLaw_apply, hebbianLaw_apply]
  have hanti := (lipschitzOnWith_antiHebbianLaw (d := d) hR).dist_le_mul p hp q hq
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, antiHebbianLaw_apply,
    antiHebbianLaw_apply] at hanti
  have heq : |(1 - ‖p.1 - p.2‖ ^ 2 / 2) - (1 - ‖q.1 - q.2‖ ^ 2 / 2)| =
      |‖p.1 - p.2‖ ^ 2 - ‖q.1 - q.2‖ ^ 2| / 2 := by
    rw [show (1 - ‖p.1 - p.2‖ ^ 2 / 2) - (1 - ‖q.1 - q.2‖ ^ 2 / 2) =
      -(‖p.1 - p.2‖ ^ 2 - ‖q.1 - q.2‖ ^ 2) / 2 by ring, abs_div, abs_neg]
    norm_num
  linarith

/-- Global classical existence on `[0, ∞)` for the perturbed Stuart–Landau system `IsAsympSLSol`
under the anti-Hebbian coupling law and zero rotational coupling forcing (`Γtilde = 0`), for
arbitrary initial states on the hermitian unit sphere and arbitrary initial coupling gains. -/
theorem exists_isAsympSLSol_antiHebbian {N d : ℕ} {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (z0 : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (hz0 : ∀ j, ‖z0 j‖ = 1)
    (κ0 lamTilde0 : Fin N → Fin N → ℝ) :
    ∃ (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
      (κ lamTilde : Fin N → Fin N → ℝ → ℝ),
      IsAsympSLSol γ μ antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde ∧
      (∀ j, z j 0 = z0 j) ∧
      (∀ i j, κ i j 0 = κ0 i j) ∧
      (∀ i j, lamTilde i j 0 = lamTilde0 i j) := by
  refine exists_isAsympSLSol_of_bdd_law hγ hμ antiHebbianLaw
    (fun R hR ↦ ⟨(8 * R).toNNReal, lipschitzOnWith_antiHebbianLaw hR⟩)
    (fun u v hu hv ↦ ?_) z0 hz0 κ0 lamTilde0
  rw [antiHebbianLaw_apply, abs_of_nonneg (sq_nonneg _)]
  exact norm_sub_sq_le_four hu hv

/-- Global classical existence on `[0, ∞)` for the perturbed Stuart–Landau system `IsAsympSLSol`
under the Hebbian coupling law and zero rotational coupling forcing (`Γtilde = 0`), for arbitrary
initial states on the hermitian unit sphere and arbitrary initial coupling gains. -/
theorem exists_isAsympSLSol_hebbian {N d : ℕ} {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (z0 : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (hz0 : ∀ j, ‖z0 j‖ = 1)
    (κ0 lamTilde0 : Fin N → Fin N → ℝ) :
    ∃ (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
      (κ lamTilde : Fin N → Fin N → ℝ → ℝ),
      IsAsympSLSol γ μ hebbianLaw (fun _ _ ↦ 0) z κ lamTilde ∧
      (∀ j, z j 0 = z0 j) ∧
      (∀ i j, κ i j 0 = κ0 i j) ∧
      (∀ i j, lamTilde i j 0 = lamTilde0 i j) := by
  refine exists_isAsympSLSol_of_bdd_law hγ hμ hebbianLaw
    (fun R hR ↦ ⟨(4 * R).toNNReal, lipschitzOnWith_hebbianLaw hR⟩)
    (fun u v hu hv ↦ ?_) z0 hz0 κ0 lamTilde0
  rw [hebbianLaw_apply, abs_le]
  have h0 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  have h4 : ‖u - v‖ ^ 2 ≤ 4 := norm_sub_sq_le_four hu hv
  exact ⟨by linarith, by linarith⟩

/-- Global classical existence on `[0, ∞)` for the Stuart–Landau coupling-gain reduced system
`IsSLSol` under the anti-Hebbian coupling law, for arbitrary initial states on the hermitian unit
sphere and arbitrary initial coupling gains. -/
theorem exists_isSLSol_antiHebbian {N d : ℕ} {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (z0 : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (hz0 : ∀ j, ‖z0 j‖ = 1)
    (κ0 : Fin N → Fin N → ℝ) :
    ∃ (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
      (κ : Fin N → Fin N → ℝ → ℝ),
      IsSLSol γ μ antiHebbianLaw z κ ∧
      (∀ j, z j 0 = z0 j) ∧
      (∀ i j, κ i j 0 = κ0 i j) := by
  refine exists_isSLSol_of_bdd_law hγ hμ antiHebbianLaw
    (fun R hR ↦ ⟨(8 * R).toNNReal, lipschitzOnWith_antiHebbianLaw hR⟩)
    (fun u v hu hv ↦ ?_) z0 hz0 κ0
  rw [antiHebbianLaw_apply, abs_of_nonneg (sq_nonneg _)]
  exact norm_sub_sq_le_four hu hv

/-- Global classical existence on `[0, ∞)` for the Stuart–Landau coupling-gain reduced system
`IsSLSol` under the Hebbian coupling law, for arbitrary initial states on the hermitian unit
sphere and arbitrary initial coupling gains. -/
theorem exists_isSLSol_hebbian {N d : ℕ} {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (z0 : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (hz0 : ∀ j, ‖z0 j‖ = 1)
    (κ0 : Fin N → Fin N → ℝ) :
    ∃ (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
      (κ : Fin N → Fin N → ℝ → ℝ),
      IsSLSol γ μ hebbianLaw z κ ∧
      (∀ j, z j 0 = z0 j) ∧
      (∀ i j, κ i j 0 = κ0 i j) := by
  refine exists_isSLSol_of_bdd_law hγ hμ hebbianLaw
    (fun R hR ↦ ⟨(4 * R).toNNReal, lipschitzOnWith_hebbianLaw hR⟩)
    (fun u v hu hv ↦ ?_) z0 hz0 κ0
  rw [hebbianLaw_apply, abs_le]
  have h0 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  have h4 : ‖u - v‖ ^ 2 ≤ 4 := norm_sub_sq_le_four hu hv
  exact ⟨by linarith, by linarith⟩

end GlobalExistence

end Papers.arxiv_2101_03450
