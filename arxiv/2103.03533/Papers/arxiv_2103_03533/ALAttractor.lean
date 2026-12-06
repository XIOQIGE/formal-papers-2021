module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Existence and congruence of
   global attractors for damped and forced integrable and nonintegrable discrete nonlinear
   Schrödinger equations", arXiv:2103.03533, https://arxiv.org/abs/2103.03533, DOI:
   https://doi.org/10.1007/s10884-021-10104-3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2103.03533/README.md.
-/

public import PaperLib.Dynamics.Semigroup.EventualSemiflow
public import Papers.arxiv_2103_03533.ALBounds

import PaperLib.Dynamics.Semigroup.GlobalAttractor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Restricted Global Attractor for the Damped and Forced Ablowitz–Ladik System

Asymptotic tail-end decay, asymptotic compactness, and existence, localization, connectedness, and
uniqueness of the restricted compact global attractor in `ℓ²(ℤ; ℂ)` for the damped and forced
Ablowitz–Ladik (dfAL) solution semigroup `{S_μ(t)}_{t ≥ 0}` on `Metric.closedBall 0 R_μ` when
`0 < R_μ`, `4 * μ * R_μ ^ 2 < δ`, and `alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2`.

## Main declarations

- `Papers.«arxiv-2103.03533».asymTail_dfALSemigroup`: uniform asymptotic tail-end property on
  `Metric.closedBall 0 R_μ` (`main.tex` Lemma 4.3, `\label{Lemma:asymtailmu}`).
- `Papers.«arxiv-2103.03533».restrictedALSemigroup`,
  `Papers.«arxiv-2103.03533».isAsymptoticallyCompact_restrictedALSemigroup`: restricted semigroup
  on `Metric.closedBall 0 R_μ` and its asymptotic compactness (`main.tex` Proposition 4.1,
  `\label{Proposition:asymcompmu}`).
- `Papers.«arxiv-2103.03533».restrictedALAttractor`,
  `Papers.«arxiv-2103.03533».existsUnique_restrictedALAttractor`,
  `Papers.«arxiv-2103.03533».isConnected_restrictedALAttractor`: existence, localization in
  `Metric.closedBall 0 r`, connectedness, and uniqueness of the restricted compact global attractor
  (`main.tex` Theorem 4.1, `\label{Theorem:attractor AL}`).

## Source correspondence

- `main.tex` (`arXiv:2103.03533`), Section 4
  (`\label{Lemma:asymtailmu}`, `\label{Proposition:asymcompmu}`, `\label{Theorem:attractor AL}`,
  equations (38)–(44)).

## Formalization notes

- For the Section 4 errata in Lemma 4.1 (`\label{eq:conditionglobal}`, `\label{eq:uniformbound}`)
  and Lemma 4.2 (`\label{Lemma:absorbingmu}`), see `Papers/arxiv-2103.03533/ALBounds.lean`,
  `Papers/arxiv-2103.03533/Congruence.lean`, and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2103_03533

open scoped ENNReal NNReal

public section

private noncomputable def tailCutoff (K : ℕ) (n : ℤ) : ℝ :=
  max 0 (min 1 (((n.natAbs : ℝ) - (K : ℝ)) / (K : ℝ)))

private lemma tailCutoff_nonneg (K : ℕ) (n : ℤ) : 0 ≤ tailCutoff K n :=
  le_max_left 0 _

private lemma tailCutoff_le_one (K : ℕ) (n : ℤ) : tailCutoff K n ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma tailCutoff_eq_zero_of_natAbs_le {K : ℕ} {n : ℤ} (hn : n.natAbs ≤ K) :
    tailCutoff K n = 0 := by
  dsimp [tailCutoff]
  have h1 : ((n.natAbs : ℝ) - (K : ℝ)) / (K : ℝ) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg K)
    have hcast : (n.natAbs : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hn
    linarith
  have h2 : min 1 (((n.natAbs : ℝ) - (K : ℝ)) / (K : ℝ)) ≤ 0 := (min_le_right 1 _).trans h1
  exact max_eq_left h2

private lemma tailCutoff_eq_one_of_two_mul_le {K : ℕ} (hK : 0 < K) {n : ℤ} (hn : 2 * K ≤ n.natAbs) :
    tailCutoff K n = 1 := by
  dsimp [tailCutoff]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h1 : 1 ≤ ((n.natAbs : ℝ) - (K : ℝ)) / (K : ℝ) := by
    rw [one_le_div hK_pos]
    have hcast : (2 : ℝ) * (K : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma abs_tailCutoff_sub_le {K : ℕ} (hK : 0 < K) (n : ℤ) :
    |tailCutoff K (n + 1) - tailCutoff K n| ≤ 1 / (K : ℝ) := by
  let a : ℝ := ((n + 1).natAbs : ℝ)
  let b : ℝ := (n.natAbs : ℝ)
  let fa : ℝ := (a - (K : ℝ)) / (K : ℝ)
  let fb : ℝ := (b - (K : ℝ)) / (K : ℝ)
  have hmin : |min 1 fa - min 1 fb| ≤ |fa - fb| := by
    rcases le_total 1 fa with h1 | h1 <;> rcases le_total 1 fb with h2 | h2
    · simp [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right h1, min_eq_right h2]
  have hmax : |max 0 (min 1 fa) - max 0 (min 1 fb)| ≤ |min 1 fa - min 1 fb| := by
    rcases le_total 0 (min 1 fa) with h1 | h1 <;> rcases le_total 0 (min 1 fb) with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left h1, max_eq_left h2]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hab : |a - b| ≤ 1 := by
    have hn1 : (n + 1).natAbs ≤ n.natAbs + 1 := by omega
    have hn2 : n.natAbs ≤ (n + 1).natAbs + 1 := by omega
    have hr1 : a ≤ b + 1 := by dsimp [a, b]; exact_mod_cast hn1
    have hr2 : b ≤ a + 1 := by dsimp [a, b]; exact_mod_cast hn2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hfab : |fa - fb| ≤ 1 / (K : ℝ) := by
    have hdiff : fa - fb = (a - b) / (K : ℝ) := by
      dsimp [fa, fb]
      ring
    rw [hdiff, abs_div, abs_of_pos hK_pos]
    exact div_le_div_of_nonneg_right hab hK_pos.le
  calc
    |tailCutoff K (n + 1) - tailCutoff K n|
      = |max 0 (min 1 fa) - max 0 (min 1 fb)| := rfl
    _ ≤ |min 1 fa - min 1 fb| := hmax
    _ ≤ |fa - fb| := hmin
    _ ≤ 1 / (K : ℝ) := hfab

private noncomputable def tailWeight (K : ℕ) (x : LatticeL2) : ℝ :=
  ∑' n : ℤ, tailCutoff K n * ‖x n‖ ^ 2

private lemma summable_tailWeight (K : ℕ) (x : LatticeL2) :
    Summable (fun n : ℤ ↦ tailCutoff K n * ‖x n‖ ^ 2) :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (tailCutoff_nonneg K n) (sq_nonneg _))
    (fun n ↦ by
      calc
        tailCutoff K n * ‖x n‖ ^ 2 ≤ 1 * ‖x n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (tailCutoff_le_one K n) (sq_nonneg _)
        _ = ‖x n‖ ^ 2 := one_mul _)
    (summable_norm_sq x)

private lemma tailWeight_le_norm_sq (K : ℕ) (x : LatticeL2) :
    tailWeight K x ≤ ‖x‖ ^ 2 := by
  rw [tailWeight, norm_sq_eq_tsum]
  refine (summable_tailWeight K x).tsum_le_tsum (fun n ↦ ?_) (summable_norm_sq x)
  calc
    tailCutoff K n * ‖x n‖ ^ 2 ≤ 1 * ‖x n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (tailCutoff_le_one K n) (sq_nonneg _)
    _ = ‖x n‖ ^ 2 := one_mul _

private lemma tail_sum_le_tailWeight {K : ℕ} (hK : 0 < K) (x : LatticeL2) :
    ‖x‖ ^ 2 - ∑ n ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ), ‖x n‖ ^ 2 ≤
      tailWeight K x := by
  let F := Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ)
  have hsum_box :
      (∑ n ∈ F, ‖x n‖ ^ 2) = ∑' n : ℤ, (if n ∈ F then ‖x n‖ ^ 2 else 0) := by
    rw [tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [hn]
    · intro n hn
      simp [hn]
  have hsum_ind : Summable (fun n : ℤ ↦ if n ∈ F then ‖x n‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := F) fun n hn ↦ by simp [hn]
  rw [norm_sq_eq_tsum, hsum_box, ← (summable_norm_sq x).tsum_sub hsum_ind]
  refine ((summable_norm_sq x).sub hsum_ind).tsum_le_tsum (fun n ↦ ?_) (summable_tailWeight K x)
  by_cases hn : n ∈ F
  · simp [hn, mul_nonneg (tailCutoff_nonneg K n) (sq_nonneg _)]
  · have hnat : 2 * K ≤ n.natAbs := by
      simp only [F, Finset.mem_Icc] at hn
      omega
    simp [hn, tailCutoff_eq_one_of_two_mul_le hK hnat]

private lemma sum_Icc_weight_mul_sub (χ a : ℤ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), χ n * (a (n + 1) - a n) =
      χ (N : ℤ) * a ((N : ℤ) + 1) - χ (-(N : ℤ)) * a (-(N : ℤ)) +
        ∑ n ∈ Finset.Icc (-(N : ℤ) + 1) (N : ℤ), (χ (n - 1) - χ n) * a n := by
  induction N with
  | zero =>
    have hemp : Finset.Icc (-((0 : ℕ) : ℤ) + 1) ((0 : ℕ) : ℤ) = ∅ := by
      ext k
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp]
    simp
    ring
  | succ N ih =>
    have hF1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hmem2 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hF2 : Finset.Icc (-((N + 1 : ℕ) : ℤ) + 1) ((N + 1 : ℕ) : ℤ) =
        insert (-(N : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ) + 1) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem3 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ) + 1) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hmem4 : -(N : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hF1, Finset.sum_insert hmem2, Finset.sum_insert hmem1, ih,
      hF2, Finset.sum_insert hmem4, Finset.sum_insert hmem3]
    have hi2 : -((N : ℤ) + 1) = -(N : ℤ) - 1 := by omega
    simp only [Nat.cast_add, Nat.cast_one, hi2, sub_add_cancel, add_sub_cancel_right]
    ring

private lemma tailWeight_dfALSemigroup_le {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR_pos : 0 < R_μ) (hR : 4 * μ * R_μ ^ 2 < δ)
    {g : LatticeL2} (hg : alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2)
    {ψ₀ : LatticeL2} (hψ₀ : ψ₀ ∈ Metric.closedBall 0 R_μ)
    {t : ℝ} (ht : 0 ≤ t) {K : ℕ} (hK : 0 < K) :
    tailWeight K (dfALSemigroup μ δ g t ψ₀) ≤
      R_μ ^ 2 * Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t) +
        ((2 / (K : ℝ)) * R_μ ^ 2 + (1 / δ) * ∑' n : ℤ, tailCutoff K n * ‖g n‖ ^ 2) /
          (δ - 4 * μ * R_μ ^ 2) := by
  let lam : ℝ := δ - 4 * μ * R_μ ^ 2
  have hlam : 0 < lam := sub_pos.mpr hR
  let ψ : ℝ → LatticeL2 := fun s ↦ dfALSemigroup μ δ g s ψ₀
  have hψ0 : ψ 0 = ψ₀ := dfALSemigroup_zero μ δ g ψ₀
  have hψ0_norm : ‖ψ 0‖ ≤ R_μ := by
    rw [hψ0]
    simpa [Metric.mem_closedBall, dist_zero_right] using hψ₀
  have hball_all : ∀ s ≥ 0, ‖ψ s‖ ≤ R_μ := fun s hs ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      mapsTo_dfALSemigroup_closedBall hμ hδ hR_pos hR hg hs hψ₀
  have hcont_ψ : Continuous ψ := continuous_dfALSemigroup_eval hμ hδ g ψ₀
  let C_K : ℝ := (2 / (K : ℝ)) * R_μ ^ 2 + (1 / δ) * ∑' n : ℤ, tailCutoff K n * ‖g n‖ ^ 2
  let S : ℕ → ℝ → ℝ := fun N s ↦
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), tailCutoff K n * ‖ψ s n‖ ^ 2
  have hS_bound : ∀ N : ℕ,
      Real.exp (lam * t) * S N t - S N 0 ≤
        C_K * ((Real.exp (lam * t) - 1) / lam) +
          ∫ s in (0 : ℝ)..t,
            Real.exp (lam * s) * (2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)) := by
    intro N
    let F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let term : ℤ → ℝ → ℝ := fun n s ↦ tailCutoff K n * ‖ψ s n‖ ^ 2
    let term' : ℤ → ℝ → ℝ := fun n s ↦
      tailCutoff K n * (2 * RCLike.re (inner ℂ (alField μ δ g (ψ s) n) (ψ s n)))
    have hcoord_deriv : ∀ (n : ℤ) {s : ℝ} (hs : 0 ≤ s),
        HasDerivWithinAt (fun u ↦ ψ u n) (alField μ δ g (ψ s) n) (Set.Ici 0) s := by
      intro n s hs
      let ev : LatticeL2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n
      exact ((ev.restrictScalars ℝ).hasFDerivAt (x := ψ s)).comp_hasDerivWithinAt s
        (hasDerivWithinAt_dfALSemigroup hμ hδ g ψ₀ hs)
    have hterm_deriv : ∀ (n : ℤ) {s : ℝ} (hs : 0 ≤ s),
        HasDerivWithinAt (term n) (term' n s) (Set.Ici 0) s := by
      intro n s hs
      have hc := hcoord_deriv n hs
      have hinner : HasDerivWithinAt (fun u ↦ inner ℂ (ψ u n) (ψ u n))
          (inner ℂ (ψ s n) (alField μ δ g (ψ s) n) +
            inner ℂ (alField μ δ g (ψ s) n) (ψ s n)) (Set.Ici 0) s :=
        hc.inner ℂ hc
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s hinner
      have heq_fn : (fun u ↦ ‖ψ u n‖ ^ 2) = fun u ↦ RCLike.re (inner ℂ (ψ u n) (ψ u n)) := by
        ext u
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
        norm_cast
      have heq_d :
          RCLike.re (inner ℂ (ψ s n) (alField μ δ g (ψ s) n) +
              inner ℂ (alField μ δ g (ψ s) n) (ψ s n)) =
            2 * RCLike.re (inner ℂ (alField μ δ g (ψ s) n) (ψ s n)) := by
        have hconj :
            RCLike.re (inner ℂ (ψ s n) (alField μ δ g (ψ s) n)) =
              RCLike.re (inner ℂ (alField μ δ g (ψ s) n) (ψ s n)) := by
          rw [← inner_conj_symm]
          simp only [RCLike.re_to_complex, Complex.conj_re]
        rw [map_add, hconj]
        ring
      have hnsq : HasDerivWithinAt (fun u ↦ ‖ψ u n‖ ^ 2)
          (2 * RCLike.re (inner ℂ (alField μ δ g (ψ s) n) (ψ s n))) (Set.Ici 0) s := by
        rw [heq_fn, ← heq_d]
        exact hre
      exact hnsq.const_mul (tailCutoff K n)
    have hS_deriv : ∀ {s : ℝ} (hs : 0 ≤ s),
        HasDerivWithinAt (S N) (∑ n ∈ F, term' n s) (Set.Ici 0) s := by
      intro s hs
      have hsum := HasDerivWithinAt.sum (u := F) fun n _ ↦ hterm_deriv n hs
      have hfn : (∑ n ∈ F, term n) = S N := by
        ext u
        simp [S, F, term]
      rwa [hfn] at hsum
    let W : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * S N s
    let W' : ℝ → ℝ := fun s ↦
      Real.exp (lam * s) * lam * S N s + Real.exp (lam * s) * (∑ n ∈ F, term' n s)
    have hW_deriv : ∀ {s : ℝ} (hs : 0 ≤ s), HasDerivWithinAt W (W' s) (Set.Ici 0) s := by
      intro s hs
      have hexp : HasDerivAt (fun u ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
        simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id s).const_mul lam).exp
      exact hexp.hasDerivWithinAt.mul (hS_deriv hs)
    have hW'_le : ∀ s ∈ Set.Icc 0 t,
        W' s ≤
          Real.exp (lam * s) *
            (C_K + 2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)) := by
      intro s hs
      have hψs_R : ‖ψ s‖ ≤ R_μ := hball_all s hs.1
      let a : ℤ → ℝ := fun m ↦ RCLike.re (inner ℂ (-Complex.I * ψ s m) (ψ s (m - 1)))
      have ha_bound : ∀ m : ℤ, |a m| ≤ ‖ψ s m‖ * ‖ψ s (m - 1)‖ := by
        intro m
        dsimp [a]
        calc
          |RCLike.re (inner ℂ (-Complex.I * ψ s m) (ψ s (m - 1)))|
            ≤ ‖inner ℂ (-Complex.I * ψ s m) (ψ s (m - 1))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖-Complex.I * ψ s m‖ * ‖ψ s (m - 1)‖ := norm_inner_le_norm _ _
          _ = ‖ψ s m‖ * ‖ψ s (m - 1)‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hskew : ∀ m : ℤ,
          RCLike.re (inner ℂ (-Complex.I * ψ s (m + 1)) (ψ s m)) +
            RCLike.re (inner ℂ (-Complex.I * ψ s m) (ψ s (m + 1))) = 0 := by
        intro m
        rw [RCLike.inner_apply, RCLike.inner_apply]
        simp only [RCLike.re_to_complex, map_mul, map_neg, Complex.conj_I, Complex.mul_re,
          Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.conj_re, Complex.conj_im]
        ring
      have hlin_term : ∀ n : ℤ,
          RCLike.re (inner ℂ (-Complex.I * (ψ s (n + 1) + ψ s (n - 1))) (ψ s n)) =
            a (n + 1) - a n := by
        intro n
        have h1 :
            -Complex.I * (ψ s (n + 1) + ψ s (n - 1)) =
              -Complex.I * ψ s (n + 1) + -Complex.I * ψ s (n - 1) := by ring
        rw [h1, inner_add_left, map_add]
        have ha_plus :
            RCLike.re (inner ℂ (-Complex.I * ψ s (n + 1)) (ψ s n)) = a (n + 1) := by
          dsimp [a]
          rw [add_sub_cancel_right]
        have ha_minus :
            RCLike.re (inner ℂ (-Complex.I * ψ s (n - 1)) (ψ s n)) = -a n := by
          have h2 := hskew (n - 1)
          have hi2 : n - 1 + 1 = n := sub_add_cancel n 1
          rw [hi2] at h2
          have h_an : a n = RCLike.re (inner ℂ (-Complex.I * ψ s n) (ψ s (n - 1))) := rfl
          linarith
        rw [ha_plus, ha_minus]
        ring
      have hterm_decomp : ∀ n : ℤ,
          term' n s ≤
            2 * (tailCutoff K n * (a (n + 1) - a n)) +
              (4 * μ * R_μ ^ 2 - δ) * (tailCutoff K n * ‖ψ s n‖ ^ 2) +
              (1 / δ) * (tailCutoff K n * ‖g n‖ ^ 2) := by
        intro n
        have hχ0 : 0 ≤ tailCutoff K n := tailCutoff_nonneg K n
        have hal :
            alField μ δ g (ψ s) n =
              -Complex.I * (ψ s (n + 1) + ψ s (n - 1)) +
                (-Complex.I * ((μ : ℂ) * ((‖ψ s n‖ ^ 2 : ℝ) : ℂ) *
                  (ψ s (n + 1) + ψ s (n - 1)))) -
                (δ : ℂ) * ψ s n - Complex.I * g n :=
          alField_apply μ δ g (ψ s) n
        have hre_split :
            RCLike.re (inner ℂ (alField μ δ g (ψ s) n) (ψ s n)) =
              RCLike.re (inner ℂ (-Complex.I * (ψ s (n + 1) + ψ s (n - 1))) (ψ s n)) +
                RCLike.re (inner ℂ (-Complex.I * ((μ : ℂ) * ((‖ψ s n‖ ^ 2 : ℝ) : ℂ) *
                  (ψ s (n + 1) + ψ s (n - 1)))) (ψ s n)) -
                RCLike.re (inner ℂ ((δ : ℂ) * ψ s n) (ψ s n)) -
                RCLike.re (inner ℂ (Complex.I * g n) (ψ s n)) := by
          rw [hal, inner_sub_left, inner_sub_left, inner_add_left, map_sub, map_sub, map_add]
        have hnl_n :
            RCLike.re (inner ℂ (-Complex.I * ((μ : ℂ) * ((‖ψ s n‖ ^ 2 : ℝ) : ℂ) *
              (ψ s (n + 1) + ψ s (n - 1)))) (ψ s n)) ≤
              2 * μ * R_μ ^ 2 * ‖ψ s n‖ ^ 2 := by
          have habs :
              |RCLike.re (inner ℂ (-Complex.I * ((μ : ℂ) * ((‖ψ s n‖ ^ 2 : ℝ) : ℂ) *
                (ψ s (n + 1) + ψ s (n - 1)))) (ψ s n))| ≤
                2 * μ * R_μ ^ 2 * ‖ψ s n‖ ^ 2 := by
            calc
              |RCLike.re (inner ℂ (-Complex.I * ((μ : ℂ) * ((‖ψ s n‖ ^ 2 : ℝ) : ℂ) *
                  (ψ s (n + 1) + ψ s (n - 1)))) (ψ s n))|
                ≤ ‖inner ℂ (-Complex.I * ((μ : ℂ) * ((‖ψ s n‖ ^ 2 : ℝ) : ℂ) *
                    (ψ s (n + 1) + ψ s (n - 1)))) (ψ s n)‖ := Complex.abs_re_le_norm _
              _ ≤ ‖-Complex.I * ((μ : ℂ) * ((‖ψ s n‖ ^ 2 : ℝ) : ℂ) *
                    (ψ s (n + 1) + ψ s (n - 1)))‖ * ‖ψ s n‖ := norm_inner_le_norm _ _
              _ = μ * ‖ψ s n‖ ^ 2 * ‖ψ s (n + 1) + ψ s (n - 1)‖ * ‖ψ s n‖ := by
                  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_mul,
                    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_nonneg hμ, abs_of_nonneg (sq_nonneg ‖ψ s n‖)]
              _ ≤ μ * ‖ψ s n‖ ^ 2 * (2 * R_μ) * R_μ := by
                  have hnb : ‖ψ s (n + 1) + ψ s (n - 1)‖ ≤ 2 * R_μ := by
                    calc
                      ‖ψ s (n + 1) + ψ s (n - 1)‖ ≤ ‖ψ s (n + 1)‖ + ‖ψ s (n - 1)‖ :=
                        norm_add_le _ _
                      _ ≤ R_μ + R_μ :=
                        add_le_add ((norm_apply_le _ _).trans hψs_R)
                          ((norm_apply_le _ _).trans hψs_R)
                      _ = 2 * R_μ := by ring
                  have hψn_R : ‖ψ s n‖ ≤ R_μ := (norm_apply_le _ _).trans hψs_R
                  gcongr
              _ = 2 * μ * R_μ ^ 2 * ‖ψ s n‖ ^ 2 := by ring
          exact (le_abs_self _).trans habs
        have hdamp_n :
            RCLike.re (inner ℂ ((δ : ℂ) * ψ s n) (ψ s n)) = δ * ‖ψ s n‖ ^ 2 := by
          rw [← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K,
            RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal]
          norm_cast
        have hforce_n :
            -RCLike.re (inner ℂ (Complex.I * g n) (ψ s n)) ≤ ‖g n‖ * ‖ψ s n‖ := by
          have habs : |RCLike.re (inner ℂ (Complex.I * g n) (ψ s n))| ≤ ‖g n‖ * ‖ψ s n‖ := by
            calc
              |RCLike.re (inner ℂ (Complex.I * g n) (ψ s n))|
                ≤ ‖inner ℂ (Complex.I * g n) (ψ s n)‖ := Complex.abs_re_le_norm _
              _ ≤ ‖Complex.I * g n‖ * ‖ψ s n‖ := norm_inner_le_norm _ _
              _ = ‖g n‖ * ‖ψ s n‖ := by rw [norm_mul, Complex.norm_I, one_mul]
          linarith [(abs_le.mp habs).1]
        have hyoung_n :
            2 * ‖g n‖ * ‖ψ s n‖ ≤ δ * ‖ψ s n‖ ^ 2 + (1 / δ) * ‖g n‖ ^ 2 := by
          have h1 : 2 * δ * ‖g n‖ * ‖ψ s n‖ ≤ δ ^ 2 * ‖ψ s n‖ ^ 2 + ‖g n‖ ^ 2 := by
            nlinarith [sq_nonneg (δ * ‖ψ s n‖ - ‖g n‖)]
          have h2 := div_le_div_of_nonneg_right h1 hδ.le
          calc
            2 * ‖g n‖ * ‖ψ s n‖ = (2 * δ * ‖g n‖ * ‖ψ s n‖) / δ := by field_simp [hδ.ne']
            _ ≤ (δ ^ 2 * ‖ψ s n‖ ^ 2 + ‖g n‖ ^ 2) / δ := h2
            _ = δ * ‖ψ s n‖ ^ 2 + (1 / δ) * ‖g n‖ ^ 2 := by field_simp [hδ.ne']
        have h2re :
            2 * RCLike.re (inner ℂ (alField μ δ g (ψ s) n) (ψ s n)) ≤
              2 * (a (n + 1) - a n) + (4 * μ * R_μ ^ 2 - δ) * ‖ψ s n‖ ^ 2 +
                (1 / δ) * ‖g n‖ ^ 2 := by
          rw [hre_split, hlin_term n, hdamp_n]
          linarith
        calc
          term' n s
            = tailCutoff K n * (2 * RCLike.re (inner ℂ (alField μ δ g (ψ s) n) (ψ s n))) := rfl
          _ ≤ tailCutoff K n *
                (2 * (a (n + 1) - a n) + (4 * μ * R_μ ^ 2 - δ) * ‖ψ s n‖ ^ 2 +
                  (1 / δ) * ‖g n‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2re hχ0
          _ = 2 * (tailCutoff K n * (a (n + 1) - a n)) +
                (4 * μ * R_μ ^ 2 - δ) * (tailCutoff K n * ‖ψ s n‖ ^ 2) +
                (1 / δ) * (tailCutoff K n * ‖g n‖ ^ 2) := by ring
      have hlin_sum :
          2 * ∑ n ∈ F, tailCutoff K n * (a (n + 1) - a n) ≤
            (2 / (K : ℝ)) * R_μ ^ 2 +
              2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) := by
        have htele_eq :
            ∑ n ∈ F, tailCutoff K n * (a (n + 1) - a n) =
              tailCutoff K (N : ℤ) * a ((N : ℤ) + 1) -
                tailCutoff K (-(N : ℤ)) * a (-(N : ℤ)) +
                ∑ n ∈ Finset.Icc (-(N : ℤ) + 1) (N : ℤ),
                  (tailCutoff K (n - 1) - tailCutoff K n) * a n :=
          sum_Icc_weight_mul_sub (tailCutoff K) a N
        rw [htele_eq]
        have hb1 : tailCutoff K (N : ℤ) * a ((N : ℤ) + 1) ≤ R_μ * ‖ψ s ((N : ℤ) + 1)‖ := by
          have ha1 : a ((N : ℤ) + 1) ≤ R_μ * ‖ψ s ((N : ℤ) + 1)‖ := by
            have h := (le_abs_self _).trans (ha_bound ((N : ℤ) + 1))
            have hi : (N : ℤ) + 1 - 1 = (N : ℤ) := add_sub_cancel_right _ _
            rw [hi] at h
            have hN_R : ‖ψ s (N : ℤ)‖ ≤ R_μ := (norm_apply_le _ _).trans hψs_R
            nlinarith [norm_nonneg (ψ s ((N : ℤ) + 1))]
          calc
            tailCutoff K (N : ℤ) * a ((N : ℤ) + 1)
              ≤ 1 * (R_μ * ‖ψ s ((N : ℤ) + 1)‖) := by
                rcases le_total 0 (a ((N : ℤ) + 1)) with ha0 | ha0
                · exact mul_le_mul (tailCutoff_le_one K _) ha1 ha0 zero_le_one
                · exact (mul_nonpos_of_nonneg_of_nonpos (tailCutoff_nonneg K _) ha0).trans
                    (by positivity)
            _ = R_μ * ‖ψ s ((N : ℤ) + 1)‖ := one_mul _
        have hb2 : -tailCutoff K (-(N : ℤ)) * a (-(N : ℤ)) ≤ R_μ * ‖ψ s (-(N : ℤ) - 1)‖ := by
          have ha2 : |a (-(N : ℤ))| ≤ R_μ * ‖ψ s (-(N : ℤ) - 1)‖ := by
            have h := ha_bound (-(N : ℤ))
            have hN_R : ‖ψ s (-(N : ℤ))‖ ≤ R_μ := (norm_apply_le _ _).trans hψs_R
            nlinarith [norm_nonneg (ψ s (-(N : ℤ) - 1))]
          have hneg_le : -a (-(N : ℤ)) ≤ R_μ * ‖ψ s (-(N : ℤ) - 1)‖ := by
            linarith [(abs_le.mp ha2).1]
          calc
            -tailCutoff K (-(N : ℤ)) * a (-(N : ℤ))
              = tailCutoff K (-(N : ℤ)) * (-a (-(N : ℤ))) := by ring
            _ ≤ 1 * (R_μ * ‖ψ s (-(N : ℤ) - 1)‖) := by
                rcases le_total 0 (-a (-(N : ℤ))) with ha0 | ha0
                · exact mul_le_mul (tailCutoff_le_one K _) hneg_le ha0 zero_le_one
                · exact (mul_nonpos_of_nonneg_of_nonpos (tailCutoff_nonneg K _) ha0).trans
                    (by positivity)
            _ = R_μ * ‖ψ s (-(N : ℤ) - 1)‖ := one_mul _
        let G := Finset.Icc (-(N : ℤ) + 1) (N : ℤ)
        have hmid :
            ∑ n ∈ G, (tailCutoff K (n - 1) - tailCutoff K n) * a n ≤
              (1 / (K : ℝ)) * R_μ ^ 2 := by
          have hterm_g : ∀ n ∈ G,
              (tailCutoff K (n - 1) - tailCutoff K n) * a n ≤
                (1 / (2 * (K : ℝ))) * (‖ψ s n‖ ^ 2 + ‖ψ s (n - 1)‖ ^ 2) := by
            intro n _
            have hstep : |tailCutoff K (n - 1) - tailCutoff K n| ≤ 1 / (K : ℝ) := by
              have h1 := abs_tailCutoff_sub_le hK (n - 1)
              have hi : n - 1 + 1 = n := sub_add_cancel n 1
              rw [hi, abs_sub_comm] at h1
              exact h1
            have habs_prod :
                |(tailCutoff K (n - 1) - tailCutoff K n) * a n| ≤
                  (1 / (K : ℝ)) * (‖ψ s n‖ * ‖ψ s (n - 1)‖) := by
              rw [abs_mul]
              exact mul_le_mul hstep (ha_bound n) (abs_nonneg _) (by positivity)
            have hsq_amgm :
                2 * (‖ψ s n‖ * ‖ψ s (n - 1)‖) ≤ ‖ψ s n‖ ^ 2 + ‖ψ s (n - 1)‖ ^ 2 := by
              nlinarith [sq_nonneg (‖ψ s n‖ - ‖ψ s (n - 1)‖)]
            have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
            calc
              (tailCutoff K (n - 1) - tailCutoff K n) * a n
                ≤ |(tailCutoff K (n - 1) - tailCutoff K n) * a n| := le_abs_self _
              _ ≤ (1 / (K : ℝ)) * (‖ψ s n‖ * ‖ψ s (n - 1)‖) := habs_prod
              _ = (2 * (‖ψ s n‖ * ‖ψ s (n - 1)‖)) / (2 * (K : ℝ)) := by ring
              _ ≤ (‖ψ s n‖ ^ 2 + ‖ψ s (n - 1)‖ ^ 2) / (2 * (K : ℝ)) :=
                  div_le_div_of_nonneg_right hsq_amgm (by positivity)
              _ = (1 / (2 * (K : ℝ))) * (‖ψ s n‖ ^ 2 + ‖ψ s (n - 1)‖ ^ 2) := by ring
          have hsum1 : ∑ n ∈ G, ‖ψ s n‖ ^ 2 ≤ R_μ ^ 2 := by
            have h1 := (summable_norm_sq (ψ s)).sum_le_tsum G (fun _ _ ↦ sq_nonneg _)
            rw [← norm_sq_eq_tsum] at h1
            nlinarith [norm_nonneg (ψ s)]
          have hsum2 : ∑ n ∈ G, ‖ψ s (n - 1)‖ ^ 2 ≤ R_μ ^ 2 := by
            let G' := G.image (fun n : ℤ ↦ n - 1)
            have hinj : Set.InjOn (fun n : ℤ ↦ n - 1) G := fun x _ y _ hxy ↦ sub_left_injective hxy
            have heq : ∑ m ∈ G', ‖ψ s m‖ ^ 2 = ∑ n ∈ G, ‖ψ s (n - 1)‖ ^ 2 :=
              Finset.sum_image hinj
            rw [← heq]
            have h1 := (summable_norm_sq (ψ s)).sum_le_tsum G' (fun _ _ ↦ sq_nonneg _)
            rw [← norm_sq_eq_tsum] at h1
            nlinarith [norm_nonneg (ψ s)]
          calc
            ∑ n ∈ G, (tailCutoff K (n - 1) - tailCutoff K n) * a n
              ≤ ∑ n ∈ G, (1 / (2 * (K : ℝ))) * (‖ψ s n‖ ^ 2 + ‖ψ s (n - 1)‖ ^ 2) :=
                Finset.sum_le_sum hterm_g
            _ = (1 / (2 * (K : ℝ))) * ((∑ n ∈ G, ‖ψ s n‖ ^ 2) + (∑ n ∈ G, ‖ψ s (n - 1)‖ ^ 2)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
            _ ≤ (1 / (2 * (K : ℝ))) * (R_μ ^ 2 + R_μ ^ 2) := by gcongr
            _ = (1 / (K : ℝ)) * R_μ ^ 2 := by ring
        have hmid' :
            ∑ n ∈ Finset.Icc (-(N : ℤ) + 1) (N : ℤ),
              (tailCutoff K (n - 1) - tailCutoff K n) * a n ≤
                (1 / (K : ℝ)) * R_μ ^ 2 := hmid
        calc
          2 * (tailCutoff K (N : ℤ) * a ((N : ℤ) + 1) -
              tailCutoff K (-(N : ℤ)) * a (-(N : ℤ)) +
              ∑ n ∈ Finset.Icc (-(N : ℤ) + 1) (N : ℤ),
                (tailCutoff K (n - 1) - tailCutoff K n) * a n)
            ≤ 2 * (R_μ * ‖ψ s ((N : ℤ) + 1)‖ + R_μ * ‖ψ s (-(N : ℤ) - 1)‖ +
                (1 / (K : ℝ)) * R_μ ^ 2) := by
              nlinarith
          _ = (2 / (K : ℝ)) * R_μ ^ 2 +
                2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) := by ring
      have hg_sum :
          (1 / δ) * ∑ n ∈ F, tailCutoff K n * ‖g n‖ ^ 2 ≤
            (1 / δ) * ∑' n : ℤ, tailCutoff K n * ‖g n‖ ^ 2 := by
        gcongr
        exact (summable_tailWeight K g).sum_le_tsum F
          (fun n _ ↦ mul_nonneg (tailCutoff_nonneg K n) (sq_nonneg _))
      have hS'_le :
          ∑ n ∈ F, term' n s ≤
            -lam * S N s + C_K + 2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) := by
        have hsum_ub :
            ∑ n ∈ F, term' n s ≤
              2 * (∑ n ∈ F, tailCutoff K n * (a (n + 1) - a n)) +
                (4 * μ * R_μ ^ 2 - δ) * S N s +
                (1 / δ) * (∑ n ∈ F, tailCutoff K n * ‖g n‖ ^ 2) := by
          calc
            ∑ n ∈ F, term' n s
              ≤ ∑ n ∈ F, (2 * (tailCutoff K n * (a (n + 1) - a n)) +
                  (4 * μ * R_μ ^ 2 - δ) * (tailCutoff K n * ‖ψ s n‖ ^ 2) +
                  (1 / δ) * (tailCutoff K n * ‖g n‖ ^ 2)) :=
                Finset.sum_le_sum fun n _ ↦ hterm_decomp n
            _ = 2 * (∑ n ∈ F, tailCutoff K n * (a (n + 1) - a n)) +
                  (4 * μ * R_μ ^ 2 - δ) * S N s +
                  (1 / δ) * (∑ n ∈ F, tailCutoff K n * ‖g n‖ ^ 2) := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S, F]
        have h_rhs_eq :
            ((2 / (K : ℝ)) * R_μ ^ 2 +
              2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)) +
              (4 * μ * R_μ ^ 2 - δ) * S N s +
              (1 / δ) * ∑' n : ℤ, tailCutoff K n * ‖g n‖ ^ 2 =
            -lam * S N s + C_K + 2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) := by
          dsimp [lam, C_K]
          ring
        linarith
      have hexp_pos : 0 ≤ Real.exp (lam * s) := (Real.exp_pos _).le
      calc
        W' s = Real.exp (lam * s) * (lam * S N s + ∑ n ∈ F, term' n s) := by
            dsimp [W']
            ring
        _ ≤ Real.exp (lam * s) *
              (C_K + 2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)) :=
            mul_le_mul_of_nonneg_left (by linarith) hexp_pos
    have hcont_S' : Continuous (fun s ↦ ∑ n ∈ F, term' n s) := by
      have hterm_cont : ∀ n : ℤ, Continuous (term' n) := by
        intro n
        have hcoord_cont : Continuous (fun s ↦ ψ s n) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).continuous.comp hcont_ψ
        have hal_cont : Continuous (fun s ↦ alField μ δ g (ψ s) n) := by
          simp only [alField_apply]
          have hp : Continuous (fun s ↦ ψ s (n + 1)) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (n + 1)).continuous.comp hcont_ψ
          have hm : Continuous (fun s ↦ ψ s (n - 1)) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (n - 1)).continuous.comp hcont_ψ
          fun_prop
        dsimp [term']
        fun_prop
      fun_prop
    have hcont_S : Continuous (S N) := by
      have hterm0_cont : ∀ n : ℤ, Continuous (fun s ↦ tailCutoff K n * ‖ψ s n‖ ^ 2) := by
        intro n
        have hcoord_cont : Continuous (fun s ↦ ψ s n) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).continuous.comp hcont_ψ
        fun_prop
      dsimp [S]
      fun_prop
    have hcont_W' : Continuous W' := by
      dsimp [W']
      fun_prop
    have hint_W : ∫ s in (0 : ℝ)..t, W' s = W t - W 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (fun s hs ↦ (hW_deriv hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
        (fun s hs ↦ (hW_deriv hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
        (hcont_W'.intervalIntegrable 0 t)
    have hcont_rhs : Continuous
        (fun s ↦ Real.exp (lam * s) *
          (C_K + 2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖))) := by
      have hp : Continuous (fun s ↦ ψ s ((N : ℤ) + 1)) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 ((N : ℤ) + 1)).continuous.comp hcont_ψ
      have hm : Continuous (fun s ↦ ψ s (-(N : ℤ) - 1)) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(N : ℤ) - 1)).continuous.comp hcont_ψ
      fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
      (hcont_W'.intervalIntegrable 0 t) (hcont_rhs.intervalIntegrable 0 t) hW'_le
    have hsplit_int :
        (∫ s in (0 : ℝ)..t, Real.exp (lam * s) *
          (C_K + 2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖))) =
          C_K * ((Real.exp (lam * t) - 1) / lam) +
            ∫ s in (0 : ℝ)..t,
              Real.exp (lam * s) * (2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)) := by
      have hrew_fn :
          (fun s ↦ Real.exp (lam * s) *
            (C_K + 2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖))) =
            fun s ↦ C_K * Real.exp (lam * s) +
              Real.exp (lam * s) * (2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)) := by
        ext s
        ring
      have hint1 : IntervalIntegrable (fun s ↦ C_K * Real.exp (lam * s))
          MeasureTheory.volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          C_K).intervalIntegrable 0 t
      have hint2 : IntervalIntegrable
          (fun s ↦ Real.exp (lam * s) * (2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)))
          MeasureTheory.volume 0 t := by
        refine Continuous.intervalIntegrable ?_ 0 t
        have hp : Continuous (fun s ↦ ψ s ((N : ℤ) + 1)) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 ((N : ℤ) + 1)).continuous.comp hcont_ψ
        have hm : Continuous (fun s ↦ ψ s (-(N : ℤ) - 1)) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(N : ℤ) - 1)).continuous.comp hcont_ψ
        fun_prop
      have hexp_int :
          ∫ s in (0 : ℝ)..t, Real.exp (lam * s) = (Real.exp (lam * t) - 1) / lam := by
        have hd_exp : ∀ s ∈ Set.uIcc 0 t,
            HasDerivAt (fun u ↦ Real.exp (lam * u) / lam) (Real.exp (lam * s)) s := by
          intro s _
          have h1 : HasDerivAt (fun u ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
            simpa only [Function.comp_def, id_eq, mul_one] using
              ((hasDerivAt_id s).const_mul lam).exp
          refine (h1.div_const lam).congr_deriv ?_
          field_simp [hlam.ne']
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_exp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
        rw [hftc, mul_zero, Real.exp_zero]
        ring
      rw [hrew_fn, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        hexp_int]
    rw [hint_W, hsplit_int] at hmono
    dsimp [W] at hmono
    simp only [mul_zero, Real.exp_zero, one_mul] at hmono
    exact hmono
  have h_Icc_top : Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    obtain ⟨M, hM⟩ := F.bddAbove
    obtain ⟨m, hm⟩ := F.bddBelow
    refine ⟨max M.natAbs m.natAbs, fun N hN x hx ↦ ?_⟩
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have := hm hx
      omega
    · have := hM hx
      omega
  have hS_tendsto : ∀ s, Filter.Tendsto (fun N : ℕ ↦ S N s) Filter.atTop
      (nhds (tailWeight K (ψ s))) := fun s ↦
    (summable_tailWeight K (ψ s)).hasSum.comp h_Icc_top
  have hbnd_int_tendsto :
      Filter.Tendsto
        (fun N : ℕ ↦ ∫ s in (0 : ℝ)..t,
          Real.exp (lam * s) * (2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)))
        Filter.atTop (nhds 0) := by
    have hrew : ∀ N : ℕ,
        (∫ s in (0 : ℝ)..t,
          Real.exp (lam * s) * (2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖))) =
          ∫ s in Set.Ioc (0 : ℝ) t,
            Real.exp (lam * s) * (2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)) :=
      fun _ ↦ intervalIntegral.integral_of_le ht
    simp_rw [hrew]
    have hzero_int : (∫ _ in Set.Ioc (0 : ℝ) t, (0 : ℝ)) = 0 := by simp
    conv_rhs => rw [← hzero_int]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ Real.exp (lam * t) * (4 * R_μ ^ 2)) ?_ ?_ ?_ ?_
    · intro N
      have hcont_N : Continuous
          (fun s ↦ Real.exp (lam * s) *
            (2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖))) := by
        have hp : Continuous (fun s ↦ ψ s ((N : ℤ) + 1)) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 ((N : ℤ) + 1)).continuous.comp hcont_ψ
        have hm : Continuous (fun s ↦ ψ s (-(N : ℤ) - 1)) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(N : ℤ) - 1)).continuous.comp hcont_ψ
        fun_prop
      exact hcont_N.aestronglyMeasurable
    · exact MeasureTheory.integrableOn_const (by simp)
    · intro N
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      have h1 : ‖ψ s ((N : ℤ) + 1)‖ ≤ R_μ := (norm_apply_le (ψ s) _).trans (hball_all s hs.1.le)
      have h2 : ‖ψ s (-(N : ℤ) - 1)‖ ≤ R_μ := (norm_apply_le (ψ s) _).trans (hball_all s hs.1.le)
      have hexp_s : Real.exp (lam * s) ≤ Real.exp (lam * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hlam.le)
      rw [Real.norm_of_nonneg (by positivity)]
      have hsum_R : 2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖) ≤ 4 * R_μ ^ 2 := by
        nlinarith
      exact mul_le_mul hexp_s hsum_R (by positivity) (Real.exp_pos _).le
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s _
      have hten_sq := (summable_norm_sq (ψ s)).tendsto_cofinite_zero
      have hten : Filter.Tendsto (fun k : ℤ ↦ ‖ψ s k‖) Filter.cofinite (nhds 0) := by
        rw [Metric.tendsto_nhds] at hten_sq ⊢
        intro ε hε
        filter_upwards [hten_sq (ε ^ 2) (sq_pos_of_pos hε)] with k hk
        rw [Real.dist_eq, sub_zero] at hk ⊢
        rw [abs_of_nonneg (sq_nonneg _)] at hk
        rw [abs_of_nonneg (norm_nonneg _)]
        nlinarith [norm_nonneg (ψ s k)]
      have hp_cof : Filter.Tendsto (fun N : ℕ ↦ (N : ℤ) + 1) Filter.atTop Filter.cofinite := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro U hU
        rw [Filter.mem_cofinite] at hU
        obtain ⟨M, hM⟩ := hU.bddAbove
        filter_upwards [Filter.eventually_gt_atTop M.natAbs] with N hN
        by_contra hnot
        have hle := hM hnot
        omega
      have hm_cof : Filter.Tendsto (fun N : ℕ ↦ -(N : ℤ) - 1) Filter.atTop Filter.cofinite := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro U hU
        rw [Filter.mem_cofinite] at hU
        obtain ⟨m, hm⟩ := hU.bddBelow
        filter_upwards [Filter.eventually_gt_atTop m.natAbs] with N hN
        by_contra hnot
        have hge := hm hnot
        omega
      have hlim := ((hten.comp hp_cof).add (hten.comp hm_cof)).const_mul
        (Real.exp (lam * s) * (2 * R_μ))
      simpa [mul_assoc] using hlim
  have hlim_lhs :
      Filter.Tendsto (fun N : ℕ ↦ Real.exp (lam * t) * S N t - S N 0) Filter.atTop
        (nhds (Real.exp (lam * t) * tailWeight K (ψ t) - tailWeight K (ψ 0))) :=
    ((hS_tendsto t).const_mul (Real.exp (lam * t))).sub (hS_tendsto 0)
  have hlim_rhs :
      Filter.Tendsto
        (fun N : ℕ ↦ C_K * ((Real.exp (lam * t) - 1) / lam) +
          ∫ s in (0 : ℝ)..t,
            Real.exp (lam * s) * (2 * R_μ * (‖ψ s ((N : ℤ) + 1)‖ + ‖ψ s (-(N : ℤ) - 1)‖)))
        Filter.atTop (nhds (C_K * ((Real.exp (lam * t) - 1) / lam))) := by
    simpa using tendsto_const_nhds.add hbnd_int_tendsto
  have hlim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hS_bound)
  have hmul_inv := mul_le_mul_of_nonneg_left hlim (inv_nonneg.mpr (Real.exp_pos (lam * t)).le)
  have hexp_inv : (Real.exp (lam * t))⁻¹ = Real.exp (-lam * t) := by
    rw [← Real.exp_neg]
    ring_nf
  have hW0_le : tailWeight K (ψ 0) ≤ R_μ ^ 2 := by
    calc
      tailWeight K (ψ 0) ≤ ‖ψ 0‖ ^ 2 := tailWeight_le_norm_sq K (ψ 0)
      _ ≤ R_μ ^ 2 := by nlinarith [norm_nonneg (ψ 0)]
  have hC_nonneg : 0 ≤ C_K := by
    dsimp [C_K]
    have hsum_g0 : 0 ≤ ∑' n : ℤ, tailCutoff K n * ‖g n‖ ^ 2 :=
      tsum_nonneg fun n ↦ mul_nonneg (tailCutoff_nonneg K n) (sq_nonneg _)
    positivity
  have h1m_le1 : 1 - Real.exp (-lam * t) ≤ 1 := by
    have : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
    linarith
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-lam * t) := by
    have : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hgron :
      tailWeight K (ψ t) ≤
        tailWeight K (ψ 0) * Real.exp (-lam * t) + (C_K / lam) * (1 - Real.exp (-lam * t)) := by
    have hlhs_rew :
        (Real.exp (lam * t))⁻¹ * (Real.exp (lam * t) * tailWeight K (ψ t) - tailWeight K (ψ 0)) =
          tailWeight K (ψ t) - tailWeight K (ψ 0) * Real.exp (-lam * t) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (lam * t)).ne', one_mul, hexp_inv,
        mul_comm (Real.exp (-lam * t))]
    have hrhs_rew :
        (Real.exp (lam * t))⁻¹ * (C_K * ((Real.exp (lam * t) - 1) / lam)) =
          (C_K / lam) * (1 - Real.exp (-lam * t)) := by
      calc
        (Real.exp (lam * t))⁻¹ * (C_K * ((Real.exp (lam * t) - 1) / lam))
          = (C_K / lam) *
              ((Real.exp (lam * t))⁻¹ * Real.exp (lam * t) - (Real.exp (lam * t))⁻¹) := by
            ring
        _ = (C_K / lam) * (1 - Real.exp (-lam * t)) := by
            rw [inv_mul_cancel₀ (Real.exp_pos (lam * t)).ne', hexp_inv]
    linarith
  have hexp_nonneg : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
  calc
    tailWeight K (ψ t)
      ≤ tailWeight K (ψ 0) * Real.exp (-lam * t) + (C_K / lam) * (1 - Real.exp (-lam * t)) := hgron
    _ ≤ R_μ ^ 2 * Real.exp (-lam * t) + (C_K / lam) * 1 := by gcongr
    _ = R_μ ^ 2 * Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t) +
          ((2 / (K : ℝ)) * R_μ ^ 2 + (1 / δ) * ∑' n : ℤ, tailCutoff K n * ‖g n‖ ^ 2) /
            (δ - 4 * μ * R_μ ^ 2) := by
        dsimp [lam, C_K]
        ring

/-- **Lemma 4.3 (`\label{Lemma:asymtailmu}`)**: Uniform asymptotic `ℓ²` tail bound for dfAL
trajectories starting in `Metric.closedBall 0 R_μ`. -/
theorem asymTail_dfALSemigroup {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR_pos : 0 < R_μ) (hR : 4 * μ * R_μ ^ 2 < δ)
    {g : LatticeL2} (hg : alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ M : ℕ, ∀ ⦃ψ₀ : LatticeL2⦄, ψ₀ ∈ Metric.closedBall 0 R_μ →
      ∀ ⦃t : ℝ⦄, T ≤ t → ∀ ⦃K : ℕ⦄, M ≤ K →
        ‖dfALSemigroup μ δ g t ψ₀‖ ^ 2 -
          ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖dfALSemigroup μ δ g t ψ₀ n‖ ^ 2 ≤ ξ := by
  let lam : ℝ := δ - 4 * μ * R_μ ^ 2
  have hlam : 0 < lam := sub_pos.mpr hR
  have h_tendsto_exp : Filter.Tendsto (fun t : ℝ ↦ R_μ ^ 2 * Real.exp (-lam * t))
      Filter.atTop (nhds 0) :=
    Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hlam (R_μ ^ 2)
  rcases Filter.eventually_atTop.mp
      ((tendsto_order.mp h_tendsto_exp).2 (ξ / 3) (by positivity)) with ⟨T₀, hT₀⟩
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((2 * R_μ ^ 2) / (lam * (ξ / 3)))
  have h_Icc_top : Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    obtain ⟨M, hM⟩ := F.bddAbove
    obtain ⟨m, hm⟩ := F.bddBelow
    refine ⟨max M.natAbs m.natAbs, fun N hN x hx ↦ ?_⟩
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have := hm hx
      omega
    · have := hM hx
      omega
  have hg_box := ((summable_norm_sq g).hasSum.comp h_Icc_top)
  rw [← norm_sq_eq_tsum] at hg_box
  rcases Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp hg_box ((ξ / 3) * δ * lam) (by positivity)) with ⟨K₂, hK₂⟩
  let K₀ : ℕ := max (max K₁ K₂) 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₀_ge1 : K₁ ≤ K₀ := (le_max_left K₁ K₂).trans (le_max_left _ _)
  have hK₀_ge2 : K₂ ≤ K₀ := (le_max_right K₁ K₂).trans (le_max_left _ _)
  refine ⟨max T₀ 0, le_max_right T₀ 0, 2 * K₀, fun ψ₀ hψ₀ t ht K hK ↦ ?_⟩
  have ht_T₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hterm1 : R_μ ^ 2 * Real.exp (-lam * t) ≤ ξ / 3 := (hT₀ t ht_T₀).le
  have hterm2 : ((2 / (K₀ : ℝ)) * R_μ ^ 2) / lam ≤ ξ / 3 := by
    have hK₀_real : (2 * R_μ ^ 2) / (lam * (ξ / 3)) < (K₀ : ℝ) :=
      hK₁.trans_le (Nat.cast_le.mpr hK₀_ge1)
    have hK₀_real_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_pos
    have h1 : 2 * R_μ ^ 2 ≤ (K₀ : ℝ) * (lam * (ξ / 3)) :=
      ((div_lt_iff₀ (by positivity)).mp hK₀_real).le
    rw [div_le_iff₀ hlam, div_mul_eq_mul_div, div_le_iff₀ hK₀_real_pos]
    linarith [show (ξ / 3) * lam * (K₀ : ℝ) = (K₀ : ℝ) * (lam * (ξ / 3)) by ring]
  have hterm3 :
      ((1 / δ) * ∑' n : ℤ, tailCutoff K₀ n * ‖g n‖ ^ 2) / lam ≤ ξ / 3 := by
    let F₂ := Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)
    have hg_tail_le :
        (∑' n : ℤ, tailCutoff K₀ n * ‖g n‖ ^ 2) ≤ (ξ / 3) * δ * lam := by
      have hbox_K₂ : ‖g‖ ^ 2 - ∑ n ∈ F₂, ‖g n‖ ^ 2 ≤ (ξ / 3) * δ * lam := by
        have hd := hK₂ K₂ le_rfl
        rw [Real.dist_eq, abs_sub_comm] at hd
        exact ((le_abs_self _).trans hd.le)
      have hsum_F₂ :
          (∑ n ∈ F₂, ‖g n‖ ^ 2) = ∑' n : ℤ, (if n ∈ F₂ then ‖g n‖ ^ 2 else 0) := by
        rw [tsum_eq_sum (s := F₂)]
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp [hn]
        · intro n hn
          simp [hn]
      have hsum_ind : Summable (fun n : ℤ ↦ if n ∈ F₂ then ‖g n‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := F₂) fun n hn ↦ by simp [hn]
      have hle_diff :
          (∑' n : ℤ, tailCutoff K₀ n * ‖g n‖ ^ 2) ≤
            ∑' n : ℤ, (‖g n‖ ^ 2 - if n ∈ F₂ then ‖g n‖ ^ 2 else 0) := by
        refine (summable_tailWeight K₀ g).tsum_le_tsum (fun n ↦ ?_)
          ((summable_norm_sq g).sub hsum_ind)
        by_cases hn : n ∈ F₂
        · have hnat : n.natAbs ≤ K₀ := by
            simp only [F₂, Finset.mem_Icc] at hn
            omega
          simp [hn, tailCutoff_eq_zero_of_natAbs_le hnat]
        · simp only [hn, ↓reduceIte, sub_zero]
          calc
            tailCutoff K₀ n * ‖g n‖ ^ 2 ≤ 1 * ‖g n‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (tailCutoff_le_one K₀ n) (sq_nonneg _)
            _ = ‖g n‖ ^ 2 := one_mul _
      rw [norm_sq_eq_tsum, hsum_F₂, ← (summable_norm_sq g).tsum_sub hsum_ind] at hbox_K₂
      exact hle_diff.trans hbox_K₂
    rw [div_le_iff₀ hlam, one_div_mul_eq_div, div_le_iff₀ hδ]
    linarith [show (ξ / 3) * lam * δ = (ξ / 3) * δ * lam by ring]
  have hW_bound := tailWeight_dfALSemigroup_le hμ hδ hR_pos hR hg hψ₀ ht0 hK₀_pos
  have hbox_mono :
      ∑ n ∈ Finset.Icc (-((2 * K₀ : ℕ) : ℤ)) ((2 * K₀ : ℕ) : ℤ),
          ‖dfALSemigroup μ δ g t ψ₀ n‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖dfALSemigroup μ δ g t ψ₀ n‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  have htail_K₀ := tail_sum_le_tailWeight hK₀_pos (dfALSemigroup μ δ g t ψ₀)
  have hdiv_add :
      ((2 / (K₀ : ℝ)) * R_μ ^ 2 + (1 / δ) * ∑' n : ℤ, tailCutoff K₀ n * ‖g n‖ ^ 2) / lam =
        ((2 / (K₀ : ℝ)) * R_μ ^ 2) / lam +
          ((1 / δ) * ∑' n : ℤ, tailCutoff K₀ n * ‖g n‖ ^ 2) / lam :=
    add_div _ _ _
  linarith

/-- Restriction of `{S_μ(t)}_{t ≥ 0}` to the forward-invariant closed ball
`Metric.closedBall 0 R_μ` (`main.tex` Section 4). -/
noncomputable def restrictedALSemigroup (μ δ R_μ : ℝ) (g : LatticeL2)
    (h_inv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Set.MapsTo (dfALSemigroup μ δ g t) (Metric.closedBall 0 R_μ) (Metric.closedBall 0 R_μ)) :
    ℝ → Metric.closedBall (0 : LatticeL2) R_μ → Metric.closedBall (0 : LatticeL2) R_μ :=
  Dynamics.Semigroup.restrictSemigroup (dfALSemigroup μ δ g) (Metric.closedBall 0 R_μ) h_inv

private lemma isAsymptoticallyCompact_of_seq_compact {E : Type*} [MetricSpace E]
    {S : ℝ → E → E}
    (h_seq : ∀ (t : ℕ → ℝ), Filter.Tendsto t Filter.atTop Filter.atTop →
      ∀ (x : ℕ → E), ∃ a : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun n ↦ S (t (φ n)) (x (φ n))) Filter.atTop (nhds a)) :
    Dynamics.Semigroup.IsAsymptoticallyCompact S := by
  rw [Dynamics.Semigroup.isAsymptoticallyCompact_iff]
  refine ⟨omegaLimit Filter.atTop S Set.univ,
    Dynamics.Semigroup.isCompact_omegaLimit_of_seq_compact
      (fun t ht x _ ↦ h_seq t ht x),
    fun D _ ↦ (Dynamics.Semigroup.uniformlyAttracts_omegaLimit_of_seq_compact
      (fun t ht x _ ↦ h_seq t ht x)).mono_right (Set.subset_univ D)⟩

/-- **Proposition 4.1 (`\label{Proposition:asymcompmu}`)**: The restricted semigroup
`restrictedALSemigroup μ δ R_μ g h_inv` on `Metric.closedBall 0 R_μ` is asymptotically compact. -/
theorem isAsymptoticallyCompact_restrictedALSemigroup {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR_pos : 0 < R_μ) (hR : 4 * μ * R_μ ^ 2 < δ)
    {g : LatticeL2} (hg : alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2)
    (h_inv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Set.MapsTo (dfALSemigroup μ δ g t) (Metric.closedBall 0 R_μ) (Metric.closedBall 0 R_μ)) :
    Dynamics.Semigroup.IsAsymptoticallyCompact (restrictedALSemigroup μ δ R_μ g h_inv) := by
  refine isAsymptoticallyCompact_of_seq_compact fun t ht z ↦ ?_
  let y : ℕ → LatticeL2 := fun k ↦ (restrictedALSemigroup μ δ R_μ g h_inv (t k) (z k)).1
  have hy_mem : ∀ k : ℕ, y k ∈ Metric.closedBall 0 R_μ := fun k ↦
    (restrictedALSemigroup μ δ R_μ g h_inv (t k) (z k)).2
  have hbdd : ∀ k : ℕ, ‖y k‖ ≤ R_μ := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy_mem k
  have htail : ∀ ε > 0, ∃ K : ℕ, ∃ N₀ : ℕ, ∀ k ≥ N₀,
      ‖y k‖ ^ 2 - ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖y k n‖ ^ 2 ≤ ε := by
    intro ε hε
    obtain ⟨T, _, M, hM⟩ := asymTail_dfALSemigroup hμ hδ hR_pos hR hg hε
    rcases Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop (max T 0))) with
      ⟨N₀, hN₀⟩
    refine ⟨M, N₀, fun k hk ↦ ?_⟩
    have htk_ge : max T 0 ≤ t k := hN₀ k hk
    have htk0 : 0 ≤ t k := (le_max_right T 0).trans htk_ge
    have hyk_eq : y k = dfALSemigroup μ δ g (t k) (z k).1 := by
      dsimp [y, restrictedALSemigroup]
      exact Dynamics.Semigroup.coe_restrictSemigroup_of_nonneg
        (dfALSemigroup μ δ g) (Metric.closedBall 0 R_μ) h_inv htk0 (z k)
    rw [hyk_eq]
    exact hM (z k).2 ((le_max_left T 0).trans htk_ge) le_rfl
  have hcomp_cl : IsCompact (closure (Set.range y)) :=
    isCompact_closure_of_uniform_tail hbdd htail
  rcases hcomp_cl.isSeqCompact (fun k ↦ subset_closure ⟨k, rfl⟩) with
    ⟨a, _, φ, hφ_mono, hφ_lim⟩
  have ha_mem : a ∈ Metric.closedBall 0 R_μ :=
    Metric.isClosed_closedBall.mem_of_tendsto hφ_lim
      (Filter.Eventually.of_forall fun k ↦ hy_mem (φ k))
  refine ⟨⟨a, ha_mem⟩, φ, hφ_mono, ?_⟩
  rw [tendsto_subtype_rng]
  exact hφ_lim

private lemma isAsymptoticallySmooth_eventualInvariantCore_dfAL {μ δ R_μ : ℝ}
    (hμ : 0 ≤ μ) (hδ : 0 < δ) (hR_pos : 0 < R_μ) (hR : 4 * μ * R_μ ^ 2 < δ)
    {g : LatticeL2} (hg : alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2) :
    let h_inv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
        Set.MapsTo (dfALSemigroup μ δ g t) (Metric.closedBall 0 R_μ) (Metric.closedBall 0 R_μ) :=
      fun _ ht ↦ mapsTo_dfALSemigroup_closedBall hμ hδ hR_pos hR hg ht
    let hS_on :=
      (isContinuousSemigroup_dfALSemigroup hμ hδ g).isSemiflowOn (Metric.closedBall 0 R_μ)
    Dynamics.Semigroup.IsAsymptoticallySmooth
      (Dynamics.Semigroup.restrictSemigroup (dfALSemigroup μ δ g)
        (Dynamics.Semigroup.eventualInvariantCore (dfALSemigroup μ δ g)
          (Metric.closedBall 0 R_μ) 0)
        (Dynamics.Semigroup.isForwardInvariant_eventualInvariantCore_of_isSemiflowOn
          hS_on Metric.isClosed_closedBall le_rfl h_inv)) := by
  intro h_inv hS_on
  let C := Dynamics.Semigroup.eventualInvariantCore (dfALSemigroup μ δ g)
    (Metric.closedBall 0 R_μ) 0
  have hC_sub : C ⊆ Metric.closedBall 0 R_μ :=
    Dynamics.Semigroup.eventualInvariantCore_subset Metric.isClosed_closedBall h_inv
  have hC_closed : IsClosed C :=
    Dynamics.Semigroup.isClosed_eventualInvariantCore (dfALSemigroup μ δ g)
      (Metric.closedBall 0 R_μ) 0
  have hC_inv : IsForwardInvariant (dfALSemigroup μ δ g) C :=
    Dynamics.Semigroup.isForwardInvariant_eventualInvariantCore_of_isSemiflowOn
      hS_on Metric.isClosed_closedBall le_rfl h_inv
  have h_ac_res := isAsymptoticallyCompact_restrictedALSemigroup hμ hδ hR_pos hR hg h_inv
  apply Dynamics.Semigroup.isAsymptoticallySmooth_of_isAsymptoticallyCompact
  refine isAsymptoticallyCompact_of_seq_compact fun t ht z ↦ ?_
  let zX : ℕ → Metric.closedBall (0 : LatticeL2) R_μ := fun k ↦ ⟨(z k).1, hC_sub (z k).2⟩
  rcases Dynamics.Semigroup.isAsymptoticallyCompact_iff.mp h_ac_res with ⟨KX, hKX_comp, hKX_attr⟩
  have hbnd_univ :
      Bornology.IsBounded (Set.univ : Set (Metric.closedBall (0 : LatticeL2) R_μ)) :=
    Metric.isBounded_iff.mpr ⟨2 * R_μ, fun x _ y _ ↦ by
      have hx : ‖x.1‖ ≤ R_μ := by
        have hxm := Metric.mem_closedBall.mp x.2
        rwa [dist_zero_right] at hxm
      have hy : ‖y.1‖ ≤ R_μ := by
        have hym := Metric.mem_closedBall.mp y.2
        rwa [dist_zero_right] at hym
      calc
        dist x y = ‖x.1 - y.1‖ := dist_eq_norm x.1 y.1
        _ ≤ ‖x.1‖ + ‖y.1‖ := norm_sub_le _ _
        _ ≤ 2 * R_μ := by linarith⟩
  rcases Dynamics.Semigroup.exists_subseq_tendsto_omegaLimit_of_uniformlyAttracts
      (S := restrictedALSemigroup μ δ R_μ g h_inv) (B := Set.univ) (K := KX)
      hbnd_univ (Dynamics.Semigroup.isForwardInvariant_univ _) hKX_comp
      (hKX_attr Set.univ hbnd_univ) ht (fun _ ↦ Set.mem_univ _) with
    ⟨aX, _, φ, hφ_mono, hφ_lim⟩
  have hφ_lim_amb :
      Filter.Tendsto (fun k ↦ (restrictedALSemigroup μ δ R_μ g h_inv (t (φ k)) (zX (φ k))).1)
        Filter.atTop (nhds aX.1) :=
    tendsto_subtype_rng.mp hφ_lim
  have hev_eq :
      (fun k ↦ (Dynamics.Semigroup.restrictSemigroup (dfALSemigroup μ δ g) C hC_inv
        (t (φ k)) (z (φ k))).1) =ᶠ[Filter.atTop]
      (fun k ↦ (restrictedALSemigroup μ δ R_μ g h_inv (t (φ k)) (zX (φ k))).1) := by
    filter_upwards [(ht.comp hφ_mono.tendsto_atTop).eventually (Filter.eventually_ge_atTop 0)] with
      k htk
    have h1 : (Dynamics.Semigroup.restrictSemigroup (dfALSemigroup μ δ g) C hC_inv
        (t (φ k)) (z (φ k))).1 = dfALSemigroup μ δ g (t (φ k)) (z (φ k)).1 :=
      Dynamics.Semigroup.coe_restrictSemigroup_of_nonneg (dfALSemigroup μ δ g) C hC_inv htk
        (z (φ k))
    have h2 : (restrictedALSemigroup μ δ R_μ g h_inv (t (φ k)) (zX (φ k))).1 =
        dfALSemigroup μ δ g (t (φ k)) (zX (φ k)).1 :=
      Dynamics.Semigroup.coe_restrictSemigroup_of_nonneg (dfALSemigroup μ δ g)
        (Metric.closedBall 0 R_μ) h_inv htk (zX (φ k))
    rw [h1, h2]
  have haC : aX.1 ∈ C := by
    refine hC_closed.mem_of_tendsto (hφ_lim_amb.congr' hev_eq.symm) ?_
    exact Filter.Eventually.of_forall fun k ↦
      (Dynamics.Semigroup.restrictSemigroup (dfALSemigroup μ δ g) C hC_inv (t (φ k)) (z (φ k))).2
  refine ⟨⟨aX.1, haC⟩, φ, hφ_mono, ?_⟩
  rw [tendsto_subtype_rng]
  exact hφ_lim_amb.congr' hev_eq.symm

/-- Canonical restricted global attractor `𝒜_μ = ω(Metric.closedBall 0 R_μ)` for the dfAL
semigroup `{S_μ(t)}_{t ≥ 0}` (`main.tex` Theorem 4.1, `\label{Theorem:attractor AL}`). -/
@[expose] noncomputable def restrictedALAttractor (μ δ R_μ : ℝ) (g : LatticeL2) : Set LatticeL2 :=
  omegaLimit Filter.atTop (dfALSemigroup μ δ g) (Metric.closedBall 0 R_μ)

theorem restrictedALAttractor_def (μ δ R_μ : ℝ) (g : LatticeL2) :
    restrictedALAttractor μ δ R_μ g =
      omegaLimit Filter.atTop (dfALSemigroup μ δ g) (Metric.closedBall 0 R_μ) :=
  rfl

/-- **Theorem 4.1 (`\label{Theorem:attractor AL}`)**: Under `0 ≤ μ`, `0 < δ`, `0 < R_μ`,
`4 * μ * R_μ ^ 2 < δ`, and `alAsymRadiusSq μ δ R_μ g < r ^ 2` with `0 < r ≤ R_μ`, the restricted
attractor `restrictedALAttractor μ δ R_μ g` is the unique compact global attractor of
`dfALSemigroup μ δ g` relative to `Metric.closedBall 0 R_μ`, and satisfies
`restrictedALAttractor μ δ R_μ g ⊆ Metric.closedBall 0 r`. -/
theorem existsUnique_restrictedALAttractor {μ δ R_μ r : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR_pos : 0 < R_μ) (hR : 4 * μ * R_μ ^ 2 < δ) (hr_pos : 0 < r)
    {g : LatticeL2} (hgr : alAsymRadiusSq μ δ R_μ g < r ^ 2) (hrR : r ≤ R_μ) :
    Dynamics.Semigroup.IsCompactGlobalAttractorOn (dfALSemigroup μ δ g)
        (Metric.closedBall 0 R_μ) (restrictedALAttractor μ δ R_μ g) ∧
      restrictedALAttractor μ δ R_μ g ⊆ Metric.closedBall 0 r ∧
      ∀ A' : Set LatticeL2,
        Dynamics.Semigroup.IsCompactGlobalAttractorOn (dfALSemigroup μ δ g)
          (Metric.closedBall 0 R_μ) A' →
        A' = restrictedALAttractor μ δ R_μ g := by
  have hrR_sq : r ^ 2 ≤ R_μ ^ 2 := by nlinarith
  have hgR : alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2 := (le_of_lt hgr).trans hrR_sq
  have hS_on := (isContinuousSemigroup_dfALSemigroup hμ hδ g).isSemiflowOn
    (Metric.closedBall (0 : LatticeL2) R_μ)
  have h_inv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Set.MapsTo (dfALSemigroup μ δ g t) (Metric.closedBall 0 R_μ) (Metric.closedBall 0 R_μ) :=
    fun _ ht ↦ mapsTo_dfALSemigroup_closedBall hμ hδ hR_pos hR hgR ht
  have hA :
      Dynamics.Semigroup.IsCompactGlobalAttractorOn (dfALSemigroup μ δ g)
        (Metric.closedBall 0 R_μ) (restrictedALAttractor μ δ R_μ g) :=
    Dynamics.Semigroup.isCompactGlobalAttractorOn_omegaLimit_of_eventualInvariantCore
      hS_on Metric.isBounded_closedBall Metric.isClosed_closedBall le_rfl h_inv
      (isAsymptoticallySmooth_eventualInvariantCore_dfAL hμ hδ hR_pos hR hgR)
  have hA_sub_r : restrictedALAttractor μ δ R_μ g ⊆ Metric.closedBall 0 r := by
    let T₀ : ℝ := max 0 ((1 / (δ - 4 * μ * R_μ ^ 2)) *
      Real.log ((R_μ ^ 2 - alAsymRadiusSq μ δ R_μ g) /
        (r ^ 2 - alAsymRadiusSq μ δ R_μ g)))
    have hT₀ : 0 ≤ T₀ := le_max_left 0 _
    have hinv_T₀ := hA.isStrictlyInvariant hT₀
    rw [← hinv_T₀]
    exact (Set.image_mono hA.subset).trans
      (absorbing_closedBall_dfALSemigroup hμ hδ hR_pos hR hr_pos hgr hrR Set.Subset.rfl le_rfl)
  exact ⟨hA, hA_sub_r, fun A' hA' ↦ hA'.eq_of_isCompactGlobalAttractorOn hA⟩

/-- Connectedness of the restricted global attractor `restrictedALAttractor μ δ R_μ g` on
`Metric.closedBall 0 R_μ`. -/
theorem isConnected_restrictedALAttractor {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR_pos : 0 < R_μ) (hR : 4 * μ * R_μ ^ 2 < δ)
    {g : LatticeL2} (hg : alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2) :
    IsConnected (restrictedALAttractor μ δ R_μ g) := by
  have hS_on := (isContinuousSemigroup_dfALSemigroup hμ hδ g).isSemiflowOn
    (Metric.closedBall (0 : LatticeL2) R_μ)
  have h_inv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Set.MapsTo (dfALSemigroup μ δ g t) (Metric.closedBall 0 R_μ) (Metric.closedBall 0 R_μ) :=
    fun _ ht ↦ mapsTo_dfALSemigroup_closedBall hμ hδ hR_pos hR hg ht
  have hball_conn : IsConnected (Metric.closedBall (0 : LatticeL2) R_μ) :=
    ⟨⟨0, Metric.mem_closedBall_self hR_pos.le⟩,
      (convex_closedBall (0 : LatticeL2) R_μ).isPreconnected⟩
  exact Dynamics.Semigroup.isConnected_omegaLimit_of_eventualInvariantCore
    hS_on hball_conn Metric.isBounded_closedBall Metric.isClosed_closedBall le_rfl h_inv
    (isAsymptoticallySmooth_eventualInvariantCore_dfAL hμ hδ hR_pos hR hg)

end

end Papers.arxiv_2103_03533
