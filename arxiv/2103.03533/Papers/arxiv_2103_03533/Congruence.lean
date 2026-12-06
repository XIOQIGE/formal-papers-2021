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

public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2103_03533.ALAttractor
public import Papers.arxiv_2103_03533.DNLSAttractor

import PaperLib.Dynamics.Semigroup.EventualSemiflow
import PaperLib.Dynamics.Semigroup.GlobalAttractor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval

/-!
# Section 4 Counterexamples and Case-2 Disproof of Theorem 6.1 (Attractor Congruence)

Formal counterexamples establishing:
1. Case-1 refutation of unrepaired Lemma 4.1 (`\label{eq:conditionglobal}`,
   `\label{eq:uniformbound}`):
   the quadratic `-2δ‖ψ‖² + ‖ψ‖⁴ + 3 ∑ |g_n|^{4/3}` is strictly positive whenever
   `δ² < 3 ∑ |g_n|^{4/3}`, and `‖ψ(t)‖ ≤ ‖ψ(0)‖` fails even inside `0 < ‖ψ₀‖² < δ/(4μ)`.
2. Case-1 refutation of unguarded Lemma 4.2 (`\label{Lemma:absorbingmu}`): without the
   asymptotic-radius bound `alAsymRadiusSq μ δ R_μ g < r ^ 2` (`r ≤ R_μ`), trajectories starting
   inside `0 < ‖ψ₀‖² ≤ R_μ² < δ/(4μ)` need not eventually stay inside `closedBall 0 r` for any
   `r ≤ R_μ`.
3. Contraction and equilibrium characterization of the dfDNLS global attractor `dnlsAttractor γ δ g`
   when `3 * |γ| * r ^ 2 < δ`.
4. **Case-2 disproof of Theorem 6.1 (`\label{Theorem:congruence}`)**: explicit non-vacuous
   parameters
   (`μ = 1, γ = 1, δ = 10, R_μ = 1, r = 3/4, r̃ = 1`, forcing `witnessG`, and equilibrium
   `witnessZ ∈ restrictedALAttractor 1 10 1 witnessG \ dnlsAttractor 1 10 witnessG`) satisfying
   every standing, Section 4, Section 5, and Theorem 6.1 (I)–(III) hypothesis while
   `0 < Metric.hausdorffSemidist A_μ A_γ`, `0 < Metric.hausdorffDist A_μ A_γ`, and `A_μ ≠ A_γ`.

## Main declarations

- `Papers.«arxiv-2103.03533».singleSite`: single-site sequence in `ℓ²(ℤ; ℂ)`.
- `Papers.«arxiv-2103.03533».al_forcing_quadratic_pos`,
  `Papers.«arxiv-2103.03533».not_al_norm_bound_of_forcing_condition`,
  `Papers.«arxiv-2103.03533».not_forall_al_norm_bound_of_forcing_condition`: Case-1 counterexamples
  to unrepaired Lemma 4.1.
- `Papers.«arxiv-2103.03533».not_absorbing_le_radius_of_al_forcing_condition`: Case-1
  counterexample to unguarded Lemma 4.2.
- `Papers.«arxiv-2103.03533».norm_sub_sq_dfDNLSSemigroup_le_of_closedBall`,
  `Papers.«arxiv-2103.03533».dnlsAttractor_subsingleton_of_lt`,
  `Papers.«arxiv-2103.03533».dnlsField_eq_zero_of_mem_dnlsAttractor`: small-radius dfDNLS
  contraction and equilibrium collapse.
- `Papers.«arxiv-2103.03533».witnessZ`, `Papers.«arxiv-2103.03533».witnessG`,
  `Papers.«arxiv-2103.03533».nonvacuous_congruence_hypotheses`,
  `Papers.«arxiv-2103.03533».not_congruence_attractors`: Case-2 disproof and non-vacuity witness
  for Theorem 6.1 (`\label{Theorem:congruence}`).

## Source correspondence

- `main.tex` (`arXiv:2103.03533`), Section 4
  (`\label{eq:conditionglobal}`, `\label{eq:uniformbound}`, `\label{Lemma:absorbingmu}`) and
  Section 6 (`\label{Theorem:congruence}`, lines 930–996).

## Formalization notes

- Refutes Lemma 4.1 (unrepaired), Lemma 4.2 (unguarded), and Theorem 6.1
  (`\label{Theorem:congruence}`).
  See `README.md#formalization-notes` and `Papers/arxiv-2103.03533/README.md`.
-/

namespace Papers.arxiv_2103_03533

open scoped ENNReal NNReal

public section

/-! ### Single-Site Helpers and Derivative Sign Lemma -/

/-- Sequence in `LatticeL2` supported at a single site `k : ℤ` with value `c : ℂ`. -/
@[expose] noncomputable def singleSite (k : ℤ) (c : ℂ) : LatticeL2 :=
  ofSummable (fun n : ℤ ↦ if n = k then c else 0)
    (summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn
      simp [hn])

@[simp]
theorem singleSite_apply (k : ℤ) (c : ℂ) (n : ℤ) :
    singleSite k c n = if n = k then c else 0 :=
  rfl

theorem norm_sq_singleSite (k : ℤ) (c : ℂ) : ‖singleSite k c‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [norm_sq_eq_tsum, tsum_eq_single k]
  · simp
  · intro n hn
    simp [hn]

theorem norm_singleSite (k : ℤ) (c : ℂ) : ‖singleSite k c‖ = ‖c‖ := by
  have hsq : ‖singleSite k c‖ ^ 2 = ‖c‖ ^ 2 := norm_sq_singleSite k c
  nlinarith [norm_nonneg (singleSite k c), norm_nonneg c]

private lemma hasDerivWithinAt_norm_sq_of_hasDerivWithinAt {φ φ' : ℝ → LatticeL2}
    {s : Set ℝ} {t : ℝ} (hφ : HasDerivWithinAt φ (φ' t) s t) :
    HasDerivWithinAt (fun u ↦ ‖φ u‖ ^ 2) (2 * RCLike.re (inner ℂ (φ' t) (φ t))) s t := by
  have hinner : HasDerivWithinAt (fun u ↦ inner ℂ (φ u) (φ u))
      (inner ℂ (φ t) (φ' t) + inner ℂ (φ' t) (φ t)) s t :=
    hφ.inner ℂ hφ
  have hre : HasDerivWithinAt (fun u ↦ RCLike.re (inner ℂ (φ u) (φ u)))
      (RCLike.re (inner ℂ (φ t) (φ' t) + inner ℂ (φ' t) (φ t))) s t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hinner
  have heq_fn : (fun u ↦ ‖φ u‖ ^ 2) = fun u ↦ RCLike.re (inner ℂ (φ u) (φ u)) := by
    ext u
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    norm_cast
  have heq_d : RCLike.re (inner ℂ (φ t) (φ' t) + inner ℂ (φ' t) (φ t)) =
      2 * RCLike.re (inner ℂ (φ' t) (φ t)) := by
    have hc : RCLike.re (inner ℂ (φ t) (φ' t)) = RCLike.re (inner ℂ (φ' t) (φ t)) := by
      rw [← inner_conj_symm]
      simp only [RCLike.re_to_complex, Complex.conj_re]
    rw [map_add, hc]
    ring
  rw [heq_fn, ← heq_d]
  exact hre

private lemma exists_gt_of_hasDerivWithinAt_Ici_pos {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivWithinAt f d (Set.Ici 0) 0) (hd : 0 < d) :
    ∃ t > 0, f 0 < f t := by
  have hten : Filter.Tendsto (slope f 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hf
    have heq : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi,
        lt_iff_le_and_ne, ne_comm]
    rwa [heq] at h1
  have hev := hten.eventually (Ioi_mem_nhds hd)
  have hmem : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := self_mem_nhdsWithin
  obtain ⟨t, ht_slope, ht_pos⟩ :=
    ((nhdsWithin_Ioi_neBot le_rfl).nonempty_of_mem (hev.and hmem))
  have ht0 : 0 < t := ht_pos
  have hsl : 0 < (t - 0)⁻¹ * (f t - f 0) := by
    simpa [slope, vsub_eq_sub, smul_eq_mul] using ht_slope
  have hdiff_pos : 0 < f t - f 0 := by
    nlinarith [inv_pos.mpr ht0, show (t - 0)⁻¹ * (f t - f 0) = t⁻¹ * (f t - f 0) by simp]
  exact ⟨t, ht0, sub_pos.mp hdiff_pos⟩

/-! ### Case-1 Counterexamples to Unrepaired Lemma 4.1 and Unguarded Lemma 4.2 -/

/-- Whenever `δ² < 3 ∑ |g_n|^{4/3}` (`\label{eq:conditionglobal}`), the quadratic
`-2 δ x + x² + 3 ∑ |g_n|^{4/3}` appearing in `main.tex` equation (30) is strictly positive for all
`x : ℝ`, refuting the proof step claiming it is nonpositive for all `x ∈ ℝ₊`. -/
theorem al_forcing_quadratic_pos {δ : ℝ} {g : LatticeL2}
    (hcond : δ ^ 2 < 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3)) (x : ℝ) :
    0 < -2 * δ * x + x ^ 2 + 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) := by
  have hid :
      -2 * δ * x + x ^ 2 + 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) =
        (x - δ) ^ 2 + (3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) - δ ^ 2) := by
    ring
  rw [hid]
  linarith [sq_nonneg (x - δ)]

/-- **Concrete counterexample to unrepaired Lemma 4.1 (`\label{eq:uniformbound}`)**: even with
`μ = 1 > 0`, `δ = 1 > 0`, `g ≠ 0` satisfying `δ² < 3 ∑ |g_n|^{4/3}`, and `0 < ‖ψ₀‖² < δ / (4μ)`,
there exists `t > 0` with `‖ψ₀‖ < ‖dfALSemigroup μ δ g t ψ₀‖`. -/
theorem not_al_norm_bound_of_forcing_condition :
    let μ : ℝ := 1
    let δ : ℝ := 1
    let g : LatticeL2 := singleSite 0 2
    let ψ₀ : LatticeL2 := singleSite 0 (-Complex.I / 4)
    0 < μ ∧ 0 < δ ∧ g ≠ 0 ∧
      Summable (fun n : ℤ ↦ ‖g n‖ ^ ((4 : ℝ) / 3)) ∧
      δ ^ 2 < 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) ∧
      0 < ‖ψ₀‖ ^ 2 ∧ ‖ψ₀‖ ^ 2 < δ / (4 * μ) ∧
      ∃ t > 0, ‖ψ₀‖ < ‖dfALSemigroup μ δ g t ψ₀‖ := by
  intro μ δ g ψ₀
  have hg_ne : g ≠ 0 := by
    intro h
    have h0 : g 0 = (0 : LatticeL2) 0 := congrArg (fun x : LatticeL2 ↦ x 0) h
    simp [g] at h0
  have hsum : Summable (fun n : ℤ ↦ ‖g n‖ ^ ((4 : ℝ) / 3)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [g, hn]
  have htsum : ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp [g]
    · intro n hn
      simp [g, hn]
  have hcond : δ ^ 2 < 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) := by
    rw [htsum]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    dsimp [δ]
    linarith
  have hψ₀_norm : ‖ψ₀‖ = 1 / 4 := by
    rw [norm_singleSite]
    have h1 : ‖-Complex.I / 4‖ = (1 / 4 : ℝ) := by
      rw [norm_div, norm_neg, Complex.norm_I]
      norm_num
    exact h1
  have hψ₀_pos : 0 < ‖ψ₀‖ ^ 2 := by rw [hψ₀_norm]; norm_num
  have hψ₀_lt : ‖ψ₀‖ ^ 2 < δ / (4 * μ) := by rw [hψ₀_norm]; norm_num
  have hd_norm :
      HasDerivWithinAt (fun t ↦ ‖dfALSemigroup μ δ g t ψ₀‖ ^ 2)
        (2 * RCLike.re (inner ℂ (alField μ δ g ψ₀) ψ₀)) (Set.Ici 0) 0 := by
    have hd := hasDerivWithinAt_dfALSemigroup (by positivity : (0 : ℝ) ≤ μ)
      (by positivity : 0 < δ) g ψ₀ le_rfl
    rw [dfALSemigroup_zero] at hd
    simpa only [dfALSemigroup_zero] using
      hasDerivWithinAt_norm_sq_of_hasDerivWithinAt (φ' := fun _ ↦ alField μ δ g ψ₀) hd
  have hre_pos : 0 < 2 * RCLike.re (inner ℂ (alField μ δ g ψ₀) ψ₀) := by
    rw [inner_eq_tsum, tsum_eq_single (0 : ℤ)]
    · have hal0 : alField μ δ g ψ₀ 0 = ((-7 / 4 : ℝ) : ℂ) * Complex.I := by
        simp only [alField_apply, ψ₀, g, singleSite_apply]
        norm_num [μ, δ]
        ring
      have hψ0_val : ψ₀ 0 = ((-1 / 4 : ℝ) : ℂ) * Complex.I := by
        simp only [ψ₀, singleSite_apply, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
      rw [hal0, hψ0_val, RCLike.inner_apply]
      simp only [RCLike.re_to_complex, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      norm_num
    · intro n hn
      simp [ψ₀, hn]
  obtain ⟨t, ht_pos, ht_gt⟩ := exists_gt_of_hasDerivWithinAt_Ici_pos hd_norm hre_pos
  rw [dfALSemigroup_zero] at ht_gt
  have hnorm_lt : ‖ψ₀‖ < ‖dfALSemigroup μ δ g t ψ₀‖ := by
    nlinarith [norm_nonneg ψ₀, norm_nonneg (dfALSemigroup μ δ g t ψ₀)]
  exact ⟨by norm_num, by norm_num, hg_ne, hsum, hcond, hψ₀_pos, hψ₀_lt, t, ht_pos, hnorm_lt⟩

/-- **Literal universal refutation of unrepaired Lemma 4.1 (`\label{eq:uniformbound}`)**. -/
theorem not_forall_al_norm_bound_of_forcing_condition :
    ¬ ∀ (μ δ : ℝ), 0 < μ → 0 < δ → ∀ g : LatticeL2, g ≠ 0 →
      Summable (fun n : ℤ ↦ ‖g n‖ ^ ((4 : ℝ) / 3)) →
      δ ^ 2 < 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) →
      ∀ ψ₀ : LatticeL2, ∀ t ≥ 0, ‖dfALSemigroup μ δ g t ψ₀‖ ≤ ‖ψ₀‖ := by
  intro hall
  obtain ⟨hμ, hδ, hg, hsum, hcond, _, _, t, ht_pos, hlt⟩ := not_al_norm_bound_of_forcing_condition
  have hle := hall 1 1 hμ hδ (singleSite 0 2) hg hsum hcond
    (singleSite 0 (-Complex.I / 4)) t ht_pos.le
  linarith

/-- **Counterexample to unguarded Lemma 4.2 (`\label{Lemma:absorbingmu}`)**: without assuming
`alAsymRadiusSq μ δ R_μ g < r ^ 2`, a forcing `g` can satisfy both `δ² < 3 ∑ |g_n|^{4/3}` and
`0 < ‖ψ₀‖² ≤ R_μ² < δ / (4μ)` while no ball `closedBall 0 r` with `r ≤ R_μ` contains any forward
tail `[t₀, ∞)` of `t ↦ dfALSemigroup μ δ g t ψ₀`. -/
theorem not_absorbing_le_radius_of_al_forcing_condition :
    let μ : ℝ := 1
    let δ : ℝ := 1
    let R_μ : ℝ := 1 / 4
    let g : LatticeL2 := singleSite 0 10
    let ψ₀ : LatticeL2 := singleSite 0 (-Complex.I / 8)
    0 < μ ∧ 0 < δ ∧ g ≠ 0 ∧ 0 < R_μ ∧ 4 * μ * R_μ ^ 2 < δ ∧
      Summable (fun n : ℤ ↦ ‖g n‖ ^ ((4 : ℝ) / 3)) ∧
      δ ^ 2 < 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) ∧
      0 < ‖ψ₀‖ ^ 2 ∧ ‖ψ₀‖ ≤ R_μ ∧
      ∀ r : ℝ, r ≤ R_μ → ∀ t₀ ≥ 0, ∃ t ≥ t₀, r < ‖dfALSemigroup μ δ g t ψ₀‖ := by
  intro μ δ R_μ g ψ₀
  have hg_ne : g ≠ 0 := by
    intro h
    have h0 : g 0 = (0 : LatticeL2) 0 := congrArg (fun x : LatticeL2 ↦ x 0) h
    simp [g] at h0
  have hsum : Summable (fun n : ℤ ↦ ‖g n‖ ^ ((4 : ℝ) / 3)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [g, hn]
  have htsum : ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) = (10 : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp [g]
    · intro n hn
      simp [g, hn]
  have hcond : δ ^ 2 < 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) := by
    rw [htsum]
    have hge1 : (1 : ℝ) ≤ (10 : ℝ) ^ ((4 : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    dsimp [δ]
    linarith
  have hψ₀_norm : ‖ψ₀‖ = 1 / 8 := by
    rw [norm_singleSite]
    rw [norm_div, norm_neg, Complex.norm_I]
    norm_num
  have hψ₀_pos : 0 < ‖ψ₀‖ ^ 2 := by rw [hψ₀_norm]; norm_num
  have hψ₀_le : ‖ψ₀‖ ≤ R_μ := by rw [hψ₀_norm]; norm_num
  refine ⟨by norm_num, by norm_num, hg_ne, by norm_num, by norm_num,
    hsum, hcond, hψ₀_pos, hψ₀_le, ?_⟩
  intro r hr t₀ ht₀
  by_contra hnot
  push Not at hnot
  have hbdd : ∀ t ≥ t₀, ‖dfALSemigroup μ δ g t ψ₀‖ ≤ 1 := fun t ht ↦
    (hnot t ht).trans (hr.trans (by norm_num : R_μ ≤ 1))
  let e : LatticeL2 := singleSite 0 (-Complex.I)
  have he_norm : ‖e‖ = 1 := by simp [e, norm_singleSite]
  let f : ℝ → ℝ := fun s ↦ RCLike.re (inner ℂ (dfALSemigroup μ δ g s ψ₀) e)
  have hf_bound : ∀ z : LatticeL2, ‖z‖ ≤ 1 → |RCLike.re (inner ℂ z e)| ≤ 1 := by
    intro z hz
    calc
      |RCLike.re (inner ℂ z e)| ≤ ‖inner ℂ z e‖ := Complex.abs_re_le_norm _
      _ ≤ ‖z‖ * ‖e‖ := norm_inner_le_norm _ _
      _ ≤ 1 * 1 := by rw [he_norm]; exact mul_le_mul_of_nonneg_right hz zero_le_one
      _ = 1 := one_mul 1
  have hderiv_lower : ∀ z : LatticeL2, ‖z‖ ≤ 1 →
      5 ≤ RCLike.re (inner ℂ (alField μ δ g z) e) := by
    intro z hz
    have hinner : inner ℂ (alField μ δ g z) e = inner ℂ (alField μ δ g z 0) (-Complex.I) := by
      rw [inner_eq_tsum, tsum_eq_single (0 : ℤ)]
      · simp [e]
      · intro n hn
        simp [e, hn]
    rw [hinner]
    let w : ℂ := -Complex.I * ((1 + ‖z 0‖ ^ 2 : ℝ) : ℂ) * (z 1 + z (-1)) - z 0
    have hal0 : alField μ δ g z 0 = -10 * Complex.I + w := by
      simp only [alField_apply, g, singleSite_apply, ↓reduceIte, w, μ, δ]
      push_cast
      ring
    have hre1 : RCLike.re (inner ℂ (-10 * Complex.I) (-Complex.I)) = 10 := by
      rw [RCLike.inner_apply]
      simp only [RCLike.re_to_complex, map_mul, map_neg, Complex.conj_I]
      norm_num
    have hz0 : ‖z 0‖ ≤ 1 := (norm_apply_le z 0).trans hz
    have hz1 : ‖z 1‖ ≤ 1 := (norm_apply_le z 1).trans hz
    have hzm1 : ‖z (-1)‖ ≤ 1 := (norm_apply_le z (-1)).trans hz
    have hw_norm : ‖w‖ ≤ 5 := by
      have h1 : ‖-Complex.I * ((1 + ‖z 0‖ ^ 2 : ℝ) : ℂ) * (z 1 + z (-1))‖ ≤ 4 := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hsq : 1 + ‖z 0‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg (z 0)]
        have hadd : ‖z 1 + z (-1)‖ ≤ 2 := by
          linarith [norm_add_le (z 1) (z (-1)), hz1, hzm1]
        exact mul_le_mul hsq hadd (norm_nonneg _) (by positivity) |>.trans_eq (by norm_num)
      exact (norm_sub_le _ _).trans (add_le_add h1 hz0) |>.trans_eq (by norm_num)
    have hre2 : |RCLike.re (inner ℂ w (-Complex.I))| ≤ 5 := by
      calc
        |RCLike.re (inner ℂ w (-Complex.I))| ≤ ‖inner ℂ w (-Complex.I)‖ :=
          Complex.abs_re_le_norm _
        _ ≤ ‖w‖ * ‖-Complex.I‖ := norm_inner_le_norm _ _
        _ = ‖w‖ := by rw [norm_neg, Complex.norm_I, mul_one]
        _ ≤ 5 := hw_norm
    rw [hal0, inner_add_left, map_add, hre1]
    linarith [(abs_le.mp hre2).1]
  have hf_deriv : ∀ s > 0, HasDerivAt f (RCLike.re (inner ℂ (alField μ δ g
      (dfALSemigroup μ δ g s ψ₀)) e)) s := by
    intro s hs
    have hd := hasDerivAt_dfALSemigroup_of_pos (by positivity : (0 : ℝ) ≤ μ)
      (by positivity : 0 < δ) g ψ₀ hs
    have hinner := hd.inner ℂ (hasDerivAt_const s e)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hinner
    rw [inner_zero_right, zero_add] at hre
    exact hre
  let φ : ℝ → ℝ := fun s ↦ f s - 5 * s
  have hcont_φ : ContinuousOn φ (Set.Icc t₀ (t₀ + 1)) := by
    have hcont_s : Continuous (fun s ↦ dfALSemigroup μ δ g s ψ₀) :=
      continuous_dfALSemigroup_eval (by positivity) (by positivity) g ψ₀
    have hf_cont : Continuous f := by
      have : f = fun s ↦ RCLike.re (inner ℂ (dfALSemigroup μ δ g s ψ₀) e) := rfl
      rw [this]
      exact Complex.reCLM.continuous.comp (hcont_s.inner continuous_const)
    exact (hf_cont.sub (continuous_const.mul continuous_id)).continuousOn
  have hdiff_φ : DifferentiableOn ℝ φ (interior (Set.Icc t₀ (t₀ + 1))) := by
    rw [interior_Icc]
    intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt ht₀ hs.1
    have hd1 :
        HasDerivAt φ
          (RCLike.re (inner ℂ (alField μ δ g (dfALSemigroup μ δ g s ψ₀)) e) - 5 * 1) s :=
      (hf_deriv s hs_pos).sub ((hasDerivAt_id s).const_mul 5)
    exact hd1.differentiableAt.differentiableWithinAt
  have hnonneg_φ : ∀ s ∈ interior (Set.Icc t₀ (t₀ + 1)), 0 ≤ deriv φ s := by
    rw [interior_Icc]
    intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt ht₀ hs.1
    have hd1 :
        HasDerivAt φ
          (RCLike.re (inner ℂ (alField μ δ g (dfALSemigroup μ δ g s ψ₀)) e) - 5 * 1) s :=
      (hf_deriv s hs_pos).sub ((hasDerivAt_id s).const_mul 5)
    rw [hd1.deriv]
    have hlow := hderiv_lower (dfALSemigroup μ δ g s ψ₀) (hbdd s hs.1.le)
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₀ (t₀ + 1)) hcont_φ hdiff_φ hnonneg_φ
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have hf_t0 : |f t₀| ≤ 1 := hf_bound _ (hbdd t₀ le_rfl)
  have hf_t1 : |f (t₀ + 1)| ≤ 1 := hf_bound _ (hbdd (t₀ + 1) (by linarith))
  have hφ_le : φ t₀ ≤ φ (t₀ + 1) := hmono
  dsimp [φ] at hφ_le
  linarith [(abs_le.mp hf_t0).1, (abs_le.mp hf_t1).2]

/-! ### Small-Radius Contraction and Singleton Collapse of `dnlsAttractor` -/

private lemma norm_sub_dnlsNonlin_coord_le {r : ℝ} (hr : 0 ≤ r) {z w : ℂ}
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖((‖z‖ ^ 2 : ℝ) : ℂ) * z - ((‖w‖ ^ 2 : ℝ) : ℂ) * w‖ ≤ 3 * r ^ 2 * ‖z - w‖ := by
  have hsq : |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * r * ‖z - w‖ := by
    have h1 : ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) := by ring
    rw [h1, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
    calc
      (‖z‖ + ‖w‖) * |‖z‖ - ‖w‖| ≤ (r + r) * ‖z - w‖ :=
        mul_le_mul (add_le_add hz hw) (abs_norm_sub_norm_le z w) (abs_nonneg _) (by positivity)
      _ = 2 * r * ‖z - w‖ := by ring
  have hid :
      ((‖z‖ ^ 2 : ℝ) : ℂ) * z - ((‖w‖ ^ 2 : ℝ) : ℂ) * w =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (z - w) + (((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * w := by
    push_cast
    ring
  rw [hid]
  calc
    ‖((‖z‖ ^ 2 : ℝ) : ℂ) * (z - w) + (((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * w‖
      ≤ ‖((‖z‖ ^ 2 : ℝ) : ℂ) * (z - w)‖ +
          ‖(((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * w‖ := norm_add_le _ _
    _ = ‖z‖ ^ 2 * ‖z - w‖ + |‖z‖ ^ 2 - ‖w‖ ^ 2| * ‖w‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ ≤ r ^ 2 * ‖z - w‖ + (2 * r * ‖z - w‖) * r := by
        have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg z]
        exact add_le_add (mul_le_mul_of_nonneg_right hz2 (norm_nonneg _))
          (mul_le_mul hsq hw (norm_nonneg _) (by positivity))
    _ = 3 * r ^ 2 * ‖z - w‖ := by ring

private lemma re_inner_dnlsField_sub_le (γ δ : ℝ) {r : ℝ} (hr : 0 ≤ r) (g : LatticeL2)
    {u v : LatticeL2} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    RCLike.re (inner ℂ (dnlsField γ δ g u - dnlsField γ δ g v) (u - v)) ≤
      (3 * |γ| * r ^ 2 - δ) * ‖u - v‖ ^ 2 := by
  have hsplit :
      dnlsField γ δ g u - dnlsField γ δ g v =
        -Complex.I • neighborSum (u - v) +
          (combinedNonlin 0 γ u - combinedNonlin 0 γ v) - (δ : ℂ) • (u - v) := by
    ext n
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, dnlsField_apply, neighborSum_apply, combinedNonlin_apply,
      Complex.ofReal_zero, zero_mul, zero_add]
    ring
  have hdamp : RCLike.re (inner ℂ ((δ : ℂ) • (u - v)) (u - v)) = δ * ‖u - v‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.conj_ofReal]
    norm_cast
  have hnl_sum :
      Summable (fun n : ℤ ↦
        ‖inner ℂ ((combinedNonlin 0 γ u - combinedNonlin 0 γ v) n) ((u - v) n)‖) := by
    refine ((summable_norm_sq (combinedNonlin 0 γ u - combinedNonlin 0 γ v)).add
      (summable_norm_sq (u - v))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have h1 :
        ‖inner ℂ ((combinedNonlin 0 γ u - combinedNonlin 0 γ v) n) ((u - v) n)‖ ≤
          ‖(combinedNonlin 0 γ u - combinedNonlin 0 γ v) n‖ * ‖(u - v) n‖ :=
      norm_inner_le_norm _ _
    nlinarith [sq_nonneg (‖(combinedNonlin 0 γ u - combinedNonlin 0 γ v) n‖ - ‖(u - v) n‖)]
  have hnl_re :
      RCLike.re (inner ℂ (combinedNonlin 0 γ u - combinedNonlin 0 γ v) (u - v)) ≤
        3 * |γ| * r ^ 2 * ‖u - v‖ ^ 2 := by
    rw [inner_eq_tsum]
    have hre_tsum :
        RCLike.re (∑' n : ℤ,
            inner ℂ ((combinedNonlin 0 γ u - combinedNonlin 0 γ v) n) ((u - v) n)) =
          ∑' n : ℤ,
            RCLike.re (inner ℂ ((combinedNonlin 0 γ u - combinedNonlin 0 γ v) n) ((u - v) n)) :=
      Complex.reCLM.map_tsum (Summable.of_norm hnl_sum)
    rw [hre_tsum, norm_sq_eq_tsum (u - v), ← tsum_mul_left]
    refine (Summable.of_norm_bounded hnl_sum fun n ↦ ?_).tsum_le_tsum (fun n ↦ ?_)
      ((summable_norm_sq (u - v)).mul_left (3 * |γ| * r ^ 2))
    · exact Complex.abs_re_le_norm _
    · have hun : ‖u n‖ ≤ r := (norm_apply_le u n).trans hu
      have hvn : ‖v n‖ ≤ r := (norm_apply_le v n).trans hv
      have hcoord :
          ‖(combinedNonlin 0 γ u - combinedNonlin 0 γ v) n‖ ≤
            3 * |γ| * r ^ 2 * ‖(u - v) n‖ := by
        have hdiff_eq :
            (combinedNonlin 0 γ u - combinedNonlin 0 γ v) n =
              -Complex.I * ((γ : ℂ) * (((‖u n‖ ^ 2 : ℝ) : ℂ) * u n -
                ((‖v n‖ ^ 2 : ℝ) : ℂ) * v n)) := by
          simp only [lp.coeFn_sub, Pi.sub_apply, combinedNonlin_apply, Complex.ofReal_zero,
            zero_mul, zero_add]
          ring
        rw [hdiff_eq, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        have h3 := norm_sub_dnlsNonlin_coord_le hr hun hvn
        calc
          |γ| * ‖((‖u n‖ ^ 2 : ℝ) : ℂ) * u n - ((‖v n‖ ^ 2 : ℝ) : ℂ) * v n‖
            ≤ |γ| * (3 * r ^ 2 * ‖u n - v n‖) :=
              mul_le_mul_of_nonneg_left h3 (abs_nonneg γ)
          _ = 3 * |γ| * r ^ 2 * ‖(u - v) n‖ := by
              have : u n - v n = (u - v) n := rfl
              rw [this]
              ring
      calc
        RCLike.re (inner ℂ ((combinedNonlin 0 γ u - combinedNonlin 0 γ v) n) ((u - v) n))
          ≤ ‖inner ℂ ((combinedNonlin 0 γ u - combinedNonlin 0 γ v) n) ((u - v) n)‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ ‖(combinedNonlin 0 γ u - combinedNonlin 0 γ v) n‖ * ‖(u - v) n‖ :=
            norm_inner_le_norm _ _
        _ ≤ (3 * |γ| * r ^ 2 * ‖(u - v) n‖) * ‖(u - v) n‖ :=
            mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
        _ = 3 * |γ| * r ^ 2 * ‖(u - v) n‖ ^ 2 := by ring
  rw [hsplit, inner_sub_left, inner_add_left, map_sub, map_add,
    re_inner_neg_I_neighborSum_self, hdamp]
  linarith

/-- Exponential contraction / divergence bound on `Metric.closedBall 0 r` for `dfDNLSSemigroup`
when `dnlsAsymRadiusSq δ g ≤ r ^ 2`. -/
theorem norm_sub_sq_dfDNLSSemigroup_le_of_closedBall (γ : ℝ) {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 ≤ r) (g : LatticeL2) (hg : dnlsAsymRadiusSq δ g ≤ r ^ 2)
    {x₁ x₂ : LatticeL2} (hx₁ : x₁ ∈ Metric.closedBall 0 r) (hx₂ : x₂ ∈ Metric.closedBall 0 r)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖dfDNLSSemigroup γ δ g t x₁ - dfDNLSSemigroup γ δ g t x₂‖ ^ 2 ≤
      ‖x₁ - x₂‖ ^ 2 * Real.exp (-2 * (δ - 3 * |γ| * r ^ 2) * t) := by
  let κ : ℝ := 2 * (δ - 3 * |γ| * r ^ 2)
  let φ₁ : ℝ → LatticeL2 := fun s ↦ dfDNLSSemigroup γ δ g s x₁
  let φ₂ : ℝ → LatticeL2 := fun s ↦ dfDNLSSemigroup γ δ g s x₂
  let d : ℝ → LatticeL2 := fun s ↦ φ₁ s - φ₂ s
  have hinv := isForwardInvariant_closedBall_dfDNLSSemigroup γ hδ hr g hg
  have hφ₁_bdd : ∀ s ≥ 0, ‖φ₁ s‖ ≤ r := fun s hs ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hinv hs hx₁
  have hφ₂_bdd : ∀ s ≥ 0, ‖φ₂ s‖ ≤ r := fun s hs ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hinv hs hx₂
  have hd_cont : ContinuousOn d (Set.Icc 0 t) := fun s hs ↦
    ((hasDerivWithinAt_dfDNLSSemigroup hδ g x₁ hs.1).sub
      (hasDerivWithinAt_dfDNLSSemigroup hδ g x₂ hs.1)).continuousWithinAt.mono
      Set.Icc_subset_Ici_self
  let w : ℝ → ℝ := fun s ↦ Real.exp (κ * s) * ‖d s‖ ^ 2
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hd_cont.norm.pow 2)
  have hd_deriv : ∀ s > 0,
      HasDerivAt d (dnlsField γ δ g (φ₁ s) - dnlsField γ δ g (φ₂ s)) s := fun s hs ↦
    (hasDerivAt_dfDNLSSemigroup_of_pos (γ := γ) hδ g x₁ hs).sub
      (hasDerivAt_dfDNLSSemigroup_of_pos (γ := γ) hδ g x₂ hs)
  have hw_diff : DifferentiableOn ℝ w (interior (Set.Icc 0 t)) := by
    rw [interior_Icc]
    intro s hs
    have hd_sq := hasDerivAt_norm_sq_of_hasDerivAt
      (φ' := fun u ↦ dnlsField γ δ g (φ₁ u) - dnlsField γ δ g (φ₂ u)) (hd_deriv s hs.1)
    have hexp : HasDerivAt (fun u ↦ Real.exp (κ * u)) (Real.exp (κ * s) * κ) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id s).const_mul κ).exp
    exact (hexp.mul hd_sq).differentiableAt.differentiableWithinAt
  have hw_nonpos : ∀ s ∈ interior (Set.Icc 0 t), deriv w s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    have hd_sq := hasDerivAt_norm_sq_of_hasDerivAt
      (φ' := fun u ↦ dnlsField γ δ g (φ₁ u) - dnlsField γ δ g (φ₂ u)) (hd_deriv s hs.1)
    have hexp : HasDerivAt (fun u ↦ Real.exp (κ * u)) (Real.exp (κ * s) * κ) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id s).const_mul κ).exp
    have hw_d :
        HasDerivAt w
          (Real.exp (κ * s) * κ * ‖d s‖ ^ 2 +
            Real.exp (κ * s) *
              (2 * RCLike.re (inner ℂ (dnlsField γ δ g (φ₁ s) - dnlsField γ δ g (φ₂ s))
                (d s)))) s :=
      hexp.mul hd_sq
    rw [hw_d.deriv]
    have hre := re_inner_dnlsField_sub_le γ δ hr g (hφ₁_bdd s hs.1.le) (hφ₂_bdd s hs.1.le)
    have hlin : κ * ‖d s‖ ^ 2 +
        2 * RCLike.re (inner ℂ (dnlsField γ δ g (φ₁ s) - dnlsField γ δ g (φ₂ s)) (d s)) ≤ 0 := by
      have h2 :
          2 * RCLike.re (inner ℂ (dnlsField γ δ g (φ₁ s) - dnlsField γ δ g (φ₂ s)) (d s)) ≤
            2 * ((3 * |γ| * r ^ 2 - δ) * ‖d s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hre zero_le_two
      have hid : κ * ‖d s‖ ^ 2 + 2 * ((3 * |γ| * r ^ 2 - δ) * ‖d s‖ ^ 2) = 0 := by
        dsimp [κ]
        ring
      linarith
    calc
      Real.exp (κ * s) * κ * ‖d s‖ ^ 2 +
          Real.exp (κ * s) *
            (2 * RCLike.re (inner ℂ (dnlsField γ δ g (φ₁ s) - dnlsField γ δ g (φ₂ s)) (d s)))
        = Real.exp (κ * s) * (κ * ‖d s‖ ^ 2 +
            2 * RCLike.re (inner ℂ (dnlsField γ δ g (φ₁ s) - dnlsField γ δ g (φ₂ s)) (d s))) := by
          ring
      _ ≤ Real.exp (κ * s) * 0 := mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = 0 := mul_zero _
  have hw_anti : w t ≤ w 0 :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hw_cont hw_diff hw_nonpos
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hw0 : w 0 = ‖x₁ - x₂‖ ^ 2 := by
    dsimp [w, d, φ₁, φ₂]
    simp [dfDNLSSemigroup_zero]
  have hmul := mul_le_mul_of_nonneg_left (hw_anti.trans_eq hw0)
    (inv_nonneg.mpr (Real.exp_pos (κ * t)).le)
  have hexp_inv : (Real.exp (κ * t))⁻¹ = Real.exp (-2 * (δ - 3 * |γ| * r ^ 2) * t) := by
    rw [← Real.exp_neg]
    dsimp [κ]
    ring_nf
  have hlhs : (Real.exp (κ * t))⁻¹ * w t = ‖d t‖ ^ 2 := by
    dsimp [w]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (κ * t)).ne', one_mul]
  rw [hlhs, hexp_inv, mul_comm] at hmul
  exact hmul

/-- When `dnlsAsymRadiusSq δ g < r ^ 2` and `3 * |γ| * r ^ 2 < δ`, the dfDNLS global attractor
`dnlsAttractor γ δ g` is a singleton (subsingleton and nonempty). -/
theorem dnlsAttractor_subsingleton_of_lt (γ : ℝ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (g : LatticeL2) (hgr : dnlsAsymRadiusSq δ g < r ^ 2) (hcon : 3 * |γ| * r ^ 2 < δ) :
    (dnlsAttractor γ δ g).Subsingleton := by
  obtain ⟨hA, hA_sub, _⟩ := existsUnique_dnlsAttractor γ hδ g hr hgr
  intro a ha b hb
  have hzero : ‖a - b‖ ^ 2 ≤ 0 := by
    have hlim :
        Filter.Tendsto
          (fun t : ℝ ↦ (2 * r) ^ 2 * Real.exp (-(2 * (δ - 3 * |γ| * r ^ 2)) * t))
          Filter.atTop (nhds 0) :=
      Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
        (by linarith : 0 < 2 * (δ - 3 * |γ| * r ^ 2)) ((2 * r) ^ 2)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have hinv_t := hA.isStrictlyInvariant ht
    have ha_img : a ∈ dfDNLSSemigroup γ δ g t '' dnlsAttractor γ δ g := by rw [hinv_t]; exact ha
    have hb_img : b ∈ dfDNLSSemigroup γ δ g t '' dnlsAttractor γ δ g := by rw [hinv_t]; exact hb
    rcases ha_img with ⟨x, hx, rfl⟩
    rcases hb_img with ⟨y, hy, rfl⟩
    have hx_ball : x ∈ Metric.closedBall 0 r := hA_sub hx
    have hy_ball : y ∈ Metric.closedBall 0 r := hA_sub hy
    have hcon_t := norm_sub_sq_dfDNLSSemigroup_le_of_closedBall γ hδ hr.le g hgr.le
      hx_ball hy_ball ht
    have hx_norm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
    have hy_norm : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball
    have hdiff_le : ‖x - y‖ ≤ 2 * r := (norm_sub_le x y).trans (by linarith)
    have hdiff_sq : ‖x - y‖ ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have hexp_eq :
        Real.exp (-2 * (δ - 3 * |γ| * r ^ 2) * t) =
          Real.exp (-(2 * (δ - 3 * |γ| * r ^ 2)) * t) := by
      ring_nf
    rw [hexp_eq] at hcon_t
    exact hcon_t.trans (mul_le_mul_of_nonneg_right hdiff_sq (Real.exp_pos _).le)
  have h0 : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Every point `a ∈ dnlsAttractor γ δ g` in the contraction regime `3 * |γ| * r ^ 2 < δ` is an
equilibrium of `dnlsField γ δ g`. -/
theorem dnlsField_eq_zero_of_mem_dnlsAttractor (γ : ℝ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (g : LatticeL2) (hgr : dnlsAsymRadiusSq δ g < r ^ 2) (hcon : 3 * |γ| * r ^ 2 < δ)
    {a : LatticeL2} (ha : a ∈ dnlsAttractor γ δ g) :
    dnlsField γ δ g a = 0 := by
  obtain ⟨hA, _, _⟩ := existsUnique_dnlsAttractor γ hδ g hr hgr
  have hsub := dnlsAttractor_subsingleton_of_lt γ hδ hr g hgr hcon
  have hfix : ∀ t ≥ 0, dfDNLSSemigroup γ δ g t a = a := by
    intro t ht
    have hinv_t := hA.isStrictlyInvariant ht
    have himg : dfDNLSSemigroup γ δ g t a ∈ dnlsAttractor γ δ g := by
      rw [← hinv_t]
      exact ⟨a, ha, rfl⟩
    exact hsub himg ha
  have hd1 := hasDerivAt_dfDNLSSemigroup_of_pos (γ := γ) hδ g a one_pos
  rw [hfix 1 zero_le_one] at hd1
  have hd2 : HasDerivAt (fun _ : ℝ ↦ a) 0 1 := hasDerivAt_const 1 a
  have hnhds : Set.Ioi (0 : ℝ) ∈ nhds (1 : ℝ) := Ioi_mem_nhds one_pos
  have heq : Set.EqOn (fun s ↦ dfDNLSSemigroup γ δ g s a) (fun _ ↦ a) (Set.Ioi 0) :=
    fun s hs ↦ hfix s hs.le
  have hd1' : HasDerivAt (fun _ : ℝ ↦ a) (dnlsField γ δ g a) 1 :=
    hd1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ (heq hs).symm)
  exact hd1'.unique hd2

/-! ### Case-2 Disproof and Non-Vacuity Witness for Theorem 6.1 -/

private noncomputable def boxConst (K : ℕ) (c : ℂ) : LatticeL2 :=
  ofSummable (fun n : ℤ ↦ if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then c else 0)
    (summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) (K : ℤ)) fun n hn ↦ by
      simp [hn])

private lemma boxConst_apply (K : ℕ) (c : ℂ) (n : ℤ) :
    boxConst K c n = if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then c else 0 :=
  rfl

/-- Constant-amplitude box equilibrium `witnessZ` in `Metric.closedBall 0 1` for the dfAL flow
at `μ = 1`, `δ = 10`, forcing `witnessG` (`main.tex` Section 6 counterexample). -/
noncomputable def witnessZ : LatticeL2 :=
  boxConst 5000 (1 / 640 : ℂ)

private lemma witnessZ_eq_of_mem {n : ℤ} (hn : n ∈ Finset.Icc (-5000 : ℤ) 5000) :
    witnessZ n = (1 / 640 : ℂ) := by
  simp only [witnessZ, boxConst_apply]
  split_ifs with h
  · rfl
  · exact False.elim (h hn)

private lemma witnessZ_eq_zero_of_not_mem {n : ℤ} (hn : n ∉ Finset.Icc (-5000 : ℤ) 5000) :
    witnessZ n = 0 := by
  simp only [witnessZ, boxConst_apply]
  split_ifs with h
  · exact False.elim (hn h)
  · rfl

/-- Matching finitely supported forcing `witnessG : LatticeL2` ensuring `alField 1 10 witnessG
witnessZ = 0` while satisfying `10² < 3 ∑ |(witnessG)_n|^{4/3}` and `alAsymRadiusSq 1 10 1
witnessG < (3/4)²`. -/
@[expose] noncomputable def witnessG : LatticeL2 :=
  ofSummable
    (fun n : ℤ ↦
      -((1 + ‖witnessZ n‖ ^ 2 : ℝ) : ℂ) * (witnessZ (n + 1) + witnessZ (n - 1)) +
        (10 * Complex.I) * witnessZ n)
    (summable_of_ne_finset_zero (s := Finset.Icc (-5001 : ℤ) 5001) fun n hn ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      have h0 : witnessZ n = 0 :=
        witnessZ_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega)
      have h1 : witnessZ (n + 1) = 0 :=
        witnessZ_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega)
      have hm1 : witnessZ (n - 1) = 0 :=
        witnessZ_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega)
      simp [h0, h1, hm1])

theorem witnessG_apply (n : ℤ) :
    witnessG n =
      -((1 + ‖witnessZ n‖ ^ 2 : ℝ) : ℂ) * (witnessZ (n + 1) + witnessZ (n - 1)) +
        (10 * Complex.I) * witnessZ n :=
  rfl

/-- `witnessZ` is an exact equilibrium of `alField 1 10 witnessG`. -/
theorem alField_witnessG_witnessZ :
    alField 1 10 witnessG witnessZ = 0 := by
  ext n
  simp only [alField_apply, witnessG_apply, lp.coeFn_zero, Pi.zero_apply]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- At site `1`, `alField 1 10 witnessG witnessZ` and `dnlsField 1 10 witnessG witnessZ` differ
by `-I / 640³ ≠ 0`. -/
theorem alField_sub_dnlsField_witnessZ_one_ne_zero :
    (alField 1 10 witnessG witnessZ - dnlsField 1 10 witnessG witnessZ) 1 ≠ 0 := by
  have hz0 : witnessZ 0 = (1 / 640 : ℂ) :=
    witnessZ_eq_of_mem (by simp only [Finset.mem_Icc]; omega)
  have hz1 : witnessZ 1 = (1 / 640 : ℂ) :=
    witnessZ_eq_of_mem (by simp only [Finset.mem_Icc]; omega)
  have hz2 : witnessZ 2 = (1 / 640 : ℂ) :=
    witnessZ_eq_of_mem (by simp only [Finset.mem_Icc]; omega)
  have hz1_norm : ‖witnessZ 1‖ = 1 / 640 := by
    rw [hz1, norm_div, norm_one]
    norm_num
  have hval :
      (alField 1 10 witnessG witnessZ - dnlsField 1 10 witnessG witnessZ) 1 =
        -Complex.I * ((1 / 640 : ℂ) ^ 3) := by
    have hsub :
        (alField 1 10 witnessG witnessZ - dnlsField 1 10 witnessG witnessZ) 1 =
          alField 1 10 witnessG witnessZ 1 - dnlsField 1 10 witnessG witnessZ 1 := rfl
    rw [hsub, alField_apply, dnlsField_apply, show (1 : ℤ) + 1 = 2 by omega,
      show (1 : ℤ) - 1 = 0 by omega, hz1_norm, hz0, hz1, hz2]
    simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [hval]
  refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero 3 (by norm_num))

private lemma norm_sq_witnessZ_le : ‖witnessZ‖ ^ 2 ≤ 1 / 4 := by
  rw [norm_sq_eq_tsum, tsum_eq_sum (s := Finset.Icc (-5000 : ℤ) 5000)]
  · have hcongr :
        ∑ n ∈ Finset.Icc (-5000 : ℤ) 5000, ‖witnessZ n‖ ^ 2 =
          ∑ _n ∈ Finset.Icc (-5000 : ℤ) 5000, (1 / 640 : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [witnessZ_eq_of_mem hn, norm_div, norm_one]
      norm_num
    rw [hcongr, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    norm_num
  · intro n hn
    rw [witnessZ_eq_zero_of_not_mem hn, norm_zero, zero_pow two_ne_zero]

private lemma norm_sq_witnessG_le : ‖witnessG‖ ^ 2 ≤ 490147 / 102400 := by
  rw [norm_sq_eq_tsum, tsum_eq_sum (s := Finset.Icc (-5001 : ℤ) 5001)]
  · have hterm : ∀ n ∈ Finset.Icc (-5001 : ℤ) 5001,
        ‖witnessG n‖ ^ 2 ≤ (7 / 320 : ℝ) ^ 2 := by
      intro n _
      have hz_le : ∀ m : ℤ, ‖witnessZ m‖ ≤ 1 / 640 := fun m ↦ by
        simp only [witnessZ, boxConst_apply]
        split_ifs
        · rw [norm_div, norm_one]
          norm_num
        · norm_num
      have h1 : 1 + ‖witnessZ n‖ ^ 2 ≤ 2 := by nlinarith [hz_le n, norm_nonneg (witnessZ n)]
      have h2 : ‖witnessZ (n + 1) + witnessZ (n - 1)‖ ≤ 1 / 320 := by
        calc
          ‖witnessZ (n + 1) + witnessZ (n - 1)‖
            ≤ ‖witnessZ (n + 1)‖ + ‖witnessZ (n - 1)‖ := norm_add_le _ _
          _ ≤ 1 / 640 + 1 / 640 := add_le_add (hz_le _) (hz_le _)
          _ = 1 / 320 := by norm_num
      have h3 : ‖(10 * Complex.I) * witnessZ n‖ ≤ 1 / 64 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        calc
          10 * ‖witnessZ n‖ ≤ 10 * (1 / 640) := by gcongr; exact hz_le n
          _ = 1 / 64 := by norm_num
      have hgn : ‖witnessG n‖ ≤ 7 / 320 := by
        rw [witnessG_apply]
        calc
          ‖-((1 + ‖witnessZ n‖ ^ 2 : ℝ) : ℂ) * (witnessZ (n + 1) + witnessZ (n - 1)) +
              (10 * Complex.I) * witnessZ n‖
            ≤ ‖-((1 + ‖witnessZ n‖ ^ 2 : ℝ) : ℂ) * (witnessZ (n + 1) + witnessZ (n - 1))‖ +
                ‖(10 * Complex.I) * witnessZ n‖ := norm_add_le _ _
          _ = (1 + ‖witnessZ n‖ ^ 2) * ‖witnessZ (n + 1) + witnessZ (n - 1)‖ +
                ‖(10 * Complex.I) * witnessZ n‖ := by
              rw [norm_mul, norm_neg, Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
          _ ≤ 2 * (1 / 320) + 1 / 64 := add_le_add
              (mul_le_mul h1 h2 (norm_nonneg _) zero_le_two) h3
          _ = 7 / 320 := by norm_num
      nlinarith [norm_nonneg (witnessG n)]
    calc
      ∑ n ∈ Finset.Icc (-5001 : ℤ) 5001, ‖witnessG n‖ ^ 2
        ≤ ∑ _n ∈ Finset.Icc (-5001 : ℤ) 5001, (7 / 320 : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (-5001 : ℤ) 5001).card : ℝ) * (7 / 320 : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 490147 / 102400 := by
          rw [Int.card_Icc]
          norm_num
  · intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    have h0 : witnessZ n = 0 :=
      witnessZ_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega)
    have h1 : witnessZ (n + 1) = 0 :=
      witnessZ_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega)
    have hm1 : witnessZ (n - 1) = 0 :=
      witnessZ_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega)
    simp [witnessG_apply, h0, h1, hm1]

private lemma witnessG_ne_zero : witnessG ≠ 0 := by
  intro h
  have h0 : witnessG 0 = (0 : LatticeL2) 0 := congrArg (fun x : LatticeL2 ↦ x 0) h
  have hz0 : witnessZ 0 = (1 / 640 : ℂ) :=
    witnessZ_eq_of_mem (by simp only [Finset.mem_Icc]; omega)
  have hz1 : witnessZ 1 = (1 / 640 : ℂ) :=
    witnessZ_eq_of_mem (by simp only [Finset.mem_Icc]; omega)
  have hzm1 : witnessZ (-1) = (1 / 640 : ℂ) :=
    witnessZ_eq_of_mem (by simp only [Finset.mem_Icc]; omega)
  have him : (witnessG 0).im = 1 / 64 := by
    rw [witnessG_apply, show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl,
      hz0, hz1, hzm1]
    simp only [norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  rw [h0] at him
  simp at him

private lemma summable_witnessG_rpow :
    Summable (fun n : ℤ ↦ ‖witnessG n‖ ^ ((4 : ℝ) / 3)) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-5001 : ℤ) 5001) fun n hn ↦ ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  have h0 : witnessZ n = 0 :=
    witnessZ_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega)
  have h1 : witnessZ (n + 1) = 0 :=
    witnessZ_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega)
  have hm1 : witnessZ (n - 1) = 0 :=
    witnessZ_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega)
  simp [witnessG_apply, h0, h1, hm1]

private lemma forcing_condition_witnessG :
    (10 : ℝ) ^ 2 < 3 * ∑' n : ℤ, ‖witnessG n‖ ^ ((4 : ℝ) / 3) := by
  have hle_sum :
      ∑ n ∈ Finset.Icc (-5000 : ℤ) 5000, ‖witnessG n‖ ^ ((4 : ℝ) / 3) ≤
        ∑' n : ℤ, ‖witnessG n‖ ^ ((4 : ℝ) / 3) :=
    summable_witnessG_rpow.sum_le_tsum _ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hterm : ∀ n ∈ Finset.Icc (-5000 : ℤ) 5000,
      (1 / 256 : ℝ) ≤ ‖witnessG n‖ ^ ((4 : ℝ) / 3) := by
    intro n hn
    have hzn : witnessZ n = (1 / 640 : ℂ) := witnessZ_eq_of_mem hn
    have him : (witnessG n).im = 1 / 64 := by
      rw [witnessG_apply, hzn]
      have hre_p : (witnessZ (n + 1)).im = 0 := by
        simp only [witnessZ, boxConst_apply]
        split_ifs <;> simp
      have hre_m : (witnessZ (n - 1)).im = 0 := by
        simp only [witnessZ, boxConst_apply]
        split_ifs <;> simp
      simp [Complex.add_im, Complex.mul_im, hre_p, hre_m]
      norm_num
    have hnorm_ge : (1 / 64 : ℝ) ≤ ‖witnessG n‖ := by
      have h1 : |(witnessG n).im| ≤ ‖witnessG n‖ := Complex.abs_im_le_norm (witnessG n)
      rw [him, abs_of_nonneg (by norm_num)] at h1
      exact h1
    have hpow : (1 / 256 : ℝ) = ((1 / 64 : ℝ)) ^ ((4 : ℝ) / 3) := by
      have h64 : (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h64, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow]
    exact Real.rpow_le_rpow (by norm_num) hnorm_ge (by norm_num)
  have hsum_box :
      ((Finset.Icc (-5000 : ℤ) 5000).card : ℝ) * (1 / 256 : ℝ) ≤
        ∑ n ∈ Finset.Icc (-5000 : ℤ) 5000, ‖witnessG n‖ ^ ((4 : ℝ) / 3) := by
    calc
      ((Finset.Icc (-5000 : ℤ) 5000).card : ℝ) * (1 / 256 : ℝ)
        = ∑ _n ∈ Finset.Icc (-5000 : ℤ) 5000, (1 / 256 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Icc (-5000 : ℤ) 5000, ‖witnessG n‖ ^ ((4 : ℝ) / 3) :=
          Finset.sum_le_sum hterm
  rw [Int.card_Icc] at hsum_box
  norm_num at hsum_box
  linarith

private lemma alAsymRadiusSq_witnessG_lt :
    alAsymRadiusSq 1 10 1 witnessG < (3 / 4 : ℝ) ^ 2 := by
  rw [alAsymRadiusSq_def]
  have hg := norm_sq_witnessG_le
  linarith

private lemma dnlsAsymRadiusSq_witnessG_lt :
    dnlsAsymRadiusSq 10 witnessG < (1 : ℝ) ^ 2 := by
  rw [dnlsAsymRadiusSq_def]
  have hg := norm_sq_witnessG_le
  linarith

/-- `witnessZ` belongs to the restricted global attractor
`restrictedALAttractor 1 10 1 witnessG`. -/
theorem witnessZ_mem_restrictedALAttractor :
    witnessZ ∈ restrictedALAttractor 1 10 1 witnessG := by
  obtain ⟨hA, _, _⟩ := existsUnique_restrictedALAttractor (μ := 1) (δ := 10) (R_μ := 1) (r := 3 / 4)
    zero_le_one (by norm_num) one_pos (by norm_num) (by norm_num) alAsymRadiusSq_witnessG_lt
    (by norm_num)
  have hz_mem : witnessZ ∈ Metric.closedBall (0 : LatticeL2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_sq_witnessZ_le
    nlinarith [norm_nonneg witnessZ]
  have hfix : ∀ t ≥ 0, dfALSemigroup 1 10 witnessG t witnessZ = witnessZ := by
    intro t ht
    have hd : ∀ s ≥ 0,
        HasDerivWithinAt (fun _ : ℝ ↦ witnessZ) (alField 1 10 witnessG witnessZ)
          (Set.Ici 0) s := fun s _ ↦ by
      rw [alField_witnessG_witnessZ]
      exact hasDerivWithinAt_const s (Set.Ici 0) witnessZ
    exact (eq_dfALSemigroup_of_hasDerivWithinAt zero_le_one (by norm_num : (0 : ℝ) < 10) hd ht).symm
  have hinv :
      Dynamics.Semigroup.IsStrictlyInvariant (dfALSemigroup 1 10 witnessG)
        ({witnessZ} : Set LatticeL2) := by
    rw [Dynamics.Semigroup.isStrictlyInvariant_iff]
    intro t ht
    ext x
    simp [hfix t ht]
  have hsub := hA.subset_of_isStrictlyInvariant (Set.singleton_subset_iff.mpr hz_mem) hinv
  exact hsub rfl

/-- `witnessZ` does not belong to the dfDNLS global attractor `dnlsAttractor 1 10 witnessG`. -/
theorem witnessZ_not_mem_dnlsAttractor :
    witnessZ ∉ dnlsAttractor 1 10 witnessG := by
  intro hmem
  have hzero := dnlsField_eq_zero_of_mem_dnlsAttractor 1 (δ := 10) (r := 1) (by norm_num)
    one_pos witnessG dnlsAsymRadiusSq_witnessG_lt (by norm_num) hmem
  have hdiff := alField_sub_dnlsField_witnessZ_one_ne_zero
  have hsub :
      (alField 1 10 witnessG witnessZ - dnlsField 1 10 witnessG witnessZ) 1 = 0 := by
    have heq : alField 1 10 witnessG witnessZ - dnlsField 1 10 witnessG witnessZ = 0 := by
      rw [alField_witnessG_witnessZ, hzero, sub_zero]
    rw [heq]
    rfl
  exact hdiff hsub

/-- **Non-vacuity and Case-2 refutation witness for Theorem 6.1 (`\label{Theorem:congruence}`)**:
there exist parameters `(μ, γ, δ, R_μ, r, r̃, g, B, K_φ, ε)` satisfying every standing assumption,
Section 4/5 hypothesis (including the Case-1 repairs), and Theorem 6.1 (I)–(III), for which both
attractors exist as genuine compact global attractors, yet `0 < Metric.hausdorffSemidist A_μ A_γ`,
`0 < Metric.hausdorffDist A_μ A_γ`, and `A_μ ≠ A_γ`. -/
theorem nonvacuous_congruence_hypotheses :
    ∃ (μ γ δ R_μ r r_tilde : ℝ) (g : LatticeL2) (B : Set LatticeL2) (K_φ ε : ℝ),
      0 < μ ∧ γ ≠ 0 ∧ 0 < δ ∧ g ≠ 0 ∧ 0 < R_μ ∧ 4 * μ * R_μ ^ 2 < δ ∧
      Summable (fun n : ℤ ↦ ‖g n‖ ^ ((4 : ℝ) / 3)) ∧
      δ ^ 2 < 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) ∧
      0 < r ∧ r < R_μ ∧ alAsymRadiusSq μ δ R_μ g < r ^ 2 ∧
      0 < r_tilde ∧ dnlsAsymRadiusSq δ g < r_tilde ^ 2 ∧
      Dynamics.Semigroup.IsCompactGlobalAttractorOn (dfALSemigroup μ δ g)
        (Metric.closedBall 0 R_μ) (restrictedALAttractor μ δ R_μ g) ∧
      Dynamics.Semigroup.IsCompactGlobalAttractor (dfDNLSSemigroup γ δ g)
        (dnlsAttractor γ δ g) ∧
      B.Nonempty ∧ B ⊆ Metric.ball 0 R_μ ∧
      0 < K_φ ∧ 0 < ε ∧ K_φ * ε ≤ R_μ ∧
      (∀ φ₀ ∈ B, 0 < ‖φ₀‖ ^ 2 ∧ (2 / δ) * ‖g‖ ≤ ‖φ₀‖ ∧ ‖φ₀‖ ≤ K_φ * ε) ∧
      0 < Metric.hausdorffSemidist (restrictedALAttractor μ δ R_μ g) (dnlsAttractor γ δ g) ∧
      0 < Metric.hausdorffDist (restrictedALAttractor μ δ R_μ g) (dnlsAttractor γ δ g) ∧
      restrictedALAttractor μ δ R_μ g ≠ dnlsAttractor γ δ g := by
  let φ₀ : LatticeL2 := singleSite 0 (1 / 2 : ℂ)
  let B : Set LatticeL2 := {φ₀}
  have hφ₀_norm : ‖φ₀‖ = 1 / 2 := by
    rw [norm_singleSite, norm_div, norm_one]
    norm_num
  have hφ₀_mem : φ₀ ∈ Metric.ball (0 : LatticeL2) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hφ₀_norm]
    norm_num
  have hg_cond : (2 / (10 : ℝ)) * ‖witnessG‖ ≤ ‖φ₀‖ := by
    rw [hφ₀_norm]
    have hg_sq := norm_sq_witnessG_le
    nlinarith [norm_nonneg witnessG]
  obtain ⟨hA_al, _, _⟩ := existsUnique_restrictedALAttractor (μ := 1) (δ := 10) (R_μ := 1)
    (r := 3 / 4) zero_le_one (by norm_num) one_pos (by norm_num) (by norm_num)
    alAsymRadiusSq_witnessG_lt (by norm_num)
  obtain ⟨hA_dnls, _, _⟩ := existsUnique_dnlsAttractor (γ := 1) (δ := 10) (r_tilde := 1)
    (by norm_num) witnessG one_pos dnlsAsymRadiusSq_witnessG_lt
  have hA_dnls_ne : (dnlsAttractor 1 10 witnessG).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦
      Dynamics.Semigroup.not_isCompactGlobalAttractor_empty
        (dfDNLSSemigroup 1 10 witnessG) (h ▸ hA_dnls)
  have hsemi_pos :
      0 < Metric.hausdorffSemidist (restrictedALAttractor 1 10 1 witnessG)
        (dnlsAttractor 1 10 witnessG) := by
    have hnonneg := Metric.hausdorffSemidist_nonneg
      (restrictedALAttractor 1 10 1 witnessG) (dnlsAttractor 1 10 witnessG)
    refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
    have hsub := Metric.subset_closure_of_hausdorffSemidist_eq_zero
      hA_al.isCompact.isBounded hA_dnls_ne heq.symm
    rw [hA_dnls.isCompact.isClosed.closure_eq] at hsub
    exact witnessZ_not_mem_dnlsAttractor (hsub witnessZ_mem_restrictedALAttractor)
  have hA_al_ne : (restrictedALAttractor 1 10 1 witnessG).Nonempty :=
    ⟨witnessZ, witnessZ_mem_restrictedALAttractor⟩
  have hed_ne_top :
      Metric.hausdorffEDist (restrictedALAttractor 1 10 1 witnessG)
        (dnlsAttractor 1 10 witnessG) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_al_ne hA_dnls_ne
      hA_al.isCompact.isBounded hA_dnls.isCompact.isBounded
  have hdist_pos :
      0 < Metric.hausdorffDist (restrictedALAttractor 1 10 1 witnessG)
        (dnlsAttractor 1 10 witnessG) :=
    hsemi_pos.trans_le (Metric.hausdorffSemidist_le_hausdorffDist hed_ne_top)
  have hne : restrictedALAttractor 1 10 1 witnessG ≠ dnlsAttractor 1 10 witnessG := by
    intro heq
    exact witnessZ_not_mem_dnlsAttractor (heq ▸ witnessZ_mem_restrictedALAttractor)
  refine ⟨1, 1, 10, 1, 3 / 4, 1, witnessG, B, 1, 1 / 2,
    one_pos, one_ne_zero, by norm_num, witnessG_ne_zero, one_pos, by norm_num,
    summable_witnessG_rpow, forcing_condition_witnessG,
    by norm_num, by norm_num, alAsymRadiusSq_witnessG_lt,
    one_pos, dnlsAsymRadiusSq_witnessG_lt,
    hA_al, hA_dnls,
    ⟨φ₀, Set.mem_singleton φ₀⟩, Set.singleton_subset_iff.mpr hφ₀_mem,
    one_pos, by norm_num, by norm_num, ?_,
    hsemi_pos, hdist_pos, hne⟩
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  refine ⟨by rw [hφ₀_norm]; norm_num, hg_cond, by rw [hφ₀_norm]; norm_num⟩

/-- **Case-2 formal disproof of Theorem 6.1 (`\label{Theorem:congruence}`)**: under all standing,
Section 4/5, and Theorem 6.1 (I)–(III) hypotheses, congruence of `restrictedALAttractor` and
`dnlsAttractor` fails. -/
theorem not_congruence_attractors :
    ¬ ∀ (μ γ δ R_μ r : ℝ) (g : LatticeL2) (B : Set LatticeL2) (K_φ ε : ℝ),
      0 < μ → γ ≠ 0 → 0 < δ → g ≠ 0 → 0 < R_μ → 4 * μ * R_μ ^ 2 < δ →
      Summable (fun n : ℤ ↦ ‖g n‖ ^ ((4 : ℝ) / 3)) →
      δ ^ 2 < 3 * ∑' n : ℤ, ‖g n‖ ^ ((4 : ℝ) / 3) →
      0 < r → r < R_μ → alAsymRadiusSq μ δ R_μ g < r ^ 2 →
      B.Nonempty → B ⊆ Metric.ball 0 R_μ →
      0 < K_φ → 0 < ε → K_φ * ε ≤ R_μ →
      (∀ φ₀ ∈ B, 0 < ‖φ₀‖ ^ 2 ∧ (2 / δ) * ‖g‖ ≤ ‖φ₀‖ ∧ ‖φ₀‖ ≤ K_φ * ε) →
      Metric.hausdorffSemidist (restrictedALAttractor μ δ R_μ g) (dnlsAttractor γ δ g) = 0 := by
  intro hall
  obtain ⟨μ, γ, δ, R_μ, r, _, g, B, K_φ, ε, hμ, hγ, hδ, hg, hR_pos, hR, hsum, hcond,
    hr_pos, hrR, hgr, _, _, _, _, hB_ne, hB_sub, hK, hε, hKε, hφ₀, hsemi_pos, _, _⟩ :=
    nonvacuous_congruence_hypotheses
  have hzero := hall μ γ δ R_μ r g B K_φ ε hμ hγ hδ hg hR_pos hR hsum hcond hr_pos hrR hgr
    hB_ne hB_sub hK hε hKε hφ₀
  linarith

end

end Papers.arxiv_2103_03533
