module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Czornik, Evgenii Makarov, Michal
   Niezabitowski, Svetlana Popova, Vasilii Zaitsev, "Lyapunov spectra behavior for linear
   discrete-time systems under small perturbations", arXiv:2106.14691 (v1),
   https://arxiv.org/abs/2106.14691, DOI: https://doi.org/10.1109/ACCESS.2022.3189566. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LyapunovSpectrum.Perturbation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2106_14691.Splitness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.PNat.Interval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Oscillatory and Time-Invariant Examples for Splitted and Non-Normal Systems

Formalization under standard Lean axioms of the concrete discrete-time linear systems in
Section 7 (``) of Czornik, Makarov, Niezabitowski, Popova, and Zaitsev
(`arXiv:2106.14691v1`), illustrating both a splitted non-normal fundamental system of solutions
(FSS) and a time-invariant spectrally stable system whose non-normal FSSs are never splitted:

1. **Oscillatory trigonometric limits**: $\limsup_{n \to \infty} \sin(\ln n) = 1$ and
   $\liminf_{n \to \infty} \sin(\ln n) = -1$ (`limsup_sin_log_eq_one`,
   `liminf_sin_log_eq_neg_one`).
2. **Oscillatory diagonal system (`Example \ref{ex2}`)**: the diagonal Lyapunov sequence
   `oscDiagSeq` with Lyapunov spectrum $(1, 2)$ (`lyapSpectrum_oscDiagSeq`) admits a non-normal
   FSS `oscNonNormalFSS` with both exponents equal to $2$ (`lyapExp_oscNonNormalFSS`,
   `not_isNormalFSS_oscNonNormalFSS`) that is nonetheless splitted
   (`isSplittedFSS_oscNonNormalFSS`).
3. **Time-invariant diagonal system `diag(1, 2)` (`Example \ref{primer3}`)**: `constDiagOneTwoSeq`
   has Lyapunov spectrum $(0, \ln 2)$ (`lyapSpectrum_constDiagOneTwoSeq`), is spectrally stable
   (`isLyapSpectrumStable_constDiagOneTwoSeq`), and is splitted (`isSplitted_constDiagOneTwoSeq`),
   yet no non-normal FSS of `constDiagOneTwoSeq` is splitted
   (`not_isSplittedFSS_of_not_isNormalFSS_constDiagOneTwoSeq`).

## Main declarations

- `limsup_sin_log_eq_one`, `liminf_sin_log_eq_neg_one`: oscillatory limit identities for
  $\sin(\ln n)$.
- `oscDiagSeq`, `isLyapunovSeq_oscDiagSeq`, `oscDiagFundMatrix`, `transitionMatrix_oscDiagSeq_one`,
  `lyapSpectrum_oscDiagSeq`, `oscNonNormalFSS`, `isFSS_oscNonNormalFSS`,
  `lyapExp_oscNonNormalFSS`, `not_isNormalFSS_oscNonNormalFSS`, `isSplittedFSS_oscNonNormalFSS`:
  oscillatory diagonal example with a splitted non-normal FSS.
- `constDiagOneTwoSeq`, `isLyapunovSeq_constDiagOneTwoSeq`, `lyapSpectrum_constDiagOneTwoSeq`,
  `isLyapSpectrumStable_constDiagOneTwoSeq`, `isSplitted_constDiagOneTwoSeq`,
  `not_isSplittedFSS_of_not_isNormalFSS_constDiagOneTwoSeq`: time-invariant spectrally stable
  splitted example whose non-normal FSSs are never splitted.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.14691v1`), Section 7
(``), lines 1540–1776 (Equations `\eqref{sin1}`–`\eqref{sin2}`, Example `\ref{ex2}`,
and Example `\ref{primer3}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2106_14691

section TrigOscillation

private lemma pnat_val_tendsto_atTop : Tendsto (fun k : ℕ+ ↦ (k : ℕ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, by positivity⟩, fun _ h ↦ (le_max_left b 1).trans h⟩

private lemma pnat_succ_sub_one (n : ℕ+) : ((n + 1 : ℕ+) : ℕ) - 1 = ((n : ℕ) - 1) + 1 := by
  have := n.pos; rw [PNat.add_coe, PNat.val_ofNat]; omega

private lemma tendsto_const_div_pnat_zero (c : ℝ) :
    Tendsto (fun n : ℕ+ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp pnat_val_tendsto_atTop)

private lemma tendsto_sin_log_subseq (θ : ℝ) :
    ∃ n : ℕ → ℕ+, Tendsto n atTop atTop ∧
      Tendsto (fun k : ℕ ↦ Real.sin (Real.log (n k : ℝ))) atTop (𝓝 (Real.sin θ)) := by
  let t : ℕ → ℝ := fun k ↦ Real.exp (θ + (k : ℝ) * (2 * Real.pi))
  let n : ℕ → ℕ+ := fun k ↦ ⟨Nat.floor (t k) + 1, Nat.succ_pos _⟩
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ Real.exp_pos _
  have ht_lt_n : ∀ k : ℕ, t k < (n k : ℝ) := fun k ↦ by
    change t k < ((Nat.floor (t k) + 1 : ℕ) : ℝ); push_cast; exact Nat.lt_floor_add_one (t k)
  have hn_le_t : ∀ k : ℕ, (n k : ℝ) ≤ t k + 1 := fun k ↦ by
    change ((Nat.floor (t k) + 1 : ℕ) : ℝ) ≤ t k + 1
    push_cast; linarith [Nat.floor_le (ht_pos k).le]
  have ht_top : Tendsto t atTop atTop := Real.tendsto_exp_atTop.comp
    (tendsto_const_nhds.add_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos two_pos Real.pi_pos)))
  have hn_top : Tendsto n atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp ht_top (b : ℝ)
    exact ⟨K, fun k hk ↦ by exact_mod_cast (hK k hk).trans (ht_lt_n k).le⟩
  have hratio_tend : Tendsto (fun k : ℕ ↦ (n k : ℝ) / t k) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 + 1 / t k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun k ↦ (one_le_div (ht_pos k)).mpr (ht_lt_n k).le) (fun k ↦ ?_)
    rw [div_le_iff₀ (ht_pos k), add_mul, one_mul, one_div_mul_cancel (ht_pos k).ne']
    exact hn_le_t k
  have hsin_eq : ∀ k : ℕ,
      Real.sin (Real.log (n k : ℝ)) = Real.sin (θ + Real.log ((n k : ℝ) / t k)) := fun k ↦ by
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (n k).pos
    have hlog : Real.log (n k : ℝ) =
        (θ + Real.log ((n k : ℝ) / t k)) + (k : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [(mul_div_cancel₀ (n k : ℝ) (ht_pos k).ne').symm]
      rw [Real.log_mul (ht_pos k).ne' (div_pos hn_pos (ht_pos k)).ne', Real.log_exp]; ring
    rw [hlog]; exact Real.sin_periodic.nat_mul k (θ + Real.log ((n k : ℝ) / t k))
  refine ⟨n, hn_top, ?_⟩
  simp_rw [hsin_eq]
  have hlog0 : Tendsto (fun k : ℕ ↦ Real.log ((n k : ℝ) / t k)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_tend; rwa [Real.log_one] at h
  have hcont : ContinuousAt (fun r : ℝ ↦ Real.sin (θ + r)) 0 :=
    (Real.continuous_sin.comp ((continuous_const (y := θ)).add continuous_id)).continuousAt
  have hres := hcont.tendsto.comp hlog0
  rwa [add_zero] at hres

private lemma clusterPt_of_subseq_tendsto {u : ℕ+ → ℝ} {n : ℕ → ℕ+}
    (hn : Tendsto n atTop atTop) {c : ℝ} (hu : Tendsto (fun k : ℕ ↦ u (n k)) atTop (𝓝 c)) :
    ClusterPt c (Filter.map u atTop) := by
  have hmap : Filter.map (fun k : ℕ ↦ u (n k)) atTop ≤ Filter.map u atTop := by
    change Filter.map (u ∘ n) atTop ≤ Filter.map u atTop
    rw [← Filter.map_map]; exact Filter.map_mono hn
  exact Filter.neBot_of_le (le_inf hu hmap)

private lemma limsup_mul_sin_log {c : ℝ} (hc : 0 ≤ c) :
    Filter.limsup (fun n : ℕ+ ↦ c * Real.sin (Real.log (n : ℝ))) Filter.atTop = c := by
  let u : ℕ+ → ℝ := fun n ↦ c * Real.sin (Real.log (n : ℝ))
  have hle : ∀ n : ℕ+, u n ≤ c := fun n ↦
    (mul_le_mul_of_nonneg_left (Real.sin_le_one _) hc).trans_eq (mul_one c)
  have hge : ∀ n : ℕ+, -c ≤ u n := fun n ↦ by
    nlinarith [Real.neg_one_le_sin (Real.log (n : ℝ)), hc]
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) u :=
    ⟨c, eventually_map.mpr (Eventually.of_forall hle)⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨-c, eventually_map.mpr (Eventually.of_forall hge)⟩
  have hupper : Filter.limsup u atTop ≤ c :=
    Filter.limsup_le_of_le hu_ge.isCoboundedUnder_le (Eventually.of_forall hle)
  obtain ⟨n, hn, hu⟩ := tendsto_sin_log_subseq (Real.pi / 2)
  rw [Real.sin_pi_div_two] at hu
  exact le_antisymm hupper ((clusterPt_of_subseq_tendsto hn
    (by simpa [u] using (tendsto_const_nhds (x := c)).mul hu)).le_limsSup hu_le)

/-- Upper limit identity $\limsup_{n \to \infty} \sin(\ln n) = 1$. -/
theorem limsup_sin_log_eq_one :
    Filter.limsup (fun n : ℕ+ ↦ Real.sin (Real.log (n : ℝ))) Filter.atTop = 1 := by
  simpa using limsup_mul_sin_log zero_le_one

/-- Lower limit identity $\liminf_{n \to \infty} \sin(\ln n) = -1$. -/
theorem liminf_sin_log_eq_neg_one :
    Filter.liminf (fun n : ℕ+ ↦ Real.sin (Real.log (n : ℝ))) Filter.atTop = -1 := by
  let u : ℕ+ → ℝ := fun n ↦ Real.sin (Real.log (n : ℝ))
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) u :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ Real.sin_le_one _)⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨-1, eventually_map.mpr (Eventually.of_forall fun n ↦ Real.neg_one_le_sin _)⟩
  have hlower : -1 ≤ Filter.liminf u atTop :=
    Filter.le_liminf_of_le hu_le.isCoboundedUnder_ge
      (Eventually.of_forall fun n ↦ Real.neg_one_le_sin _)
  obtain ⟨n, hn, hu⟩ := tendsto_sin_log_subseq (-(Real.pi / 2))
  rw [Real.sin_neg, Real.sin_pi_div_two] at hu
  exact le_antisymm ((clusterPt_of_subseq_tendsto hn hu).limsInf_le hu_ge) hlower

end TrigOscillation

section OscillatoryDiagonalExample

/-- Oscillatory $2 \times 2$ diagonal matrix sequence
$\mathrm{diag}(\exp(n\sin\ln n - (n+1)\sin\ln(n+1)), \exp(2((n+1)\sin\ln(n+1) - n\sin\ln n)))$. -/
noncomputable def oscDiagSeq : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun n ↦ Matrix.diagonal
    ![Real.exp ((n : ℝ) * Real.sin (Real.log (n : ℝ)) -
        ((n + 1 : ℕ+) : ℝ) * Real.sin (Real.log ((n + 1 : ℕ+) : ℝ))),
      Real.exp (2 * (((n + 1 : ℕ+) : ℝ) * Real.sin (Real.log ((n + 1 : ℕ+) : ℝ)) -
        (n : ℝ) * Real.sin (Real.log (n : ℝ))))]

/-- Definitional unfolding of `oscDiagSeq`. -/
lemma oscDiagSeq_def :
    oscDiagSeq = fun n : ℕ+ ↦ Matrix.diagonal
      ![Real.exp ((n : ℝ) * Real.sin (Real.log (n : ℝ)) -
          ((n + 1 : ℕ+) : ℝ) * Real.sin (Real.log ((n + 1 : ℕ+) : ℝ))),
        Real.exp (2 * (((n + 1 : ℕ+) : ℝ) * Real.sin (Real.log ((n + 1 : ℕ+) : ℝ)) -
          (n : ℝ) * Real.sin (Real.log (n : ℝ))))] := rfl

/-- Evaluation of `oscDiagSeq` at time `n : ℕ+`. -/
@[simp] theorem oscDiagSeq_apply (n : ℕ+) :
    oscDiagSeq n = Matrix.diagonal
      ![Real.exp ((n : ℝ) * Real.sin (Real.log (n : ℝ)) -
          ((n + 1 : ℕ+) : ℝ) * Real.sin (Real.log ((n + 1 : ℕ+) : ℝ))),
        Real.exp (2 * (((n + 1 : ℕ+) : ℝ) * Real.sin (Real.log ((n + 1 : ℕ+) : ℝ)) -
          (n : ℝ) * Real.sin (Real.log (n : ℝ))))] := rfl

private lemma abs_sin_add_cos_le_sqrt_two (θ : ℝ) :
    |Real.sin θ + Real.cos θ| ≤ Real.sqrt 2 := by
  refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
  rw [sq_abs, Real.sq_sqrt (by norm_num)]
  have h1 : (Real.sin θ + Real.cos θ) ^ 2 =
      Real.sin θ ^ 2 + Real.cos θ ^ 2 + 2 * Real.sin θ * Real.cos θ := by ring
  linarith [two_mul_le_add_sq (Real.sin θ) (Real.cos θ), Real.sin_sq_add_cos_sq θ]

private lemma abs_osc_phase_diff_le (n : ℕ+) :
    |((n + 1 : ℕ+) : ℝ) * Real.sin (Real.log ((n + 1 : ℕ+) : ℝ)) -
      (n : ℝ) * Real.sin (Real.log (n : ℝ))| ≤ Real.sqrt 2 := by
  let f : ℝ → ℝ := fun t ↦ t * Real.sin (Real.log t)
  let f' : ℝ → ℝ := fun t ↦ Real.sin (Real.log t) + Real.cos (Real.log t)
  let a : ℝ := (n : ℝ); let b : ℝ := ((n + 1 : ℕ+) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr n.pos
  have hab : a < b := by dsimp [a, b]; push_cast; linarith
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    continuousOn_id.mul (Real.continuous_sin.comp_continuousOn
      (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (ha_pos.trans_le ht.1)))
  have hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t := fun t ht ↦ by
    have ht_ne : t ≠ 0 := ne_of_gt (ha_pos.trans ht.1)
    have hmul := (hasDerivAt_id t).mul
      ((Real.hasDerivAt_sin (Real.log t)).comp t (Real.hasDerivAt_log ht_ne))
    have hsimp : 1 * Real.sin (Real.log t) + t * (Real.cos (Real.log t) * t⁻¹) = f' t := by
      dsimp [f']; field_simp
    exact hsimp ▸ hmul
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hab hf_cont hf_deriv
  have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
  rw [hba, div_one] at hc
  change |f b - f a| ≤ Real.sqrt 2
  rw [← hc]; exact abs_sin_add_cos_le_sqrt_two (Real.log c)

private lemma inv_diagonal_eq {s : ℕ} (d : Fin s → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.diagonal_mul_diagonal]; simp [mul_inv_cancel₀ (hd _), Matrix.diagonal_one])

/-- The oscillatory diagonal matrix sequence `oscDiagSeq` is a Lyapunov sequence. -/
theorem isLyapunovSeq_oscDiagSeq : Dynamics.IsLyapunovSeq oscDiagSeq := by
  let d : ℕ+ → Fin 2 → ℝ := fun n ↦
    ![Real.exp ((n : ℝ) * Real.sin (Real.log (n : ℝ)) -
        ((n + 1 : ℕ+) : ℝ) * Real.sin (Real.log ((n + 1 : ℕ+) : ℝ))),
      Real.exp (2 * (((n + 1 : ℕ+) : ℝ) * Real.sin (Real.log ((n + 1 : ℕ+) : ℝ)) -
        (n : ℝ) * Real.sin (Real.log (n : ℝ))))]
  have hne : ∀ (n : ℕ+) (i : Fin 2), d n i ≠ 0 := fun n i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> exact (Real.exp_pos _).ne'
  have hunit : ∀ n : ℕ+, IsUnit (oscDiagSeq n) := fun n ↦
    (oscDiagSeq n).isUnit_iff_isUnit_det.mpr
      (by rw [oscDiagSeq_apply, Matrix.det_diagonal]
          exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne n i))
  refine ⟨hunit, ⟨Real.exp (2 * Real.sqrt 2), ?_⟩, ⟨Real.exp (2 * Real.sqrt 2), ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    dsimp only; rw [oscDiagSeq_apply, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i ↦ ?_
    have hdiff := abs_le.mp (abs_osc_phase_diff_le n)
    have hsqrt : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith)
  · rintro _ ⟨n, rfl⟩
    dsimp only; rw [oscDiagSeq_apply, inv_diagonal_eq _ (hne n), Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i ↦ ?_
    have hdiff := abs_le.mp (abs_osc_phase_diff_le n)
    have hsqrt : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> dsimp only [d]
    · rw [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.exp_pos _)),
        ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)

/-- Fundamental matrix $\Phi(n, 1) = \mathrm{diag}(\exp(-n\sin\ln n), \exp(2n\sin\ln n))$ of
`oscDiagSeq`. -/
noncomputable def oscDiagFundMatrix (n : ℕ+) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.exp (-(n : ℝ) * Real.sin (Real.log (n : ℝ))),
    Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))]

/-- Definitional unfolding of `oscDiagFundMatrix`. -/
lemma oscDiagFundMatrix_def (n : ℕ+) :
    oscDiagFundMatrix n = Matrix.diagonal ![Real.exp (-(n : ℝ) * Real.sin (Real.log (n : ℝ))),
      Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))] := rfl

/-- Evaluation of `oscDiagFundMatrix` at time `n : ℕ+`. -/
@[simp] theorem oscDiagFundMatrix_apply (n : ℕ+) :
    oscDiagFundMatrix n = Matrix.diagonal ![Real.exp (-(n : ℝ) * Real.sin (Real.log (n : ℝ))),
      Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))] := rfl

/-- Explicit formula for the transition matrix `Dynamics.transitionMatrix oscDiagSeq n 1`. -/
theorem transitionMatrix_oscDiagSeq_one (n : ℕ+) :
    Dynamics.transitionMatrix oscDiagSeq n 1 = oscDiagFundMatrix n := by
  induction n using PNat.recOn with
  | one =>
    rw [Dynamics.transitionMatrix_self, oscDiagFundMatrix_apply]; ext i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp
  | succ n ih =>
    rw [Dynamics.transitionMatrix_succ_left isLyapunovSeq_oscDiagSeq.1 n 1, ih,
      oscDiagSeq_apply, oscDiagFundMatrix_apply, oscDiagFundMatrix_apply,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [Matrix.cons_val_zero, ← Real.exp_add]; congr 1; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← Real.exp_add]; congr 1; ring

private lemma norm_toLp_two (a b : ℝ) :
    ‖WithLp.toLp 2 ![a, b]‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toLp_two (a b c d : ℝ) :
    ⟪WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![c, d]⟫ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma limsup_neg_sin_log_eq_one :
    Filter.limsup (fun n : ℕ+ ↦ -Real.sin (Real.log (n : ℝ))) Filter.atTop = 1 := by
  let u : ℕ+ → ℝ := fun n ↦ -Real.sin (Real.log (n : ℝ))
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) u := ⟨1, eventually_map.mpr
    (Eventually.of_forall fun n ↦ by linarith [Real.neg_one_le_sin (Real.log (n : ℝ))])⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) u := ⟨-1, eventually_map.mpr
    (Eventually.of_forall fun n ↦ by linarith [Real.sin_le_one (Real.log (n : ℝ))])⟩
  have hupper : Filter.limsup u atTop ≤ 1 := Filter.limsup_le_of_le hu_ge.isCoboundedUnder_le
    (Eventually.of_forall fun n ↦ by linarith [Real.neg_one_le_sin (Real.log (n : ℝ))])
  obtain ⟨n, hn, hu⟩ := tendsto_sin_log_subseq (-(Real.pi / 2))
  rw [Real.sin_neg, Real.sin_pi_div_two] at hu
  exact le_antisymm hupper ((clusterPt_of_subseq_tendsto hn
    (by simpa [u] using hu.neg)).le_limsSup hu_le)

private noncomputable def oscNormalFSS : Fin 2 → ℕ+ → EuclideanSpace ℝ (Fin 2) :=
  ![fun n : ℕ+ ↦ WithLp.toLp 2 ![Real.exp (-(n : ℝ) * Real.sin (Real.log (n : ℝ))), 0],
    fun n : ℕ+ ↦ WithLp.toLp 2 ![0, Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))]]

private lemma isFSS_oscNormalFSS : Dynamics.IsFSS oscDiagSeq oscNormalFSS := by
  have hsol : ∀ i, Dynamics.IsLinearDiscreteSol oscDiagSeq (oscNormalFSS i) := fun i n ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · ext k; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · simp only [oscNormalFSS, Matrix.cons_val_zero, oscDiagSeq_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp, ← Real.exp_add]
        congr 1; ring
      · simp [oscNormalFSS, oscDiagSeq_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
    · ext k; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · simp [oscNormalFSS, oscDiagSeq_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      · simp only [oscNormalFSS, Matrix.cons_val_one, Matrix.cons_val_zero, oscDiagSeq_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp,
          ← Real.exp_add]
        congr 1; ring
  refine (Dynamics.isFSS_iff_linearIndependent_at isLyapunovSeq_oscDiagSeq.1 hsol 1).mpr
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_)
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hc
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simpa [oscNormalFSS] using hi

private lemma lyapExp_oscNormalFSS_zero : Dynamics.lyapExp (oscNormalFSS 0) = 1 := by
  have hexp : ∀ n : ℕ+,
      Real.log ‖oscNormalFSS 0 n‖ / (n : ℝ) = -Real.sin (Real.log (n : ℝ)) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    dsimp only [oscNormalFSS]
    rw [Matrix.cons_val_zero, norm_toLp_two, sq_eq_zero_iff.mpr rfl, add_zero,
      Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp]; field_simp
  rw [Dynamics.lyapExp_def]; simp_rw [hexp]; exact limsup_neg_sin_log_eq_one

private lemma lyapExp_oscNormalFSS_one : Dynamics.lyapExp (oscNormalFSS 1) = 2 := by
  have hexp : ∀ n : ℕ+,
      Real.log ‖oscNormalFSS 1 n‖ / (n : ℝ) = 2 * Real.sin (Real.log (n : ℝ)) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    dsimp only [oscNormalFSS]
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, norm_toLp_two, sq_eq_zero_iff.mpr rfl,
      zero_add, Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp]; field_simp
  rw [Dynamics.lyapExp_def]; simp_rw [hexp]; exact limsup_mul_sin_log (by norm_num)

/-- The Lyapunov spectrum of `oscDiagSeq` is `(1, 2)`. -/
theorem lyapSpectrum_oscDiagSeq : (Dynamics.lyapSpectrum oscDiagSeq).1 = ![1, 2] := by
  have hne : Pairwise fun i j : Fin 2 ↦
      Dynamics.lyapExp (oscNormalFSS i) ≠ Dynamics.lyapExp (oscNormalFSS j) := fun i j hij ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      first | exact absurd rfl hij |
        (rw [lyapExp_oscNormalFSS_zero, lyapExp_oscNormalFSS_one]; norm_num)
  have hnorm : Dynamics.IsNormalFSS oscDiagSeq oscNormalFSS :=
    Dynamics.isNormalFSS_of_pairwise_ne isLyapunovSeq_oscDiagSeq isFSS_oscNormalFSS hne
  have hmono : Monotone fun i : Fin 2 ↦ Dynamics.lyapExp (oscNormalFSS i) := fun i j hij ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      first | exact le_rfl | exact absurd hij (by decide) |
        (dsimp only; rw [lyapExp_oscNormalFSS_zero, lyapExp_oscNormalFSS_one]; norm_num)
  rw [Dynamics.lyapSpectrum_eq_of_isNormalFSS isLyapunovSeq_oscDiagSeq isFSS_oscNormalFSS
    hnorm hmono]
  ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp [lyapExp_oscNormalFSS_zero, lyapExp_oscNormalFSS_one]

/-- Non-normal fundamental system of solutions `oscNonNormalFSS` for `oscDiagSeq`, defined by
$x_1(n) = (\exp(-n\sin\ln n), \exp(2n\sin\ln n))^\top$ and
$x_2(n) = (0, \exp(2n\sin\ln n))^\top$. -/
noncomputable def oscNonNormalFSS : Fin 2 → ℕ+ → EuclideanSpace ℝ (Fin 2) :=
  ![fun n : ℕ+ ↦ WithLp.toLp 2 ![Real.exp (-(n : ℝ) * Real.sin (Real.log (n : ℝ))),
      Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))],
    fun n : ℕ+ ↦ WithLp.toLp 2 ![0, Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))]]

/-- Definitional unfolding of `oscNonNormalFSS`. -/
lemma oscNonNormalFSS_def :
    oscNonNormalFSS =
      ![fun n : ℕ+ ↦ WithLp.toLp 2 ![Real.exp (-(n : ℝ) * Real.sin (Real.log (n : ℝ))),
          Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))],
        fun n : ℕ+ ↦ WithLp.toLp 2 ![0, Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))]] :=
  rfl

/-- Evaluation of the first solution `oscNonNormalFSS 0` at time `n : ℕ+`. -/
@[simp] theorem oscNonNormalFSS_zero (n : ℕ+) :
    oscNonNormalFSS 0 n = WithLp.toLp 2 ![Real.exp (-(n : ℝ) * Real.sin (Real.log (n : ℝ))),
      Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))] := rfl

/-- Evaluation of the second solution `oscNonNormalFSS 1` at time `n : ℕ+`. -/
@[simp] theorem oscNonNormalFSS_one (n : ℕ+) :
    oscNonNormalFSS 1 n =
      WithLp.toLp 2 ![0, Real.exp (2 * (n : ℝ) * Real.sin (Real.log (n : ℝ)))] := rfl

private lemma oscNonNormalFSS_zero_eq_add :
    oscNonNormalFSS 0 = oscNormalFSS 0 + oscNormalFSS 1 := by
  ext n k
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp [oscNonNormalFSS, oscNormalFSS]

private lemma oscNonNormalFSS_one_eq : oscNonNormalFSS 1 = oscNormalFSS 1 := rfl

/-- The family `oscNonNormalFSS` is a fundamental system of solutions of `oscDiagSeq`. -/
theorem isFSS_oscNonNormalFSS : Dynamics.IsFSS oscDiagSeq oscNonNormalFSS := by
  have hsol : ∀ i, Dynamics.IsLinearDiscreteSol oscDiagSeq (oscNonNormalFSS i) := fun i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact oscNonNormalFSS_zero_eq_add ▸
        Dynamics.isLinearDiscreteSol_add (isFSS_oscNormalFSS.1 0) (isFSS_oscNormalFSS.1 1)
    · exact isFSS_oscNormalFSS.1 1
  refine (Dynamics.isFSS_iff_linearIndependent_at isLyapunovSeq_oscDiagSeq.1 hsol 1).mpr
    (Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    oscNonNormalFSS_zero, oscNonNormalFSS_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    PNat.val_ofNat, Nat.cast_one, Real.log_one, Real.sin_zero, mul_zero, Real.exp_zero, mul_one,
    add_zero] at h0 h1
  intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> [exact h0; linarith]

/-- Both solutions in `oscNonNormalFSS` have upper Lyapunov exponent equal to `2`. -/
theorem lyapExp_oscNonNormalFSS :
    Dynamics.lyapExp (oscNonNormalFSS 0) = 2 ∧ Dynamics.lyapExp (oscNonNormalFSS 1) = 2 := by
  have hne : Dynamics.lyapExp (oscNormalFSS 0) ≠ Dynamics.lyapExp (oscNormalFSS 1) := by
    rw [lyapExp_oscNormalFSS_zero, lyapExp_oscNormalFSS_one]; norm_num
  have h0 : Dynamics.lyapExp (oscNonNormalFSS 0) = 2 := by
    rw [oscNonNormalFSS_zero_eq_add,
      Dynamics.lyapExp_add_eq_max_of_ne isLyapunovSeq_oscDiagSeq (isFSS_oscNormalFSS.1 0)
        (isFSS_oscNormalFSS.1 1) (isFSS_oscNormalFSS.2.ne_zero 0)
        (isFSS_oscNormalFSS.2.ne_zero 1) hne,
      lyapExp_oscNormalFSS_zero, lyapExp_oscNormalFSS_one]; norm_num
  exact ⟨h0, lyapExp_oscNormalFSS_one⟩

/-- The fundamental system `oscNonNormalFSS` is not normal. -/
theorem not_isNormalFSS_oscNonNormalFSS :
    ¬ Dynamics.IsNormalFSS oscDiagSeq oscNonNormalFSS := fun hnorm ↦ by
  have hspec := Dynamics.lyapSpectrum_eq_sort_of_isNormalFSS isLyapunovSeq_oscDiagSeq
    isFSS_oscNonNormalFSS hnorm
  have h0 : (Dynamics.lyapSpectrum oscDiagSeq).1 0 = 1 := by rw [lyapSpectrum_oscDiagSeq]; rfl
  have h0' : (Dynamics.lyapSpectrum oscDiagSeq).1 0 = 2 := by
    rw [hspec]; dsimp only [Function.comp_def]
    rcases Fin.exists_fin_two.mp ⟨Tuple.sort (fun i ↦ Dynamics.lyapExp (oscNonNormalFSS i)) 0,
      rfl⟩ with h | h <;> rw [h] <;> simp [lyapExp_oscNonNormalFSS.1, lyapExp_oscNonNormalFSS.2]
  linarith

private lemma angle_cos_le_of_nonneg {θ γ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    (hγ0 : 0 ≤ γ) (hγpi : γ ≤ Real.pi / 2) (hcos : Real.cos θ ≤ Real.cos γ) :
    γ ≤ θ :=
  (Real.strictAntiOn_cos.le_iff_ge ⟨hθ0, by linarith [Real.pi_pos]⟩
    ⟨hγ0, by linarith [Real.pi_pos]⟩).mp hcos

private lemma fssSpanExcept_fin2 {Φ : Fin 2 → ℕ+ → EuclideanSpace ℝ (Fin 2)}
    {i : Fin 2} (j : Fin 2) (hij : i ≠ j) (n : ℕ+) :
    fssSpanExcept Φ i n = Submodule.span ℝ {Φ j n} := by
  rw [fssSpanExcept_def]; congr 1; ext x
  simp only [Set.mem_range, Subtype.exists, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk, hx⟩ ↦ ?_, fun hx ↦ ⟨j, hij.symm, hx.symm⟩⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
    first | exact absurd rfl hij | exact absurd rfl hk | exact hx.symm

private lemma fssAngle_oscNonNormalFSS_ge (j : Fin 2) (n : ℕ+)
    (hsin : Real.sin (Real.log (n : ℝ)) ≤ 0) :
    Real.arccos (4 / 5) ≤ fssAngle oscNonNormalFSS j n := by
  have hγ_pos : 0 < Real.arccos (4 / 5) := Real.arccos_pos.mpr (by norm_num)
  have hγ_le : Real.arccos (4 / 5) ≤ Real.pi / 2 :=
    (Real.arccos_lt_pi_div_two.mpr (by norm_num)).le
  have hp_ne : oscNonNormalFSS 0 n ≠ 0 :=
    ((Dynamics.isFSS_iff_linearIndependent_at isLyapunovSeq_oscDiagSeq.1
      isFSS_oscNonNormalFSS.1 n).mp isFSS_oscNonNormalFSS).ne_zero 0
  have hq_ne : oscNonNormalFSS 1 n ≠ 0 :=
    ((Dynamics.isFSS_iff_linearIndependent_at isLyapunovSeq_oscDiagSeq.1
      isFSS_oscNonNormalFSS.1 n).mp isFSS_oscNonNormalFSS).ne_zero 1
  have hV1 : Submodule.span ℝ ({oscNonNormalFSS 1 n} : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨oscNonNormalFSS 1 n, Submodule.subset_span rfl, hq_ne⟩
  have hspan_eq : fssAngle oscNonNormalFSS j n =
      InnerProductGeometry.subspaceAngle (oscNonNormalFSS 0 n)
        (Submodule.span ℝ {oscNonNormalFSS 1 n}) := by
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [fssAngle_def, fssSpanExcept_fin2 1 (by decide) n]
    · rw [fssAngle_def, fssSpanExcept_fin2 0 (by decide) n]
      have hV0 : Submodule.span ℝ ({oscNonNormalFSS 0 n} : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊥ :=
        (Submodule.ne_bot_iff _).mpr ⟨oscNonNormalFSS 0 n, Submodule.subset_span rfl, hp_ne⟩
      have hcos_eq : Real.cos (InnerProductGeometry.subspaceAngle (oscNonNormalFSS 1 n)
            (Submodule.span ℝ {oscNonNormalFSS 0 n})) =
          Real.cos (InnerProductGeometry.subspaceAngle (oscNonNormalFSS 0 n)
            (Submodule.span ℝ {oscNonNormalFSS 1 n})) := by
        rw [InnerProductGeometry.cos_subspaceAngle_span_singleton hq_ne hp_ne,
          InnerProductGeometry.cos_subspaceAngle_span_singleton hp_ne hq_ne,
          real_inner_comm, mul_comm ‖oscNonNormalFSS 1 n‖]
      exact le_antisymm
        (angle_cos_le_of_nonneg (InnerProductGeometry.subspaceAngle_nonneg _ _)
          (InnerProductGeometry.subspaceAngle_le_pi_div_two hV1)
          (InnerProductGeometry.subspaceAngle_nonneg _ _)
          (InnerProductGeometry.subspaceAngle_le_pi_div_two hV0) hcos_eq.ge)
        (angle_cos_le_of_nonneg (InnerProductGeometry.subspaceAngle_nonneg _ _)
          (InnerProductGeometry.subspaceAngle_le_pi_div_two hV0)
          (InnerProductGeometry.subspaceAngle_nonneg _ _)
          (InnerProductGeometry.subspaceAngle_le_pi_div_two hV1) hcos_eq.le)
  rw [hspan_eq]
  refine angle_cos_le_of_nonneg (InnerProductGeometry.subspaceAngle_nonneg _ _)
    (InnerProductGeometry.subspaceAngle_le_pi_div_two hV1) hγ_pos.le hγ_le ?_
  rw [Real.cos_arccos (by norm_num) (by norm_num),
    InnerProductGeometry.cos_subspaceAngle_span_singleton hp_ne hq_ne]
  let f : ℝ := (n : ℝ) * Real.sin (Real.log (n : ℝ))
  have hf_nonpos : f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hsin
  have hexp6 : (9 : ℝ) / 16 ≤ Real.exp (-6 * f) :=
    (by norm_num : (9 : ℝ) / 16 ≤ 1).trans (Real.one_le_exp (by linarith))
  have hinner : ⟪oscNonNormalFSS 0 n, oscNonNormalFSS 1 n⟫ = Real.exp (4 * f) := by
    rw [oscNonNormalFSS_zero, oscNonNormalFSS_one, inner_toLp_two, mul_zero, zero_add,
      ← Real.exp_add]; congr 1; dsimp [f]; ring
  have hp_sq : ‖oscNonNormalFSS 0 n‖ ^ 2 = Real.exp (-2 * f) + Real.exp (4 * f) := by
    rw [oscNonNormalFSS_zero, norm_toLp_two, Real.sq_sqrt (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1 <;> congr 1 <;> dsimp [f] <;> ring
  have hq_sq : ‖oscNonNormalFSS 1 n‖ ^ 2 = Real.exp (4 * f) := by
    rw [oscNonNormalFSS_one, norm_toLp_two, sq_eq_zero_iff.mpr rfl, zero_add,
      Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]; congr 1; dsimp [f]; ring
  have hcos_sq :
      (|⟪oscNonNormalFSS 0 n, oscNonNormalFSS 1 n⟫| /
        (‖oscNonNormalFSS 0 n‖ * ‖oscNonNormalFSS 1 n‖)) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, sq_abs, hinner, hp_sq, hq_sq]
    have hexp4_pos : 0 < Real.exp (4 * f) := Real.exp_pos _
    have hden_pos : 0 < (Real.exp (-2 * f) + Real.exp (4 * f)) * Real.exp (4 * f) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hsplit : Real.exp (-2 * f) = Real.exp (-6 * f) * Real.exp (4 * f) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp8 : Real.exp (4 * f) ^ 2 = Real.exp (4 * f) * Real.exp (4 * f) := sq _
    nlinarith
  exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hcos_sq

private lemma exists_strictMono_tendsto_limsup {u : ℕ+ → ℝ} {a b : ℝ}
    (hbound : ∀ n : ℕ+, a ≤ u n ∧ u n ≤ b) :
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧
      Tendsto (fun n : ℕ+ ↦ u (φ n)) atTop (𝓝 (Filter.limsup u atTop)) := by
  classical
  set L : ℝ := Filter.limsup u atTop
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) u :=
    ⟨b, eventually_map.mpr (Eventually.of_forall fun n ↦ (hbound n).2)⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨a, eventually_map.mpr (Eventually.of_forall fun n ↦ (hbound n).1)⟩
  have hstep : ∀ (n : ℕ) (cur : ℕ+),
      ∃ j : ℕ+, cur + 1 ≤ j ∧ |u j - L| < 1 / ((n : ℝ) + 1) := fun n cur ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    have hfr : ∃ᶠ j in atTop, |u j - L| < 1 / ((n : ℝ) + 1) :=
      ((frequently_lt_of_lt_limsup (u := u) hu_ge.isCoboundedUnder_le
        (sub_lt_self L hε)).and_eventually
        (eventually_lt_of_limsup_lt (u := u) (lt_add_of_pos_right L hε) hu_le)).mono
        fun _ ⟨h1, h2⟩ ↦ abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    exact (hfr.and_eventually (eventually_ge_atTop (cur + 1))).exists.elim
      fun j ⟨habs, hj⟩ ↦ ⟨j, hj, habs⟩
  let ψ : ℕ → ℕ+ := Nat.rec (Classical.choose (hstep 0 1))
    fun n prev ↦ Classical.choose (hstep (n + 1) prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (by change (ψ n : ℕ) < (ψ n : ℕ) + 1; omega)
      (Classical.choose_spec (hstep (n + 1) (ψ n))).1
  refine ⟨fun n ↦ ψ ((n : ℕ) - 1), hψ_mono.comp fun x y hxy ↦ by
      have := x.pos; have : (x : ℕ) < (y : ℕ) := hxy; omega,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
  have hn' : N + 1 ≤ (n : ℕ) := hn
  have hdiv_le : 1 / ((((n : ℕ) - 1 : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
      (by exact_mod_cast (by omega : N + 1 ≤ (n : ℕ) - 1 + 1))
  have hub : |u (ψ ((n : ℕ) - 1)) - L| < 1 / ((((n : ℕ) - 1 : ℕ) : ℝ) + 1) := by
    cases h : (n : ℕ) - 1 with
    | zero => exact (Classical.choose_spec (hstep 0 1)).2
    | succ m => exact (Classical.choose_spec (hstep (m + 1) (ψ m))).2
  rw [Real.dist_eq]; exact hub.trans (hdiv_le.trans_lt hN)

private lemma strictMono_pnat_top {k : ℕ+ → ℕ+} (hk : StrictMono k) : Tendsto k atTop atTop := by
  have hle : ∀ n : ℕ+, (n : ℕ) ≤ (k n : ℕ) := fun n ↦ by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (n : ℕ) = m + 1 := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
    induction m generalizing n with
    | zero => rw [hm]; exact (k n).pos
    | succ m ih =>
      let n' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      have hn' : (n' : ℕ) = m + 1 := rfl
      have hkn : (k n' : ℕ) < (k n : ℕ) := hk (by change (n' : ℕ) < (n : ℕ); omega)
      have ih' := ih n' hn'; omega
  exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (hle n)⟩

private lemma card_Icc_pnat_self (m : ℕ+) : (Finset.Icc (1 : ℕ+) m).card = (m : ℕ) := by
  rw [← (by simp : (Finset.Icc (1 : ℕ) (m : ℕ)).card = (m : ℕ))]
  exact Finset.card_bij (fun j _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨j.pos, (Finset.mem_Icc.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun n hn ↦ ⟨⟨n, (Finset.mem_Icc.mp hn).1⟩, Finset.mem_Icc.mpr
      ⟨Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hn).1,
       Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hn).2⟩, rfl⟩)

/-- The non-normal fundamental system of solutions `oscNonNormalFSS` is splitted. -/
theorem isSplittedFSS_oscNonNormalFSS : IsSplittedFSS oscNonNormalFSS := by
  classical
  refine ⟨1, fun j ↦ ?_⟩
  let γ : ℝ := Real.arccos (4 / 5)
  have hγ_mem : γ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr (by norm_num), (Real.arccos_lt_pi_div_two.mpr (by norm_num)).le⟩
  let t : ℕ+ → ℝ := fun k ↦ Real.exp ((2 * (k : ℝ) + 1 / 2) * Real.pi)
  let m : ℕ+ → ℕ+ := fun k ↦ ⟨Nat.floor (t k) + 1, Nat.succ_pos _⟩
  have ht_pos : ∀ k : ℕ+, 0 < t k := fun k ↦ Real.exp_pos _
  have ht_lt_m : ∀ k : ℕ+, t k < (m k : ℝ) := fun k ↦ by
    change t k < ((Nat.floor (t k) + 1 : ℕ) : ℝ); push_cast; exact Nat.lt_floor_add_one (t k)
  have hm_le_t : ∀ k : ℕ+, (m k : ℝ) ≤ t k + 1 := fun k ↦ by
    change ((Nat.floor (t k) + 1 : ℕ) : ℝ) ≤ t k + 1
    push_cast; linarith [Nat.floor_le (ht_pos k).le]
  have hm_mono : StrictMono m := fun k₁ k₂ hk ↦ by
    have hk_r : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk
    have ht_gt1 : 1 < t k₁ := Real.one_lt_exp_iff.mpr (by positivity)
    have hexp2pi : (2 : ℝ) ≤ Real.exp (2 * Real.pi) := by
      linarith [Real.add_one_le_exp (2 * Real.pi), Real.two_le_pi]
    have hgap : t k₁ + 1 < t k₂ := by
      have hmul : t k₂ = t k₁ * Real.exp (2 * ((k₂ : ℝ) - (k₁ : ℝ)) * Real.pi) := by
        dsimp [t]; rw [← Real.exp_add]; congr 1; ring
      have hge2 : 2 ≤ Real.exp (2 * ((k₂ : ℝ) - (k₁ : ℝ)) * Real.pi) :=
        hexp2pi.trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
      have h2t : 2 * t k₁ ≤ t k₁ * Real.exp (2 * ((k₂ : ℝ) - (k₁ : ℝ)) * Real.pi) := by
        nlinarith [ht_pos k₁]
      rw [hmul]; linarith
    have hfl1 : (Nat.floor (t k₁) : ℝ) ≤ t k₁ := Nat.floor_le (ht_pos k₁).le
    have hfl2 : t k₂ - 1 < (Nat.floor (t k₂) : ℝ) := by linarith [Nat.lt_floor_add_one (t k₂)]
    have hlt_r : (Nat.floor (t k₁) : ℝ) + 1 < (Nat.floor (t k₂) : ℝ) + 1 := by linarith
    exact_mod_cast hlt_r
  have hm_top : Tendsto (fun k : ℕ+ ↦ (m k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (pnat_val_tendsto_atTop.comp (strictMono_pnat_top hm_mono))
  have ht_top : Tendsto t atTop atTop := by
    refine Real.tendsto_exp_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ?_)
    refine ⟨⟨Nat.ceil (max 0 (b / (2 * Real.pi))) + 1, Nat.succ_pos _⟩, fun k hk ↦ ?_⟩
    have hkb : b / (2 * Real.pi) ≤ (k : ℝ) :=
      (le_max_right 0 _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hk))
    have h2kpi : b ≤ (k : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ (mul_pos two_pos Real.pi_pos)).mp hkb
    linarith [Real.pi_pos]
  have hsin_m : Tendsto (fun k : ℕ+ ↦ Real.sin (Real.log (m k : ℝ))) atTop (𝓝 1) := by
    have hratio : Tendsto (fun k : ℕ+ ↦ (m k : ℝ) / t k) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ+ ↦ 1 + 1 / t k) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun k ↦ (one_le_div (ht_pos k)).mpr (ht_lt_m k).le) (fun k ↦ ?_)
      rw [div_le_iff₀ (ht_pos k), add_mul, one_mul, one_div_mul_cancel (ht_pos k).ne']
      exact hm_le_t k
    have hsin_eq : ∀ k : ℕ+,
        Real.sin (Real.log (m k : ℝ)) = Real.cos (Real.log ((m k : ℝ) / t k)) := fun k ↦ by
      have hm_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (m k).pos
      have hlog : Real.log (m k : ℝ) =
          (Real.pi / 2 + Real.log ((m k : ℝ) / t k)) + ((k : ℕ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [(mul_div_cancel₀ (m k : ℝ) (ht_pos k).ne').symm]
        rw [Real.log_mul (ht_pos k).ne' (div_pos hm_pos (ht_pos k)).ne', Real.log_exp]; ring
      rw [hlog, Real.sin_periodic.nat_mul (k : ℕ) (Real.pi / 2 + Real.log ((m k : ℝ) / t k)),
        Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    simp_rw [hsin_eq]
    have hlog0 : Tendsto (fun k : ℕ+ ↦ Real.log ((m k : ℝ) / t k)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio; rwa [Real.log_one] at h
    have hres := Real.continuous_cos.continuousAt.tendsto.comp hlog0
    rwa [Real.cos_zero] at hres
  have hexp_m : Tendsto (fun k : ℕ+ ↦ expAvg oscNonNormalFSS j (m k) 1) atTop
      (𝓝 (Dynamics.lyapExp (oscNonNormalFSS j))) := by
    let s : ℕ+ → ℝ := fun k ↦ Real.sin (Real.log (m k : ℝ))
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [lyapExp_oscNonNormalFSS.1]
      have hlb : ∀ k : ℕ+, 2 * s k ≤ expAvg oscNonNormalFSS 0 (m k) 1 := fun k ↦ by
        rw [expAvg_def, mul_one, oscNonNormalFSS_zero]
        have hm_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (m k).pos
        have hle_norm : Real.exp (2 * (m k : ℝ) * s k) ≤
            ‖WithLp.toLp 2 ![Real.exp (-(m k : ℝ) * s k),
              Real.exp (2 * (m k : ℝ) * s k)]‖ := by
          simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
            PiLp.norm_apply_le (WithLp.toLp 2
              ![Real.exp (-(m k : ℝ) * s k), Real.exp (2 * (m k : ℝ) * s k)]) 1
        have hlog := Real.log_le_log (Real.exp_pos _) hle_norm
        rw [Real.log_exp] at hlog
        exact (div_le_div_of_nonneg_right hlog hm_pos.le).trans_eq' (by dsimp [s]; field_simp)
      have hub : ∀ᶠ k in atTop, expAvg oscNonNormalFSS 0 (m k) 1 ≤
          2 * s k + Real.log (Real.sqrt 2) / (m k : ℝ) := by
        filter_upwards [hsin_m.eventually (lt_mem_nhds zero_lt_one)] with k hk_pos
        rw [expAvg_def, mul_one, oscNonNormalFSS_zero]
        have hm_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (m k).pos
        have hf_nonneg : 0 ≤ (m k : ℝ) * s k := mul_nonneg hm_pos.le hk_pos.le
        have hnorm_le : ‖WithLp.toLp 2 ![Real.exp (-(m k : ℝ) * s k),
              Real.exp (2 * (m k : ℝ) * s k)]‖ ≤
            Real.sqrt 2 * Real.exp (2 * (m k : ℝ) * s k) := by
          rw [norm_toLp_two]
          conv_rhs => rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul (by norm_num)]
          refine Real.sqrt_le_sqrt ?_
          have hexp_le : Real.exp (-(m k : ℝ) * s k) ^ 2 ≤
              Real.exp (2 * (m k : ℝ) * s k) ^ 2 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_; push_cast; nlinarith
          linarith
        have hnorm_pos : 0 < ‖WithLp.toLp 2 ![Real.exp (-(m k : ℝ) * s k),
            Real.exp (2 * (m k : ℝ) * s k)]‖ := by rw [norm_toLp_two]; positivity
        have hlog := Real.log_le_log hnorm_pos hnorm_le
        rw [Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.exp_pos _).ne',
          Real.log_exp] at hlog
        exact (div_le_div_of_nonneg_right hlog hm_pos.le).trans_eq
          (by dsimp [s]; field_simp; ring)
      have htend_lo : Tendsto (fun k : ℕ+ ↦ 2 * s k) atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hsin_m
      have htend_hi : Tendsto (fun k : ℕ+ ↦ 2 * s k + Real.log (Real.sqrt 2) / (m k : ℝ))
          atTop (𝓝 2) := by
        simpa using htend_lo.add (tendsto_const_nhds.div_atTop hm_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi
        (Eventually.of_forall hlb) hub
    · rw [lyapExp_oscNonNormalFSS.2]
      have heq : ∀ k : ℕ+, expAvg oscNonNormalFSS 1 (m k) 1 = 2 * s k := fun k ↦ by
        have hm_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (m k).pos
        rw [expAvg_def, mul_one, oscNonNormalFSS_one, norm_toLp_two, sq_eq_zero_iff.mpr rfl,
          zero_add, Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp]
        dsimp [s]; field_simp
      simp_rw [heq]; simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hsin_m
  let g : ℕ+ → ℝ := fun k ↦ anglePrefixFreq oscNonNormalFSS j γ (m k) 1
  have hg_bdd : ∀ k : ℕ+, 0 ≤ g k ∧ g k ≤ 1 := fun k ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      dsimp only [g]; rw [anglePrefixFreq_def, div_le_one (Nat.cast_pos.mpr (m k).pos)]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_Icc_pnat_self (m k))⟩
  obtain ⟨φ, hφ_mono, hg_lim⟩ := exists_strictMono_tendsto_limsup hg_bdd
  have hc₀_pos : (0 : ℝ) < (1 / 4 : ℝ) / (Real.exp (Real.pi / 2) + 1) := by positivity
  have hg_lb : ∀ᶠ k in atTop, (1 / 4 : ℝ) / (Real.exp (Real.pi / 2) + 1) ≤ g k := by
    refine eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    let b : ℝ := Real.exp (2 * (k : ℝ) * Real.pi)
    let a : ℝ := Real.exp ((2 * (k : ℝ) - 1) * Real.pi)
    have hb_gt4 : (4 : ℝ) < b :=
      (by nlinarith [Real.two_le_pi] : (4 : ℝ) < 2 * (k : ℝ) * Real.pi + 1).trans_le
        (Real.add_one_le_exp _)
    have ha_gt1 : (1 : ℝ) < a := Real.one_lt_exp_iff.mpr (by nlinarith [Real.pi_pos])
    have ha_eq : a = Real.exp (-Real.pi) * b := by
      dsimp [a, b]; rw [← Real.exp_add]; congr 1; ring
    have hexp_neg_pi : Real.exp (-Real.pi) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp Real.pi, Real.two_le_pi]
    have hp_ge1 : ∀ p ∈ Finset.Icc (Nat.ceil a) (Nat.floor b), 1 ≤ p := fun p hp ↦ by
      have ha_le : a ≤ (p : ℝ) :=
        (Nat.le_ceil a).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp).1)
      exact Nat.cast_le.mp (show ((1 : ℕ) : ℝ) ≤ (p : ℝ) by push_cast; linarith)
    have hcard_le : (Finset.Icc (Nat.ceil a) (Nat.floor b)).card ≤
        anglePrefixCount oscNonNormalFSS j γ (m k) 1 := by
      refine Finset.card_le_card_of_injOn
        (fun p ↦ (⟨max p 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right p 1)⟩ : ℕ+))
        (fun p hp ↦ ?_) (fun p₁ h₁ p₂ h₂ heq ↦ ?_)
      · have hp1 := hp_ge1 p hp
        rw [Finset.mem_coe, Finset.mem_Icc] at hp
        have ha_le_p : a ≤ (p : ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr hp.1)
        have hp_le_b : (p : ℝ) ≤ b :=
          (Nat.cast_le.mpr hp.2).trans (Nat.floor_le (by positivity))
        let q : ℕ+ := ⟨max p 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right p 1)⟩
        have hq_val : (q : ℝ) = (p : ℝ) := by simp [q, Nat.max_eq_left hp1]
        have hqm : q ≤ m k := by
          have hlt : (q : ℝ) < (m k : ℝ) := hq_val ▸ hp_le_b.trans_lt
            ((Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])).trans (ht_lt_m k))
          exact_mod_cast hlt.le
        have hsin_nonpos : Real.sin (Real.log (q : ℝ)) ≤ 0 := by
          rw [hq_val]
          have hlog_ge : (2 * (k : ℝ) - 1) * Real.pi ≤ Real.log (p : ℝ) :=
            Real.log_exp ((2 * (k : ℝ) - 1) * Real.pi) ▸ Real.log_le_log (Real.exp_pos _) ha_le_p
          have hlog_le : Real.log (p : ℝ) ≤ 2 * (k : ℝ) * Real.pi :=
            Real.log_exp (2 * (k : ℝ) * Real.pi) ▸ Real.log_le_log (by exact_mod_cast hp1) hp_le_b
          have hshift : Real.sin (Real.log (p : ℝ)) =
              Real.sin (Real.log (p : ℝ) - ((k : ℕ) : ℝ) * (2 * Real.pi)) := by
            have hper := Real.sin_periodic.nat_mul (k : ℕ)
              (Real.log (p : ℝ) - ((k : ℕ) : ℝ) * (2 * Real.pi))
            rwa [sub_add_cancel] at hper
          rw [hshift]; exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        have hang : γ ≤ fssAngle oscNonNormalFSS j (q * 1) := by
          rw [mul_one]; exact fssAngle_oscNonNormalFSS_ge j q hsin_nonpos
        exact (mem_anglePrefixFinset_iff oscNonNormalFSS j γ (m k) 1 q).mpr ⟨hqm, hang⟩
      · have hp1 := hp_ge1 p₁ h₁; have hp2 := hp_ge1 p₂ h₂
        have hval : max p₁ 1 = max p₂ 1 := congrArg PNat.val heq; omega
    have hcard_lb : b / 4 ≤ (anglePrefixCount oscNonNormalFSS j γ (m k) 1 : ℝ) := by
      have h1 : (Nat.ceil a : ℝ) < a + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : b - 1 < (Nat.floor b : ℝ) := Nat.sub_one_lt_floor b
      have hceil_le : Nat.ceil a ≤ Nat.floor b + 1 := by
        have hlt : (Nat.ceil a : ℝ) < (Nat.floor b : ℝ) + 2 := by nlinarith
        have hlt' : ((Nat.ceil a : ℕ) : ℝ) < ((Nat.floor b + 1 + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')
      have hcast_sub : ((Finset.Icc (Nat.ceil a) (Nat.floor b)).card : ℝ) =
          (Nat.floor b : ℝ) + 1 - (Nat.ceil a : ℝ) := by
        rw [Nat.card_Icc, Nat.cast_sub hceil_le]; push_cast; ring
      have hcnt_r : ((Finset.Icc (Nat.ceil a) (Nat.floor b)).card : ℝ) ≤
          (anglePrefixCount oscNonNormalFSS j γ (m k) 1 : ℝ) := Nat.cast_le.mpr hcard_le
      nlinarith
    have hm_ub : (m k : ℝ) ≤ b * (Real.exp (Real.pi / 2) + 1) := by
      have hm1 := hm_le_t k
      have htb : t k = Real.exp (Real.pi / 2) * b := by
        dsimp [t, b]; rw [← Real.exp_add]; congr 1; ring
      nlinarith
    dsimp only [g]
    rw [anglePrefixFreq_def, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (m k).pos)]
    nlinarith
  have hlimsup_pos : 0 < Filter.limsup g atTop :=
    hc₀_pos.trans_le (tendsto_const_nhds.limsup_eq.symm.trans_le (Filter.limsup_le_limsup hg_lb
      tendsto_const_nhds.isCoboundedUnder_le
      ⟨1, eventually_map.mpr (Eventually.of_forall fun k ↦ (hg_bdd k).2)⟩))
  exact ⟨γ, hγ_mem, m ∘ φ, hm_mono.comp hφ_mono,
    hexp_m.comp (strictMono_pnat_top hφ_mono), Filter.limsup g atTop, hlimsup_pos, hg_lim⟩

end OscillatoryDiagonalExample

section AutonomousDiagonalExample

/-- The constant $2 \times 2$ diagonal matrix sequence $A(n) \equiv \mathrm{diag}(1, 2)$. -/
def constDiagOneTwoSeq : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.diagonal ![1, 2]

/-- Definitional unfolding of `constDiagOneTwoSeq`. -/
lemma constDiagOneTwoSeq_def :
    constDiagOneTwoSeq = fun _ : ℕ+ ↦ Matrix.diagonal ![1, 2] := rfl

/-- Evaluation of `constDiagOneTwoSeq` at time `n : ℕ+`. -/
@[simp] theorem constDiagOneTwoSeq_apply (n : ℕ+) :
    constDiagOneTwoSeq n = Matrix.diagonal ![1, 2] := rfl

/-- The constant diagonal sequence `constDiagOneTwoSeq` is a Lyapunov sequence. -/
theorem isLyapunovSeq_constDiagOneTwoSeq : Dynamics.IsLyapunovSeq constDiagOneTwoSeq :=
  Dynamics.isLyapunovSeq_constDiagSeq fun i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num

/-- The Lyapunov spectrum of `constDiagOneTwoSeq` is `(0, \ln 2)`. -/
theorem lyapSpectrum_constDiagOneTwoSeq :
    (Dynamics.lyapSpectrum constDiagOneTwoSeq).1 = ![0, Real.log 2] := by
  have hd : ∀ i : Fin 2, (![(1 : ℝ), 2] i) ≠ 0 := fun i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
  have hmono : Monotone fun i : Fin 2 ↦ Real.log |![(1 : ℝ), 2] i| := fun i j hij ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact le_rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, Real.log_one]
      exact Real.log_nonneg (by norm_num)
    · exact absurd hij (by decide)
    · exact le_rfl
  rw [show constDiagOneTwoSeq = Dynamics.constDiagSeq ![(1 : ℝ), 2] from rfl,
    Dynamics.lyapSpectrum_constDiagSeq_of_monotone hd hmono]
  ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp

private lemma entry_abs_le_opNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |M i j| ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hcoord : (Matrix.toEuclideanLin M e) i = M i j := by
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
  have h1 : |(Matrix.toEuclideanLin M e) i| ≤ ‖Matrix.toEuclideanLin M e‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Matrix.toEuclideanLin M e) i
  have h2 : ‖Matrix.toEuclideanLin M e‖ ≤ ‖M‖ * ‖e‖ :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
      LinearMap.toContinuousLinearMap M).le_opNorm e
  rw [hcoord] at h1; rw [he_norm, mul_one] at h2; exact h1.trans h2

private lemma diagOneTwo_norm_le (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ≤ ‖Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 2]) w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (w 1)]

private lemma diagOneTwo_opNorm : ‖Matrix.diagonal ![(1 : ℝ), 2]‖ = 2 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp) ?_
  simpa using norm_le_pi_norm ![(1 : ℝ), 2] 1

private lemma exists_fss_coord_eq {B : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : Dynamics.IsLyapunovSeq B) {Φ : Fin 2 → ℕ+ → EuclideanSpace ℝ (Fin 2)}
    (hΦ_fss : Dynamics.IsFSS B Φ) (hΦ_norm : Dynamics.IsNormalFSS B Φ)
    {x : ℕ+ → EuclideanSpace ℝ (Fin 2)} (hx_sol : Dynamics.IsLinearDiscreteSol B x)
    (hx0 : x ≠ 0) :
    ∃ i₀ : Fin 2, Dynamics.lyapExp x = Dynamics.lyapExp (Φ i₀) := by
  let basis := hΦ_fss.basisAt hB.1 1
  let c : Fin 2 → ℝ := fun i ↦ basis.repr (x 1) i
  have hc : ∃ i, c i ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hx1 : x 1 = 0 := by
      rw [← basis.sum_repr (x 1)]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [c, hnone i]
    exact hx0 (by
      rw [Dynamics.eq_solOfInit_of_isLinearDiscreteSol hB.1 hx_sol 1, hx1]
      ext n i; simp [Dynamics.solOfInit_def, Matrix.toEuclideanLin])
  have hx_eq : x = ∑ i : Fin 2, c i • Φ i := by
    rw [Dynamics.eq_solOfInit_of_isLinearDiscreteSol hB.1 hx_sol 1]
    have hx1 : x 1 = ∑ i : Fin 2, c i • Φ i 1 := by
      simpa [basis, c] using (basis.sum_repr (x 1)).symm
    rw [hx1, Dynamics.solOfInit_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Dynamics.solOfInit_smul,
      ← Dynamics.eq_solOfInit_of_isLinearDiscreteSol hB.1 (hΦ_fss.1 i) 1]
  have hinc := (Dynamics.isNormalFSS_iff_isIncompressibleFSS hB hΦ_fss).mp hΦ_norm c hc
  rw [← hx_eq] at hinc
  set J : Finset (Fin 2) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hJ : J.Nonempty := Finset.filter_nonempty_iff.mpr (by simpa using hc)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hJ (fun i ↦ Dynamics.lyapExp (Φ i))
  exact ⟨i₀, hinc.trans hi₀⟩

private lemma lyapSpectrum_twoByTwo_bounds {B : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : Dynamics.IsLyapunovSeq B) {a₀ a₁ b₀ b₁ : ℝ}
    (hglob : ∀ x : ℕ+ → EuclideanSpace ℝ (Fin 2), Dynamics.IsLinearDiscreteSol B x → x ≠ 0 →
      a₀ ≤ Dynamics.lyapExp x ∧ Dynamics.lyapExp x ≤ b₁)
    (hlow : ∃ x : ℕ+ → EuclideanSpace ℝ (Fin 2), Dynamics.IsLinearDiscreteSol B x ∧ x ≠ 0 ∧
      Dynamics.lyapExp x ≤ a₁)
    (hhigh : ∃ x : ℕ+ → EuclideanSpace ℝ (Fin 2), Dynamics.IsLinearDiscreteSol B x ∧ x ≠ 0 ∧
      b₀ ≤ Dynamics.lyapExp x) :
    a₀ ≤ (Dynamics.lyapSpectrum B).1 0 ∧ (Dynamics.lyapSpectrum B).1 0 ≤ a₁ ∧
      b₀ ≤ (Dynamics.lyapSpectrum B).1 1 ∧ (Dynamics.lyapSpectrum B).1 1 ≤ b₁ := by
  obtain ⟨Φ, hΦ_fss, hΦ_norm⟩ := Dynamics.exists_isNormalFSS hB
  have hspec := Dynamics.lyapSpectrum_eq_sort_of_isNormalFSS hB hΦ_fss hΦ_norm
  have hspec_mono : (Dynamics.lyapSpectrum B).1 0 ≤ (Dynamics.lyapSpectrum B).1 1 :=
    (Dynamics.lyapSpectrum B).2 (by decide)
  let σ := Tuple.sort (fun i ↦ Dynamics.lyapExp (Φ i))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hspec]; exact (hglob (Φ _) (hΦ_fss.1 _) (hΦ_fss.2.ne_zero _)).1
  · obtain ⟨x, hx_sol, hx0, hxa⟩ := hlow
    obtain ⟨i₀, hi₀⟩ := exists_fss_coord_eq hB hΦ_fss hΦ_norm hx_sol hx0
    have hk : (Dynamics.lyapSpectrum B).1 (σ.symm i₀) = Dynamics.lyapExp (Φ i₀) := by
      rw [hspec]; simp [σ]
    rcases Fin.exists_fin_two.mp ⟨σ.symm i₀, rfl⟩ with h | h <;> rw [h] at hk
    · exact hk.trans_le (hi₀ ▸ hxa)
    · exact hspec_mono.trans (hk.trans_le (hi₀ ▸ hxa))
  · obtain ⟨x, hx_sol, hx0, hbx⟩ := hhigh
    obtain ⟨i₁, hi₁⟩ := exists_fss_coord_eq hB hΦ_fss hΦ_norm hx_sol hx0
    have hk : (Dynamics.lyapSpectrum B).1 (σ.symm i₁) = Dynamics.lyapExp (Φ i₁) := by
      rw [hspec]; simp [σ]
    rcases Fin.exists_fin_two.mp ⟨σ.symm i₁, rfl⟩ with h | h <;> rw [h] at hk
    · exact ((hi₁ ▸ hbx).trans hk.ge).trans hspec_mono
    · exact (hi₁ ▸ hbx).trans hk.ge
  · rw [hspec]; exact (hglob (Φ _) (hΦ_fss.1 _) (hΦ_fss.2.ne_zero _)).2

private lemma tendsto_log_div_pnat (C r : ℝ) :
    Tendsto (fun n : ℕ+ ↦ Real.log C / (n : ℝ) + (Real.log r - Real.log r / (n : ℝ)))
      atTop (𝓝 (Real.log r)) := by
  simpa using (tendsto_const_div_pnat_zero (Real.log C)).add
    (tendsto_const_nhds.sub (tendsto_const_div_pnat_zero (Real.log r)))

private lemma log_mul_pow_div_pnat {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (n : ℕ+) :
    Real.log (C * r ^ ((n : ℕ) - 1)) / (n : ℝ) =
      Real.log C / (n : ℝ) + (Real.log r - Real.log r / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  rw [Real.log_mul hC.ne' (pow_pos hr _).ne', Real.log_pow, Nat.cast_sub n.pos, Nat.cast_one]
  field_simp

private lemma lyapExp_le_of_norm_le {B : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : Dynamics.IsLyapunovSeq B) {x : ℕ+ → EuclideanSpace ℝ (Fin 2)}
    (hx : Dynamics.IsLinearDiscreteSol B x) (hx0 : x ≠ 0)
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hnorm : ∀ n : ℕ+, ‖x n‖ ≤ C * r ^ ((n : ℕ) - 1)) :
    Dynamics.lyapExp x ≤ Real.log r := by
  have hx_ne : ∀ n : ℕ+, x n ≠ 0 := fun n hxn ↦ hx0 <| by
    ext m i; simp [(Dynamics.isLinearDiscreteSol_iff_eq_transitionMatrix hB.1 x).mp hx m n, hxn]
  have hpt : ∀ n : ℕ+, Real.log ‖x n‖ / (n : ℝ) ≤
      Real.log C / (n : ℝ) + (Real.log r - Real.log r / (n : ℝ)) := fun n ↦
    (div_le_div_of_nonneg_right (Real.log_le_log (norm_pos_iff.mpr (hx_ne n)) (hnorm n))
      (Nat.cast_nonneg _)).trans_eq (log_mul_pow_div_pnat hC hr n)
  obtain ⟨m, hm⟩ := Dynamics.bddBelow_expAvg_of_isLinearDiscreteSol hB hx hx0
  exact (Filter.limsup_le_limsup (Eventually.of_forall hpt)
    ⟨m, fun _ hb ↦ let ⟨n, hn⟩ := (eventually_map.mp hb).exists; (hm ⟨n, rfl⟩).trans hn⟩
    (tendsto_log_div_pnat C r).isBoundedUnder_le).trans_eq (tendsto_log_div_pnat C r).limsup_eq

private lemma le_lyapExp_of_norm_ge {B : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : Dynamics.IsLyapunovSeq B) {x : ℕ+ → EuclideanSpace ℝ (Fin 2)}
    (hx : Dynamics.IsLinearDiscreteSol B x)
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hnorm : ∀ n : ℕ+, C * r ^ ((n : ℕ) - 1) ≤ ‖x n‖) :
    Real.log r ≤ Dynamics.lyapExp x := by
  have hpt : ∀ n : ℕ+, Real.log C / (n : ℝ) + (Real.log r - Real.log r / (n : ℝ)) ≤
      Real.log ‖x n‖ / (n : ℝ) := fun n ↦
    (log_mul_pow_div_pnat hC hr n).symm.trans_le (div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos hC (pow_pos hr _)) (hnorm n)) (Nat.cast_nonneg _))
  obtain ⟨M, hM⟩ := Dynamics.bddAbove_expAvg_of_isLinearDiscreteSol hB hx
  exact (tendsto_log_div_pnat C r).limsup_eq.symm.trans_le (Filter.limsup_le_limsup
    (Eventually.of_forall hpt) (tendsto_log_div_pnat C r).isCoboundedUnder_le
    ⟨M, eventually_map.mpr (Eventually.of_forall fun n ↦ hM ⟨n, rfl⟩)⟩)

private lemma abs_add_mul_le {a b e0 e1 δ : ℝ} (he0 : |e0| ≤ δ) (he1 : |e1| ≤ δ) :
    |a + e0 * a + e1 * b| ≤ (1 + δ) * |a| + δ * |b| := by
  have m0 : |e0 * a| ≤ δ * |a| := abs_mul e0 a ▸ mul_le_mul_of_nonneg_right he0 (abs_nonneg _)
  have m1 : |e1 * b| ≤ δ * |b| := abs_mul e1 b ▸ mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
  linarith [abs_add_le (a + e0 * a) (e1 * b), abs_add_le a (e0 * a)]

private lemma le_abs_add_mul {a b e0 e1 δ : ℝ} (he0 : |e0| ≤ δ) (he1 : |e1| ≤ δ) :
    (1 - δ) * |b| - δ * |a| ≤ |b + e0 * a + e1 * b| := by
  have t1 : |b| ≤ |b + e0 * a + e1 * b| + |-(e0 * a + e1 * b)| := by
    simpa using abs_add_le (b + e0 * a + e1 * b) (-(e0 * a + e1 * b))
  have m0 : |e0 * a| ≤ δ * |a| := abs_mul e0 a ▸ mul_le_mul_of_nonneg_right he0 (abs_nonneg _)
  have m1 : |e1 * b| ≤ δ * |b| := abs_mul e1 b ▸ mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
  linarith [abs_neg (e0 * a + e1 * b) ▸ abs_add_le (e0 * a) (e1 * b)]

private lemma perturbed_diag_cone_estimates {R : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ}
    (hR : ‖R - 1‖ ≤ δ) (hδ : δ ≤ 1 / 6) (w : EuclideanSpace ℝ (Fin 2)) :
    let w' := Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 2] * R) w
    (|w 0| ≤ |w 1| → |w' 0| ≤ |w' 1| ∧ 2 * (1 - 2 * δ) * |w 1| ≤ |w' 1|) ∧
      (|w' 1| ≤ |w' 0| → |w 1| ≤ |w 0| ∧ |w' 0| ≤ (1 + 2 * δ) * |w 0|) := by
  intro w'
  have h0 : w' 0 = w 0 + (R - 1) 0 0 * w 0 + (R - 1) 0 1 * w 1 := by
    have ha : w' 0 = R 0 0 * w 0 + R 0 1 * w 1 := by
      simp [w', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    have h00 : R 0 0 = 1 + (R - 1) 0 0 := by simp
    have h01 : R 0 1 = (R - 1) 0 1 := by
      simp [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    rw [ha, h00, h01]; ring
  have h1 : w' 1 = 2 * (w 1 + (R - 1) 1 0 * w 0 + (R - 1) 1 1 * w 1) := by
    have ha : w' 1 = 2 * (R 1 0 * w 0 + R 1 1 * w 1) := by
      simp [w', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
      ring
    have h10 : R 1 0 = (R - 1) 1 0 := by
      simp [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    have h11 : R 1 1 = 1 + (R - 1) 1 1 := by simp
    rw [ha, h10, h11]; ring
  have hw0_abs : |w' 0| ≤ (1 + δ) * |w 0| + δ * |w 1| := h0 ▸
    abs_add_mul_le ((entry_abs_le_opNorm (R - 1) 0 0).trans hR)
      ((entry_abs_le_opNorm (R - 1) 0 1).trans hR)
  have hw1_abs : 2 * ((1 - δ) * |w 1| - δ * |w 0|) ≤ |w' 1| := by
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [le_abs_add_mul (a := w 0) (b := w 1)
      ((entry_abs_le_opNorm (R - 1) 1 0).trans hR) ((entry_abs_le_opNorm (R - 1) 1 1).trans hR)]
  have hδ_nn : 0 ≤ δ := (abs_nonneg ((R - 1) 0 0)).trans ((entry_abs_le_opNorm _ 0 0).trans hR)
  refine ⟨fun hw ↦ ?_, fun hw' ↦ ?_⟩
  · have hu : |w' 0| ≤ (1 + 2 * δ) * |w 1| := by nlinarith
    have hv : 2 * (1 - 2 * δ) * |w 1| ≤ |w' 1| := by nlinarith
    exact ⟨hu.trans ((mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (w 1))).trans hv), hv⟩
  · have hw10 : |w 1| ≤ |w 0| := by
      by_contra hlt; rw [not_le] at hlt
      have h1d_pos : 0 < 1 + δ := by linarith
      have hu_lt : |w' 0| < (1 + 2 * δ) * |w 1| := by nlinarith
      have hv_le : 2 * (1 - 2 * δ) * |w 1| ≤ |w' 1| := by nlinarith
      have hcone : (1 + 2 * δ) * |w 1| ≤ 2 * (1 - 2 * δ) * |w 1| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (w 1))
      linarith
    exact ⟨hw10, by nlinarith⟩

private lemma exists_perturbed_diag_high_sol {R : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ}
    (hB : Dynamics.IsLyapunovSeq (fun n ↦ constDiagOneTwoSeq n * R n))
    (hRn : ∀ n : ℕ+, ‖R n - 1‖ ≤ δ) (hδ : δ ≤ 1 / 6) (hpos : 0 < 2 * (1 - 2 * δ)) :
    ∃ x : ℕ+ → EuclideanSpace ℝ (Fin 2),
      Dynamics.IsLinearDiscreteSol (fun n ↦ constDiagOneTwoSeq n * R n) x ∧ x ≠ 0 ∧
        Real.log (2 * (1 - 2 * δ)) ≤ Dynamics.lyapExp x := by
  let B : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ constDiagOneTwoSeq n * R n
  let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let x := Dynamics.solOfInit B 1 e₂
  have hx_sol : Dynamics.IsLinearDiscreteSol B x :=
    Dynamics.isLinearDiscreteSol_solOfInit hB.1 1 e₂
  have hx0 : x ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (congrFun h 1)
    simp [x, e₂] at h1
  have hcone : ∀ n : ℕ+,
      |(x n) 0| ≤ |(x n) 1| ∧ (2 * (1 - 2 * δ)) ^ ((n : ℕ) - 1) ≤ |(x n) 1| := fun n ↦ by
    induction n using PNat.recOn with
    | one => simp [x, e₂]
    | succ n ih =>
      rw [pnat_succ_sub_one n, pow_succ']
      have hstep := (perturbed_diag_cone_estimates (hRn n) hδ (x n)).1 ih.1
      have hxn1 : x (n + 1) =
          Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 2] * R n) (x n) := hx_sol n
      rw [← hxn1] at hstep
      exact ⟨hstep.1, (mul_le_mul_of_nonneg_left ih.2 hpos.le).trans hstep.2⟩
  have hnorm_ge : ∀ n : ℕ+, 1 * (2 * (1 - 2 * δ)) ^ ((n : ℕ) - 1) ≤ ‖x n‖ := fun n ↦ by
    rw [one_mul]
    exact (hcone n).2.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x n) 1)
  exact ⟨x, hx_sol, hx0, le_lyapExp_of_norm_ge hB hx_sol zero_lt_one hpos hnorm_ge⟩

private lemma exists_perturbed_diag_low_sol {R : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ}
    (hB : Dynamics.IsLyapunovSeq (fun n ↦ constDiagOneTwoSeq n * R n))
    (hRn : ∀ n : ℕ+, ‖R n - 1‖ ≤ δ) (hδ : δ ≤ 1 / 6) (hδ_nn : 0 ≤ δ) :
    ∃ x : ℕ+ → EuclideanSpace ℝ (Fin 2),
      Dynamics.IsLinearDiscreteSol (fun n ↦ constDiagOneTwoSeq n * R n) x ∧ x ≠ 0 ∧
        Dynamics.lyapExp x ≤ Real.log (1 + 2 * δ) := by
  let B : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ constDiagOneTwoSeq n * R n
  have hseq : ∀ N : ℕ, ∃ y : EuclideanSpace ℝ (Fin 2), ‖y‖ = 1 ∧
      ∀ n : ℕ+, (n : ℕ) ≤ N + 1 →
        ‖Dynamics.solOfInit B 1 y n‖ ≤ Real.sqrt 2 * (1 + 2 * δ) ^ ((n : ℕ) - 1) := fun N ↦ by
    let Np : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
    let M := Dynamics.transitionMatrix B Np 1
    have hM : IsUnit M := Dynamics.isUnit_transitionMatrix hB.1 Np 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanLin M⁻¹ e₁
    have he1 : Matrix.toEuclideanLin M w = e₁ := by
      ext i
      simp [w, Matrix.toEuclideanLin, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      rw [hw0, map_zero] at he1
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) he1; simp [e₁] at h0
    let y : EuclideanSpace ℝ (Fin 2) := (‖w‖)⁻¹ • w
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    let z := Dynamics.solOfInit B 1 y
    have hz_sol : Dynamics.IsLinearDiscreteSol B z :=
      Dynamics.isLinearDiscreteSol_solOfInit hB.1 1 y
    have hzNp : z Np = (‖w‖)⁻¹ • e₁ := by
      dsimp only [z, y]; rw [Dynamics.solOfInit_def, map_smul, ← he1]
    have hcone_z : ∀ n : ℕ+, (n : ℕ) ≤ N + 1 → |(z n) 1| ≤ |(z n) 0| := by
      have hback : ∀ k : ℕ, ∀ n : ℕ+, (n : ℕ) + k = N + 1 → |(z n) 1| ≤ |(z n) 0| := fun k ↦ by
        induction k with
        | zero =>
          intro n hn; rw [PNat.coe_inj.mp (by simpa [Np] using hn : (n : ℕ) = Np), hzNp]; simp [e₁]
        | succ k ih =>
          intro n hn
          have hn1 : ((n + 1 : ℕ+) : ℕ) + k = N + 1 := by rw [PNat.add_coe, PNat.val_ofNat]; omega
          have hzn1 : z (n + 1) =
              Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 2] * R n) (z n) := hz_sol n
          exact ((perturbed_diag_cone_estimates (hRn n) hδ (z n)).2 (hzn1 ▸ ih (n + 1) hn1)).1
      exact fun n hn ↦ hback (N + 1 - (n : ℕ)) n (Nat.add_sub_cancel' hn)
    have hgrowth_z : ∀ n : ℕ+, (n : ℕ) ≤ N + 1 →
        |(z n) 0| ≤ (1 + 2 * δ) ^ ((n : ℕ) - 1) := fun n hn ↦ by
      induction n using PNat.recOn with
      | one =>
        simp only [PNat.val_ofNat, Nat.sub_self, pow_zero]
        have h0_le : |(z 1) 0| ≤ ‖z 1‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 1) 0
        linarith [show ‖z 1‖ = 1 by simpa [z] using hy_norm]
      | succ n ih =>
        have hn_le : (n : ℕ) ≤ N + 1 := by rw [PNat.add_coe, PNat.val_ofNat] at hn; omega
        rw [pnat_succ_sub_one n, pow_succ']
        have hzn1 : z (n + 1) =
            Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 2] * R n) (z n) := hz_sol n
        have hstep := (perturbed_diag_cone_estimates (hRn n) hδ (z n)).2
          (hzn1 ▸ hcone_z (n + 1) hn)
        rw [← hzn1] at hstep
        exact hstep.2.trans (mul_le_mul_of_nonneg_left (ih hn_le) (by positivity))
    refine ⟨y, hy_norm, fun n hn ↦ ?_⟩
    have hz_eq : Dynamics.solOfInit B 1 y n = WithLp.toLp 2 ![(z n) 0, (z n) 1] := by
      ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> rfl
    rw [hz_eq, norm_toLp_two]
    have h1d_nn : 0 ≤ (1 + 2 * δ) ^ ((n : ℕ) - 1) := pow_nonneg (by linarith) _
    have hsq : (z n 0) ^ 2 + (z n 1) ^ 2 ≤ 2 * ((1 + 2 * δ) ^ ((n : ℕ) - 1)) ^ 2 := by
      have hsq1 : (z n 1) ^ 2 ≤ (z n 0) ^ 2 := sq_le_sq.mpr (hcone_z n hn)
      have hsq0 : (z n 0) ^ 2 ≤ ((1 + 2 * δ) ^ ((n : ℕ) - 1)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg h1d_nn]; exact hgrowth_z n hn)
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq h1d_nn])
  choose y hy_norm hy_bound using hseq
  obtain ⟨ystar, hystar_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).tendsto_subseq
      (fun N ↦ by rw [Metric.mem_sphere, dist_zero_right, hy_norm N])
  have hystar_ne : ystar ≠ 0 := fun h ↦ by
    have hn : ‖ystar‖ = 1 := by simpa using hystar_mem
    simp [h] at hn
  let xstar := Dynamics.solOfInit B 1 ystar
  have hxstar_sol : Dynamics.IsLinearDiscreteSol B xstar :=
    Dynamics.isLinearDiscreteSol_solOfInit hB.1 1 ystar
  have hxstar_ne : xstar ≠ 0 := fun h ↦ hystar_ne (by simpa [xstar] using congrFun h 1)
  have hxstar_bound : ∀ n : ℕ+, ‖xstar n‖ ≤ Real.sqrt 2 * (1 + 2 * δ) ^ ((n : ℕ) - 1) :=
    fun n ↦ by
      let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Dynamics.transitionMatrix B n 1)
      refine le_of_tendsto ((continuous_norm.comp T.continuous).continuousAt.tendsto.comp hφ_tend)
        (eventually_atTop.mpr ⟨(n : ℕ), fun k hk ↦ hy_bound (φ k) n ?_⟩)
      have hnk : (n : ℕ) ≤ φ k := hk.trans (hφ_mono.id_le k); omega
  exact ⟨xstar, hxstar_sol, hxstar_ne, lyapExp_le_of_norm_le hB hxstar_sol hxstar_ne
    (Real.sqrt_pos.mpr (by norm_num)) (by positivity) hxstar_bound⟩

/-- The constant diagonal sequence `constDiagOneTwoSeq` is spectrally stable. -/
theorem isLyapSpectrumStable_constDiagOneTwoSeq :
    Dynamics.IsLyapSpectrumStable constDiagOneTwoSeq := by
  rw [Dynamics.isLyapSpectrumStable_iff_mult isLyapunovSeq_constDiagOneTwoSeq]
  intro ε hε
  let t : ℝ := min (ε / 2) (1 / 6)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  let δ : ℝ := (1 - Real.exp (-t)) / 2
  have h1m2δ_eq : 1 - 2 * δ = Real.exp (-t) := by dsimp [δ]; ring
  have h1m2δ_pos : 0 < 1 - 2 * δ := h1m2δ_eq ▸ Real.exp_pos _
  have hδ_pos : 0 < δ := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)]
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hδ_le : δ ≤ 1 / 6 := by
    have := min_le_right (ε / 2) (1 / 6); linarith [Real.add_one_le_exp (-t)]
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ν ⟨R, hR_mem, rfl⟩
  rw [Dynamics.mem_multPertBall_iff] at hR_mem
  obtain ⟨hR_adm, hR_sup⟩ := hR_mem
  let B : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ constDiagOneTwoSeq n * R n
  have hB_lyap : Dynamics.IsLyapunovSeq B := by
    have hadd := (Dynamics.isAdmissibleAddPert_iff_exists_multPert
      isLyapunovSeq_constDiagOneTwoSeq (fun n ↦ constDiagOneTwoSeq n * R n -
        constDiagOneTwoSeq n)).mpr ⟨R, hR_adm, fun _ ↦ rfl⟩
    have hsum : constDiagOneTwoSeq + (fun n ↦ constDiagOneTwoSeq n * R n - constDiagOneTwoSeq n) =
        B := by ext n i j; simp [B]
    rwa [Dynamics.isAdmissibleAddPert_def, hsum] at hadd
  have hRn_sub : ∀ n : ℕ+, ‖R n - 1‖ ≤ δ := fun n ↦
    (Dynamics.norm_le_seqSupNorm
      (Dynamics.bddAbove_norm_sub_one_of_isAdmissibleMultPert hR_adm) n).trans hR_sup.le
  have hglob : ∀ x : ℕ+ → EuclideanSpace ℝ (Fin 2), Dynamics.IsLinearDiscreteSol B x → x ≠ 0 →
      Real.log (1 - δ) ≤ Dynamics.lyapExp x ∧
        Dynamics.lyapExp x ≤ Real.log (2 * (1 + δ)) := by
    intro x hx hx0
    have hx_ne : ∀ n : ℕ+, x n ≠ 0 := fun n hxn ↦ hx0 <| by
      ext m i
      simp [(Dynamics.isLinearDiscreteSol_iff_eq_transitionMatrix hB_lyap.1 x).mp hx m n, hxn]
    have hx1_pos : 0 < ‖x 1‖ := norm_pos_iff.mpr (hx_ne 1)
    have hstep_norm : ∀ n : ℕ+,
        (1 - δ) * ‖x n‖ ≤ ‖x (n + 1)‖ ∧ ‖x (n + 1)‖ ≤ 2 * (1 + δ) * ‖x n‖ := fun n ↦ by
      let M := Matrix.diagonal ![(1 : ℝ), 2] * R n
      have hxn1 : x (n + 1) = Matrix.toEuclideanLin M (x n) := hx n
      rw [hxn1]
      have hRn_norm : ‖R n‖ ≤ 1 + δ := by
        have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
          rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
        calc ‖R n‖ = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + (R n - 1)‖ := by rw [add_sub_cancel]
          _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖R n - 1‖ := norm_add_le _ _
          _ ≤ 1 + δ := by linarith [hRn_sub n]
      have hub : ‖Matrix.toEuclideanLin M (x n)‖ ≤ 2 * (1 + δ) * ‖x n‖ :=
        (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
          LinearMap.toContinuousLinearMap M).le_opNorm (x n)).trans
          (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul diagOneTwo_opNorm.le hRn_norm (norm_nonneg _) (by norm_num)))
            (norm_nonneg _))
      have hlb : (1 - δ) * ‖x n‖ ≤ ‖Matrix.toEuclideanLin M (x n)‖ := by
        have hmul_lin : Matrix.toEuclideanLin M (x n) =
            Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 2])
              (Matrix.toEuclideanLin (R n) (x n)) := by
          simp [M, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [hmul_lin]
        have hRn_lb : (1 - δ) * ‖x n‖ ≤ ‖Matrix.toEuclideanLin (R n) (x n)‖ := by
          have hsub : x n = Matrix.toEuclideanLin (R n) (x n) -
              Matrix.toEuclideanLin (R n - 1) (x n) := by
            ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          have htri : ‖x n‖ ≤ ‖Matrix.toEuclideanLin (R n) (x n)‖ +
              ‖Matrix.toEuclideanLin (R n - 1) (x n)‖ := by
            (conv_lhs => rw [hsub]); exact norm_sub_le _ _
          have hE_le : ‖Matrix.toEuclideanLin (R n - 1) (x n)‖ ≤ δ * ‖x n‖ :=
            (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
              LinearMap.toContinuousLinearMap (R n - 1)).le_opNorm (x n)).trans
              (mul_le_mul_of_nonneg_right (hRn_sub n) (norm_nonneg _))
          linarith
        exact hRn_lb.trans (diagOneTwo_norm_le (Matrix.toEuclideanLin (R n) (x n)))
      exact ⟨hlb, hub⟩
    have hpow_bounds : ∀ n : ℕ+,
        ‖x 1‖ * (1 - δ) ^ ((n : ℕ) - 1) ≤ ‖x n‖ ∧
          ‖x n‖ ≤ ‖x 1‖ * (2 * (1 + δ)) ^ ((n : ℕ) - 1) := fun n ↦ by
      induction n using PNat.recOn with
      | one => simp
      | succ n ih =>
        rw [pnat_succ_sub_one n, pow_succ, pow_succ]
        obtain ⟨hlb_s, hub_s⟩ := hstep_norm n
        exact ⟨le_trans (by ring_nf; rfl)
            ((mul_le_mul_of_nonneg_left ih.1 h1mδ_pos.le).trans hlb_s),
          hub_s.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq (by ring))⟩
    exact ⟨le_lyapExp_of_norm_ge hB_lyap hx hx1_pos h1mδ_pos (fun n ↦ (hpow_bounds n).1),
      lyapExp_le_of_norm_le hB_lyap hx hx0 hx1_pos (by positivity) (fun n ↦ (hpow_bounds n).2)⟩
  obtain ⟨x_low, hx_low_sol, hx_low_ne, hx_low_le⟩ :=
    exists_perturbed_diag_low_sol hB_lyap hRn_sub hδ_le hδ_pos.le
  obtain ⟨x_high, hx_high_sol, hx_high_ne, hx_high_ge⟩ :=
    exists_perturbed_diag_high_sol hB_lyap hRn_sub hδ_le (by positivity)
  obtain ⟨h0_ge, h0_le, h1_ge, h1_le⟩ := lyapSpectrum_twoByTwo_bounds hB_lyap hglob
    ⟨x_low, hx_low_sol, hx_low_ne, hx_low_le⟩ ⟨x_high, hx_high_sol, hx_high_ne, hx_high_ge⟩
  have ht_lt_eps : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hlog_1m2δ : -ε < Real.log (1 - 2 * δ) := by rw [h1m2δ_eq, Real.log_exp]; linarith
  have hlog_1mδ : -ε < Real.log (1 - δ) :=
    hlog_1m2δ.trans (Real.log_lt_log h1m2δ_pos (by linarith))
  have hlog_1p2δ : Real.log (1 + 2 * δ) < ε := by
    have hlt_exp : 1 + 2 * δ < Real.exp t := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht_pos.ne'), Real.add_one_lt_exp ht_pos.ne']
    exact ((Real.log_lt_log (by positivity) hlt_exp).trans_eq (Real.log_exp t)).trans ht_lt_eps
  have hlog_1pδ : Real.log (1 + δ) < ε :=
    (Real.log_lt_log (by positivity) (by linarith)).trans hlog_1p2δ
  rw [Dynamics.mem_specNbhd_iff, lyapSpectrum_constDiagOneTwoSeq]
  intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · change |(Dynamics.lyapSpectrum B).1 0 - 0| < ε
    rw [sub_zero, abs_lt]; exact ⟨by linarith, by linarith⟩
  · change |(Dynamics.lyapSpectrum B).1 1 - Real.log 2| < ε
    rw [Real.log_mul (by norm_num) (by positivity)] at h1_le
    rw [Real.log_mul (by norm_num) h1m2δ_pos.ne'] at h1_ge
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- The constant diagonal system `constDiagOneTwoSeq` is splitted. -/
theorem isSplitted_constDiagOneTwoSeq : IsSplitted constDiagOneTwoSeq :=
  isSplitted_of_diag (by norm_num : 2 ≤ 2) (fun _ ↦ ![1, 2]) isLyapunovSeq_constDiagOneTwoSeq

private lemma sin_fssAngle_two_eq_ex {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) (hq : q ≠ 0) :
    Real.sin (InnerProductGeometry.subspaceAngle p (Submodule.span ℝ {q})) =
      |p 0 * q 1 - p 1 * q 0| / (‖p‖ * ‖q‖) := by
  set θ := InnerProductGeometry.subspaceAngle p (Submodule.span ℝ {q})
  have hV : (Submodule.span ℝ ({q} : Set (EuclideanSpace ℝ (Fin 2)))) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨q, Submodule.subset_span (Set.mem_singleton q), hq⟩
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.subspaceAngle_nonneg p _)
      ((InnerProductGeometry.subspaceAngle_le_pi_div_two hV).trans (by linarith [Real.pi_pos]))
  have hp_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hq_sq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hinner : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hden : ‖p‖ * ‖q‖ ≠ 0 := mul_ne_zero (norm_pos_iff.mpr hp).ne' (norm_pos_iff.mpr hq).ne'
  have hsin_sq : Real.sin θ ^ 2 = (|p 0 * q 1 - p 1 * q 0| / (‖p‖ * ‖q‖)) ^ 2 := by
    rw [Real.sin_sq, InnerProductGeometry.cos_subspaceAngle_span_singleton hp hq,
      div_pow, one_sub_div (pow_ne_zero 2 hden),
      show (‖p‖ * ‖q‖) ^ 2 - |⟪p, q⟫| ^ 2 = |p 0 * q 1 - p 1 * q 0| ^ 2 by
        rw [mul_pow, sq_abs, sq_abs, hp_sq, hq_sq, hinner]; ring,
      div_pow]
  exact (sq_eq_sq₀ hsin_nonneg (by positivity)).mp hsin_sq

private lemma constDiagOneTwoSeq_sol_coords {x : ℕ+ → EuclideanSpace ℝ (Fin 2)}
    (hx : Dynamics.IsLinearDiscreteSol constDiagOneTwoSeq x) (n : ℕ+) :
    (x n) 0 = (x 1) 0 ∧ (x n) 1 = (2 : ℝ) ^ ((n : ℕ) - 1) * (x 1) 1 := by
  induction n using PNat.recOn with
  | one => simp
  | succ n ih =>
    have hstep := hx n
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hstep
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hstep
    simp only [constDiagOneTwoSeq_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul] at h0 h1
    rw [h0, h1, ih.1, ih.2, pnat_succ_sub_one n, pow_succ']; exact ⟨rfl, by ring⟩

private lemma lyapExp_constDiagOneTwoSeq_sol {x : ℕ+ → EuclideanSpace ℝ (Fin 2)}
    (hx : Dynamics.IsLinearDiscreteSol constDiagOneTwoSeq x) (hx0 : x ≠ 0) :
    ((x 1) 1 = 0 → Dynamics.lyapExp x = 0) ∧
      ((x 1) 1 ≠ 0 → Dynamics.lyapExp x = Real.log 2) := by
  refine ⟨fun h10 ↦ ?_, fun h11 ↦ ?_⟩
  · have hnorm : ∀ n : ℕ+, ‖x n‖ = |(x 1) 0| := fun n ↦ by
      have hc := constDiagOneTwoSeq_sol_coords hx n
      have hx_eq : x n = WithLp.toLp 2 ![(x n) 0, (x n) 1] := by
        ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> rfl
      rw [hx_eq, norm_toLp_two, hc.1, hc.2, h10, mul_zero, sq_eq_zero_iff.mpr rfl, add_zero,
        Real.sqrt_sq_eq_abs]
    have htend : Tendsto (fun n : ℕ+ ↦ Real.log ‖x n‖ / (n : ℝ)) atTop (𝓝 0) := by
      simp_rw [hnorm]; exact tendsto_const_div_pnat_zero _
    exact htend.limsup_eq
  · have hlb : ∀ n : ℕ+, |(x 1) 1| * (2 : ℝ) ^ ((n : ℕ) - 1) ≤ ‖x n‖ := fun n ↦ by
      have hc := constDiagOneTwoSeq_sol_coords hx n
      have hle := PiLp.norm_apply_le (x n) 1
      rw [Real.norm_eq_abs, hc.2, abs_mul, abs_pow, abs_of_pos (by norm_num)] at hle; linarith
    have hub : ∀ n : ℕ+, ‖x n‖ ≤ (|(x 1) 0| + |(x 1) 1|) * (2 : ℝ) ^ ((n : ℕ) - 1) := fun n ↦ by
      have hc := constDiagOneTwoSeq_sol_coords hx n
      have hsum : WithLp.toLp 2 ![(x n) 0, 0] + WithLp.toLp 2 ![0, (x n) 1] = x n := by
        ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
      have htri := hsum ▸ norm_add_le (WithLp.toLp 2 ![(x n) 0, 0]) (WithLp.toLp 2 ![0, (x n) 1])
      have hn0 : ‖WithLp.toLp 2 ![(x n) 0, 0]‖ = |(x 1) 0| := by
        rw [norm_toLp_two, sq_eq_zero_iff.mpr rfl, add_zero, Real.sqrt_sq_eq_abs, hc.1]
      have hn1 : ‖WithLp.toLp 2 ![0, (x n) 1]‖ = |(x 1) 1| * (2 : ℝ) ^ ((n : ℕ) - 1) := by
        rw [norm_toLp_two, sq_eq_zero_iff.mpr rfl, zero_add, Real.sqrt_sq_eq_abs, hc.2,
          abs_mul, abs_pow, abs_of_pos (by norm_num)]; ring
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℕ) - 1) := one_le_pow₀ (by norm_num)
      rw [hn0, hn1] at htri; nlinarith [abs_nonneg ((x 1) 0)]
    exact le_antisymm
      (lyapExp_le_of_norm_le isLyapunovSeq_constDiagOneTwoSeq hx hx0 (by positivity)
        (by norm_num) hub)
      (le_lyapExp_of_norm_ge isLyapunovSeq_constDiagOneTwoSeq hx (abs_pos.mpr h11)
        (by norm_num) hlb)

/-- Every non-normal fundamental system of solutions of `constDiagOneTwoSeq` fails to be
splitted. -/
theorem not_isSplittedFSS_of_not_isNormalFSS_constDiagOneTwoSeq
    {Φ : Fin 2 → ℕ+ → EuclideanSpace ℝ (Fin 2)}
    (hΦ : Dynamics.IsFSS constDiagOneTwoSeq Φ)
    (hnot : ¬ Dynamics.IsNormalFSS constDiagOneTwoSeq Φ) :
    ¬ IsSplittedFSS Φ := by
  have hA := isLyapunovSeq_constDiagOneTwoSeq
  have hli := (Dynamics.isFSS_iff_linearIndependent_at hA.1 hΦ.1 1).mp hΦ
  have hnot_normal_of_zero_ne : ∀ {i₀ i₁ : Fin 2}, i₀ ≠ i₁ →
      (Φ i₀ 1) 1 = 0 → (Φ i₁ 1) 1 ≠ 0 → False := fun {i₀ i₁} hij h0 h1 ↦ by
    have hexp0 := (lyapExp_constDiagOneTwoSeq_sol (hΦ.1 i₀) (hΦ.2.ne_zero i₀)).1 h0
    have hexp1 := (lyapExp_constDiagOneTwoSeq_sol (hΦ.1 i₁) (hΦ.2.ne_zero i₁)).2 h1
    have h01 : Dynamics.lyapExp (Φ i₀) ≠ Dynamics.lyapExp (Φ i₁) := by
      rw [hexp0, hexp1]; exact (Real.log_pos (by norm_num)).ne
    have hne : Pairwise fun a b : Fin 2 ↦ Dynamics.lyapExp (Φ a) ≠ Dynamics.lyapExp (Φ b) := by
      intro a b hab
      rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨i₁, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
        first | exact absurd rfl hij | exact absurd rfl hab | exact h01 | exact h01.symm
    exact hnot (Dynamics.isNormalFSS_of_pairwise_ne hA hΦ hne)
  have hbeta0 : (Φ 0 1) 1 ≠ 0 := fun h0 ↦ by
    by_cases h1 : (Φ 1 1) 1 = 0
    · let c : Fin 2 → ℝ := fun i ↦ if i = 0 then (Φ 1 1) 0 else -(Φ 0 1) 0
      have hsum : ∑ i : Fin 2, c i • Φ i 1 = 0 := by
        ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          simp [c, Fin.sum_univ_two, smul_eq_mul, h0, h1]; ring
      have hc0 := Fintype.linearIndependent_iff.mp hli c hsum 0
      have hc1 := Fintype.linearIndependent_iff.mp hli c hsum 1
      simp only [c, ↓reduceIte, Fin.reduceEq, neg_eq_zero] at hc0 hc1
      exact hli.ne_zero 0 (by
        ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> [exact hc1; exact h0])
    · exact hnot_normal_of_zero_ne (by decide) h0 h1
  have hbeta1 : (Φ 1 1) 1 ≠ 0 := fun h1 ↦ hnot_normal_of_zero_ne (by decide) h1 hbeta0
  have hsol_ne : ∀ (j : Fin 2) (n : ℕ+), Φ j n ≠ 0 := fun j n h0 ↦
    ((Dynamics.isFSS_iff_linearIndependent_at hA.1 hΦ.1 n).mp hΦ).ne_zero j h0
  let C : ℝ := |(Φ 0 1) 0 * (Φ 1 1) 1 - (Φ 0 1) 1 * (Φ 1 1) 0| / (|(Φ 0 1) 1| * |(Φ 1 1) 1|)
  have hsin_le : ∀ n : ℕ+,
      Real.sin (fssAngle Φ 0 n) ≤ C * (1 / 2 : ℝ) ^ ((n : ℕ) - 1) := fun n ↦ by
    rw [fssAngle_def, fssSpanExcept_fin2 1 (by decide) n,
      sin_fssAngle_two_eq_ex (hsol_ne 0 n) (hsol_ne 1 n)]
    let r : ℝ := (2 : ℝ) ^ ((n : ℕ) - 1)
    have hr_pos : 0 < r := pow_pos (by norm_num) _
    have hn_bd : ∀ j : Fin 2, r * |(Φ j 1) 1| ≤ ‖Φ j n‖ := fun j ↦ by
      have hle := PiLp.norm_apply_le (Φ j n) 1
      have hcj := constDiagOneTwoSeq_sol_coords (hΦ.1 j) n
      rwa [Real.norm_eq_abs, hcj.2, abs_mul, abs_of_pos hr_pos] at hle
    have hdet : |(Φ 0 n) 0 * (Φ 1 n) 1 - (Φ 0 n) 1 * (Φ 1 n) 0| =
        r * |(Φ 0 1) 0 * (Φ 1 1) 1 - (Φ 0 1) 1 * (Φ 1 1) 0| := by
      have hc0 := constDiagOneTwoSeq_sol_coords (hΦ.1 0) n
      have hc1 := constDiagOneTwoSeq_sol_coords (hΦ.1 1) n
      rw [hc0.1, hc0.2, hc1.1, hc1.2,
        show (Φ 0 1) 0 * (r * (Φ 1 1) 1) - r * (Φ 0 1) 1 * (Φ 1 1) 0 =
          r * ((Φ 0 1) 0 * (Φ 1 1) 1 - (Φ 0 1) 1 * (Φ 1 1) 0) by ring,
        abs_mul, abs_of_pos hr_pos]
    rw [hdet]
    refine (div_le_div_of_nonneg_left (mul_nonneg hr_pos.le (abs_nonneg _))
      (mul_pos (mul_pos hr_pos (abs_pos.mpr hbeta0)) (mul_pos hr_pos (abs_pos.mpr hbeta1)))
      (mul_le_mul (hn_bd 0) (hn_bd 1) (by positivity) (norm_nonneg _))).trans_eq ?_
    have hr_ne : (2 : ℝ) ^ ((n : ℕ) - 1) ≠ 0 := by positivity
    have hb0_ne : |(Φ 0 1) 1| ≠ 0 := (abs_pos.mpr hbeta0).ne'
    have hb1_ne : |(Φ 1 1) 1| ≠ 0 := (abs_pos.mpr hbeta1).ne'
    dsimp [C, r]; rw [one_div, inv_pow, ← div_eq_mul_inv]; field_simp
  have hang_tend : Tendsto (fun n : ℕ+ ↦ fssAngle Φ 0 n) atTop (𝓝 0) := by
    have hnat : Tendsto (fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ (k - 1)) atTop (𝓝 0) := by
      have hev : ∀ᶠ k in atTop, C * (1 / 2 : ℝ) ^ (k - 1) = (2 * C) * (1 / 2 : ℝ) ^ k :=
        eventually_atTop.mpr ⟨1, fun k hk ↦ by
          (conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']); ring⟩
      exact (tendsto_congr' hev).mpr (by
        simpa using (tendsto_const_nhds (x := 2 * C)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (((tendsto_const_nhds (x := Real.pi / 2)).mul
        (hnat.comp (tendsto_natCast_atTop_atTop.comp pnat_val_tendsto_atTop))).trans_eq
        (by rw [mul_zero]))
      (fun n ↦ InnerProductGeometry.subspaceAngle_nonneg _ _) (fun n ↦ ?_)
    have hjordan := Real.mul_le_sin (InnerProductGeometry.subspaceAngle_nonneg (Φ 0 n) _)
      (InnerProductGeometry.subspaceAngle_le_pi_div_two (V := fssSpanExcept Φ 0 n) (by
        rw [fssSpanExcept_fin2 1 (by decide) n]
        exact (Submodule.ne_bot_iff _).mpr ⟨Φ 1 n, Submodule.subset_span rfl, hsol_ne 1 n⟩))
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    exact (le_trans (by field_simp; rfl)
      (mul_le_mul_of_nonneg_left hjordan (by positivity))).trans
      (mul_le_mul_of_nonneg_left (hsin_le n) (by positivity))
  rintro ⟨σ, hσ⟩
  obtain ⟨γ, hγ, k, hk, _, ρ, hρ, hfreq_lim⟩ := hσ 0
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hang_tend) γ hγ.1
  have hcnt_le : ∀ n : ℕ+, anglePrefixCount Φ 0 γ (k n) σ ≤ (M : ℕ) := fun n ↦ by
    classical
    refine (Finset.card_le_card (fun j hj ↦ ?_)).trans_eq (card_Icc_pnat_self M)
    rw [mem_anglePrefixFinset_iff] at hj; refine Finset.mem_Icc.mpr ⟨j.pos, ?_⟩
    by_contra hlt
    have hdist := hM (j * σ) ((not_le.mp hlt).le.trans
      (by change (j : ℕ) ≤ (j : ℕ) * (σ : ℕ); nlinarith [σ.pos]))
    rw [fssAngle_def, Real.dist_eq, sub_zero,
      abs_of_nonneg (InnerProductGeometry.subspaceAngle_nonneg (Φ 0 (j * σ)) _)] at hdist
    exact absurd hdist (not_lt.mpr hj.2)
  exact hρ.ne' (tendsto_nhds_unique hfreq_lim (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ((tendsto_const_div_pnat_zero (M : ℝ)).comp (strictMono_pnat_top hk))
    (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_right (by exact_mod_cast hcnt_le n) (Nat.cast_nonneg _))))

end AutonomousDiagonalExample

end Papers.arxiv_2106_14691
