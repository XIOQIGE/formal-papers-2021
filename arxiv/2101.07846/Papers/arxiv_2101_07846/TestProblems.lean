module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochen Schütz, David C. Seal, Jonas
   Zeifang, "Parallel-in-time high-order multiderivative IMEX solvers", arXiv:2101.07846 (v1),
   https://arxiv.org/abs/2101.07846, DOI: https://doi.org/10.1007/s10915-021-01733-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2101_07846.Algorithm
public import Papers.arxiv_2101_07846.Tableaus

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Benchmark Split ODE Test Problems and Analytical Properties (Sections 5 and 6.3)

Benchmark initial value problems and their analytical properties from Section 5 (`sec_numerics.tex`)
and Subsection 6.3 (`sec_results_modifications.tex:598-671`) of Schütz–Seal–Zeifang
(*Parallel-in-time high-order multiderivative IMEX solvers*, `arXiv:2101.07846v1`):
scalar convergence test ODE (`\eqref{eq:ODE_conv}`), Pareschi–Russo stiff IMEX system
(`\eqref{eq:PR_problem}`), stiff Van der Pol oscillator with well-prepared initial data and adaptive
stopping (`\eqref{eq:Vdp}`), and Arenstorf restricted three-body orbit with Jacobi conservation.

## Main declarations

- `convTestSplitODE`, `convTestPaperODE`, `convTestExactSol`, `convTestExactSol_pos`,
  `isSplitODESolution_convTestExactSol`, `isSplitODESolution_convTestPaperODE`: Subsection 5.1.
- `prPhiE`, `prPhiI`, `pareschiRussoSplitODE`, `lipschitzWith_prPhiE`, `lipschitzWith_prPhiI`,
  `existsUnique_pareschiRusso_solution`, `prPhiI_slowManifold_eq_zero`: Subsection 5.2.
- `vdpInit`, `vdpPhiE`, `vdpPhiI`, `vanDerPolSplitODE`, `vanDerPol_phi_init_eq`,
  `vanDerPol_dotPhi_init_eq`, `vanDerPol_init_derivatives_bounded`, `ShouldDoubleKmax`,
  `AdaptiveIterStop`, `norm_hbpcCorrectMap_sub_stage_le_of_stop`: Subsection 5.3.
- `arenstorfMu`, `arenstorfPeriod`, `arenstorfInit`, `AvoidsPrimaries`,
  `avoidsPrimaries_iff_pos_D1_D2`, `avoidsPrimaries_arenstorfInit`, `arenstorfSplitODE`,
  `arenstorfPaperODE`, `arenstorfJacobi`, `arenstorfJacobi_conserved`, `arenstorfL4`,
  `isSplitODESolution_arenstorfL4`, `exists_arenstorf_primaryAvoiding_solution`: Subsection 6.3.

## Source correspondence

- `sec_numerics.tex`: Subsections 5.1 (`L3-15`, `L136-144`),
  5.2 (`L210-223`), and 5.3 (`L439-458`).
- `sec_results_modifications.tex`: Subsection 6.3 (`L598-671`).

## Formalization Notes

None.
-/

public section

open scoped NNReal ContDiff

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

private lemma ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i <;> assumption

private noncomputable def clmFin2 (L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi ![L₀, L₁]

private lemma fderiv_fin2_apply (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {w : EuclideanSpace ℝ (Fin 2)} {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hf₀ : HasFDerivAt (fun x ↦ f x 0) L₀ w) (hf₁ : HasFDerivAt (fun x ↦ f x 1) L₁ w)
    (v : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ f w v = !₂[L₀ v, L₁ v] := by
  have hf : HasFDerivAt f (clmFin2 L₀ L₁) w := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
    intro i; rw [hasFDerivWithinAt_univ]; fin_cases i
    · simp only [Fin.zero_eta]; convert hf₀ using 1; ext u; rfl
    · simp only [Fin.mk_one]; convert hf₁ using 1; ext u; rfl
  rw [hf.fderiv]; exact ext_fin2 rfl rfl

private lemma hasDerivAt_coord {n : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin n)}
    {w' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hw : HasDerivAt w w' t) (i : Fin n) :
    HasDerivAt (fun τ ↦ w τ i) (w' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hw

private lemma continuousOn_coord {n : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ}
    (hw : ContinuousOn w s) (i : Fin n) : ContinuousOn (fun τ ↦ w τ i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hw

/-! ### Subsection 5.1: Scalar Convergence Test ODE (`\eqref{eq:ODE_conv}`) -/

/-- Scalar convergence test split ODE `w'(t) = -w^{-5/2}` on `[0, 1/4]` (`\eqref{eq:ODE_conv}`),
split into `Φ_I(w) = -(1 - α) w^{-5/2}` and `Φ_E(w) = -α w^{-5/2}`. -/
noncomputable def convTestSplitODE (w₀ α : ℝ) : SplitODE ℝ :=
  ⟨fun w ↦ -(1 - α) * w ^ (-(5 / 2 : ℝ)), fun w ↦ -α * w ^ (-(5 / 2 : ℝ)), w₀, 1 / 4⟩

@[simp, grind =] lemma convTestSplitODE_phiI (w₀ α w : ℝ) :
    (convTestSplitODE w₀ α).phiI w = -(1 - α) * w ^ (-(5 / 2 : ℝ)) := by rfl
@[simp, grind =] lemma convTestSplitODE_phiE (w₀ α w : ℝ) :
    (convTestSplitODE w₀ α).phiE w = -α * w ^ (-(5 / 2 : ℝ)) := by rfl
@[simp, grind =] lemma convTestSplitODE_w0 (w₀ α : ℝ) : (convTestSplitODE w₀ α).w0 = w₀ := by rfl
@[simp, grind =] lemma convTestSplitODE_tend (w₀ α : ℝ) :
    (convTestSplitODE w₀ α).tend = 1 / 4 := by rfl

/-- For every splitting parameter `α`, `(convTestSplitODE w₀ α).phi w = -w ^ (-(5 / 2 : ℝ))`. -/
theorem convTestSplitODE_phi (w₀ α w : ℝ) :
    (convTestSplitODE w₀ α).phi w = -w ^ (-(5 / 2 : ℝ)) := by
  simp only [SplitODE.phi_apply, convTestSplitODE_phiI, convTestSplitODE_phiE]; ring

/-- Paper benchmark instance of `\eqref{eq:ODE_conv}` with `w₀ = 1` and `α = 0.2 = 1 / 5`. -/
noncomputable def convTestPaperODE : SplitODE ℝ := convTestSplitODE 1 (1 / 5)
lemma convTestPaperODE_def : convTestPaperODE = convTestSplitODE 1 (1 / 5) := by rfl

/-- Analytical solution `w(t) = (-(7 / 2) t + w₀^{7 / 2})^{2 / 7}` of `\eqref{eq:ODE_conv}`. -/
noncomputable def convTestExactSol (w₀ t : ℝ) : ℝ :=
  (-(7 / 2 : ℝ) * t + w₀ ^ (7 / 2 : ℝ)) ^ (2 / 7 : ℝ)

@[simp, grind =] lemma convTestExactSol_apply (w₀ t : ℝ) :
    convTestExactSol w₀ t = (-(7 / 2 : ℝ) * t + w₀ ^ (7 / 2 : ℝ)) ^ (2 / 7 : ℝ) := by rfl

/-- Initial value identity `convTestExactSol w₀ 0 = w₀` for `0 ≤ w₀`. -/
theorem convTestExactSol_zero {w₀ : ℝ} (hw₀ : 0 ≤ w₀) : convTestExactSol w₀ 0 = w₀ := by
  rw [convTestExactSol_apply, mul_zero, zero_add, ← Real.rpow_mul hw₀]; norm_num

/-- Positivity of `-(7/2) t + w₀^{7/2}` and `convTestExactSol w₀ t` on `[0, 1/4]`. -/
theorem convTestExactSol_pos {w₀ t : ℝ} (hbound : (7 / 8 : ℝ) < w₀ ^ (7 / 2 : ℝ))
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    0 < -(7 / 2 : ℝ) * t + w₀ ^ (7 / 2 : ℝ) ∧ 0 < convTestExactSol w₀ t := by
  have hbase : 0 < -(7 / 2 : ℝ) * t + w₀ ^ (7 / 2 : ℝ) := by linarith [ht.2]
  exact ⟨hbase, Real.rpow_pos_of_pos hbase (2 / 7 : ℝ)⟩

/-- `convTestExactSol w₀` solves `convTestSplitODE w₀ α` on `[0, 1/4]` for every `α : ℝ` and every
initial value satisfying `0 < w₀` and `7 / 8 < w₀ ^ (7 / 2 : ℝ)`. -/
theorem isSplitODESolution_convTestExactSol (α : ℝ) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hbound : (7 / 8 : ℝ) < w₀ ^ (7 / 2 : ℝ)) :
    IsSplitODESolution (convTestSplitODE w₀ α) (convTestExactSol w₀) := by
  rw [isSplitODESolution_iff, convTestSplitODE_tend, convTestSplitODE_w0]
  refine ⟨?_, fun t ht ↦ ?_, convTestExactSol_zero hw₀.le⟩
  · exact (((continuous_const.mul continuous_id).add continuous_const).continuousOn).rpow_const
      fun τ hτ ↦ Or.inl (convTestExactSol_pos hbound hτ).1.ne'
  · have hbase := (convTestExactSol_pos hbound ⟨ht.1.le, ht.2.le⟩).1
    have hu : HasDerivAt (fun τ : ℝ ↦ -(7 / 2 : ℝ) * τ + w₀ ^ (7 / 2 : ℝ)) (-(7 / 2 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(7 / 2 : ℝ))).add_const (w₀ ^ (7 / 2 : ℝ))
    refine (hu.rpow_const (p := (2 / 7 : ℝ)) (Or.inl hbase.ne')).congr_deriv ?_
    rw [convTestSplitODE_phi, convTestExactSol_apply, ← Real.rpow_mul hbase.le]; norm_num

/-- Specialization of `isSplitODESolution_convTestExactSol` to `convTestPaperODE`. -/
theorem isSplitODESolution_convTestPaperODE :
    IsSplitODESolution convTestPaperODE (convTestExactSol 1) := by
  rw [convTestPaperODE_def]
  exact isSplitODESolution_convTestExactSol (1 / 5) zero_lt_one (by norm_num)

/-- Explicit stage-zero preservation of `IsHBPCPredict` for `hbTableau4`, `hbTableau6`, and
`hbTableau8` (`sec_numerics.tex:136-144`). -/
theorem isHBPCPredict_stage_zero_tableaus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ode : SplitODE E) (dt : ℝ) (u₀ : E) {W₄ : Fin 2 → E} {W₆ : Fin 3 → E} {W₈ : Fin 4 → E}
    (h₄ : IsHBPCPredict ode hbTableau4 dt u₀ W₄) (h₆ : IsHBPCPredict ode hbTableau6 dt u₀ W₆)
    (h₈ : IsHBPCPredict ode hbTableau8 dt u₀ W₈) : W₄ 0 = u₀ ∧ W₆ 0 = u₀ ∧ W₈ 0 = u₀ := by
  rw [isHBPCPredict_iff] at h₄ h₆ h₈
  exact ⟨by simpa [hbpcPredictMap_apply] using (h₄ 0).symm,
    by simpa [hbpcPredictMap_apply] using (h₆ 0).symm,
    by simpa [hbpcPredictMap_apply] using (h₈ 0).symm⟩

/-! ### Subsection 5.2: Pareschi–Russo Stiff IMEX System (`\eqref{eq:PR_problem}`) -/

/-- Explicit non-stiff vector field `Φ_E(w) = (-w₂, w₁)` of the Pareschi–Russo system. -/
noncomputable def prPhiE (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-w 1, w 0]

/-- Implicit stiff vector field `Φ_I(w) = (0, (sin w₁ - w₂) / ε)` of the Pareschi–Russo system. -/
noncomputable def prPhiI (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, (Real.sin (w 0) - w 1) / ε]

/-- Pareschi–Russo split initial value problem (`\eqref{eq:PR_problem}`) on `[0, 5]`. -/
noncomputable def pareschiRussoSplitODE (ε : ℝ) : SplitODE (EuclideanSpace ℝ (Fin 2)) :=
  ⟨prPhiI ε, prPhiE, !₂[Real.pi / 2, 1], 5⟩

section
variable (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2))
@[simp, grind =] lemma prPhiE_apply_zero : prPhiE w 0 = -w 1 := by rfl
@[simp, grind =] lemma prPhiE_apply_one : prPhiE w 1 = w 0 := by rfl
@[simp, grind =] lemma prPhiI_apply_zero : prPhiI ε w 0 = 0 := by rfl
@[simp, grind =] lemma prPhiI_apply_one : prPhiI ε w 1 = (Real.sin (w 0) - w 1) / ε := by rfl
@[simp, grind =] lemma pareschiRussoSplitODE_phiI : (pareschiRussoSplitODE ε).phiI = prPhiI ε := by
  rfl
@[simp, grind =] lemma pareschiRussoSplitODE_phiE : (pareschiRussoSplitODE ε).phiE = prPhiE := by
  rfl
@[simp, grind =] lemma pareschiRussoSplitODE_w0 :
    (pareschiRussoSplitODE ε).w0 = !₂[Real.pi / 2, 1] := by rfl
@[simp, grind =] lemma pareschiRussoSplitODE_tend : (pareschiRussoSplitODE ε).tend = 5 := by rfl
end

/-- Full right-hand side `Φ(w) = (-w₂, w₁ + (sin w₁ - w₂) / ε)` of `pareschiRussoSplitODE ε`. -/
theorem pareschiRusso_phi_apply (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (pareschiRussoSplitODE ε).phi w = !₂[-w 1, w 0 + (Real.sin (w 0) - w 1) / ε] := by
  refine ext_fin2 (by simp [SplitODE.phi_apply]) ?_
  simp only [SplitODE.phi_apply, pareschiRussoSplitODE_phiI, pareschiRussoSplitODE_phiE,
    PiLp.add_apply, prPhiI_apply_one, prPhiE_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Smoothness (`C^∞`) of `prPhiE`. -/
theorem contDiff_prPhiE : ContDiff ℝ ∞ prPhiE :=
  contDiff_piLp' 2 fun i ↦ by
    fin_cases i; exacts [(contDiff_piLp_apply 2 (i := 1)).neg, contDiff_piLp_apply 2 (i := 0)]

/-- Smoothness (`C^∞`) of `prPhiI ε`. -/
theorem contDiff_prPhiI (ε : ℝ) : ContDiff ℝ ∞ (prPhiI ε) :=
  contDiff_piLp' 2 fun i ↦ by
    fin_cases i; exacts [contDiff_const,
      ((Real.contDiff_sin.comp (contDiff_piLp_apply 2 (i := 0))).sub
        (contDiff_piLp_apply 2 (i := 1))).div_const ε]

/-- Global `1`-Lipschitz continuity of `prPhiE` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_prPhiE : LipschitzWith 1 prPhiE :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg,
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [prPhiE_apply_zero, prPhiE_apply_one, Real.dist_eq, sq_abs]; exact le_of_eq (by ring)

/-- Global `(√2 / ε)`-Lipschitz continuity of `prPhiI ε` on `EuclideanSpace ℝ (Fin 2)` (`0 < ε`). -/
theorem lipschitzWith_prPhiI {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨Real.sqrt 2 / ε, div_nonneg (Real.sqrt_nonneg 2) hε.le⟩ (prPhiI ε) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (prPhiI ε x) (prPhiI ε y) ≤ (Real.sqrt 2 / ε) * dist x y
    have hc := mul_nonneg (div_nonneg (Real.sqrt_nonneg 2) hε.le) (dist_nonneg (x := x) (y := y))
    rw [← sq_le_sq₀ dist_nonneg hc, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [prPhiI_apply_zero, prPhiI_apply_one, Real.dist_eq, sub_self, abs_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sq_abs]
    have hsin := sq_le_sq.mpr (Real.abs_sin_sub_sin_le (x 0) (y 0))
    have hnum : (Real.sin (x 0) - x 1 - (Real.sin (y 0) - y 1)) ^ 2 ≤
        2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      nlinarith [sq_nonneg ((Real.sin (x 0) - Real.sin (y 0)) + (x 1 - y 1))]
    have hdiv : ((Real.sin (x 0) - x 1) / ε - (Real.sin (y 0) - y 1) / ε) ^ 2 =
        (Real.sin (x 0) - x 1 - (Real.sin (y 0) - y 1)) ^ 2 / ε ^ 2 := by ring
    exact hdiv.trans_le ((div_le_div_of_nonneg_right hnum (sq_nonneg ε)).trans_eq (by ring))

/-- Global Lipschitz continuity of `(pareschiRussoSplitODE ε).phi` for `0 < ε`. -/
theorem lipschitzWith_pareschiRusso_phi {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (⟨Real.sqrt 2 / ε, div_nonneg (Real.sqrt_nonneg 2) hε.le⟩ + 1)
      (pareschiRussoSplitODE ε).phi :=
  lipschitzWith_phi (lipschitzWith_prPhiI hε) lipschitzWith_prPhiE

/-- Global existence and uniqueness (`∃!`) of a smooth trajectory solving the Pareschi–Russo
system on all of `ℝ` (`0 < ε`), witnessed by `(pareschiRussoSplitODE ε).exactSol`. -/
theorem existsUnique_pareschiRusso_solution {ε : ℝ} (hε : 0 < ε) :
    ∃! w : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t : ℝ, HasDerivAt w ((pareschiRussoSplitODE ε).phi (w t)) t) ∧
        w 0 = (pareschiRussoSplitODE ε).w0 := by
  let hΦ := lipschitzWith_pareschiRusso_phi hε
  refine ⟨(pareschiRussoSplitODE ε).exactSol hΦ,
    ⟨hasDerivAt_exactSol (pareschiRussoSplitODE ε) hΦ,
      exactSol_zero (pareschiRussoSplitODE ε) hΦ⟩, fun w ⟨hw_deriv, hw_zero⟩ ↦ ?_⟩
  funext t; rw [SplitODE.exactSol_apply, ← hw_zero]; exact TauCeti.eq_flowOfLipschitz hΦ hw_deriv t

/-- Smoothness (`C^∞`) and `IsSplitODESolution` satisfaction of the Pareschi–Russo exact flow. -/
theorem contDiff_and_isSplitODESolution_pareschiRusso {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ ((pareschiRussoSplitODE ε).exactSol (lipschitzWith_pareschiRusso_phi hε)) ∧
      IsSplitODESolution (pareschiRussoSplitODE ε)
        ((pareschiRussoSplitODE ε).exactSol (lipschitzWith_pareschiRusso_phi hε)) :=
  ⟨contDiff_exactSol (pareschiRussoSplitODE ε) (lipschitzWith_pareschiRusso_phi hε)
      (contDiff_prPhiI ε) contDiff_prPhiE,
    isSplitODESolution_exactSol (pareschiRussoSplitODE ε) (lipschitzWith_pareschiRusso_phi hε)⟩

/-- Explicit Fréchet derivative evaluation `fderiv ℝ prPhiE w v = !₂[-v 1, v 0]`. -/
theorem fderiv_prPhiE_apply (w v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ prPhiE w v = !₂[-v 1, v 0] :=
  fderiv_fin2_apply prPhiE (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.neg
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt v

/-- Explicit Fréchet derivative evaluation of `prPhiI ε` at `w` in direction `v`. -/
theorem fderiv_prPhiI_apply (ε : ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (prPhiI ε) w v = !₂[0, (Real.cos (w 0) * v 0 - v 1) / ε] := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hf₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ prPhiI ε x 0)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) w := hasFDerivAt_const (0 : ℝ) w
  have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 0))
      (Real.cos (w 0) • p₀) w := by
    convert (Real.hasDerivAt_sin (w 0)).comp_hasFDerivAt w p₀.hasFDerivAt using 1
    ext (u : EuclideanSpace ℝ (Fin 2)); simp [p₀]
  have hf₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ prPhiI ε x 1)
      ((ε⁻¹ : ℝ) • (Real.cos (w 0) • p₀ - p₁)) w :=
    ((hsin.sub p₁.hasFDerivAt).const_smul ε⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [prPhiI_apply_one, div_eq_inv_mul, p₁])
  refine (fderiv_fin2_apply (prPhiI ε) hf₀ hf₁ v).trans (ext_fin2 rfl ?_)
  simp [p₀, p₁, div_eq_inv_mul]

/-- Explicit formula for `(pareschiRussoSplitODE ε).dPhie w`. -/
theorem pareschiRusso_dPhie_apply (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (pareschiRussoSplitODE ε).dPhie w = !₂[-(w 0 + (Real.sin (w 0) - w 1) / ε), -w 1] := by
  rw [SplitODE.dPhie_apply, pareschiRussoSplitODE_phiE, fderiv_prPhiE_apply,
    pareschiRusso_phi_apply]; exact ext_fin2 rfl rfl

/-- Explicit formula for `(pareschiRussoSplitODE ε).dPhii w`. -/
theorem pareschiRusso_dPhii_apply (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (pareschiRussoSplitODE ε).dPhii w =
      !₂[0, (-Real.cos (w 0) * w 1 - (w 0 + (Real.sin (w 0) - w 1) / ε)) / ε] := by
  rw [SplitODE.dPhii_apply, pareschiRussoSplitODE_phiI, fderiv_prPhiI_apply,
    pareschiRusso_phi_apply]
  refine ext_fin2 rfl ?_; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Slow-manifold equilibrium property: `prPhiI ε !₂[w₁, sin w₁] = 0`. -/
theorem prPhiI_slowManifold_eq_zero (ε w₁ : ℝ) : prPhiI ε !₂[w₁, Real.sin w₁] = 0 :=
  ext_fin2 rfl (by simp)

/-- The Pareschi–Russo initial state `w₀ = (π / 2, 1)` lies on the slow manifold `w₂ = sin w₁`. -/
theorem prPhiI_pareschiRusso_w0_eq_zero (ε : ℝ) :
    prPhiI ε (pareschiRussoSplitODE ε).w0 = 0 := by
  have hw0 : (pareschiRussoSplitODE ε).w0 = !₂[Real.pi / 2, Real.sin (Real.pi / 2)] :=
    ext_fin2 rfl (by simp [Real.sin_pi_div_two])
  rw [hw0]; exact prPhiI_slowManifold_eq_zero ε (Real.pi / 2)

/-- Reduced limit vector field along `w₂ = sin w₁`: `(pareschiRussoSplitODE ε).phi` equals
`!₂[-sin w₁, w₁]`, so the slow variable satisfies `w₁' = -sin w₁`. -/
theorem pareschiRusso_phi_slowManifold (ε w₁ : ℝ) :
    (pareschiRussoSplitODE ε).phi !₂[w₁, Real.sin w₁] = !₂[-Real.sin w₁, w₁] := by
  rw [SplitODE.phi_apply, pareschiRussoSplitODE_phiI, pareschiRussoSplitODE_phiE,
    prPhiI_slowManifold_eq_zero, zero_add]; exact ext_fin2 rfl rfl

/-! ### Subsection 5.3: Stiff Van der Pol Equation, Well-Prepared Data & Adaptive Stopping -/

/-- Well-prepared initial condition `w₀(ε) = (2, -2/3 + (10/81) ε)` (`\eqref{eq:Vdp}`). -/
noncomputable def vdpInit (ε : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[2, -2 / 3 + (10 / 81 : ℝ) * ε]

/-- Explicit non-stiff vector field `Φ_E(w) = (w₂, 0)` of the Van der Pol system. -/
noncomputable def vdpPhiE (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[w 1, 0]

/-- Implicit stiff vector field `Φ_I(w) = (0, ((1 - w₁²) w₂ - w₁) / ε)` of Van der Pol. -/
noncomputable def vdpPhiI (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, ((1 - w 0 ^ 2) * w 1 - w 0) / ε]

/-- Van der Pol split initial value problem (`\eqref{eq:Vdp}`) on `[0, 1/2]` with `vdpInit ε`. -/
noncomputable def vanDerPolSplitODE (ε : ℝ) : SplitODE (EuclideanSpace ℝ (Fin 2)) :=
  ⟨vdpPhiI ε, vdpPhiE, vdpInit ε, 1 / 2⟩

section
variable (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2))
@[simp, grind =] lemma vdpInit_apply_zero : vdpInit ε 0 = 2 := by rfl
@[simp, grind =] lemma vdpInit_apply_one : vdpInit ε 1 = -2 / 3 + (10 / 81 : ℝ) * ε := by rfl
@[simp, grind =] lemma vdpPhiE_apply_zero : vdpPhiE w 0 = w 1 := by rfl
@[simp, grind =] lemma vdpPhiE_apply_one : vdpPhiE w 1 = 0 := by rfl
@[simp, grind =] lemma vdpPhiI_apply_zero : vdpPhiI ε w 0 = 0 := by rfl
@[simp, grind =] lemma vdpPhiI_apply_one : vdpPhiI ε w 1 = ((1 - w 0 ^ 2) * w 1 - w 0) / ε := by rfl
@[simp, grind =] lemma vanDerPolSplitODE_phiI : (vanDerPolSplitODE ε).phiI = vdpPhiI ε := by rfl
@[simp, grind =] lemma vanDerPolSplitODE_phiE : (vanDerPolSplitODE ε).phiE = vdpPhiE := by rfl
@[simp, grind =] lemma vanDerPolSplitODE_w0 : (vanDerPolSplitODE ε).w0 = vdpInit ε := by rfl
@[simp, grind =] lemma vanDerPolSplitODE_tend : (vanDerPolSplitODE ε).tend = 1 / 2 := by rfl
end

/-- Full right-hand side `Φ(w) = (w₂, ((1 - w₁²) w₂ - w₁) / ε)` of `vanDerPolSplitODE ε`. -/
theorem vanDerPol_phi_apply (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (vanDerPolSplitODE ε).phi w = !₂[w 1, ((1 - w 0 ^ 2) * w 1 - w 0) / ε] :=
  ext_fin2 (by simp [SplitODE.phi_apply]) (by simp [SplitODE.phi_apply])

/-- Smoothness (`C^∞`) of `vdpPhiE`. -/
theorem contDiff_vdpPhiE : ContDiff ℝ ∞ vdpPhiE :=
  contDiff_piLp' 2 fun i ↦ by fin_cases i; exacts [contDiff_piLp_apply 2 (i := 1), contDiff_const]

/-- Smoothness (`C^∞`) of `vdpPhiI ε`. -/
theorem contDiff_vdpPhiI (ε : ℝ) : ContDiff ℝ ∞ (vdpPhiI ε) :=
  contDiff_piLp' 2 fun i ↦ by
    fin_cases i
    · exact contDiff_const
    · have h₀ := contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (E := fun _ : Fin 2 ↦ ℝ) 2 (i := 0)
      have h₁ := contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (E := fun _ : Fin 2 ↦ ℝ) 2 (i := 1)
      exact (((contDiff_const.sub (h₀.pow 2)).mul h₁).sub h₀).div_const ε

/-- Explicit Fréchet derivative evaluation `fderiv ℝ vdpPhiE w v = !₂[v 1, 0]`. -/
theorem fderiv_vdpPhiE_apply (w v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ vdpPhiE w v = !₂[v 1, 0] :=
  fderiv_fin2_apply vdpPhiE (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    (hasFDerivAt_const (0 : ℝ) w) v

/-- Explicit Fréchet derivative evaluation of `vdpPhiI ε` at `w` in direction `v`. -/
theorem fderiv_vdpPhiI_apply (ε : ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (vdpPhiI ε) w v = !₂[0, ((-2 * w 0 * w 1 - 1) * v 0 + (1 - w 0 ^ 2) * v 1) / ε] := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hf₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ vdpPhiI ε x 0)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) w := hasFDerivAt_const (0 : ℝ) w
  have hsq := p₀.hasFDerivAt (x := w).mul p₀.hasFDerivAt
  have hraw := ((((hasFDerivAt_const (1 : ℝ) w).sub hsq).mul p₁.hasFDerivAt).sub
    p₀.hasFDerivAt).const_smul ε⁻¹
  have hf₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ vdpPhiI ε x 1)
      ((ε⁻¹ : ℝ) • (((1 - w 0 * w 0) • p₁ + w 1 • (0 - (w 0 • p₀ + w 0 • p₀))) - p₀)) w :=
    hraw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [vdpPhiI_apply_one, div_eq_inv_mul, sq, p₀, p₁])
  refine (fderiv_fin2_apply (vdpPhiI ε) hf₀ hf₁ v).trans (ext_fin2 rfl ?_)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, smul_apply, sub_apply, add_apply,
    zero_apply, p₀, p₁, EuclideanSpace.coe_proj, smul_eq_mul, sq]; ring

/-- Explicit formula for `(vanDerPolSplitODE ε).dPhie w`. -/
theorem vanDerPol_dPhie_apply (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (vanDerPolSplitODE ε).dPhie w = !₂[((1 - w 0 ^ 2) * w 1 - w 0) / ε, 0] := by
  rw [SplitODE.dPhie_apply, vanDerPolSplitODE_phiE, fderiv_vdpPhiE_apply, vanDerPol_phi_apply]
  exact ext_fin2 rfl rfl

/-- Explicit formula for `(vanDerPolSplitODE ε).dPhii w`. -/
theorem vanDerPol_dPhii_apply (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (vanDerPolSplitODE ε).dPhii w =
      !₂[0, ((-2 * w 0 * w 1 - 1) * w 1 + (1 - w 0 ^ 2) * (((1 - w 0 ^ 2) * w 1 - w 0) / ε)) /
        ε] := by
  rw [SplitODE.dPhii_apply, vanDerPolSplitODE_phiI, fderiv_vdpPhiI_apply, vanDerPol_phi_apply]
  exact ext_fin2 rfl rfl

/-- First-order asymptotic well-preparedness of `vdpInit ε`: for `ε ≠ 0`, `ε⁻¹` cancels in
`Φ(w₀(ε)) = (-2/3 + (10/81) ε, -10/27)`. -/
theorem vanDerPol_phi_init_eq {ε : ℝ} (hε : ε ≠ 0) :
    (vanDerPolSplitODE ε).phi (vdpInit ε) = !₂[-2 / 3 + (10 / 81 : ℝ) * ε, -10 / 27] := by
  rw [vanDerPol_phi_apply]; refine ext_fin2 rfl ?_
  change ((1 - vdpInit ε 0 ^ 2) * vdpInit ε 1 - vdpInit ε 0) / ε = -10 / 27
  rw [vdpInit_apply_zero, vdpInit_apply_one]; field_simp [hε]; ring

/-- Second-order asymptotic well-preparedness of `vdpInit ε`: for `ε ≠ 0`, both `ε⁻¹` and `ε⁻²`
cancel in `\dot Φ(w₀(ε)) = (-10/27, 130/243 - (400/6561) ε)`. -/
theorem vanDerPol_dotPhi_init_eq {ε : ℝ} (hε : ε ≠ 0) :
    (vanDerPolSplitODE ε).dotPhi (vdpInit ε) =
      !₂[-10 / 27, 130 / 243 - (400 / 6561 : ℝ) * ε] := by
  rw [SplitODE.dotPhi_apply, vanDerPol_dPhii_apply, vanDerPol_dPhie_apply]
  refine ext_fin2 ?_ ?_
  · change 0 + ((1 - vdpInit ε 0 ^ 2) * vdpInit ε 1 - vdpInit ε 0) / ε = -10 / 27
    rw [vdpInit_apply_zero, vdpInit_apply_one]; field_simp [hε]; ring
  · change ((-2 * vdpInit ε 0 * vdpInit ε 1 - 1) * vdpInit ε 1 +
        (1 - vdpInit ε 0 ^ 2) * (((1 - vdpInit ε 0 ^ 2) * vdpInit ε 1 - vdpInit ε 0) / ε)) / ε +
        0 = 130 / 243 - (400 / 6561 : ℝ) * ε
    rw [vdpInit_apply_zero, vdpInit_apply_one]; field_simp [hε]; ring

/-- Explicit `ε`-uniform bound `‖Φ(w₀(ε))‖ ≤ 1` and `‖\dot Φ(w₀(ε))‖ ≤ 1` for all `ε ∈ (0, 1]`. -/
theorem norm_vanDerPol_init_derivatives_le_one {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ‖(vanDerPolSplitODE ε).phi (vdpInit ε)‖ ≤ 1 ∧
      ‖(vanDerPolSplitODE ε).dotPhi (vdpInit ε)‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [vanDerPol_phi_init_eq hε.1.ne', ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (-2 / 3 + (10 / 81 : ℝ) * ε) ^ 2 + (-10 / 27 : ℝ) ^ 2 ≤ 1 ^ 2; nlinarith [hε.1, hε.2]
  · rw [vanDerPol_dotPhi_init_eq hε.1.ne', ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (-10 / 27 : ℝ) ^ 2 + (130 / 243 - (400 / 6561 : ℝ) * ε) ^ 2 ≤ 1 ^ 2
    nlinarith [hε.1, hε.2]

/-- Stiffness-independent uniform bound on `Φ(w₀(ε))` and `\dot Φ(w₀(ε))` over `ε ∈ (0, 1]`. -/
theorem vanDerPol_init_derivatives_bounded :
    ∃ M₀ : ℝ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖(vanDerPolSplitODE ε).phi (vdpInit ε)‖ ≤ M₀ ∧
        ‖(vanDerPolSplitODE ε).dotPhi (vdpInit ε)‖ ≤ M₀ :=
  ⟨1, fun _ hε ↦ norm_vanDerPol_init_derivatives_le_one hε⟩

/-- Relative-difference `k_max`-doubling criterion (`sec_numerics.tex:451-455`). -/
def ShouldDoubleKmax (errKmax errHalf : ℝ) : Prop := |errKmax - errHalf| / errKmax > (1 / 100 : ℝ)
@[simp, grind =] lemma shouldDoubleKmax_iff {errKmax errHalf : ℝ} :
    ShouldDoubleKmax errKmax errHalf ↔ |errKmax - errHalf| / errKmax > (1 / 100 : ℝ) := by rfl

/-- Equivalent non-doubling characterization for `0 < errKmax`. -/
theorem not_shouldDoubleKmax_iff {errKmax errHalf : ℝ} (hpos : 0 < errKmax) :
    ¬ ShouldDoubleKmax errKmax errHalf ↔ |errKmax - errHalf| ≤ (1 / 100 : ℝ) * errKmax := by
  rw [shouldDoubleKmax_iff, gt_iff_lt, not_lt, div_le_iff₀ hpos]

/-- When `0 < errKmax` and `¬ ShouldDoubleKmax errKmax errHalf`, `errHalf` is within `1%`. -/
theorem errHalf_bounds_of_not_shouldDoubleKmax {errKmax errHalf : ℝ} (hpos : 0 < errKmax)
    (h : ¬ ShouldDoubleKmax errKmax errHalf) :
    (99 / 100 : ℝ) * errKmax ≤ errHalf ∧ errHalf ≤ (101 / 100 : ℝ) * errKmax := by
  have habs := abs_le.mp ((not_shouldDoubleKmax_iff hpos).mp h)
  exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

/-- Practical iterate-difference stopping criterion (`sec_numerics.tex:456-458`). -/
def AdaptiveIterStop {E : Type*} [NormedAddCommGroup E] (tol : ℝ) (wPrev wCurr : E) : Prop :=
  ‖wCurr - wPrev‖ ≤ tol
@[simp, grind =] lemma adaptiveIterStop_iff {E : Type*} [NormedAddCommGroup E] {tol : ℝ}
    {wPrev wCurr : E} : AdaptiveIterStop tol wPrev wCurr ↔ ‖wCurr - wPrev‖ ≤ tol := by rfl

/-- Banach contraction a posteriori bound `‖F wPrev - wLim‖ ≤ (θ / (1 - θ)) * ‖F wPrev - wPrev‖`. -/
theorem norm_apply_sub_fixedPoint_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) {F : E → E} (hF : ContractingWith ⟨θ, hθ.1⟩ F)
    (wPrev : E) : ‖F wPrev - hF.fixedPoint F‖ ≤ (θ / (1 - θ)) * ‖F wPrev - wPrev‖ := by
  set wLim := hF.fixedPoint F
  have hlip : ‖F wPrev - wLim‖ ≤ θ * ‖wPrev - wLim‖ := by
    have hd : dist (F wPrev) (F wLim) ≤ θ * dist wPrev wLim := hF.2.dist_le_mul wPrev wLim
    have hfix : F wLim = wLim := hF.fixedPoint_isFixedPt.eq
    rwa [hfix, dist_eq_norm, dist_eq_norm] at hd
  have htri : ‖wPrev - wLim‖ ≤ ‖F wPrev - wPrev‖ + ‖F wPrev - wLim‖ := by
    rw [norm_sub_rev (F wPrev) wPrev]; exact norm_sub_le_norm_sub_add_norm_sub wPrev (F wPrev) wLim
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hθ.2)]; nlinarith [hθ.1]

/-- If `wCurr = hbpcCorrectMap ode T dt Wprev uNext l wPrev` satisfies `AdaptiveIterStop tol`,
its error relative to `hbpcCorrectStage` is bounded by `(θ / (1 - θ)) * tol`. -/
theorem norm_hbpcCorrectMap_sub_stage_le_of_stop {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (Wprev : Fin (M + 1) → E) (uNext : E) (l : Fin (M + 1)) {tol : ℝ} (wPrev : E)
    (hstop : AdaptiveIterStop tol wPrev (hbpcCorrectMap ode T dt Wprev uNext l wPrev)) :
    ‖hbpcCorrectMap ode T dt Wprev uNext l wPrev -
        hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext l‖ ≤ (θ / (1 - θ)) * tol := by
  have hapost := norm_apply_sub_fixedPoint_le hθ
    (contractingWith_hbpcCorrectMap ode T hI hdI hθ hdt Wprev uNext l) wPrev
  rw [← hbpcCorrectStage_def] at hapost
  exact hapost.trans (mul_le_mul_of_nonneg_left hstop (div_nonneg hθ.1 (sub_nonneg.mpr hθ.2.le)))

/-! ### Subsection 6.3: Arenstorf Three-Body Orbit & Jacobi Integral Conservation -/

/-- Mass ratio `μ = 0.012277471` of the Arenstorf three-body benchmark. -/
noncomputable def arenstorfMu : ℝ := 0.012277471
lemma arenstorfMu_def : arenstorfMu = 0.012277471 := by rfl

/-- Orbital period `T_end = 17.065216560159` of the Arenstorf periodic orbit. -/
noncomputable def arenstorfPeriod : ℝ := 17.065216560159
lemma arenstorfPeriod_def : arenstorfPeriod = 17.065216560159 := by rfl

/-- Initial Arenstorf state `w₀ = (0.994, 0, 0, -2.001585106379)` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def arenstorfInit : EuclideanSpace ℝ (Fin 4) := !₂[0.994, 0, 0, -2.001585106379]
lemma arenstorfInit_def : arenstorfInit = !₂[0.994, 0, 0, -2.001585106379] := by rfl

/-- Squared distance `r₁² = (w₁ + μ)² + w₂²` to the first primary at `(-μ, 0)`. -/
def arenstorfR1Sq (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : ℝ := (w 0 + μ) ^ 2 + w 1 ^ 2

/-- Squared distance `r₂² = (w₁ - (1 - μ))² + w₂²` to the second primary at `(1 - μ, 0)`. -/
def arenstorfR2Sq (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : ℝ := (w 0 - (1 - μ)) ^ 2 + w 1 ^ 2

/-- Cubed distance `D₁ = ((w₁ + μ)² + w₂²)^{3/2}` (`sec_results_modifications.tex:605`). -/
noncomputable def arenstorfD1 (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (arenstorfR1Sq μ w) ^ (3 / 2 : ℝ)

/-- Cubed distance `D₂ = ((w₁ - (1 - μ))² + w₂²)^{3/2}` (`sec_results_modifications.tex:605`). -/
noncomputable def arenstorfD2 (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (arenstorfR2Sq μ w) ^ (3 / 2 : ℝ)

/-- Collision-avoidance condition ensuring `(w 0, w 1)` avoids `(-μ, 0)` and `(1 - μ, 0)`. -/
def AvoidsPrimaries (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : Prop :=
  (w 0 + μ ≠ 0 ∨ w 1 ≠ 0) ∧ (w 0 - (1 - μ) ≠ 0 ∨ w 1 ≠ 0)

section
variable (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4))
@[simp, grind =] lemma arenstorfR1Sq_apply : arenstorfR1Sq μ w = (w 0 + μ) ^ 2 + w 1 ^ 2 := by rfl
@[simp, grind =] lemma arenstorfR2Sq_apply :
    arenstorfR2Sq μ w = (w 0 - (1 - μ)) ^ 2 + w 1 ^ 2 := by rfl
@[simp, grind =] lemma arenstorfD1_apply : arenstorfD1 μ w = (arenstorfR1Sq μ w) ^ (3 / 2 : ℝ) := by
  rfl
@[simp, grind =] lemma arenstorfD2_apply : arenstorfD2 μ w = (arenstorfR2Sq μ w) ^ (3 / 2 : ℝ) := by
  rfl
end

@[simp, grind =] lemma avoidsPrimaries_iff {μ : ℝ} {w : EuclideanSpace ℝ (Fin 4)} :
    AvoidsPrimaries μ w ↔ (w 0 + μ ≠ 0 ∨ w 1 ≠ 0) ∧ (w 0 - (1 - μ) ≠ 0 ∨ w 1 ≠ 0) := by rfl

private lemma add_sq_pos_iff {a b : ℝ} : a ≠ 0 ∨ b ≠ 0 ↔ 0 < a ^ 2 + b ^ 2 :=
  ⟨fun h ↦ h.elim (fun ha ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b))
      (fun hb ↦ add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)),
    fun h ↦ by by_contra! h0; rcases h0 with ⟨rfl, rfl⟩; norm_num at h⟩

private lemma rpow_three_halves_pos_iff {r : ℝ} (hr : 0 ≤ r) : 0 < r ^ (3 / 2 : ℝ) ↔ 0 < r :=
  ⟨fun hp ↦ (eq_or_lt_of_le hr).elim (fun h0 ↦ by subst h0; norm_num at hp) id,
    fun hp ↦ Real.rpow_pos_of_pos hp (3 / 2 : ℝ)⟩

/-- Equivalence between `AvoidsPrimaries μ w` and positivity of `arenstorfR1Sq` and
`arenstorfR2Sq`. -/
theorem avoidsPrimaries_iff_pos_R1Sq_R2Sq {μ : ℝ} {w : EuclideanSpace ℝ (Fin 4)} :
    AvoidsPrimaries μ w ↔ 0 < arenstorfR1Sq μ w ∧ 0 < arenstorfR2Sq μ w := by
  rw [avoidsPrimaries_iff, arenstorfR1Sq_apply, arenstorfR2Sq_apply, add_sq_pos_iff, add_sq_pos_iff]

/-- Equivalence between `AvoidsPrimaries μ w` and strict positivity of `arenstorfD1` and
`arenstorfD2`. -/
theorem avoidsPrimaries_iff_pos_D1_D2 {μ : ℝ} {w : EuclideanSpace ℝ (Fin 4)} :
    AvoidsPrimaries μ w ↔ 0 < arenstorfD1 μ w ∧ 0 < arenstorfD2 μ w := by
  have h1 : 0 ≤ arenstorfR1Sq μ w := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ arenstorfR2Sq μ w := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [avoidsPrimaries_iff_pos_R1Sq_R2Sq, arenstorfD1_apply, arenstorfD2_apply,
    rpow_three_halves_pos_iff h1, rpow_three_halves_pos_iff h2]

/-- The paper's initial condition `arenstorfInit` avoids both primaries for `arenstorfMu`. -/
theorem avoidsPrimaries_arenstorfInit : AvoidsPrimaries arenstorfMu arenstorfInit := by
  rw [avoidsPrimaries_iff, arenstorfMu_def, arenstorfInit_def]
  exact ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩

/-- Explicit linear/Coriolis/centrifugal part `Φ_E(w) = (w₃, w₄, w₁ + 2 w₄, w₂ - 2 w₃)` of the
Arenstorf splitting (`sec_results_modifications.tex:600-611`). -/
noncomputable def arenstorfPhiE (w : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[w 2, w 3, w 0 + 2 * w 3, w 1 - 2 * w 2]

/-- Implicitly treated gravitational terms divided by `D₁` or `D₂` in the Arenstorf splitting. -/
noncomputable def arenstorfPhiI (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[0, 0, -(1 - μ) * ((w 0 + μ) / arenstorfD1 μ w) - μ * ((w 0 - (1 - μ)) / arenstorfD2 μ w),
    -(1 - μ) * (w 1 / arenstorfD1 μ w) - μ * (w 1 / arenstorfD2 μ w)]

/-- Arenstorf split initial value problem (`sec_results_modifications.tex:600-611`). -/
noncomputable def arenstorfSplitODE (μ tend : ℝ) (w₀ : EuclideanSpace ℝ (Fin 4)) :
    SplitODE (EuclideanSpace ℝ (Fin 4)) := ⟨arenstorfPhiI μ, arenstorfPhiE, w₀, tend⟩

/-- Benchmark Arenstorf split ODE with `arenstorfMu`, `arenstorfPeriod`, and `arenstorfInit`. -/
noncomputable def arenstorfPaperODE : SplitODE (EuclideanSpace ℝ (Fin 4)) :=
  arenstorfSplitODE arenstorfMu arenstorfPeriod arenstorfInit
lemma arenstorfPaperODE_def :
    arenstorfPaperODE = arenstorfSplitODE arenstorfMu arenstorfPeriod arenstorfInit := by rfl

section
variable (μ tend : ℝ) (w w₀ : EuclideanSpace ℝ (Fin 4))
@[simp, grind =] lemma arenstorfPhiE_apply_zero : arenstorfPhiE w 0 = w 2 := by rfl
@[simp, grind =] lemma arenstorfPhiE_apply_one : arenstorfPhiE w 1 = w 3 := by rfl
@[simp, grind =] lemma arenstorfPhiE_apply_two : arenstorfPhiE w 2 = w 0 + 2 * w 3 := by rfl
@[simp, grind =] lemma arenstorfPhiE_apply_three : arenstorfPhiE w 3 = w 1 - 2 * w 2 := by rfl
@[simp, grind =] lemma arenstorfPhiI_apply_zero : arenstorfPhiI μ w 0 = 0 := by rfl
@[simp, grind =] lemma arenstorfPhiI_apply_one : arenstorfPhiI μ w 1 = 0 := by rfl
@[simp, grind =] lemma arenstorfPhiI_apply_two : arenstorfPhiI μ w 2 =
    -(1 - μ) * ((w 0 + μ) / arenstorfD1 μ w) - μ * ((w 0 - (1 - μ)) / arenstorfD2 μ w) := by rfl
@[simp, grind =] lemma arenstorfPhiI_apply_three :
    arenstorfPhiI μ w 3 = -(1 - μ) * (w 1 / arenstorfD1 μ w) - μ * (w 1 / arenstorfD2 μ w) := by rfl
@[simp, grind =] lemma arenstorfSplitODE_phiI :
    (arenstorfSplitODE μ tend w₀).phiI = arenstorfPhiI μ := by rfl
@[simp, grind =] lemma arenstorfSplitODE_phiE :
    (arenstorfSplitODE μ tend w₀).phiE = arenstorfPhiE := by rfl
@[simp, grind =] lemma arenstorfSplitODE_w0 : (arenstorfSplitODE μ tend w₀).w0 = w₀ := by rfl
@[simp, grind =] lemma arenstorfSplitODE_tend : (arenstorfSplitODE μ tend w₀).tend = tend := by rfl
end

/-- Smoothness (`C^∞`) of `arenstorfPhiE`. -/
theorem contDiff_arenstorfPhiE : ContDiff ℝ ∞ arenstorfPhiE :=
  contDiff_piLp' 2 fun i ↦ by
    fin_cases i
    exacts [contDiff_piLp_apply 2 (i := 2), contDiff_piLp_apply 2 (i := 3),
      (contDiff_piLp_apply 2 (i := 0)).add (contDiff_const.mul (contDiff_piLp_apply 2 (i := 3))),
      (contDiff_piLp_apply 2 (i := 1)).sub (contDiff_const.mul (contDiff_piLp_apply 2 (i := 2)))]

/-- Local smoothness (`C^∞`) of `arenstorfPhiI μ` at every state `w` avoiding both primaries. -/
theorem contDiffAt_arenstorfPhiI {μ : ℝ} {w : EuclideanSpace ℝ (Fin 4)}
    (hw : AvoidsPrimaries μ w) : ContDiffAt ℝ ∞ (arenstorfPhiI μ) w := by
  rcases avoidsPrimaries_iff_pos_R1Sq_R2Sq.mp hw with ⟨hR1, hR2⟩
  rcases avoidsPrimaries_iff_pos_D1_D2.mp hw with ⟨hD1, hD2⟩
  have hc0 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) w :=
    contDiffAt_piLp_apply 2 (i := 0)
  have hc1 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) w :=
    contDiffAt_piLp_apply 2 (i := 1)
  have hcdD1 : ContDiffAt ℝ ∞ (arenstorfD1 μ) w :=
    (((hc0.add contDiffAt_const).pow 2).add (hc1.pow 2)).rpow_const_of_ne hR1.ne'
  have hcdD2 : ContDiffAt ℝ ∞ (arenstorfD2 μ) w :=
    (((hc0.sub contDiffAt_const).pow 2).add (hc1.pow 2)).rpow_const_of_ne hR2.ne'
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  fin_cases i
  exacts [contDiffAt_const, contDiffAt_const,
    (contDiffAt_const.mul ((hc0.add contDiffAt_const).div hcdD1 hD1.ne')).sub
      (contDiffAt_const.mul ((hc0.sub contDiffAt_const).div hcdD2 hD2.ne')),
    (contDiffAt_const.mul (hc1.div hcdD1 hD1.ne')).sub
      (contDiffAt_const.mul (hc1.div hcdD2 hD2.ne'))]

/-- Jacobi integral of the planar circular restricted three-body problem:
`(w₃² + w₄²) / 2 - (w₁² + w₂²) / 2 - (1 - μ) / √((w₁ + μ)² + w₂²) - μ / √((w₁ - (1 - μ))² + w₂²)`.
-/
noncomputable def arenstorfJacobi (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (w 2 ^ 2 + w 3 ^ 2) / 2 - (w 0 ^ 2 + w 1 ^ 2) / 2 -
    (1 - μ) / Real.sqrt (arenstorfR1Sq μ w) - μ / Real.sqrt (arenstorfR2Sq μ w)

@[simp, grind =] lemma arenstorfJacobi_apply (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    arenstorfJacobi μ w = (w 2 ^ 2 + w 3 ^ 2) / 2 - (w 0 ^ 2 + w 1 ^ 2) / 2 -
      (1 - μ) / Real.sqrt (arenstorfR1Sq μ w) - μ / Real.sqrt (arenstorfR2Sq μ w) := by rfl

private lemma rpow_three_halves_eq_sqrt_cube {r : ℝ} (hr : 0 < r) :
    r ^ (3 / 2 : ℝ) = Real.sqrt r ^ 3 := by
  have h1 : r ^ (3 / 2 : ℝ) = r ^ (1 / 2 : ℝ) * r ^ (1 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  rw [h1, Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc Real.sqrt r * r = Real.sqrt r * Real.sqrt r ^ 2 := by rw [Real.sq_sqrt hr.le]
    _ = Real.sqrt r ^ 3 := by ring

/-- Instantaneous vanishing time derivative `d/dt (arenstorfJacobi μ (w t)) = 0` along any curve
satisfying the Arenstorf equations at a primary-avoiding state `w t`. -/
theorem hasDerivAt_arenstorfJacobi {μ : ℝ} {w : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (havoid : AvoidsPrimaries μ (w t))
    (hw : HasDerivAt w (arenstorfPhiI μ (w t) + arenstorfPhiE (w t)) t) :
    HasDerivAt (fun τ ↦ arenstorfJacobi μ (w τ)) 0 t := by
  rcases avoidsPrimaries_iff_pos_R1Sq_R2Sq.mp havoid with ⟨hR1, hR2⟩
  have hs1 : Real.sqrt (arenstorfR1Sq μ (w t)) ≠ 0 := (Real.sqrt_pos.mpr hR1).ne'
  have hs2 : Real.sqrt (arenstorfR2Sq μ (w t)) ≠ 0 := (Real.sqrt_pos.mpr hR2).ne'
  have hw0 := hasDerivAt_coord hw 0; have hw1 := hasDerivAt_coord hw 1
  have hw2 := hasDerivAt_coord hw 2; have hw3 := hasDerivAt_coord hw 3
  simp only [PiLp.add_apply, arenstorfPhiI_apply_zero, arenstorfPhiI_apply_one,
    arenstorfPhiE_apply_zero, arenstorfPhiE_apply_one, arenstorfPhiE_apply_two,
    arenstorfPhiE_apply_three, zero_add] at hw0 hw1 hw2 hw3
  have hdR1 : HasDerivAt (fun τ ↦ arenstorfR1Sq μ (w τ))
      (2 * ((w t 0 + μ) * w t 2 + w t 1 * w t 3)) t := by
    refine (((hw0.add_const μ).pow 2).add (hw1.pow 2)).congr_deriv ?_; ring
  have hdR2 : HasDerivAt (fun τ ↦ arenstorfR2Sq μ (w τ))
      (2 * ((w t 0 - (1 - μ)) * w t 2 + w t 1 * w t 3)) t := by
    refine (((hw0.sub_const (1 - μ)).pow 2).add (hw1.pow 2)).congr_deriv ?_; ring
  have hkin := ((hw2.pow 2).add (hw3.pow 2)).div_const 2
  have hcent := ((hw0.pow 2).add (hw1.pow 2)).div_const 2
  have hpot1 := (hasDerivAt_const t (1 - μ)).div (hdR1.sqrt hR1.ne') hs1
  have hpot2 := (hasDerivAt_const t μ).div (hdR2.sqrt hR2.ne') hs2
  refine (((hkin.sub hcent).sub hpot1).sub hpot2).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, zero_mul,
    arenstorfPhiI_apply_two, arenstorfPhiI_apply_three, arenstorfD1_apply, arenstorfD2_apply,
    rpow_three_halves_eq_sqrt_cube hR1, rpow_three_halves_eq_sqrt_cube hR2, sq]
  field_simp [hs1, hs2]; ring

/-- **Conservation of the Jacobi Integral** along any primary-avoiding solution of the Arenstorf
split ODE on `[0, tend]` (`0 < tend`). -/
theorem arenstorfJacobi_conserved {μ tend : ℝ} (htend : 0 < tend)
    {w₀ : EuclideanSpace ℝ (Fin 4)} {w : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hw : IsSplitODESolution (arenstorfSplitODE μ tend w₀) w)
    (havoid : ∀ t ∈ Set.Icc 0 tend, AvoidsPrimaries μ (w t)) :
    ∀ t ∈ Set.Icc 0 tend, arenstorfJacobi μ (w t) = arenstorfJacobi μ w₀ := by
  rw [isSplitODESolution_iff, arenstorfSplitODE_tend, arenstorfSplitODE_w0] at hw
  rcases hw with ⟨hw_cont, hw_deriv, hw_zero⟩
  let J : ℝ → ℝ := fun τ ↦ arenstorfJacobi μ (w τ)
  have hJ_cont : ContinuousOn J (Set.Icc 0 tend) := by
    have hc0 := continuousOn_coord hw_cont 0; have hc1 := continuousOn_coord hw_cont 1
    have hc2 := continuousOn_coord hw_cont 2; have hc3 := continuousOn_coord hw_cont 3
    have hR1 : ContinuousOn (fun τ ↦ Real.sqrt (arenstorfR1Sq μ (w τ))) (Set.Icc 0 tend) :=
      (((hc0.add continuousOn_const).pow 2).add (hc1.pow 2)).sqrt
    have hR2 : ContinuousOn (fun τ ↦ Real.sqrt (arenstorfR2Sq μ (w τ))) (Set.Icc 0 tend) :=
      (((hc0.sub continuousOn_const).pow 2).add (hc1.pow 2)).sqrt
    have hne1 : ∀ τ ∈ Set.Icc 0 tend, Real.sqrt (arenstorfR1Sq μ (w τ)) ≠ 0 := fun τ hτ ↦
      (Real.sqrt_pos.mpr (avoidsPrimaries_iff_pos_R1Sq_R2Sq.mp (havoid τ hτ)).1).ne'
    have hne2 : ∀ τ ∈ Set.Icc 0 tend, Real.sqrt (arenstorfR2Sq μ (w τ)) ≠ 0 := fun τ hτ ↦
      (Real.sqrt_pos.mpr (avoidsPrimaries_iff_pos_R1Sq_R2Sq.mp (havoid τ hτ)).2).ne'
    exact ((((hc2.pow 2).add (hc3.pow 2)).div_const 2).sub
      (((hc0.pow 2).add (hc1.pow 2)).div_const 2)).sub
      (continuousOn_const.div hR1 hne1) |>.sub (continuousOn_const.div hR2 hne2)
  have hJ_deriv : ∀ τ ∈ Set.Ioo 0 tend, HasDerivAt J 0 τ := fun τ hτ ↦
    hasDerivAt_arenstorfJacobi (havoid τ ⟨hτ.1.le, hτ.2.le⟩) (by
      simpa only [SplitODE.phi_apply, arenstorfSplitODE_phiI, arenstorfSplitODE_phiE] using
        hw_deriv τ hτ)
  have hJ_diffOn : DifferentiableOn ℝ J (Set.Ioo 0 tend) := fun τ hτ ↦
    (hJ_deriv τ hτ).differentiableAt.differentiableWithinAt
  have hmid : tend / 2 ∈ Set.Ioo 0 tend := ⟨by linarith, by linarith⟩
  have heq_Ioo : Set.EqOn J (fun _ ↦ J (tend / 2)) (Set.Ioo 0 tend) := fun τ hτ ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hJ_diffOn
      (fun s hs ↦ (hJ_deriv s hs).deriv) hτ hmid
  have heq_Icc : Set.EqOn J (fun _ ↦ J (tend / 2)) (Set.Icc 0 tend) :=
    heq_Ioo.of_subset_closure hJ_cont continuousOn_const Set.Ioo_subset_Icc_self
      (closure_Ioo htend.ne).ge
  intro t ht
  exact (heq_Icc ht).trans
    ((heq_Icc ⟨le_rfl, htend.le⟩).symm.trans (congr_arg (arenstorfJacobi μ) hw_zero))

/-- Specialization of `arenstorfJacobi_conserved` to `arenstorfPaperODE` over
`[0, arenstorfPeriod]`. -/
theorem arenstorfPaperODE_jacobi_conserved {w : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hw : IsSplitODESolution arenstorfPaperODE w)
    (havoid : ∀ t ∈ Set.Icc 0 arenstorfPeriod, AvoidsPrimaries arenstorfMu (w t)) :
    ∀ t ∈ Set.Icc 0 arenstorfPeriod,
      arenstorfJacobi arenstorfMu (w t) = arenstorfJacobi arenstorfMu arenstorfInit := by
  rw [arenstorfPaperODE_def] at hw
  exact arenstorfJacobi_conserved (by norm_num [arenstorfPeriod_def]) hw havoid

/-- Equilateral Lagrange equilibrium point `L₄ = (1/2 - μ, √3 / 2, 0, 0)` of the planar circular
restricted three-body problem. -/
noncomputable def arenstorfL4 (μ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[1 / 2 - μ, Real.sqrt 3 / 2, 0, 0]

lemma arenstorfL4_def (μ : ℝ) :
    arenstorfL4 μ = !₂[1 / 2 - μ, Real.sqrt 3 / 2, 0, 0] := by rfl

section
variable (μ : ℝ)
@[simp, grind =] lemma arenstorfL4_apply_zero : arenstorfL4 μ 0 = 1 / 2 - μ := by rfl
@[simp, grind =] lemma arenstorfL4_apply_one : arenstorfL4 μ 1 = Real.sqrt 3 / 2 := by rfl
@[simp, grind =] lemma arenstorfL4_apply_two : arenstorfL4 μ 2 = 0 := by rfl
@[simp, grind =] lemma arenstorfL4_apply_three : arenstorfL4 μ 3 = 0 := by rfl
end

lemma arenstorfR1Sq_arenstorfL4 (μ : ℝ) : arenstorfR1Sq μ (arenstorfL4 μ) = 1 := by
  simp only [arenstorfR1Sq_apply, arenstorfL4_apply_zero, arenstorfL4_apply_one]
  calc (1 / 2 - μ + μ) ^ 2 + (Real.sqrt 3 / 2) ^ 2
      = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
    _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

lemma arenstorfR2Sq_arenstorfL4 (μ : ℝ) : arenstorfR2Sq μ (arenstorfL4 μ) = 1 := by
  simp only [arenstorfR2Sq_apply, arenstorfL4_apply_zero, arenstorfL4_apply_one]
  calc (1 / 2 - μ - (1 - μ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2
      = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
    _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

lemma arenstorfD1_arenstorfL4 (μ : ℝ) : arenstorfD1 μ (arenstorfL4 μ) = 1 := by
  simp only [arenstorfD1_apply, arenstorfR1Sq_arenstorfL4, Real.one_rpow]

lemma arenstorfD2_arenstorfL4 (μ : ℝ) : arenstorfD2 μ (arenstorfL4 μ) = 1 := by
  simp only [arenstorfD2_apply, arenstorfR2Sq_arenstorfL4, Real.one_rpow]

/-- The equilateral Lagrange point `arenstorfL4 μ` avoids both primaries for every `μ : ℝ`. -/
theorem avoidsPrimaries_arenstorfL4 (μ : ℝ) : AvoidsPrimaries μ (arenstorfL4 μ) := by
  rw [avoidsPrimaries_iff_pos_R1Sq_R2Sq, arenstorfR1Sq_arenstorfL4, arenstorfR2Sq_arenstorfL4]
  exact ⟨zero_lt_one, zero_lt_one⟩

/-- Equilibrium vanishing of the Arenstorf split vector field at `arenstorfL4 μ`. -/
theorem arenstorfSplitODE_phi_arenstorfL4 (μ tend : ℝ) (w₀ : EuclideanSpace ℝ (Fin 4)) :
    (arenstorfSplitODE μ tend w₀).phi (arenstorfL4 μ) = 0 := by
  ext i
  fin_cases i
  · simp [SplitODE.phi_apply]
  · simp [SplitODE.phi_apply]
  · simp [-arenstorfD1_apply, -arenstorfD2_apply, SplitODE.phi_apply,
      arenstorfD1_arenstorfL4, arenstorfD2_arenstorfL4]
    ring
  · simp [-arenstorfD1_apply, -arenstorfD2_apply, SplitODE.phi_apply,
      arenstorfD1_arenstorfL4, arenstorfD2_arenstorfL4]
    ring

/-- The constant equilibrium trajectory `fun _ ↦ arenstorfL4 μ` is an exact solution of
`arenstorfSplitODE μ tend (arenstorfL4 μ)` for every `μ, tend : ℝ`. -/
theorem isSplitODESolution_arenstorfL4 (μ tend : ℝ) :
    IsSplitODESolution (arenstorfSplitODE μ tend (arenstorfL4 μ)) (fun _ ↦ arenstorfL4 μ) := by
  rw [isSplitODESolution_iff, arenstorfSplitODE_tend, arenstorfSplitODE_w0]
  refine ⟨continuousOn_const, fun t _ ↦ ?_, rfl⟩
  exact (hasDerivAt_const t (arenstorfL4 μ)).congr_deriv
    (arenstorfSplitODE_phi_arenstorfL4 μ tend (arenstorfL4 μ)).symm

/-- Unconditional non-vacuity witness for `arenstorfJacobi_conserved`: for every mass ratio
`μ : ℝ` and time horizon `0 < tend`, the equilibrium trajectory `w(t) = arenstorfL4 μ` solves
`arenstorfSplitODE μ tend (arenstorfL4 μ)`, avoids both primaries on `[0, tend]`, and conserves
`arenstorfJacobi`. -/
theorem exists_arenstorf_primaryAvoiding_solution (μ tend : ℝ) (htend : 0 < tend) :
    ∃ (w₀ : EuclideanSpace ℝ (Fin 4)) (w : ℝ → EuclideanSpace ℝ (Fin 4)),
      IsSplitODESolution (arenstorfSplitODE μ tend w₀) w ∧
        (∀ t ∈ Set.Icc 0 tend, AvoidsPrimaries μ (w t)) ∧
        ∀ t ∈ Set.Icc 0 tend, arenstorfJacobi μ (w t) = arenstorfJacobi μ w₀ :=
  ⟨arenstorfL4 μ, fun _ ↦ arenstorfL4 μ, isSplitODESolution_arenstorfL4 μ tend,
    fun _ _ ↦ avoidsPrimaries_arenstorfL4 μ,
    arenstorfJacobi_conserved htend (isSplitODESolution_arenstorfL4 μ tend)
      fun _ _ ↦ avoidsPrimaries_arenstorfL4 μ⟩

end Papers.arxiv_2101_07846
