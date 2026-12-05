module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "On a matrix element representation of special functions associated with toric
   varieties", arXiv:2112.15013, https://arxiv.org/abs/2112.15013. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, and
S. V. Oblezin, "On a matrix element representation of special functions associated with toric
varieties", arXiv:2112.15013 (v1), https://arxiv.org/abs/2112.15013. Original paper copyright (c)
2021 A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Papers.arxiv_2112_15013.OscillatorRep
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Toric Matrix Element Representation and GKZ Hypergeometric Systems

Formalization of the oscillator matrix element $\Psi_\lambda(e^y)$, nascent Dirac-delta pairing
convergence, Theorem 1 (mirror integral representation, smoothness, ambient GKZ and kernel
differential systems), and Corollary 1 (factorization through $x^\alpha = \sum_i y^i m_i^\alpha$,
coincidence with the mirror period, and reduced GKZ differential system) from A. A. Gerasimov,
D. R. Lebedev, and S. V. Oblezin, *On a matrix element representation of special functions
associated with toric varieties* (`arXiv:2112.15013v1`).

## Main declarations

* `Papers.arxiv_2112_15013.toricMatrixElement`,
  `Papers.arxiv_2112_15013.psiLApprox`,
  `Papers.arxiv_2112_15013.tendsto_orthantPairing_psiLApprox_expSumH_psiR`:
  oscillator matrix element $\Psi_\lambda(e^y) = \langle \psi_L | e^{\sum_j y^j H_j} | \psi_R
  \rangle$ and nascent Dirac-delta pairing limit.
* `Papers.arxiv_2112_15013.coordPartial`,
  `Papers.arxiv_2112_15013.gkzFactorY`,
  `Papers.arxiv_2112_15013.gkzProdY`,
  `Papers.arxiv_2112_15013.toricMatrixElement_eq_integral`,
  `Papers.arxiv_2112_15013.contDiff_toricMatrixElement`,
  `Papers.arxiv_2112_15013.toricMatrixElement_gkz_eq`,
  `Papers.arxiv_2112_15013.toricMatrixElement_ker_eq`,
  `Papers.arxiv_2112_15013.toricMatrixElement_basis_ker_eq`:
  integral representation, $C^\infty$ smoothness, ambient GKZ equations, and kernel equations for
  $\Psi_\lambda(e^y)$.
* `Papers.arxiv_2112_15013.gkzFactorX`,
  `Papers.arxiv_2112_15013.gkzProdX`,
  `Papers.arxiv_2112_15013.toricMatrixElement_eq_toricReducedWavefunction`,
  `Papers.arxiv_2112_15013.toricReducedWavefunction_eq_mirrorPeriod`,
  `Papers.arxiv_2112_15013.toricReducedWavefunction_gkz_eq`:
  factorization through $x^\alpha = \sum_i y^i m_i^\alpha$, coincidence with the mirror period,
  and reduced GKZ hypergeometric differential equations.

## Source correspondence

* Matrix element  and nascent Dirac-delta pairing (`main.tex`, lines 441--451,
  475--482): `toricMatrixElement`, `psiLApprox`,
  `tendsto_orthantPairing_psiLApprox_expSumH_psiR`.
* Theorem 1 (`main.tex`, lines 454--497): integral representation
  (`toricMatrixElement_eq_integral`), smoothness (`contDiff_toricMatrixElement`), ambient GKZ
  equations  (`toricMatrixElement_gkz_eq`), and kernel equations
  (`toricMatrixElement_ker_eq`, `toricMatrixElement_basis_ker_eq`).
* Corollary 1 (`main.tex`, lines 499--516): factorization and reduced integral
  (`toricMatrixElement_eq_toricReducedWavefunction`), coincidence with
  (`toricReducedWavefunction_eq_mirrorPeriod`), and reduced GKZ equations
  (`toricReducedWavefunction_gkz_eq`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Topology PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Matrix ContDiff

namespace Papers.arxiv_2112_15013

/-! ### 1. Matrix Element `toricMatrixElement` & Nascent Dirac-Delta Limit -/

section MatrixElementDef

/-- Oscillator matrix element
$\Psi_\lambda(e^y) = \langle \psi_L | e^{\sum_{j=1}^N y^j H_j} | \psi_R \rangle$ in logarithmic
variables $y \in \mathbb{R}^N$. -/
def toricMatrixElement {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam y : Fin N → ℝ) : ℂ :=
  psiL m lam (expSumH lam y (Analysis.psiR N))

/-- Definitional unfolding of `toricMatrixElement`. -/
theorem toricMatrixElement_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam y : Fin N → ℝ) :
    toricMatrixElement m lam y = psiL m lam (expSumH lam y (Analysis.psiR N)) := by
  rfl

/-- Nascent Dirac-delta approximation
$\psi_{L, \rho, \varepsilon}(t) = \varepsilon^{-n} \rho(f(t) / \varepsilon) \prod_{i=1}^N
t_i^{-\mathrm{i}\lambda_i}$ to the distributional left vector $|\psi_L\rangle$ at $x = 0$. -/
def psiLApprox {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (ρ : (Fin n → ℝ) → ℝ) (ε : ℝ) (t : Fin N → ℝ) : ℂ :=
  ((ε ^ (-(n : ℤ)) : ℝ) : ℂ) * (ρ (fun α ↦ toricConstraint m 0 t α / ε) : ℂ) *
    ∏ i, (t i : ℂ) ^ (-Complex.I * (lam i : ℂ))

/-- Definitional unfolding of `psiLApprox`. -/
theorem psiLApprox_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (ρ : (Fin n → ℝ) → ℝ) (ε : ℝ) (t : Fin N → ℝ) :
    psiLApprox m lam ρ ε t =
      ((ε ^ (-(n : ℤ)) : ℝ) : ℂ) * (ρ (fun α ↦ toricConstraint m 0 t α / ε) : ℂ) *
        ∏ i, (t i : ℂ) ^ (-Complex.I * (lam i : ℂ)) := by
  rfl

private theorem conj_cpow_neg_I_mul_of_pos {t r : ℝ} (ht : 0 < t) :
    starRingEnd ℂ ((t : ℂ) ^ (-Complex.I * (r : ℂ))) = (t : ℂ) ^ (Complex.I * (r : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_log ht.le, ← Complex.exp_conj]
  congr 1
  simp

/-- **Integral representation of `toricMatrixElement` (`\eqref{ToricW}`).** Changing variables
$t_j \mapsto e^{y^j} t_j$ in `psiL` converts $\langle \psi_L | e^{\sum_j y^j H_j} | \psi_R \rangle$
into the mirror period integral $\int_{\mathbb{R}_+^N}
(\prod_j t_j^{\mathrm{i}\lambda_j} e^{-t_j})\, d\omega_{e^{m(y)}}(t)$. -/
theorem toricMatrixElement_eq_integral {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (lam y : Fin N → ℝ) :
    toricMatrixElement m lam y =
      ∫ t, giventalIntegrand lam t ∂(toricDeltaMeasure m (toricProj m y)) := by
  rw [toricMatrixElement_def, psiL_eq_integral]
  have hmap := map_mul_exp_toricDeltaMeasure m 0 y
  rw [zero_add] at hmap
  let S (t : Fin N → ℝ) : Fin N → ℝ := fun j ↦ Real.exp (y j) * t j
  have hS_cont : Continuous S := by
    rw [continuous_pi_iff]; intro j; exact continuous_const.mul (continuous_apply j)
  have hS_meas : Measurable S := hS_cont.measurable
  have h_ae :
      AEStronglyMeasurable (giventalIntegrand lam) (Measure.map S (toricDeltaMeasure m 0)) := by
    have hcont_s : Continuous (fun s : Fin N → ℝ ↦ giventalIntegrand lam (orthantExp N s)) := by
      simp only [giventalIntegrand_orthantExp]; fun_prop
    have hcont_y :
        Continuous (fun s : Fin N → ℝ ↦ giventalIntegrand lam (S (orthantExp N s))) := by
      have harg : ∀ s, S (orthantExp N s) = orthantExp N (y + s) := fun s ↦ by
        ext j; simp [S, orthantExp_apply, Real.exp_add]
      simp_rw [harg]
      exact hcont_s.comp (continuous_const.add continuous_id)
    rw [toricDeltaMeasure_def, Measure.map_map hS_meas (measurable_orthantExp N)]
    have hemb : MeasurableEmbedding (fun s : Fin N → ℝ ↦ S (orthantExp N s)) := by
      have hsc : (fun s : Fin N → ℝ ↦ S (orthantExp N s)) = fun s ↦ orthantExp N (y + s) := by
        ext s j; simp [S, orthantExp_apply, Real.exp_add]
      rw [hsc]
      exact (measurableEmbedding_orthantExp N).comp (Homeomorph.addLeft y).measurableEmbedding
    exact hemb.aestronglyMeasurable_map_iff.mpr hcont_y.aestronglyMeasurable
  rw [← hmap, integral_map hS_meas.aemeasurable h_ae]
  refine integral_congr_ae ?_
  filter_upwards [ae_toricDeltaMeasure m 0] with t ⟨ht_pos, _⟩
  have ht : t ∈ Analysis.posOrthant N := (Analysis.mem_posOrthant).mpr ht_pos
  rw [expSumH_psiR_apply_of_mem lam y ht, giventalIntegrand_apply]
  have hpow_prod :
      (∏ j, ((S t j : ℝ) : ℂ) ^ (Complex.I * (lam j : ℂ))) =
        Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
          ∏ j, (t j : ℂ) ^ (Complex.I * (lam j : ℂ)) := by
    rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hSt_pos : 0 < S t j := mul_pos (Real.exp_pos (y j)) (ht_pos j)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hSt_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ht_pos j).ne'),
      ← Complex.ofReal_log hSt_pos.le, ← Complex.ofReal_log (ht_pos j).le,
      Real.log_mul (Real.exp_pos (y j)).ne' (ht_pos j).ne', Real.log_exp]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp_prod :
      (∏ j, Complex.exp (-((S t j : ℝ) : ℂ))) =
        Complex.exp (-∑ j, (Real.exp (y j) : ℂ) * (t j : ℂ)) := by
    rw [← Complex.exp_sum, ← Finset.sum_neg_distrib]
    refine congrArg Complex.exp (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [S]
  rw [Finset.prod_mul_distrib, hpow_prod, hexp_prod]
  ring

/-- **Coincidence of `toricMatrixElement` and `toricMonomialWave m lam 0`.** -/
theorem toricMatrixElement_eq_toricMonomialWave_zero {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (lam y : Fin N → ℝ) :
    toricMatrixElement m lam y = toricMonomialWave m lam 0 y := by
  rw [toricMatrixElement_eq_integral, toricMonomialWave_zero, toricReducedWavefunction_def]

/-- **Nascent Dirac-delta pairing limit to `toricMatrixElement`.** Under surjectivity of
`toricProj m` and column positivity `∀ j, ∃ α, 0 < m α j`, for any continuous compactly
supported bump `ρ : (Fin n → ℝ) → ℝ` with `∫ u, ρ u = 1`, the positive-orthant Haar pairing
$\langle \psi_{L, \rho, \varepsilon}, e^{\sum_j y^j H_j} |\psi_R\rangle \rangle$ converges as
$\varepsilon \to 0^+$ to $\Psi_\lambda(e^y)$. -/
theorem tendsto_orthantPairing_psiLApprox_expSumH_psiR {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam y : Fin N → ℝ) {ρ : (Fin n → ℝ) → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_int : ∫ u, ρ u ∂volume = 1) :
    Tendsto (fun ε : ℝ ↦ orthantPairing (psiLApprox m lam ρ ε) (expSumH lam y (Analysis.psiR N)))
      (𝓝[>] 0) (𝓝 (toricMatrixElement m lam y)) := by
  have hlim := tendsto_nascentDelta_mirrorPeriod hm hm_pos lam (toricProj m y)
    hρ_cont hρ_supp hρ_int
  rw [← toricMatrixElement_eq_integral m lam y] at hlim
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      orthantPairing (psiLApprox m lam ρ ε) (expSumH lam y (Analysis.psiR N)) =
        (ε ^ (-(n : ℤ))) •
          ∫ t, (ρ (fun α ↦ toricConstraint m (toricProj m y) t α / ε) : ℂ) *
            giventalIntegrand lam t ∂(posOrthantHaar N) := by
    refine Eventually.of_forall fun ε ↦ ?_
    have hinv (t : Fin N → ℝ) (ht_pos : ∀ j, 0 < t j) :
        starRingEnd ℂ (psiLApprox m lam ρ ε (fun j ↦ Real.exp (-y j) * t j)) *
            expSumH lam y (Analysis.psiR N) (fun j ↦ Real.exp (-y j) * t j) =
          ((ε ^ (-(n : ℤ)) : ℝ) : ℂ) *
            ((ρ (fun α ↦ toricConstraint m (toricProj m y) t α / ε) : ℂ) *
              giventalIntegrand lam t) := by
      let u : Fin N → ℝ := fun j ↦ Real.exp (-y j) * t j
      have hu_pos : ∀ j, 0 < u j := fun j ↦ mul_pos (Real.exp_pos _) (ht_pos j)
      have hu_mem : u ∈ Analysis.posOrthant N := (Analysis.mem_posOrthant).mpr hu_pos
      rw [psiLApprox_def, expSumH_psiR_apply_of_mem lam y hu_mem, map_mul, map_mul,
        Complex.conj_ofReal, Complex.conj_ofReal, map_prod]
      have hcon : (fun α ↦ toricConstraint m 0 u α / ε) =
          fun α ↦ toricConstraint m (toricProj m y) t α / ε := by
        ext α
        congr 1
        simp only [toricConstraint_apply, Pi.zero_apply, neg_zero, Real.exp_zero, one_mul,
          toricProj_apply]
        have hprod_u : (∏ j, (u j) ^ (m α j)) =
            Real.exp (-∑ j, (m α j : ℝ) * y j) * ∏ j, (t j) ^ (m α j) := by
          simp only [u, mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul]
          congr 1
          rw [← Real.exp_sum]
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hprod_u]
      have hconj_prod :
          (∏ j, starRingEnd ℂ ((u j : ℂ) ^ (-Complex.I * (lam j : ℂ)))) =
            Complex.exp (-Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
              ∏ j, (t j : ℂ) ^ (Complex.I * (lam j : ℂ)) := by
        rw [Finset.prod_congr rfl fun j _ ↦ conj_cpow_neg_I_mul_of_pos (hu_pos j)]
        rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hu_pos j).ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ht_pos j).ne'),
          ← Complex.ofReal_log (hu_pos j).le, ← Complex.ofReal_log (ht_pos j).le]
        have hlog_u : Real.log (u j) = -y j + Real.log (t j) := by
          dsimp [u]
          rw [Real.log_mul (Real.exp_pos _).ne' (ht_pos j).ne', Real.log_exp]
        rw [hlog_u]
        push_cast
        rw [← Complex.exp_add]
        congr 1
        ring
      have hexp_t :
          Complex.exp (-∑ j, (Real.exp (y j) : ℂ) * (u j : ℂ)) =
            ∏ j, Complex.exp (-(t j : ℂ)) := by
        rw [← Complex.exp_sum, ← Finset.sum_neg_distrib]
        refine congrArg Complex.exp (Finset.sum_congr rfl fun j _ ↦ ?_)
        simp only [u, ← Complex.ofReal_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul]
      rw [hcon, hconj_prod, hexp_t, giventalIntegrand_apply, Finset.prod_mul_distrib]
      have hcancel :
          Complex.exp (-Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
            Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        simp
      calc ((ε ^ (-(n : ℤ)) : ℝ) : ℂ) *
              (ρ (fun α ↦ toricConstraint m (toricProj m y) t α / ε) : ℂ) *
            (Complex.exp (-Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
              ∏ j, (t j : ℂ) ^ (Complex.I * (lam j : ℂ))) *
            (Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
              ∏ j, Complex.exp (-(t j : ℂ)))
          = ((ε ^ (-(n : ℤ)) : ℝ) : ℂ) *
              (ρ (fun α ↦ toricConstraint m (toricProj m y) t α / ε) : ℂ) *
              ((Complex.exp (-Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
                Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ))) *
                ((∏ j, (t j : ℂ) ^ (Complex.I * (lam j : ℂ))) *
                  (∏ j, Complex.exp (-(t j : ℂ))))) := by ring
        _ = ((ε ^ (-(n : ℤ)) : ℝ) : ℂ) *
              ((ρ (fun α ↦ toricConstraint m (toricProj m y) t α / ε) : ℂ) *
                ((∏ j, (t j : ℂ) ^ (Complex.I * (lam j : ℂ))) *
                  (∏ j, Complex.exp (-(t j : ℂ))))) := by rw [hcancel, one_mul]; ring
    have hmap_neg := map_mul_exp_posOrthantHaar (-y)
    let S_neg (t : Fin N → ℝ) : Fin N → ℝ := fun j ↦ Real.exp (-y j) * t j
    have hemb_neg : MeasurableEmbedding S_neg :=
      (Homeomorph.piCongrRight fun j ↦
        Homeomorph.mulLeft₀ (Real.exp (-y j)) (Real.exp_pos _).ne').measurableEmbedding
    rw [orthantPairing_def]
    conv_lhs =>
      rw [← show Measure.map S_neg (posOrthantHaar N) = posOrthantHaar N from hmap_neg]
    rw [hemb_neg.integral_map, ← integral_smul]
    simp_rw [Complex.real_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_posOrthantHaar_pos N] with t ht_pos
    exact hinv t ht_pos
  exact hlim.congr' (heq.mono fun ε hε ↦ hε.symm)

end MatrixElementDef

/-! ### 2. Theorem 1: Smoothness, Ambient GKZ Equations, & Kernel Equations -/

section TheoremOne

/-- Coordinate partial derivative operator $\partial_{x_j}$ acting on `(Fin d → ℝ) → ℂ` via
`fderiv ℝ F y (Pi.single j 1)`. -/
def coordPartial {d : ℕ} (j : Fin d) (F : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  fun y ↦ fderiv ℝ F y (Pi.single j 1)

/-- Definitional unfolding of `coordPartial`. -/
theorem coordPartial_def {d : ℕ} (j : Fin d) (F : (Fin d → ℝ) → ℂ) :
    coordPartial j F = fun y ↦ fderiv ℝ F y (Pi.single j 1) := by
  rfl

@[simp, grind =]
theorem coordPartial_apply {d : ℕ} (j : Fin d) (F : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ) :
    coordPartial j F y = fderiv ℝ F y (Pi.single j 1) := by
  rfl

/-- `coordPartial j` preserves `C^∞` smoothness on `Fin d → ℝ`. -/
theorem contDiff_coordPartial {d : ℕ} (j : Fin d) {F : (Fin d → ℝ) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) (coordPartial j F) := by
  have hdf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) := (contDiff_infty_iff_fderiv.1 hF).2
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))).contDiff.comp hdf

/-- `coordPartial` operators commute pairwise on `C^∞` functions by symmetry of the second
Fréchet derivative. -/
theorem coordPartial_comm {d : ℕ} (j₁ j₂ : Fin d) {F : (Fin d → ℝ) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    coordPartial j₁ (coordPartial j₂ F) = coordPartial j₂ (coordPartial j₁ F) := by
  ext y
  have hcomp (a b : Fin d) :
      coordPartial a (coordPartial b F) y =
        fderiv ℝ (fderiv ℝ F) y (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
    let evalB : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ (Pi.single b (1 : ℝ))
    have hdf : DifferentiableAt ℝ (fderiv ℝ F) y :=
      ((contDiff_infty_iff_fderiv.1 hF).2.contDiffAt).differentiableAt (by simp)
    have hfd : coordPartial b F = evalB ∘ fderiv ℝ F := rfl
    rw [coordPartial_apply, hfd, (evalB.hasFDerivAt.comp y hdf.hasFDerivAt).fderiv]
    rfl
  rw [hcomp j₁ j₂, hcomp j₂ j₁]
  exact ((hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    (Pi.single j₁ (1 : ℝ)) (Pi.single j₂ (1 : ℝ)))

/-- Single ambient GKZ differential factor $(\mathrm{i}\lambda_j + k - \partial_{y^j})$ acting on
`(Fin N → ℝ) → ℂ`. -/
def gkzFactorY {N : ℕ} (lam : Fin N → ℝ) (j : Fin N) (k : ℕ) (F : (Fin N → ℝ) → ℂ) :
    (Fin N → ℝ) → ℂ :=
  fun y ↦ (Complex.I * (lam j : ℂ) + (k : ℂ)) * F y - coordPartial j F y

/-- Definitional unfolding of `gkzFactorY`. -/
theorem gkzFactorY_def {N : ℕ} (lam : Fin N → ℝ) (j : Fin N) (k : ℕ) (F : (Fin N → ℝ) → ℂ) :
    gkzFactorY lam j k F =
      fun y ↦ (Complex.I * (lam j : ℂ) + (k : ℂ)) * F y - coordPartial j F y := by
  rfl

@[simp, grind =]
theorem gkzFactorY_apply {N : ℕ} (lam : Fin N → ℝ) (j : Fin N) (k : ℕ) (F : (Fin N → ℝ) → ℂ)
    (y : Fin N → ℝ) :
    gkzFactorY lam j k F y =
      (Complex.I * (lam j : ℂ) + (k : ℂ)) * F y - coordPartial j F y := by
  rfl

/-- `gkzFactorY` preserves `C^∞` smoothness. -/
theorem contDiff_gkzFactorY {N : ℕ} (lam : Fin N → ℝ) (j : Fin N) (k : ℕ) {F : (Fin N → ℝ) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (gkzFactorY lam j k F) :=
  (contDiff_const.mul hF).sub (contDiff_coordPartial j hF)

private theorem coordPartial_const_mul {d : ℕ} (c : ℂ) (j : Fin d) {F : (Fin d → ℝ) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    coordPartial j (fun y ↦ c * F y) = fun y ↦ c * coordPartial j F y := by
  ext y
  have hd : DifferentiableAt ℝ F y := hF.differentiable (by simp) y
  have hmul : HasFDerivAt (fun z ↦ c * F z) (c • fderiv ℝ F y) y :=
    hd.hasFDerivAt.const_smul c
  rw [coordPartial_apply, coordPartial_apply, hmul.fderiv, smul_apply, smul_eq_mul]

private theorem coordPartial_sub {d : ℕ} (j : Fin d) {F G : (Fin d → ℝ) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    coordPartial j (fun y ↦ F y - G y) = fun y ↦ coordPartial j F y - coordPartial j G y := by
  ext y
  have hdF : DifferentiableAt ℝ F y := hF.differentiable (by simp) y
  have hdG : DifferentiableAt ℝ G y := hG.differentiable (by simp) y
  change fderiv ℝ (F - G) y (Pi.single j 1) = _
  rw [fderiv_sub hdF hdG, sub_apply, coordPartial_apply, coordPartial_apply]

/-- Ambient GKZ factors `gkzFactorY lam j₁ k₁` and `gkzFactorY lam j₂ k₂` commute on every `C^∞`
function `F : (Fin N → ℝ) → ℂ`. -/
theorem gkzFactorY_comm {N : ℕ} (lam : Fin N → ℝ) (j₁ j₂ : Fin N) (k₁ k₂ : ℕ)
    {F : (Fin N → ℝ) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    gkzFactorY lam j₁ k₁ (gkzFactorY lam j₂ k₂ F) =
      gkzFactorY lam j₂ k₂ (gkzFactorY lam j₁ k₁ F) := by
  have hc1 := contDiff_coordPartial j₁ hF
  have hc2 := contDiff_coordPartial j₂ hF
  have hm1 : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (Complex.I * (lam j₁ : ℂ) + (k₁ : ℂ)) * F y) :=
    contDiff_const.mul hF
  have hm2 : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (Complex.I * (lam j₂ : ℂ) + (k₂ : ℂ)) * F y) :=
    contDiff_const.mul hF
  ext y
  simp only [gkzFactorY_apply]
  rw [show gkzFactorY lam j₂ k₂ F =
      fun z ↦ (Complex.I * (lam j₂ : ℂ) + (k₂ : ℂ)) * F z - coordPartial j₂ F z from rfl]
  rw [show gkzFactorY lam j₁ k₁ F =
      fun z ↦ (Complex.I * (lam j₁ : ℂ) + (k₁ : ℂ)) * F z - coordPartial j₁ F z from rfl]
  rw [coordPartial_sub j₁ hm2 hc2, coordPartial_sub j₂ hm1 hc1,
    coordPartial_const_mul _ j₁ hF, coordPartial_const_mul _ j₂ hF,
    coordPartial_comm j₁ j₂ hF]
  ring

/-- Composed ambient GKZ differential operator
$\prod_{j=1}^N \prod_{k=0}^{m_j^\alpha - 1} (\mathrm{i}\lambda_j + k - \partial_{y^j})$ acting
on `(Fin N → ℝ) → ℂ`. -/
def gkzProdY {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ) (α : Fin n)
    (F : (Fin N → ℝ) → ℂ) : (Fin N → ℝ) → ℂ :=
  ((List.finRange N).flatMap fun j ↦ (List.range (m α j)).map fun k ↦ gkzFactorY lam j k).foldr
    (fun op acc ↦ op acc) F

/-- Definitional unfolding of `gkzProdY`. -/
theorem gkzProdY_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ) (α : Fin n)
    (F : (Fin N → ℝ) → ℂ) :
    gkzProdY m lam α F =
      ((List.finRange N).flatMap fun j ↦
        (List.range (m α j)).map fun k ↦ gkzFactorY lam j k).foldr (fun op acc ↦ op acc) F := by
  rfl

private theorem foldr_eq_foldl_of_comm {α : Type*} {opList : List (α → α)} {P : α → Prop}
    (hP : ∀ op ∈ opList, ∀ x, P x → P (op x))
    (hcomm : ∀ op₁ ∈ opList, ∀ op₂ ∈ opList, ∀ x, P x → op₁ (op₂ x) = op₂ (op₁ x)) :
    ∀ x, P x → opList.foldr (fun op acc ↦ op acc) x = opList.foldl (fun acc op ↦ op acc) x := by
  induction opList with
  | nil => intro x _; rfl
  | cons hd tl ih =>
    intro x hx
    have hP_tl : ∀ op ∈ tl, ∀ y, P y → P (op y) := fun op hop ↦ hP op (List.mem_cons_of_mem hd hop)
    have hcomm_tl : ∀ op₁ ∈ tl, ∀ op₂ ∈ tl, ∀ y, P y → op₁ (op₂ y) = op₂ (op₁ y) :=
      fun op₁ h1 op₂ h2 ↦ hcomm op₁ (List.mem_cons_of_mem hd h1) op₂ (List.mem_cons_of_mem hd h2)
    have hhd_comm_tl : ∀ (l : List (α → α)), (∀ op ∈ l, op ∈ tl) → ∀ y, P y →
        hd (l.foldl (fun acc op ↦ op acc) y) = l.foldl (fun acc op ↦ op acc) (hd y) := by
      intro l hl y hy
      induction l generalizing y with
      | nil => rfl
      | cons a rest ihr =>
        simp only [List.foldl_cons]
        have ha : a ∈ tl := hl a List.mem_cons_self
        have hPa : P (a y) := hP_tl a ha y hy
        rw [ihr (fun op hop ↦ hl op (List.mem_cons_of_mem a hop)) (a y) hPa,
          hcomm hd List.mem_cons_self a (List.mem_cons_of_mem hd ha) y hy]
    simp only [List.foldr_cons, List.foldl_cons]
    rw [ih hP_tl hcomm_tl x hx, hhd_comm_tl tl (fun _ h ↦ h) x hx]

/-- On any `C^∞` function `F : (Fin N → ℝ) → ℂ`, `gkzProdY` agrees with `foldl` application
(starting from `k = 0` upwards) because the factors `gkzFactorY lam j k` pairwise commute. -/
theorem gkzProdY_eq_foldl {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ) (α : Fin n)
    {F : (Fin N → ℝ) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    gkzProdY m lam α F =
      ((List.finRange N).flatMap fun j ↦
        (List.range (m α j)).map fun k ↦ gkzFactorY lam j k).foldl
          (fun acc op ↦ op acc) F := by
  rw [gkzProdY_def]
  let ops := (List.finRange N).flatMap fun j ↦
    (List.range (m α j)).map fun k ↦ gkzFactorY lam j k
  have hP : ∀ op ∈ ops, ∀ G : (Fin N → ℝ) → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) G → ContDiff ℝ (⊤ : ℕ∞) (op G) := by
    intro op hop G hG
    simp only [ops, List.mem_flatMap, List.mem_map] at hop
    obtain ⟨j, _, k, _, rfl⟩ := hop
    exact contDiff_gkzFactorY lam j k hG
  have hcomm : ∀ op₁ ∈ ops, ∀ op₂ ∈ ops, ∀ G : (Fin N → ℝ) → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) G → op₁ (op₂ G) = op₂ (op₁ G) := by
    intro op₁ h1 op₂ h2 G hG
    simp only [ops, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨j₁, _, k₁, _, rfl⟩ := h1
    obtain ⟨j₂, _, k₂, _, rfl⟩ := h2
    exact gkzFactorY_comm lam j₁ j₂ k₁ k₂ hG
  exact foldr_eq_foldl_of_comm hP hcomm F hF

/-- Single-step raising identity on monomial mirror integrals: applying `gkzFactorY lam j (d j)`
to `toricMonomialWave m lam d` produces `toricMonomialWave m lam (d + Pi.single j 1)`. -/
theorem gkzFactorY_toricMonomialWave {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (d : Fin N → ℕ) (j : Fin N) :
    gkzFactorY lam j (d j) (toricMonomialWave m lam d) =
      toricMonomialWave m lam (d + Pi.single j 1) := by
  ext y
  rw [gkzFactorY_apply, coordPartial_apply,
    (hasFDerivAt_toricMonomialWave hm hm_pos lam d y).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem foldl_range_gkzFactorY_toricMonomialWave {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (j : Fin N) (K : ℕ) (d : Fin N → ℕ) (hdj : d j = 0) :
    ((List.range K).map fun k ↦ gkzFactorY lam j k).foldl (fun acc op ↦ op acc)
        (toricMonomialWave m lam d) =
      toricMonomialWave m lam (d + Pi.single j K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, ih]
    have hdj' : (d + (Pi.single j K : Fin N → ℕ)) j = K := by simp [hdj]
    have hstep := gkzFactorY_toricMonomialWave hm hm_pos lam (d + (Pi.single j K : Fin N → ℕ)) j
    rw [hdj'] at hstep
    rw [hstep]
    congr 1
    ext i
    by_cases hi : i = j
    · subst hi; simp [add_assoc]
    · simp [Pi.single_eq_of_ne hi]

private theorem foldl_list_gkzFactorY_toricMonomialWave {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (μ : Fin N → ℕ) (l : List (Fin N)) (hl : l.Nodup)
    (d : Fin N → ℕ) (hd : ∀ j ∈ l, d j = 0) :
    (l.flatMap fun j ↦ (List.range (μ j)).map fun k ↦ gkzFactorY lam j k).foldl
        (fun acc op ↦ op acc) (toricMonomialWave m lam d) =
      toricMonomialWave m lam (fun j ↦ if j ∈ l then μ j else d j) := by
  induction l generalizing d with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.foldl_append]
    rw [foldl_range_gkzFactorY_toricMonomialWave hm hm_pos lam a (μ a) d (hd a List.mem_cons_self)]
    have hhd_tl : ∀ j ∈ tl, (d + (Pi.single a (μ a) : Fin N → ℕ)) j = 0 := by
      intro j hj
      have hne : j ≠ a := fun h ↦ hl.1 (h ▸ hj)
      simp [Pi.single_eq_of_ne hne, hd j (List.mem_cons_of_mem a hj)]
    rw [ih hl.2 (d + (Pi.single a (μ a) : Fin N → ℕ)) hhd_tl]
    congr 1
    ext j
    simp only [List.mem_cons]
    by_cases hj : j = a
    · subst hj
      simp [hl.1, hd j List.mem_cons_self]
    · simp [hj]

/-- **Smoothness (`C^∞`) of `toricMatrixElement m lam` on `ℝ^N`.** -/
theorem contDiff_toricMatrixElement {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (toricMatrixElement m lam) := by
  have heq : toricMatrixElement m lam = toricMonomialWave m lam 0 := by
    ext y; exact toricMatrixElement_eq_toricMonomialWave_zero m lam y
  rw [heq]
  exact contDiff_toricMonomialWave hm hm_pos lam 0

/-- **Ambient GKZ differential equations (`\eqref{EQQ}`) for `toricMatrixElement`.** Under
surjectivity of `toricProj m` and column positivity `∀ j, ∃ α, 0 < m α j`, for every
`α : Fin n` and `y : Fin N → ℝ`,
`gkzProdY m lam α (toricMatrixElement m lam) y -
  Complex.exp (∑ j, (y j : ℂ) * (m α j : ℂ)) * toricMatrixElement m lam y = 0`. -/
theorem toricMatrixElement_gkz_eq {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (α : Fin n) (y : Fin N → ℝ) :
    gkzProdY m lam α (toricMatrixElement m lam) y -
      Complex.exp (∑ j, (y j : ℂ) * (m α j : ℂ)) * toricMatrixElement m lam y = 0 := by
  have heq_wave : toricMatrixElement m lam = toricMonomialWave m lam 0 := by
    ext z; exact toricMatrixElement_eq_toricMonomialWave_zero m lam z
  rw [gkzProdY_eq_foldl m lam α (contDiff_toricMatrixElement hm hm_pos lam), heq_wave]
  rw [foldl_list_gkzFactorY_toricMonomialWave hm hm_pos lam (m α) (List.finRange N)
    (List.nodup_finRange N) 0 (fun _ _ ↦ rfl)]
  have hfin : (fun j ↦ if j ∈ List.finRange N then m α j else (0 : Fin N → ℕ) j) = m α := by
    ext j; simp [List.mem_finRange]
  rw [hfin, toricMonomialWave_def, toricMonomialWave_def]
  have hae :
      (fun t ↦ (∏ j, (t j : ℂ) ^ (m α j)) * giventalIntegrand lam t) =ᵐ[toricDeltaMeasure m
        (toricProj m y)]
      fun t ↦ Complex.exp (∑ j, (y j : ℂ) * (m α j : ℂ)) *
        ((∏ j, (t j : ℂ) ^ ((0 : Fin N → ℕ) j)) * giventalIntegrand lam t) := by
    filter_upwards [ae_toricDeltaMeasure m (toricProj m y)] with t ⟨_, ht_prod⟩
    have hprod_c : (∏ j, (t j : ℂ) ^ (m α j)) =
        Complex.exp (∑ j, (y j : ℂ) * (m α j : ℂ)) := by
      have hreal : (∏ j, (t j) ^ (m α j)) = Real.exp (∑ j, (m α j : ℝ) * y j) := by
        simpa [toricProj_apply] using ht_prod α
      have hcast : ((∏ j, (t j) ^ (m α j) : ℝ) : ℂ) =
          (Real.exp (∑ j, (m α j : ℝ) * y j) : ℂ) := congrArg Complex.ofReal hreal
      rw [Complex.ofReal_prod] at hcast
      simp only [Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_natCast] at hcast
      rw [hcast]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hprod_c]
    simp
  rw [integral_congr_ae hae, integral_const_mul, sub_self]

/-- **Kernel differential equations (`\eqref{EQQ2}`) for `toricMatrixElement`.** For every
$v \in \ker(m)$ and $y \in \mathbb{R}^N$,
$\sum_{j=1}^N v^j \partial_{y^j} \Psi_\lambda(e^y) = 0$. -/
theorem toricMatrixElement_ker_eq {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) {v : Fin N → ℝ} (hv : v ∈ LinearMap.ker (toricProj m)) (y : Fin N → ℝ) :
    ∑ j, (v j : ℂ) * coordPartial j (toricMatrixElement m lam) y = 0 := by
  have heq : toricMatrixElement m lam = toricReducedWavefunction m lam ∘ toricProj m := by
    ext z; rw [Function.comp_apply, toricMatrixElement_eq_toricMonomialWave_zero,
      toricMonomialWave_zero]
  have hΨ_diff : DifferentiableAt ℝ (toricReducedWavefunction m lam) (toricProj m y) :=
    (contDiff_toricReducedWavefunction hm hm_pos lam).differentiable (by simp) _
  have hfd : fderiv ℝ (toricMatrixElement m lam) y =
      (fderiv ℝ (toricReducedWavefunction m lam) (toricProj m y)).comp
        (toricProj m).toContinuousLinearMap := by
    rw [heq]
    exact (hΨ_diff.hasFDerivAt.comp y (toricProj m).toContinuousLinearMap.hasFDerivAt).fderiv
  have hsum : ∑ j, (v j : ℂ) * coordPartial j (toricMatrixElement m lam) y =
      fderiv ℝ (toricMatrixElement m lam) y v := by
    have hv_decomp : v = ∑ j, v j • (Pi.single j (1 : ℝ)) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv_decomp, _root_.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordPartial_apply, ContinuousLinearMap.map_smul_of_tower, Complex.real_smul]
  rw [hsum, hfd, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.mem_ker.mp hv, map_zero]

/-- **Kernel basis differential equations (`\eqref{EQQ2}`) for `toricMatrixElement`.** For any
$\mathbb{R}$-basis $\{v_k\}_{k=1}^{N-n}$ of $\ker(m)$,
$\sum_{j=1}^N v_k^j \partial_{y^j} \Psi_\lambda(e^y) = 0$. -/
theorem toricMatrixElement_basis_ker_eq {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (v : Module.Basis (Fin (N - n)) ℝ (LinearMap.ker (toricProj m)))
    (k : Fin (N - n)) (y : Fin N → ℝ) :
    ∑ j, ((v k : Fin N → ℝ) j : ℂ) * coordPartial j (toricMatrixElement m lam) y = 0 :=
  toricMatrixElement_ker_eq hm hm_pos lam (v k).2 y

end TheoremOne

/-! ### 3. Corollary 1: Factorization through $x^\alpha$, Mirror Period, & Reduced GKZ System -/

section CorollaryOne

/-- Single reduced GKZ differential factor
$(\mathrm{i}\lambda_j + k - \sum_{\beta=1}^n m_j^\beta \partial_{x^\beta})$ acting on
`(Fin n → ℝ) → ℂ`. -/
def gkzFactorX {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (j : Fin N) (k : ℕ) (Φ : (Fin n → ℝ) → ℂ) : (Fin n → ℝ) → ℂ :=
  fun x ↦ (Complex.I * (lam j : ℂ) + (k : ℂ)) * Φ x -
    ∑ β, (m β j : ℂ) * coordPartial β Φ x

/-- Definitional unfolding of `gkzFactorX`. -/
theorem gkzFactorX_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (j : Fin N) (k : ℕ) (Φ : (Fin n → ℝ) → ℂ) :
    gkzFactorX m lam j k Φ = fun x ↦ (Complex.I * (lam j : ℂ) + (k : ℂ)) * Φ x -
      ∑ β, (m β j : ℂ) * coordPartial β Φ x := by
  rfl

@[simp, grind =]
theorem gkzFactorX_apply {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (j : Fin N) (k : ℕ) (Φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    gkzFactorX m lam j k Φ x =
      (Complex.I * (lam j : ℂ) + (k : ℂ)) * Φ x - ∑ β, (m β j : ℂ) * coordPartial β Φ x := by
  rfl

/-- `gkzFactorX` preserves `C^∞` smoothness. -/
theorem contDiff_gkzFactorX {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (j : Fin N) (k : ℕ) {Φ : (Fin n → ℝ) → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (gkzFactorX m lam j k Φ) :=
  (contDiff_const.mul hΦ).sub
    (ContDiff.sum fun β _ ↦ contDiff_const.mul (contDiff_coordPartial β hΦ))

/-- Composed reduced GKZ differential operator
$\prod_{j=1}^N \prod_{k=0}^{m_j^\alpha - 1}
(\mathrm{i}\lambda_j + k - \sum_{\beta=1}^n m_j^\beta \partial_{x^\beta})$ acting on
`(Fin n → ℝ) → ℂ`, matching the composition convention of `gkzProdY`. -/
def gkzProdX {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ) (α : Fin n)
    (Φ : (Fin n → ℝ) → ℂ) : (Fin n → ℝ) → ℂ :=
  ((List.finRange N).flatMap fun j ↦
    (List.range (m α j)).map fun k ↦ gkzFactorX m lam j k).foldr (fun op acc ↦ op acc) Φ

/-- Definitional unfolding of `gkzProdX`. -/
theorem gkzProdX_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ) (α : Fin n)
    (Φ : (Fin n → ℝ) → ℂ) :
    gkzProdX m lam α Φ =
      ((List.finRange N).flatMap fun j ↦
        (List.range (m α j)).map fun k ↦ gkzFactorX m lam j k).foldr (fun op acc ↦ op acc) Φ := by
  rfl

/-- Chain-rule intertwining between `gkzFactorY` and `gkzFactorX` along `toricProj m`: for every
`C^∞` function `Φ : (Fin n → ℝ) → ℂ`,
`gkzFactorY lam j k (Φ ∘ toricProj m) = gkzFactorX m lam j k Φ ∘ toricProj m`. -/
theorem gkzFactorY_comp_toricProj {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (j : Fin N) (k : ℕ) {Φ : (Fin n → ℝ) → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    gkzFactorY lam j k (Φ ∘ toricProj m) = (gkzFactorX m lam j k Φ) ∘ toricProj m := by
  ext y
  have hΦ_diff : DifferentiableAt ℝ Φ (toricProj m y) := hΦ.differentiable (by simp) _
  have hfd : fderiv ℝ (Φ ∘ toricProj m) y =
      (fderiv ℝ Φ (toricProj m y)).comp (toricProj m).toContinuousLinearMap :=
    (hΦ_diff.hasFDerivAt.comp y (toricProj m).toContinuousLinearMap.hasFDerivAt).fderiv
  have hcoord : coordPartial j (Φ ∘ toricProj m) y =
      ∑ β, (m β j : ℂ) * coordPartial β Φ (toricProj m y) := by
    rw [coordPartial_apply, hfd, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', toricProj_single_one, _root_.map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, Complex.real_smul, coordPartial_apply, Complex.ofReal_natCast]
  simp only [gkzFactorY_apply, Function.comp_apply, gkzFactorX_apply, hcoord]

/-- Chain-rule intertwining between `gkzProdY` and `gkzProdX` along `toricProj m`. -/
theorem gkzProdY_comp_toricProj {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (α : Fin n) {Φ : (Fin n → ℝ) → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    gkzProdY m lam α (Φ ∘ toricProj m) = (gkzProdX m lam α Φ) ∘ toricProj m := by
  rw [gkzProdY_def, gkzProdX_def]
  let idxPairs : List (Fin N × ℕ) :=
    (List.finRange N).flatMap fun j ↦ (List.range (m α j)).map fun k ↦ (j, k)
  have hY :
      ((List.finRange N).flatMap fun j ↦ (List.range (m α j)).map fun k ↦ gkzFactorY lam j k).foldr
          (fun op acc ↦ op acc) (Φ ∘ toricProj m) =
        idxPairs.foldr (fun p acc ↦ gkzFactorY lam p.1 p.2 acc) (Φ ∘ toricProj m) := by
    simp only [idxPairs, List.foldr_flatMap]
    congr 1
    ext j acc
    simp [List.foldr_map]
  have hX :
      ((List.finRange N).flatMap fun j ↦
          (List.range (m α j)).map fun k ↦ gkzFactorX m lam j k).foldr
          (fun op acc ↦ op acc) Φ =
        idxPairs.foldr (fun p acc ↦ gkzFactorX m lam p.1 p.2 acc) Φ := by
    simp only [idxPairs, List.foldr_flatMap]
    congr 1
    ext j acc
    simp [List.foldr_map]
  rw [hY, hX]
  suffices h : ∀ (l : List (Fin N × ℕ)) (Ψ : (Fin n → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) Ψ →
      l.foldr (fun p acc ↦ gkzFactorY lam p.1 p.2 acc) (Ψ ∘ toricProj m) =
        (l.foldr (fun p acc ↦ gkzFactorX m lam p.1 p.2 acc) Ψ) ∘ toricProj m from
    h idxPairs Φ hΦ
  intro l
  induction l with
  | nil => intro Ψ _; rfl
  | cons p tl ih =>
    intro Ψ hΨ
    simp only [List.foldr_cons]
    have hcont_tl :
        ContDiff ℝ (⊤ : ℕ∞) (tl.foldr (fun q acc ↦ gkzFactorX m lam q.1 q.2 acc) Ψ) := by
      clear ih
      induction tl with
      | nil => exact hΨ
      | cons q rest ihr =>
        simp only [List.foldr_cons]
        exact contDiff_gkzFactorX m lam q.1 q.2 ihr
    rw [ih Ψ hΨ, gkzFactorY_comp_toricProj m lam p.1 p.2 hcont_tl]

/-- **Factorization through $x^\alpha = \sum_{i=1}^N y^i m_i^\alpha$ (`\eqref{ToricW0}`).** -/
theorem toricMatrixElement_eq_toricReducedWavefunction {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (lam y : Fin N → ℝ) :
    toricMatrixElement m lam y = toricReducedWavefunction m lam (toricProj m y) := by
  rw [toricMatrixElement_eq_integral, toricReducedWavefunction_def]

/-- **Coincidence of the reduced wavefunction with the mirror period (`\eqref{wavefunc}`).** -/
theorem toricReducedWavefunction_eq_mirrorPeriod {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (lam : Fin N → ℝ) (x : Fin n → ℝ) :
    toricReducedWavefunction m lam x = mirrorPeriod m lam (fun α ↦ Real.exp (x α)) :=
  (mirrorPeriod_exp m lam x).symm

/-- **Reduced GKZ hypergeometric equations (`\eqref{EQQ4}`).** Under surjectivity of `toricProj m`
and column positivity `∀ j, ∃ α, 0 < m α j`, for every `α : Fin n` and `x : Fin n → ℝ`,
`gkzProdX m lam α (toricReducedWavefunction m lam) x -
  Complex.exp (x α : ℂ) * toricReducedWavefunction m lam x = 0`. -/
theorem toricReducedWavefunction_gkz_eq {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (α : Fin n) (x : Fin n → ℝ) :
    gkzProdX m lam α (toricReducedWavefunction m lam) x -
      Complex.exp (x α : ℂ) * toricReducedWavefunction m lam x = 0 := by
  obtain ⟨y, hy⟩ := hm x
  have hcomp : toricMatrixElement m lam = toricReducedWavefunction m lam ∘ toricProj m := by
    ext z; exact toricMatrixElement_eq_toricReducedWavefunction m lam z
  have hgkz := toricMatrixElement_gkz_eq hm hm_pos lam α y
  rw [hcomp, gkzProdY_comp_toricProj m lam α (contDiff_toricReducedWavefunction hm hm_pos lam)]
    at hgkz
  simp only [Function.comp_apply, hy] at hgkz
  have hexp : (∑ j, (y j : ℂ) * (m α j : ℂ)) = (x α : ℂ) := by
    have hreal : ∑ j, (m α j : ℝ) * y j = x α := by simpa [toricProj_apply] using congrFun hy α
    have hcast : ((∑ j, (m α j : ℝ) * y j : ℝ) : ℂ) = (x α : ℂ) := congrArg Complex.ofReal hreal
    simpa [mul_comm] using hcast
  rwa [hexp] at hgkz

end CorollaryOne

end Papers.arxiv_2112_15013
