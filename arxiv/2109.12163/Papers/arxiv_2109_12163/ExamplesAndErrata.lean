module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik M. Bollt, Shane D. Ross, "Is the
   Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?", arXiv:2109.12163 (v1),
   https://arxiv.org/abs/2109.12163, DOI: https://doi.org/10.3390/math9212731. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12163.CubicCarlemanAndFamily
public import Papers.arxiv_2109_12163.CubicPolynomialFamily
public import Papers.arxiv_2109_12163.Defs
public import Papers.arxiv_2109_12163.NonlinearSaddle
public import Papers.arxiv_2109_12163.NonlinearSaddleSeries
public import Papers.arxiv_2109_12163.OneDimAndGeneralTwoDim
public import Papers.arxiv_2109_12163.PolynomialFields

/-!
# Joint Non-Vacuity Witnesses and Compiled Errata Verification

Consolidates joint satisfiability witnesses across all major parameter families of Bollt and Ross
(*Is the Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?*, `arXiv:2109.12163v1`)
together with self-contained compiling verification theorems for every mathematical note and
sharp repair documented in `Papers/arxiv_2109_12163/README.md` (`## Formalization Notes`), all
under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped Matrix ContDiff

namespace Papers.arxiv_2109_12163

/-! ### 1. Joint Non-Vacuity Witnesses on Non-Degenerate Domain Objects -/

section JointNonVacuityWitnesses

/-- Concrete 1D affine flow witness with `λ = 0` and non-zero attraction rate `s₁ = 2`. -/
theorem witness_1d_affine_zero :
    let f : ℝ → ℝ := fun y ↦ 2 * y + 3
    let p₀ : EuclideanSpace ℝ (Fin 1) := lineVec1 5
    attractionRate (lineVecField f) p₀ = 2 ∧
      (2 : ℝ) ≠ 0 ∧
      IsKoopmanPDE (lineVecField f) univ (0 : ℝ) (attractionRate (lineVecField f)) ∧
      HasOrbitOn (lineVecField f) univ univ (fun t ↦ affineVecFlow1D 2 3 t p₀) ∧
      attractionRate (lineVecField f) (affineVecFlow1D 2 3 1 p₀) =
        Real.exp ((0 : ℝ) * 1) * attractionRate (lineVecField f) p₀ :=
  ⟨attractionRate_affine1D 2 3 (lineVec1 5), by norm_num,
    isKoopmanPDE_attractionRate_affine1D_real 2 3,
    hasOrbitOn_affineVecFlow1D 2 3 (lineVec1 5),
    attractionRate_affineVecFlow1D 2 3 1 (lineVec1 5)⟩

/-- Concrete global `C^∞` non-vanishing 1D witness with `λ = 2` and non-zero `s₁`. -/
theorem witness_1d_nonlinear_nonzero :
    let v := counterexampleVec1D 2
    let p₀ : EuclideanSpace ℝ (Fin 1) := lineVec1 1
    ContDiff ℝ ∞ v ∧
      deriv v 1 ≠ 0 ∧
      attractionRate (lineVecField v) p₀ = deriv v 1 ∧
      IsKoopmanPDE (lineVecField v) univ 2 (attractionRate (lineVecField v)) ∧
      HasOrbitOn (lineVecField v) univ univ (fun t ↦ counterexampleVecFlow1D 2 t p₀) ∧
      attractionRate (lineVecField v) (counterexampleVecFlow1D 2 (-1) p₀) =
        Real.exp (2 * (-1 : ℝ)) * attractionRate (lineVecField v) p₀ := by
  refine ⟨contDiff_infty_counterexampleVec1D 2,
    deriv_counterexampleVec1D_ne_zero (by norm_num : (2 : ℝ) ≠ 0) 1, ?_,
    isKoopmanPDE_attractionRate_counterexampleVec1D 2,
    hasOrbitOn_counterexampleVecFlow1D (by norm_num) (lineVec1 1),
    attractionRate_counterexampleVecFlow1D (by norm_num) (-1) (lineVec1 1)⟩
  rw [attractionRate_lineVecField_lineVec1
    ((hasDerivAt_counterexampleVec1D 2 1).differentiableAt)]

/-- Concrete planar quadratic vector field witness `(λ, a20) = (1, 1)` at `(1, 1)` where
`s₂ = u_x = 4 ≠ 0` solves the Koopman PDE on the nonempty open half-plane `{2 < 4(x + y)}`. -/
theorem witness_quad_repulsion_keig :
    let w := quadFamilyField 1 1
    let p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 1 1
    HasZeroShear w univ ∧
      p₀ ∈ {p : EuclideanSpace ℝ (Fin 2) | 2 * (1 : ℝ) < 4 * 1 * (p 0 + p 1)} ∧
      repulsionRate w p₀ = 4 ∧
      attractionRate w p₀ = -2 ∧
      IsKoopmanPDE w {p | 2 * (1 : ℝ) < 4 * 1 * (p 0 + p 1)} 1 (repulsionRate w) ∧
      ¬ IsKoopmanPDE w {p | 2 < 4 * (p 0 + p 1)} 1 (attractionRate w) := by
  refine ⟨hasZeroShear_iff.mpr fun p _ ↦ quadFamilyField_zeroShear 1 1 p, ?_, ?_, ?_,
    isKoopmanPDE_repulsionRate_quadFamilyField 1 1,
    quadFamilyField_attractionRate_not_isKoopmanPDE 1⟩
  · simp [planarVec2_zero, planarVec2_one]; norm_num
  · rw [repulsionRate_quadFamilyField]; simp [planarVec2_zero, planarVec2_one]; norm_num
  · rw [attractionRate_quadFamilyField]; simp [planarVec2_zero, planarVec2_one]; norm_num

/-- Concrete planar cubic vector field witness `(λ, c, k, a00) = (2, 2/3, -1/3, -2)` at
`(1/2, 0)` where `0 < 2`, `s₁ = 1/4 ≠ 0`, and `s₁` solves the Koopman PDE with `λ = 2`. -/
theorem witness_cubic_attraction_keig :
    let w := cubicFamilyField 2 (2 / 3) (-1 / 3) (-2)
    let p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 (1 / 2) 0
    HasZeroShear w univ ∧
      w = cubicExampleField ∧
      attractionRate w p₀ = 1 / 4 ∧
      repulsionRate w p₀ = 7 / 4 ∧
      p₀ ∈ {p : EuclideanSpace ℝ (Fin 2) |
        (2 / 3 : ℝ) / (3 * (-1 / 3 : ℝ) ^ 2) +
          (2 * (2 / 3 : ℝ) / (-1 / 3 : ℝ)) * (p 0 + p 1) +
          3 * (2 / 3 : ℝ) * (p 0 + p 1) ^ 2 < 2} ∧
      IsKoopmanPDE w {p : EuclideanSpace ℝ (Fin 2) |
        (2 / 3 : ℝ) / (3 * (-1 / 3 : ℝ) ^ 2) +
          (2 * (2 / 3 : ℝ) / (-1 / 3 : ℝ)) * (p 0 + p 1) +
          3 * (2 / 3 : ℝ) * (p 0 + p 1) ^ 2 < 2} 2 (attractionRate w) := by
  refine ⟨hasZeroShear_iff.mpr fun p _ ↦ cubicFamilyField_zeroShear 2 (2 / 3) (-1 / 3) (-2) p,
    cubicExampleField_def.symm, ?_, ?_, ?_,
    isKoopmanPDE_attractionRate_cubicFamilyField 2 (2 / 3) (-1 / 3) (-2) (by norm_num)⟩
  · rw [attractionRate_cubicFamilyField]; simp [planarVec2_zero, planarVec2_one]; norm_num
  · rw [repulsionRate_cubicFamilyField]; simp [planarVec2_zero, planarVec2_one]; norm_num
  · simp [planarVec2_zero, planarVec2_one]; norm_num

/-- Concrete Carleman linearization and higher-order family witness at `(1, 2)` and `(-1/2, 0)`. -/
theorem witness_carleman_and_higherOrder :
    let p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 1 2
    let q₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 (-1 / 2) 0
    let P : Polynomial ℝ := Polynomial.X ^ 3 + Polynomial.X ^ 4
    carlemanLift (simplifiedCubicFlow (-1) (-1) 1 p₀) =
        NormedSpace.exp ((1 : ℝ) • carlemanMatrix (-1) (-1)) *ᵥ carlemanLift p₀ ∧
      Dynamics.Semigroup.koopmanOp (simplifiedCubicFlow (-1) (-1)) 1
          (fun q ↦ (3 / 2 : ℝ) * (-1 : ℝ) * q 0 ^ 2) p₀ =
        Real.exp (-1 : ℝ) * ((3 / 2 : ℝ) * (-1 : ℝ) * p₀ 0 ^ 2) ∧
      attractionRate (higherOrderFamilyField 1 P) q₀ = 1 / 8 ∧
      P.derivative.eval (q₀ 0) ≤ 1 := by
  have hq : (Polynomial.X ^ 3 + Polynomial.X ^ 4 : Polynomial ℝ).derivative.eval
      ((planarVec2 (-1 / 2) 0 : EuclideanSpace ℝ (Fin 2)) 0) ≤ 1 := by
    simp [Polynomial.derivative_add]; norm_num
  refine ⟨carlemanLift_simplifiedCubicFlow_eq_exp_mulVec (-1) (-1) 1 (planarVec2 1 2), ?_, ?_, hq⟩
  · simpa using koopmanOp_simplifiedCubicFlow_smul_sq (-1) (-1) ((3 / 2 : ℝ) * (-1 : ℝ)) 1
      (planarVec2 1 2)
  · rw [(attractionRate_higherOrderFamilyField_eq_half_deriv_iff 1 _ _).mpr hq]
    simp [Polynomial.derivative_add]; norm_num

/-- Concrete convergent nonlinear saddle KEIG series and uncountable multiplicity witness at
`(3/2, 1/2) ∈ saddlePuncturedDomain` with `|1/2| < 1/√2`. -/
theorem witness_nonlinear_saddle_convergent_series :
    let p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 (3 / 2) (1 / 2)
    p₀ ∈ saddlePuncturedDomain ∧
      |p₀ 1| < 1 / Real.sqrt 2 ∧
      attractionRate saddleField p₀ = -1 / 4 ∧
      Tendsto (fun t ↦ flowFTLE saddleFlow t p₀) (𝓝[<] (0 : ℝ)) (𝓝 (1 / 4)) ∧
      HasSum (fun k : ℕ ↦ saddleSeriesTerm k p₀) (attractionRate saddleField p₀) ∧
      HasSum (fun k : ℕ ↦ Real.exp (-2 * (k : ℝ) * 1) * saddleSeriesTerm k p₀)
        (Dynamics.Semigroup.koopmanOp saddleFlow 1 (attractionRate saddleField) p₀) ∧
      HasSum (fun m : ℕ ↦ Ring.choose (-1 / 2 : ℝ) m *
          (3 : ℝ) ^ (-((1 + 2 * (m : ℝ)) / 2)) *
          saddleKEIGReal (fun _ ↦ 1) (-(1 + 2 * (m : ℝ))) p₀) (1 / 2) ∧
      Uncountable (Set.range (fun c : ℝ ↦
        saddlePuncturedDomain.domRestrict (saddleMultiplicityFamily (1 + Complex.I) c))) := by
  set p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 (3 / 2) (1 / 2)
  have hmem : p₀ ∈ saddlePuncturedDomain := by
    rw [mem_saddlePuncturedDomain_iff, planarVec2_one]; norm_num
  have hlt : |p₀ 1| < 1 / Real.sqrt 2 := by
    rw [planarVec2_one, abs_of_pos (by norm_num),
      lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have hsq : ((1 / 2 : ℝ) * Real.sqrt 2) ^ 2 < (1 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hpos : (0 : ℝ) < p₀ 1 := by rw [planarVec2_one]; norm_num
  have hs1 : attractionRate saddleField p₀ = -1 / 4 := by
    rw [attractionRate_saddleField_eq_of_sq_le (by rw [planarVec2_one]; norm_num), planarVec2_one]
    norm_num
  have hftle : Tendsto (fun t ↦ flowFTLE saddleFlow t p₀) (𝓝[<] (0 : ℝ)) (𝓝 (1 / 4)) := by
    have ht := tendsto_flowFTLE_saddleFlow_left_of_sq_lt
      (saddlePuncturedDomain_subset hmem) (by rw [planarVec2_one]; norm_num)
    have hlim : (1 - 3 * p₀ 1 ^ 2 : ℝ) = 1 / 4 := by rw [planarVec2_one]; norm_num
    rwa [hlim] at ht
  refine ⟨hmem, hlt, hs1, hftle, hasSum_saddleSeriesTerm_attractionRate hlt,
    koopmanOp_saddleFlow_attractionRate_hasSum zero_le_one hlt, ?_,
    uncountable_saddleMultiplicityFamily (1 + Complex.I)⟩
  simpa [p₀] using hasSum_coordOne_saddleKEIGReal hpos (lt_of_abs_lt hlt)

end JointNonVacuityWitnesses

/-! ### 2. Bundled Verification Theorems for Source Discrepancies (#1–#6) -/

section ErrataVerification

/-- **Erratum #1 (Section 4)**: counterexample `counterexampleVec1D 1` disproves the unrestricted
1D claim on `ℝ` (`λ = 1 ≠ 0`, `C^∞`, `deriv ≠ 0` everywhere, exact flow equivariance), paired with
the two sharp repairs (polynomials and `C¹` functions vanishing at least once). -/
theorem erratum_1_1d_global_vs_repairs :
    (ContDiff ℝ ∞ (counterexampleVec1D 1) ∧
      (∀ x, deriv (counterexampleVec1D 1) x ≠ 0) ∧
      IsKoopmanPDE (lineVecField (counterexampleVec1D 1)) univ 1
        (attractionRate (lineVecField (counterexampleVec1D 1))) ∧
      ∀ p t, attractionRate (lineVecField (counterexampleVec1D 1))
          (counterexampleVecFlow1D 1 t p) =
        Real.exp (1 * t) * attractionRate (lineVecField (counterexampleVec1D 1)) p) ∧
    (∀ (P : Polynomial ℝ) (lam : ℂ), lam ≠ 0 →
      IsKoopmanPDE (lineVecField (fun x ↦ P.eval x)) univ lam
        (fun p ↦ (attractionRate (lineVecField (fun x ↦ P.eval x)) p : ℂ)) →
      P.derivative = 0) ∧
    (∀ (f : ℝ → ℝ) (lam : ℂ), ContDiff ℝ 1 f →
      (∀ x, f x ≠ 0 → DifferentiableAt ℝ (deriv f) x) →
      lam ≠ 0 → (∃ x₀, f x₀ = 0) →
      IsKoopmanPDE (lineVecField f) univ lam
        (fun p ↦ (attractionRate (lineVecField f) p : ℂ)) →
      ∀ x, deriv f x = 0) :=
  ⟨⟨(counterexample_section4_claim (by norm_num : (1 : ℝ) ≠ 0)).1,
    (counterexample_section4_claim (by norm_num : (1 : ℝ) ≠ 0)).2.2.1,
    (counterexample_section4_claim (by norm_num : (1 : ℝ) ≠ 0)).2.2.2.1,
    fun p t ↦ ((counterexample_section4_claim (by norm_num : (1 : ℝ) ≠ 0)).2.2.2.2 p t).2.2⟩,
    fun _ _ hlam hpde ↦ (attractionRate_polynomial_eq_zero_of_isKoopmanPDE hlam hpde).1,
    fun _ _ hf1 hf2 hlam hzero hpde ↦
      (deriv_eq_zero_of_isKoopmanPDE_with_zero hf1 hf2 hlam hzero hpde).1⟩

/-- **Erratum #2 (Section 5)**: at `(0, 9/10) ∈ saddleDomain` (`2/3 < y^2 < 1`), both the
single-branch FTLE formula Eqs. (29)--(30) and `s₁ = -1 + 3 y^2` break down, while both hold on
`y^2 < 2/3`. -/
theorem erratum_2_nonlinear_saddle_ftle_and_s1 :
    (let p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 0 (9 / 10)
     p₀ ∈ saddleDomain ∧
      (∀ᶠ t in 𝓝[<] (0 : ℝ), flowFTLE saddleFlow t p₀ = -1 ∧
        flowFTLE saddleFlow t p₀ ≠ -(1 / (2 * t)) * Real.log
          (Real.exp (4 * t) / ((1 - p₀ 1 ^ 2) * Real.exp (2 * t) + p₀ 1 ^ 2) ^ 3)) ∧
      attractionRate saddleField p₀ = 1 ∧
      attractionRate saddleField p₀ ≠ -1 + 3 * p₀ 1 ^ 2) ∧
    (∀ p ∈ saddleDomain, p 1 ^ 2 < 2 / 3 →
      Tendsto (fun t ↦ flowFTLE saddleFlow t p) (𝓝[<] (0 : ℝ)) (𝓝 (1 - 3 * p 1 ^ 2)) ∧
      attractionRate saddleField p = -1 + 3 * p 1 ^ 2) :=
  ⟨⟨flowFTLE_saddleFlow_counterexample_nine_tenths.1,
    flowFTLE_saddleFlow_counterexample_nine_tenths.2.2.1,
    attractionRate_saddleField_counterexample_nine_tenths.2.1,
    attractionRate_saddleField_counterexample_nine_tenths.2.2.2⟩,
    fun _ hp hy ↦ ⟨tendsto_flowFTLE_saddleFlow_left_of_sq_lt hp hy,
      attractionRate_saddleField_eq_of_sq_le hy.le⟩⟩

/-- **Erratum #3 (Section 5 series)**: bundles the Eq. (35) (`main.tex` line 572) cross-term
factor-of-2 typo, the Eq. (38) (`main.tex` line 595) `(3 y^2)^6` typo, Eq. (40) (`main.tex`
line 608) coefficient/exponent/eigenvalue errors, divergence at `(0, 4/5)` (within `y^2 < 2/3`),
and exact convergence of the repaired series to `s₁` on `|y| < 1/√2`. -/
theorem erratum_3_nonlinear_saddle_series :
    ((-(1 : ℝ) / 2 + (1 / 4) * (1 / 2 + 1) - (1 / 12) * (1 / 2 + 1) * (1 / 2 + 2)) -
        (-(1 * (1 - 2) * (1 - 4)) / 48) = -3 / 8 ∧
      ¬ ((fun y : ℝ ↦ (1 - y ^ 2) ^ ((1 : ℝ) / 2) -
          (1 + (-(1 : ℝ) / 2) * y ^ 2 + (-(1 : ℝ) / 2 + (1 / 4) * (1 / 2 + 1)) * y ^ 4 +
            (-(1 : ℝ) / 2 + (1 / 4) * (1 / 2 + 1) -
              (1 / 12) * (1 / 2 + 1) * (1 / 2 + 2)) * y ^ 6)) =O[𝓝 (0 : ℝ)]
          (fun y ↦ y ^ 8))) ∧
    ((3 * (1 / 2 : ℝ) ^ 2) ^ 6 ≠ 27 * (1 / 2 : ℝ) ^ 6 ∧
      ¬ ((fun z : ℝ ↦ (1 / 9 : ℝ) * (3 * z ^ 2) ^ 6 * (1 + 3 * z ^ 2) - (3 * z ^ 6 + 9 * z ^ 8))
        =O[𝓝 (0 : ℝ)] (fun z ↦ z ^ 8))) ∧
    ((-1 / 3 : ℝ) ^ (2 * (2 - 1)) * (saddleRatio (saddleBasePoint 1)) ^ (-(2 : ℝ) / 2) = 1 / 9 ∧
      saddleSeriesTerm 2 saddleBasePoint = -1 / 3) ∧
    (planarVec2 0 (4 / 5) ∈ saddleDomain ∧
      (planarVec2 0 (4 / 5) : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 < 2 / 3 ∧
      ¬ Summable (fun k : ℕ ↦ saddleSeriesTerm k (planarVec2 0 (4 / 5)))) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2), |p 1| < 1 / Real.sqrt 2 →
      HasSum (fun k : ℕ ↦ saddleSeriesTerm k p) (attractionRate saddleField p)) :=
  ⟨⟨(eq572_cross_term_erratum 1 (by norm_num) (by norm_num)).1.trans (by norm_num),
    (eq572_cross_term_erratum 1 (by norm_num) (by norm_num)).2.2.1⟩,
    ⟨(phi_neg_six_eq595_typo (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num)).2.2.2.1,
      (phi_neg_six_eq595_typo (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num)).2.2.2.2⟩,
    ⟨saddleSeries_eq608_erratum.1, saddleSeries_eq608_erratum.2.1⟩,
    ⟨not_summable_saddleSeriesTerm_four_fifths.1,
      not_summable_saddleSeriesTerm_four_fifths.2.1,
      not_summable_saddleSeriesTerm_four_fifths.2.2.2.2⟩,
    fun _ hp ↦ hasSum_saddleSeriesTerm_attractionRate hp⟩

/-- **Erratum #4 (Section 6)**: under zero shear `∂_y u = -∂_x v`, Eqs. (45) and (48) swap
outside `{∂_y v ≤ ∂_x u}`, witnessed at `(3, 0)` on the paper's own cubic field Eq. (71). -/
theorem erratum_4_zero_shear_min_max :
    let w := planarVecField cubicCounterexampleU cubicCounterexampleV
    let p := planarVec2 3 0
    HasZeroShear w univ ∧
      attractionRate w p = -2 ∧
      repulsionRate w p = 4 ∧
      attractionRate w p ≠ partialY (fun q ↦ w q 1) p ∧
      repulsionRate w p ≠ partialX (fun q ↦ w q 0) p :=
  ⟨counterexample_section6_zeroShear_formula.1,
    counterexample_section6_zeroShear_formula.2.2.2.1,
    counterexample_section6_zeroShear_formula.2.2.2.2.1,
    counterexample_section6_zeroShear_formula.2.2.2.2.2.1,
    counterexample_section6_zeroShear_formula.2.2.2.2.2.2⟩

/-- **Erratum #5 (Sections 7.3–7.6)**: bundles the `(r - 1)^2` failure at `r = 3` (Eq. (75)),
the Eq. (81) (`main.tex` line 1014) sign/branch failure, Figure 4 non-KEIG at `(0, 0)` for
`(-1, -1)`, the `c < 0, λ > 0` ridge, the Eq. (82) (`main.tex` line 1040) `y₃ = x₂³` Carleman
lift typo, and the Eq. (86) (`main.tex` line 1105) multi-eigenvalue obstruction (`c₄, λ ≠ 0`). -/
theorem erratum_5_cubic_transforms_and_family :
    (attractionRate cubicExampleAltField (planarVec2 3 0) = -2 ∧
      attractionRate cubicExampleAltField (planarVec2 3 0) ≠ (3 - 1) ^ 2) ∧
    (attractionRate (simplifiedCubicField (-1) (-1)) (planarVec2 1 0) = -(3 / 2) ∧
      -(3 / 2 : ℝ) * (-1) * (1 : ℝ) ^ 2 = 3 / 2 ∧
      attractionRate (simplifiedCubicField (-1) (-1)) (planarVec2 0 0) = -1 ∧
      (∀ μ : ℝ, ¬ IsKoopmanPDE (simplifiedCubicField (-1) (-1))
        {p : EuclideanSpace ℝ (Fin 2) | |p 0| < 1 / Real.sqrt 3} μ
        (attractionRate (simplifiedCubicField (-1) (-1)))) ∧
      ∀ p : EuclideanSpace ℝ (Fin 2),
        attractionRate (simplifiedCubicField 1 (-1)) p = (3 / 2) * (-1 : ℝ) * p 0 ^ 2 ∧
          attractionRate (simplifiedCubicField 1 (-1)) p ≤ 0 ∧
          (attractionRate (simplifiedCubicField 1 (-1)) p = 0 ↔ p 0 = 0)) ∧
    (¬ HasDerivAt (fun t ↦ carlemanLiftTypo (simplifiedCubicFlow 0 1 t (planarVec2 1 1)))
      (carlemanMatrix 0 1 *ᵥ
        carlemanLiftTypo (simplifiedCubicFlow 0 1 0 (planarVec2 1 1))) 0) ∧
    (¬ IsKoopmanPDE (higherOrderFamilyField 1 (Polynomial.X ^ 3 + Polynomial.X ^ 4)) Set.univ 1
        (fun q ↦ -(1 / 2 : ℝ) *
          (Polynomial.X ^ 3 + Polynomial.X ^ 4).derivative.eval (q 0)) ∧
      ∀ μ : ℝ, ¬ IsKoopmanPDE
        (higherOrderFamilyField 1 (Polynomial.X ^ 3 + Polynomial.X ^ 4))
        {p : EuclideanSpace ℝ (Fin 2) |
          (Polynomial.X ^ 3 + Polynomial.X ^ 4).derivative.eval (p 0) < 1} μ
        (attractionRate (higherOrderFamilyField 1 (Polynomial.X ^ 3 + Polynomial.X ^ 4)))) :=
  ⟨⟨(attractionRate_cubicExampleAltField_at_three 0).1,
    (attractionRate_cubicExampleAltField_at_three 0).2.2⟩,
    ⟨fig4_attractionRate_at_one_ne_neg_sign.1,
      fig4_attractionRate_at_one_ne_neg_sign.2,
      fig4_attractionRate_at_zero 0,
      fig4_attractionRate_not_isKoopmanPDE_near_zero,
      fun p ↦ simplifiedCubicField_c_neg_ridge_of_pos_lam (by norm_num) (by norm_num) p⟩,
    not_hasDerivAt_carlemanLiftTypo,
    ⟨higherOrderFamilyField_c4_not_isKoopmanPDE_signed_half_deriv,
      higherOrderFamilyField_c4_attractionRate_not_isKoopmanPDE⟩⟩

/-- **Erratum #6 (Appendix B)**: exposes the binomial Taylor errors at `main.tex` lines 1231 and
1234 and the wrong `y`-series coefficients `-2, 25/8` at line 1240 (correct: `1, -1/2, +3/8`),
together with the exact `(-1)^r` sign difference for `y < 0`. -/
theorem erratum_6_appendix_b_coefficients :
    (¬ ((fun y : ℝ ↦ (1 - y ^ 2) ^ (-1 / 2 : ℝ) -
        (1 + (1 / 2 : ℝ) * y ^ 2 - (1 / 8 : ℝ) * y ^ 4 + (1 / 16 : ℝ) * y ^ 6)) =O[𝓝 (0 : ℝ)]
        (fun y ↦ y ^ 6)) ∧
      ¬ ((fun y : ℝ ↦ (1 - y ^ 2) ^ (-3 / 2 : ℝ) -
        (1 + (3 / 2 : ℝ) * y ^ 2 + (3 / 8 : ℝ) * y ^ 4 - (1 / 16 : ℝ) * y ^ 6)) =O[𝓝 (0 : ℝ)]
        (fun y ↦ y ^ 6))) ∧
    (Ring.choose (-1 / 2 : ℝ) 1 = -1 / 2 ∧
      Ring.choose (-1 / 2 : ℝ) 2 = 3 / 8 ∧
      ¬ ((fun y : ℝ ↦ y - (y * (1 - y ^ 2) ^ (-1 / 2 : ℝ) -
        2 * y ^ 3 * (1 - y ^ 2) ^ (-3 / 2 : ℝ) +
        (25 / 8 : ℝ) * y ^ 5 * (1 - y ^ 2) ^ (-5 / 2 : ℝ))) =O[𝓝 (0 : ℝ)]
        (fun y ↦ y ^ 5))) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2), -1 < p 1 → p 1 < 0 →
      saddleKEIGReal (fun s ↦ s ^ 0) (-1 : ℝ) p =
        (Real.sqrt 3) * (-saddleSmoothBasisKEIG 0 1 p)) := by
  refine ⟨appendixB_taylor_erratum,
    ⟨eq1240_coefficients_erratum.2.1, eq1240_coefficients_erratum.2.2.1,
      eq1240_coefficients_erratum.2.2.2.2.2⟩,
    fun p hp0 hp1 ↦ ?_⟩
  have h := saddleKEIGReal_pow_eq_saddleSmoothBasisKEIG_of_neg 0 1 hp0 hp1
  simpa using h

end ErrataVerification

end Papers.arxiv_2109_12163
