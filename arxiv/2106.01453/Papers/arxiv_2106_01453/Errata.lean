module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Chen, Jean-Bernard Lasserre, Victor
   Magron, and Edouard Pauwels, "Semialgebraic Representation of Monotone Deep Equilibrium Models
   and Applications to Certification", arXiv:2106.01453 (v1), https://arxiv.org/abs/2106.01453.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01453.LipschitzModel
public import Papers.arxiv_2106_01453.RobustnessModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Compiling Counterexamples for Compiled Source Discrepancies (`arXiv:2106.01453v1`)

This module records four self-contained, compiling counterexamples on genuine `MonDEQ` networks
corresponding to the four mathematical discrepancies documented in
`README.md#formalization-notes` for `monDEQ.tex`
(`arXiv:2106.01453v1`):

1. **Omitted output-bias gap in `CertMON-i` (Section 3.1, lines 149–155)**:
   `certMonRaw_not_sufficient_of_nonzero_bias` constructs a `MonDEQ 1 1 2` with `u = ![1]` and
   nonzero output bias `c = ![0, 2]` where the bias-free POP `certMonRawPOP` admits an order-1
   (Shor) Putinar certificate with strictly negative upper bound `lam = -1 < 0`, yet the network
   is not `1`-robust at `x₀ = ![0]`.
2. **Existential vs. universal dual-norm constraint in `\eqref{lipmonf}` / `\eqref{eq}`
   (Section 3.2 line 181, Appendix A.1 lines 360, 404, 414, Appendix A.2 line 423)**:
   `existential_w_dualNorm_unbounded` packages the witness that quantifying `w` existentially
   under `w ⬝ᵥ v ≤ 1` and `‖w‖_q ≤ 1` (`w = 0`) leaves the objective unbounded above.
3. **Elementwise implicit Jacobian equation for Clarke vs. Bouligand Jacobians
   (Appendix A.1, `\eqref{eq4}`, line 400)**:
   `clarkeJacobianMat_not_subset_implicit_eq` constructs a `MonDEQ 2 2 1` whose Clarke
   generalized Jacobian at `0` contains `(1 / 4 : ℝ) • 1`, for which no `s ∈ reluVecSubgrad 0`
   satisfies `J = Matrix.diagonal s * (N.W * J + N.U)`.
4. **Appendix A.2 `LipMON-c` $L_2$ norm bounds on `y` and `r` (lines 421–428)**:
   `lipMonC_norm_bound_counterexample_small_m` (`m = 1 / 2 < 1`, giving `‖y‖₂ = ‖r‖₂ = 2 > 1`)
   and `lipMonC_norm_bound_counterexample_skew_W` (`m = 1 ≥ 1` with skew-symmetric off-diagonal
   `W`, giving `‖r‖₂ = √101 > 10 > 1`) show that `‖r‖₂ ≤ ‖C‖₂ ‖v‖₂` and `‖y‖₂ ≤ ‖C‖₂ ‖v‖₂`
   require the sharp factors `1 / m` and `1 + ‖W‖₂ / m` proved in `LipschitzModel.lean`.

## Main declarations

- `MonDEQ.Errata.biasedCounterexampleMonDEQ`,
  `MonDEQ.Errata.certMonRaw_not_sufficient_of_nonzero_bias`
- `MonDEQ.Errata.existential_w_dualNorm_unbounded`
- `MonDEQ.Errata.nonconvexImplicitMonDEQ`, `MonDEQ.Errata.clarkeJacobianMat_not_subset_implicit_eq`
- `MonDEQ.Errata.smallMonotonicityMonDEQ`, `MonDEQ.Errata.lipMonC_norm_bound_counterexample_small_m`
- `MonDEQ.Errata.skewMonotonicityMonDEQ`, `MonDEQ.Errata.lipMonC_norm_bound_counterexample_skew_W`

## Source correspondence

Corresponds to `monDEQ.tex` (`arXiv:2106.01453v1`):
- Section 3.1, `\label{cert}` and `\eqref{certmon}` (lines 149–155).
- Section 3.2, `\eqref{lipmonf}` (line 181), and Appendix A.1, `\eqref{eq}` (line 360),
  `\eqref{eq4}` (line 400), `\eqref{lipmonb}` (line 414).
- Appendix A.2, `\label{detail_lip}` and `\eqref{lipmonc}` (lines 421–428).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2106_01453.MonDEQ.Errata

/-! ### 1. Omitted output-bias difference `c_i - c_{y₀}` in `CertMON-i` (Section 3.1) -/

/-- A `MonDEQ 1 1 2` with `W = 0`, `U = 0`, `u = ![1]`, `C = !![1; 0]`, `c = ![0, 2]`, and `m = 1`:
its hidden state is identically `![1]` and its output is identically `![1, 2]`. -/
def biasedCounterexampleMonDEQ : MonDEQ 1 1 2 :=
  MonDEQ.mk 0 0 ![1] !![1; 0] ![0, 2] 1 one_pos fun z ↦ by
    simp [Matrix.one_mulVec]

/-- For `biasedCounterexampleMonDEQ` at `x₀ = ![0]`, `ε = 1`, `q = ⊤`, `y₀ = 0`, `i = 1`, the
bias-free POP `certMonRawPOP` admits an order-1 Putinar certificate with `lam = -1 < 0`, yet
`biasedCounterexampleMonDEQ` is not `1`-robust at `![0]` with label `0` because `c 1 - c 0 = 2`. -/
theorem certMonRaw_not_sufficient_of_nonzero_bias :
    (certMonRawPOP biasedCounterexampleMonDEQ ⊤ ![0] 1 0 1).IsPutinarCert 1 (-1) ∧
      ¬ IsEpsRobust biasedCounterexampleMonDEQ ⊤ ![0] 1 0 := by
  classical
  refine ⟨?_, ?_⟩
  · let P := certMonRawPOP biasedCounterexampleMonDEQ ⊤ ![0] 1 0 1
    have hdeg : ∀ c : CertMonConstraintIdx 1 1 ⊤, ceilHalfDeg (P.constraints c) ≤ 1 :=
      fun c ↦ ceilHalfDeg_le_iff.mpr
        (totalDegree_certMonConstraints_le_two biasedCounterexampleMonDEQ (Or.inl rfl)
          ![0] 1 c)
    let cLin : CertMonConstraintIdx 1 1 ⊤ := Sum.inl (2, 0)
    let s : CertMonConstraintIdx 1 1 ⊤ → ℝ := fun c ↦ if c = cLin then 1 else 0
    have hs_nonneg : ∀ c, 0 ≤ s c := fun c ↦ by dsimp [s]; split_ifs <;> norm_num
    refine PolynomialOpt.isPutinarCert_iff.mpr
      ⟨hdeg, 0, fun c ↦ MvPolynomial.C (s c),
        Optimization.SumOfSquares.isBoundedDegreeSOS_zero 1,
        fun c ↦ (Optimization.SumOfSquares.isBoundedDegreeSOS_C 0 (hs_nonneg c)).mono
          (Nat.zero_le _), ?_⟩
    have hsum : (∑ c : CertMonConstraintIdx 1 1 ⊤, MvPolynomial.C (s c) * P.constraints c) =
        P.constraints cLin := by
      rw [← Finset.sum_subset (s₁ := {cLin}) (Finset.subset_univ _) fun c _ hc ↦ by
        simp only [Finset.mem_singleton] at hc; simp [s, hc]]
      simp [s]
    have hobj : P.obj = -(MvPolynomial.X (Sum.inr 0)) := by
      simp only [P, certMonRawPOP_obj, certMonRawObj_def, Fin.sum_univ_one, scoreGapVec_apply,
        biasedCounterexampleMonDEQ, mk_C, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, zero_sub]
      rw [map_neg, map_one, neg_one_mul]
    have hcon : P.constraints cLin = MvPolynomial.X (Sum.inr 0) - 1 := by
      simp only [P, cLin, certMonRawPOP_constraints, certMonConstraints_def, Sum.elim_inl,
        certMonFixedConstraint_two, certMonAffineLayer_def, Fin.sum_univ_one,
        biasedCounterexampleMonDEQ, mk_W, mk_U, mk_u, Matrix.zero_apply, MvPolynomial.C_0,
        zero_mul, Matrix.cons_val_zero, Fin.isValue, add_zero, zero_add, MvPolynomial.C_1]
    rw [hsum, hobj, hcon, zero_add, map_neg, map_one]; ring
  · intro hrob
    have hhid : biasedCounterexampleMonDEQ.hidden ![0] = ![1] := by
      symm; refine biasedCounterexampleMonDEQ.eq_hidden_of_fixedPoint ?_
      ext i; fin_cases i
      simp [biasedCounterexampleMonDEQ, reluVec_apply, relu_def]
    have hev1 : biasedCounterexampleMonDEQ.eval ![0] 1 = 2 := by
      rw [eval_apply, hhid]
      simp [biasedCounterexampleMonDEQ, Matrix.mulVec, dotProduct]
    have hev0 : biasedCounterexampleMonDEQ.eval ![0] 0 = 1 := by
      rw [eval_apply, hhid]
      simp [biasedCounterexampleMonDEQ, Matrix.mulVec, dotProduct]
    have h0 := hrob ![0] (mem_lpBall_self ⊤ ![0] zero_le_one) 1 (by decide)
    rw [hev1, hev0] at h0
    norm_num at h0

/-! ### 2. Existential vs. universal dual-norm constraint in `\eqref{lipmonf}` / `\eqref{eq}` -/

/-- When `w` is quantified existentially under `w ⬝ᵥ v ≤ 1` and `lpNorm q w ≤ 1` (as written in
`\eqref{lipmonf}`, `\eqref{eq}`, `\eqref{lipmonb}`, `\eqref{lipmonc}`), choosing `w = 0` admits
arbitrarily large `v` and leaves the objective set unbounded above. -/
theorem existential_w_dualNorm_unbounded :
    ¬ BddAbove {t ⬝ᵥ (Jᵀ *ᵥ (witnessMonDEQ.Cᵀ *ᵥ v)) |
      (x : Fin 2 → ℝ) (_ : x ∈ (univ : Set (Fin 2 → ℝ))) (J : Matrix (Fin 2) (Fin 2) ℝ)
      (_ : J ∈ clarkeJacobianMat witnessMonDEQ.hidden x) (t : Fin 2 → ℝ)
      (_ : lpNorm ⊤ t ≤ 1) (v : Fin 2 → ℝ) (w : Fin 2 → ℝ)
      (_ : w ⬝ᵥ v ≤ 1) (_ : lpNorm ⊤ w ≤ 1)} :=
  not_bddAbove_existential_w_barLipschitzSet

/-! ### 3. Elementwise implicit Jacobian equation (`\eqref{eq4}`, line 400) -/

/-- A `MonDEQ 2 2 1` with `W = !![-1, 0; 2, -1]`, `U = 1`, `u = 0`, `C = !![1, 0]`, `c = 0`,
`m = 1`: strong monotonicity holds since
`z ⬝ᵥ (1 - W) *ᵥ z = (z 0 - z 1)^2 + z 0^2 + z 1^2 ≥ z ⬝ᵥ z`. -/
def nonconvexImplicitMonDEQ : MonDEQ 2 2 1 :=
  MonDEQ.mk !![-1, 0; 2, -1] 1 0 !![1, 0] 0 1 one_pos fun z ↦ by
    have heq : z ⬝ᵥ ((1 - !![(-1 : ℝ), 0; 2, -1]) *ᵥ z) - 1 * (z ⬝ᵥ z) =
        (z 0 - z 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero]
      ring
    linarith [sq_nonneg (z 0 - z 1)]

private lemma nonconvexImplicitMonDEQ_hidden_eq (x : Fin 2 → ℝ) :
    nonconvexImplicitMonDEQ.hidden x =
      ![(1 / 2 : ℝ) * relu (x 0), (1 / 2 : ℝ) * relu (relu (x 0) + x 1)] := by
  symm; refine nonconvexImplicitMonDEQ.eq_hidden_of_fixedPoint ?_
  ext i; fin_cases i
  · simp only [nonconvexImplicitMonDEQ, mk_W, mk_U, mk_u, reluVec_apply, relu_def,
      Pi.add_apply, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Fin.zero_eta, ↓reduceIte, zero_ne_one]
    rcases le_total (x 0) 0 with hx0 | hx0
    · rw [max_eq_left hx0]
      have harg : -1 * (1 / 2 * 0) + 0 * (1 / 2 * max 0 (0 + x 1)) + (1 * x 0 + 0 * x 1) ≤ 0 := by
        linarith
      rw [max_eq_left harg]; ring
    · rw [max_eq_right hx0]
      have harg : 0 ≤ -1 * (1 / 2 * x 0) + 0 * (1 / 2 * max 0 (x 0 + x 1)) +
          (1 * x 0 + 0 * x 1) := by linarith
      rw [max_eq_right harg]; ring
  · simp only [nonconvexImplicitMonDEQ, mk_W, mk_U, mk_u, reluVec_apply, relu_def,
      Pi.add_apply, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Fin.mk_one, ↓reduceIte, one_ne_zero]
    rcases le_total (max 0 (x 0) + x 1) 0 with h1 | h1
    · rw [max_eq_left h1]
      have harg : 2 * (1 / 2 * max 0 (x 0)) + -1 * (1 / 2 * 0) + (0 * x 0 + 1 * x 1) ≤ 0 := by
        linarith
      rw [max_eq_left harg]; ring
    · rw [max_eq_right h1]
      have harg : 0 ≤ 2 * (1 / 2 * max 0 (x 0)) + -1 * (1 / 2 * (max 0 (x 0) + x 1)) +
          (0 * x 0 + 1 * x 1) := by linarith
      rw [max_eq_right harg]; ring

private lemma tendsto_inv_nat_add_one : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma hasFDerivAt_toEuclideanMap_of_linear
    (M : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (hev : toEuclideanMap nonconvexImplicitMonDEQ.hidden =ᶠ[𝓝 u]
      (VariationalAnalysis.euclideanCLMToMatrix 2 2).symm M) :
    DifferentiableAt ℝ (toEuclideanMap nonconvexImplicitMonDEQ.hidden) u ∧
      VariationalAnalysis.euclideanCLMToMatrix 2 2
        (fderiv ℝ (toEuclideanMap nonconvexImplicitMonDEQ.hidden) u) = M := by
  let L := (VariationalAnalysis.euclideanCLMToMatrix 2 2).symm M
  refine ⟨L.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [hev.fderiv_eq, ContinuousLinearMap.fderiv]
  exact (VariationalAnalysis.euclideanCLMToMatrix 2 2).apply_symm_apply M

/-- **Counterexample to `\eqref{eq4}` (Appendix A.1, line 400)**: `(1 / 4 : ℝ) • 1` belongs to
`clarkeJacobianMat nonconvexImplicitMonDEQ.hidden 0`, yet no `s ∈ reluVecSubgrad 0` satisfies
`J = Matrix.diagonal s * (nonconvexImplicitMonDEQ.W * J + nonconvexImplicitMonDEQ.U)`. -/
theorem clarkeJacobianMat_not_subset_implicit_eq :
    let J : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    J ∈ clarkeJacobianMat nonconvexImplicitMonDEQ.hidden 0 ∧
      ¬ ∃ s ∈ reluVecSubgrad (nonconvexImplicitMonDEQ.W *ᵥ nonconvexImplicitMonDEQ.hidden 0 +
          nonconvexImplicitMonDEQ.U *ᵥ 0 + nonconvexImplicitMonDEQ.u),
        J = Matrix.diagonal s * (nonconvexImplicitMonDEQ.W * J + nonconvexImplicitMonDEQ.U) := by
  intro J
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1 / 2]
  let J₃ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 0]
  have hJ₂ : J₂ ∈ bouligandJacobianMat nonconvexImplicitMonDEQ.hidden 0 := by
    rw [mem_bouligandJacobianMat_iff, VariationalAnalysis.mem_bouligandJacobian_iff]
    let u (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![-((k : ℝ) + 1)⁻¹, ((k : ℝ) + 1)⁻¹]
    have hux : Tendsto u atTop (𝓝 (WithLp.toLp 2 0)) := by
      have hof : Tendsto (fun k : ℕ ↦ (u k).ofLp) atTop (𝓝 (0 : Fin 2 → ℝ)) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · simpa [u] using tendsto_inv_nat_add_one.neg
        · simpa [u] using tendsto_inv_nat_add_one
      convert (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hof; rfl
    have hev (k : ℕ) : toEuclideanMap nonconvexImplicitMonDEQ.hidden =ᶠ[𝓝 (u k)]
        (VariationalAnalysis.euclideanCLMToMatrix 2 2).symm J₂ := by
      have hkpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 < 0 ∧ 0 < z.ofLp 1} :=
        (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
          (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
      have hmem_u : u k ∈ {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 < 0 ∧ 0 < z.ofLp 1} := by
        simp [u, hkpos]
      refine Filter.mem_of_superset (hopen.mem_nhds hmem_u) fun z ⟨hz0, hz1⟩ ↦ ?_
      apply WithLp.ofLp_injective 2
      rw [toEuclideanMap_apply, WithLp.ofLp_toLp, nonconvexImplicitMonDEQ_hidden_eq,
        VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply]
      ext i; fin_cases i
      · simp [J₂, relu_def, max_eq_left hz0.le, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [J₂, relu_def, max_eq_left hz0.le, max_eq_right hz1.le, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    refine ⟨u, hux, fun k ↦ (hasFDerivAt_toEuclideanMap_of_linear J₂ (u k) (hev k)).1, ?_⟩
    exact tendsto_const_nhds.congr fun k ↦ by
      have heq := (hasFDerivAt_toEuclideanMap_of_linear J₂ (u k) (hev k)).2
      exact (LinearEquiv.symm_apply_eq _).mpr heq.symm
  have hJ₃ : J₃ ∈ bouligandJacobianMat nonconvexImplicitMonDEQ.hidden 0 := by
    rw [mem_bouligandJacobianMat_iff, VariationalAnalysis.mem_bouligandJacobian_iff]
    let u (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![((k : ℝ) + 1)⁻¹, -2 * ((k : ℝ) + 1)⁻¹]
    have hux : Tendsto u atTop (𝓝 (WithLp.toLp 2 0)) := by
      have hof : Tendsto (fun k : ℕ ↦ (u k).ofLp) atTop (𝓝 (0 : Fin 2 → ℝ)) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · simpa [u] using tendsto_inv_nat_add_one
        · simpa [u] using tendsto_inv_nat_add_one.const_mul (-2)
      convert (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hof; rfl
    have hev (k : ℕ) : toEuclideanMap nonconvexImplicitMonDEQ.hidden =ᶠ[𝓝 (u k)]
        (VariationalAnalysis.euclideanCLMToMatrix 2 2).symm J₃ := by
      have hkpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z.ofLp 0 ∧ z.ofLp 0 + z.ofLp 1 < 0} :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
            continuous_const)
      have hmem_u :
          u k ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 < z.ofLp 0 ∧ z.ofLp 0 + z.ofLp 1 < 0} := by
        simp only [mem_ofPred_eq, u, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        exact ⟨hkpos, by linarith⟩
      refine Filter.mem_of_superset (hopen.mem_nhds hmem_u) fun z ⟨hz0, hz01⟩ ↦ ?_
      apply WithLp.ofLp_injective 2
      rw [toEuclideanMap_apply, WithLp.ofLp_toLp, nonconvexImplicitMonDEQ_hidden_eq,
        VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply]
      ext i; fin_cases i
      · simp [J₃, relu_def, max_eq_right hz0.le, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [J₃, relu_def, max_eq_right hz0.le, max_eq_left hz01.le, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    refine ⟨u, hux, fun k ↦ (hasFDerivAt_toEuclideanMap_of_linear J₃ (u k) (hev k)).1, ?_⟩
    exact tendsto_const_nhds.congr fun k ↦ by
      have heq := (hasFDerivAt_toEuclideanMap_of_linear J₃ (u k) (hev k)).2
      exact (LinearEquiv.symm_apply_eq _).mpr heq.symm
  have hmid : J = (1 / 2 : ℝ) • J₂ + (1 / 2 : ℝ) • J₃ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, J₂, J₃] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [hmid]
    exact convex_clarkeJacobianMat nonconvexImplicitMonDEQ.hidden 0
      (bouligandJacobianMat_subset_clarkeJacobianMat _ _ hJ₂)
      (bouligandJacobianMat_subset_clarkeJacobianMat _ _ hJ₃)
      (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨s, _, heq⟩
    have h10 := congrFun (congrFun heq 1) 0
    have h11 := congrFun (congrFun heq 1) 1
    simp only [J, nonconvexImplicitMonDEQ, mk_W, mk_U, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul,
      ite_mul, zero_mul, add_zero] at h10 h11
    norm_num at h10 h11
    linarith

/-! ### 4. Appendix A.2 `LipMON-c` norm bounds on `y` and `r` (lines 421–428) -/

/-- A `MonDEQ 1 1 1` with `W = !![1 / 2]`, `U = 1`, `u = 0`, `C = 1`, `c = 0`, and `m = 1 / 2`. -/
noncomputable def smallMonotonicityMonDEQ : MonDEQ 1 1 1 :=
  MonDEQ.mk !![1 / 2] 1 0 1 0 (1 / 2) (by norm_num) fun z ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue, ↓reduceIte]
    nlinarith [sq_nonneg (z 0)]

/-- **Counterexample to Appendix A.2 norm bounds for `0 < m < 1` (line 421)**: on
`smallMonotonicityMonDEQ` (`m = 1 / 2`), with `s = ![1]`, `v = ![1]`, `r = ![2]`, `y = ![2]`, we
have `r - Wᵀ *ᵥ y = Cᵀ *ᵥ v` and `y = diag(s) *ᵥ r`, yet `lpNorm 2 y = 2 > 1` and
`lpNorm 2 r = 2 > 1`, whereas `matrixLpOpNorm 2 C * lpNorm 2 v = 1`. -/
theorem lipMonC_norm_bound_counterexample_small_m :
    let s : Fin 1 → ℝ := ![1]
    let v : Fin 1 → ℝ := ![1]
    let r : Fin 1 → ℝ := ![2]
    let y : Fin 1 → ℝ := ![2]
    (∀ i, s i ∈ Set.Icc 0 1) ∧
      r - smallMonotonicityMonDEQ.Wᵀ *ᵥ y = smallMonotonicityMonDEQ.Cᵀ *ᵥ v ∧
      y = Matrix.diagonal s *ᵥ r ∧
      matrixLpOpNorm 2 smallMonotonicityMonDEQ.C * lpNorm 2 v < lpNorm 2 y ∧
      matrixLpOpNorm 2 smallMonotonicityMonDEQ.C * lpNorm 2 v < lpNorm 2 r := by
  intro s v r y
  have hCv : matrixLpOpNorm 2 smallMonotonicityMonDEQ.C * lpNorm 2 v ≤ 1 := by
    have hC : matrixLpOpNorm 2 smallMonotonicityMonDEQ.C ≤ 1 :=
      csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨x, hx, heq⟩ ↦ by
        rw [← heq]; dsimp only
        rw [show smallMonotonicityMonDEQ.C *ᵥ x = x from Matrix.one_mulVec x]; exact hx
    have hv : lpNorm 2 v = 1 := by simp [v, lpNorm_two]
    rw [hv, mul_one]; exact hC
  have hy2 : lpNorm 2 y = 2 := by
    rw [lpNorm_two, Fin.sum_univ_one]
    simp only [y, Matrix.cons_val_zero, Fin.isValue]
    rw [show (2 : ℝ) ^ 2 = 2 ^ 2 from rfl, Real.sqrt_sq (by norm_num)]
  have hr2 : lpNorm 2 r = 2 := by
    rw [lpNorm_two, Fin.sum_univ_one]
    simp only [r, Matrix.cons_val_zero, Fin.isValue]
    rw [show (2 : ℝ) ^ 2 = 2 ^ 2 from rfl, Real.sqrt_sq (by norm_num)]
  refine ⟨fun i ↦ by fin_cases i; simp [s], ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i
    simp [smallMonotonicityMonDEQ, r, y, v, Matrix.mulVec, dotProduct]; norm_num
  · ext i; fin_cases i
    simp [s, r, y, Matrix.mulVec, dotProduct]
  · linarith
  · linarith

/-- A `MonDEQ 2 2 2` with `m = 1` and skew-symmetric off-diagonal `W = !![0, 10; -10, 0]`. -/
noncomputable def skewMonotonicityMonDEQ : MonDEQ 2 2 2 :=
  MonDEQ.mk !![0, 10; -10, 0] 1 0 1 0 1 one_pos fun z ↦ by
    have heq : z ⬝ᵥ ((1 - !![(0 : ℝ), 10; -10, 0]) *ᵥ z) = 1 * (z ⬝ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero]
      ring
    exact heq.ge

/-- **Counterexample to Appendix A.2 norm bound on `r` even when `m = 1` (line 421)**: on
`skewMonotonicityMonDEQ`, with `s = ![1, 0]`, `v = ![1, 0]`, `r = ![1, 10]`, `y = ![1, 0]`, we have
`r - Wᵀ *ᵥ y = Cᵀ *ᵥ v` and `y = diag(s) *ᵥ r`, yet `lpNorm 2 r = √101 > 10 > 1 =
matrixLpOpNorm 2 C * lpNorm 2 v`. -/
theorem lipMonC_norm_bound_counterexample_skew_W :
    let s : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![1, 0]
    let r : Fin 2 → ℝ := ![1, 10]
    let y : Fin 2 → ℝ := ![1, 0]
    (∀ i, s i ∈ Set.Icc 0 1) ∧
      r - skewMonotonicityMonDEQ.Wᵀ *ᵥ y = skewMonotonicityMonDEQ.Cᵀ *ᵥ v ∧
      y = Matrix.diagonal s *ᵥ r ∧
      matrixLpOpNorm 2 skewMonotonicityMonDEQ.C * lpNorm 2 v < lpNorm 2 r := by
  intro s v r y
  have hCv : matrixLpOpNorm 2 skewMonotonicityMonDEQ.C * lpNorm 2 v ≤ 1 := by
    have hC : matrixLpOpNorm 2 skewMonotonicityMonDEQ.C ≤ 1 :=
      csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨x, hx, heq⟩ ↦ by
        rw [← heq]; dsimp only
        rw [show skewMonotonicityMonDEQ.C *ᵥ x = x from Matrix.one_mulVec x]; exact hx
    have hv : lpNorm 2 v = 1 := by
      rw [lpNorm_two, Fin.sum_univ_two]; norm_num [v]
    rw [hv, mul_one]; exact hC
  have hr_gt : 10 < lpNorm 2 r := by
    rw [lpNorm_two, Fin.sum_univ_two, Real.lt_sqrt (by norm_num)]
    norm_num [r]
  refine ⟨fun i ↦ by fin_cases i <;> simp [s], ?_, ?_, by linarith⟩
  · ext i; fin_cases i <;>
      simp [skewMonotonicityMonDEQ, r, y, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;>
      simp [s, r, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Papers.arxiv_2106_01453.MonDEQ.Errata
