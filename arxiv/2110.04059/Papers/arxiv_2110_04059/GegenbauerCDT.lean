module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Ángeles García-Ferrero, David
   Gómez-Ullate, Robert Milson, and James Munday, "Exceptional Gegenbauer polynomials via
   isospectral deformation", arXiv:2110.04059 (v1), https://arxiv.org/abs/2110.04059.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_04059.ConfluentDarboux
public import Papers.arxiv_2110_04059.ExceptionalGegenbauer

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Confluent Darboux Transformations of Exceptional Gegenbauer Operators

Formalizes the confluent Darboux transformation framework for exceptional Gegenbauer operators
from Section 4.3 (`\label{subsec:CDTGeg}`, lines 1482–1702) of
`arxiv-xgegen.tex` (`arXiv:2110.04059v1`), proving
Proposition 4.9 and Proposition 4.10 under
standard Lean axioms.

## Main declarations

* **Confluent Darboux definitions**: `gegenbauerCDTTauRat`,
  `gegenbauerCDTPiRat`, `gegenbauerCDTPhiGen`, and
  their `_def`/`_zero`/`_self` API lemmas.
* **Proposition 4.9**: `apply_hatTauRat_cdt_eq`,
  `exceptionalGegenbauerOp_cdtTau_apply_self`, `isConfluentDarbouxWith_exceptionalGegenbauerOp`,
  `isConfluentDarboux_exceptionalGegenbauerOp`, `evalAnalytic_factorOpA_gegenbauerCDTPhiGen`,
  `evalAnalytic_exceptionalGegenbauerOp_gegenbauerCDTPhiGen`.
* **Proposition 4.10**: `lagrange_wronskian_eq_mul_rho`,
  `factorOpA_apply_eq_hatTauRat_mul_rho`, `factorOpB_mul_factorOpA_apply_eq`,
  `exceptionalGegenbauerOp_apply_cdtPi`, `exceptionalGegenbauerOp_apply_cdtPi_of_eigenFamily`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Papers.arxiv_2110_04059 Topology

namespace Papers.arxiv_2110_04059

/-! ### Private Helpers -/

private lemma denom_one_sub_X_sq (x : ℝ) : (1 - RatFunc.X ^ 2 : RatFunc ℝ).denom.eval x ≠ 0 :=
  denom_sub_eval_ne_zero (by simp) (denom_pow_eval_ne_zero (by simp) 2)

private lemma one_sub_X_sq_ne_zero : (1 - RatFunc.X ^ 2 : RatFunc ℝ) ≠ 0 := fun h ↦ by
  have hv := congrArg (fun f ↦ evalReal f 0) h
  rw [evalReal_sub (by simp) (denom_pow_eval_ne_zero (by simp) 2), evalReal_one,
    evalReal_pow (by simp), evalReal_X, evalReal_zero] at hv
  norm_num at hv

private lemma deriv_one_sub_X_sq :
    RatFunc.deriv (1 - RatFunc.X ^ 2 : RatFunc ℝ) = -(2 : RatFunc ℝ) * RatFunc.X := by
  rw [RatFunc.deriv_sub, RatFunc.deriv_one, RatFunc.deriv_pow, RatFunc.deriv_X]
  simp only [Nat.cast_ofNat, mul_one]; ring

private lemma secondOrderOp_sub_C (p q r c : RatFunc ℝ) :
    secondOrderOp p q r - DiffOp.C c = secondOrderOp p q (r - c) := by
  rw [secondOrderOp_def, secondOrderOp_def, DiffOp.C_sub, add_sub_assoc]

private lemma factorOpA_eq_linear (τ π : RatFunc ℝ) :
    factorOpA τ π = DiffOp.C (π / τ) * DiffOp.D + DiffOp.C (-RatFunc.deriv π / τ) := by
  rw [factorOpA_def, sub_eq_add_neg, ← DiffOp.C_neg, neg_div]

private lemma factorOpB_eq_linear (α : ℝ) (π τ : RatFunc ℝ) :
    factorOpB α π τ =
      DiffOp.C ((1 - RatFunc.X ^ 2) * (τ / π)) * DiffOp.D +
        DiffOp.C (-(1 - RatFunc.X ^ 2) * (RatFunc.deriv τ / π) -
          RatFunc.C (2 * α + 1) * RatFunc.X * τ / π) := by
  rw [factorOpB_def, factorOpA_def, mul_sub, ← mul_assoc, ← DiffOp.C_mul, ← DiffOp.C_mul,
    sub_sub, sub_eq_add_neg, ← DiffOp.C_add, ← DiffOp.C_neg]
  congr 2; ring

private lemma linearOp_mul_linearOp (a₁ b₁ a₂ b₂ : RatFunc ℝ) :
    (DiffOp.C a₁ * DiffOp.D + DiffOp.C b₁) * (DiffOp.C a₂ * DiffOp.D + DiffOp.C b₂) =
      secondOrderOp (a₁ * a₂)
        (a₁ * RatFunc.deriv a₂ + a₁ * b₂ + b₁ * a₂)
        (a₁ * RatFunc.deriv b₂ + b₁ * b₂) := by
  have h1 := DiffOp.D_mul_C a₂
  have h2 := DiffOp.D_mul_C b₂
  rw [secondOrderOp_def, DiffOp.C_mul, DiffOp.C_add, DiffOp.C_add, DiffOp.C_mul, DiffOp.C_mul,
    DiffOp.C_mul, DiffOp.C_add, DiffOp.C_mul, DiffOp.C_mul, sq]
  calc
    (DiffOp.C a₁ * DiffOp.D + DiffOp.C b₁) * (DiffOp.C a₂ * DiffOp.D + DiffOp.C b₂)
        = DiffOp.C a₁ * (DiffOp.D * DiffOp.C a₂) * DiffOp.D +
            DiffOp.C a₁ * (DiffOp.D * DiffOp.C b₂) +
            DiffOp.C b₁ * DiffOp.C a₂ * DiffOp.D + DiffOp.C b₁ * DiffOp.C b₂ := by noncomm_ring
    _ = DiffOp.C a₁ * (DiffOp.C a₂ * DiffOp.D + DiffOp.C (RatFunc.deriv a₂)) * DiffOp.D +
          DiffOp.C a₁ * (DiffOp.C b₂ * DiffOp.D + DiffOp.C (RatFunc.deriv b₂)) +
          DiffOp.C b₁ * DiffOp.C a₂ * DiffOp.D + DiffOp.C b₁ * DiffOp.C b₂ := by rw [h1, h2]
    _ = _ := by noncomm_ring

private lemma evalAnalytic_linear (a b : RatFunc ℝ) (y : ℝ → ℝ) (z : ℝ) :
    (DiffOp.C a * DiffOp.D + DiffOp.C b).evalAnalytic y z =
      evalReal a z * _root_.deriv y z + evalReal b z * y z := by
  have hdeg : (DiffOp.C a * DiffOp.D + DiffOp.C b).natDegree ≤ 1 := by
    refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
    rw [TauCeti.OreExtension.coeff_add, DiffOp.coeff_C_mul, DiffOp.coeff_D, DiffOp.coeff_C]
    simp [show i ≠ 1 by omega, show i ≠ 0 by omega]
  rw [DiffOp.evalAnalytic_eq_sum_range _ y z hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp [TauCeti.OreExtension.coeff_add, DiffOp.coeff_C_mul, DiffOp.coeff_D, DiffOp.coeff_C,
    add_comm]

private lemma evalAnalytic_linear_mul_linear {a₁ b₁ a₂ b₂ : RatFunc ℝ} {y : ℝ → ℝ} {z : ℝ}
    (ha₁ : a₁.denom.eval z ≠ 0) (hb₁ : b₁.denom.eval z ≠ 0)
    (ha₂ : a₂.denom.eval z ≠ 0) (hb₂ : b₂.denom.eval z ≠ 0)
    (hy₁ : DifferentiableAt ℝ y z) (hy₂ : DifferentiableAt ℝ (_root_.deriv y) z) :
    ((DiffOp.C a₁ * DiffOp.D + DiffOp.C b₁) *
        (DiffOp.C a₂ * DiffOp.D + DiffOp.C b₂)).evalAnalytic y z =
      (DiffOp.C a₁ * DiffOp.D + DiffOp.C b₁).evalAnalytic
        ((DiffOp.C a₂ * DiffOp.D + DiffOp.C b₂).evalAnalytic y) z := by
  have hda₂ := denom_deriv_eval_ne_zero ha₂
  have hdb₂ := denom_deriv_eval_ne_zero hb₂
  have hL₂_fun : (DiffOp.C a₂ * DiffOp.D + DiffOp.C b₂).evalAnalytic y =
      fun x ↦ evalReal a₂ x * _root_.deriv y x + evalReal b₂ x * y x :=
    funext fun x ↦ evalAnalytic_linear a₂ b₂ y x
  have hL₂_deriv : HasDerivAt ((DiffOp.C a₂ * DiffOp.D + DiffOp.C b₂).evalAnalytic y)
      (evalReal (RatFunc.deriv a₂) z * _root_.deriv y z +
          evalReal a₂ z * _root_.deriv (_root_.deriv y) z +
        (evalReal (RatFunc.deriv b₂) z * y z + evalReal b₂ z * _root_.deriv y z)) z := by
    rw [hL₂_fun]
    exact ((hasDerivAt_evalReal ha₂).fun_mul hy₂.hasDerivAt).fun_add
      ((hasDerivAt_evalReal hb₂).fun_mul hy₁.hasDerivAt)
  rw [linearOp_mul_linearOp, DiffOp.evalAnalytic_secondOrderOp, evalAnalytic_linear,
    evalAnalytic_linear, hL₂_deriv.deriv, evalReal_mul ha₁ ha₂,
    evalReal_add (denom_add_eval_ne_zero (denom_mul_eval_ne_zero ha₁ hda₂)
      (denom_mul_eval_ne_zero ha₁ hb₂)) (denom_mul_eval_ne_zero hb₁ ha₂),
    evalReal_add (denom_mul_eval_ne_zero ha₁ hda₂) (denom_mul_eval_ne_zero ha₁ hb₂),
    evalReal_mul ha₁ hda₂, evalReal_mul ha₁ hb₂, evalReal_mul hb₁ ha₂,
    evalReal_add (denom_mul_eval_ne_zero ha₁ hdb₂) (denom_mul_eval_ne_zero hb₁ hb₂),
    evalReal_mul ha₁ hdb₂, evalReal_mul hb₁ hb₂]
  ring

private lemma apply_ratFuncC_mul (L : DiffOp ℝ) (c : ℝ) (f : RatFunc ℝ) :
    L.apply (RatFunc.C c * f) = RatFunc.C c * L.apply f := by
  rw [← DiffOp.apply_C (RatFunc.C c) f, ← DiffOp.apply_mul, ← DiffOp.C_ratFuncC_comm c L,
    DiffOp.apply_mul, DiffOp.apply_C]

private lemma hatTau_eq_fun (α : ℝ) (τ : ℝ[X]) :
    hatTau α (fun u ↦ τ.eval u) = fun s ↦ (1 - s ^ 2) ^ (-α - 1 / 2) * τ.eval s :=
  funext fun s ↦ hatTau_def α (fun u ↦ τ.eval u) s

private lemma gegenbauerWeight_eq_fun (α : ℝ) (π : ℝ[X]) :
    gegenbauerWeight α π = fun s ↦ (1 - s ^ 2) ^ (α - 1 / 2) / (π.eval s) ^ 2 :=
  funext fun s ↦ gegenbauerWeight_def α π s

private lemma hasDerivAt_intervalIntegral_on_Ioo {a b z₀ : ℝ} {h : ℝ → ℝ}
    (hz₀ : z₀ ∈ Set.Ioo a b) (hh : ContinuousOn h (Set.Ioo a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ ∫ u in z₀..t, h u) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable (hh.mono (Set.ordConnected_Ioo.uIcc_subset hz₀ hx)))
    (hh.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hh.continuousAt (isOpen_Ioo.mem_nhds hx))

private lemma hasDerivAt_one_sub_sq_rpow (p : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ p) (-2 * p * z * (1 - z ^ 2) ^ (p - 1)) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (by simpa using hasDerivAt_pow 2 z)
  convert hbase.rpow_const (p := p) (Or.inl hpos.ne') using 1; ring

private lemma factorOpB_mul_one_add_C_mul (α : ℝ) (P T ρ : RatFunc ℝ) (t : ℝ) :
    factorOpB α P (T * (1 + RatFunc.C t * ρ)) =
      DiffOp.C (1 + RatFunc.C t * ρ) * factorOpB α P T -
        DiffOp.C (RatFunc.C t * (1 - RatFunc.X ^ 2) * T * RatFunc.deriv ρ / P) := by
  set g : RatFunc ℝ := 1 + RatFunc.C t * ρ
  have hdg : RatFunc.deriv g = RatFunc.C t * RatFunc.deriv ρ := by
    dsimp only [g]
    rw [RatFunc.deriv_add, RatFunc.deriv_one, RatFunc.deriv_mul, RatFunc.deriv_C]; ring
  have hA : factorOpA P (T * g) =
      DiffOp.C g * factorOpA P T - DiffOp.C (T * RatFunc.deriv g / P) := by
    rw [factorOpA_def, factorOpA_def, mul_sub, ← mul_assoc, ← DiffOp.C_mul, ← DiffOp.C_mul,
      RatFunc.deriv_mul, sub_sub, ← DiffOp.C_add]
    congr 2 <;> (congr 1; ring)
  rw [factorOpB_def, factorOpB_def, hA, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc,
    ← DiffOp.C_mul, ← DiffOp.C_mul, ← DiffOp.C_mul, hdg, sub_right_comm,
    show (1 - RatFunc.X ^ 2) * g = g * (1 - RatFunc.X ^ 2) by ring,
    DiffOp.C_mul g (1 - RatFunc.X ^ 2), mul_assoc,
    show RatFunc.C (2 * α + 1) * RatFunc.X * T * g / P =
      g * (RatFunc.C (2 * α + 1) * RatFunc.X * T / P) by ring,
    show (1 - RatFunc.X ^ 2) * (T * (RatFunc.C t * RatFunc.deriv ρ) / P) =
      RatFunc.C t * (1 - RatFunc.X ^ 2) * T * RatFunc.deriv ρ / P by ring]

/-! ### Confluent Darboux Definitions -/

/-- Rational confluent Darboux deformation `τ_m(z, t) = τ(z) (1 + t ρ_{mm}(z))`. -/
def gegenbauerCDTTauRat (τ : ℝ[X]) (ρ_mm : RatFunc ℝ) (t : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) τ * (1 + RatFunc.C t * ρ_mm)

/-- Definitional expansion of `gegenbauerCDTTauRat`. -/
theorem gegenbauerCDTTauRat_def (τ : ℝ[X]) (ρ_mm : RatFunc ℝ) (t : ℝ) :
    gegenbauerCDTTauRat τ ρ_mm t =
      algebraMap ℝ[X] (RatFunc ℝ) τ * (1 + RatFunc.C t * ρ_mm) := by rfl

/-- At `t = 0`, `gegenbauerCDTTauRat` reduces to `τ`. -/
@[simp, grind =]
theorem gegenbauerCDTTauRat_zero (τ : ℝ[X]) (ρ_mm : RatFunc ℝ) :
    gegenbauerCDTTauRat τ ρ_mm 0 = algebraMap ℝ[X] (RatFunc ℝ) τ := by
  simp [gegenbauerCDTTauRat_def]

/-- Rational confluent Darboux transformed eigenfunction
`π_{m;i}(z, t) = (1 + t ρ_{mm}(z)) π_i(z) - t ρ_{im}(z) π_m(z)`. -/
def gegenbauerCDTPiRat (π_i π_m : ℝ[X]) (ρ_mm ρ_im : RatFunc ℝ) (t : ℝ) : RatFunc ℝ :=
  (1 + RatFunc.C t * ρ_mm) * algebraMap ℝ[X] (RatFunc ℝ) π_i -
    RatFunc.C t * ρ_im * algebraMap ℝ[X] (RatFunc ℝ) π_m

/-- Definitional expansion of `gegenbauerCDTPiRat`. -/
theorem gegenbauerCDTPiRat_def (π_i π_m : ℝ[X]) (ρ_mm ρ_im : RatFunc ℝ) (t : ℝ) :
    gegenbauerCDTPiRat π_i π_m ρ_mm ρ_im t =
      (1 + RatFunc.C t * ρ_mm) * algebraMap ℝ[X] (RatFunc ℝ) π_i -
        RatFunc.C t * ρ_im * algebraMap ℝ[X] (RatFunc ℝ) π_m := by rfl

/-- When `i = m`, the confluent Darboux transform leaves `π_m` invariant. -/
@[simp, grind =]
theorem gegenbauerCDTPiRat_self (π_m : ℝ[X]) (ρ_mm : RatFunc ℝ) (t : ℝ) :
    gegenbauerCDTPiRat π_m π_m ρ_mm ρ_mm t = algebraMap ℝ[X] (RatFunc ℝ) π_m := by
  rw [gegenbauerCDTPiRat_def]; ring

/-- At `t = 0`, `gegenbauerCDTPiRat` reduces to `π_i`. -/
@[simp, grind =]
theorem gegenbauerCDTPiRat_zero (π_i π_m : ℝ[X]) (ρ_mm ρ_im : RatFunc ℝ) :
    gegenbauerCDTPiRat π_i π_m ρ_mm ρ_im 0 = algebraMap ℝ[X] (RatFunc ℝ) π_i := by
  simp [gegenbauerCDTPiRat_def]

/-- Analytic generalized eigenfunction
`π_m^{(1)}(z; t) = π_m(z) ∫_{z₁}^z (1 + t ρ_{mm}(s)) τ̂(s)^2 W_{π_m}^{(α + 1)}(s) ds`. -/
def gegenbauerCDTPhiGen (α : ℝ) (τ π_m : ℝ[X]) (ρ_mm : ℝ → ℝ) (t z₁ z : ℝ) : ℝ :=
  π_m.eval z *
    ∫ s in z₁..z,
      (1 + t * ρ_mm s) * (hatTau α (fun u ↦ τ.eval u) s) ^ 2 *
        gegenbauerWeight (α + 1) π_m s

/-- Definitional expansion of `gegenbauerCDTPhiGen`. -/
theorem gegenbauerCDTPhiGen_def (α : ℝ) (τ π_m : ℝ[X]) (ρ_mm : ℝ → ℝ) (t z₁ z : ℝ) :
    gegenbauerCDTPhiGen α τ π_m ρ_mm t z₁ z =
      π_m.eval z *
        ∫ s in z₁..z,
          (1 + t * ρ_mm s) * (hatTau α (fun u ↦ τ.eval u) s) ^ 2 *
            gegenbauerWeight (α + 1) π_m s := by rfl

/-- At the basepoint `z = z₁`, `gegenbauerCDTPhiGen` vanishes. -/
@[simp, grind =]
theorem gegenbauerCDTPhiGen_self (α : ℝ) (τ π_m : ℝ[X]) (ρ_mm : ℝ → ℝ) (t z₁ : ℝ) :
    gegenbauerCDTPhiGen α τ π_m ρ_mm t z₁ z₁ = 0 := by
  simp [gegenbauerCDTPhiGen_def]

/-! ### Confluent Darboux Transformation Between Exceptional Gegenbauer Operators -/

/-- For a positive half-integer `α`, the deformed dual seed `τ̂_m` satisfies the intermediate
eigenvalue equation `T_{π_m}^{(α + 1)} τ̂_m = (λ_m + 2α + 1) τ̂_m` in `RatFunc ℝ`. -/
theorem apply_hatTauRat_cdt_eq {α : ℝ} (hα : IsPosHalfInt α)
    {τ π_m τ_m : ℝ[X]} {ρ_mm : RatFunc ℝ} {lam_m t : ℝ}
    (hτ : τ ≠ 0) (hπm : π_m ≠ 0)
    (heig : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m)
    (hderiv : RatFunc.deriv ρ_mm =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_m * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hτm_eq : algebraMap ℝ[X] (RatFunc ℝ) τ_m = gegenbauerCDTTauRat τ ρ_mm t) :
    (exceptionalGegenbauerOp (α + 1) π_m).apply (hatTauRat α τ_m) =
      RatFunc.C (lam_m + 2 * α + 1) * hatTauRat α τ_m := by
  set p : RatFunc ℝ := 1 - RatFunc.X ^ 2
  set T : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) τ
  set P : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) π_m
  set f : RatFunc ℝ := hatTauRat α τ
  set g : RatFunc ℝ := 1 + RatFunc.C t * ρ_mm
  set k : ℕ := ⌊α - 1 / 2⌋₊
  have hp : p ≠ 0 := one_sub_X_sq_ne_zero
  have hT : T ≠ 0 := RatFunc.algebraMap_ne_zero hτ
  have hP : P ≠ 0 := RatFunc.algebraMap_ne_zero hπm
  have hhat_eq : hatTauRat α τ_m = f * g := by
    dsimp only [f, g]
    rw [hatTauRat_def, hatTauRat_def, hτm_eq, gegenbauerCDTTauRat_def, ← mul_assoc]
  have hf_eig : (exceptionalGegenbauerOp (α + 1) π_m).apply f =
      RatFunc.C (lam_m + 2 * α + 1) * f := by
    have hdual := pi_mul_apply_hatTauRat_eq hα hτ hπm
    rw [heig] at hdual
    have hC : RatFunc.C (lam_m + 2 * α + 1) = RatFunc.C lam_m + RatFunc.C (2 * α + 1) := by
      rw [show lam_m + 2 * α + 1 = lam_m + (2 * α + 1) by ring, map_add]
    exact mul_left_cancel₀ hP (by rw [hdual, hC]; ring)
  have hpow_deriv : p * RatFunc.deriv (p⁻¹ ^ (k + 1)) =
      RatFunc.C (2 * α + 1) * RatFunc.X * p⁻¹ ^ (k + 1) := by
    have hk : ((k + 1 : ℕ) : RatFunc ℝ) * 2 = RatFunc.C (2 * α + 1) := by
      have hreal : ((k + 1 : ℕ) : ℝ) * 2 = 2 * α + 1 := by
        dsimp only [k]; push_cast; rw [hα.cast_floor_sub_half]; ring
      rw [← hreal, map_mul, map_natCast, map_ofNat]
    have hd : RatFunc.deriv (p⁻¹ ^ (k + 1)) =
        ((k + 1 : ℕ) : RatFunc ℝ) * p⁻¹ ^ k * (2 * RatFunc.X / p ^ 2) := by
      rw [RatFunc.deriv_pow, Nat.add_sub_cancel, RatFunc.deriv_inv, deriv_one_sub_X_sq]; ring
    rw [hd, pow_succ p⁻¹ k, ← hk]; field_simp [hp]
  have hT_f : T * (p * RatFunc.deriv f) =
      T * (RatFunc.C (2 * α + 1) * RatFunc.X * f) + p * f * RatFunc.deriv T := by
    have hf_def : f = p⁻¹ ^ (k + 1) * T := hatTauRat_def α τ
    have hf_deriv : p * RatFunc.deriv f =
        RatFunc.C (2 * α + 1) * RatFunc.X * f + p * p⁻¹ ^ (k + 1) * RatFunc.deriv T := by
      rw [hf_def, RatFunc.deriv_mul]; linear_combination T * hpow_deriv
    rw [hf_deriv, hf_def]; ring
  have hpf_dg : p * f * RatFunc.deriv g = RatFunc.C t * (P ^ 2 / T) := by
    have hdg : RatFunc.deriv g = RatFunc.C t * (P * P * p ^ k / T ^ 2) := by
      dsimp only [g]
      rw [RatFunc.deriv_add, RatFunc.deriv_one, RatFunc.deriv_mul, RatFunc.deriv_C, hderiv,
        gegenbauerWeightPoly_def]
      simp only [zero_mul, zero_add, map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X]
      rfl
    rw [show f = p⁻¹ ^ (k + 1) * T from hatTauRat_def α τ, hdg, inv_pow, pow_succ]
    field_simp [hp, hT]
  have hpf_dg' : T * (p * f * RatFunc.deriv g) = RatFunc.C t * P ^ 2 := by
    rw [hpf_dg]; field_simp [hT]
  have hpf_d2g' :
      T ^ 2 * (-(2 : RatFunc ℝ) * RatFunc.X * f * RatFunc.deriv g +
          p * RatFunc.deriv f * RatFunc.deriv g + p * f * RatFunc.deriv (RatFunc.deriv g)) =
        RatFunc.C t * (2 * P * RatFunc.deriv P * T - P ^ 2 * RatFunc.deriv T) := by
    have hdiff := congrArg RatFunc.deriv hpf_dg
    rw [RatFunc.deriv_mul, RatFunc.deriv_mul, deriv_one_sub_X_sq, RatFunc.deriv_mul,
      RatFunc.deriv_C, RatFunc.deriv_div', RatFunc.deriv_pow] at hdiff
    simp only [zero_mul, zero_add, Nat.cast_ofNat] at hdiff
    rw [(by linear_combination hdiff :
      -(2 : RatFunc ℝ) * RatFunc.X * f * RatFunc.deriv g + p * RatFunc.deriv f * RatFunc.deriv g +
        p * f * RatFunc.deriv (RatFunc.deriv g) =
      RatFunc.C t * ((2 * P * RatFunc.deriv P * T - P ^ 2 * RatFunc.deriv T) / T ^ 2))]
    field_simp [hT]
  have hfg_cross :
      (2 * p * RatFunc.deriv f +
          (-(2 : RatFunc ℝ) * p * (RatFunc.deriv P / P) -
            RatFunc.C (2 * (α + 1) + 1) * RatFunc.X) * f) * RatFunc.deriv g +
        p * f * RatFunc.deriv (RatFunc.deriv g) = 0 := by
    rw [show RatFunc.C (2 * (α + 1) + 1) = RatFunc.C (2 * α + 1) + 2 by
      rw [show 2 * (α + 1) + 1 = (2 * α + 1) + 2 by ring, map_add, map_ofNat]]
    field_simp [hP]
    refine mul_left_cancel₀ (pow_ne_zero 2 hT) ?_; rw [mul_zero]
    linear_combination
      P * hpf_d2g' + (P * T * RatFunc.deriv g) * hT_f +
      (P * RatFunc.deriv T - 2 * RatFunc.deriv P * T) * hpf_dg'
  rw [hhat_eq]
  have hprod :
      (exceptionalGegenbauerOp (α + 1) π_m).apply (f * g) =
        (exceptionalGegenbauerOp (α + 1) π_m).apply f * g +
          ((2 * p * RatFunc.deriv f +
              (-(2 : RatFunc ℝ) * p * (RatFunc.deriv P / P) -
                RatFunc.C (2 * (α + 1) + 1) * RatFunc.X) * f) * RatFunc.deriv g +
            p * f * RatFunc.deriv (RatFunc.deriv g)) := by
    rw [exceptionalGegenbauerOp_def, DiffOp.apply_secondOrderOp, DiffOp.apply_secondOrderOp]
    simp only [← RatFunc.deriv_algebraMap]
    change p * RatFunc.deriv (RatFunc.deriv (f * g)) +
        (-(2 : RatFunc ℝ) * p * (RatFunc.deriv P / P) -
          RatFunc.C (2 * (α + 1) + 1) * RatFunc.X) * RatFunc.deriv (f * g) +
        (p * (RatFunc.deriv (RatFunc.deriv P) / P) +
          RatFunc.C (2 * (α + 1) - 1) * RatFunc.X * (RatFunc.deriv P / P)) * (f * g) = _
    rw [RatFunc.deriv_mul f g, RatFunc.deriv_add, RatFunc.deriv_mul, RatFunc.deriv_mul]; ring
  rw [hprod, hf_eig, hfg_cross, add_zero]; ring

/-- The seed polynomial `π_m` remains an eigenpolynomial of the deformed operator
`T_{τ_m}^{(α)}` with the same eigenvalue `λ_m`. -/
theorem exceptionalGegenbauerOp_cdtTau_apply_self {α : ℝ} (hα : IsPosHalfInt α)
    {τ π_m τ_m : ℝ[X]} {ρ_mm : RatFunc ℝ} {lam_m t : ℝ}
    (hτ : τ ≠ 0) (hπm : π_m ≠ 0) (hτm : τ_m ≠ 0)
    (heig : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m)
    (hderiv : RatFunc.deriv ρ_mm =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_m * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hτm_eq : algebraMap ℝ[X] (RatFunc ℝ) τ_m = gegenbauerCDTTauRat τ ρ_mm t) :
    (exceptionalGegenbauerOp α τ_m).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m :=
  (factorizations_of_hatTauRat_eigenfunction hα hτm hπm
    (apply_hatTauRat_cdt_eq hα hτ hπm heig hderiv hτm_eq)).1

/-- Witnessed confluent Darboux transformation relating `T_τ^{(α)}` and `T_{τ_m}^{(α)}` through
the shifted intermediate operator `T_{π_m}^{(α + 1)} - (2α + 1)` with intertwiners
`A_{τ, π_m}` and `B_{π_m, τ_m}^{(α)}` at repeated eigenvalue `λ_m`. -/
theorem isConfluentDarbouxWith_exceptionalGegenbauerOp {α : ℝ} (hα : IsPosHalfInt α)
    {τ π_m τ_m : ℝ[X]} {ρ_mm : RatFunc ℝ} {lam_m t : ℝ}
    (hτ : τ ≠ 0) (hπm : π_m ≠ 0) (hτm : τ_m ≠ 0)
    (heig : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m)
    (hderiv : RatFunc.deriv ρ_mm =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_m * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hτm_eq : algebraMap ℝ[X] (RatFunc ℝ) τ_m = gegenbauerCDTTauRat τ ρ_mm t) :
    DiffOp.IsConfluentDarbouxWith
      (exceptionalGegenbauerOp α τ)
      (exceptionalGegenbauerOp (α + 1) π_m - DiffOp.C (RatFunc.C (2 * α + 1)))
      (exceptionalGegenbauerOp α τ_m)
      (factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π_m))
      (factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π_m) (algebraMap ℝ[X] (RatFunc ℝ) τ_m))
      lam_m := by
  have hT := RatFunc.algebraMap_ne_zero hτ; have hP := RatFunc.algebraMap_ne_zero hπm
  have hTm := RatFunc.algebraMap_ne_zero hτm
  have hT₁_ord : (exceptionalGegenbauerOp (α + 1) π_m -
      DiffOp.C (RatFunc.C (2 * α + 1))).IsOrder 2 := by
    rw [exceptionalGegenbauerOp_def, secondOrderOp_sub_C, isOrder_secondOrderOp_iff]
    exact one_sub_X_sq_ne_zero
  have hC_split : DiffOp.C (RatFunc.C (lam_m + 2 * α + 1)) =
      DiffOp.C (RatFunc.C (2 * α + 1)) + DiffOp.C (RatFunc.C lam_m) := by
    rw [show lam_m + 2 * α + 1 = (2 * α + 1) + lam_m by ring, map_add, DiffOp.C_add]
  obtain ⟨_, hfac2a, hfac2b⟩ := factorizations_of_hatTauRat_eigenfunction hα hτm hπm
    (apply_hatTauRat_cdt_eq hα hτ hπm heig hderiv hτm_eq)
  rw [DiffOp.isConfluentDarbouxWith_iff]
  refine ⟨isOrder_two_exceptionalGegenbauerOp α τ, hT₁_ord,
    isOrder_two_exceptionalGegenbauerOp α τ_m,
    isOrder_one_factorOpA hT hP, isOrder_one_factorOpB α hP hTm,
    factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π_m) (algebraMap ℝ[X] (RatFunc ℝ) τ),
    factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ_m) (algebraMap ℝ[X] (RatFunc ℝ) π_m),
    isOrder_one_factorOpB α hP hT, isOrder_one_factorOpA hTm hP,
    by rw [factorOpB_mul_factorOpA_eq hτ hπm heig, sub_add_cancel],
    by rw [factorOpA_mul_factorOpB_eq hτ hπm heig, hC_split, sub_add_eq_sub_sub, sub_add_cancel],
    by rw [hfac2b, hC_split, sub_add_eq_sub_sub, sub_add_cancel],
    by rw [hfac2a, sub_add_cancel]⟩

/-- The exceptional Gegenbauer operators `T_τ^{(α)}` and `T_{τ_m}^{(α)}` are related by a
confluent Darboux transformation. -/
theorem isConfluentDarboux_exceptionalGegenbauerOp {α : ℝ} (hα : IsPosHalfInt α)
    {τ π_m τ_m : ℝ[X]} {ρ_mm : RatFunc ℝ} {lam_m t : ℝ}
    (hτ : τ ≠ 0) (hπm : π_m ≠ 0) (hτm : τ_m ≠ 0)
    (heig : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m)
    (hderiv : RatFunc.deriv ρ_mm =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_m * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hτm_eq : algebraMap ℝ[X] (RatFunc ℝ) τ_m = gegenbauerCDTTauRat τ ρ_mm t) :
    DiffOp.IsConfluentDarboux (exceptionalGegenbauerOp α τ) (exceptionalGegenbauerOp α τ_m) := by
  rw [DiffOp.isConfluentDarboux_iff]
  exact ⟨_, _, _, _,
    isConfluentDarbouxWith_exceptionalGegenbauerOp hα hτ hπm hτm heig hderiv hτm_eq⟩

/-! ### Analytic Generalized Eigenfunction Connection -/

private lemma continuousOn_gegenbauerCDTPhiGen_integrand {α a b t : ℝ} {τ π_m : ℝ[X]}
    {ρ_mm : ℝ → ℝ} (hsub : Set.Ioo a b ⊆ Set.Ioo (-1 : ℝ) 1)
    (hπm : ∀ x ∈ Set.Ioo a b, π_m.eval x ≠ 0) (hρ_cont : ContinuousOn ρ_mm (Set.Ioo a b)) :
    ContinuousOn (fun s ↦ (1 + t * ρ_mm s) * (hatTau α (fun u ↦ τ.eval u) s) ^ 2 *
      gegenbauerWeight (α + 1) π_m s) (Set.Ioo a b) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ 1 - s ^ 2) (Set.Ioo a b) :=
    continuousOn_const.sub (continuousOn_id.pow 2)
  have hpos : ∀ s ∈ Set.Ioo a b, 1 - s ^ 2 ≠ 0 := fun s hs ↦ by
    have hs' := hsub hs; nlinarith [hs'.1, hs'.2]
  have hhtau : ContinuousOn (hatTau α (fun u ↦ τ.eval u)) (Set.Ioo a b) := by
    rw [hatTau_eq_fun]
    exact (h1.rpow_const fun s hs ↦ Or.inl (hpos s hs)).mul τ.continuous.continuousOn
  have hwt : ContinuousOn (gegenbauerWeight (α + 1) π_m) (Set.Ioo a b) := by
    rw [gegenbauerWeight_eq_fun]
    exact (h1.rpow_const fun s hs ↦ Or.inl (hpos s hs)).div
      (π_m.continuous.continuousOn.pow 2) fun s hs ↦ pow_ne_zero 2 (hπm s hs)
  exact ((continuousOn_const.add (continuousOn_const.mul hρ_cont)).mul (hhtau.pow 2)).mul hwt

/-- Applying the first-order intertwiner `A_{τ, π_m}` analytically to `gegenbauerCDTPhiGen`
yields the deformed dual seed `τ̂(z) (1 + t ρ_{mm}(z))`. -/
theorem evalAnalytic_factorOpA_gegenbauerCDTPhiGen {α a b t z₁ z : ℝ} {τ π_m : ℝ[X]}
    {ρ_mm : ℝ → ℝ} (hsub : Set.Ioo a b ⊆ Set.Ioo (-1 : ℝ) 1)
    (hτ : ∀ x ∈ Set.Ioo a b, τ.eval x ≠ 0) (hπm : ∀ x ∈ Set.Ioo a b, π_m.eval x ≠ 0)
    (hρ_cont : ContinuousOn ρ_mm (Set.Ioo a b))
    (hz₁ : z₁ ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b) :
    (factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π_m)).evalAnalytic
        (gegenbauerCDTPhiGen α τ π_m ρ_mm t z₁) z =
      hatTau α (fun u ↦ τ.eval u) z * (1 + t * ρ_mm z) := by
  set F : ℝ → ℝ := fun s ↦ (1 + t * ρ_mm s) * (hatTau α (fun u ↦ τ.eval u) s) ^ 2 *
    gegenbauerWeight (α + 1) π_m s
  have hF_cont : ContinuousOn F (Set.Ioo a b) :=
    continuousOn_gegenbauerCDTPhiGen_integrand hsub hπm hρ_cont
  have hφ_deriv : HasDerivAt (gegenbauerCDTPhiGen α τ π_m ρ_mm t z₁)
      (π_m.derivative.eval z * (∫ s in z₁..z, F s) + π_m.eval z * F z) z :=
    (π_m.hasDerivAt z).fun_mul (hasDerivAt_intervalIntegral_on_Ioo hz₁ hF_cont hz)
  have hπ_eval : evalReal (algebraMap ℝ[X] (RatFunc ℝ) π_m) = fun x ↦ π_m.eval x :=
    funext (evalReal_algebraMap π_m)
  have hpos : 0 < 1 - z ^ 2 := by have hz' := hsub hz; nlinarith [hz'.1, hz'.2]
  have hτz := hτ z hz; have hπmz := hπm z hz
  have hpow : (1 - z ^ 2) ^ (-α - 1 / 2) * (1 - z ^ 2) ^ (-α - 1 / 2) *
      (1 - z ^ 2) ^ (α + 1 - 1 / 2) = (1 - z ^ 2) ^ (-α - 1 / 2) := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 1; ring
  rw [evalAnalytic_factorOpA_eq_wronskian _ (by simp) (by simp) (by simpa using hτz),
    evalReal_algebraMap, hπ_eval, (π_m.hasDerivAt z).deriv, hφ_deriv.deriv,
    gegenbauerCDTPhiGen_def]
  dsimp only [F]; rw [hatTau_def, gegenbauerWeight_def]
  have hcalc : (τ.eval z)⁻¹ *
      (π_m.eval z * (π_m.derivative.eval z * (∫ s in z₁..z, F s) +
          π_m.eval z * ((1 + t * ρ_mm z) * ((1 - z ^ 2) ^ (-α - 1 / 2) * τ.eval z) ^ 2 *
            ((1 - z ^ 2) ^ (α + 1 - 1 / 2) / (π_m.eval z) ^ 2))) -
        π_m.derivative.eval z * (π_m.eval z * ∫ s in z₁..z, F s)) =
      (τ.eval z)⁻¹ * ((π_m.eval z) ^ 2 / (π_m.eval z) ^ 2) * (1 + t * ρ_mm z) *
        ((1 - z ^ 2) ^ (-α - 1 / 2) * (1 - z ^ 2) ^ (-α - 1 / 2) *
          (1 - z ^ 2) ^ (α + 1 - 1 / 2)) * (τ.eval z) ^ 2 := by ring
  rw [hcalc, hpow]; field_simp [hτz, hπmz]

/-- On an open subinterval of `(-1, 1)` free of zeros of `τ` and `π_m`, `gegenbauerCDTPhiGen`
satisfies the first-order generalized eigenfunction equation
`(T_τ^{(α)} - λ_m) π_m^{(1)} = t π_m`. -/
theorem evalAnalytic_exceptionalGegenbauerOp_gegenbauerCDTPhiGen
    {α a b lam_m t z₁ z : ℝ} {τ π_m : ℝ[X]} {ρ_mm : ℝ → ℝ}
    (hsub : Set.Ioo a b ⊆ Set.Ioo (-1 : ℝ) 1)
    (hτ : ∀ x ∈ Set.Ioo a b, τ.eval x ≠ 0) (hπm : ∀ x ∈ Set.Ioo a b, π_m.eval x ≠ 0)
    (hρ_deriv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt ρ_mm ((π_m.eval x) ^ 2 * gegenbauerWeight α τ x) x)
    (heig : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m)
    (hz₁ : z₁ ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b) :
    (exceptionalGegenbauerOp α τ - DiffOp.C (RatFunc.C lam_m)).evalAnalytic
        (gegenbauerCDTPhiGen α τ π_m ρ_mm t z₁) z =
      t * π_m.eval z := by
  set T : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) τ
  set P : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) π_m
  set F : ℝ → ℝ := fun s ↦ (1 + t * ρ_mm s) * (hatTau α (fun u ↦ τ.eval u) s) ^ 2 *
    gegenbauerWeight (α + 1) π_m s
  set φ : ℝ → ℝ := gegenbauerCDTPhiGen α τ π_m ρ_mm t z₁
  have hτz := hτ z hz; have hπmz := hπm z hz
  have hτ_ne : τ ≠ 0 := fun h0 ↦ hτz (by simp [h0])
  have hπm_ne : π_m ≠ 0 := fun h0 ↦ hπmz (by simp [h0])
  have hρ_cont : ContinuousOn ρ_mm (Set.Ioo a b) :=
    fun x hx ↦ (hρ_deriv x hx).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn F (Set.Ioo a b) :=
    continuousOn_gegenbauerCDTPhiGen_integrand hsub hπm hρ_cont
  have hz' := hsub hz; have hpos : 0 < 1 - z ^ 2 := by nlinarith [hz'.1, hz'.2]
  have hhtau_diff : DifferentiableAt ℝ (hatTau α (fun u ↦ τ.eval u)) z := by
    rw [hatTau_eq_fun]
    exact ((hasDerivAt_one_sub_sq_rpow (-α - 1 / 2) hz').fun_mul (τ.hasDerivAt z)).differentiableAt
  have hwt_diff : DifferentiableAt ℝ (gegenbauerWeight (α + 1) π_m) z := by
    rw [gegenbauerWeight_eq_fun]
    exact (hasDerivAt_one_sub_sq_rpow (α + 1 - 1 / 2) hz').differentiableAt.div
      ((π_m.hasDerivAt z).differentiableAt.pow 2) (pow_ne_zero 2 hπmz)
  have hF_diff : DifferentiableAt ℝ F z :=
    ((((hρ_deriv z hz).const_mul t).const_add 1).differentiableAt.mul
      (hhtau_diff.pow 2)).mul hwt_diff
  have hφ_deriv_on : ∀ x ∈ Set.Ioo a b,
      HasDerivAt φ (π_m.derivative.eval x * (∫ s in z₁..x, F s) + π_m.eval x * F x) x :=
    fun x hx ↦ (π_m.hasDerivAt x).fun_mul (hasDerivAt_intervalIntegral_on_Ioo hz₁ hF_cont hx)
  have hdφ_ev : _root_.deriv φ =ᶠ[𝓝 z]
      fun x ↦ π_m.derivative.eval x * (∫ s in z₁..x, F s) + π_m.eval x * F x := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx; exact (hφ_deriv_on x hx).deriv
  have hdφ_diff : DifferentiableAt ℝ (_root_.deriv φ) z :=
    (((π_m.derivative.hasDerivAt z).differentiableAt.mul
      (hasDerivAt_intervalIntegral_on_Ioo hz₁ hF_cont hz).differentiableAt).add
      ((π_m.hasDerivAt z).differentiableAt.mul hF_diff)).congr_of_eventuallyEq hdφ_ev
  have hcomp : ((factorOpB α P T) * (factorOpA T P)).evalAnalytic φ z =
      (factorOpB α P T).evalAnalytic ((factorOpA T P).evalAnalytic φ) z := by
    have hP_den : P.denom.eval z ≠ 0 := by simp [P]
    have hT_den : T.denom.eval z ≠ 0 := by simp [T]
    have hPz : evalReal P z ≠ 0 := by simpa [P] using hπmz
    have hTz : evalReal T z ≠ 0 := by simpa [T] using hτz
    have hp := denom_one_sub_X_sq z
    rw [factorOpB_eq_linear, factorOpA_eq_linear]
    exact evalAnalytic_linear_mul_linear
      (denom_mul_eval_ne_zero hp (denom_div_eval_ne_zero hT_den hPz))
      (denom_sub_eval_ne_zero
        (denom_mul_eval_ne_zero (by rw [denom_neg]; exact hp)
          (denom_div_eval_ne_zero (denom_deriv_eval_ne_zero hT_den) hPz))
        (denom_div_eval_ne_zero
          (denom_mul_eval_ne_zero
            (denom_mul_eval_ne_zero (denom_C_eval_ne_zero _ z) (by simp)) hT_den) hPz))
      (denom_div_eval_ne_zero hP_den hTz)
      (denom_div_eval_ne_zero (by rw [denom_neg]; exact denom_deriv_eval_ne_zero hP_den) hTz)
      (hφ_deriv_on z hz).differentiableAt hdφ_diff
  have hA_ev : (factorOpA T P).evalAnalytic φ =ᶠ[𝓝 z]
      fun x ↦ hatTau α (fun u ↦ τ.eval u) x * (1 + t * ρ_mm x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    exact evalAnalytic_factorOpA_gegenbauerCDTPhiGen hsub hτ hπm hρ_cont hz₁ hx
  have hprod_deriv := hhtau_diff.hasDerivAt.fun_mul (((hρ_deriv z hz).const_mul t).const_add 1)
  have hpow : (1 - z ^ 2) ^ (-α - 1 / 2) * (1 - z ^ 2) ^ (-α - 1 / 2) *
      (1 - z ^ 2) ^ (α - 1 / 2) = (1 - z ^ 2) ^ (-α - 3 / 2) := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 1; ring
  have hpow_ne : (1 - z ^ 2) ^ (-α - 3 / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  rw [← factorOpB_mul_factorOpA_eq hτ_ne hπm_ne heig, hcomp, DiffOp.evalAnalytic_congr hA_ev,
    evalAnalytic_factorOpB_eq_wronskian α _ hz' (by simp [P]) (by simp [T])
      (by simpa [P] using hπmz),
    show evalReal T = fun u ↦ τ.eval u from funext (evalReal_algebraMap τ),
    show evalReal P = fun u ↦ π_m.eval u from funext (evalReal_algebraMap π_m),
    hprod_deriv.deriv, hatPi_def, hatTau_def, gegenbauerWeight_def]
  have hwr :
      ((1 - z ^ 2) ^ (-α - 1 / 2) * τ.eval z *
          (_root_.deriv (hatTau α (fun u ↦ τ.eval u)) z * (1 + t * ρ_mm z) +
            (1 - z ^ 2) ^ (-α - 1 / 2) * τ.eval z *
              (t * ((π_m.eval z) ^ 2 * ((1 - z ^ 2) ^ (α - 1 / 2) / (τ.eval z) ^ 2)))) -
        _root_.deriv (hatTau α (fun u ↦ τ.eval u)) z *
          ((1 - z ^ 2) ^ (-α - 1 / 2) * τ.eval z * (1 + t * ρ_mm z))) =
      t * (π_m.eval z) ^ 2 *
        ((1 - z ^ 2) ^ (-α - 1 / 2) * (1 - z ^ 2) ^ (-α - 1 / 2) * (1 - z ^ 2) ^ (α - 1 / 2)) *
        ((τ.eval z) ^ 2 / (τ.eval z) ^ 2) := by ring
  rw [hwr, hpow]; field_simp [hpow_ne, hτz, hπmz]

/-! ### Eigenpolynomial Action and Transformed Eigenfunctions -/

/-- Integrated Lagrange identity in `RatFunc ℝ`: for positive half-integer `α` and a rational
antiderivative `ρ_{mi}` vanishing at `-1`,
`P_α (π_m π_i' - π_m' π_i) / τ^2 = (λ_i - λ_m) ρ_{mi}`. -/
theorem lagrange_wronskian_eq_mul_rho {α : ℝ} (hα : IsPosHalfInt α)
    {τ π_m π_i : ℝ[X]} {ρ_mi : RatFunc ℝ} {lam_m lam_i : ℝ}
    (hτ_neg1 : τ.eval (-1) ≠ 0)
    (heig_m : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m)
    (heig_i : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_i) =
      RatFunc.C lam_i * algebraMap ℝ[X] (RatFunc ℝ) π_i)
    (hderiv_mi : RatFunc.deriv ρ_mi =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_i * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hρ_den : ρ_mi.denom.eval (-1) ≠ 0) (hρ_neg1 : evalReal ρ_mi (-1) = 0) :
    algebraMap ℝ[X] (RatFunc ℝ)
        (gegenbauerSLPoly α * (π_m * π_i.derivative - π_m.derivative * π_i)) /
      algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2) =
    RatFunc.C (lam_i - lam_m) * ρ_mi := by
  have hτ : τ ≠ 0 := fun h0 ↦ hτ_neg1 (by simp [h0])
  set W : ℝ[X] := gegenbauerSLPoly α * (π_m * π_i.derivative - π_m.derivative * π_i)
  set lhs : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) W / algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2)
  set rhs : RatFunc ℝ := RatFunc.C (lam_i - lam_m) * ρ_mi
  obtain ⟨c, hc⟩ := RatFunc.eq_C_of_deriv_eq_zero (show RatFunc.deriv (lhs - rhs) = 0 by
    rw [RatFunc.deriv_sub, deriv_gegenbauerSLPoly_wronskian_div_sq hα hτ heig_m heig_i,
      RatFunc.deriv_mul, RatFunc.deriv_C, hderiv_mi]; ring)
  have hW_den : (algebraMap ℝ[X] (RatFunc ℝ) W).denom.eval (-1) ≠ 0 := by
    rw [RatFunc.denom_algebraMap]; simp
  have hT_den : (algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2)).denom.eval (-1) ≠ 0 := by
    rw [RatFunc.denom_algebraMap]; simp
  have hT_ev : evalReal (algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2)) (-1) ≠ 0 := by
    rw [evalReal_algebraMap, Polynomial.eval_pow]; exact pow_ne_zero 2 hτ_neg1
  have hlhs_neg1 : evalReal lhs (-1) = 0 := by
    rw [evalReal_div hW_den hT_den hT_ev, evalReal_algebraMap]; simp [W, gegenbauerSLPoly_def]
  have hrhs_neg1 : evalReal rhs (-1) = 0 := by
    rw [evalReal_mul (denom_C_eval_ne_zero _ (-1)) hρ_den, evalReal_C, hρ_neg1, mul_zero]
  have hc0 : c = 0 := by
    have hv := congrArg (fun f ↦ evalReal f (-1)) hc
    rw [evalReal_sub (denom_div_eval_ne_zero hW_den hT_ev)
      (denom_mul_eval_ne_zero (denom_C_eval_ne_zero _ (-1)) hρ_den),
      hlhs_neg1, hrhs_neg1, evalReal_C, sub_zero] at hv
    exact hv.symm
  rw [hc0, map_zero] at hc
  exact sub_eq_zero.mp hc

/-- Algebraic action of the first-order intertwiner `A_{τ, π_m}` on `π_i`:
`A_{τ, π_m} π_i = (λ_i - λ_m) τ̂_rat ρ_{mi}`. -/
theorem factorOpA_apply_eq_hatTauRat_mul_rho {α : ℝ} (hα : IsPosHalfInt α)
    {τ π_m π_i : ℝ[X]} {ρ_mi : RatFunc ℝ} {lam_m lam_i : ℝ}
    (hτ_neg1 : τ.eval (-1) ≠ 0)
    (heig_m : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m)
    (heig_i : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_i) =
      RatFunc.C lam_i * algebraMap ℝ[X] (RatFunc ℝ) π_i)
    (hderiv_mi : RatFunc.deriv ρ_mi =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_i * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hρ_den : ρ_mi.denom.eval (-1) ≠ 0) (hρ_neg1 : evalReal ρ_mi (-1) = 0) :
    (factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π_m)).apply
        (algebraMap ℝ[X] (RatFunc ℝ) π_i) =
      RatFunc.C (lam_i - lam_m) * hatTauRat α τ * ρ_mi := by
  have hτ : τ ≠ 0 := fun h0 ↦ hτ_neg1 (by simp [h0])
  have hT := RatFunc.algebraMap_ne_zero hτ
  have hmul := congrArg (hatTauRat α τ * ·)
    (lagrange_wronskian_eq_mul_rho hα hτ_neg1 heig_m heig_i hderiv_mi hρ_den hρ_neg1)
  rw [factorOpA_apply, RatFunc.deriv_algebraMap, RatFunc.deriv_algebraMap]
  rw [hatTauRat_def, gegenbauerSLPoly_def] at hmul
  simp only [map_mul, map_sub, map_pow, map_one, RatFunc.algebraMap_X] at hmul
  rw [inv_pow] at hmul
  rw [show (algebraMap ℝ[X] (RatFunc ℝ) π_m * algebraMap ℝ[X] (RatFunc ℝ) π_i.derivative -
      algebraMap ℝ[X] (RatFunc ℝ) π_m.derivative * algebraMap ℝ[X] (RatFunc ℝ) π_i) /
      algebraMap ℝ[X] (RatFunc ℝ) τ = _ from (by field_simp [one_sub_X_sq_ne_zero, hT] :
      ((1 - RatFunc.X ^ 2) ^ (⌊α - 1 / 2⌋₊ + 1))⁻¹ * algebraMap ℝ[X] (RatFunc ℝ) τ *
        ((1 - RatFunc.X ^ 2) ^ (⌊α - 1 / 2⌋₊ + 1) *
          (algebraMap ℝ[X] (RatFunc ℝ) π_m * algebraMap ℝ[X] (RatFunc ℝ) π_i.derivative -
            algebraMap ℝ[X] (RatFunc ℝ) π_m.derivative * algebraMap ℝ[X] (RatFunc ℝ) π_i) /
          algebraMap ℝ[X] (RatFunc ℝ) τ ^ 2) = _).symm,
    hmul, hatTauRat_def, inv_pow, map_sub]
  ring

/-- Second-order intertwiner action `A₂ A₁ π_i = (λ_i - λ_m) π_{m;i}` in `RatFunc ℝ`. -/
theorem factorOpB_mul_factorOpA_apply_eq {α : ℝ} (hα : IsPosHalfInt α)
    {τ π_m π_i τ_m : ℝ[X]} {ρ_mm ρ_mi : RatFunc ℝ} {lam_m lam_i t : ℝ}
    (hτ_neg1 : τ.eval (-1) ≠ 0) (hπm : π_m ≠ 0)
    (heig_m : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m)
    (heig_i : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_i) =
      RatFunc.C lam_i * algebraMap ℝ[X] (RatFunc ℝ) π_i)
    (hderiv_mm : RatFunc.deriv ρ_mm =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_m * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hderiv_mi : RatFunc.deriv ρ_mi =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_i * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hρ_den : ρ_mi.denom.eval (-1) ≠ 0) (hρ_neg1 : evalReal ρ_mi (-1) = 0)
    (hτm_eq : algebraMap ℝ[X] (RatFunc ℝ) τ_m = gegenbauerCDTTauRat τ ρ_mm t) :
    (factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π_m) (algebraMap ℝ[X] (RatFunc ℝ) τ_m) *
        factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π_m)).apply
        (algebraMap ℝ[X] (RatFunc ℝ) π_i) =
      RatFunc.C (lam_i - lam_m) * gegenbauerCDTPiRat π_i π_m ρ_mm ρ_mi t := by
  have hτ : τ ≠ 0 := fun h0 ↦ hτ_neg1 (by simp [h0])
  have hT := RatFunc.algebraMap_ne_zero hτ
  have hP := RatFunc.algebraMap_ne_zero hπm
  rw [hτm_eq, gegenbauerCDTTauRat_def, factorOpB_mul_one_add_C_mul, DiffOp.apply_mul,
    DiffOp.apply_sub, DiffOp.apply_mul, DiffOp.apply_C, DiffOp.apply_C, ← DiffOp.apply_mul,
    factorOpB_mul_factorOpA_eq hτ hπm heig_m, DiffOp.apply_sub, heig_i, DiffOp.apply_C,
    factorOpA_apply_eq_hatTauRat_mul_rho hα hτ_neg1 heig_m heig_i hderiv_mi hρ_den hρ_neg1,
    hderiv_mm, hatTauRat_def, gegenbauerCDTPiRat_def, gegenbauerWeightPoly_def]
  simp only [map_mul, map_sub, map_pow, map_one, RatFunc.algebraMap_X]
  rw [inv_pow, pow_succ]
  field_simp [one_sub_X_sq_ne_zero, hT, hP]
  ring

/-- The transformed polynomial `π_{m;i}` is an eigenpolynomial of `T_{τ_m}^{(α)}` with eigenvalue
`λ_i`, both when `π_i = π_m` and whenever `λ_i ≠ λ_m`. -/
theorem exceptionalGegenbauerOp_apply_cdtPi {α : ℝ} (hα : IsPosHalfInt α)
    {τ π_m π_i τ_m π_mi : ℝ[X]} {ρ_mm ρ_mi : RatFunc ℝ} {lam_m lam_i t : ℝ}
    (hτ_neg1 : τ.eval (-1) ≠ 0) (hπm : π_m ≠ 0) (hτm : τ_m ≠ 0)
    (heig_m : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_m) =
      RatFunc.C lam_m * algebraMap ℝ[X] (RatFunc ℝ) π_m)
    (heig_i : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π_i) =
      RatFunc.C lam_i * algebraMap ℝ[X] (RatFunc ℝ) π_i)
    (hderiv_mm : RatFunc.deriv ρ_mm =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_m * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hderiv_mi : RatFunc.deriv ρ_mi =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_i * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hρ_den : ρ_mi.denom.eval (-1) ≠ 0) (hρ_neg1 : evalReal ρ_mi (-1) = 0)
    (hτm_eq : algebraMap ℝ[X] (RatFunc ℝ) τ_m = gegenbauerCDTTauRat τ ρ_mm t)
    (hπmi_eq : algebraMap ℝ[X] (RatFunc ℝ) π_mi = gegenbauerCDTPiRat π_i π_m ρ_mm ρ_mi t)
    (hcase : π_i = π_m ∨ lam_i ≠ lam_m) :
    (exceptionalGegenbauerOp α τ_m).apply (algebraMap ℝ[X] (RatFunc ℝ) π_mi) =
      RatFunc.C lam_i * algebraMap ℝ[X] (RatFunc ℝ) π_mi := by
  have hτ : τ ≠ 0 := fun h0 ↦ hτ_neg1 (by simp [h0])
  rcases hcase with hπ_eq | hlam_ne
  · subst hπ_eq
    have hlam_eq : lam_i = lam_m :=
      RatFunc.C_injective (mul_right_cancel₀ (RatFunc.algebraMap_ne_zero hπm)
        (heig_i.symm.trans heig_m))
    obtain ⟨c, hc⟩ := RatFunc.eq_C_of_deriv_eq_zero (show RatFunc.deriv (ρ_mm - ρ_mi) = 0 by
      rw [RatFunc.deriv_sub, hderiv_mm, hderiv_mi, sub_self])
    have hπmi_mul : algebraMap ℝ[X] (RatFunc ℝ) π_mi =
        RatFunc.C (1 + t * c) * algebraMap ℝ[X] (RatFunc ℝ) π_i := by
      rw [hπmi_eq, gegenbauerCDTPiRat_def, map_add, map_one, map_mul, ← hc]; ring
    rw [hπmi_mul, hlam_eq, apply_ratFuncC_mul,
      exceptionalGegenbauerOp_cdtTau_apply_self hα hτ hπm hτm heig_m hderiv_mm hτm_eq]
    ring
  · set A₁ : DiffOp ℝ :=
      factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π_m)
    set A₂ : DiffOp ℝ :=
      factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π_m) (algebraMap ℝ[X] (RatFunc ℝ) τ_m)
    have hcdt :=
      isConfluentDarbouxWith_exceptionalGegenbauerOp hα hτ hπm hτm heig_m hderiv_mm hτm_eq
    have hint : (A₂ * A₁) * exceptionalGegenbauerOp α τ =
        exceptionalGegenbauerOp α τ_m * (A₂ * A₁) := by
      rw [mul_assoc, hcdt.intertwine_one, ← mul_assoc, hcdt.intertwine_two, mul_assoc]
    have hact : (A₂ * A₁).apply (algebraMap ℝ[X] (RatFunc ℝ) π_i) =
        RatFunc.C (lam_i - lam_m) * algebraMap ℝ[X] (RatFunc ℝ) π_mi := by
      rw [hπmi_eq]
      exact factorOpB_mul_factorOpA_apply_eq hα hτ_neg1 hπm heig_m heig_i hderiv_mm hderiv_mi
        hρ_den hρ_neg1 hτm_eq
    have happ := congrArg (fun L : DiffOp ℝ ↦ L.apply (algebraMap ℝ[X] (RatFunc ℝ) π_i)) hint
    rw [DiffOp.apply_mul (A₂ * A₁), DiffOp.apply_mul (exceptionalGegenbauerOp α τ_m),
      heig_i, hact, apply_ratFuncC_mul, apply_ratFuncC_mul, hact] at happ
    have hc_ne : RatFunc.C (lam_i - lam_m) ≠ 0 := fun h0 ↦
      sub_ne_zero.mpr hlam_ne (RatFunc.C_injective (by simpa using h0))
    exact mul_left_cancel₀ hc_ne (by linear_combination -happ)

/-- Family form of the transformed eigenvalue theorem: for an exceptional Gegenbauer eigenfamily
`{π_k}` with `τ` nonvanishing on `[-1, 1]`, each rational confluent Darboux transform `π_{m;i}`
is an eigenpolynomial of `T_{τ_m}^{(α)}` with the same eigenvalue `λ_i`. -/
theorem exceptionalGegenbauerOp_apply_cdtPi_of_eigenFamily {α : ℝ} (hα : IsPosHalfInt α)
    {τ : ℝ[X]} {π : ℕ → ℝ[X]} {m i : ℕ} {τ_m π_mi : ℝ[X]} {ρ_mm ρ_mi : RatFunc ℝ}
    {lam_i t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π)
    (hτm : τ_m ≠ 0)
    (heig_i : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) (π i)) =
      RatFunc.C lam_i * algebraMap ℝ[X] (RatFunc ℝ) (π i))
    (hderiv_mm : RatFunc.deriv ρ_mm =
      algebraMap ℝ[X] (RatFunc ℝ) (π m * π m * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hderiv_mi : RatFunc.deriv ρ_mi =
      algebraMap ℝ[X] (RatFunc ℝ) (π m * π i * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hρ_den : ρ_mi.denom.eval (-1) ≠ 0) (hρ_neg1 : evalReal ρ_mi (-1) = 0)
    (hτm_eq : algebraMap ℝ[X] (RatFunc ℝ) τ_m = gegenbauerCDTTauRat τ ρ_mm t)
    (hπmi_eq : algebraMap ℝ[X] (RatFunc ℝ) π_mi =
      gegenbauerCDTPiRat (π i) (π m) ρ_mm ρ_mi t) :
    (exceptionalGegenbauerOp α τ_m).apply (algebraMap ℝ[X] (RatFunc ℝ) π_mi) =
      RatFunc.C lam_i * algebraMap ℝ[X] (RatFunc ℝ) π_mi := by
  rw [isExceptionalGegenbauerEigenFamily_iff] at hfam
  obtain ⟨_, hne, heig, hinj, _⟩ := hfam
  obtain ⟨lam_m, heig_m⟩ := heig m
  have hτ_neg1 : τ.eval (-1) ≠ 0 := hτ (-1) (by norm_num)
  have hcase : π i = π m ∨ lam_i ≠ lam_m := by
    by_cases him : i = m
    · exact Or.inl (congrArg π him)
    · exact Or.inr (eigenvalue_ne_of_natDegree_ne hα.gt_neg_half hτ (hne i) (hne m)
        heig_i heig_m fun hdeg ↦ him (hinj hdeg))
  exact exceptionalGegenbauerOp_apply_cdtPi hα hτ_neg1 (hne m) hτm heig_m heig_i
    hderiv_mm hderiv_mi hρ_den hρ_neg1 hτm_eq hπmi_eq hcase

end Papers.arxiv_2110_04059
