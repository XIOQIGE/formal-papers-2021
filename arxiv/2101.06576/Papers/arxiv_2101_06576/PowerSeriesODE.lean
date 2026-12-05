module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Papers.arxiv_2101_06576.DiffField

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# Single-Variable Taylor Extensions and Formal Power-Series ODE Solvers

This internal helper module provides the power-series machinery used in `LinearDiffClosed.lean`
to construct the unconditional universal differential extension model `TaylorTower k n`:
- Single-variable Taylor embedding `taylorMap : F →ₐ[k] PowerSeries F` and commuting derivations
  `psDeriv` / `fracDeriv` on `FractionRing (PowerSeries F)`.
- Scalar order-`d` formal power-series linear ODE solver `scalarODESol` with prescribed initial
  jet (used for both `(U1)` and `(U3)`).
- First-order matrix formal power-series ODE solver `matODESol` for `H' = M * H`, `H(0) = I_d`
  preserving external constants (used for `(U2)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

section SingleVarTaylor

variable {k : Type*} [Field k] {n : ℕ}
variable {F : Type*} [Field F] [Algebra k F]

theorem charZero_of_algebraMap [CharZero k] : CharZero F :=
  ⟨fun a b h ↦ Nat.cast_injective ((algebraMap k F).injective (by simpa using h))⟩

theorem deriv_iterate_zero (δ : Derivation k F F) (m : ℕ) : (δ : F → F)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem deriv_iterate_add (δ : Derivation k F F) (m : ℕ) (a b : F) :
    (δ : F → F)^[m] (a + b) = (δ : F → F)^[m] a + (δ : F → F)^[m] b := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem deriv_iterate_comm (δ₁ δ₂ : Derivation k F F)
    (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a)) (m : ℕ) (a : F) :
    δ₁ ((δ₂ : F → F)^[m] a) = (δ₂ : F → F)^[m] (δ₁ a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', hcomm, ih, Function.iterate_succ_apply']

theorem deriv_rat_smul [CharZero k] (δ : Derivation k F F) (q : ℚ) (a : F) :
    δ (q • a) = q • δ a := by
  have : CharZero F := charZero_of_algebraMap (k := k)
  have h1 : q • a = algebraMap k F (q : k) * a := by
    rw [Rat.smul_def, map_ratCast]
  have h2 : q • δ a = algebraMap k F (q : k) * δ a := by
    rw [Rat.smul_def, map_ratCast]
  rw [h1, h2, ← Algebra.smul_def, ← Algebra.smul_def, δ.map_smul]

theorem deriv_natCast_mul_right (δ : Derivation k F F) (a : F) (m : ℕ) :
    δ (a * (m : F)) = δ a * (m : F) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hm : δ (m : F) = 0 := by
    rw [← nsmul_one, map_nsmul, Derivation.map_one_eq_zero, smul_zero]
  rw [hm, mul_zero, zero_add, mul_comm]

/-- Taylor embedding `a ↦ ∑_{m ≥ 0} (δ^[m] a / m!) X^m` into `PowerSeries F`. -/
def taylorMap [CharZero k] (δ : Derivation k F F) : F →ₐ[k] PowerSeries F :=
  have : CharZero F := charZero_of_algebraMap (k := k)
  { toFun := fun a ↦ PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • (δ : F → F)^[m] a
    map_one' := by
      ext m
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero, deriv_iterate_zero, smul_zero]
    map_mul' := fun a b ↦ by
      ext m
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
        Derivation.inv_factorial_smul_iterate_apply_mul]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    map_zero' := by
      ext m
      rw [PowerSeries.coeff_mk, deriv_iterate_zero, smul_zero, map_zero]
    map_add' := fun a b ↦ by
      ext m
      rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        deriv_iterate_add, smul_add]
    commutes' := fun c ↦ by
      ext m
      rw [PowerSeries.coeff_mk, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [Function.iterate_succ_apply, Derivation.map_algebraMap, deriv_iterate_zero, smul_zero] }

theorem taylorMap_coeff [CharZero k] (δ : Derivation k F F) (a : F) (m : ℕ) :
    (taylorMap δ a).coeff m = (m.factorial : ℚ)⁻¹ • (δ : F → F)^[m] a := by
  change (PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • (δ : F → F)^[m] a).coeff m = _
  exact PowerSeries.coeff_mk m _

/-- `PowerSeries.derivative` restricted to a `k`-derivation on `PowerSeries F`. -/
def psDerivSelf : Derivation k (PowerSeries F) (PowerSeries F) where
  toFun := PowerSeries.derivative
  map_add' := map_add _
  map_smul' c f := by
    simp only [RingHom.id_apply]
    have h1 : c • f = algebraMap F (PowerSeries F) (algebraMap k F c) * f := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k F (PowerSeries F)]
    have h2 : c • PowerSeries.derivative f =
        algebraMap F (PowerSeries F) (algebraMap k F c) * PowerSeries.derivative f := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k F (PowerSeries F)]
    rw [h1, h2, ← Algebra.smul_def, ← Algebra.smul_def, PowerSeries.derivative.map_smul]
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' := PowerSeries.derivative.leibniz

theorem psDerivSelf_apply (f : PowerSeries F) :
    psDerivSelf (k := k) f = PowerSeries.derivative f := by rfl

theorem psDerivSelf_coeff (f : PowerSeries F) (m : ℕ) :
    (psDerivSelf (k := k) f).coeff m = f.coeff (m + 1) * (m + 1 : F) := by
  simpa [psDerivSelf] using PowerSeries.coeff_derivative f m

/-- Coefficientwise derivation on `PowerSeries F` induced by `δ : Derivation k F F`. -/
def psDerivCoeff (δ : Derivation k F F) :
    Derivation k (PowerSeries F) (PowerSeries F) where
  toFun f := PowerSeries.mk fun m ↦ δ (f.coeff m)
  map_add' f g := by
    ext m
    simp [PowerSeries.coeff_mk, map_add]
  map_smul' c f := by
    ext m
    simp [PowerSeries.coeff_mk, δ.map_smul]
  map_one_eq_zero' := by
    ext m
    change (PowerSeries.mk fun m ↦ δ ((1 : PowerSeries F).coeff m)).coeff m =
      (0 : PowerSeries F).coeff m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs with h
    · exact Derivation.map_one_eq_zero δ
    · exact map_zero δ
  leibniz' f g := by
    ext m
    change (PowerSeries.mk fun m ↦ δ ((f * g).coeff m)).coeff m =
      (f * PowerSeries.mk (fun m ↦ δ (g.coeff m)) +
        g * PowerSeries.mk (fun m ↦ δ (f.coeff m))).coeff m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_add, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    have hsplit : ∑ ij ∈ Finset.antidiagonal m, δ (f.coeff ij.1 * g.coeff ij.2) =
        ∑ ij ∈ Finset.antidiagonal m, f.coeff ij.1 * δ (g.coeff ij.2) +
          ∑ ij ∈ Finset.antidiagonal m, g.coeff ij.2 * δ (f.coeff ij.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [PowerSeries.coeff_mk]
    · have hmap : (Finset.antidiagonal m).map (Equiv.prodComm ℕ ℕ).toEmbedding =
          Finset.antidiagonal m := by
        ext ⟨a, b⟩
        simp [Finset.mem_antidiagonal]
      conv_rhs => rw [← hmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      simp [PowerSeries.coeff_mk]

theorem psDerivCoeff_coeff (δ : Derivation k F F) (f : PowerSeries F) (m : ℕ) :
    (psDerivCoeff δ f).coeff m = δ (f.coeff m) := by
  change (PowerSeries.mk fun m ↦ δ (f.coeff m)).coeff m = _
  exact PowerSeries.coeff_mk m _

/-- Derivations on `PowerSeries F` for a single-variable Taylor extension along `v`. -/
def psDeriv (D : Option (Fin n) → Derivation k F F) (v w : Option (Fin n)) :
    Derivation k (PowerSeries F) (PowerSeries F) :=
  if w = v then psDerivSelf else psDerivCoeff (D w)

theorem psDeriv_eq_self (D : Option (Fin n) → Derivation k F F) (v : Option (Fin n)) :
    psDeriv D v v = psDerivSelf := by
  unfold psDeriv
  simp

theorem psDeriv_eq_of_ne (D : Option (Fin n) → Derivation k F F) {v w : Option (Fin n)}
    (h : w ≠ v) : psDeriv D v w = psDerivCoeff (D w) := by
  unfold psDeriv
  simp [h]

theorem psDeriv_comm (D : Option (Fin n) → Derivation k F F)
    (hcomm : ∀ u w a, D u (D w a) = D w (D u a)) (v u w : Option (Fin n))
    (f : PowerSeries F) :
    psDeriv D v u (psDeriv D v w f) = psDeriv D v w (psDeriv D v u f) := by
  unfold psDeriv
  split_ifs with hu hw
  · rfl
  · ext m
    rw [psDerivSelf_coeff, psDerivCoeff_coeff, psDerivCoeff_coeff, psDerivSelf_coeff]
    have hnat : ((m + 1 : ℕ) : F) = (m : F) + 1 := by push_cast; rfl
    rw [← hnat, deriv_natCast_mul_right]
  · ext m
    rw [psDerivCoeff_coeff, psDerivSelf_coeff, psDerivSelf_coeff, psDerivCoeff_coeff]
    have hnat : ((m + 1 : ℕ) : F) = (m : F) + 1 := by push_cast; rfl
    rw [← hnat, deriv_natCast_mul_right]
  · ext m
    rw [psDerivCoeff_coeff, psDerivCoeff_coeff, psDerivCoeff_coeff, psDerivCoeff_coeff, hcomm]

theorem psDeriv_taylorMap [CharZero k] (D : Option (Fin n) → Derivation k F F)
    (hcomm : ∀ u w a, D u (D w a) = D w (D u a)) (v w : Option (Fin n)) (a : F) :
    psDeriv D v w (taylorMap (D v) a) = taylorMap (D v) (D w a) := by
  have : CharZero F := charZero_of_algebraMap (k := k)
  unfold psDeriv
  split_ifs with hw
  · subst hw
    ext m
    rw [psDerivSelf_coeff, taylorMap_coeff, taylorMap_coeff, Function.iterate_succ_apply]
    rw [Rat.smul_def, Rat.smul_def, Rat.cast_inv, Rat.cast_inv, Rat.cast_natCast, Rat.cast_natCast,
      Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hm1 : ((m : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hfac : ((m + 1 : ℕ) : F) = (m : F) + 1 := by push_cast; rfl
    rw [hfac]
    field_simp [hm1]
  · ext m
    rw [psDerivCoeff_coeff, taylorMap_coeff, taylorMap_coeff, deriv_rat_smul,
      deriv_iterate_comm (D w) (D v) (hcomm w v)]

/-- Derivations lifted to `FractionRing (PowerSeries F)`. -/
def fracDeriv (D : Option (Fin n) → Derivation k F F) (v w : Option (Fin n)) :
    Derivation k (FractionRing (PowerSeries F)) (FractionRing (PowerSeries F)) :=
  ((Algebra.linearMap (PowerSeries F) (FractionRing (PowerSeries F))).compDer
    (psDeriv D v w)).extendOfIsLocalization (nonZeroDivisors (PowerSeries F))

theorem fracDeriv_algebraMap (D : Option (Fin n) → Derivation k F F)
    (v w : Option (Fin n)) (f : PowerSeries F) :
    fracDeriv D v w (algebraMap (PowerSeries F) (FractionRing (PowerSeries F)) f) =
      algebraMap (PowerSeries F) (FractionRing (PowerSeries F)) (psDeriv D v w f) := by
  simp [fracDeriv]

theorem fracDeriv_comm (D : Option (Fin n) → Derivation k F F)
    (hcomm : ∀ u w a, D u (D w a) = D w (D u a)) (v u w : Option (Fin n))
    (x : FractionRing (PowerSeries F)) :
    fracDeriv D v u (fracDeriv D v w x) = fracDeriv D v w (fracDeriv D v u x) := by
  refine derivation_comm_of_isFractionRing (A := PowerSeries F) _ _ (fun f ↦ ?_) x
  simp only [fracDeriv_algebraMap, psDeriv_comm D hcomm v u w f]

/-- Canonical `k`-algebra embedding `F ↪ FractionRing (PowerSeries F)` along `v`. -/
def fracEmb [CharZero k] (D : Option (Fin n) → Derivation k F F) (v : Option (Fin n)) :
    F →ₐ[k] FractionRing (PowerSeries F) :=
  (IsScalarTower.toAlgHom k (PowerSeries F) (FractionRing (PowerSeries F))).comp (taylorMap (D v))

theorem fracEmb_apply [CharZero k] (D : Option (Fin n) → Derivation k F F) (v : Option (Fin n))
    (a : F) :
    fracEmb D v a = algebraMap (PowerSeries F) (FractionRing (PowerSeries F)) (taylorMap (D v) a) :=
  by rfl

theorem fracDeriv_fracEmb [CharZero k] (D : Option (Fin n) → Derivation k F F)
    (hcomm : ∀ u w a, D u (D w a) = D w (D u a)) (v w : Option (Fin n)) (a : F) :
    fracDeriv D v w (fracEmb D v a) = fracEmb D v (D w a) := by
  rw [fracEmb_apply, fracEmb_apply, fracDeriv_algebraMap, psDeriv_taylorMap D hcomm v w a]

end SingleVarTaylor

section PowerSeriesODE

variable {k : Type*} [Field k]
variable {F : Type*} [Field F] [Algebra k F]

/-- Strong-recursion coefficient sequence for a monic order-`d` linear ODE on `PowerSeries F`:
`y^{(d)} + ∑_{j < d} a_j y^{(j)} = b` with prescribed initial jet `y.coeff j = init j` (`j < d`). -/
def scalarODECoeff (d : ℕ) (a : Fin d → PowerSeries F) (b : PowerSeries F)
    (init : Fin d → F) : ℕ → F
  | m =>
    if hm : m < d then
      init ⟨m, hm⟩
    else
      let r := m - d
      (((r + 1).ascFactorial d : F)⁻¹) *
        (b.coeff r - ∑ j : Fin d, ∑ pq ∈ (Finset.antidiagonal r).attach,
          (a j).coeff pq.1.1 * (((pq.1.2 + 1).ascFactorial j.val : F) *
            scalarODECoeff d a b init (pq.1.2 + j.val)))
termination_by m => m
decreasing_by
  have hpq : pq.1.1 + pq.1.2 = r := Finset.mem_antidiagonal.mp pq.2
  omega

theorem scalarODECoeff_lt (d : ℕ) (a : Fin d → PowerSeries F) (b : PowerSeries F)
    (init : Fin d → F) (j : Fin d) :
    scalarODECoeff d a b init j.val = init j := by
  rw [scalarODECoeff]
  simp [j.isLt]

theorem scalarODECoeff_ge (d : ℕ) (a : Fin d → PowerSeries F) (b : PowerSeries F)
    (init : Fin d → F) (r : ℕ) :
    scalarODECoeff d a b init (r + d) =
      (((r + 1).ascFactorial d : F)⁻¹) *
        (b.coeff r - ∑ j : Fin d, ∑ pq ∈ Finset.antidiagonal r,
          (a j).coeff pq.1 * (((pq.2 + 1).ascFactorial j.val : F) *
            scalarODECoeff d a b init (pq.2 + j.val))) := by
  conv_lhs => rw [scalarODECoeff]
  have hnot : ¬ (r + d < d) := by omega
  simp only [hnot, ↓reduceDIte]
  have hsub : r + d - d = r := Nat.add_sub_cancel r d
  have hattach : ∀ j : Fin d,
      (∑ pq ∈ (Finset.antidiagonal (r + d - d)).attach,
        (a j).coeff pq.1.1 * (((pq.1.2 + 1).ascFactorial j.val : F) *
          scalarODECoeff d a b init (pq.1.2 + j.val))) =
      ∑ pq ∈ Finset.antidiagonal r,
        (a j).coeff pq.1 * (((pq.2 + 1).ascFactorial j.val : F) *
          scalarODECoeff d a b init (pq.2 + j.val)) := by
    intro j
    rw [Finset.sum_attach (Finset.antidiagonal (r + d - d))
      (fun pq ↦ (a j).coeff pq.1 * (((pq.2 + 1).ascFactorial j.val : F) *
        scalarODECoeff d a b init (pq.2 + j.val))), hsub]
  simp only [hattach, hsub]

/-- Solution `y ∈ PowerSeries F` of `y^{(d)} + ∑_{j < d} a_j y^{(j)} = b` with initial jet
`init`. -/
def scalarODESol (d : ℕ) (a : Fin d → PowerSeries F) (b : PowerSeries F)
    (init : Fin d → F) : PowerSeries F :=
  PowerSeries.mk (scalarODECoeff d a b init)

theorem scalarODESol_coeff_lt (d : ℕ) (a : Fin d → PowerSeries F) (b : PowerSeries F)
    (init : Fin d → F) (j : Fin d) :
    (scalarODESol d a b init).coeff j.val = init j := by
  rw [scalarODESol, PowerSeries.coeff_mk, scalarODECoeff_lt]

theorem scalarODESol_eq [CharZero k] (d : ℕ) (a : Fin d → PowerSeries F)
    (b : PowerSeries F) (init : Fin d → F) :
    (PowerSeries.derivative : PowerSeries F → PowerSeries F)^[d] (scalarODESol d a b init) +
      ∑ j : Fin d, a j *
        (PowerSeries.derivative : PowerSeries F → PowerSeries F)^[j.val]
          (scalarODESol d a b init) = b := by
  have : CharZero F := charZero_of_algebraMap (k := k)
  ext r
  rw [map_add, map_sum, PowerSeries.coeff_iterate_derivative, scalarODESol, PowerSeries.coeff_mk,
    scalarODECoeff_ge]
  have hasc : ((r + 1).ascFactorial d : F) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos r d).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hasc, one_mul]
  have hsum : ∑ j : Fin d,
      (a j * (PowerSeries.derivative : PowerSeries F → PowerSeries F)^[j.val]
        (PowerSeries.mk (scalarODECoeff d a b init))).coeff r =
      ∑ j : Fin d, ∑ pq ∈ Finset.antidiagonal r,
        (a j).coeff pq.1 * (((pq.2 + 1).ascFactorial j.val : F) *
          scalarODECoeff d a b init (pq.2 + j.val)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk]
  rw [hsum, sub_add_cancel]

/-- Recursive coefficient matrices for the first-order matrix ODE `H' = M * H`, `H(0) = I_d`
over `PowerSeries F`. -/
def matODECoeff (d : ℕ) (M : Matrix (Fin d) (Fin d) (PowerSeries F)) :
    ℕ → Matrix (Fin d) (Fin d) F
  | 0 => 1
  | m + 1 =>
    Matrix.of fun r c ↦
      ((m + 1 : F)⁻¹) * ∑ j : Fin d, ∑ pq ∈ (Finset.antidiagonal m).attach,
        (M r j).coeff pq.1.1 * matODECoeff d M pq.1.2 j c
termination_by m => m
decreasing_by
  have hpq : pq.1.1 + pq.1.2 = m := Finset.mem_antidiagonal.mp pq.2
  omega

theorem matODECoeff_zero (d : ℕ) (M : Matrix (Fin d) (Fin d) (PowerSeries F)) :
    matODECoeff d M 0 = 1 := by
  rw [matODECoeff]

theorem matODECoeff_succ (d : ℕ) (M : Matrix (Fin d) (Fin d) (PowerSeries F))
    (m : ℕ) (r c : Fin d) :
    matODECoeff d M (m + 1) r c =
      ((m + 1 : F)⁻¹) * ∑ j : Fin d, ∑ pq ∈ Finset.antidiagonal m,
        (M r j).coeff pq.1 * matODECoeff d M pq.2 j c := by
  conv_lhs => rw [matODECoeff]
  rw [Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_attach (Finset.antidiagonal m)
    (fun pq ↦ (M r j).coeff pq.1 * matODECoeff d M pq.2 j c)

/-- Matrix power-series solution `H ∈ Mat_d(PowerSeries F)` of `H' = M * H`, `H(0) = I_d`. -/
def matODESol (d : ℕ) (M : Matrix (Fin d) (Fin d) (PowerSeries F)) :
    Matrix (Fin d) (Fin d) (PowerSeries F) :=
  Matrix.of fun r c ↦ PowerSeries.mk fun m ↦ matODECoeff d M m r c

theorem matODESol_coeff (d : ℕ) (M : Matrix (Fin d) (Fin d) (PowerSeries F))
    (r c : Fin d) (m : ℕ) :
    (matODESol d M r c).coeff m = matODECoeff d M m r c := by
  simp [matODESol]

theorem matODESol_constantCoeff (d : ℕ) (M : Matrix (Fin d) (Fin d) (PowerSeries F))
    (r c : Fin d) :
    PowerSeries.constantCoeff (matODESol d M r c) = (1 : Matrix (Fin d) (Fin d) F) r c := by
  simp [matODESol, matODECoeff_zero]

theorem matODESol_det_ne_zero (d : ℕ) (M : Matrix (Fin d) (Fin d) (PowerSeries F)) :
    (matODESol d M).det ≠ 0 := by
  intro h0
  have hc := congrArg (PowerSeries.constantCoeff (R := F)) h0
  rw [map_zero, RingHom.map_det] at hc
  have hmap : PowerSeries.constantCoeff.mapMatrix (matODESol d M) = 1 := by
    ext r c
    exact matODESol_constantCoeff d M r c
  rw [hmap, Matrix.det_one] at hc
  exact one_ne_zero hc

theorem matODESol_deriv [CharZero k] (d : ℕ) (M : Matrix (Fin d) (Fin d) (PowerSeries F))
    (r c : Fin d) :
    PowerSeries.derivative (matODESol d M r c) = (M * matODESol d M) r c := by
  have : CharZero F := charZero_of_algebraMap (k := k)
  ext m
  rw [PowerSeries.coeff_derivative, matODESol_coeff, matODECoeff_succ]
  have hm : (m + 1 : F) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hm, one_mul, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [matODESol_coeff]

theorem matODESol_coeff_const (d : ℕ) (M : Matrix (Fin d) (Fin d) (PowerSeries F))
    (δ : Derivation k F F) (hM : ∀ r c m, δ ((M r c).coeff m) = 0) :
    ∀ (m : ℕ) (r c : Fin d), δ (matODECoeff d M m r c) = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r c
    cases m with
    | zero =>
      rw [matODECoeff_zero]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [Matrix.one_apply_ne hrc]
    | succ m =>
      rw [matODECoeff_succ]
      have hinv : δ ((m + 1 : F)⁻¹) = 0 := by
        have hnat' : δ ((m : F) + 1) = 0 := by simp
        rw [derivation_inv, hnat', neg_zero, zero_div]
      rw [Derivation.leibniz, hinv, smul_zero, add_zero, smul_eq_mul, map_sum]
      suffices hzero : ∑ j : Fin d, δ (∑ pq ∈ Finset.antidiagonal m,
          (M r j).coeff pq.1 * matODECoeff d M pq.2 j c) = 0 by
        rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hlt : pq.2 < m + 1 := by
        have := Finset.mem_antidiagonal.mp hpq; omega
      rw [Derivation.leibniz, hM r j pq.1, ih pq.2 hlt j c, smul_zero, smul_zero, add_zero]

end PowerSeriesODE

end Papers.arxiv_2101_06576
