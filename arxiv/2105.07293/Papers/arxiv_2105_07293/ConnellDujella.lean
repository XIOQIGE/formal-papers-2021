module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07293.TorsionZ2Z8

import TauCeti.GroupTheory.Index.NSmul

/-!
# Connell–Dujella Rank-3 Elliptic Curve ($\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$)

This module formalizes the Connell–Dujella rank-$3$ example in Section 5 of `arXiv:2105.07293v1`:

1. **Quadruple verification and torsion**: `connellDujellaQuad` arises from `(u, v) = (2, 145/63)`
   in the Section 5 family, is a `IsRationalDiophantineQuadruple`, and has rational torsion
   subgroup `ZMod 2 × ZMod 8`.
2. **Exact Mordell–Weil rank $3$**: via the integral Weierstrass model
   `r38ModelZ : y^2 = x(x + 408^4)(x + 145^4)` and explicit `VariableChange ℚ` equivalence,
   elementary $2$-descent certifies both `3 ≤ Module.finrank ℤ E(ℚ)` and
   `Module.finrank ℤ E(ℚ) ≤ 3`, establishing `connellDujella_finrank : Module.finrank ℤ E(ℚ) = 3`.

## Source correspondence

* `arXiv:2105.07293v1`, Section 5 (Connell–Dujella rank-$3$ example, `R3_8`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

/-! ### Connell–Dujella rank-3 quadruple (`connellDujellaQuad`) -/

section ConnellDujellaRank3

/-- Connell–Dujella rank-$3$ quadruple `(1804/1197, -226796/539847, 303199/239932, -1197/1804)`
from `(u, v) = (2, 145/63)` (`arXiv:2105.07293v1`, Section 5). -/
def connellDujellaQuad : ℚ × ℚ × ℚ × ℚ :=
  (1804 / 1197, -226796 / 539847, 303199 / 239932, -1197 / 1804)
theorem connellDujellaQuad_def :
    connellDujellaQuad = (1804 / 1197, -226796 / 539847, 303199 / 239932, -1197 / 1804) := by
  rw [connellDujellaQuad]
theorem connellDujellaQuad_eq_sec5 : connellDujellaQuad =
    (sec5A 2 (145 / 63), sec5B 2 (145 / 63), sec5C 2 (145 / 63), sec5D 2 (145 / 63)) := by
  rw [connellDujellaQuad_def, sec5A_def, sec5B_def, sec5C_def, sec5D_def]; norm_num
private lemma connellDujella_poly_ne : sec5NonzeroPoly 2 (145 / 63) ≠ 0 := by
  rw [sec5NonzeroPoly_def]; norm_num

/-- `connellDujellaQuad` is a rational Diophantine quadruple (`arXiv:2105.07293v1`, Section 5). -/
theorem isRationalDiophantineQuadruple_connellDujella :
    IsRationalDiophantineQuadruple connellDujellaQuad.1 connellDujellaQuad.2.1
      connellDujellaQuad.2.2.1 connellDujellaQuad.2.2.2 :=
  connellDujellaQuad_eq_sec5 ▸ sec5Family_isRationalDiophantineQuadruple connellDujella_poly_ne

/-- The elliptic curve induced by `connellDujellaQuad` has torsion `ℤ/2ℤ × ℤ/8ℤ`. -/
theorem connellDujella_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve connellDujellaQuad.1 connellDujellaQuad.2.1
      connellDujellaQuad.2.2.1 connellDujellaQuad.2.2.2).toAffine.Point ≃+ ZMod 2 × ZMod 8) :=
  connellDujellaQuad_eq_sec5 ▸ sec5Family_torsion connellDujella_poly_ne

/-- Integral Weierstrass model `y^2 = x(x + 408^4)(x + 145^4)` of the Connell–Dujella curve
(`arXiv:2105.07293v1`, Section 5). -/
def r38ModelZ : WeierstrassCurve ℤ := ⟨0, 408 ^ 4 + 145 ^ 4, 0, 408 ^ 4 * 145 ^ 4, 0⟩
@[simp] theorem r38ModelZ_a₁ : r38ModelZ.a₁ = 0 := by rw [r38ModelZ]
@[simp] theorem r38ModelZ_a₂ : r38ModelZ.a₂ = 408 ^ 4 + 145 ^ 4 := by rw [r38ModelZ]
@[simp] theorem r38ModelZ_a₃ : r38ModelZ.a₃ = 0 := by rw [r38ModelZ]
@[simp] theorem r38ModelZ_a₄ : r38ModelZ.a₄ = 408 ^ 4 * 145 ^ 4 := by rw [r38ModelZ]
@[simp] theorem r38ModelZ_a₆ : r38ModelZ.a₆ = 0 := by rw [r38ModelZ]

private abbrev r38Q : WeierstrassCurve ℚ := r38ModelZ.baseChange ℚ
private abbrev r38A : ℚ := 408 ^ 4
private abbrev r38B : ℚ := 145 ^ 4
private lemma r38Q_a₁ : r38Q.a₁ = 0 := by simp [WeierstrassCurve.baseChange]
private lemma r38Q_a₂ : r38Q.a₂ = r38A + r38B := by simp [WeierstrassCurve.baseChange]; norm_num
private lemma r38Q_a₃ : r38Q.a₃ = 0 := by simp [WeierstrassCurve.baseChange]
private lemma r38Q_a₄ : r38Q.a₄ = r38A * r38B := by simp [WeierstrassCurve.baseChange]; norm_num
private lemma r38Q_a₆ : r38Q.a₆ = 0 := by simp [WeierstrassCurve.baseChange]
private lemma r38Q_eq {x y : ℚ} :
    r38Q.toAffine.Equation x y ↔ y ^ 2 = x * (x + r38A) * (x + r38B) := by
  rw [r38Q.toAffine.equation_iff, r38Q_a₁, r38Q_a₂, r38Q_a₃, r38Q_a₄, r38Q_a₆]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

local instance instIsCharNeTwoNF_r38Q : (r38ModelZ.baseChange ℚ).IsCharNeTwoNF :=
  ⟨r38Q_a₁, r38Q_a₃⟩
local instance instIsElliptic_r38Q : (r38ModelZ.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  simp only [Δ, b₂, b₄, b₆, b₈, r38Q_a₁, r38Q_a₂, r38Q_a₃, r38Q_a₄, r38Q_a₆]; norm_num

/-- Explicit `VariableChange ℚ` mapping `inducedCurve connellDujellaQuad` to
`r38ModelZ.baseChange ℚ`. -/
def r38VariableChange : VariableChange ℚ := ⟨Units.mk0 (25 / 2159388) (by norm_num), 0, 0, 0⟩

/-- `r38VariableChange` transports `inducedCurve connellDujellaQuad` to
`r38ModelZ.baseChange ℚ`. -/
theorem r38VariableChange_smul :
    r38VariableChange • inducedCurve connellDujellaQuad.1 connellDujellaQuad.2.1
      connellDujellaQuad.2.2.1 connellDujellaQuad.2.2.2 = r38ModelZ.baseChange ℚ := by
  ext <;> simp only [r38VariableChange, connellDujellaQuad_def, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆, inducedCurve_a₁,
    inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0, r38Q_a₁, r38Q_a₂, r38Q_a₃, r38Q_a₄, r38Q_a₆] <;> norm_num

private lemma mul_zmod2_sq (f : ℚˣ →* Multiplicative (ZMod 2)) (u : ℚˣ) : f (u ^ 2) = 1 := by
  rw [map_pow, ← ofAdd_toAdd (f u), ← ofAdd_nsmul, nsmul_eq_mul]; simp [CharTwo.two_eq_zero]
private noncomputable def localValTwoHom (p : ℕ) (hp : p.Prime) :
    ℚˣ →* Multiplicative (ZMod 2) :=
  ⟨⟨fun u ↦ Multiplicative.ofAdd (padicValRat p (u : ℚ) : ZMod 2), by simp⟩, fun u v ↦ by
    have : Fact p.Prime := ⟨hp⟩
    simp only [Units.val_mul, padicValRat.mul u.ne_zero v.ne_zero, Int.cast_add, ofAdd_add]⟩
private noncomputable def localSgnTwoHom : ℚˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if (u : ℚ) < 0 then 1 else 0)
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul, ← ofAdd_add]
    congr 1
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases lt_or_gt_of_ne u.ne_zero with hu | hu <;>
      rcases lt_or_gt_of_ne v.ne_zero with hv | hv
    · simp only [hu, hv, ite_true, not_lt.mpr (mul_pos_of_neg_of_neg hu hv).le, ite_false, h11]
    · simp only [hu, ite_true, not_lt.mpr hv.le, ite_false, mul_neg_of_neg_of_pos hu hv, add_zero]
    · simp only [not_lt.mpr hu.le, hv, ite_false, ite_true, mul_neg_of_pos_of_neg hu hv, zero_add]
    · simp only [not_lt.mpr hu.le, not_lt.mpr hv.le, not_lt.mpr (mul_pos hu hv).le, ite_false,
        add_zero]
private lemma padicValRat_eq_of_split {p : ℕ} (hp : p.Prime) {q : ℚ} (e m : ℤ) (n : ℕ)
    (hm : m.natAbs % p ≠ 0) (hn : n % p ≠ 0) (hq : q = (p : ℚ) ^ e * (m / n)) :
    padicValRat p q = e := by
  have : Fact p.Prime := ⟨hp⟩
  have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hm (by simp [h])
  have hn' : ((n : ℤ) : ℚ) ≠ 0 := by simpa using fun h : n = 0 ↦ hn (by simp [h])
  have hzv : ∀ k : ℤ, k.natAbs % p ≠ 0 → padicValRat p (k : ℚ) = 0 := fun k hk ↦ by
    rw [padicValRat.of_int]; exact_mod_cast padicValInt.eq_zero_of_not_dvd fun hd ↦ hk
      (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp hd))
  rw [hq, padicValRat.mul (zpow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero))
    (div_ne_zero hm' (by simpa using hn')), padicValRat.zpow, padicValRat.self hp.one_lt,
    show (m : ℚ) / n = m / (n : ℤ) by simp, padicValRat.div hm' hn', hzv m hm, hzv n (by simpa)]
  ring

private lemma r38_eval_f (x : ℚ) : r38Q.toAffine.f.eval x = x * (x + r38A) * (x + r38B) := by
  rw [Affine.eval_f, r38Q_a₂, r38Q_a₄, r38Q_a₆]; ring
private lemma r38_f_zero : r38Q.toAffine.f.eval 0 = 0 := by rw [r38_eval_f]; ring
private lemma r38_f_negA : r38Q.toAffine.f.eval (-r38A) = 0 := by rw [r38_eval_f]; ring
private noncomputable def r38_v {r₀ : ℚ} (hr₀ : r38Q.toAffine.f.eval r₀ = 0) (p : ℕ)
    (hp : p.Prime) : r38Q.toAffine.Point →+ ZMod 2 :=
  descentParityHom r38Q (evalAtRoot r38Q hr₀) (localValTwoHom p hp) (mul_zmod2_sq _)
private noncomputable def r38_s0 : r38Q.toAffine.Point →+ ZMod 2 :=
  descentParityHom r38Q (evalAtRoot r38Q r38_f_zero) localSgnTwoHom (mul_zmod2_sq _)
private lemma r38_ns {x y : ℚ} (h : y ^ 2 = x * (x + r38A) * (x + r38B)) :
    r38Q.toAffine.Nonsingular x y := Affine.equation_iff_nonsingular.mp (r38Q_eq.mpr h)
private lemma r38_f_ne_zero {x y : ℚ} (hns : r38Q.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    r38Q.toAffine.f.eval x ≠ 0 :=
  fun h0 ↦ pow_ne_zero 2 hy (by rw [r38Q_eq.mp hns.left, ← r38_eval_f, h0])
private lemma r38_par0_neg_root {r : ℚ} (hr0 : r38Q.toAffine.f.eval r = 0) (hr : r ≠ 0)
    (hns : r38Q.toAffine.Nonsingular r 0) (χ : ℚˣ →* Multiplicative (ZMod 2))
    (hχ : ∀ u, χ (u ^ 2) = 1) :
    descentParityHom r38Q (evalAtRoot r38Q r38_f_zero) χ hχ (.some r 0 hns) =
      Multiplicative.toAdd (χ (Units.mk0 r hr)) := by
  rw [descentParityHom_some_of_eq _ _ χ hχ hns hr0]; congr 2; ext
  change evalAtRoot r38Q r38_f_zero (AdjoinRoot.mk r38Q.toAffine.f
    (Polynomial.C r - Polynomial.X + r38Q.toAffine.fCofactor r)) = r; rw [evalAtRoot_mk]
  have h0 := congrArg (Polynomial.eval (0 : ℚ)) (r38Q.toAffine.fCofactor_mul_eq r)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    r38_f_zero, hr0, sub_zero, mul_eq_zero] at h0
  simp [h0.resolve_right fun h ↦ hr (by linear_combination -h)]
private lemma r38_v_some_eq {r₀ : ℚ} (hr₀ : r38Q.toAffine.f.eval r₀ = 0) (p : ℕ) (hp : p.Prime)
    {x y : ℚ} (hns : r38Q.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    r38_v hr₀ p hp (.some x y hns) = (padicValRat p (x - r₀) : ZMod 2) :=
  let hfx := r38_f_ne_zero hns hy
  descentParityHom_evalAtRoot_of_ne _ hr₀ _ _ hns hfx
    fun h ↦ hfx (by rw [show x = r₀ by linear_combination h]; exact hr₀)
private lemma r38_v_split {r₀ x y : ℚ} (hr₀ : r38Q.toAffine.f.eval r₀ = 0) (p : ℕ) (hp : p.Prime)
    (hns : r38Q.toAffine.Nonsingular x y) (hy : y ≠ 0) (e m : ℤ) (n : ℕ) {b : ZMod 2}
    (hx : x - r₀ = (p : ℚ) ^ e * (m / n)) (hm : m.natAbs % p ≠ 0) (hn : n % p ≠ 0)
    (he : (e : ZMod 2) = b) : r38_v hr₀ p hp (.some x y hns) = b := by
  rw [r38_v_some_eq hr₀ p hp hns hy, padicValRat_eq_of_split hp e m n hm hn hx, he]

private lemma pMin {n b : ℕ} (hn : 2 ≤ n) (hb : n < (b + 1) ^ 2)
    (h : ∀ m ∈ Finset.Icc 2 b, ¬ m ∣ n) : n.Prime := by_contra fun hnp ↦
  h _ (Finset.mem_Icc.mpr ⟨(Nat.minFac_prime (by omega)).two_le,
    by nlinarith [Nat.minFac_sq_le_self (by omega) hnp]⟩) (Nat.minFac_dvd n)
private lemma r38_p79 : Nat.Prime 79 := pMin (b := 8) (by decide) (by decide) (by decide)
private lemma r38_p263 : Nat.Prime 263 := pMin (b := 16) (by decide) (by decide) (by decide)
private lemma r38_p433 : Nat.Prime 433 := pMin (b := 20) (by decide) (by decide) (by decide)

private noncomputable abbrev r38Pt (x y : ℚ)
    (h : y ^ 2 = x * (x + r38A) * (x + r38B) := by norm_num) : r38Q.toAffine.Point :=
  .some x y (r38_ns h)
private noncomputable def r38AQ := r38Pt 0 0
private noncomputable def r38BQ := r38Pt (-r38A) 0
private noncomputable def r38CQ := r38Pt (-r38B) 0
private noncomputable def r38RQ := r38Pt 3499905600 656193801038400
private noncomputable def r38SQ := r38Pt 28757557680 6885968428918320
private noncomputable def r38P1 := r38Pt (-22314915360 / 49) (4416220869484320 / 343)
private noncomputable def r38P2 := r38Pt 820667520 171947079457920
private noncomputable def r38P4 := r38Pt (273555840 / 169) (9801045352721280 / 2197)

private lemma r38_2mul {x₁ y₁ x₂ y₂ : ℚ} (h₁ : r38Q.toAffine.Nonsingular x₁ y₁)
    (h₂ : r38Q.toAffine.Nonsingular x₂ y₂) (hy : y₁ ≠ 0)
    (hx : ((3 * x₁ ^ 2 + 2 * (r38A + r38B) * x₁ + r38A * r38B) / (2 * y₁)) ^ 2 -
      (r38A + r38B) - 2 * x₁ = x₂)
    (hy' : -((3 * x₁ ^ 2 + 2 * (r38A + r38B) * x₁ + r38A * r38B) / (2 * y₁) *
      (x₂ - x₁) + y₁) = y₂) :
    2 • (Point.some x₁ y₁ h₁ : r38Q.toAffine.Point) = .some x₂ y₂ h₂ := by
  have hne : y₁ ≠ r38Q.toAffine.negY x₁ y₁ := fun h ↦ hy (by
    simp only [negY, r38Q_a₁, r38Q_a₃] at h; linear_combination (1 / 2 : ℚ) * h)
  have hsl : r38Q.toAffine.slope x₁ x₁ y₁ y₁ =
      (3 * x₁ ^ 2 + 2 * (r38A + r38B) * x₁ + r38A * r38B) / (2 * y₁) := by
    rw [Affine.slope_of_Y_ne rfl hne, r38Q_a₁, r38Q_a₂, r38Q_a₄, zero_mul, sub_zero,
      show y₁ - r38Q.toAffine.negY x₁ y₁ = 2 * y₁ by simp only [negY, r38Q_a₁, r38Q_a₃]; ring]
  rw [two_nsmul, Point.add_self_of_Y_ne hne, Point.some.injEq]
  refine ⟨by simp only [addX, hsl, r38Q_a₁, r38Q_a₂]; linear_combination hx, ?_⟩
  simp only [addY, addX, negAddY, negY, hsl, r38Q_a₁, r38Q_a₂, r38Q_a₃]
  rw [show ((3 * x₁ ^ 2 + 2 * (r38A + r38B) * x₁ + r38A * r38B) / (2 * y₁)) ^ 2 + 0 * _ -
      (r38A + r38B) - x₁ - x₁ = x₂ by linear_combination hx]; linear_combination hy'
private lemma r38_2SQ : 2 • r38SQ = r38RQ := r38_2mul _ _ (by norm_num) (by norm_num) (by norm_num)
private lemma r38_2RQ : 2 • r38RQ = r38AQ := r38_2mul _ _ (by norm_num) (by norm_num) (by norm_num)
private lemma r38_2tor {x : ℚ} (hns : r38Q.toAffine.Nonsingular x 0) :
    2 • (Point.some x 0 hns : r38Q.toAffine.Point) = 0 := by
  rw [two_nsmul, Point.add_self_of_Y_eq (by simp [negY])]

private lemma r38Q_torsion_equiv :
    Nonempty (ZMod 2 × ZMod 8 ≃+ AddCommGroup.torsion r38Q.toAffine.Point) := by
  obtain ⟨e1⟩ := connellDujella_torsion
  let g := (Point.addEquivVariableChange _ r38VariableChange).symm.trans
    (by rw [r38VariableChange_smul])
  have hf : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
      (x : AddCommGroup.torsion A), f x.1 ∈ AddCommGroup.torsion B := fun f x ↦
    let ⟨m, hm, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, by rw [← map_nsmul, h0, map_zero]⟩
  exact ⟨e1.symm.trans ⟨⟨fun x ↦ ⟨g x.1, hf g.toAddMonoidHom x⟩,
    fun y ↦ ⟨g.symm y.1, hf g.symm.toAddMonoidHom y⟩,
    fun _ ↦ Subtype.ext (g.symm_apply_apply _), fun _ ↦ Subtype.ext (g.apply_symm_apply _)⟩,
    fun _ _ ↦ Subtype.ext (g.map_add _ _)⟩⟩

private lemma r38_torsion_surj (T : r38Q.toAffine.Point) (hT : IsOfFinAddOrder T) :
    ∃ (a : ZMod 2) (b : ZMod 8), T = a.val • r38BQ + b.val • r38SQ := by
  have h2A : 2 • r38AQ = 0 := r38_2tor _; have h2B : 2 • r38BQ = 0 := r38_2tor _
  have h4R : 4 • r38RQ = 0 := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_nsmul, r38_2RQ, h2A]
  have h8S : 8 • r38SQ = 0 := by
    rw [show (8 : ℕ) • r38SQ = 4 • (2 • r38SQ) from by module, r38_2SQ, h4R]
  have hordR : addOrderOf r38RQ = 4 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
      (addOrderOf_dvd_of_nsmul_eq_zero h4R : addOrderOf r38RQ ∣ 2 ^ 2)
    have hnd : ¬ addOrderOf r38RQ ∣ 2 := fun hd ↦ by
      have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd; rw [r38_2RQ] at h2; simp [r38AQ] at h2
    rw [hk] at hnd ⊢; interval_cases k <;> simp_all
  obtain ⟨eQ⟩ := r38Q_torsion_equiv
  have : Finite (AddCommGroup.torsion r38Q.toAffine.Point) := Finite.of_equiv _ eQ.toEquiv
  have hm : ∀ (n : ℕ) [NeZero n] (P : r38Q.toAffine.Point) (_ : n • P = 0) (x y : ZMod n),
      (x + y).val • P = x.val • P + y.val • P := fun n _ P hP x y ↦ by
    rw [ZMod.val_add, ← add_nsmul]; conv_rhs =>
      rw [← Nat.div_add_mod (x.val + y.val) n, add_nsmul, mul_nsmul, hP, nsmul_zero, zero_add]
  let ψ : ZMod 2 × ZMod 8 →+ AddCommGroup.torsion r38Q.toAffine.Point :=
    (AddMonoidHom.mk' (fun p : ZMod 2 × ZMod 8 ↦ p.1.val • r38BQ + p.2.val • r38SQ) fun p q ↦ by
      rw [Prod.fst_add, Prod.snd_add, hm 2 r38BQ h2B, hm 8 r38SQ h8S]; abel).codRestrict _
      fun p ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨8, by decide, by
        have h8B : (8 : ℕ) • r38BQ = 0 := by
          rw [show (8 : ℕ) • r38BQ = 4 • (2 • r38BQ) from by module, h2B, nsmul_zero]
        change (8 : ℕ) • (p.1.val • r38BQ + p.2.val • r38SQ) = 0
        rw [nsmul_add, ← mul_nsmul, mul_comm p.1.val 8, mul_nsmul, h8B, nsmul_zero, zero_add,
          ← mul_nsmul, mul_comm p.2.val 8, mul_nsmul, h8S, nsmul_zero]⟩
  have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).mpr fun ⟨a, b⟩ hab ↦ by
    have h0 : a.val • r38BQ + b.val • r38SQ = 0 := congrArg Subtype.val hab
    have h2 : b.val • r38RQ = 0 := by
      have := congrArg (2 • ·) h0
      rw [nsmul_add, ← mul_nsmul, mul_comm a.val 2, mul_nsmul, h2B, nsmul_zero, zero_add,
        ← mul_nsmul, mul_comm b.val 2, mul_nsmul, r38_2SQ] at this; exact this
    have hb4 : b.val = 0 ∨ b.val = 4 := by
      have := hordR ▸ addOrderOf_dvd_of_nsmul_eq_zero h2; have := b.val_lt; omega
    have h4S : (4 : ℕ) • r38SQ = r38AQ := by
      rw [show (4 : ℕ) • r38SQ = 2 • (2 • r38SQ) from by module, r38_2SQ, r38_2RQ]
    rcases hb4 with hb0 | hb4 <;>
      rcases (by have := a.val_lt; omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
    · exact Prod.ext (ZMod.val_injective 2 ha0) (ZMod.val_injective 8 hb0)
    · rw [hb0, zero_nsmul, add_zero, ha1, one_nsmul] at h0; simp [r38BQ] at h0
    · rw [hb4, h4S, ha0, zero_nsmul, zero_add] at h0; simp [r38AQ] at h0
    · rw [hb4, h4S, ha1, one_nsmul] at h0
      have hBA : r38BQ = r38AQ := eq_neg_of_add_eq_zero_left h0 |>.trans <|
        (eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using h2A)).symm
      simp only [r38BQ, r38AQ, Point.some.injEq] at hBA; exact absurd hBA.1 (by norm_num)
  obtain ⟨⟨a, b⟩, hab⟩ :=
    ((Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, Nat.card_congr eQ.toEquiv⟩).2 ⟨T, hT⟩
  exact ⟨a, b, (congrArg Subtype.val hab).symm⟩

private lemma r38_vals {x y : ℚ} (hns : r38Q.toAffine.Nonsingular x y) (hy : y ≠ 0)
    (e0 e1 e2 e3 m0 m1 m2 m3 : ℤ) (n : ℕ) (b0 b1 b2 b3 : ZMod 2)
    (h0 : x = 2 ^ e0 * (m0 / n) := by norm_num) (h1 : x = 3 ^ e1 * (m1 / n) := by norm_num)
    (h2 : x = 17 ^ e2 * (m2 / n) := by norm_num)
    (h3 : x + r38A = 433 ^ e3 * (m3 / n) := by norm_num)
    (hm0 : m0.natAbs % 2 ≠ 0 := by norm_num) (hm1 : m1.natAbs % 3 ≠ 0 := by norm_num)
    (hm2 : m2.natAbs % 17 ≠ 0 := by norm_num) (hm3 : m3.natAbs % 433 ≠ 0 := by norm_num)
    (hn0 : n % 2 ≠ 0 := by decide) (hn1 : n % 3 ≠ 0 := by decide)
    (hn2 : n % 17 ≠ 0 := by decide) (hn3 : n % 433 ≠ 0 := by decide)
    (hb0 : (e0 : ZMod 2) = b0 := by decide) (hb1 : (e1 : ZMod 2) = b1 := by decide)
    (hb2 : (e2 : ZMod 2) = b2 := by decide) (hb3 : (e3 : ZMod 2) = b3 := by decide) :
    r38_v r38_f_zero 2 (by decide) (.some x y hns) = b0 ∧
      r38_v r38_f_zero 3 (by decide) (.some x y hns) = b1 ∧
      r38_v r38_f_zero 17 (by decide) (.some x y hns) = b2 ∧
      r38_v r38_f_negA 433 r38_p433 (.some x y hns) = b3 :=
  ⟨r38_v_split r38_f_zero 2 (by decide) hns hy e0 m0 n (by simpa) hm0 hn0 hb0,
   r38_v_split r38_f_zero 3 (by decide) hns hy e1 m1 n (by simpa) hm1 hn1 hb1,
   r38_v_split r38_f_zero 17 (by decide) hns hy e2 m2 n (by simpa) hm2 hn2 hb2,
   r38_v_split r38_f_negA 433 r38_p433 hns hy e3 m3 n (by simpa [sub_neg_eq_add]) hm3 hn3 hb3⟩

private lemma r38Q_finrank_ge_three : 3 ≤ Module.finrank ℤ r38Q.toAffine.Point := by
  let φ : Fin 3 → (r38Q.toAffine.Point →+ ZMod 2) := fun
    | 0 => r38_v r38_f_zero 2 (by decide)
    | 1 => r38_v r38_f_zero 3 (by decide) + r38_v r38_f_negA 433 r38_p433
    | 2 => r38_v r38_f_zero 17 (by decide) + r38_v r38_f_negA 433 r38_p433
  let P : Fin 3 → r38Q.toAffine.Point := fun | 0 => r38P1 | 1 => r38P2 | 2 => r38P4
  have hB0 : ∀ (p : ℕ) (hp : p.Prime) (e m : ℤ), -r38A = (p : ℚ) ^ e * (m / (1 : ℕ)) →
      m.natAbs % p ≠ 0 → (1 : ℕ) % p ≠ 0 → (e : ZMod 2) = 0 →
      r38_v r38_f_zero p hp r38BQ = 0 := fun p hp e m h hm hn he ↦ by
    rw [r38BQ, r38_v, r38_par0_neg_root r38_f_negA (by norm_num)]
    change (padicValRat p (-r38A) : ZMod 2) = 0
    rw [padicValRat_eq_of_split hp e m 1 hm hn h, he]
  have hB433 : r38_v r38_f_negA 433 r38_p433 r38BQ = 0 := by
    have hd : 3 * (-r38A) ^ 2 + 2 * r38Q.a₂ * (-r38A) + r38Q.a₄ = r38A * (r38A - r38B) := by
      simp only [r38Q_a₂, r38Q_a₄]; ring
    rw [r38BQ, r38_v, descentParityHom_evalAtRoot_self _ r38_f_negA _ _ _ (by rw [hd]; norm_num)]
    change (padicValRat 433 (3 * (-r38A) ^ 2 + 2 * r38Q.a₂ * (-r38A) + r38Q.a₄) : ZMod 2) = 0
    rw [hd, padicValRat_eq_of_split r38_p433 2 4030152983506944 1 (by decide) (by decide)
      (by norm_num)]; decide
  have hB2 := hB0 2 (by decide) 12 (-81 * 83521) (by norm_num) (by decide) (by decide) (by decide)
  have hB3 :=
    hB0 3 (by decide) 4 (-4096 * 83521) (by norm_num) (by decide) (by decide) (by decide)
  have hB17 := hB0 17 (by decide) 4 (-4096 * 81) (by norm_num) (by decide) (by decide) (by decide)
  have hS := r38_vals (r38_ns (x := 28757557680) (y := 6885968428918320) (by norm_num))
    (by norm_num) 4 1 3 1 1797347355 9585852560 5853360 130410672 1 0 1 1 1
  refine le_finrank_of_parity_hom_of_torsion r38Q φ P (fun i T hT ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨a, b, rfl⟩ := r38_torsion_surj T hT; rw [map_add, map_nsmul, map_nsmul]
    fin_cases i <;> simp only [φ, r38SQ, AddMonoidHom.add_apply, hB2, hB3, hB17, hB433,
      hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, Fin.reduceFinMk, nsmul_eq_mul, ZMod.natCast_val,
      ZMod.cast_id', id_eq, CharTwo.add_self_eq_zero, mul_zero]
  · have hP1 := r38_vals (r38_ns (x := -22314915360 / 49) (y := 4416220869484320 / 343)
      (by norm_num)) (by norm_num) 5 2 2 0 (-697341105) (-2479435040) (-77214240)
      1335487986144 49 1 0 0 0
    have hP2 := r38_vals (r38_ns (x := 820667520) (y := 171947079457920) (by norm_num))
      (by norm_num) 7 2 3 0 6411465 91185280 167040 28530930816 1 1 0 1 0
    have hP4 := r38_vals (r38_ns (x := 273555840 / 169) (y := 9801045352721280 / 2197)
      (by norm_num)) (by norm_num) 7 1 3 0 2137155 91185280 55680 4683308052864 169 1 1 1 0
    have e0 := hv 0; have e1 := hv 1; have e2 := hv 2
    simp only [Fin.sum_univ_three, φ, P, r38P1, r38P2, r38P4, AddMonoidHom.add_apply, hP1.1,
      hP1.2.1, hP1.2.2.1, hP1.2.2.2, hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2, hP4.1, hP4.2.1,
      hP4.2.2.1, hP4.2.2.2] at e0 e1 e2
    have hv2 : v 2 = 0 := by linear_combination e1
    have hv1 : v 1 = 0 := by linear_combination e2 - hv2
    have hv0 : v 0 = 0 := by linear_combination e0 - hv1 - hv2
    ext i; fin_cases i <;> assumption

private def r38_powIf (p : ℕ) (b : Bool) : ℕ := if b then p else 1
private lemma r38_odd_fac_eq {a b p : ℕ} (h : Odd (a.factorization p) ↔ Odd (b.factorization p)) :
    decide (Odd (a.factorization p)) = decide (Odd (b.factorization p)) := by simp [h]

private lemma peel_primes : ∀ (ps : List ℕ) {n : ℕ}, 0 < n → ps.Nodup →
    (∀ p ∈ ps, p.Prime) → (∀ p, p.Prime → p ∉ ps → Even (n.factorization p)) →
    ∃ z : ℕ, n = (ps.map fun p ↦ r38_powIf p (decide (Odd (n.factorization p)))).prod * z ^ 2
  | [], _, _, _, _, hev =>
    let ⟨z, hz⟩ := Nat.isSquare_iff_even_factorization.mpr fun p hp ↦ hev p hp (by simp)
    ⟨z, by simp [hz, sq]⟩
  | p :: ps, n, hn, hnd, hpr, hev => by
    rw [List.nodup_cons] at hnd; have hp := hpr p List.mem_cons_self
    have hpr' : ∀ q ∈ ps, q.Prime := fun q hq ↦ hpr q (List.mem_cons_of_mem p hq)
    by_cases hodd : Odd (n.factorization p)
    · have hpd : p ∣ n := by_contra fun h ↦
        Nat.not_odd_zero (Nat.factorization_eq_zero_of_not_dvd h ▸ hodd)
      set m := n / p; have hm_eq : n = p * m := (Nat.mul_div_cancel' hpd).symm
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
      have hm_fac : ∀ q, m.factorization q = n.factorization q - (if p = q then 1 else 0) :=
        fun q ↦ by
          have h1 := congrArg (fun k : ℕ ↦ k.factorization q) hm_eq
          rw [Nat.factorization_mul hp.ne_zero hm_pos.ne', hp.factorization] at h1
          simp only [Finsupp.add_apply, Finsupp.single_apply] at h1; omega
      obtain ⟨z, hz⟩ := peel_primes ps hm_pos hnd.2 hpr' fun q hq hnin ↦ by
        rw [hm_fac q]; split_ifs with hqp
        · subst hqp; rw [Nat.even_iff]; rw [Nat.odd_iff] at hodd
          have := hp.factorization_pos_of_dvd hn.ne' hpd; omega
        · exact hev q hq (by simp [Ne.symm hqp, hnin])
      have hmap : (ps.map fun q ↦ r38_powIf q (decide (Odd (m.factorization q)))) =
          ps.map fun q ↦ r38_powIf q (decide (Odd (n.factorization q))) :=
        List.map_congr_left fun q hq ↦ by simp [hm_fac q, show p ≠ q from fun h ↦ hnd.1 (h ▸ hq)]
      exact ⟨z, by rw [List.map_cons, List.prod_cons, show r38_powIf p (decide _) = p from by
        simp [r38_powIf, hodd], ← hmap, mul_assoc]; exact hm_eq.trans (congrArg (p * ·) hz)⟩
    · obtain ⟨z, hz⟩ := peel_primes ps hn hnd.2 hpr' fun q hq hnin ↦
        if hqp : q = p then hqp ▸ Nat.not_odd_iff_even.mp hodd else hev q hq (by simp [hqp, hnin])
      exact ⟨z, by rw [List.map_cons, List.prod_cons, show r38_powIf p (decide _) = 1 from by
        simp [r38_powIf, hodd], one_mul]; exact hz⟩

private lemma isSquare_zmod_of_mul_sq {p : ℕ} [Fact p.Prime] {u a b : ZMod p}
    (hb : b ≠ 0) (h : u * b ^ 2 = a ^ 2) : IsSquare u := ⟨a * b⁻¹, by
  rw [← sq, mul_pow, ← h, mul_assoc, ← mul_pow,
    ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr hb), one_pow, mul_one]⟩

private lemma zmod_sq_of_mod_cong {p t f₁ fa fb u₁ ua ub z₁ za zb A B rA k : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime f₁ t) (hA : A = rA ^ 2) (hpA : ¬ p ∣ rA) (hpB : p ∣ B)
    (hfa : fa = f₁ + A * t ^ 2) (hfb : fb = f₁ + B * t ^ 2) (hf1 : f₁ = u₁ * z₁ ^ 2)
    (hfa' : fa = ua * za ^ 2) (hfb' : fb = ub * zb ^ 2)
    (hmul : ¬ p ∣ f₁ → u₁ * ub = ua * k ^ 2 ∧ ¬ p ∣ k) : IsSquare (ua : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpf1 : p ∣ f₁
  · have hpt : ¬ p ∣ t := fun ht ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpf1 ht)
    have hpza : ¬ p ∣ za := fun hza ↦ (hp.dvd_mul.mp (hA ▸ (Nat.dvd_add_right hpf1).mp
      (hfa ▸ hfa' ▸ dvd_mul_of_dvd_right (dvd_pow hza two_ne_zero) _))).elim
      (fun h1 ↦ hpA (hp.dvd_of_dvd_pow h1)) (fun h2 ↦ hpt (hp.dvd_of_dvd_pow h2))
    refine isSquare_zmod_of_mul_sq (a := (rA * t : ZMod p))
      (by rwa [Ne, ZMod.natCast_eq_zero_iff]) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) (hfa'.symm.trans hfa)
    push_cast [hA] at h1 ⊢; rw [h1, (ZMod.natCast_eq_zero_iff f₁ p).mpr hpf1, zero_add]; ring
  · obtain ⟨hk_eq, hpk⟩ := hmul hpf1
    have hpzb : ¬ p ∣ zb := fun hzb ↦ hpf1 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpB _)).mp
      (hfb ▸ hfb' ▸ dvd_mul_of_dvd_right (dvd_pow hzb two_ne_zero) _))
    refine isSquare_zmod_of_mul_sq (a := (u₁ * z₁ : ZMod p))
      (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact mt hp.dvd_mul.mp (not_or.mpr ⟨hpzb, hpk⟩)) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) hfb
    push_cast at h1; rw [(ZMod.natCast_eq_zero_iff B p).mpr hpB, zero_mul, add_zero, hf1, hfb']
      at h1
    have h2 := congrArg ((u₁ : ZMod p) * ·) h1
    have hk := congrArg (Nat.cast : ℕ → ZMod p) hk_eq; push_cast at h2 hk ⊢
    linear_combination -(zb : ZMod p) ^ 2 * hk + h2

private lemma even_fac_of_v {p n t : ℕ} (hp : p.Prime) (hn : n ≠ 0) (ht : t ≠ 0)
    (he : (padicValRat p ((n : ℚ) / (t : ℚ) ^ 2) : ZMod 2) = 0) : Even (n.factorization p) := by
  have : Fact p.Prime := ⟨hp⟩; have htq : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  rw [padicValRat.div (Nat.cast_ne_zero.mpr hn) (pow_ne_zero 2 htq), sq, padicValRat.mul htq htq,
    padicValRat.of_nat, padicValRat.of_nat, Nat.multiplicity_eq_factorization hp,
    Nat.multiplicity_eq_factorization hp, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨k, hk⟩ := he; exact Nat.even_iff.mpr (by omega)

private lemma exists_two_nsmul_r38_of_eq {W : WeierstrassCurve ℚ}
    (hW : r38VariableChange • inducedCurve connellDujellaQuad.1 connellDujellaQuad.2.1
      connellDujellaQuad.2.2.1 connellDujellaQuad.2.2.2 = W)
    {x y : ℚ} (hns : W.toAffine.Nonsingular x y)
    (hx : IsSquare x) (hxA : IsSquare (x + r38A)) (hxB : IsSquare (x + r38B)) :
    ∃ R : W.toAffine.Point, 2 • R = .some x y hns := by
  subst hW
  set E_cd := inducedCurve connellDujellaQuad.1 connellDujellaQuad.2.1
    connellDujellaQuad.2.2.1 connellDujellaQuad.2.2.2
  obtain ⟨_, _, _, _, hab, hac, had, hbc, hbd, hcd, _⟩ :=
    (isRationalDiophantineQuadruple_def _ _ _ _).mp isRationalDiophantineQuadruple_connellDujella
  have hE := inducedCurve_isElliptic_of_pairwise_ne hab hac had hbc hbd hcd
  set e := Point.addEquivVariableChange E_cd r38VariableChange; set c : ℚ := 25 / 2159388
  have hns' : E_cd.toAffine.Nonsingular (c ^ 2 * x) (c ^ 3 * y) := by
    simpa [r38VariableChange, c, Units.val_mk0] using
      (Affine.variableChange_nonsingular E_cd r38VariableChange x y).mpr hns
  obtain ⟨r0, hr0⟩ := hx; obtain ⟨r1, hr1⟩ := hxA; obtain ⟨r2, hr2⟩ := hxB
  obtain ⟨R, hR⟩ := (exists_two_nsmul_eq_some_iff hE hab hac had hbc hbd hcd hns').mpr
    ⟨⟨c * r0, by rw [hr0]; ring⟩,
     ⟨c * r1, by rw [show (connellDujellaQuad.2.1 - connellDujellaQuad.1) *
       (connellDujellaQuad.2.2.2 - connellDujellaQuad.2.2.1) = c ^ 2 * r38A from by
         rw [connellDujellaQuad_def]; dsimp only [c]; norm_num]; linear_combination c ^ 2 * hr1⟩,
     ⟨c * r2, by rw [show (connellDujellaQuad.2.2.1 - connellDujellaQuad.1) *
       (connellDujellaQuad.2.2.2 - connellDujellaQuad.2.1) = c ^ 2 * r38B from by
         rw [connellDujellaQuad_def]; dsimp only [c]; norm_num]; linear_combination c ^ 2 * hr2⟩⟩
  refine ⟨e.symm R, e.injective ?_⟩
  rw [map_nsmul, AddEquiv.apply_symm_apply, hR, Point.coe_addEquivVariableChange,
    Point.equivVariableChange_some, Point.some.injEq]
  exact ⟨by simp [r38VariableChange, c], by simp [r38VariableChange, c]⟩

private noncomputable def r38Phi : r38Q.toAffine.Point →+ Fin 5 → ZMod 2 where
  toFun P i := match i with
    | 0 => r38_s0 P | 1 => r38_v r38_f_zero 2 (by decide) P
    | 2 => r38_v r38_f_zero 17 (by decide) P | 3 => r38_v r38_f_negA 79 r38_p79 P
    | 4 => r38_v r38_f_negA 433 r38_p433 P
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' P Q := by ext i; fin_cases i <;> simp

private lemma not_dvd_powIf {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (b : Bool) :
    ¬ p ∣ r38_powIf q b := by cases b <;> simp [r38_powIf, hp.not_dvd_one, hpq]
private lemma sum_even_fac_of_mul3_sq {a b c y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b * c = y ^ 2) (p : ℕ) :
    Even (a.factorization p + b.factorization p + c.factorization p) := ⟨y.factorization p, by
  have h0 := congrArg (fun k : ℕ ↦ k.factorization p) h
  rw [Nat.factorization_mul (mul_ne_zero ha hb) hc, Nat.factorization_mul ha hb,
    Nat.factorization_pow] at h0
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, two_mul] at h0; exact h0⟩
private lemma r38_even_fac_of {a b c y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b * c = y ^ 2) {l₁ l₂ l : List ℕ}
    (hs₁ : ∀ p ∈ l₁, p ∈ l) (hs₂ : ∀ p ∈ l₂, p ∈ l)
    (hd₁ : ∀ {p : ℕ}, p.Prime → p ∣ a → p ∣ b → p ∈ l₁)
    (hd₂ : ∀ {p : ℕ}, p.Prime → p ∣ a → p ∣ c → p ∈ l₂)
    {p : ℕ} (hp : p.Prime) (hn : p ∉ l) : Even (a.factorization p) := by
  by_cases hpa : p ∣ a
  · have hb' : ¬ p ∣ b := fun hb' ↦ hn (hs₁ p (hd₁ hp hpa hb'))
    have hc' : ¬ p ∣ c := fun hc' ↦ hn (hs₂ p (hd₂ hp hpa hc'))
    have hs := sum_even_fac_of_mul3_sq ha hb hc h p
    rwa [Nat.factorization_eq_zero_of_not_dvd hb', Nat.factorization_eq_zero_of_not_dvd hc'] at hs
  · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact Even.zero
private lemma odd_iff_of_mul3_sq {a b c y p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b * c = y ^ 2) (hce : Even (c.factorization p)) :
    Odd (a.factorization p) ↔ Odd (b.factorization p) := by
  have hs := sum_even_fac_of_mul3_sq ha hb hc h p
  rw [Nat.odd_iff, Nat.odd_iff]; rw [Nat.even_iff] at hs hce; omega
private lemma dvd_step_of_coprime {m t p a k : ℕ} (hcop : Nat.Coprime m t) (hp : p.Prime)
    (ha : p ∣ m + a * t ^ 2) (hak : p ∣ m + (a + k) * t ^ 2) : p ∣ k := by
  refine (hp.dvd_mul.mp ((Nat.dvd_add_right ha).mp
    (by rw [show m + a * t ^ 2 + k * t ^ 2 = m + (a + k) * t ^ 2 by ring]
        exact hak))).resolve_right
    fun ht ↦ hp.not_dvd_one ?_
  have hpt := hp.dvd_of_dvd_pow ht
  exact hcop ▸ Nat.dvd_gcd
    ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) _)).mp ha) hpt
private lemma dvd_prime_prod_mem {p : ℕ} (hp : p.Prime) :
    ∀ {ps : List (ℕ × ℕ)}, (∀ x ∈ ps, x.1.Prime) →
      p ∣ (ps.map fun x ↦ x.1 ^ x.2).prod → p ∈ ps.map Prod.fst
  | [], _, h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | (q, k) :: ps, hpr, h => by
    rw [List.map_cons, List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hq | hrest
    · exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime (hpr _ List.mem_cons_self)).mp
        (hp.dvd_of_dvd_pow hq)).resolve_left hp.ne_one))
    · exact List.mem_cons.mpr (Or.inr (dvd_prime_prod_mem hp
        (fun x hx ↦ hpr x (List.mem_cons_of_mem _ hx)) hrest))

private lemma r38_rat_cross {x y : ℚ} (hns : r38Q.toAffine.Nonsingular x y) (hx_pos : 0 < x) :
    ∃ f₁ f₂ f₃ t : ℕ, 0 < f₁ ∧ 0 < t ∧ Nat.Coprime f₁ t ∧
      f₂ = f₁ + 408 ^ 4 * t ^ 2 ∧ f₃ = f₁ + 145 ^ 4 * t ^ 2 ∧
      f₁ * f₂ * f₃ = y.num.natAbs ^ 2 ∧ x = (f₁ : ℚ) / (t : ℚ) ^ 2 ∧
      x + r38A = (f₂ : ℚ) / (t : ℚ) ^ 2 ∧ x + r38B = (f₃ : ℚ) / (t : ℚ) ^ 2 := by
  set m := x.num.natAbs; set q := x.den
  have hx_eq : x = (m : ℚ) / (q : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [← Int.cast_natCast x.num.natAbs, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx_pos.le)]
  have hy_eq : y ^ 2 = x * (x + r38A) * (x + r38B) := r38Q_eq.mp hns.left
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hcross : y.num.natAbs ^ 2 * q ^ 3 =
      y.den ^ 2 * (m * (m + 408 ^ 4 * q) * (m + 145 ^ 4 * q)) := by
    exact_mod_cast (by
      rw [← Rat.num_div_den y, hx_eq] at hy_eq; field_simp [hq0, hy0] at hy_eq
      rw [show (y.num.natAbs : ℚ) ^ 2 = (y.num : ℚ) ^ 2 by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]]
      linear_combination hy_eq : (y.num.natAbs : ℚ) ^ 2 * (q : ℚ) ^ 3 =
        (y.den : ℚ) ^ 2 * ((m : ℚ) * ((m : ℚ) + 408 ^ 4 * q) * ((m : ℚ) + 145 ^ 4 * q)))
  have hcop_add : ∀ k : ℕ, Nat.Coprime (m + k * q) q := fun k ↦ Nat.coprime_of_dvd fun p hp h1 h2 ↦
    hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd ((Nat.dvd_add_left (dvd_mul_of_dvd_right h2 _)).mp h1)
      h2)
  have hq3_eq : q ^ 3 = y.den ^ 2 := Nat.dvd_antisymm
    ((((x.reduced.mul_left (hcop_add (408 ^ 4))).mul_left (hcop_add (145 ^ 4))).symm.pow_left 3
      ).dvd_of_dvd_mul_right ⟨y.num.natAbs ^ 2, by rw [mul_comm (q ^ 3), ← hcross]⟩)
    ((y.reduced.symm.pow 2 2).dvd_of_dvd_mul_right
      ⟨m * (m + 408 ^ 4 * q) * (m + 145 ^ 4 * q), by rw [mul_comm (q ^ 3), hcross]⟩)
  obtain ⟨t, ht_eq⟩ := (Nat.isSquare_iff_even_factorization (n := q)).mpr fun p _ ↦ by
    have h32 : 3 * q.factorization p = 2 * y.den.factorization p := by
      simpa [Nat.factorization_pow] using congrArg (fun k : ℕ ↦ k.factorization p) hq3_eq
    rw [Nat.even_iff]; omega
  rw [← sq] at ht_eq; have ht_pos : 0 < t := by have := Nat.pos_of_ne_zero x.den_nz; nlinarith
  refine ⟨m, m + 408 ^ 4 * t ^ 2, m + 145 ^ 4 * t ^ 2, t,
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx_pos.ne'), ht_pos,
    Nat.coprime_of_dvd fun p hp hpm hpt ↦ hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hpm
      (show p ∣ q from ht_eq ▸ dvd_pow hpt two_ne_zero)), rfl, rfl,
    mul_left_cancel₀ (pow_ne_zero 2 y.den_nz) (by rw [← ht_eq, ← hcross, hq3_eq]; ring),
    by rw [hx_eq, ht_eq]; push_cast; rfl, ?_, ?_⟩ <;>
    (rw [hx_eq, ht_eq]; push_cast; field_simp [Nat.cast_ne_zero.mpr ht_pos.ne']; norm_num)

private lemma r38_pos_squares {f₁ f₂ f₃ t s : ℕ} (hf1 : 0 < f₁) (hcop : Nat.Coprime f₁ t)
    (hf2_def : f₂ = f₁ + 408 ^ 4 * t ^ 2) (hf3_def : f₃ = f₁ + 145 ^ 4 * t ^ 2)
    (hf_prod : f₁ * f₂ * f₃ = s ^ 2) (he2 : Even (f₁.factorization 2))
    (he17 : Even (f₁.factorization 17)) (he79 : Even (f₂.factorization 79))
    (he433 : Even (f₂.factorization 433)) :
    ∃ z₁ z₂ z₃ : ℕ, f₁ = z₁ ^ 2 ∧ f₂ = z₂ ^ 2 ∧ f₃ = z₃ ^ 2 := by
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hf2_eq_f3 : f₂ = f₃ + 27268212671 * t ^ 2 := by rw [hf2_def, hf3_def]; omega
  have hd : ∀ {a b A B p : ℕ} {ps : List (ℕ × ℕ)}, (∀ x ∈ ps, x.1.Prime) →
      a = f₁ + A * t ^ 2 → b = f₁ + B * t ^ 2 → A + (ps.map fun x ↦ x.1 ^ x.2).prod = B →
      p.Prime → p ∣ a → p ∣ b → p ∈ ps.map Prod.fst := fun hpr ha hb hAB hp hpa hpb ↦
    dvd_prime_prod_mem hp hpr <| dvd_step_of_coprime hcop hp (ha ▸ hpa) ((hAB ▸ hb) ▸ hpb)
  have hd12 : ∀ {p : ℕ}, p.Prime → p ∣ f₁ → p ∣ f₂ → p ∈ [2, 3, 17] :=
    hd (A := 0) (B := 408 ^ 4) (ps := [(2, 12), (3, 4), (17, 4)])
      (by decide) (by ring) hf2_def (by norm_num)
  have hd13 : ∀ {p : ℕ}, p.Prime → p ∣ f₁ → p ∣ f₃ → p ∈ [5, 29] :=
    hd (A := 0) (B := 145 ^ 4) (ps := [(5, 4), (29, 4)]) (by decide) (by ring) hf3_def
      (by norm_num)
  have hd23 : ∀ {p : ℕ}, p.Prime → p ∣ f₂ → p ∣ f₃ → p ∈ [7, 79, 263, 433] := fun hp h2 h3 ↦
    hd (A := 145 ^ 4) (B := 408 ^ 4) (ps := [(7, 1), (79, 1), (263, 1), (433, 2)])
      (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          first | exact r38_p79 | exact r38_p263 | exact r38_p433 | decide)
      hf3_def hf2_def (by norm_num) hp h3 h2
  have hev1 : ∀ p, p.Prime → p ∉ [2, 3, 17, 5, 29] → Even (f₁.factorization p) := fun p hp hn ↦
    r38_even_fac_of hf1.ne' hf2_ne hf3_ne hf_prod (by decide) (by decide) hd12 hd13 hp hn
  have hev2 : ∀ p, p.Prime → p ∉ [2, 3, 17, 7, 79, 263, 433] → Even (f₂.factorization p) :=
    fun p hp hn ↦ r38_even_fac_of hf2_ne hf1.ne' hf3_ne (by rw [← hf_prod]; ring) (by decide)
      (by decide) (fun hp' h2 h1 ↦ hd12 hp' h1 h2) hd23 hp hn
  have hev3 : ∀ p, p.Prime → p ∉ [5, 29, 7, 79, 263, 433] → Even (f₃.factorization p) :=
    fun p hp hn ↦ r38_even_fac_of hf3_ne hf1.ne' hf2_ne (by rw [← hf_prod]; ring) (by decide)
      (by decide) (fun hp' h3 h1 ↦ hd13 hp' h1 h3) (fun hp' h3 h2 ↦ hd23 hp' h2 h3) hp hn
  have hs12 : ∀ {p}, p.Prime → p ∉ [5, 29, 7, 79, 263, 433] →
      (Odd (f₁.factorization p) ↔ Odd (f₂.factorization p)) :=
    fun hp hn ↦ odd_iff_of_mul3_sq hf1.ne' hf2_ne hf3_ne hf_prod (hev3 _ hp hn)
  have hs13 : ∀ {p}, p.Prime → p ∉ [2, 3, 17, 7, 79, 263, 433] →
      (Odd (f₁.factorization p) ↔ Odd (f₃.factorization p)) :=
    fun hp hn ↦ odd_iff_of_mul3_sq hf1.ne' hf3_ne hf2_ne (by rw [← hf_prod]; ring) (hev2 _ hp hn)
  have hs23 : ∀ {p}, p.Prime → p ∉ [2, 3, 17, 5, 29] →
      (Odd (f₂.factorization p) ↔ Odd (f₃.factorization p)) :=
    fun hp hn ↦ odd_iff_of_mul3_sq hf2_ne hf3_ne hf1.ne' (by rw [← hf_prod]; ring) (hev1 _ hp hn)
  have hpl : ∀ l : List ℕ, (∀ q ∈ l, q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 29 ∨ q = 263) →
      ∀ p ∈ l, p.Prime := fun l hl p hp ↦ by
    rcases hl p hp with rfl | rfl | rfl | rfl | rfl <;> (first | exact r38_p263 | decide)
  have hnot_ev : ∀ {a b : ℕ}, Even a → (Odd a ↔ Odd b) → Even b := fun ha h ↦
    Nat.not_odd_iff_even.mp (h.not.mp (Nat.not_odd_iff_even.mpr ha))
  set a3 := decide (Odd (f₁.factorization 3)); set b5 := decide (Odd (f₁.factorization 5))
  set b29 := decide (Odd (f₁.factorization 29)); set c7 := decide (Odd (f₂.factorization 7))
  set c263 := decide (Odd (f₂.factorization 263))
  set u₁ := r38_powIf 3 a3 * r38_powIf 5 b5 * r38_powIf 29 b29
  set u₂ := r38_powIf 3 a3 * r38_powIf 7 c7 * r38_powIf 263 c263
  set u₃ := r38_powIf 5 b5 * r38_powIf 29 b29 * r38_powIf 7 c7 * r38_powIf 263 c263
  obtain ⟨z₁, hz₁⟩ := peel_primes [3, 5, 29] hf1 (by decide) (by decide) fun p hp hn ↦
    if h2 : p = 2 then h2 ▸ he2 else if h17 : p = 17 then h17 ▸ he17
    else hev1 p hp (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; tauto)
  obtain ⟨z₂, hz₂⟩ := peel_primes [3, 7, 263] (Nat.pos_of_ne_zero hf2_ne) (by decide)
    (hpl _ (by decide)) fun p hp hn ↦
    if h2 : p = 2 then h2 ▸ hnot_ev he2 (hs12 (by decide) (by decide))
    else if h17 : p = 17 then h17 ▸ hnot_ev he17 (hs12 (by decide) (by decide))
    else if h79 : p = 79 then h79 ▸ he79 else if h433 : p = 433 then h433 ▸ he433
    else hev2 p hp (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; tauto)
  obtain ⟨z₃, hz₃⟩ := peel_primes [5, 29, 7, 263] (Nat.pos_of_ne_zero hf3_ne) (by decide)
    (hpl _ (by decide)) fun p hp hn ↦
    if h79 : p = 79 then h79 ▸ hnot_ev he79 (hs23 r38_p79 (by decide))
    else if h433 : p = 433 then h433 ▸ hnot_ev he433 (hs23 r38_p433 (by decide))
    else hev3 p hp (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; tauto)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    at hz₁ hz₂ hz₃
  rw [← r38_odd_fac_eq (hs12 (by decide) (by decide))] at hz₂
  rw [← r38_odd_fac_eq (hs13 (by decide) (by decide)),
    ← r38_odd_fac_eq (hs13 (by decide) (by decide)),
    ← r38_odd_fac_eq (hs23 (by decide) (by decide)),
    ← r38_odd_fac_eq (hs23 r38_p263 (by decide))] at hz₃
  change f₁ = u₁ * z₁ ^ 2 at hz₁; change f₂ = u₂ * z₂ ^ 2 at hz₂; change f₃ = u₃ * z₃ ^ 2 at hz₃
  have hf_nd : ∀ {p : ℕ} {b : Bool}, b = decide (Odd (f₁.factorization p)) → ¬ p ∣ f₁ →
      r38_powIf p b = 1 := fun hb hnf ↦ by
    simp [hb, r38_powIf, Nat.factorization_eq_zero_of_not_dvd hnf]
  have h23 : ∀ (p k : ℕ), p.Prime → ¬ p ∣ 408 ^ 2 → p ∣ 145 ^ 4 →
      (¬ p ∣ f₁ → u₁ * u₃ = u₂ * k ^ 2 ∧ ¬ p ∣ k) → IsSquare (u₂ : ZMod p) :=
    fun _ _ hp hA hB hm ↦ zmod_sq_of_mod_cong hp hcop rfl hA hB hf2_def hf3_def hz₁ hz₂ hz₃ hm
  have h32 : ∀ (p k : ℕ), p.Prime → ¬ p ∣ 145 ^ 2 → p ∣ 408 ^ 4 →
      (¬ p ∣ f₁ → u₁ * u₂ = u₃ * k ^ 2 ∧ ¬ p ∣ k) → IsSquare (u₃ : ZMod p) :=
    fun _ _ hp hA hB hm ↦ zmod_sq_of_mod_cong hp hcop rfl hA hB hf3_def hf2_def hz₁ hz₃ hz₂ hm
  have h5 := h23 5 (r38_powIf 29 b29) (by decide) (by decide) (by decide) fun h ↦
    ⟨by dsimp only [u₁, u₂, u₃]; rw [hf_nd rfl h]; ring, not_dvd_powIf (by decide) (by decide) _⟩
  have h29 := h23 29 (r38_powIf 5 b5) (by decide) (by decide) (by decide) fun h ↦
    ⟨by dsimp only [u₁, u₂, u₃]; rw [hf_nd rfl h]; ring, not_dvd_powIf (by decide) (by decide) _⟩
  obtain ⟨hc7, ha3c⟩ := (by decide : ∀ a c₇ c₂ : Bool,
    IsSquare ((r38_powIf 3 a * r38_powIf 7 c₇ * r38_powIf 263 c₂ : ℕ) : ZMod 5) →
    IsSquare ((r38_powIf 3 a * r38_powIf 7 c₇ * r38_powIf 263 c₂ : ℕ) : ZMod 29) →
    c₇ = false ∧ a = c₂) a3 c7 c263 h5 h29
  have h17_eq : b5 = b29 := (by decide : ∀ b₅ b₂ c₂ : Bool,
    IsSquare ((r38_powIf 5 b₅ * r38_powIf 29 b₂ * r38_powIf 7 false *
      r38_powIf 263 c₂ : ℕ) : ZMod 17) → b₅ = b₂) b5 b29 c263 (by
    have h := h32 17 (r38_powIf 3 a3) (by decide) (by decide) (by decide) fun _ ↦
      ⟨by dsimp only [u₁, u₂, u₃]; ring, not_dvd_powIf (by decide) (by decide) _⟩
    dsimp only [u₃] at h; rwa [hc7] at h)
  have hc263 : c263 = false := (by decide : ∀ b₅ c₂ : Bool,
    IsSquare ((r38_powIf 5 b₅ * r38_powIf 29 b₅ * r38_powIf 7 false *
      r38_powIf 263 c₂ : ℕ) : ZMod 3) → c₂ = false) b5 c263 (by
    have h := h32 3 1 (by decide) (by decide) (by decide) fun h ↦
      ⟨by dsimp only [u₁, u₂, u₃]; rw [hf_nd rfl h]; ring, by decide⟩
    dsimp only [u₃] at h; rwa [← h17_eq, hc7] at h)
  have ha3 : a3 = false := ha3c.trans hc263
  have hu21 : u₂ = 1 := by dsimp only [u₂]; rw [ha3, hc7, hc263]; rfl
  have h7_u1 : IsSquare (u₁ : ZMod 7) := by
    have h7p : Nat.Prime 7 := by decide
    have : Fact (Nat.Prime 7) := ⟨h7p⟩
    have h7z3 : ¬ 7 ∣ z₃ := fun hz ↦ by
      have h7f2 : 7 ∣ f₂ := hf2_eq_f3 ▸ dvd_add (hz₃ ▸ dvd_mul_of_dvd_right
        (dvd_pow hz two_ne_zero) _) (dvd_mul_of_dvd_left (by norm_num) _)
      have h7z2 : 7 ∣ z₂ := h7p.dvd_of_dvd_pow (by rwa [hz₂, hu21, one_mul] at h7f2)
      have h7t : ¬ 7 ∣ t := fun ht ↦ h7p.not_dvd_one (hcop ▸ Nat.dvd_gcd
        ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow ht two_ne_zero) _)).mp
          (hf2_def ▸ h7f2)) ht)
      have h49 : 7 ^ 2 ∣ 27268212671 * t ^ 2 := (Nat.dvd_add_right (hz₃ ▸ dvd_mul_of_dvd_right
        (pow_dvd_pow_of_dvd hz 2) u₃)).mp (by
          rw [← hf2_eq_f3, hz₂, hu21, one_mul]; exact pow_dvd_pow_of_dvd h7z2 2)
      exact absurd (((h7p.coprime_iff_not_dvd.mpr h7t).pow 2 2).dvd_of_dvd_mul_right h49)
        (by decide)
    have h7c : (27268212671 : ZMod 7) = 0 := by
      rw [show (27268212671 : ZMod 7) = ((7 : ℕ) : ZMod 7) * 3895458953 by norm_num,
        ZMod.natCast_self, zero_mul]
    have hf23 := congrArg (Nat.cast : ℕ → ZMod 7) hf2_eq_f3
    rw [hz₂, hz₃, hu21, one_mul, show u₃ = u₁ from by
      dsimp only [u₃, u₁]; rw [ha3, hc7, hc263]; simp [r38_powIf]] at hf23
    push_cast at hf23; rw [h7c, zero_mul, add_zero] at hf23
    exact isSquare_zmod_of_mul_sq (by rwa [Ne, ZMod.natCast_eq_zero_iff]) hf23.symm
  have hb5 : b5 = false := (by decide : ∀ b₅ : Bool,
    IsSquare ((r38_powIf 3 false * r38_powIf 5 b₅ * r38_powIf 29 b₅ : ℕ) : ZMod 7) →
    b₅ = false) b5 (by dsimp only [u₁] at h7_u1; rwa [ha3, ← h17_eq] at h7_u1)
  have hu11 : u₁ = 1 := by dsimp only [u₁]; rw [ha3, hb5, h17_eq.symm.trans hb5]; rfl
  have hu31 : u₃ = 1 := by dsimp only [u₃]; rw [hb5, h17_eq.symm.trans hb5, hc7, hc263]; rfl
  exact ⟨z₁, z₂, z₃, by rw [hz₁, hu11, one_mul], by rw [hz₂, hu21, one_mul],
    by rw [hz₃, hu31, one_mul]⟩

private lemma r38Phi_ker_le_two_nsmul_range :
    r38Phi.ker ≤ (nsmulAddMonoidHom (α := r38Q.toAffine.Point) 2).range := by
  intro P hP
  have h0 : r38_s0 P = 0 := congrFun hP 0
  have h1 : r38_v r38_f_zero 2 (by decide) P = 0 := congrFun hP 1
  have h2 : r38_v r38_f_zero 17 (by decide) P = 0 := congrFun hP 2
  have h3 : r38_v r38_f_negA 79 r38_p79 P = 0 := congrFun hP 3
  have h4 : r38_v r38_f_negA 433 r38_p433 P = 0 := congrFun hP 4
  cases P with
  | zero => exact ⟨0, nsmul_zero 0⟩
  | @some x y hns =>
    by_cases hy0 : y = 0
    · subst hy0; have heq : x * (x + r38A) * (x + r38B) = 0 := by rw [← r38Q_eq.mp hns.left]; ring
      have hneg : ∀ {r : ℚ}, r38Q.toAffine.f.eval r = 0 → r < 0 →
          ∀ (h : r38Q.toAffine.Nonsingular r 0), r38_s0 (.some r 0 h) = 1 := fun hr0 hr h ↦
        (r38_par0_neg_root hr0 hr.ne h localSgnTwoHom (mul_zmod2_sq _)).trans
          (ite_eq_left_iff.mpr fun h' ↦ absurd hr h')
      rcases mul_eq_zero.mp heq with h12 | hxB
      · rcases mul_eq_zero.mp h12 with hx0 | hxA
        · subst hx0; exact ⟨r38RQ, r38_2RQ⟩
        · obtain rfl : x = -r38A := by linear_combination hxA
          exact absurd (hneg r38_f_negA (by norm_num) hns ▸ h0) (by decide)
      · obtain rfl : x = -r38B := by linear_combination hxB
        exact absurd (hneg (by rw [r38_eval_f]; ring) (by norm_num) hns ▸ h0) (by decide)
    · have hfx := r38_f_ne_zero hns hy0
      have hx_ne : x ≠ 0 := fun h ↦ hfx (by rw [r38_eval_f, h]; ring)
      have hx_pos : 0 < x := by_contra fun hle ↦ by
        have hs0 := descentParityHom_evalAtRoot_of_ne _ r38_f_zero localSgnTwoHom
          (mul_zmod2_sq _) hns hfx (by simpa using hx_ne)
        change r38_s0 (.some x y hns) = if x - 0 < 0 then 1 else 0 at hs0
        rw [h0, sub_zero, ite_eq_left_iff.mpr fun h ↦
          absurd (lt_of_le_of_ne (not_lt.mp hle) hx_ne) h] at hs0
        exact absurd hs0.symm (by decide)
      obtain ⟨f₁, f₂, f₃, t, hf1, ht_pos, hcop, hf2_def, hf3_def, hf_prod, hx1, hx2, hx3⟩ :=
        r38_rat_cross hns hx_pos
      have he0 : ∀ {p : ℕ} (hp : p.Prime), r38_v r38_f_zero p hp (.some x y hns) = 0 →
          Even (f₁.factorization p) := fun hp hv ↦ by
        rw [r38_v_some_eq r38_f_zero _ hp hns hy0, sub_zero, hx1] at hv
        exact even_fac_of_v hp hf1.ne' ht_pos.ne' hv
      have he1 : ∀ {p : ℕ} (hp : p.Prime), r38_v r38_f_negA p hp (.some x y hns) = 0 →
          Even (f₂.factorization p) := fun hp hv ↦ by
        rw [r38_v_some_eq r38_f_negA _ hp hns hy0, sub_neg_eq_add, hx2] at hv
        exact even_fac_of_v hp (by omega) ht_pos.ne' hv
      obtain ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃⟩ := r38_pos_squares hf1 hcop hf2_def hf3_def hf_prod
        (he0 (by decide) h1) (he0 (by decide) h2) (he1 r38_p79 h3) (he1 r38_p433 h4)
      exact exists_two_nsmul_r38_of_eq r38VariableChange_smul hns
        ⟨(z₁ : ℚ) / t, by rw [hx1, hz₁]; push_cast; ring⟩
        ⟨(z₂ : ℚ) / t, by rw [hx2, hz₂]; push_cast; ring⟩
        ⟨(z₃ : ℚ) / t, by rw [hx3, hz₃]; push_cast; ring⟩

private lemma r38Q_finrank_le_three : Module.finrank ℤ r38Q.toAffine.Point ≤ 3 := by
  have : AddGroup.FG r38Q.toAffine.Point := r38Q.toAffine.fg_point_of_numberField
  have hidx := AddSubgroup.index_range_nsmul_of_fg r38Q.toAffine.Point 2
  have : Finite r38Phi.range := Finite.of_injective _ Subtype.val_injective
  obtain ⟨eQ⟩ := r38Q_torsion_equiv
  have : Finite (AddCommGroup.torsion r38Q.toAffine.Point) := Finite.of_equiv _ eQ.toEquiv
  have : Finite (nsmulAddMonoidHom (α := r38Q.toAffine.Point) 2).ker :=
    Finite.of_injective (fun x ↦ (⟨x.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide,
      x.2⟩⟩ : AddCommGroup.torsion r38Q.toAffine.Point)) fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : AddCommGroup.torsion _ → _) h)
  let f : Fin 4 → (nsmulAddMonoidHom (α := r38Q.toAffine.Point) 2).ker := fun
    | 0 => ⟨0, nsmul_zero 0⟩ | 1 => ⟨r38AQ, r38_2tor _⟩
    | 2 => ⟨r38BQ, r38_2tor _⟩ | 3 => ⟨r38CQ, r38_2tor _⟩
  have hcard_ker : 4 ≤ Nat.card (nsmulAddMonoidHom (α := r38Q.toAffine.Point) 2).ker := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f fun i j hij ↦ by
      have h' := congrArg (Subtype.val : _ → r38Q.toAffine.Point) hij
      fin_cases i <;> fin_cases j <;>
        (first | rfl | exact absurd h' (by simp [f, r38AQ, r38BQ, r38CQ, Point.some.injEq]))
  have hphi_le : r38Phi.ker.index ≤ 32 := by
    rw [AddSubgroup.index_ker, show (32 : ℕ) = 2 ^ 5 by norm_num]
    simpa only [Nat.card_fun, Nat.card_zmod, Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : r38Phi.range → Fin 5 → ZMod 2) Subtype.val_injective
  have h2pow : 2 ^ Module.finrank ℤ r38Q.toAffine.Point * 4 ≤ 32 :=
    (Nat.mul_le_mul_left _ hcard_ker).trans (hidx.symm.trans_le
      ((AddSubgroup.index_antitone r38Phi_ker_le_two_nsmul_range).trans hphi_le))
  by_contra hlt
  have : 2 ^ 4 ≤ 2 ^ Module.finrank ℤ r38Q.toAffine.Point :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Exact Mordell–Weil rank of `r38ModelZ.baseChange ℚ`: `Module.finrank ℤ = 3`. -/
theorem r38ModelQ_finrank : Module.finrank ℤ (r38ModelZ.baseChange ℚ).toAffine.Point = 3 :=
  le_antisymm r38Q_finrank_le_three r38Q_finrank_ge_three

/-- Exact Mordell–Weil rank of the elliptic curve induced by `connellDujellaQuad`:
`Module.finrank ℤ E(ℚ) = 3` (`arXiv:2105.07293v1`, Section 5). -/
theorem connellDujella_finrank :
    Module.finrank ℤ (inducedCurve connellDujellaQuad.1 connellDujellaQuad.2.1
      connellDujellaQuad.2.2.1 connellDujellaQuad.2.2.2).toAffine.Point = 3 := by
  let g : (inducedCurve connellDujellaQuad.1 connellDujellaQuad.2.1
      connellDujellaQuad.2.2.1 connellDujellaQuad.2.2.2).toAffine.Point ≃+ r38Q.toAffine.Point :=
    (Point.addEquivVariableChange _ r38VariableChange).symm.trans (by rw [r38VariableChange_smul])
  rw [g.toIntLinearEquiv.finrank_eq]; exact r38ModelQ_finrank

end ConnellDujellaRank3

end Papers.arxiv_2105_07293

end
