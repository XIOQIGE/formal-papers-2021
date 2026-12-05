module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Lattice paths with
   infinitely many down steps -- the negative boundary model", arXiv:2108.12797 (v1),
   https://arxiv.org/abs/2108.12797. Original paper copyright (c) 2021 Helmut Prodinger, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2108_12797.DeutschPaths

/-!
# Formal Power-Series Parametrization, Laurent Bridges, and Path Generating Functions

Formal power-series and Laurent-series infrastructure for Helmut Prodinger, *Lattice paths with
infinitely many down steps -- the negative boundary model* (`arXiv:2108.12797v1`), supporting both
the kernel-method derivation on the nonnegative half-plane (Section 2) and the strip determinant
and limit formulas (Section 3):

1. **Canonical units in `PowerSeries R`**: unit wrappers `oneAddXUnit`, `oneSubXUnit`,
   `trinomXUnit`, and `oneSubXPowUnit` for $1 + X$, $1 - X$, $1 + X + X^2$, and $1 - X^k$
   ($k \ge 1$) over any commutative ring, together with low-degree coefficient stabilization upon
   dividing by $1 - X^k$.
2. **Formal substitution series $z = v / (1 + v + v^2)$**: the formal power series
   `deutschSubstSeries` (`X * (trinomXUnit R)⁻¹`), its `AlgHom` substitution operator
   `deutschSubstAlgHom`, degree-truncation congruence, injectivity of formal substitution over any
   commutative ring, and eventual-constancy convergence lemmas in the coefficientwise product
   topology (`PowerSeries.WithPiTopology`).
3. **Coercion bridges to `LaurentSeries K`**: nonvanishing of $1 - X$, $1 + X$, $1 + X + X^2$, and
   $1 - X^k$ in `LaurentSeries K` over a field `K`, compatibility of the `PowerSeries K →
   LaurentSeries K` coercion with unit inversion and integer powers, and the fraction identity
   identifying `deutschSubstSeries K` with $X / (1 + X + X^2)$ in `LaurentSeries K`.
4. **Univariate path generating functions**: formal power series `deutschNonnegGF`,
   `deutschStripGF`, and `deutschNegStripGF` packaging `deutschNonnegCount`, `deutschStripCount`,
   and `deutschNegStripCount`, together with coefficient, constant-term, ring-homomorphism `map`,
   boundary-vanishing, stabilization, and vertical-shift identities.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2108_12797`:
- **Canonical `PowerSeries` units**: `oneAddXUnit`, `oneAddXUnit_def`, `val_oneAddXUnit`,
  `constantCoeff_inv_oneAddXUnit`, `oneSubXUnit`, `oneSubXUnit_def`, `val_oneSubXUnit`,
  `constantCoeff_inv_oneSubXUnit`, `trinomXUnit`, `trinomXUnit_def`, `val_trinomXUnit`,
  `constantCoeff_inv_trinomXUnit`, `oneSubXPowUnit`, `oneSubXPowUnit_def`, `val_oneSubXPowUnit`,
  `constantCoeff_inv_oneSubXPowUnit`, `coeff_mul_inv_oneSubXPowUnit_of_lt`,
  `coeff_inv_oneSubXPowUnit_of_lt`.
- **Formal substitution $z = v / (1 + v + v^2)$ and product-topology limits**:
  `deutschSubstSeries`, `deutschSubstSeries_def`, `constantCoeff_deutschSubstSeries`,
  `hasSubst_deutschSubstSeries`, `deutschSubstSeries_mul_trinom`, `coeff_zero_deutschSubstSeries`,
  `coeff_one_deutschSubstSeries`, `coeff_two_deutschSubstSeries`, `map_deutschSubstSeries`,
  `deutschSubstAlgHom`, `deutschSubstAlgHom_def`, `deutschSubstAlgHom_apply`,
  `coeff_subst_deutschSubstSeries_congr`, `deutschSubst_injective`,
  `tendsto_of_eventually_coeff_eq`, `eventually_coeff_subst_deutschSubstSeries_eq`,
  `tendsto_subst_deutschSubstSeries_of_eventually_coeff_eq`.
- **`LaurentSeries` coercion bridges**: `laurent_one_sub_X_ne_zero`, `laurent_one_add_X_ne_zero`,
  `laurent_trinom_X_ne_zero`, `laurent_one_sub_X_pow_ne_zero`, `coe_powerSeries_unit_inv`,
  `coe_powerSeries_unit_zpow`, `coe_deutschSubstSeries`.
- **Univariate path generating functions**: `deutschNonnegGF`, `deutschNonnegGF_def`,
  `coeff_deutschNonnegGF`, `constantCoeff_deutschNonnegGF`, `map_deutschNonnegGF`,
  `deutschStripGF`, `deutschStripGF_def`, `coeff_deutschStripGF`, `constantCoeff_deutschStripGF`,
  `map_deutschStripGF`, `deutschStripGF_eq_zero_of_le_left`, `deutschStripGF_eq_zero_of_le_right`,
  `coeff_deutschStripGF_eq_coeff_deutschNonnegGF_of_lt`, `deutschNegStripGF`,
  `deutschNegStripGF_def`, `coeff_deutschNegStripGF`, `map_deutschNegStripGF`,
  `deutschNegStripGF_eq_deutschStripGF`.

## Source correspondence

Source file: `main.tex` (`arXiv:2108.12797v1`):
- Section 2 (lines 105–110, 139–142): univariate half-plane generating functions $f_j(z)$
  (`deutschNonnegGF`) and the formal substitution $z = v / (1 + v + v^2)$ (`deutschSubstSeries`,
  `deutschSubstAlgHom`, `coe_deutschSubstSeries`).
- Section 3 (lines 171–173, 211, 221, 259–295, 307–333): strip generating functions $\varphi_j(z)$
  (`deutschStripGF`), negative-boundary strip generating functions (`deutschNegStripGF`,
  `deutschNegStripGF_eq_deutschStripGF`), denominator units (`oneAddXUnit`, `oneSubXUnit`,
  `trinomXUnit`, `oneSubXPowUnit`), and $m \to \infty$ coefficient stabilization and convergence
  (`coeff_mul_inv_oneSubXPowUnit_of_lt`, `coeff_deutschStripGF_eq_coeff_deutschNonnegGF_of_lt`,
  `tendsto_subst_deutschSubstSeries_of_eventually_coeff_eq`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2108_12797

@[expose] public section

/-! ### 1. Canonical units in `PowerSeries R` -/

section Units

/-- The formal power series `1 + X` as a unit of `PowerSeries R` over a commutative ring `R`. -/
noncomputable def oneAddXUnit (R : Type*) [CommRing R] : (PowerSeries R)ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
  val_inv := PowerSeries.mul_invOfUnit (1 + PowerSeries.X) 1 (by simp)
  inv_val := PowerSeries.invOfUnit_mul (1 + PowerSeries.X) 1 (by simp)

/-- Definitional equation for `Papers.arxiv_2108_12797.oneAddXUnit`. -/
theorem oneAddXUnit_def (R : Type*) [CommRing R] :
    oneAddXUnit R =
      ⟨1 + PowerSeries.X, PowerSeries.invOfUnit (1 + PowerSeries.X) 1,
        PowerSeries.mul_invOfUnit (1 + PowerSeries.X) 1 (by simp),
        PowerSeries.invOfUnit_mul (1 + PowerSeries.X) 1 (by simp)⟩ := rfl

@[simp]
theorem val_oneAddXUnit (R : Type*) [CommRing R] :
    (oneAddXUnit R : PowerSeries R) = 1 + PowerSeries.X := rfl

@[simp]
theorem constantCoeff_inv_oneAddXUnit (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (↑(oneAddXUnit R)⁻¹ : PowerSeries R) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Units.mul_inv (oneAddXUnit R))
  simpa using h

/-- The formal power series `1 - X` as a unit of `PowerSeries R` over a commutative ring `R`. -/
noncomputable def oneSubXUnit (R : Type*) [CommRing R] : (PowerSeries R)ˣ where
  val := 1 - PowerSeries.X
  inv := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
  val_inv := PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 (by simp)
  inv_val := PowerSeries.invOfUnit_mul (1 - PowerSeries.X) 1 (by simp)

/-- Definitional equation for `Papers.arxiv_2108_12797.oneSubXUnit`. -/
theorem oneSubXUnit_def (R : Type*) [CommRing R] :
    oneSubXUnit R =
      ⟨1 - PowerSeries.X, PowerSeries.invOfUnit (1 - PowerSeries.X) 1,
        PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 (by simp),
        PowerSeries.invOfUnit_mul (1 - PowerSeries.X) 1 (by simp)⟩ := rfl

@[simp]
theorem val_oneSubXUnit (R : Type*) [CommRing R] :
    (oneSubXUnit R : PowerSeries R) = 1 - PowerSeries.X := rfl

@[simp]
theorem constantCoeff_inv_oneSubXUnit (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (↑(oneSubXUnit R)⁻¹ : PowerSeries R) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Units.mul_inv (oneSubXUnit R))
  simpa using h

/-- The trinomial `1 + X + X ^ 2` as a unit of `PowerSeries R` over a commutative ring `R`. -/
noncomputable def trinomXUnit (R : Type*) [CommRing R] : (PowerSeries R)ˣ where
  val := 1 + PowerSeries.X + PowerSeries.X ^ 2
  inv := PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1
  val_inv := PowerSeries.mul_invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1 (by simp)
  inv_val := PowerSeries.invOfUnit_mul (1 + PowerSeries.X + PowerSeries.X ^ 2) 1 (by simp)

/-- Definitional equation for `Papers.arxiv_2108_12797.trinomXUnit`. -/
theorem trinomXUnit_def (R : Type*) [CommRing R] :
    trinomXUnit R =
      ⟨1 + PowerSeries.X + PowerSeries.X ^ 2,
        PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1,
        PowerSeries.mul_invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1 (by simp),
        PowerSeries.invOfUnit_mul (1 + PowerSeries.X + PowerSeries.X ^ 2) 1 (by simp)⟩ := rfl

@[simp]
theorem val_trinomXUnit (R : Type*) [CommRing R] :
    (trinomXUnit R : PowerSeries R) = 1 + PowerSeries.X + PowerSeries.X ^ 2 := rfl

@[simp]
theorem constantCoeff_inv_trinomXUnit (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (↑(trinomXUnit R)⁻¹ : PowerSeries R) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Units.mul_inv (trinomXUnit R))
  simpa using h

/-- For `1 ≤ k`, the formal power series `1 - X ^ k` as a unit of `PowerSeries R` over a
commutative ring `R`. -/
noncomputable def oneSubXPowUnit (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries R)ˣ where
  val := 1 - PowerSeries.X ^ k
  inv := PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1
  val_inv := PowerSeries.mul_invOfUnit (1 - PowerSeries.X ^ k) 1
    (by simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)])
  inv_val := PowerSeries.invOfUnit_mul (1 - PowerSeries.X ^ k) 1
    (by simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)])

/-- Definitional equation for `Papers.arxiv_2108_12797.oneSubXPowUnit`. -/
theorem oneSubXPowUnit_def (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    oneSubXPowUnit R hk =
      ⟨1 - PowerSeries.X ^ k, PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1,
        PowerSeries.mul_invOfUnit (1 - PowerSeries.X ^ k) 1
          (by simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)]),
        PowerSeries.invOfUnit_mul (1 - PowerSeries.X ^ k) 1
          (by simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)])⟩ := rfl

@[simp]
theorem val_oneSubXPowUnit (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (oneSubXPowUnit R hk : PowerSeries R) = 1 - PowerSeries.X ^ k := rfl

@[simp]
theorem constantCoeff_inv_oneSubXPowUnit (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (↑(oneSubXPowUnit R hk)⁻¹ : PowerSeries R) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Units.mul_inv (oneSubXPowUnit R hk))
  have hk0 : k ≠ 0 := by omega
  simpa [hk0] using h

/-- Multiplying a formal power series `g` by `(1 - X ^ k)⁻¹` leaves all coefficients of degree
`d < k` unchanged. -/
theorem coeff_mul_inv_oneSubXPowUnit_of_lt {R : Type*} [CommRing R] {d k : ℕ}
    (hk : 1 ≤ k) (hdk : d < k) (g : PowerSeries R) :
    PowerSeries.coeff d (g * (↑(oneSubXPowUnit R hk)⁻¹ : PowerSeries R)) =
      PowerSeries.coeff d g := by
  let q : PowerSeries R := g * (↑(oneSubXPowUnit R hk)⁻¹ : PowerSeries R)
  have hmul : q * (1 - PowerSeries.X ^ k) = g := by
    rw [← val_oneSubXPowUnit R hk]
    exact (mul_assoc g _ _).trans (by rw [Units.inv_mul, mul_one])
  have hq : q = g + q * PowerSeries.X ^ k := by
    rw [mul_sub, mul_one, sub_eq_iff_eq_add] at hmul
    exact hmul
  change PowerSeries.coeff d q = PowerSeries.coeff d g
  rw [hq, map_add, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega), add_zero]

/-- Below degree `k`, the coefficients of `(1 - X ^ k)⁻¹` coincide with those of `1`. -/
theorem coeff_inv_oneSubXPowUnit_of_lt {R : Type*} [CommRing R] {d k : ℕ}
    (hk : 1 ≤ k) (hdk : d < k) :
    PowerSeries.coeff d (↑(oneSubXPowUnit R hk)⁻¹ : PowerSeries R) =
      if d = 0 then 1 else 0 := by
  simpa using coeff_mul_inv_oneSubXPowUnit_of_lt (R := R) hk hdk 1

end Units

/-! ### 2. Formal substitution series `deutschSubstSeries` (`z = v / (1 + v + v^2)`) -/

section Subst

/-- The formal power series `X * (1 + X + X ^ 2)⁻¹` implementing the kernel-method parameter
substitution $z = v / (1 + v + v^2)$. -/
noncomputable def deutschSubstSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.X * (↑(trinomXUnit R)⁻¹ : PowerSeries R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschSubstSeries`. -/
theorem deutschSubstSeries_def (R : Type*) [CommRing R] :
    deutschSubstSeries R = PowerSeries.X * (↑(trinomXUnit R)⁻¹ : PowerSeries R) := rfl

@[simp]
theorem constantCoeff_deutschSubstSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (deutschSubstSeries R) = 0 := by
  rw [deutschSubstSeries_def, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- `deutschSubstSeries R` has vanishing constant coefficient and therefore can be formally
substituted into any univariate power series over `R`. -/
theorem hasSubst_deutschSubstSeries (R : Type*) [CommRing R] :
    PowerSeries.HasSubst (deutschSubstSeries R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_deutschSubstSeries R)

/-- Algebraic defining relation `z * (1 + X + X ^ 2) = X` for `z = deutschSubstSeries R`. -/
@[simp]
theorem deutschSubstSeries_mul_trinom (R : Type*) [CommRing R] :
    deutschSubstSeries R * (1 + PowerSeries.X + PowerSeries.X ^ 2) = PowerSeries.X := by
  rw [deutschSubstSeries_def, ← val_trinomXUnit R, mul_assoc, Units.inv_mul, mul_one]

@[simp]
theorem coeff_zero_deutschSubstSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 0 (deutschSubstSeries R) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_deutschSubstSeries]

@[simp]
theorem coeff_one_deutschSubstSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (deutschSubstSeries R) = 1 := by
  have h := congrArg (PowerSeries.coeff 1) (deutschSubstSeries_mul_trinom R)
  rw [PowerSeries.coeff_one_X] at h
  simpa [mul_add, PowerSeries.coeff_mul_X_pow'] using h

@[simp]
theorem coeff_two_deutschSubstSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 2 (deutschSubstSeries R) = -1 := by
  have h := congrArg (PowerSeries.coeff 2) (deutschSubstSeries_mul_trinom R)
  have hX : PowerSeries.coeff 2 (PowerSeries.X : PowerSeries R) = 0 := by
    rw [PowerSeries.coeff_X, ite_eq_right (by omega)]
  rw [hX, mul_add, mul_add, mul_one, map_add, map_add,
    show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_mul_X, coeff_one_deutschSubstSeries,
    show (1 + 1 : ℕ) = 0 + 2 from rfl, PowerSeries.coeff_mul_X_pow,
    coeff_zero_deutschSubstSeries, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp]
theorem map_deutschSubstSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (deutschSubstSeries R) = deutschSubstSeries S := by
  have htrinom :
      PowerSeries.map f (1 + PowerSeries.X + PowerSeries.X ^ 2) =
        (trinomXUnit S : PowerSeries S) := by
    simp [val_trinomXUnit]
  have hmul :
      PowerSeries.map f (deutschSubstSeries R) * (trinomXUnit S : PowerSeries S) =
        deutschSubstSeries S * (trinomXUnit S : PowerSeries S) := by
    calc PowerSeries.map f (deutschSubstSeries R) * (trinomXUnit S : PowerSeries S)
        = PowerSeries.map f (deutschSubstSeries R) *
            PowerSeries.map f (1 + PowerSeries.X + PowerSeries.X ^ 2) := by rw [htrinom]
      _ = PowerSeries.map f (deutschSubstSeries R * (1 + PowerSeries.X + PowerSeries.X ^ 2)) :=
            (map_mul (PowerSeries.map f) _ _).symm
      _ = PowerSeries.X := by rw [deutschSubstSeries_mul_trinom, PowerSeries.map_X]
      _ = deutschSubstSeries S * (trinomXUnit S : PowerSeries S) := by
            rw [val_trinomXUnit, deutschSubstSeries_mul_trinom]
  have hcancel := congrArg (· * (↑(trinomXUnit S)⁻¹ : PowerSeries S)) hmul
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hcancel

/-- Formal substitution of `deutschSubstSeries R` packaged as an `R`-algebra endomorphism of
`PowerSeries R`. -/
noncomputable def deutschSubstAlgHom (R : Type*) [CommRing R] :
    PowerSeries R →ₐ[R] PowerSeries R :=
  PowerSeries.substAlgHom (hasSubst_deutschSubstSeries R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschSubstAlgHom`. -/
theorem deutschSubstAlgHom_def (R : Type*) [CommRing R] :
    deutschSubstAlgHom R = PowerSeries.substAlgHom (hasSubst_deutschSubstSeries R) := rfl

@[simp, grind =]
theorem deutschSubstAlgHom_apply {R : Type*} [CommRing R] (f : PowerSeries R) :
    deutschSubstAlgHom R f = f.subst (deutschSubstSeries R) :=
  congrFun (PowerSeries.coe_substAlgHom (hasSubst_deutschSubstSeries R)) f

private theorem coeff_deutschSubstSeries_pow_of_lt {R : Type*} [CommRing R] {d e : ℕ}
    (hde : d < e) : PowerSeries.coeff d ((deutschSubstSeries R) ^ e) = 0 := by
  rw [deutschSubstSeries_def, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

private theorem coeff_deutschSubstSeries_pow_self {R : Type*} [CommRing R] (d : ℕ) :
    PowerSeries.coeff d ((deutschSubstSeries R) ^ d) = 1 := by
  rw [deutschSubstSeries_def, mul_pow, show PowerSeries.coeff d _ =
      PowerSeries.coeff (0 + d)
        (PowerSeries.X ^ d * (↑(trinomXUnit R)⁻¹ : PowerSeries R) ^ d) by rw [zero_add],
    PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    constantCoeff_inv_trinomXUnit, one_pow]

private theorem coeff_subst_deutschSubstSeries_eq_sum {R : Type*} [CommRing R]
    (f : PowerSeries R) (d : ℕ) :
    PowerSeries.coeff d (f.subst (deutschSubstSeries R)) =
      ∑ e ∈ Finset.Iic d,
        PowerSeries.coeff e f * PowerSeries.coeff d ((deutschSubstSeries R) ^ e) := by
  rw [PowerSeries.coeff_subst' (hasSubst_deutschSubstSeries R) f d]
  simp_rw [smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ (s := Finset.Iic d) fun e he ↦ ?_
  rw [Function.mem_support] at he
  rw [Finset.mem_coe, Finset.mem_Iic]
  by_contra hnot
  exact he (by rw [coeff_deutschSubstSeries_pow_of_lt (Nat.lt_of_not_ge hnot), mul_zero])

/-- The degree-`d` coefficient of `f.subst (deutschSubstSeries R)` depends only on the coefficients
of `f` in degrees `k ≤ d`. -/
theorem coeff_subst_deutschSubstSeries_congr {R : Type*} [CommRing R] {f g : PowerSeries R}
    {d : ℕ} (h : ∀ k ≤ d, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff d (f.subst (deutschSubstSeries R)) =
      PowerSeries.coeff d (g.subst (deutschSubstSeries R)) := by
  rw [coeff_subst_deutschSubstSeries_eq_sum, coeff_subst_deutschSubstSeries_eq_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_Iic.mp hk)]

/-- Formal substitution of `deutschSubstSeries R` is injective on `PowerSeries R` over any
commutative ring `R`. -/
theorem deutschSubst_injective (R : Type*) [CommRing R] :
    Function.Injective (PowerSeries.subst (deutschSubstSeries R) :
      PowerSeries R → PowerSeries R) := by
  intro f g hfg
  have hsub : (f - g).subst (deutschSubstSeries R) = 0 := by
    rw [PowerSeries.subst_sub (hasSubst_deutschSubstSeries R), hfg, sub_self]
  suffices hzero : ∀ d : ℕ, PowerSeries.coeff d (f - g) = 0 by
    ext d; exact sub_eq_zero.mp (by simpa using hzero d)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hd := congrArg (PowerSeries.coeff d) hsub
    rw [map_zero, coeff_subst_deutschSubstSeries_eq_sum] at hd
    rw [Finset.sum_eq_single d] at hd
    · rwa [coeff_deutschSubstSeries_pow_self, mul_one] at hd
    · intro e he hed
      have hlt : e < d := lt_of_le_of_ne (Finset.mem_Iic.mp he) hed
      rw [ih e hlt, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_Iic.mpr le_rfl) hmem

open scoped PowerSeries.WithPiTopology in
/-- If each coefficient of a sequence `F : ℕ → PowerSeries R` eventually stabilizes to the
corresponding coefficient of `G`, then `F` converges to `G` in `PowerSeries.WithPiTopology`. -/
theorem tendsto_of_eventually_coeff_eq {R : Type*} [Semiring R] [TopologicalSpace R]
    {F : ℕ → PowerSeries R} {G : PowerSeries R}
    (h : ∀ k : ℕ, ∀ᶠ m in Filter.atTop, PowerSeries.coeff k (F m) = PowerSeries.coeff k G) :
    Filter.Tendsto F Filter.atTop (nhds G) :=
  (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto R F Filter.atTop G).mpr fun k ↦
    tendsto_const_nhds.congr' ((h k).mono fun _ hm ↦ hm.symm)

/-- Coefficientwise eventual stabilization of `F : ℕ → PowerSeries R` to `G` implies
coefficientwise eventual stabilization after substituting `deutschSubstSeries R`. -/
theorem eventually_coeff_subst_deutschSubstSeries_eq {R : Type*} [CommRing R]
    {F : ℕ → PowerSeries R} {G : PowerSeries R}
    (h : ∀ k : ℕ, ∀ᶠ m in Filter.atTop, PowerSeries.coeff k (F m) = PowerSeries.coeff k G) :
    ∀ d : ℕ, ∀ᶠ m in Filter.atTop,
      PowerSeries.coeff d ((F m).subst (deutschSubstSeries R)) =
        PowerSeries.coeff d (G.subst (deutschSubstSeries R)) := fun d ↦
  ((Filter.eventually_all_finset (Finset.Iic d)).mpr fun k _ ↦ h k).mono fun _ hm ↦
    coeff_subst_deutschSubstSeries_congr fun k hk ↦ hm k (Finset.mem_Iic.mpr hk)

open scoped PowerSeries.WithPiTopology in
/-- If each coefficient of `F : ℕ → PowerSeries R` eventually stabilizes to that of `G`, then
`(F m).subst (deutschSubstSeries R)` converges to `G.subst (deutschSubstSeries R)` in
`PowerSeries.WithPiTopology`. -/
theorem tendsto_subst_deutschSubstSeries_of_eventually_coeff_eq {R : Type*} [CommRing R]
    [TopologicalSpace R] {F : ℕ → PowerSeries R} {G : PowerSeries R}
    (h : ∀ k : ℕ, ∀ᶠ m in Filter.atTop, PowerSeries.coeff k (F m) = PowerSeries.coeff k G) :
    Filter.Tendsto (fun m ↦ (F m).subst (deutschSubstSeries R)) Filter.atTop
      (nhds (G.subst (deutschSubstSeries R))) :=
  tendsto_of_eventually_coeff_eq (eventually_coeff_subst_deutschSubstSeries_eq h)

end Subst

/-! ### 3. Coercion bridges to `LaurentSeries K` -/

section Laurent

private theorem coe_powerSeries_unit_ne_zero {K : Type*} [Field K] (u : (PowerSeries K)ˣ) :
    ((u : PowerSeries K) : LaurentSeries K) ≠ 0 :=
  (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ K) HahnSeries.ofPowerSeries_injective).mpr
    u.ne_zero

/-- Over a field `K`, `1 - X` is nonzero in `LaurentSeries K`. -/
theorem laurent_one_sub_X_ne_zero (K : Type*) [Field K] :
    (1 : LaurentSeries K) - ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ≠ 0 := by
  have h := coe_powerSeries_unit_ne_zero (oneSubXUnit K)
  rwa [val_oneSubXUnit, PowerSeries.coe_sub, PowerSeries.coe_one] at h

/-- Over a field `K`, `1 + X` is nonzero in `LaurentSeries K`. -/
theorem laurent_one_add_X_ne_zero (K : Type*) [Field K] :
    (1 : LaurentSeries K) + ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ≠ 0 := by
  have h := coe_powerSeries_unit_ne_zero (oneAddXUnit K)
  rwa [val_oneAddXUnit, PowerSeries.coe_add, PowerSeries.coe_one] at h

/-- Over a field `K`, `1 + X + X ^ 2` is nonzero in `LaurentSeries K`. -/
theorem laurent_trinom_X_ne_zero (K : Type*) [Field K] :
    (1 : LaurentSeries K) + ((PowerSeries.X : PowerSeries K) : LaurentSeries K) +
      ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ 2 ≠ 0 := by
  have h := coe_powerSeries_unit_ne_zero (trinomXUnit K)
  rwa [val_trinomXUnit, PowerSeries.coe_add, PowerSeries.coe_add, PowerSeries.coe_one,
    PowerSeries.coe_pow] at h

/-- Over a field `K`, `1 - X ^ k` is nonzero in `LaurentSeries K` for every `k ≥ 1`. -/
theorem laurent_one_sub_X_pow_ne_zero (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    (1 : LaurentSeries K) - ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ k ≠ 0 := by
  have h := coe_powerSeries_unit_ne_zero (oneSubXPowUnit K hk)
  rwa [val_oneSubXPowUnit, PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_pow] at h

/-- Coercing the inverse of a unit `u : (PowerSeries K)ˣ` into `LaurentSeries K` agrees with
field inversion in `LaurentSeries K`. -/
theorem coe_powerSeries_unit_inv {K : Type*} [Field K] (u : (PowerSeries K)ˣ) :
    (((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) : LaurentSeries K) =
      (((u : PowerSeries K) : LaurentSeries K))⁻¹ := by
  let φ := (HahnSeries.ofPowerSeries ℤ K).toMonoidHom
  calc (((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) : LaurentSeries K)
      = ((Units.map φ u⁻¹ : (LaurentSeries K)ˣ) : LaurentSeries K) := rfl
    _ = (((Units.map φ u)⁻¹ : (LaurentSeries K)ˣ) : LaurentSeries K) := by rw [map_inv]
    _ = (((u : PowerSeries K) : LaurentSeries K))⁻¹ := Units.val_inv_eq_inv_val _

/-- Coercing an integer power `u ^ n` of a unit `u : (PowerSeries K)ˣ` into `LaurentSeries K`
agrees with `zpow` in the field `LaurentSeries K`. -/
theorem coe_powerSeries_unit_zpow {K : Type*} [Field K] (u : (PowerSeries K)ˣ) (n : ℤ) :
    (((u ^ n : (PowerSeries K)ˣ) : PowerSeries K) : LaurentSeries K) =
      (((u : PowerSeries K) : LaurentSeries K)) ^ n := by
  let φ := (HahnSeries.ofPowerSeries ℤ K).toMonoidHom
  calc (((u ^ n : (PowerSeries K)ˣ) : PowerSeries K) : LaurentSeries K)
      = ((Units.map φ (u ^ n) : (LaurentSeries K)ˣ) : LaurentSeries K) := rfl
    _ = (((Units.map φ u ^ n : (LaurentSeries K)ˣ)) : LaurentSeries K) := by rw [map_zpow]
    _ = (((u : PowerSeries K) : LaurentSeries K)) ^ n := Units.val_zpow_eq_zpow_val _ n

/-- Inside `LaurentSeries K`, the formal substitution series `deutschSubstSeries K` equals the
fraction `X / (1 + X + X ^ 2)`. -/
theorem coe_deutschSubstSeries (K : Type*) [Field K] :
    ((deutschSubstSeries K : PowerSeries K) : LaurentSeries K) =
      ((PowerSeries.X : PowerSeries K) : LaurentSeries K) /
        (1 + ((PowerSeries.X : PowerSeries K) : LaurentSeries K) +
          ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ 2) := by
  rw [deutschSubstSeries_def, PowerSeries.coe_mul, coe_powerSeries_unit_inv, val_trinomXUnit,
    PowerSeries.coe_add, PowerSeries.coe_add, PowerSeries.coe_one, PowerSeries.coe_pow,
    div_eq_mul_inv]

end Laurent

/-! ### 4. Univariate path generating functions -/

section PathGF

/-- Univariate formal power series $\sum_{n \ge 0} \mathrm{deutschNonnegCount}(t, j, n) X^n$ over
`R` enumerating nonnegative Deutsch paths from `(0, t)` to `(n, j)`. -/
def deutschNonnegGF (R : Type*) [Semiring R] (t j : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (deutschNonnegCount t j n : R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschNonnegGF`. -/
theorem deutschNonnegGF_def (R : Type*) [Semiring R] (t j : ℕ) :
    deutschNonnegGF R t j = PowerSeries.mk fun n ↦ (deutschNonnegCount t j n : R) := rfl

@[simp, grind =]
theorem coeff_deutschNonnegGF (R : Type*) [Semiring R] (t j n : ℕ) :
    PowerSeries.coeff n (deutschNonnegGF R t j) = (deutschNonnegCount t j n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_deutschNonnegGF (R : Type*) [Semiring R] (t j : ℕ) :
    PowerSeries.constantCoeff (deutschNonnegGF R t j) = if t = j then 1 else 0 := by
  rw [deutschNonnegGF_def, PowerSeries.constantCoeff_mk, deutschNonnegCount_zero]
  split_ifs <;> simp

@[simp]
theorem map_deutschNonnegGF {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (t j : ℕ) :
    PowerSeries.map f (deutschNonnegGF R t j) = deutschNonnegGF S t j := by
  ext n; simp

/-- Univariate formal power series $\sum_{n \ge 0} \mathrm{deutschStripCount}(m, t, j, n) X^n$
over `R` enumerating Deutsch paths from `(0, t)` to `(n, j)` confined to the strip
`[0, m - 1]`. -/
def deutschStripGF (R : Type*) [Semiring R] (m t j : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (deutschStripCount m t j n : R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschStripGF`. -/
theorem deutschStripGF_def (R : Type*) [Semiring R] (m t j : ℕ) :
    deutschStripGF R m t j = PowerSeries.mk fun n ↦ (deutschStripCount m t j n : R) := rfl

@[simp, grind =]
theorem coeff_deutschStripGF (R : Type*) [Semiring R] (m t j n : ℕ) :
    PowerSeries.coeff n (deutschStripGF R m t j) = (deutschStripCount m t j n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_deutschStripGF (R : Type*) [Semiring R] (m t j : ℕ) :
    PowerSeries.constantCoeff (deutschStripGF R m t j) = if t = j ∧ t < m then 1 else 0 := by
  rw [deutschStripGF_def, PowerSeries.constantCoeff_mk, deutschStripCount_zero]
  split_ifs <;> simp

@[simp]
theorem map_deutschStripGF {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m t j : ℕ) :
    PowerSeries.map f (deutschStripGF R m t j) = deutschStripGF S m t j := by
  ext n; simp

/-- When `m ≤ t`, the starting height lies outside `[0, m - 1]`, so `deutschStripGF R m t j`
vanishes identically. -/
theorem deutschStripGF_eq_zero_of_le_left {R : Type*} [Semiring R] {m t j : ℕ} (h : m ≤ t) :
    deutschStripGF R m t j = 0 := by
  ext n; simp [deutschStripCount_eq_zero_of_le_left h]

/-- When `m ≤ j`, the target height lies outside `[0, m - 1]`, so `deutschStripGF R m t j`
vanishes identically. -/
theorem deutschStripGF_eq_zero_of_le_right {R : Type*} [Semiring R] {m t j : ℕ} (h : m ≤ j) :
    deutschStripGF R m t j = 0 := by
  ext n; simp [deutschStripCount_eq_zero_of_le_right h]

/-- For `t + n < m`, the `n`-th coefficient of `deutschStripGF R m t j` coincides with the `n`-th
coefficient of `deutschNonnegGF R t j`. -/
theorem coeff_deutschStripGF_eq_coeff_deutschNonnegGF_of_lt {R : Type*} [Semiring R]
    {m t j n : ℕ} (h : t + n < m) :
    PowerSeries.coeff n (deutschStripGF R m t j) =
      PowerSeries.coeff n (deutschNonnegGF R t j) := by
  simp [deutschStripCount_eq_deutschNonnegCount_of_lt h]

/-- Univariate formal power series $\sum_{n \ge 0} \mathrm{deutschNegStripCount}(t, h, i, n) X^n$
over `R` enumerating Deutsch paths from `(0, 0)` to `(n, i)` confined to the negative-boundary
strip `[-t, h]`. -/
def deutschNegStripGF (R : Type*) [Semiring R] (t h : ℕ) (i : ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (deutschNegStripCount t h i n : R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschNegStripGF`. -/
theorem deutschNegStripGF_def (R : Type*) [Semiring R] (t h : ℕ) (i : ℤ) :
    deutschNegStripGF R t h i = PowerSeries.mk fun n ↦ (deutschNegStripCount t h i n : R) := rfl

@[simp, grind =]
theorem coeff_deutschNegStripGF (R : Type*) [Semiring R] (t h : ℕ) (i : ℤ) (n : ℕ) :
    PowerSeries.coeff n (deutschNegStripGF R t h i) = (deutschNegStripCount t h i n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem map_deutschNegStripGF {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (t h : ℕ)
    (i : ℤ) :
    PowerSeries.map f (deutschNegStripGF R t h i) = deutschNegStripGF S t h i := by
  ext n; simp

/-- Vertical shift identity identifying `deutschNegStripGF R t h i` (for `-t ≤ i ≤ h`) with the
shifted strip generating function `deutschStripGF R (h + t + 1) t (i + t).toNat`. -/
theorem deutschNegStripGF_eq_deutschStripGF {R : Type*} [Semiring R] {t h : ℕ} {i : ℤ}
    (hi1 : -(t : ℤ) ≤ i) (hi2 : i ≤ (h : ℤ)) :
    deutschNegStripGF R t h i = deutschStripGF R (h + t + 1) t (i + t).toNat := by
  ext n
  simp [deutschNegStripCount_eq_deutschStripCount n hi1 hi2]

end PathGF

end

end Papers.arxiv_2108_12797
