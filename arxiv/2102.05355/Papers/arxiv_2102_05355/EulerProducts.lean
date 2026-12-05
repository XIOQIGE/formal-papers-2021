module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ulas, "Some observations and
   speculations on partitions into $d$-th powers", arXiv:2102.05355,
   https://arxiv.org/abs/2102.05355, DOI: https://doi.org/10.1017/S0004972721000034. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05355.Defs

/-!
# Formal Generating Series and Euler Products for Restricted $d$-th Power Partitions

Formalization of the generating functions $\mathcal{A}_{p_1, p_2}(X)$,
$\mathcal{B}_{p_1, p_2}(X)$, $\mathcal{C}_{p_1, p_2}(X)$, and $\mathcal{D}_{p_2}(X)$, together
with their finite-cutoff and infinite Euler products in `PowerSeries.WithPiTopology`, from
Section 2 of Maciej Ulas's paper on partitions into $d$-th powers.

## Main declarations

- Principal unit helper: `Papers.arxiv_2102_05355.oneAddXPowUnit`,
  `Papers.arxiv_2102_05355.oneAddXPowUnit_def`,
  `Papers.arxiv_2102_05355.val_oneAddXPowUnit`.
- Generating series: `Papers.arxiv_2102_05355.powPartitionASeries`,
  `Papers.arxiv_2102_05355.powPartitionBSeries`,
  `Papers.arxiv_2102_05355.powPartitionCSeries`,
  `Papers.arxiv_2102_05355.powPartitionDSeries`,
  `Papers.arxiv_2102_05355.isUnit_powPartitionCSeries`.
- Finite-cutoff and infinite Euler products:
  `Papers.arxiv_2102_05355.coeff_powPartitionASeries_eq_coeff_prod`,
  `Papers.arxiv_2102_05355.hasProd_powPartitionASeries`,
  `Papers.arxiv_2102_05355.powPartitionASeries_eq_tprod`,
  `Papers.arxiv_2102_05355.coeff_powPartitionCSeries_eq_coeff_prod`,
  `Papers.arxiv_2102_05355.hasProd_powPartitionCSeries`,
  `Papers.arxiv_2102_05355.powPartitionCSeries_eq_tprod`,
  `Papers.arxiv_2102_05355.coeff_distinctColoredPartitionCount_eq_coeff_prod`,
  `Papers.arxiv_2102_05355.coeff_powPartitionBSeries_eq_coeff_prod_weight`,
  `Papers.arxiv_2102_05355.coeff_powPartitionBSeries_eq_coeff_prod`,
  `Papers.arxiv_2102_05355.hasProd_powPartitionBSeries`,
  `Papers.arxiv_2102_05355.powPartitionBSeries_eq_tprod`.

## Source correspondence

Source file: `main.tex` (``, lines 90–110):
- Generating series $\mathcal{A}_{p_1, p_2}(q)$ (line 91): `powPartitionASeries`,
  `coeff_powPartitionASeries_eq_coeff_prod`, `hasProd_powPartitionASeries`,
  `powPartitionASeries_eq_tprod`.
- Generating series $\mathcal{B}_{p_1, p_2}(q)$ (line 108): `powPartitionBSeries`,
  `coeff_powPartitionBSeries_eq_coeff_prod`, `hasProd_powPartitionBSeries`,
  `powPartitionBSeries_eq_tprod`.
- Generating series $\mathcal{C}_{p_1, p_2}(q)$ (line 109): `powPartitionCSeries`,
  `coeff_powPartitionCSeries_eq_coeff_prod`, `hasProd_powPartitionCSeries`,
  `powPartitionCSeries_eq_tprod`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology
open Combinatorics

namespace Papers.arxiv_2102_05355

/-! ### Arithmetic helpers and principal units -/

private lemma pow_inj_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (fun k : ℕ ↦ k ^ d) :=
  (Nat.pow_left_strictMono (by omega)).injective

private lemma pow_le_pow_iff_of_one_le {a b d : ℕ} (hd : 1 ≤ d) : a ^ d ≤ b ^ d ↔ a ≤ b :=
  (Nat.pow_left_strictMono (by omega)).le_iff_le

private lemma self_le_pow_of_one_le {k d : ℕ} (hd : 1 ≤ d) : k ≤ k ^ d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact le_trans (by simp) (Nat.pow_le_pow_right hk hd)

/-- The explicit principal unit $1 + X^m \in R\llbracket X \rrbracket^\times$ ($m \ge 1$). -/
noncomputable def oneAddXPowUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff (φ := (1 + PowerSeries.X ^ m : PowerSeries R)).mpr
    (by simp [hm])).unit

/-- Underlying formal power series of `oneAddXPowUnit R m hm`. -/
theorem oneAddXPowUnit_def (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    ((oneAddXPowUnit R m hm : (PowerSeries R)ˣ) : PowerSeries R) = 1 + PowerSeries.X ^ m :=
  (PowerSeries.isUnit_iff_constantCoeff (φ := (1 + PowerSeries.X ^ m : PowerSeries R)).mpr
    (by simp [hm])).unit_spec

/-- Coercion of `oneAddXPowUnit R m hm` to `PowerSeries R` equals `1 + X ^ m`. -/
@[simp, grind =]
theorem val_oneAddXPowUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    ((oneAddXPowUnit R m hm : (PowerSeries R)ˣ) : PowerSeries R) = 1 + PowerSeries.X ^ m :=
  oneAddXPowUnit_def R m hm

private noncomputable def subUnit (R : Type*) [CommRing R] (m : ℕ) : (PowerSeries R)ˣ :=
  PowerSeries.oneSubXPowUnit R (max m 1) (by omega)

private lemma subUnit_eq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    subUnit R m = PowerSeries.oneSubXPowUnit R m hm := by
  ext1; simp [subUnit, Nat.max_eq_left (Nat.pos_of_ne_zero hm)]

private noncomputable def addUnit (R : Type*) [CommRing R] (m : ℕ) : (PowerSeries R)ˣ :=
  oneAddXPowUnit R (max m 1) (by omega)

private lemma addUnit_eq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    addUnit R m = oneAddXPowUnit R m hm := by
  ext1; simp [addUnit, Nat.max_eq_left (Nat.pos_of_ne_zero hm)]

private lemma X_pow_dvd_oneSubXPowUnit_sub_one (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (PowerSeries.X : PowerSeries R) ^ m ∣
      ((PowerSeries.oneSubXPowUnit R m hm : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
  have h := PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) m hm (-1)
  rwa [zpow_neg_one, inv_inv] at h

private lemma X_pow_dvd_oneSubXPowUnit_inv_sub_one (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (PowerSeries.X : PowerSeries R) ^ m ∣
      (((PowerSeries.oneSubXPowUnit R m hm)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
  have h := PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) m hm 1
  rwa [zpow_one] at h

private lemma X_pow_dvd_subUnit_sub_one (R : Type*) [CommRing R] (m : ℕ) :
    (PowerSeries.X : PowerSeries R) ^ m ∣
      ((subUnit R m : (PowerSeries R)ˣ) : PowerSeries R) - 1 :=
  (pow_dvd_pow _ (Nat.le_max_left m 1)).trans (X_pow_dvd_oneSubXPowUnit_sub_one R (max m 1) _)

private lemma X_pow_dvd_oneAddXPowUnit_pow_sub_one (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0)
    (k : ℕ) : (PowerSeries.X : PowerSeries R) ^ m ∣
      (((oneAddXPowUnit R m hm) ^ k : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Units.val_mul, val_oneAddXPowUnit]
    have heq : (((oneAddXPowUnit R m hm) ^ k : (PowerSeries R)ˣ) : PowerSeries R) *
        (1 + PowerSeries.X ^ m) - 1 =
        ((((oneAddXPowUnit R m hm) ^ k : (PowerSeries R)ˣ) : PowerSeries R) - 1) *
          (1 + PowerSeries.X ^ m) + PowerSeries.X ^ m := by ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

private lemma X_pow_dvd_addUnit_sub_one (R : Type*) [CommRing R] (m : ℕ) :
    (PowerSeries.X : PowerSeries R) ^ m ∣
      ((addUnit R m : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
  have h := X_pow_dvd_oneAddXPowUnit_pow_sub_one R (max m 1) (by omega) 1
  rw [pow_one] at h; exact (pow_dvd_pow _ (Nat.le_max_left m 1)).trans h

private lemma X_pow_dvd_unit_inv_sub_one {R : Type*} [CommRing R] {u : (PowerSeries R)ˣ} {N : ℕ}
    (hu : (PowerSeries.X : PowerSeries R) ^ N ∣ (u : PowerSeries R) - 1) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
  have heq : ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) - 1 =
      -((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * ((u : PowerSeries R) - 1) := by
    have hinv : ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * (u : PowerSeries R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) - 1
        = ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) -
            ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * (u : PowerSeries R) := by rw [hinv]
      _ = -((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * ((u : PowerSeries R) - 1) := by ring
  rw [heq]; exact dvd_mul_of_dvd_right hu _

private lemma X_pow_dvd_unit_zpow_sub_one {R : Type*} [CommRing R] {u : (PowerSeries R)ˣ} {N : ℕ}
    (hu : (PowerSeries.X : PowerSeries R) ^ N ∣ (u : PowerSeries R) - 1) (c : ℤ) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ ((u ^ c : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
  have hpow : ∀ k : ℕ,
      (PowerSeries.X : PowerSeries R) ^ N ∣ ((u ^ k : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul]
      have heq : ((u ^ k : (PowerSeries R)ˣ) : PowerSeries R) * (u : PowerSeries R) - 1 =
          (((u ^ k : (PowerSeries R)ˣ) : PowerSeries R) - 1) * (u : PowerSeries R) +
            ((u : PowerSeries R) - 1) := by ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_left ih _) hu
  cases c with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow k
  | negSucc k => rw [zpow_negSucc]; exact X_pow_dvd_unit_inv_sub_one (hpow (k + 1))

private lemma X_pow_succ_dvd_iff_coeff_eq {R : Type*} [CommRing R] {f g : PowerSeries R} {n : ℕ} :
    (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣ f - g ↔
      ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g := by
  rw [PowerSeries.X_pow_dvd_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk0 := h k (Nat.lt_succ_of_le hk); rw [map_sub, sub_eq_zero] at hk0; exact hk0
  · rw [map_sub, sub_eq_zero]; exact h k (Nat.lt_succ_iff.mp hk)

private lemma X_pow_dvd_sub_self (R : Type*) [CommRing R] (N : ℕ) (f : PowerSeries R) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ f - f := by rw [sub_self]; exact dvd_zero _

private lemma X_pow_dvd_mul_sub_mul {R : Type*} [CommRing R] {f₁ g₁ f₂ g₂ : PowerSeries R} {N : ℕ}
    (h₁ : (PowerSeries.X : PowerSeries R) ^ N ∣ f₁ - g₁)
    (h₂ : (PowerSeries.X : PowerSeries R) ^ N ∣ f₂ - g₂) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ f₁ * f₂ - g₁ * g₂ := by
  have heq : f₁ * f₂ - g₁ * g₂ = (f₁ - g₁) * f₂ + g₁ * (f₂ - g₂) := by ring
  rw [heq]; exact dvd_add (dvd_mul_of_dvd_left h₁ f₂) (dvd_mul_of_dvd_right h₂ g₁)

private lemma X_pow_dvd_prod_sub_one {ι : Type*} {R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → PowerSeries R) {N : ℕ}
    (hf : ∀ i ∈ s, (PowerSeries.X : PowerSeries R) ^ N ∣ f i - 1) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ (∏ i ∈ s, f i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using X_pow_dvd_mul_sub_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasProd_of_coeff_eq_coeff_prod_range {R : Type*} [CommRing R] [TopologicalSpace R]
    (g : ℕ → PowerSeries R) (f : PowerSeries R)
    (hdvd : ∀ n k : ℕ, n ≤ k → (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣ g k - 1)
    (hcoeff : ∀ n : ℕ, PowerSeries.coeff n f = PowerSeries.coeff n (∏ k ∈ Finset.range n, g k)) :
    HasProd g f := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n; refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Finset.range n)] with s hs
  rw [hcoeff n]
  exact (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hs fun k hk ↦ by
    have hnot : k ∉ Finset.range n := (Finset.mem_sdiff.mp hk).2
    rw [Finset.mem_range, not_lt] at hnot; exact hdvd n k hnot).symm

/-! ### Formal generating series for $A_{p_1, p_2}$, $B_{p_1, p_2}$, $C_{p_1, p_2}$, $D_{p_2}$ -/

/-- Formal generating series $\mathcal{A}_{p_1, p_2}(X) = \sum_{n = 0}^\infty A_{p_1, p_2}(n) X^n$.
-/
noncomputable def powPartitionASeries (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (powPartitionA d p₁ p₂ n : R)

/-- Definitional unfolding of `powPartitionASeries`. -/
theorem powPartitionASeries_def (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) :
    powPartitionASeries R d p₁ p₂ = PowerSeries.mk fun n ↦ (powPartitionA d p₁ p₂ n : R) := rfl

/-- The `n`-th coefficient of `powPartitionASeries R d p₁ p₂` is `(powPartitionA d p₁ p₂ n : R)`. -/
@[simp, grind =]
theorem coeff_powPartitionASeries (R : Type*) [Semiring R] (d p₁ p₂ n : ℕ) :
    PowerSeries.coeff n (powPartitionASeries R d p₁ p₂) = (powPartitionA d p₁ p₂ n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `powPartitionASeries R d p₁ p₂` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_powPartitionASeries (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) :
    PowerSeries.constantCoeff (powPartitionASeries R d p₁ p₂) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powPartitionASeries,
    powPartitionA_zero, Nat.cast_one]

/-- Base change along a semiring homomorphism preserves `powPartitionASeries`. -/
@[simp]
theorem map_powPartitionASeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (d p₁ p₂ : ℕ) :
    PowerSeries.map φ (powPartitionASeries R d p₁ p₂) = powPartitionASeries S d p₁ p₂ := by
  ext n; simp

/-- Symmetry of `powPartitionASeries` in `p₁` and `p₂`. -/
theorem powPartitionASeries_comm (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) :
    powPartitionASeries R d p₁ p₂ = powPartitionASeries R d p₂ p₁ := by
  ext n; simp [powPartitionA_comm]

/-- Bridge from `powPartitionASeries` to `PowerSeries.weightedPartitionSeries`. -/
theorem powPartitionASeries_eq_weightedPartitionSeries (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) :
    powPartitionASeries R d p₁ p₂ =
      PowerSeries.weightedPartitionSeries R ({m | IsPowPartNotDvd d p₁ p₂ m}.indicator 1) := by
  ext n; rw [coeff_powPartitionASeries, PowerSeries.coeff_weightedPartitionSeries,
    powPartitionA_eq_weightedPartitionCountOn, weightedPartitionCountOn_def]; rfl

/-- Formal generating series $\mathcal{B}_{p_1, p_2}(X) = \sum_{n = 0}^\infty B_{p_1, p_2}(n) X^n$.
-/
noncomputable def powPartitionBSeries (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (powPartitionB d p₁ p₂ n : R)

/-- Definitional unfolding of `powPartitionBSeries`. -/
theorem powPartitionBSeries_def (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) :
    powPartitionBSeries R d p₁ p₂ = PowerSeries.mk fun n ↦ (powPartitionB d p₁ p₂ n : R) := rfl

/-- The `n`-th coefficient of `powPartitionBSeries R d p₁ p₂` is `(powPartitionB d p₁ p₂ n : R)`. -/
@[simp, grind =]
theorem coeff_powPartitionBSeries (R : Type*) [Semiring R] (d p₁ p₂ n : ℕ) :
    PowerSeries.coeff n (powPartitionBSeries R d p₁ p₂) = (powPartitionB d p₁ p₂ n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `powPartitionBSeries R d p₁ p₂` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_powPartitionBSeries (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) :
    PowerSeries.constantCoeff (powPartitionBSeries R d p₁ p₂) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powPartitionBSeries,
    powPartitionB_zero, Nat.cast_one]

/-- Base change along a semiring homomorphism preserves `powPartitionBSeries`. -/
@[simp]
theorem map_powPartitionBSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (d p₁ p₂ : ℕ) :
    PowerSeries.map φ (powPartitionBSeries R d p₁ p₂) = powPartitionBSeries S d p₁ p₂ := by
  ext n; simp

/-- Formal generating series $\mathcal{C}_{p_1, p_2}(X) = \sum_{n = 0}^\infty C_{p_1, p_2}(n) X^n$.
-/
noncomputable def powPartitionCSeries (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (powPartitionC d p₁ p₂ n : R)

/-- Definitional unfolding of `powPartitionCSeries`. -/
theorem powPartitionCSeries_def (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) :
    powPartitionCSeries R d p₁ p₂ = PowerSeries.mk fun n ↦ (powPartitionC d p₁ p₂ n : R) := rfl

/-- The `n`-th coefficient of `powPartitionCSeries R d p₁ p₂` is `(powPartitionC d p₁ p₂ n : R)`. -/
@[simp, grind =]
theorem coeff_powPartitionCSeries (R : Type*) [Semiring R] (d p₁ p₂ n : ℕ) :
    PowerSeries.coeff n (powPartitionCSeries R d p₁ p₂) = (powPartitionC d p₁ p₂ n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `powPartitionCSeries R d p₁ p₂` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_powPartitionCSeries (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) :
    PowerSeries.constantCoeff (powPartitionCSeries R d p₁ p₂) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powPartitionCSeries,
    powPartitionC_zero, Nat.cast_one]

/-- Base change along a semiring homomorphism preserves `powPartitionCSeries`. -/
@[simp]
theorem map_powPartitionCSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (d p₁ p₂ : ℕ) :
    PowerSeries.map φ (powPartitionCSeries R d p₁ p₂) = powPartitionCSeries S d p₁ p₂ := by
  ext n; simp

/-- Bridge from `powPartitionCSeries` to `PowerSeries.weightedPartitionSeries`. -/
theorem powPartitionCSeries_eq_weightedPartitionSeries (R : Type*) [Semiring R] (d p₁ p₂ : ℕ) :
    powPartitionCSeries R d p₁ p₂ =
      PowerSeries.weightedPartitionSeries R (powColorWeight d p₁ p₂) := by
  ext n; rw [coeff_powPartitionCSeries, PowerSeries.coeff_weightedPartitionSeries,
    powPartitionC_eq_weightedPartitionCount]

/-- Over any commutative ring `R`, `powPartitionCSeries R d p₁ p₂` is a unit. -/
theorem isUnit_powPartitionCSeries (R : Type*) [CommRing R] (d p₁ p₂ : ℕ) :
    IsUnit (powPartitionCSeries R d p₁ p₂) := by
  rw [powPartitionCSeries_eq_weightedPartitionSeries]
  exact PowerSeries.isUnit_weightedPartitionSeries R _

/-- Formal generating series $\mathcal{D}_{p_2}(X) = \sum_{n = 0}^\infty D_{p_2}(n) X^n$. -/
noncomputable def powPartitionDSeries (R : Type*) [Semiring R] (d p₂ : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (powPartitionD d p₂ n : R)

/-- Definitional unfolding of `powPartitionDSeries`. -/
theorem powPartitionDSeries_def (R : Type*) [Semiring R] (d p₂ : ℕ) :
    powPartitionDSeries R d p₂ = PowerSeries.mk fun n ↦ (powPartitionD d p₂ n : R) := rfl

/-- The `n`-th coefficient of `powPartitionDSeries R d p₂` is `(powPartitionD d p₂ n : R)`. -/
@[simp, grind =]
theorem coeff_powPartitionDSeries (R : Type*) [Semiring R] (d p₂ n : ℕ) :
    PowerSeries.coeff n (powPartitionDSeries R d p₂) = (powPartitionD d p₂ n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `powPartitionDSeries R d p₂` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_powPartitionDSeries (R : Type*) [Semiring R] (d p₂ : ℕ) :
    PowerSeries.constantCoeff (powPartitionDSeries R d p₂) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powPartitionDSeries,
    powPartitionD_zero, Nat.cast_one]

/-! ### Finite-cutoff and infinite Euler product formulas -/

private noncomputable def powMulWeight (d q m : ℕ) : ℕ := by
  classical exact if ∃ k : ℕ, 0 < k ∧ (q * k) ^ d = m then 1 else 0

private lemma powMulWeight_eq_iff {d q m : ℕ} :
    powMulWeight d q m = 1 ↔ ∃ k : ℕ, 0 < k ∧ (q * k) ^ d = m := by classical simp [powMulWeight]

private lemma powMulWeight_eq_zero_iff {d q m : ℕ} :
    powMulWeight d q m = 0 ↔ ¬ ∃ k : ℕ, 0 < k ∧ (q * k) ^ d = m := by classical simp [powMulWeight]

private noncomputable def invProdUnit (R : Type*) [CommRing R] (d q N : ℕ) : (PowerSeries R)ˣ :=
  ∏ k ∈ Finset.range N, (subUnit R ((q * (k + 1)) ^ d))⁻¹

private lemma coeff_weightedPartitionSeries_powMulWeight (R : Type*) [CommRing R]
    {d q n N : ℕ} (hd : 1 ≤ d) (hq : 0 < q) (hn : n ≤ N) :
    PowerSeries.coeff n (PowerSeries.weightedPartitionSeries R (powMulWeight d q)) =
      PowerSeries.coeff n ((invProdUnit R d q N : (PowerSeries R)ˣ) : PowerSeries R) := by
  let M : ℕ := (q * N) ^ d
  have hle_M : n ≤ M := hn.trans ((Nat.le_mul_of_pos_left N hq).trans (self_le_pow_of_one_le hd))
  rw [PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (powMulWeight d q) hle_M]
  let f : ℕ → PowerSeries R := fun m ↦
    (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ powMulWeight d q (m + 1) :
      (PowerSeries R)ˣ) : PowerSeries R)
  have hprod_eq :
      (∏ m ∈ Finset.range M, f m) = ((invProdUnit R d q N : (PowerSeries R)ˣ) : PowerSeries R) := by
    rw [invProdUnit, Units.coe_prod]
    refine (Finset.prod_bij_ne_one (fun k _ _ ↦ (q * (k + 1)) ^ d - 1) ?_ ?_ ?_ ?_).symm
    · intro k hk _; rw [Finset.mem_range] at hk ⊢
      have hkpos : 0 < (q * (k + 1)) ^ d := pow_pos (Nat.mul_pos hq (Nat.succ_pos k)) d
      have hkle : (q * (k + 1)) ^ d ≤ (q * N) ^ d :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left q (by omega)) d
      omega
    · intro k₁ _ _ k₂ _ _ h
      have hpos₁ : 0 < (q * (k₁ + 1)) ^ d := pow_pos (Nat.mul_pos hq (Nat.succ_pos k₁)) d
      have hpos₂ : 0 < (q * (k₂ + 1)) ^ d := pow_pos (Nat.mul_pos hq (Nat.succ_pos k₂)) d
      have heq : (q * (k₁ + 1)) ^ d = (q * (k₂ + 1)) ^ d := by omega
      have hk : k₁ + 1 = k₂ + 1 := Nat.mul_left_cancel hq (pow_inj_of_one_le hd heq)
      omega
    · intro m hm hm1; rw [Finset.mem_range] at hm
      have hw1 : powMulWeight d q (m + 1) = 1 := by
        by_contra h0
        have hw0 : powMulWeight d q (m + 1) = 0 := by
          classical simp only [powMulWeight] at h0 ⊢; split_ifs at h0 ⊢ <;> omega
        apply hm1; simp [f, hw0]
      obtain ⟨k, hkpos, hkeq⟩ := powMulWeight_eq_iff.mp hw1
      have hkle : q * k ≤ q * N := by
        rw [← pow_le_pow_iff_of_one_le hd, hkeq]; exact Nat.succ_le_of_lt hm
      have hkN : k ≤ N := Nat.le_of_mul_le_mul_left hkle hq
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · intro h1; apply hm1
        have hsub : (q * (k - 1 + 1)) ^ d = m + 1 := by rw [Nat.sub_add_cancel hkpos, hkeq]
        rw [subUnit_eq (pow_ne_zero d (mul_ne_zero hq.ne' (Nat.succ_ne_zero (k - 1))))] at h1
        simp only [f, hw1, pow_one]
        have heq :
            (((PowerSeries.oneSubXPowUnit R ((q * (k - 1 + 1)) ^ d)
                (pow_ne_zero d (mul_ne_zero hq.ne' (Nat.succ_ne_zero (k - 1)))))⁻¹ :
              (PowerSeries R)ˣ) : PowerSeries R) =
            (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : (PowerSeries R)ˣ) :
              PowerSeries R) := by congr 2; ext1; simp [hsub]
        rwa [← heq]
      · rw [Nat.sub_add_cancel hkpos, hkeq]; simp
    · intro k _ _
      have hw1 : powMulWeight d q ((q * (k + 1)) ^ d) = 1 :=
        powMulWeight_eq_iff.mpr ⟨k + 1, Nat.succ_pos k, rfl⟩
      have hsub : (q * (k + 1)) ^ d - 1 + 1 = (q * (k + 1)) ^ d :=
        Nat.sub_add_cancel (pow_pos (Nat.mul_pos hq (Nat.succ_pos k)) d)
      rw [subUnit_eq (pow_ne_zero d (mul_ne_zero hq.ne' (Nat.succ_ne_zero k)))]
      simp only [f, hsub, hw1, pow_one]
  exact congrArg (PowerSeries.coeff n) hprod_eq

private lemma indicator_isPowPartNotDvd_add_powMulWeight {d p₁ p₂ m : ℕ}
    (hd : 1 ≤ d) (hcop : Nat.Coprime p₁ p₂) :
    ({x | IsPowPartNotDvd d p₁ p₂ x}.indicator 1 m : ℕ) +
        powMulWeight d p₁ m + powMulWeight d p₂ m =
      powMulWeight d 1 m + powMulWeight d (p₁ * p₂) m := by
  classical
  by_cases hm : IsPowPart d m
  · obtain ⟨k, hkpos, rfl⟩ := hm
    have hnot : ¬ IsPowPartNotDvd d p₁ p₂ (k ^ d) ↔ p₁ ∣ k ∨ p₂ ∣ k := by
      rw [isPowPartNotDvd_iff_not_dvd_base hd]
      refine ⟨fun h ↦ ?_, fun hor ⟨j, _, hj, h1, h2⟩ ↦ ?_⟩
      · by_cases h1 : p₁ ∣ k
        · exact Or.inl h1
        · by_cases h2 : p₂ ∣ k
          · exact Or.inr h2
          · exact absurd ⟨k, hkpos, rfl, h1, h2⟩ h
      · obtain rfl : j = k := pow_inj_of_one_le hd hj; rcases hor with h | h <;> contradiction
    have hq : ∀ q : ℕ, 0 < q → (powMulWeight d q (k ^ d) = 1 ↔ q ∣ k) := fun q hqpos ↦ by
      rw [powMulWeight_eq_iff]
      refine ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, pow_inj_of_one_le hd hj.symm⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      have hjpos : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp [hj] at hkpos
        · exact hj0
      exact ⟨j, hjpos, by rw [hj]⟩
    have h1 : powMulWeight d 1 (k ^ d) = 1 := (hq 1 Nat.one_pos).mpr (one_dvd k)
    have h0 : ∀ q : ℕ, ¬ q ∣ k → powMulWeight d q (k ^ d) = 0 := fun q hnd ↦ by
      rw [powMulWeight_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hnd ⟨j, pow_inj_of_one_le hd hj.symm⟩
    have h12 : powMulWeight d (p₁ * p₂) (k ^ d) = 1 ↔ p₁ ∣ k ∧ p₂ ∣ k := by
      rcases Nat.eq_zero_or_pos (p₁ * p₂) with hp0 | hppos
      · rcases mul_eq_zero.mp hp0 with rfl | rfl
        · rw [powMulWeight_eq_iff]; simp only [zero_mul, zero_pow (by omega : d ≠ 0), zero_dvd_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ absurd h.symm (pow_pos hkpos d).ne',
            fun ⟨h, _⟩ ↦ absurd h hkpos.ne'⟩
        · rw [powMulWeight_eq_iff]
          simp only [mul_zero, zero_mul, zero_pow (by omega : d ≠ 0), zero_dvd_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ absurd h.symm (pow_pos hkpos d).ne',
            fun ⟨_, h⟩ ↦ absurd h hkpos.ne'⟩
      · rw [hq (p₁ * p₂) hppos]
        exact ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun ⟨h1', h2'⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h1' h2'⟩
    by_cases hp1 : p₁ ∣ k <;> by_cases hp2 : p₂ ∣ k
    · have ha : ({x | IsPowPartNotDvd d p₁ p₂ x}.indicator 1 (k ^ d) : ℕ) = 0 :=
        Set.indicator_of_notMem (hnot.mpr (Or.inl hp1)) _
      have hw1 := (hq p₁ (Nat.pos_of_dvd_of_pos hp1 hkpos)).mpr hp1
      have hw2 := (hq p₂ (Nat.pos_of_dvd_of_pos hp2 hkpos)).mpr hp2
      have hw12 := h12.mpr ⟨hp1, hp2⟩; omega
    · have ha : ({x | IsPowPartNotDvd d p₁ p₂ x}.indicator 1 (k ^ d) : ℕ) = 0 :=
        Set.indicator_of_notMem (hnot.mpr (Or.inl hp1)) _
      have hw1 := (hq p₁ (Nat.pos_of_dvd_of_pos hp1 hkpos)).mpr hp1; have hw2 := h0 p₂ hp2
      have hw12 : powMulWeight d (p₁ * p₂) (k ^ d) = 0 := by
        by_contra hne
        have : powMulWeight d (p₁ * p₂) (k ^ d) = 1 := by
          simp only [powMulWeight] at hne ⊢; split_ifs at hne ⊢ <;> omega
        exact hp2 (h12.mp this).2
      omega
    · have ha : ({x | IsPowPartNotDvd d p₁ p₂ x}.indicator 1 (k ^ d) : ℕ) = 0 :=
        Set.indicator_of_notMem (hnot.mpr (Or.inr hp2)) _
      have hw1 := h0 p₁ hp1; have hw2 := (hq p₂ (Nat.pos_of_dvd_of_pos hp2 hkpos)).mpr hp2
      have hw12 : powMulWeight d (p₁ * p₂) (k ^ d) = 0 := by
        by_contra hne
        have : powMulWeight d (p₁ * p₂) (k ^ d) = 1 := by
          simp only [powMulWeight] at hne ⊢; split_ifs at hne ⊢ <;> omega
        exact hp1 (h12.mp this).1
      omega
    · have hmem_k : k ^ d ∈ {x | IsPowPartNotDvd d p₁ p₂ x} := by
        rw [Set.mem_ofPred]; by_contra h; have hor := hnot.mp h; tauto
      have ha : ({x | IsPowPartNotDvd d p₁ p₂ x}.indicator 1 (k ^ d) : ℕ) = 1 := by
        rw [Set.indicator_of_mem hmem_k]; rfl
      have hw1 := h0 p₁ hp1; have hw2 := h0 p₂ hp2
      have hw12 : powMulWeight d (p₁ * p₂) (k ^ d) = 0 := by
        rw [powMulWeight_eq_zero_iff]; rintro ⟨j, _, hj⟩
        have hkj := pow_inj_of_one_le hd hj.symm
        exact hp1 ⟨p₂ * j, by rw [hkj, mul_assoc]⟩
      omega
  · have ha : ({x | IsPowPartNotDvd d p₁ p₂ x}.indicator 1 m : ℕ) = 0 := by
      rw [Set.indicator_of_notMem]; rintro ⟨k, hkpos, hkm, _⟩; exact hm ⟨k, hkpos, hkm⟩
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hq_zero : ∀ q : ℕ, powMulWeight d q 0 = if q = 0 then 1 else 0 := fun q ↦ by
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · simp [powMulWeight_eq_iff.mpr
            ⟨1, Nat.one_pos, by rw [mul_one, zero_pow (by omega : d ≠ 0)]⟩]
        · rw [ite_eq_right hqpos.ne', powMulWeight_eq_zero_iff]
          rintro ⟨k, hkpos, hkm⟩; exact (pow_pos (Nat.mul_pos hqpos hkpos) d).ne' hkm
      simp only [ha, hq_zero, one_ne_zero, ↓reduceIte, mul_eq_zero]
      rcases Nat.eq_zero_or_pos p₁ with rfl | hp1 <;> rcases Nat.eq_zero_or_pos p₂ with rfl | hp2
      · simp at hcop
      · simp [hp2.ne']
      · simp [hp1.ne']
      · simp [hp1.ne', hp2.ne']
    · have hq0 : ∀ q : ℕ, powMulWeight d q m = 0 := fun q ↦ by
        rw [powMulWeight_eq_zero_iff]; rintro ⟨k, hkpos, hkm⟩
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · rw [zero_mul, zero_pow (by omega : d ≠ 0)] at hkm; omega
        · exact hm ⟨q * k, Nat.mul_pos hqpos hkpos, hkm⟩
      simp [ha, hq0]

/-- **Finite-cutoff Euler product for $\mathcal{A}_{p_1, p_2}(X)$**: for `1 ≤ d`, `2 ≤ p₁`,
`2 ≤ p₂`, `Nat.Coprime p₁ p₂`, and `n ≤ N`, the `n`-th coefficient of `powPartitionASeries`
equals the `n`-th coefficient of
$\prod_{k=1}^N \frac{(1 - X^{(p_1 k)^d})(1 - X^{(p_2 k)^d})}{(1 - X^{k^d})(1 - X^{(p_1 p_2 k)^d})}$.
-/
theorem coeff_powPartitionASeries_eq_coeff_prod (R : Type*) [CommRing R]
    {d p₁ p₂ n N : ℕ} (hd : 1 ≤ d) (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂)
    (hcop : Nat.Coprime p₁ p₂) (hn : n ≤ N) :
    PowerSeries.coeff n (powPartitionASeries R d p₁ p₂) =
      PowerSeries.coeff n (∏ k ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit R ((p₁ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
            (PowerSeries.oneSubXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
            (PowerSeries.oneSubXPowUnit R ((k + 1) ^ d) (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ *
            (PowerSeries.oneSubXPowUnit R ((p₁ * p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (mul_ne_zero (by omega) (by omega))
                (Nat.succ_ne_zero k))))⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by
  let PA := powPartitionASeries R d p₁ p₂
  let P1 := PowerSeries.weightedPartitionSeries R (powMulWeight d 1)
  let P12 := PowerSeries.weightedPartitionSeries R (powMulWeight d (p₁ * p₂))
  let Pp1 := PowerSeries.weightedPartitionSeries R (powMulWeight d p₁)
  let Pp2 := PowerSeries.weightedPartitionSeries R (powMulWeight d p₂)
  have hseries_rel : PA * Pp1 * Pp2 = P1 * P12 := by
    have hadd := congrArg (PowerSeries.weightedPartitionSeries R)
      (funext fun m ↦ indicator_isPowPartNotDvd_add_powMulWeight (d := d) hd hcop (m := m))
    rwa [PowerSeries.weightedPartitionSeries_add, PowerSeries.weightedPartitionSeries_add,
      PowerSeries.weightedPartitionSeries_add,
      ← powPartitionASeries_eq_weightedPartitionSeries] at hadd
  let U1 := invProdUnit R d 1 N; let U12 := invProdUnit R d (p₁ * p₂) N
  let Up1 := invProdUnit R d p₁ N; let Up2 := invProdUnit R d p₂ N
  have hdvd_U : ∀ (q : ℕ), 0 < q →
      (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
        PowerSeries.weightedPartitionSeries R (powMulWeight d q) -
          ((invProdUnit R d q N : (PowerSeries R)ˣ) : PowerSeries R) := fun q hq ↦
    X_pow_succ_dvd_iff_coeff_eq.mpr fun j hj ↦
      coeff_weightedPartitionSeries_powMulWeight R hd hq (hj.trans hn)
  have hdvd_lhs := X_pow_dvd_mul_sub_mul
    (X_pow_dvd_mul_sub_mul (X_pow_dvd_sub_self R (n + 1) PA) (hdvd_U p₁ (by omega)))
    (hdvd_U p₂ (by omega))
  have hdvd_rhs := X_pow_dvd_mul_sub_mul (hdvd_U 1 Nat.one_pos)
    (hdvd_U (p₁ * p₂) (Nat.mul_pos (by omega) (by omega)))
  rw [hseries_rel] at hdvd_lhs
  have hdvd_mid : (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
      PA * (Up1 : PowerSeries R) * (Up2 : PowerSeries R) -
        (U1 : PowerSeries R) * (U12 : PowerSeries R) := by
    have hsub := dvd_sub hdvd_rhs hdvd_lhs
    have heq : (P1 * P12 - (U1 : PowerSeries R) * (U12 : PowerSeries R)) -
        (P1 * P12 - PA * (Up1 : PowerSeries R) * (Up2 : PowerSeries R)) =
        PA * (Up1 : PowerSeries R) * (Up2 : PowerSeries R) -
          (U1 : PowerSeries R) * (U12 : PowerSeries R) := by ring
    rwa [heq] at hsub
  let W : (PowerSeries R)ˣ := Up1⁻¹ * Up2⁻¹
  have hdvd_final : (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
      PA - (((U1 * U12 * Up1⁻¹ * Up2⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by
    have hmul := dvd_mul_of_dvd_left hdvd_mid (W : PowerSeries R)
    have hup : (Up1 : PowerSeries R) * (Up2 : PowerSeries R) * (W : PowerSeries R) = 1 := by
      rw [← Units.val_mul, ← Units.val_mul]
      have hu : Up1 * Up2 * W = 1 := by simp [W, mul_assoc]
      rw [hu, Units.val_one]
    have heq1 : (PA * (Up1 : PowerSeries R) * (Up2 : PowerSeries R) -
        (U1 : PowerSeries R) * (U12 : PowerSeries R)) * (W : PowerSeries R) =
        PA - ((U1 * U12 * Up1⁻¹ * Up2⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
      calc (PA * (Up1 : PowerSeries R) * (Up2 : PowerSeries R) -
            (U1 : PowerSeries R) * (U12 : PowerSeries R)) * (W : PowerSeries R)
          = PA * ((Up1 : PowerSeries R) * (Up2 : PowerSeries R) * (W : PowerSeries R)) -
              ((U1 * U12 * Up1⁻¹ * Up2⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
                simp only [W, Units.val_mul]; ring
        _ = PA - ((U1 * U12 * Up1⁻¹ * Up2⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
              rw [hup, mul_one]
    rwa [heq1] at hmul
  rw [X_pow_succ_dvd_iff_coeff_eq.mp hdvd_final n le_rfl]; congr 1
  have hunit_prod : U1 * U12 * Up1⁻¹ * Up2⁻¹ = ∏ k ∈ Finset.range N,
      ((PowerSeries.oneSubXPowUnit R ((p₁ * (k + 1)) ^ d)
          (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
        (PowerSeries.oneSubXPowUnit R ((p₂ * (k + 1)) ^ d)
          (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
        (PowerSeries.oneSubXPowUnit R ((k + 1) ^ d) (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ *
        (PowerSeries.oneSubXPowUnit R ((p₁ * p₂ * (k + 1)) ^ d)
          (pow_ne_zero d (mul_ne_zero (mul_ne_zero (by omega) (by omega))
            (Nat.succ_ne_zero k))))⁻¹) := by
    simp only [U1, U12, Up1, Up2, invProdUnit, ← Finset.prod_inv_distrib, inv_inv,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [subUnit_eq (pow_ne_zero d (mul_ne_zero Nat.one_ne_zero (Nat.succ_ne_zero k))),
      subUnit_eq (pow_ne_zero d (mul_ne_zero (mul_ne_zero (by omega) (by omega))
        (Nat.succ_ne_zero k))),
      subUnit_eq (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k))),
      subUnit_eq (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))]
    have hu1 : PowerSeries.oneSubXPowUnit R ((1 * (k + 1)) ^ d)
        (pow_ne_zero d (mul_ne_zero Nat.one_ne_zero (Nat.succ_ne_zero k))) =
        PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
          (pow_ne_zero d (Nat.succ_ne_zero k)) := by ext1; simp
    rw [hu1]; ac_rfl
  rw [hunit_prod, Units.coe_prod]

/-- **Euler infinite product for $\mathcal{A}_{p_1, p_2}(X)$ (`HasProd` form)** in
`PowerSeries.WithPiTopology` over any topological commutative ring `R`. -/
theorem hasProd_powPartitionASeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {d p₁ p₂ : ℕ} (hd : 1 ≤ d) (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂) (hcop : Nat.Coprime p₁ p₂) :
    HasProd
      (fun k : ℕ ↦ (((PowerSeries.oneSubXPowUnit R ((p₁ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
            (PowerSeries.oneSubXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
            (PowerSeries.oneSubXPowUnit R ((k + 1) ^ d) (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ *
            (PowerSeries.oneSubXPowUnit R ((p₁ * p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (mul_ne_zero (by omega) (by omega))
                (Nat.succ_ne_zero k))))⁻¹ : (PowerSeries R)ˣ) : PowerSeries R))
      (powPartitionASeries R d p₁ p₂) := by
  refine hasProd_of_coeff_eq_coeff_prod_range _ _ (fun n k hk ↦ ?_)
    (fun n ↦ coeff_powPartitionASeries_eq_coeff_prod R hd hp₁ hp₂ hcop le_rfl)
  have hle_k : n + 1 ≤ (k + 1) ^ d := (Nat.succ_le_succ hk).trans (self_le_pow_of_one_le hd)
  have hle_p1 : n + 1 ≤ (p₁ * (k + 1)) ^ d :=
    hle_k.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (k + 1) (by omega)) d)
  have hle_p2 : n + 1 ≤ (p₂ * (k + 1)) ^ d :=
    hle_k.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (k + 1) (by omega)) d)
  have hle_p12 : n + 1 ≤ (p₁ * p₂ * (k + 1)) ^ d :=
    hle_k.trans (Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left (k + 1) (Nat.mul_pos (by omega) (by omega))) d)
  simp only [Units.val_mul]
  simpa only [mul_one] using X_pow_dvd_mul_sub_mul (X_pow_dvd_mul_sub_mul (X_pow_dvd_mul_sub_mul
    ((pow_dvd_pow _ hle_p1).trans (X_pow_dvd_oneSubXPowUnit_sub_one R _ _))
    ((pow_dvd_pow _ hle_p2).trans (X_pow_dvd_oneSubXPowUnit_sub_one R _ _)))
    ((pow_dvd_pow _ hle_k).trans (X_pow_dvd_oneSubXPowUnit_inv_sub_one R _ _)))
    ((pow_dvd_pow _ hle_p12).trans (X_pow_dvd_oneSubXPowUnit_inv_sub_one R _ _))

/-- **Euler infinite product for $\mathcal{A}_{p_1, p_2}(X)$ (`tprod` form)** over any Hausdorff
topological commutative ring `R`. -/
theorem powPartitionASeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {d p₁ p₂ : ℕ} (hd : 1 ≤ d) (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂) (hcop : Nat.Coprime p₁ p₂) :
    powPartitionASeries R d p₁ p₂ = ∏' k : ℕ, (((PowerSeries.oneSubXPowUnit R ((p₁ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
            (PowerSeries.oneSubXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
            (PowerSeries.oneSubXPowUnit R ((k + 1) ^ d) (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ *
            (PowerSeries.oneSubXPowUnit R ((p₁ * p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (mul_ne_zero (by omega) (by omega))
                (Nat.succ_ne_zero k))))⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) :=
  (hasProd_powPartitionASeries R hd hp₁ hp₂ hcop).tprod_eq.symm

private lemma prod_range_notDvdOne_eq_prod_filter (R : Type*) [CommRing R]
    (u : ℕ → (PowerSeries R)ˣ) {d q N : ℕ} (hd : 1 ≤ d) (e : ℤ) :
    (∏ m ∈ Finset.range (N ^ d),
        (((u (m + 1)) ^ (if IsPowPartNotDvdOne d q (m + 1) then e else 0) :
          (PowerSeries R)ˣ) : PowerSeries R)) =
      ∏ k ∈ (Finset.range N).filter (fun k ↦ ¬ q ∣ (k + 1)),
        (((u ((k + 1) ^ d) ^ e : (PowerSeries R)ˣ) : PowerSeries R)) := by
  refine (Finset.prod_bij_ne_one (fun k _ _ ↦ (k + 1) ^ d - 1) ?_ ?_ ?_ ?_).symm
  · intro k hk _; have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    rw [Finset.mem_range]
    have hkpos : 0 < (k + 1) ^ d := pow_pos (Nat.succ_pos k) d
    have hkle : (k + 1) ^ d ≤ N ^ d := Nat.pow_le_pow_left (by omega) d; omega
  · intro k₁ _ _ k₂ _ _ h
    have hpos₁ : 0 < (k₁ + 1) ^ d := pow_pos (Nat.succ_pos k₁) d
    have hpos₂ : 0 < (k₂ + 1) ^ d := pow_pos (Nat.succ_pos k₂) d
    have heq : (k₁ + 1) ^ d = (k₂ + 1) ^ d := by omega
    have hk := pow_inj_of_one_le hd heq; omega
  · intro m hm hm1; rw [Finset.mem_range] at hm
    have hpred : IsPowPartNotDvdOne d q (m + 1) := by by_contra hnot; apply hm1; simp [hnot]
    obtain ⟨k, hkpos, hkeq, hnd⟩ := (isPowPartNotDvdOne_iff_not_dvd_base hd).mp hpred
    have hkle : k ≤ N := by rw [← pow_le_pow_iff_of_one_le hd, hkeq]; exact Nat.succ_le_of_lt hm
    have hkmem : k - 1 ∈ (Finset.range N).filter fun k ↦ ¬ q ∣ (k + 1) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rwa [Nat.sub_add_cancel hkpos]⟩
    refine ⟨k - 1, hkmem, ?_, ?_⟩
    · intro h1; apply hm1
      have hsub : (k - 1 + 1) ^ d = m + 1 := by rw [Nat.sub_add_cancel hkpos, hkeq]
      simp only [ite_eq_left hpred] at h1 ⊢; rwa [hsub] at h1
    · rw [Nat.sub_add_cancel hkpos, hkeq]; simp
  · intro k hk _
    have hnd : ¬ q ∣ (k + 1) := (Finset.mem_filter.mp hk).2
    have hsub : (k + 1) ^ d - 1 + 1 = (k + 1) ^ d := Nat.sub_add_cancel (pow_pos (Nat.succ_pos k) d)
    have hpred : IsPowPartNotDvdOne d q ((k + 1) ^ d) :=
      (isPowPartNotDvdOne_iff_not_dvd_base hd).mpr ⟨k + 1, Nat.succ_pos k, rfl, hnd⟩
    simp only [hsub, ite_eq_left hpred]

private lemma X_pow_succ_dvd_prod_filter_sub_prod_ratio (R : Type*) [CommRing R]
    (u : ℕ → (PowerSeries R)ˣ)
    (hu : ∀ m : ℕ, (PowerSeries.X : PowerSeries R) ^ m ∣ (u m : PowerSeries R) - 1)
    {d q n N : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) (hn : n ≤ N) (e : ℤ) :
    (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
      (∏ k ∈ (Finset.range N).filter (fun k ↦ ¬ q ∣ (k + 1)),
        (((u ((k + 1) ^ d) ^ e : (PowerSeries R)ˣ) : PowerSeries R))) -
      (∏ k ∈ Finset.range N,
        (((u ((k + 1) ^ d) ^ e * u ((q * (k + 1)) ^ d) ^ (-e) :
          (PowerSeries R)ˣ) : PowerSeries R))) := by
  let s_ndvd := (Finset.range N).filter fun k ↦ ¬ q ∣ (k + 1)
  let s_dvd := (Finset.range N).filter fun k ↦ q ∣ (k + 1)
  let s_small := (Finset.range N).filter fun k ↦ q * (k + 1) ≤ N
  let s_large := (Finset.range N).filter fun k ↦ ¬ q * (k + 1) ≤ N
  let u_num : ℕ → (PowerSeries R)ˣ := fun k ↦ u ((k + 1) ^ d) ^ e
  let u_den : ℕ → (PowerSeries R)ˣ := fun k ↦ u ((q * (k + 1)) ^ d) ^ (-e)
  have hprod_right :
      (∏ k ∈ Finset.range N, ((u_num k * u_den k : (PowerSeries R)ˣ) : PowerSeries R)) =
        (∏ k ∈ Finset.range N, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) *
          (∏ k ∈ Finset.range N, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ Units.val_mul _ _
  have hsplit_num :
      (∏ k ∈ Finset.range N, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) =
        (∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) *
          (∏ k ∈ s_ndvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) :=
    (Finset.prod_filter_mul_prod_filter_not (Finset.range N) (fun k ↦ q ∣ (k + 1)) _).symm
  have hsplit_den :
      (∏ k ∈ Finset.range N, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) =
        (∏ k ∈ s_small, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) *
          (∏ k ∈ s_large, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) :=
    (Finset.prod_filter_mul_prod_filter_not (Finset.range N) (fun k ↦ q * (k + 1) ≤ N) _).symm
  have hcancel :
      (∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) *
        (∏ k ∈ s_small, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) = 1 := by
    have hbij :
        (∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) =
          ∏ j ∈ s_small, ((u_num (q * (j + 1) - 1) : (PowerSeries R)ˣ) : PowerSeries R) := by
      refine (Finset.prod_bij (fun j _ ↦ q * (j + 1) - 1) ?_ ?_ ?_ ?_).symm
      · intro j hj; have hle : q * (j + 1) ≤ N := (Finset.mem_filter.mp hj).2
        have hpos : 0 < q * (j + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j)
        rw [Finset.mem_filter, Finset.mem_range]; refine ⟨by omega, ?_⟩
        rw [Nat.sub_add_cancel hpos]; exact dvd_mul_right q (j + 1)
      · intro j₁ _ j₂ _ h
        have hpos₁ : 0 < q * (j₁ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j₁)
        have hpos₂ : 0 < q * (j₂ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j₂)
        have heq : q * (j₁ + 1) = q * (j₂ + 1) := by omega
        have hj := Nat.mul_left_cancel (by omega : 0 < q) heq; omega
      · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; obtain ⟨j, hj⟩ := hk.2
        have hjpos : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simp at hj
          · exact hj0
        have hjN : j - 1 < N := by have : j ≤ q * j := Nat.le_mul_of_pos_left j (by omega); omega
        have hsmall : q * (j - 1 + 1) ≤ N := by rw [Nat.sub_add_cancel hjpos, ← hj]; omega
        refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hsmall⟩, ?_⟩
        rw [Nat.sub_add_cancel hjpos, ← hj]; simp
      · intro _ _; rfl
    rw [hbij, ← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun j hj ↦ ?_
    have hpos : 0 < q * (j + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j)
    rw [← Units.val_mul]
    have hu_eq : u ((q * (j + 1) - 1 + 1) ^ d) = u ((q * (j + 1)) ^ d) := by
      congr 2; exact Nat.sub_add_cancel hpos
    have hu_prod : u_num (q * (j + 1) - 1) * u_den j = 1 := by
      simp only [u_num, u_den, hu_eq, ← zpow_add, add_neg_cancel, zpow_zero]
    rw [hu_prod, Units.val_one]
  have hdvd_large :
      (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
        (∏ k ∈ s_large, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) - 1 := by
    refine X_pow_dvd_prod_sub_one s_large _ fun k hk ↦ ?_
    have hgt : N < q * (k + 1) := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
    have hle : n + 1 ≤ (q * (k + 1)) ^ d :=
      (Nat.succ_le_succ hn).trans ((Nat.succ_le_of_lt hgt).trans (self_le_pow_of_one_le hd))
    exact (pow_dvd_pow (PowerSeries.X : PowerSeries R) hle).trans
      (X_pow_dvd_unit_zpow_sub_one (hu ((q * (k + 1)) ^ d)) (-e))
  set P_ndvd := ∏ k ∈ s_ndvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)
  set P_large := ∏ k ∈ s_large, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)
  have hprod_rearr :
      (∏ k ∈ Finset.range N, ((u_num k * u_den k : (PowerSeries R)ˣ) : PowerSeries R)) =
        P_ndvd * P_large := by
    rw [hprod_right, hsplit_num, hsplit_den]
    calc ((∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) * P_ndvd) *
          ((∏ k ∈ s_small, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) * P_large)
        = ((∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) *
            (∏ k ∈ s_small, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R))) *
            (P_ndvd * P_large) := by ring
      _ = P_ndvd * P_large := by rw [hcancel, one_mul]
  rw [hprod_rearr]
  simpa using dvd_neg.mpr (X_pow_dvd_mul_sub_mul (X_pow_dvd_sub_self R (n + 1) P_ndvd) hdvd_large)

private lemma coeff_prod_notDvdOne_eq_coeff_prod_ratio (R : Type*) [CommRing R]
    (u : ℕ → (PowerSeries R)ˣ)
    (hu : ∀ m : ℕ, (PowerSeries.X : PowerSeries R) ^ m ∣ (u m : PowerSeries R) - 1)
    {d q n N : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) (hn : n ≤ N) (e : ℤ) :
    PowerSeries.coeff n
        (∏ m ∈ Finset.range (N ^ d),
          (((u (m + 1)) ^ (if IsPowPartNotDvdOne d q (m + 1) then e else 0) :
            (PowerSeries R)ˣ) : PowerSeries R)) =
      PowerSeries.coeff n
        (∏ k ∈ Finset.range N, (((u ((k + 1) ^ d) ^ e * u ((q * (k + 1)) ^ d) ^ (-e) :
            (PowerSeries R)ˣ) : PowerSeries R))) := by
  rw [prod_range_notDvdOne_eq_prod_filter R u hd e]
  exact X_pow_succ_dvd_iff_coeff_eq.mp
    (X_pow_succ_dvd_prod_filter_sub_prod_ratio R u hu hd hq hn e) n le_rfl

/-- **Finite-cutoff Euler product for $\mathcal{C}_{p_1, p_2}(X)$**: for `1 ≤ d`, `2 ≤ p₂`, and
`n ≤ N`, the `n`-th coefficient of `powPartitionCSeries` equals the `n`-th coefficient of
$\prod_{k=1}^N \left(\frac{1 - X^{(p_2 k)^d}}{1 - X^{k^d}}\right)^{p_1^d - 1}$. -/
theorem coeff_powPartitionCSeries_eq_coeff_prod (R : Type*) [CommRing R]
    {d p₁ p₂ n N : ℕ} (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) (hn : n ≤ N) :
    PowerSeries.coeff n (powPartitionCSeries R d p₁ p₂) =
      PowerSeries.coeff n (∏ k ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) ^ (p₁ ^ d - 1) *
            (PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
              (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ ^ (p₁ ^ d - 1) : (PowerSeries R)ˣ) :
          PowerSeries R)) := by
  have hle_M : n ≤ N ^ d := hn.trans (self_le_pow_of_one_le hd)
  rw [powPartitionCSeries_eq_weightedPartitionSeries,
    PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (powColorWeight d p₁ p₂) hle_M]
  have h1 := coeff_prod_notDvdOne_eq_coeff_prod_ratio R (subUnit R) (X_pow_dvd_subUnit_sub_one R)
    hd hp₂ hn (-((p₁ ^ d - 1 : ℕ) : ℤ))
  have hleft :
      (∏ m ∈ Finset.range (N ^ d),
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
            powColorWeight d p₁ p₂ (m + 1) : (PowerSeries R)ˣ) : PowerSeries R)) =
        ∏ m ∈ Finset.range (N ^ d),
          (((subUnit R (m + 1)) ^
              (if IsPowPartNotDvdOne d p₂ (m + 1) then -((p₁ ^ d - 1 : ℕ) : ℤ) else 0) :
            (PowerSeries R)ˣ) : PowerSeries R) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_; congr 1
    rw [subUnit_eq m.succ_ne_zero, powColorWeight_def]; split_ifs <;> simp [zpow_neg, zpow_natCast]
  have hright :
      (∏ k ∈ Finset.range N,
        (((subUnit R ((k + 1) ^ d) ^ (-((p₁ ^ d - 1 : ℕ) : ℤ)) *
            subUnit R ((p₂ * (k + 1)) ^ d) ^ (-(-((p₁ ^ d - 1 : ℕ) : ℤ))) : (PowerSeries R)ˣ) :
          PowerSeries R))) =
        ∏ k ∈ Finset.range N,
          (((PowerSeries.oneSubXPowUnit R ((p₂ * (k + 1)) ^ d)
                (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) ^ (p₁ ^ d - 1) *
              (PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
                (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ ^ (p₁ ^ d - 1) : (PowerSeries R)ˣ) :
            PowerSeries R) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 1
    rw [subUnit_eq (pow_ne_zero d (Nat.succ_ne_zero k)),
      subUnit_eq (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k))),
      neg_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, mul_comm]
  rw [hleft, h1, hright]

/-- **Euler infinite product for $\mathcal{C}_{p_1, p_2}(X)$ (`HasProd` form)** in
`PowerSeries.WithPiTopology` over any topological commutative ring `R`. -/
theorem hasProd_powPartitionCSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {d p₁ p₂ : ℕ} (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) :
    HasProd
      (fun k : ℕ ↦ (((PowerSeries.oneSubXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) ^ (p₁ ^ d - 1) *
            (PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
              (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ ^ (p₁ ^ d - 1) : (PowerSeries R)ˣ) :
          PowerSeries R)) (powPartitionCSeries R d p₁ p₂) := by
  refine hasProd_of_coeff_eq_coeff_prod_range _ _ (fun n k hk ↦ ?_)
    (fun n ↦ coeff_powPartitionCSeries_eq_coeff_prod R hd hp₂ le_rfl)
  have hle_k : n + 1 ≤ (k + 1) ^ d := (Nat.succ_le_succ hk).trans (self_le_pow_of_one_le hd)
  have hle_p2 : n + 1 ≤ (p₂ * (k + 1)) ^ d :=
    hle_k.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (k + 1) (by omega)) d)
  have hd1 := X_pow_dvd_unit_zpow_sub_one (X_pow_dvd_oneSubXPowUnit_sub_one R ((p₂ * (k + 1)) ^ d)
    (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) (p₁ ^ d - 1 : ℕ)
  have hd2 := X_pow_dvd_unit_zpow_sub_one (X_pow_dvd_oneSubXPowUnit_inv_sub_one R ((k + 1) ^ d)
    (pow_ne_zero d (Nat.succ_ne_zero k))) (p₁ ^ d - 1 : ℕ)
  rw [zpow_natCast] at hd1 hd2; simp only [Units.val_mul]
  simpa only [mul_one] using X_pow_dvd_mul_sub_mul ((pow_dvd_pow _ hle_p2).trans hd1)
    ((pow_dvd_pow _ hle_k).trans hd2)

/-- **Euler infinite product for $\mathcal{C}_{p_1, p_2}(X)$ (`tprod` form)** over any Hausdorff
topological commutative ring `R`. -/
theorem powPartitionCSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {d p₁ p₂ : ℕ} (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) :
    powPartitionCSeries R d p₁ p₂ =
      ∏' k : ℕ, (((PowerSeries.oneSubXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) ^ (p₁ ^ d - 1) *
            (PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
              (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ ^ (p₁ ^ d - 1) : (PowerSeries R)ˣ) :
          PowerSeries R) :=
  (hasProd_powPartitionCSeries R hd hp₂).tprod_eq.symm

/-! ### Generating series and Euler product for $B_{p_1, p_2}(n)$ -/

private lemma expand_one_add_X (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    PowerSeries.expand m hm (1 + PowerSeries.X : PowerSeries R) = 1 + PowerSeries.X ^ m := by
  rw [map_add, map_one, PowerSeries.expand_X]

private lemma coeff_distinctColoredPartitionCount_eq_coeff_prod_range (R : Type*) [CommRing R]
    (α : ℕ → ℕ) (n : ℕ) : (distinctColoredPartitionCount α n : R) =
      PowerSeries.coeff n (∏ m ∈ Finset.range n,
        (1 + PowerSeries.X ^ (m + 1) : PowerSeries R) ^ α (m + 1)) := by
  let ι := (k : Fin n) × Fin (α (k.val + 1))
  let wt : ι → ℕ+ := fun p ↦ ⟨p.1.val + 1, Nat.succ_pos _⟩
  have hprod :
      (∏ m ∈ Finset.range n, (1 + PowerSeries.X ^ (m + 1) : PowerSeries R) ^ α (m + 1)) =
        ∏ p : ι, PowerSeries.expand (wt p) (wt p).ne_zero (1 + PowerSeries.X : PowerSeries R) := by
    calc (∏ m ∈ Finset.range n, (1 + PowerSeries.X ^ (m + 1) : PowerSeries R) ^ α (m + 1))
        = ∏ k : Fin n, (1 + PowerSeries.X ^ (k.val + 1) : PowerSeries R) ^ α (k.val + 1) :=
            (Fin.prod_univ_eq_prod_range
              (fun m ↦ (1 + PowerSeries.X ^ (m + 1) : PowerSeries R) ^ α (m + 1)) n).symm
      _ = ∏ p : ι,
            PowerSeries.expand (wt p) (wt p).ne_zero (1 + PowerSeries.X : PowerSeries R) := by
          rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun k _ ↦ ?_
          simp only [wt, PNat.mk_coe, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            expand_one_add_X]
  rw [hprod,
    PowerSeries.coeff_prod_expand Finset.univ wt (fun _ ↦ (1 + PowerSeries.X : PowerSeries R)) n]
  have hterm :
      (∑ l ∈ Finset.univ.weightedFinsuppAntidiag wt n,
        ∏ p : ι, PowerSeries.coeff (l p) (1 + PowerSeries.X : PowerSeries R)) =
      (#((Finset.univ.weightedFinsuppAntidiag wt n).filter fun l ↦ ∀ p : ι, l p ≤ 1) : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hle : ∀ p : ι, l p ≤ 1
    · rw [ite_eq_left hle, Nat.cast_one]
      refine Finset.prod_eq_one fun p _ ↦ ?_
      have hp1 := hle p
      rcases Nat.eq_zero_or_pos (l p) with h0 | hpos
      · simp [h0]
      · have h1 : l p = 1 := by omega
        rw [h1]; simp
    · rw [ite_eq_right hle, Nat.cast_zero]
      push Not at hle; obtain ⟨p₀, hp₀⟩ := hle
      refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
      have h0 : l p₀ ≠ 0 := by omega
      have h1 : l p₀ ≠ 1 := by omega
      simp [h0, h1]
  rw [hterm, distinctColoredPartitionCount_def]; congr 1
  refine Finset.card_bij
    (fun Λ _ ↦ (ColoredPartition.equivWeightedFinsuppAntidiag α n Λ).1) ?_ ?_ ?_
  · intro Λ hΛ
    have hnd : Λ.parts.Nodup := (Finset.mem_filter.mp hΛ).2
    rw [Finset.mem_filter]
    refine ⟨(ColoredPartition.equivWeightedFinsuppAntidiag α n Λ).2, fun p ↦ ?_⟩
    change Λ.parts.count (p.1.val + 1, p.2.val) ≤ 1
    exact Multiset.nodup_iff_count_le_one.mp hnd _
  · intro Λ₁ _ Λ₂ _ h
    exact (ColoredPartition.equivWeightedFinsuppAntidiag α n).injective (Subtype.ext h)
  · intro l hl; rw [Finset.mem_filter] at hl
    let Λ := (ColoredPartition.equivWeightedFinsuppAntidiag α n).symm ⟨l, hl.1⟩
    have hΛeq : (ColoredPartition.equivWeightedFinsuppAntidiag α n Λ).1 = l :=
      congrArg Subtype.val
        ((ColoredPartition.equivWeightedFinsuppAntidiag α n).apply_symm_apply ⟨l, hl.1⟩)
    refine ⟨Λ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hΛeq⟩
    rw [Multiset.nodup_iff_count_le_one]; intro q
    by_cases hq : q ∈ Λ.parts
    · have h1 := Λ.parts_pos hq; have hn := Λ.le_of_mem_parts hq
      let p : ι :=
        ⟨⟨q.1 - 1, by omega⟩, ⟨q.2, by simpa [Nat.sub_add_cancel h1] using Λ.parts_color hq⟩⟩
      have hp : (p.1.val + 1, p.2.val) = q := Prod.ext (Nat.sub_add_cancel h1) rfl
      have hcnt : Λ.parts.count (p.1.val + 1, p.2.val) = l p := congrArg (fun f : ι →₀ ℕ ↦ f p) hΛeq
      rw [hp] at hcnt; rw [hcnt]; exact hl.2 p
    · rw [Multiset.count_eq_zero.mpr hq]; exact Nat.zero_le 1

/-- Finite-cutoff product formula for `distinctColoredPartitionCount α n` for all `n ≤ N`. -/
theorem coeff_distinctColoredPartitionCount_eq_coeff_prod (R : Type*) [CommRing R]
    (α : ℕ → ℕ) {n N : ℕ} (hn : n ≤ N) :
    (distinctColoredPartitionCount α n : R) =
      PowerSeries.coeff n (∏ m ∈ Finset.range N,
        (1 + PowerSeries.X ^ (m + 1) : PowerSeries R) ^ α (m + 1)) := by
  rw [coeff_distinctColoredPartitionCount_eq_coeff_prod_range R α n]; symm
  refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hn)
    fun m hm ↦ ?_
  have hnot : m ∉ Finset.range n := (Finset.mem_sdiff.mp hm).2
  rw [Finset.mem_range] at hnot
  have hle : n + 1 ≤ m + 1 := by omega
  have hdvd : (PowerSeries.X : PowerSeries R) ^ (m + 1) ∣
      (1 + PowerSeries.X ^ (m + 1) : PowerSeries R) ^ α (m + 1) - 1 := by
    simpa [val_oneAddXPowUnit] using
      X_pow_dvd_oneAddXPowUnit_pow_sub_one R (m + 1) m.succ_ne_zero (α (m + 1))
  exact (pow_dvd_pow (PowerSeries.X : PowerSeries R) hle).trans hdvd

/-- Finite-cutoff product for `powPartitionBSeries` in terms of `powColorWeight`: for `n ≤ N`,
`[X^n] powPartitionBSeries R d p₁ p₂ = [X^n] ∏ m < N, (1 + X^{m+1})^{powColorWeight d p₁ p₂ (m+1)}`.
-/
theorem coeff_powPartitionBSeries_eq_coeff_prod_weight (R : Type*) [CommRing R]
    (d p₁ p₂ : ℕ) {n N : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (powPartitionBSeries R d p₁ p₂) =
      PowerSeries.coeff n (∏ m ∈ Finset.range N,
        (1 + PowerSeries.X ^ (m + 1) : PowerSeries R) ^ powColorWeight d p₁ p₂ (m + 1)) := by
  rw [coeff_powPartitionBSeries, powPartitionB_def]
  exact coeff_distinctColoredPartitionCount_eq_coeff_prod R (powColorWeight d p₁ p₂) hn

/-- **Finite-cutoff Euler product for $\mathcal{B}_{p_1, p_2}(X)$**: for `1 ≤ d`, `2 ≤ p₂`, and
`n ≤ N`, the `n`-th coefficient of `powPartitionBSeries` equals the `n`-th coefficient of
$\prod_{k=1}^N \left(\frac{1 + X^{k^d}}{1 + X^{(p_2 k)^d}}\right)^{p_1^d - 1}$. -/
theorem coeff_powPartitionBSeries_eq_coeff_prod (R : Type*) [CommRing R]
    {d p₁ p₂ n N : ℕ} (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) (hn : n ≤ N) :
    PowerSeries.coeff n (powPartitionBSeries R d p₁ p₂) =
      PowerSeries.coeff n (∏ k ∈ Finset.range N,
        (((oneAddXPowUnit R ((k + 1) ^ d) (pow_ne_zero d (Nat.succ_ne_zero k))) ^ (p₁ ^ d - 1) *
            (oneAddXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k))))⁻¹ ^ (p₁ ^ d - 1) :
          (PowerSeries R)ˣ) : PowerSeries R)) := by
  have hle_M : n ≤ N ^ d := hn.trans (self_le_pow_of_one_le hd)
  rw [coeff_powPartitionBSeries_eq_coeff_prod_weight R d p₁ p₂ hle_M]
  have h1 := coeff_prod_notDvdOne_eq_coeff_prod_ratio R (addUnit R) (X_pow_dvd_addUnit_sub_one R)
    hd hp₂ hn ((p₁ ^ d - 1 : ℕ) : ℤ)
  have hleft :
      (∏ m ∈ Finset.range (N ^ d),
        (1 + PowerSeries.X ^ (m + 1) : PowerSeries R) ^ powColorWeight d p₁ p₂ (m + 1)) =
        ∏ m ∈ Finset.range (N ^ d),
          (((addUnit R (m + 1)) ^
              (if IsPowPartNotDvdOne d p₂ (m + 1) then ((p₁ ^ d - 1 : ℕ) : ℤ) else 0) :
            (PowerSeries R)ˣ) : PowerSeries R) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [addUnit_eq m.succ_ne_zero, powColorWeight_def]; split_ifs <;> simp [zpow_natCast]
  have hright :
      (∏ k ∈ Finset.range N,
        (((addUnit R ((k + 1) ^ d) ^ ((p₁ ^ d - 1 : ℕ) : ℤ) *
            addUnit R ((p₂ * (k + 1)) ^ d) ^ (-((p₁ ^ d - 1 : ℕ) : ℤ)) : (PowerSeries R)ˣ) :
          PowerSeries R))) =
        ∏ k ∈ Finset.range N,
          (((oneAddXPowUnit R ((k + 1) ^ d)
                (pow_ne_zero d (Nat.succ_ne_zero k))) ^ (p₁ ^ d - 1) *
              (oneAddXPowUnit R ((p₂ * (k + 1)) ^ d)
                (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k))))⁻¹ ^ (p₁ ^ d - 1) :
            (PowerSeries R)ˣ) : PowerSeries R) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 1
    rw [addUnit_eq (pow_ne_zero d (Nat.succ_ne_zero k)),
      addUnit_eq (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k))),
      zpow_neg, zpow_natCast, zpow_natCast, inv_pow]
  rw [hleft, h1, hright]

/-- **Euler infinite product for $\mathcal{B}_{p_1, p_2}(X)$ (`HasProd` form)** in
`PowerSeries.WithPiTopology` over any topological commutative ring `R`. -/
theorem hasProd_powPartitionBSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {d p₁ p₂ : ℕ} (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) :
    HasProd
      (fun k : ℕ ↦ (((oneAddXPowUnit R ((k + 1) ^ d)
              (pow_ne_zero d (Nat.succ_ne_zero k))) ^ (p₁ ^ d - 1) *
            (oneAddXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k))))⁻¹ ^ (p₁ ^ d - 1) :
          (PowerSeries R)ˣ) : PowerSeries R)) (powPartitionBSeries R d p₁ p₂) := by
  refine hasProd_of_coeff_eq_coeff_prod_range _ _ (fun n k hk ↦ ?_)
    (fun n ↦ coeff_powPartitionBSeries_eq_coeff_prod R hd hp₂ le_rfl)
  have hle_k : n + 1 ≤ (k + 1) ^ d := (Nat.succ_le_succ hk).trans (self_le_pow_of_one_le hd)
  have hle_p2 : n + 1 ≤ (p₂ * (k + 1)) ^ d :=
    hle_k.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (k + 1) (by omega)) d)
  have hd1 := X_pow_dvd_oneAddXPowUnit_pow_sub_one R ((k + 1) ^ d)
    (pow_ne_zero d (Nat.succ_ne_zero k)) (p₁ ^ d - 1)
  have hd2 := X_pow_dvd_unit_zpow_sub_one
    (X_pow_dvd_oneAddXPowUnit_pow_sub_one R ((p₂ * (k + 1)) ^ d)
      (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k))) 1)
    (-((p₁ ^ d - 1 : ℕ) : ℤ))
  rw [pow_one, zpow_neg, zpow_natCast, ← inv_pow] at hd2; simp only [Units.val_mul]
  simpa only [mul_one] using X_pow_dvd_mul_sub_mul ((pow_dvd_pow _ hle_k).trans hd1)
    ((pow_dvd_pow _ hle_p2).trans hd2)

/-- **Euler infinite product for $\mathcal{B}_{p_1, p_2}(X)$ (`tprod` form)** over any Hausdorff
topological commutative ring `R`. -/
theorem powPartitionBSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {d p₁ p₂ : ℕ} (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) :
    powPartitionBSeries R d p₁ p₂ =
      ∏' k : ℕ, (((oneAddXPowUnit R ((k + 1) ^ d)
              (pow_ne_zero d (Nat.succ_ne_zero k))) ^ (p₁ ^ d - 1) *
            (oneAddXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k))))⁻¹ ^ (p₁ ^ d - 1) :
          (PowerSeries R)ˣ) : PowerSeries R) :=
  (hasProd_powPartitionBSeries R hd hp₂).tprod_eq.symm

end Papers.arxiv_2102_05355
