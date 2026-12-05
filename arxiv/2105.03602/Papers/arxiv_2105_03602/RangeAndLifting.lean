module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bohra, A. Satyanarayana Reddy,
   "Permanents of $3\times3$ Invertible Matrices Modulo $n$", arXiv:2105.03602 (v1),
   https://arxiv.org/abs/2105.03602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03602.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stratum Range, Bijections, and Prime-Power Lifting for `GL₃(ℤ/p^kℤ)` Permanents

Formalizes Sections 2 and 3 and Theorems 1, 2, and 3 of `arXiv:2105.03602v1`: explicit witness
matrices in the first five lexicographic strata $G(p^k, x, i, j)$ for odd primes $p \mid x$, the
determinant-subpermanent identity and emptiness of the remaining four strata (Lemma 1), stratum
bijections $\psi_{ij}$ between $x = 0$ and $p \mid x$ (Lemma 2), the two-value theorem for
$g(p^k, x)$ (Theorem 2), and the prime-power lifting formulas $g(p^k, 0) = p^{8(k-1)} g(p, 0)$
(Theorem 3), $g(p^k, x)$ (Theorem 1), and $g(p^k, 0, i, j) = p^{8(k-1)} g(p, 0, i, j)$.

## Main declarations
- `witnessMat11`, `witnessMat12`, `witnessMat13`, `witnessMat21`, `witnessMat22`: explicit
  witnesses in $G(p^k, x, i, j)$ for odd $p \mid x$.
- `subPerm_det_identity`, `subPermClassSet_empty_of_lexLt`, `subPermClassCount_eq_zero_of_lexLt`:
  Lemma 1 (`lem:Gpkoij`).
- `permCount_eq_sum_five_strata`, `subPermClassSetEquivOfDvd`, `subPermClassCount_zero_eq_of_dvd`,
  `permCount_prime_pow_zero_eq_of_dvd`, `permCount_prime_pow_zero_eq_of_nat_dvd`: Lemma 2.
- `permCount_prime_pow_two_values`, `permCount_prime_pow_nat_two_values`: Theorem 2 (`thm:th2`).
- `card_GL3_prime_pow_two_term`, `card_primeMultPermSet_eq_mul_zero`,
  `card_primeMultPermSet_eq_lift`, `subPermClassCount_prime_pow_zero`: Section 3 fiber counts.
- `permCount_prime_pow_zero` (Theorem 3, `thm:th3`), `permCount_prime_pow_one`,
  `permCount_prime_pow` (Theorem 1, `thm:th1`).

## Source correspondence
- `arXiv:2105.03602v1`, Sections 1–4 (`sec:intro`, `sec:range`, `sec:computation`, `sec:g(p,0)`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2105_03602

open Matrix

private theorem isUnit_of_not_prime_dvd {p k : ℕ} [Fact p.Prime] {d : ZMod (p ^ k)}
    (hd : ¬ ((p : ZMod (p ^ k)) ∣ d)) : IsUnit d := by
  by_cases hk : k = 0
  · subst hk; have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim d 1]; exact isUnit_one
  · have hndvd_val : ¬ p ∣ d.val := by
      rintro ⟨q, hq⟩; apply hd; refine ⟨(q : ZMod (p ^ k)), ?_⟩
      rw [← ZMod.natCast_zmod_val d, hq, Nat.cast_mul]
    rw [← ZMod.natCast_zmod_val d]
    exact (ZMod.isUnit_iff_coprime d.val (p ^ k)).mpr
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd_val).symm.pow_right k)

private theorem not_prime_dvd_of_isUnit {p k : ℕ} [Fact p.Prime] [NeZero k] {d : ZMod (p ^ k)}
    (hu : IsUnit d) : ¬ ((p : ZMod (p ^ k)) ∣ d) := by
  intro hdvd
  have hcop : Nat.Coprime p (p ^ k) :=
    (ZMod.isUnit_iff_coprime p (p ^ k)).mp (isUnit_of_dvd_unit hdvd hu)
  have hg : p ∣ Nat.gcd p (p ^ k) := Nat.dvd_gcd (dvd_refl p) (dvd_pow_self p (NeZero.ne k))
  rw [hcop.gcd_eq_one] at hg; exact (Fact.out : p.Prime).not_dvd_one hg

private theorem prime_dvd_iff_red_eq_zero {p k : ℕ} [Fact p.Prime] [NeZero k]
    (y : ZMod (p ^ k)) :
    (p : ZMod (p ^ k)) ∣ y ↔
      ZMod.castHom (dvd_pow_self p (NeZero.ne k)) (ZMod p) y = 0 := by
  constructor
  · rintro ⟨q, rfl⟩; rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro hy
    have hval : (ZMod.castHom (dvd_pow_self p (NeZero.ne k)) (ZMod p) y).val = 0 := by
      rw [hy, ZMod.val_zero]
    rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.val_natCast] at hval
    rcases Nat.dvd_of_mod_eq_zero hval with ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ k)), ?_⟩; rw [← ZMod.natCast_zmod_val y, hq, Nat.cast_mul]

private theorem isUnit_two_zmod_prime_pow (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsUnit (2 : ZMod (p ^ k)) := by
  by_cases hk : k = 0
  · subst hk; have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim (2 : ZMod (p ^ 0)) 1]; exact isUnit_one
  · have : NeZero k := ⟨hk⟩
    apply isUnit_of_not_prime_dvd; rw [prime_dvd_iff_red_eq_zero]
    change ZMod.castHom (dvd_pow_self p hk) (ZMod p) ((2 : ℕ) : ZMod (p ^ k)) = 0 → False
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ hp2 ((Nat.prime_two.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hdvd).symm

private theorem isUnit_sub_one_of_prime_dvd {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) : IsUnit (x - 1) := by
  by_cases hk : k = 0
  · subst hk; have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim (x - 1) 1]; exact isUnit_one
  · have : NeZero k := ⟨hk⟩
    apply isUnit_of_not_prime_dvd
    rw [prime_dvd_iff_red_eq_zero, map_sub, map_one, (prime_dvd_iff_red_eq_zero x).mp hx,
      zero_sub, neg_eq_zero]
    exact one_ne_zero

private theorem isUnit_sub_two_of_prime_dvd {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {x : ZMod (p ^ k)} (hx : (p : ZMod (p ^ k)) ∣ x) : IsUnit (x - 2) := by
  by_cases hk : k = 0
  · subst hk; have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim (x - 2) 1]; exact isUnit_one
  · have : NeZero k := ⟨hk⟩
    apply isUnit_of_not_prime_dvd; intro hdvd
    exact not_prime_dvd_of_isUnit (isUnit_two_zmod_prime_pow p k hp2)
      (by simpa using dvd_sub hx hdvd)

private noncomputable def inv2ZMod (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ZMod (p ^ k) :=
  ((isUnit_two_zmod_prime_pow p k hp2).unit⁻¹ : (ZMod (p ^ k))ˣ).val

private theorem two_mul_inv2ZMod (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod (p ^ k)) * inv2ZMod p k hp2 = 1 := by simp [inv2ZMod]

private noncomputable def invSubOneZMod {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) : ZMod (p ^ k) :=
  ((isUnit_sub_one_of_prime_dvd hx).unit⁻¹ : (ZMod (p ^ k))ˣ).val

private theorem sub_one_mul_invSubOneZMod {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) : (x - 1) * invSubOneZMod hx = 1 := by simp [invSubOneZMod]

private noncomputable def witnessRaw11 (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x : ZMod (p ^ k)) : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) :=
  Matrix.of ![![(x - 1) * inv2ZMod p k hp2, (x + 1) * inv2ZMod p k hp2, 0], ![1, 1, 0], ![0, 0, 1]]

/-- Explicit witness matrix in $G(p^k, x, 1, 1)$ for odd prime $p \mid x$ (Section 2). -/
noncomputable def witnessMat11 (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod (p ^ k)) :
    Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) :=
  Matrix.GeneralLinearGroup.mk'' (witnessRaw11 p k hp2 x) <| by
    have hdet : Matrix.det (witnessRaw11 p k hp2 x) = -1 := by
      simp only [witnessRaw11, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      calc ((x - 1) * inv2ZMod p k hp2 * 1 * 1 - (x - 1) * inv2ZMod p k hp2 * 0 * 0 -
              (x + 1) * inv2ZMod p k hp2 * 1 * 1 + (x + 1) * inv2ZMod p k hp2 * 0 * 0 +
              0 * 1 * 0 - 0 * 1 * 0) = -((2 : ZMod (p ^ k)) * inv2ZMod p k hp2) := by ring
        _ = -1 := by rw [two_mul_inv2ZMod]
    rw [hdet]; exact isUnit_one.neg

theorem witnessMat11_mem_subPermClassSet {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    (x : ZMod (p ^ k)) : witnessMat11 p k hp2 x ∈ subPermClassSet p k x 0 0 := by
  rw [mem_subPermClassSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.permanent (witnessRaw11 p k hp2 x) = x
    simp only [witnessRaw11, perm_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    calc ((x - 1) * inv2ZMod p k hp2 * 1 * 1 + (x - 1) * inv2ZMod p k hp2 * 0 * 0 +
            (x + 1) * inv2ZMod p k hp2 * 1 * 1 + (x + 1) * inv2ZMod p k hp2 * 0 * 0 +
            0 * 1 * 0 + 0 * 1 * 0) = x * ((2 : ZMod (p ^ k)) * inv2ZMod p k hp2) := by ring
      _ = x := by rw [two_mul_inv2ZMod, mul_one]
  · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> exact absurd hij (by decide)
  · change ¬ ((p : ZMod (p ^ k)) ∣ subPerm (witnessRaw11 p k hp2 x) 0 0)
    have hp00 : subPerm (witnessRaw11 p k hp2 x) 0 0 = 1 := by simp [witnessRaw11]
    rw [hp00, prime_dvd_iff_red_eq_zero, map_one]; exact one_ne_zero

theorem subPermClassSet_00_nonempty {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    (x : ZMod (p ^ k)) : (subPermClassSet p k x 0 0).Nonempty :=
  ⟨witnessMat11 p k hp2 x, witnessMat11_mem_subPermClassSet hp2 x⟩

private def witnessRaw12 {p k : ℕ} (x : ZMod (p ^ k)) : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) :=
  Matrix.of ![![1, 0, 0], ![1, 1, 1], ![0, 1, x - 1]]

/-- Explicit witness matrix in $G(p^k, x, 1, 2)$ for odd prime $p \mid x$ (Section 2). -/
noncomputable def witnessMat12 (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) :=
  Matrix.GeneralLinearGroup.mk'' (witnessRaw12 x) <| by
    have hdet : Matrix.det (witnessRaw12 x) = x - 2 := by
      simp [witnessRaw12, Matrix.det_fin_three]; ring
    rw [hdet]; exact isUnit_sub_two_of_prime_dvd hp2 hx

theorem witnessMat12_mem_subPermClassSet {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    {x : ZMod (p ^ k)} (hx : (p : ZMod (p ^ k)) ∣ x) :
    witnessMat12 p k hp2 hx ∈ subPermClassSet p k x 0 1 := by
  rw [mem_subPermClassSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.permanent (witnessRaw12 x) = x; simp [witnessRaw12, perm_fin_three]
  · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
    change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw12 x) 0 0
    have hp00 : subPerm (witnessRaw12 x) 0 0 = x := by simp [witnessRaw12]
    rw [hp00]; exact hx
  · change ¬ ((p : ZMod (p ^ k)) ∣ subPerm (witnessRaw12 x) 0 1)
    have hp01 : subPerm (witnessRaw12 x) 0 1 = x - 1 := by simp [witnessRaw12]
    rw [hp01]; exact not_prime_dvd_of_isUnit (isUnit_sub_one_of_prime_dvd hx)

theorem subPermClassSet_01_nonempty {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    {x : ZMod (p ^ k)} (hx : (p : ZMod (p ^ k)) ∣ x) : (subPermClassSet p k x 0 1).Nonempty :=
  ⟨witnessMat12 p k hp2 hx, witnessMat12_mem_subPermClassSet hp2 hx⟩

private noncomputable def witnessRaw13 {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) :=
  Matrix.of ![![1, 0, 0], ![invSubOneZMod hx, 1, 1], ![x - 1, 1, x - 1]]

/-- Explicit witness matrix in $G(p^k, x, 1, 3)$ for odd prime $p \mid x$ (Section 2). -/
noncomputable def witnessMat13 (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) :=
  Matrix.GeneralLinearGroup.mk'' (witnessRaw13 hx) <| by
    have hdet : Matrix.det (witnessRaw13 hx) = x - 2 := by
      simp [witnessRaw13, Matrix.det_fin_three]; ring
    rw [hdet]; exact isUnit_sub_two_of_prime_dvd hp2 hx

theorem witnessMat13_mem_subPermClassSet {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    {x : ZMod (p ^ k)} (hx : (p : ZMod (p ^ k)) ∣ x) :
    witnessMat13 p k hp2 hx ∈ subPermClassSet p k x 0 2 := by
  rw [mem_subPermClassSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.permanent (witnessRaw13 hx) = x; simp [witnessRaw13, perm_fin_three]
  · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
    · change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw13 hx) 0 0
      have hp00 : subPerm (witnessRaw13 hx) 0 0 = x := by simp [witnessRaw13]
      rw [hp00]; exact hx
    · change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw13 hx) 0 1
      have hp01 : subPerm (witnessRaw13 hx) 0 1 = x := by
        simp only [witnessRaw13, subPerm_01, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two]
        calc invSubOneZMod hx * (x - 1) + 1 * (x - 1)
              = (x - 1) * invSubOneZMod hx + (x - 1) := by ring
          _ = x := by rw [sub_one_mul_invSubOneZMod hx]; ring
      rw [hp01]; exact hx
  · change ¬ ((p : ZMod (p ^ k)) ∣ subPerm (witnessRaw13 hx) 0 2)
    intro hdvd
    have hmul : (p : ZMod (p ^ k)) ∣ (x - 1) * subPerm (witnessRaw13 hx) 0 2 :=
      dvd_mul_of_dvd_right hdvd (x - 1)
    have hval : (x - 1) * subPerm (witnessRaw13 hx) 0 2 = x ^ 2 - 2 * x + 2 := by
      simp only [witnessRaw13, subPerm_02, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      calc (x - 1) * (invSubOneZMod hx * 1 + 1 * (x - 1))
            = (x - 1) * invSubOneZMod hx + (x - 1) ^ 2 := by ring
        _ = x ^ 2 - 2 * x + 2 := by rw [sub_one_mul_invSubOneZMod hx]; ring
    rw [hval] at hmul
    have h2 : (p : ZMod (p ^ k)) ∣ 2 := by
      simpa using dvd_sub hmul (dvd_sub (dvd_pow hx two_ne_zero) (dvd_mul_of_dvd_right hx 2))
    exact not_prime_dvd_of_isUnit (isUnit_two_zmod_prime_pow p k hp2) h2

theorem subPermClassSet_02_nonempty {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    {x : ZMod (p ^ k)} (hx : (p : ZMod (p ^ k)) ∣ x) : (subPermClassSet p k x 0 2).Nonempty :=
  ⟨witnessMat13 p k hp2 hx, witnessMat13_mem_subPermClassSet hp2 hx⟩

private def witnessRaw21 {p k : ℕ} (x : ZMod (p ^ k)) : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) :=
  Matrix.of ![![0, 0, 1], ![1, 1, 0], ![x - 1, 1, 0]]

/-- Explicit witness matrix in $G(p^k, x, 2, 1)$ for odd prime $p \mid x$ (Section 2). -/
noncomputable def witnessMat21 (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) :=
  Matrix.GeneralLinearGroup.mk'' (witnessRaw21 x) <| by
    have hdet : Matrix.det (witnessRaw21 x) = -(x - 2) := by
      simp [witnessRaw21, Matrix.det_fin_three]; ring
    rw [hdet]; exact (isUnit_sub_two_of_prime_dvd hp2 hx).neg

theorem witnessMat21_mem_subPermClassSet {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    {x : ZMod (p ^ k)} (hx : (p : ZMod (p ^ k)) ∣ x) :
    witnessMat21 p k hp2 hx ∈ subPermClassSet p k x 1 0 := by
  rw [mem_subPermClassSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.permanent (witnessRaw21 x) = x; simp [witnessRaw21, perm_fin_three]
  · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
    · change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw21 x) 0 0; simp [witnessRaw21]
    · change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw21 x) 0 1; simp [witnessRaw21]
    · change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw21 x) 0 2
      have hp02 : subPerm (witnessRaw21 x) 0 2 = x := by simp [witnessRaw21]
      rw [hp02]; exact hx
  · change ¬ ((p : ZMod (p ^ k)) ∣ subPerm (witnessRaw21 x) 1 0)
    have hp10 : subPerm (witnessRaw21 x) 1 0 = 1 := by simp [witnessRaw21]
    rw [hp10, prime_dvd_iff_red_eq_zero, map_one]; exact one_ne_zero

theorem subPermClassSet_10_nonempty {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    {x : ZMod (p ^ k)} (hx : (p : ZMod (p ^ k)) ∣ x) : (subPermClassSet p k x 1 0).Nonempty :=
  ⟨witnessMat21 p k hp2 hx, witnessMat21_mem_subPermClassSet hp2 hx⟩

private def witnessRaw22 {p k : ℕ} (x : ZMod (p ^ k)) : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) :=
  Matrix.of ![![1, 1, 1], ![0, 1, 1], ![0, 1, x - 1]]

/-- Explicit witness matrix in $G(p^k, x, 2, 2)$ for odd prime $p \mid x$ (Section 2). -/
noncomputable def witnessMat22 (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) :=
  Matrix.GeneralLinearGroup.mk'' (witnessRaw22 x) <| by
    have hdet : Matrix.det (witnessRaw22 x) = x - 2 := by
      simp [witnessRaw22, Matrix.det_fin_three]; ring
    rw [hdet]; exact isUnit_sub_two_of_prime_dvd hp2 hx

theorem witnessMat22_mem_subPermClassSet {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    {x : ZMod (p ^ k)} (hx : (p : ZMod (p ^ k)) ∣ x) :
    witnessMat22 p k hp2 hx ∈ subPermClassSet p k x 1 1 := by
  rw [mem_subPermClassSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.permanent (witnessRaw22 x) = x; simp [witnessRaw22, perm_fin_three]
  · intro i' j' hij; fin_cases i' <;> fin_cases j' <;> try exact absurd hij (by decide)
    · change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw22 x) 0 0
      have hp00 : subPerm (witnessRaw22 x) 0 0 = x := by simp [witnessRaw22]
      rw [hp00]; exact hx
    · change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw22 x) 0 1; simp [witnessRaw22]
    · change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw22 x) 0 2; simp [witnessRaw22]
    · change (p : ZMod (p ^ k)) ∣ subPerm (witnessRaw22 x) 1 0
      have hp10 : subPerm (witnessRaw22 x) 1 0 = x := by simp [witnessRaw22]
      rw [hp10]; exact hx
  · change ¬ ((p : ZMod (p ^ k)) ∣ subPerm (witnessRaw22 x) 1 1)
    have hp11 : subPerm (witnessRaw22 x) 1 1 = x - 1 := by simp [witnessRaw22]
    rw [hp11]; exact not_prime_dvd_of_isUnit (isUnit_sub_one_of_prime_dvd hx)

theorem subPermClassSet_11_nonempty {p k : ℕ} [Fact p.Prime] [NeZero k] (hp2 : p ≠ 2)
    {x : ZMod (p ^ k)} (hx : (p : ZMod (p ^ k)) ∣ x) : (subPermClassSet p k x 1 1).Nonempty :=
  ⟨witnessMat22 p k hp2 hx, witnessMat22_mem_subPermClassSet hp2 hx⟩

/-- Algebraic identity relating the $2 \times 2$ subpermanents $P_{ij}$ to $\det(A)$
(Section 2, proof of Lemma 1). -/
theorem subPerm_det_identity {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    2 * A 1 1 * subPerm A 1 1 - A 0 0 * subPerm A 0 0 + A 0 1 * subPerm A 0 1 -
      2 * A 1 0 * subPerm A 1 0 - 3 * A 0 2 * subPerm A 0 2 =
      Matrix.det A - 6 * A 0 2 * A 1 0 * A 2 1 := by
  rw [Matrix.det_fin_three]
  simp only [subPerm_00, subPerm_01, subPerm_02, subPerm_10, subPerm_11]; ring

private theorem not_all_five_subPerm_dvd {p k : ℕ} [Fact p.Prime] [NeZero k]
    (M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (h00 : (p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 0 0)
    (h01 : (p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 0 1)
    (h02 : (p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 0 2)
    (h10 : (p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 1 0)
    (h11 : (p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 1 1) :
    False := by
  let red : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (NeZero.ne k)) (ZMod p)
  let A : Matrix (Fin 3) (Fin 3) (ZMod p) :=
    (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))).map red
  have hP00 : subPerm A 0 0 = 0 := by rw [subPerm_map]; exact (prime_dvd_iff_red_eq_zero _).mp h00
  have hP01 : subPerm A 0 1 = 0 := by rw [subPerm_map]; exact (prime_dvd_iff_red_eq_zero _).mp h01
  have hP02 : subPerm A 0 2 = 0 := by rw [subPerm_map]; exact (prime_dvd_iff_red_eq_zero _).mp h02
  have hP10 : subPerm A 1 0 = 0 := by rw [subPerm_map]; exact (prime_dvd_iff_red_eq_zero _).mp h10
  have hP11 : subPerm A 1 1 = 0 := by rw [subPerm_map]; exact (prime_dvd_iff_red_eq_zero _).mp h11
  have hdet_ne : Matrix.det A ≠ 0 := by
    have hu := (Matrix.GeneralLinearGroup.det M).isUnit
    have hu' : IsUnit (Matrix.det A) := by simpa [A, RingHom.map_det] using hu.map red
    exact hu'.ne_zero
  have hid := subPerm_det_identity A
  rw [hP00, hP01, hP02, hP10, hP11] at hid; simp only [mul_zero, sub_self, add_zero] at hid
  have hdet_eq : Matrix.det A = 6 * A 0 2 * A 1 0 * A 2 1 := by linear_combination -hid
  rw [hdet_eq] at hdet_ne
  have h6 : (6 : ZMod p) ≠ 0 := fun h ↦ hdet_ne (by simp [h])
  have ha02 : A 0 2 ≠ 0 := fun h ↦ hdet_ne (by simp [h])
  have ha10 : A 1 0 ≠ 0 := fun h ↦ hdet_ne (by simp [h])
  have ha21 : A 2 1 ≠ 0 := fun h ↦ hdet_ne (by simp [h])
  have ha22 : A 2 2 ≠ 0 := fun h22 ↦ by
    have h12 : A 1 2 = 0 := by
      have h := hP00; simp only [subPerm_00, h22, mul_zero, zero_add, mul_eq_zero] at h
      exact h.resolve_right ha21
    have h := hP10; simp only [subPerm_10, h22, mul_zero, zero_add, mul_eq_zero] at h
    exact ha02 (h.resolve_right ha21)
  have hrel1 : A 1 1 * A 2 2 + A 1 2 * A 2 1 = 0 := by simpa [subPerm_00] using hP00
  have hrel2 : A 1 0 * A 2 2 + A 1 2 * A 2 0 = 0 := by simpa [subPerm_01] using hP01
  have hrel3 : A 1 0 * A 2 1 + A 1 1 * A 2 0 = 0 := by simpa [subPerm_02] using hP02
  have hprod : A 2 1 * (2 * A 1 0 * A 2 2) = 0 := by
    linear_combination A 2 1 * hrel2 - A 2 0 * hrel1 + A 2 2 * hrel3
  have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ h6 (by linear_combination 3 * h)
  exact absurd hprod (mul_ne_zero ha21 (mul_ne_zero (mul_ne_zero h2 ha10) ha22))

/-- **Lemma 1 (`lem:Gpkoij`)**: for any prime $p$ and $k, x$, the four strata
$G(p^k, x, 2, 3), G(p^k, x, 3, 1), G(p^k, x, 3, 2), G(p^k, x, 3, 3)$ are empty. -/
theorem subPermClassSet_empty_of_lexLt {p k : ℕ} [Fact p.Prime] (x : ZMod (p ^ k))
    {i j : Fin 3} (hij : lexLt (1, 1) (i, j)) : subPermClassSet p k x i j = ∅ := by
  ext M; simp only [mem_subPermClassSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hdvd
  by_cases hk : k = 0
  · subst hk
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim (subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ 0))) i j) 0]
    exact not_not.mpr (dvd_zero _)
  · have : NeZero k := ⟨hk⟩
    have hlt : ∀ i' j', lexLt (i', j') (1, 1) → lexLt (i', j') (i, j) := fun i' j' h ↦ by
      rw [lexLt_iff] at h hij ⊢
      rcases h with h1 | ⟨h1, h2⟩ <;> rcases hij with h3 | ⟨h3, h4⟩ <;> omega
    exact False.elim (not_all_five_subPerm_dvd M
      (hdvd 0 0 (hlt 0 0 (by decide))) (hdvd 0 1 (hlt 0 1 (by decide)))
      (hdvd 0 2 (hlt 0 2 (by decide))) (hdvd 1 0 (hlt 1 0 (by decide))) (hdvd 1 1 hij))

theorem subPermClassCount_eq_zero_of_lexLt {p k : ℕ} [Fact p.Prime] (x : ZMod (p ^ k))
    {i j : Fin 3} (hij : lexLt (1, 1) (i, j)) : subPermClassCount p k x i j = 0 := by
  rw [subPermClassCount_def, subPermClassSet_empty_of_lexLt x hij, Finset.card_empty]

private theorem disjoint_subPermClassSet {p k : ℕ} [Fact p.Prime] (x : ZMod (p ^ k))
    {i₁ j₁ i₂ j₂ : Fin 3} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (subPermClassSet p k x i₁ j₁) (subPermClassSet p k x i₂ j₂) := by
  rw [Finset.disjoint_left]; intro M h1 h2; rw [mem_subPermClassSet_iff] at h1 h2
  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
  · exact h1.2.2 (h2.2.1 i₁ j₁ ((lexLt_iff _ _).mpr (Or.inl hi)))
  · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · exact h1.2.2 (h2.2.1 i₁ j₁ ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, hj⟩)))
    · exact hne rfl
    · exact h2.2.2 (h1.2.1 i₁ j₂ ((lexLt_iff _ _).mpr (Or.inr ⟨rfl, hj⟩)))
  · exact h2.2.2 (h1.2.1 i₂ j₂ ((lexLt_iff _ _).mpr (Or.inl hi)))

/-- Partition of $g(p^k, x)$ into the five non-empty strata $(1,1),(1,2),(1,3),(2,1),(2,2)$. -/
theorem permCount_eq_sum_five_strata (p k : ℕ) [Fact p.Prime] [NeZero k] (x : ZMod (p ^ k)) :
    permCount (p ^ k) x =
      subPermClassCount p k x 0 0 + subPermClassCount p k x 0 1 +
        subPermClassCount p k x 0 2 + subPermClassCount p k x 1 0 +
        subPermClassCount p k x 1 1 := by
  have hpart : permSet (p ^ k) x =
      subPermClassSet p k x 0 0 ∪
        (subPermClassSet p k x 0 1 ∪
          (subPermClassSet p k x 0 2 ∪
            (subPermClassSet p k x 1 0 ∪ subPermClassSet p k x 1 1))) := by
    ext M; simp only [mem_permSet_iff, Finset.mem_union, mem_subPermClassSet_iff]
    constructor
    · intro hperm
      have mkStratum : ∀ i₀ j₀ : Fin 3,
          (∀ i' j', lexLt (i', j') (i₀, j₀) →
            (p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i' j') →
          ¬ ((p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i₀ j₀) →
          (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))).permanent = x ∧
            (∀ i' j', lexLt (i', j') (i₀, j₀) →
              (p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i' j') ∧
            ¬ ((p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i₀ j₀) :=
        fun _ _ hlt hne ↦ ⟨hperm, hlt, hne⟩
      by_cases h00 : (p : ZMod (p ^ k)) ∣
          subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 0 0
      · by_cases h01 : (p : ZMod (p ^ k)) ∣
            subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 0 1
        · by_cases h02 : (p : ZMod (p ^ k)) ∣
              subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 0 2
          · by_cases h10 : (p : ZMod (p ^ k)) ∣
                subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 1 0
            · by_cases h11 : (p : ZMod (p ^ k)) ∣
                  subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) 1 1
              · exact False.elim (not_all_five_subPerm_dvd M h00 h01 h02 h10 h11)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (mkStratum 1 1 (by
                  intro i' j' hlt; fin_cases i' <;> fin_cases j' <;>
                    first | exact absurd hlt (by decide) | assumption) h11))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (mkStratum 1 0 (by
                intro i' j' hlt; fin_cases i' <;> fin_cases j' <;>
                  first | exact absurd hlt (by decide) | assumption) h10))))
          · exact Or.inr (Or.inr (Or.inl (mkStratum 0 2 (by
              intro i' j' hlt; fin_cases i' <;> fin_cases j' <;>
                first | exact absurd hlt (by decide) | assumption) h02)))
        · exact Or.inr (Or.inl (mkStratum 0 1 (by
            intro i' j' hlt; fin_cases i' <;> fin_cases j' <;>
              first | exact absurd hlt (by decide) | assumption) h01))
      · exact Or.inl (mkStratum 0 0 (by
          intro i' j' hlt; fin_cases i' <;> fin_cases j' <;> exact absurd hlt (by decide)) h00)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [permCount_def, hpart]
  repeat' rw [Finset.card_union_of_disjoint]
  · simp only [subPermClassCount_def]; ring
  all_goals
    try simp only [Finset.disjoint_union_right]
    repeat' constructor
    all_goals exact disjoint_subPermClassSet x (by decide)

private def addEntry {R : Type*} [AddZeroClass R] (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3)
    (Δ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r c ↦ A r c + if r = i ∧ c = j then Δ else 0

private theorem subPerm_addEntry_self {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 3) (Δ : R) : subPerm (addEntry A i j Δ) i j = subPerm A i j := by
  fin_cases i <;> fin_cases j <;> simp [addEntry]

private theorem perm_addEntry {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 3) (Δ : R) :
    Matrix.permanent (addEntry A i j Δ) = Matrix.permanent A + Δ * subPerm A i j := by
  fin_cases i <;> fin_cases j <;> simp [addEntry, perm_fin_three] <;> ring

private theorem det_addEntry_exists {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 3) (Δ : R) :
    ∃ c : R, Matrix.det (addEntry A i j Δ) = Matrix.det A + Δ * c := by
  refine ⟨Matrix.det (addEntry A i j 1) - Matrix.det A, ?_⟩
  fin_cases i <;> fin_cases j <;> simp [addEntry, Matrix.det_fin_three] <;> ring

private theorem subPerm_addEntry_exists {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (i j i' j' : Fin 3) (Δ : R) :
    ∃ c : R, subPerm (addEntry A i j Δ) i' j' = subPerm A i' j' + Δ * c := by
  refine ⟨subPerm (addEntry A i j 1) i' j' - subPerm A i' j', ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp [addEntry] <;> ring

private noncomputable def invUnitModPrime {p k : ℕ} [Fact p.Prime] (d : ZMod (p ^ k))
    (hd : ¬ ((p : ZMod (p ^ k)) ∣ d)) : ZMod (p ^ k) :=
  ((isUnit_of_not_prime_dvd hd).unit⁻¹ : (ZMod (p ^ k))ˣ).val

private noncomputable def shiftStratumMat {p k : ℕ} [Fact p.Prime] {y δ : ZMod (p ^ k)}
    {i j : Fin 3} (M : {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) //
      M ∈ subPermClassSet p k y i j}) : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) :=
  addEntry (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j
    (δ * invUnitModPrime _ (mem_subPermClassSet_iff.mp M.2).2.2)

private noncomputable def shiftStratum {p k : ℕ} [Fact p.Prime] {y δ : ZMod (p ^ k)}
    (hδ : (p : ZMod (p ^ k)) ∣ δ) {i j : Fin 3}
    (M : {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) //
      M ∈ subPermClassSet p k y i j}) :
    {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) //
      M ∈ subPermClassSet p k (y + δ) i j} := by
  have hM := mem_subPermClassSet_iff.mp M.2
  let invP := invUnitModPrime _ hM.2.2
  have hmulP : subPerm (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j * invP = 1 :=
    (isUnit_of_not_prime_dvd hM.2.2).mul_val_inv
  have hΔ : (p : ZMod (p ^ k)) ∣ δ * invP := dvd_mul_of_dvd_left hδ _
  have hdet : IsUnit (Matrix.det (shiftStratumMat (δ := δ) M)) := by
    rcases det_addEntry_exists (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j (δ * invP)
      with ⟨c, hc⟩
    change IsUnit (Matrix.det (addEntry _ i j (δ * invP))); rw [hc]
    by_cases hk : k = 0
    · subst hk
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [Subsingleton.elim (Matrix.det _ + _) 1]; exact isUnit_one
    · have : NeZero k := ⟨hk⟩
      apply isUnit_of_not_prime_dvd; intro hdvd
      have hdvd_det : (p : ZMod (p ^ k)) ∣
          Matrix.det (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) := by
        simpa using dvd_sub hdvd (dvd_mul_of_dvd_left hΔ c)
      exact not_prime_dvd_of_isUnit (Matrix.GeneralLinearGroup.det M.1).isUnit hdvd_det
  refine ⟨Matrix.GeneralLinearGroup.mk'' (shiftStratumMat (δ := δ) M) hdet, ?_⟩
  rw [mem_subPermClassSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.permanent (addEntry _ i j (δ * invP)) = y + δ
    rw [perm_addEntry, hM.1]
    calc y + δ * invP * subPerm (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j
          = y + δ * (subPerm (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j * invP) := by ring
      _ = y + δ := by rw [hmulP, mul_one]
  · intro i' j' hlt
    change (p : ZMod (p ^ k)) ∣ subPerm (addEntry _ i j (δ * invP)) i' j'
    rcases subPerm_addEntry_exists (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j i' j'
      (δ * invP) with ⟨c, hc⟩
    rw [hc]; exact dvd_add (hM.2.1 i' j' hlt) (dvd_mul_of_dvd_left hΔ c)
  · change ¬ ((p : ZMod (p ^ k)) ∣ subPerm (addEntry _ i j (δ * invP)) i j)
    rw [subPerm_addEntry_self]; exact hM.2.2

/-- Explicit bijection $\psi_{ij} : G(p^k, 0, i, j) \simeq G(p^k, x, i, j)$ whenever $p \mid x$
(Section 2, proof of Lemma 2). -/
noncomputable def subPermClassSetEquivOfDvd {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) (i j : Fin 3) :
    {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) // M ∈ subPermClassSet p k 0 i j} ≃
      {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) //
        M ∈ subPermClassSet p k x i j} where
  toFun M := ⟨(shiftStratum hx M).1, by simpa using (shiftStratum hx M).2⟩
  invFun M := ⟨(shiftStratum (dvd_neg.mpr hx) M).1, by
    simpa using (shiftStratum (dvd_neg.mpr hx) M).2⟩
  left_inv M := by
    ext r c
    have hP : subPerm ((shiftStratum hx M).1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j =
        subPerm (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j := subPerm_addEntry_self _ i j _
    change ((M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) r c +
      if r = i ∧ c = j then x * invUnitModPrime _ _ else 0) +
      (if r = i ∧ c = j then -x * invUnitModPrime _ _ else 0) =
      (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) r c
    simp only [hP]
    split_ifs <;> [simp only [neg_mul, add_neg_cancel_right]; simp only [add_zero]]
  right_inv M := by
    ext r c
    have hP : subPerm ((shiftStratum (dvd_neg.mpr hx) M).1 :
          Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j =
        subPerm (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j := subPerm_addEntry_self _ i j _
    change ((M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) r c +
      if r = i ∧ c = j then -x * invUnitModPrime _ _ else 0) +
      (if r = i ∧ c = j then x * invUnitModPrime _ _ else 0) =
      (M.1 : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) r c
    simp only [hP]
    split_ifs <;> [simp only [neg_mul, neg_add_cancel_right]; simp only [add_zero]]

theorem subPermClassCount_zero_eq_of_dvd {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) (i j : Fin 3) :
    subPermClassCount p k 0 i j = subPermClassCount p k x i j := by
  rw [subPermClassCount_def, subPermClassCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (subPermClassSetEquivOfDvd hx i j)

/-- **Lemma 2 (`lem:0x`)**: for any prime $p$ and $k, x$ with $p \mid x$,
$g(p^k, 0) = g(p^k, x)$. -/
theorem permCount_prime_pow_zero_eq_of_dvd {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : (p : ZMod (p ^ k)) ∣ x) : permCount (p ^ k) 0 = permCount (p ^ k) x := by
  by_cases hk : k = 0
  · subst hk; have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim x 0]
  · have : NeZero k := ⟨hk⟩
    simp only [permCount_eq_sum_five_strata, subPermClassCount_zero_eq_of_dvd hx]

theorem permCount_prime_pow_zero_eq_of_nat_dvd {p k x : ℕ} [Fact p.Prime] (hx : p ∣ x) :
    permCount (p ^ k) 0 = permCount (p ^ k) (x : ZMod (p ^ k)) :=
  permCount_prime_pow_zero_eq_of_dvd (Nat.cast_dvd_cast hx)

/-- **Theorem 2 (`thm:th2`)**: $g(p^k, x)$ assumes only the two values $g(p^k, 0)$ (when $p \mid x$)
and $g(p^k, 1)$ (when $p \nmid x$). -/
theorem permCount_prime_pow_two_values (p k : ℕ) [Fact p.Prime] [NeZero k] (x : ZMod (p ^ k))
    [Decidable ((p : ZMod (p ^ k)) ∣ x)] :
    permCount (p ^ k) x =
      if (p : ZMod (p ^ k)) ∣ x then permCount (p ^ k) 0 else permCount (p ^ k) 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne k) with ⟨m, rfl⟩
  by_cases hx : (p : ZMod (p ^ (m + 1))) ∣ x
  · simp only [hx, ↓reduceIte]; exact (permCount_prime_pow_zero_eq_of_dvd hx).symm
  · simp only [hx, ↓reduceIte]
    have hndvd : ¬ p ∣ x.val := by
      rintro ⟨q, hq⟩; apply hx; refine ⟨(q : ZMod (p ^ (m + 1))), ?_⟩
      rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact permCount_prime_pow_unit_eq_one hndvd

theorem permCount_prime_pow_nat_two_values (p k x : ℕ) [Fact p.Prime] [NeZero k] :
    permCount (p ^ k) (x : ZMod (p ^ k)) =
      if p ∣ x then permCount (p ^ k) 0 else permCount (p ^ k) 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne k) with ⟨m, rfl⟩
  split_ifs with hx
  · exact (permCount_prime_pow_zero_eq_of_nat_dvd hx).symm
  · exact permCount_prime_pow_unit_eq_one hx

private theorem sum_range_totient_prime_pow (p m : ℕ) [Fact p.Prime] :
    ∑ i ∈ Finset.range (m + 1), Nat.totient (p ^ i) = p ^ m := by
  have hp : p.Prime := Fact.out
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow hp (Nat.succ_pos m)]
    have h1 : 1 ≤ p := hp.one_lt.le
    calc p ^ m + p ^ m * (p - 1) = p ^ m * (1 + (p - 1)) := by ring
      _ = p ^ (m + 1) := by rw [Nat.add_sub_of_le h1, ← pow_succ]

/-- Two-term telescoping expansion of $|GL_3(\mathbb{Z}/p^k\mathbb{Z})|$ (Section 1). -/
theorem card_GL3_prime_pow_two_term (p k : ℕ) [Fact p.Prime] [NeZero k] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) =
      p ^ (k - 1) * permCount (p ^ k) 0 + (p ^ k - p ^ (k - 1)) * permCount (p ^ k) 1 := by
  have hp : p.Prime := Fact.out
  have hk_ne : k ≠ 0 := NeZero.ne k
  rw [card_GL3_prime_pow_partition, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.cast_one,
    Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hk_ne)]
  have hpk : p ^ k - p ^ (k - 1) = p ^ (k - 1) * (p - 1) := by
    have hpow : p ^ k = p ^ (k - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)]
    rw [hpow, Nat.mul_sub_left_distrib, mul_one]
  rw [← hpk, Finset.sum_congr rfl (fun i hi ↦ ?_), ← Finset.sum_mul]
  · have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)).symm
    have hsum : ∑ i ∈ Finset.range k, Nat.totient (p ^ i) = p ^ (k - 1) := by
      conv_lhs => rw [hk_eq]; exact sum_range_totient_prime_pow p (k - 1)
    rw [hsum]
  · rw [Finset.mem_range] at hi
    rw [← permCount_prime_pow_zero_eq_of_nat_dvd (dvd_pow_self p (by omega))]

private theorem card_zmod_prime_dvd (p k : ℕ) [Fact p.Prime] [NeZero k]
    [DecidablePred fun y : ZMod (p ^ k) ↦ (p : ZMod (p ^ k)) ∣ y] :
    (Finset.univ.filter fun y : ZMod (p ^ k) ↦ (p : ZMod (p ^ k)) ∣ y).card = p ^ (k - 1) := by
  have hp : p.Prime := Fact.out
  have hk_ne : k ≠ 0 := NeZero.ne k
  have hpk : p ^ k = p * p ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)]
  let mulP : ZMod (p ^ (k - 1)) → ZMod (p ^ k) :=
    fun q ↦ (p : ZMod (p ^ k)) * (q.val : ZMod (p ^ k))
  have hc : ∀ q : ZMod (p ^ (k - 1)), (mulP q).val = p * q.val := fun q ↦ by
    have hlt : p * q.val < p ^ k := hpk ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp.pos
    simp only [mulP, ← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hinj : Function.Injective mulP := fun q₁ q₂ h ↦ by
    have hval := congrArg ZMod.val h; rw [hc, hc] at hval
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos hval)
  have heq : (Finset.univ.filter fun y : ZMod (p ^ k) ↦ (p : ZMod (p ^ k)) ∣ y) =
      Finset.univ.image mulP := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mulP]
    constructor
    · intro hy
      have hval0 : (ZMod.castHom (dvd_pow_self p hk_ne) (ZMod p) y).val = 0 := by
        rw [(prime_dvd_iff_red_eq_zero y).mp hy, ZMod.val_zero]
      rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.val_natCast] at hval0
      rcases Nat.dvd_of_mod_eq_zero hval0 with ⟨q, hq⟩
      have hq_lt : q < p ^ (k - 1) :=
        Nat.lt_of_mul_lt_mul_left (by rw [← hq, ← hpk]; exact ZMod.val_lt y)
      refine ⟨(q : ZMod (p ^ (k - 1))), ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt, ← ZMod.natCast_zmod_val y, hq, Nat.cast_mul]
    · rintro ⟨q, rfl⟩; exact dvd_mul_right _ _
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

/-- Cardinality of $G_{p^k} = \bigcup_{p \mid x} G(p^k, x)$ via fibers over $p \mid x$:
$|G_{p^k}| = p^{k-1} g(p^k, 0)$ (Section 3). -/
theorem card_primeMultPermSet_eq_mul_zero (p k : ℕ) [Fact p.Prime] [NeZero k] :
    (primeMultPermSet p k).card = p ^ (k - 1) * permCount (p ^ k) 0 := by
  classical
  let multSet := Finset.univ.filter fun y : ZMod (p ^ k) ↦ (p : ZMod (p ^ k)) ∣ y
  have heq : primeMultPermSet p k = multSet.biUnion (permSet (p ^ k)) := by
    ext M; simp [multSet, mem_primeMultPermSet_iff, mem_permSet_iff]
  rw [heq, Finset.card_biUnion]
  · have hconst : ∀ y ∈ multSet, (permSet (p ^ k) y).card = permCount (p ^ k) 0 := fun y hy ↦ by
      rw [← permCount_def]
      exact (permCount_prime_pow_zero_eq_of_dvd (Finset.mem_filter.mp hy).2).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_zmod_prime_dvd, smul_eq_mul]
  · intro y₁ _ y₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro M h1 h2
    rw [mem_permSet_iff] at h1 h2; exact hne (h1.symm.trans h2)

private theorem card_preimage_red_proj (p k : ℕ) [Fact p.Prime] [NeZero k]
    (T : Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod p))) :
    (Finset.univ.filter fun B : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
      Matrix.GeneralLinearGroup.map
        (ZMod.castHom (dvd_pow_self p (NeZero.ne k)) (ZMod p)) B ∈ T).card =
      p ^ (9 * (k - 1)) * T.card := by
  classical
  have hp : p.Prime := Fact.out
  have hk_ne : k ≠ 0 := NeZero.ne k
  have hpk : p ^ k = p * p ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)]
  let red : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk_ne) (ZMod p)
  let proj : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) →*
      Matrix.GeneralLinearGroup (Fin 3) (ZMod p) := Matrix.GeneralLinearGroup.map red
  have hred_nat : ∀ n : ℕ, red (n : ZMod (p ^ k)) = (n : ZMod p) := fun n ↦ map_natCast red n
  have hred_val : ∀ u : ZMod (p ^ k), (red u).val = u.val % p := fun u ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val u]; rw [hred_nat, ZMod.val_natCast]
  have hred_unit : ∀ u : ZMod (p ^ k), IsUnit (red u) ↔ IsUnit u := fun u ↦ by
    by_cases h0 : (p : ZMod (p ^ k)) ∣ u
    · refine ⟨fun hu ↦ ?_, fun hu ↦ absurd h0 (not_prime_dvd_of_isUnit hu)⟩
      rw [(prime_dvd_iff_red_eq_zero u).mp h0] at hu; exact absurd hu not_isUnit_zero
    · refine ⟨fun _ ↦ isUnit_of_not_prime_dvd h0, fun _ ↦ ?_⟩
      rw [isUnit_iff_ne_zero]; exact fun hr ↦ h0 ((prime_dvd_iff_red_eq_zero u).mpr hr)
  have hfib_card : ∀ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p),
      (Finset.univ.filter fun B : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
        proj B = A).card = p ^ (9 * (k - 1)) := by
    intro A
    let liftMat : (Fin 3 × Fin 3 → ZMod (p ^ (k - 1))) →
        Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) := fun E ↦
      let B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) := Matrix.of fun i j ↦
        (((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val : ZMod (p ^ k)) +
          (p : ZMod (p ^ k)) * ((E (i, j)).val : ZMod (p ^ k))
      have hB_red : B.map red = (A : Matrix (Fin 3) (Fin 3) (ZMod p)) := by
        ext i j; simp [B, hred_nat]
      have hB_unit : IsUnit (Matrix.det B) := by
        rw [← hred_unit, RingHom.map_det]; change IsUnit (Matrix.det (B.map red))
        rw [hB_red]; exact (Matrix.GeneralLinearGroup.det A).isUnit
      Matrix.GeneralLinearGroup.mk'' B hB_unit
    have h_eq : (Finset.univ.filter fun B : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
        proj B = A) = Finset.univ.image liftMat := by
      ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hBA
        have h_entry : ∀ i j, ∃ e : ZMod (p ^ (k - 1)),
            (B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j =
              (((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val : ZMod (p ^ k)) +
                (p : ZMod (p ^ k)) * (e.val : ZMod (p ^ k)) := by
          intro i j
          have hred_ij : red ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j) =
              (A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j :=
            congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) ↦
              (M : Matrix (Fin 3) (Fin 3) (ZMod p)) i j) hBA
          have hmod : ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j).val % p =
              ((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val := by rw [← hred_val, hred_ij]
          have hdiv := Nat.div_add_mod ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j).val p
          rw [hmod] at hdiv
          let q : ℕ := ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j).val / p
          have hq_lt : q < p ^ (k - 1) := Nat.div_lt_of_lt_mul (hpk ▸ ZMod.val_lt _)
          refine ⟨(q : ZMod (p ^ (k - 1))), ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
          have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ k)) hdiv
          push_cast at hcast; rw [ZMod.natCast_zmod_val, add_comm] at hcast; exact hcast.symm
        choose E hE using h_entry; refine ⟨fun ij ↦ E ij.1 ij.2, ?_⟩
        ext i j; exact (hE i j).symm
      · rintro ⟨E, rfl⟩; ext i j; simp [proj, liftMat, hred_nat]
    have hinj : Function.Injective liftMat := fun E₁ E₂ h ↦ by
      ext ⟨i, j⟩
      have hij : (((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val : ZMod (p ^ k)) +
          (p : ZMod (p ^ k)) * ((E₁ (i, j)).val : ZMod (p ^ k)) =
          (((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val : ZMod (p ^ k)) +
          (p : ZMod (p ^ k)) * ((E₂ (i, j)).val : ZMod (p ^ k)) :=
        congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
          (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j) h
      have hval := congrArg ZMod.val (add_left_cancel hij)
      have hc : ∀ e : ZMod (p ^ (k - 1)),
          ((p : ZMod (p ^ k)) * (e.val : ZMod (p ^ k))).val = p * e.val := fun e ↦ by
        have hlt : p * e.val < p ^ k := hpk ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt e) hp.pos
        rw [← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hc, hc] at hval; exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos hval)
    rw [h_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm (k - 1)]
  have hpart : (Finset.univ.filter fun B : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
      proj B ∈ T) = T.biUnion fun A ↦ Finset.univ.filter fun B ↦ proj B = A := by ext B; simp
  rw [hpart, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun A _ ↦ hfib_card A), Finset.sum_const, smul_eq_mul, mul_comm]
  · intro A₁ _ A₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro B h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.symm.trans h2)

/-- Cardinality of $G_{p^k}$ via reduction modulo $p$: $|G_{p^k}| = p^{9(k-1)} g(p, 0)$
(Section 3). -/
theorem card_primeMultPermSet_eq_lift (p k : ℕ) [Fact p.Prime] [NeZero k] :
    (primeMultPermSet p k).card = p ^ (9 * (k - 1)) * permCount p 0 := by
  let red : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (NeZero.ne k)) (ZMod p)
  have heq : primeMultPermSet p k =
      Finset.univ.filter fun B : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
        Matrix.GeneralLinearGroup.map red B ∈ permSet p 0 := by
    ext B; simp only [mem_primeMultPermSet_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_permSet_iff, prime_dvd_iff_red_eq_zero]
    change red (Matrix.permanent (B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) = 0 ↔
      Matrix.permanent ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))).map red) = 0
    simp [perm_fin_three, map_add, map_mul]
  rw [heq, card_preimage_red_proj, permCount_def]

private noncomputable def baseStratumSet (p : ℕ) [Fact p.Prime] (i j : Fin 3) :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := by
  classical
  exact Finset.univ.filter fun A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) ↦
    Matrix.permanent (A : Matrix (Fin 3) (Fin 3) (ZMod p)) = 0 ∧
      (∀ i' j', lexLt (i', j') (i, j) →
        subPerm (A : Matrix (Fin 3) (Fin 3) (ZMod p)) i' j' = 0) ∧
      subPerm (A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j ≠ 0

private theorem subPermClassCount_prime_pow_zero_aux (p k : ℕ) [Fact p.Prime] [NeZero k]
    (i j : Fin 3) :
    subPermClassCount p k 0 i j = p ^ (8 * (k - 1)) * (baseStratumSet p i j).card := by
  classical
  have hp : p.Prime := Fact.out
  let red : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (NeZero.ne k)) (ZMod p)
  let unionSet : Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) :=
    Finset.univ.filter fun B ↦
      (p : ZMod (p ^ k)) ∣ Matrix.permanent (B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) ∧
        (∀ i' j', lexLt (i', j') (i, j) →
          (p : ZMod (p ^ k)) ∣ subPerm (B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i' j') ∧
        ¬ ((p : ZMod (p ^ k)) ∣ subPerm (B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j)
  have h1 : unionSet.card = p ^ (k - 1) * subPermClassCount p k 0 i j := by
    let multSet := Finset.univ.filter fun y : ZMod (p ^ k) ↦ (p : ZMod (p ^ k)) ∣ y
    have heq : unionSet = multSet.biUnion fun y ↦ subPermClassSet p k y i j := by
      ext B; simp only [unionSet, multSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, mem_subPermClassSet_iff]
      exact ⟨fun ⟨hpB, hlt, hne⟩ ↦ ⟨_, hpB, rfl, hlt, hne⟩,
        fun ⟨_, hy, rfl, hlt, hne⟩ ↦ ⟨hy, hlt, hne⟩⟩
    rw [heq, Finset.card_biUnion]
    · have hconst : ∀ y ∈ multSet,
          (subPermClassSet p k y i j).card = subPermClassCount p k 0 i j := fun y hy ↦ by
        rw [← subPermClassCount_def]
        exact (subPermClassCount_zero_eq_of_dvd (Finset.mem_filter.mp hy).2 i j).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_zmod_prime_dvd, smul_eq_mul]
    · intro y₁ _ y₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro B h1B h2B
      rw [mem_subPermClassSet_iff] at h1B h2B; exact hne (h1B.1.symm.trans h2B.1)
  have h2 : unionSet.card = p ^ (9 * (k - 1)) * (baseStratumSet p i j).card := by
    have heq : unionSet =
        Finset.univ.filter fun B : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
          Matrix.GeneralLinearGroup.map red B ∈ baseStratumSet p i j := by
      ext B; simp only [unionSet, baseStratumSet, Finset.mem_filter, Finset.mem_univ, true_and,
        prime_dvd_iff_red_eq_zero]
      change red (Matrix.permanent (B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) = 0 ∧
        (∀ i' j', lexLt (i', j') (i, j) →
          red (subPerm (B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i' j') = 0) ∧
        red (subPerm (B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j) ≠ 0 ↔
        Matrix.permanent ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))).map red) = 0 ∧
        (∀ i' j', lexLt (i', j') (i, j) →
          subPerm ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))).map red) i' j' = 0) ∧
        subPerm ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))).map red) i j ≠ 0
      simp [perm_fin_three, subPerm_map, map_add, map_mul]
    rw [heq, card_preimage_red_proj]
  have hmul : p ^ (k - 1) * subPermClassCount p k 0 i j =
      p ^ (k - 1) * (p ^ (8 * (k - 1)) * (baseStratumSet p i j).card) := by
    rw [← h1, h2, ← mul_assoc, ← pow_add]; congr 2; omega
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (k - 1)) hmul

/-- Prime-power lifting for individual stratum counts:
$g(p^k, 0, i, j) = p^{8(k-1)} g(p, 0, i, j)$ (Section 4, line 605). -/
theorem subPermClassCount_prime_pow_zero (p k : ℕ) [Fact p.Prime] [NeZero k] (i j : Fin 3) :
    subPermClassCount p k 0 i j = p ^ (8 * (k - 1)) * subPermClassCount p 1 0 i j := by
  have h1 := subPermClassCount_prime_pow_zero_aux p 1 i j
  simp only [Nat.sub_self, mul_zero, pow_zero, one_mul] at h1
  rw [subPermClassCount_prime_pow_zero_aux p k i j, h1]

/-- **Theorem 3 (`thm:th3`)**: for any prime $p$ and $k \ge 1$,
$g(p^k, 0) = p^{8(k-1)} g(p, 0)$. -/
theorem permCount_prime_pow_zero (p k : ℕ) [Fact p.Prime] [NeZero k] :
    permCount (p ^ k) 0 = p ^ (8 * (k - 1)) * permCount p 0 := by
  have hmul : p ^ (k - 1) * permCount (p ^ k) 0 =
      p ^ (k - 1) * (p ^ (8 * (k - 1)) * permCount p 0) := by
    rw [← card_primeMultPermSet_eq_mul_zero, card_primeMultPermSet_eq_lift, ← mul_assoc, ← pow_add]
    congr 2; omega
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos (k - 1)) hmul

/-- **Theorem 1 (`thm:th1`, non-divisible branch)**: for any prime $p$ and $k \ge 1$,
$g(p^k, 1) = \frac{p^{8(k-1)} (|GL_3(\mathbb{Z}/p\mathbb{Z})| - g(p, 0))}{p - 1}$. -/
theorem permCount_prime_pow_one (p k : ℕ) [Fact p.Prime] [NeZero k] :
    permCount (p ^ k) 1 =
      (p ^ (8 * (k - 1)) *
        (Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) - permCount p 0)) /
      (p - 1) := by
  have hp : p.Prime := Fact.out
  have hgl := card_GL3_prime_pow p k
  rw [card_GL3_prime_pow_two_term p k, permCount_prime_pow_zero p k] at hgl
  have hpk : p ^ k - p ^ (k - 1) = p ^ (k - 1) * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))]
  have hpow9 : p ^ (9 * (k - 1)) = p ^ (k - 1) * p ^ (8 * (k - 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hpk, hpow9, mul_assoc (p ^ (k - 1)) (p - 1),
    mul_assoc (p ^ (k - 1)) (p ^ (8 * (k - 1))), ← mul_add] at hgl
  have hcancel := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (k - 1)) hgl
  have hsub : (p - 1) * permCount (p ^ k) 1 =
      p ^ (8 * (k - 1)) *
        (Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) - permCount p 0) := by
    rw [Nat.mul_sub_left_distrib]; exact Nat.eq_sub_of_add_eq' hcancel
  rw [← hsub, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]

/-- **Theorem 1 (`thm:th1`)**: closed-form formula for $g(p^k, x)$ for any prime $p$, $k \ge 1$,
and $x \in \mathbb{N}$. -/
theorem permCount_prime_pow (p k x : ℕ) [Fact p.Prime] [NeZero k] :
    permCount (p ^ k) (x : ZMod (p ^ k)) =
      if p ∣ x then p ^ (8 * (k - 1)) * permCount p 0
      else (p ^ (8 * (k - 1)) *
        (Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) - permCount p 0)) /
        (p - 1) := by
  rw [permCount_prime_pow_nat_two_values, permCount_prime_pow_zero, permCount_prime_pow_one]

end Papers.arxiv_2105_03602
