module

/- Source paper attribution (adapted work):
   Title: Congruence modulo 4 for Andrews' integer partition with even parts below odd parts
   Creators: Dandan Chen, Rong Chen
   Source: arXiv:2110.12682 (2021-10-25), https://arxiv.org/abs/2110.12682
   Copyright: Copyright © 2021 Dandan Chen, Rong Chen
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Eisenstein
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Split-Prime Matrix Realizations of the Eisenstein Quaternion Order

This internal module realizes `EisensteinQuaternion ⧸ (p)` as the `2 × 2` matrix algebra over
`ZMod p` for primes `p ≠ 2, 3`, supporting the prime-shell conjugation counts in
`Papers.arxiv_2110_12682.EisensteinVenkov`.
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open EisensteinQuaternion Polynomial
open scoped Quaternion

/-- `2 × 2` matrices over `ZMod p` represented as nested pairs. -/
abbrev Mat2 (p : ℕ) := (ZMod p × ZMod p) × (ZMod p × ZMod p)

/-- Entrywise addition on `Mat2 p`. -/
def matAdd {p : ℕ} (A B : Mat2 p) : Mat2 p :=
  ((A.1.1 + B.1.1, A.1.2 + B.1.2), (A.2.1 + B.2.1, A.2.2 + B.2.2))

/-- Matrix multiplication on `Mat2 p`. -/
def matMul {p : ℕ} (A B : Mat2 p) : Mat2 p :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

/-- Determinant of a `2 × 2` matrix in `Mat2 p`. -/
def matDet {p : ℕ} (A : Mat2 p) : ZMod p := A.1.1 * A.2.2 - A.1.2 * A.2.1

/-- Classical adjugate on `Mat2 p`. -/
def matAdj {p : ℕ} (A : Mat2 p) : Mat2 p := ((A.2.2, -A.1.2), (-A.2.1, A.1.1))

/-- Definitional expansion of `matAdd`. -/
theorem matAdd_def {p : ℕ} (A B : Mat2 p) :
    matAdd A B = ((A.1.1 + B.1.1, A.1.2 + B.1.2), (A.2.1 + B.2.1, A.2.2 + B.2.2)) := rfl

/-- Definitional expansion of `matMul`. -/
theorem matMul_def {p : ℕ} (A B : Mat2 p) :
    matMul A B = ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
      (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2)) := rfl

/-- Definitional expansion of `matDet`. -/
theorem matDet_def {p : ℕ} (A : Mat2 p) :
    matDet A = A.1.1 * A.2.2 - A.1.2 * A.2.1 := rfl

/-- Definitional expansion of `matAdj`. -/
theorem matAdj_def {p : ℕ} (A : Mat2 p) :
    matAdj A = ((A.2.2, -A.1.2), (-A.2.1, A.1.1)) := rfl

/-- Reduced norm on `ℍ[ZMod p,-1,-1,-1]` corresponding to `EisensteinQuaternion.normSq`. -/
def normSqZMod {p : ℕ} (q : ℍ[ZMod p,-1,-1,-1]) : ZMod p :=
  q.re ^ 2 - q.re * q.imI + q.imI ^ 2 + q.imJ ^ 2 - q.imJ * q.imK + q.imK ^ 2

/-- Reduction modulo `p` from `EisensteinQuaternion` to `ℍ[ZMod p,-1,-1,-1]`. -/
def modPRingHom (p : ℕ) : EisensteinQuaternion →+* ℍ[ZMod p,-1,-1,-1] where
  toFun x := ⟨x.a, x.b, x.c, x.d⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Reduction modulo `p` commutes with quaternion conjugation. -/
theorem modPRingHom_star (p : ℕ) (x : EisensteinQuaternion) :
    modPRingHom p (star x) = star (modPRingHom p x) := by
  ext <;> simp [modPRingHom, sub_eq_add_neg]

/-- `modPRingHom p x = 0` holds if and only if `CoordDvd p x`. -/
theorem modPRingHom_eq_zero_iff {p : ℕ} (x : EisensteinQuaternion) :
    modPRingHom p x = 0 ↔ CoordDvd p x := by
  rw [QuaternionAlgebra.ext_iff]; simp [modPRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Reduced norm commutes with `modPRingHom p`. -/
theorem normSqZMod_modPRingHom (p : ℕ) (x : EisensteinQuaternion) :
    normSqZMod (modPRingHom p x) = (x.normSq : ZMod p) := by
  simp [normSqZMod, modPRingHom, normSq_def]

/-- Canonical lift of `ℍ[ZMod p,-1,-1,-1]` to `EisensteinQuaternion`. -/
def zmodLift (p : ℕ) (q : ℍ[ZMod p,-1,-1,-1]) : EisensteinQuaternion :=
  ⟨q.re.val, q.imI.val, q.imJ.val, q.imK.val⟩

/-- `zmodLift p` is a right inverse to `modPRingHom p`. -/
theorem modPRingHom_zmodLift {p : ℕ} [NeZero p] (q : ℍ[ZMod p,-1,-1,-1]) :
    modPRingHom p (zmodLift p q) = q := by ext <;> simp [modPRingHom, zmodLift]

/-- In `ZMod p` for `p ≠ 2`, `2 ≠ 0`. -/
theorem zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

/-- In `ZMod p` for `p ≠ 3`, `3 ≠ 0`. -/
theorem zmod_three_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h; have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
  exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private lemma exists_sq_add_three_mul_sq_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) : ∃ s t : ZMod p, s ^ 2 + 3 * t ^ 2 = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n p]; exact hp2
  have h1 : degree (C (1 : ZMod p) * X ^ 2 + C (1 : ZMod p)) = 2 := by
    rw [degree_add_C (by rw [degree_C_mul_X_pow 2 one_ne_zero]; norm_num),
      degree_C_mul_X_pow 2 one_ne_zero]; rfl
  have h3 : degree (C (3 : ZMod p) * X ^ 2 + C (0 : ZMod p)) = 2 := by
    rw [degree_add_C (by rw [degree_C_mul_X_pow 2 (zmod_three_ne_zero hp3)]; norm_num),
      degree_C_mul_X_pow 2 (zmod_three_ne_zero hp3)]; rfl
  obtain ⟨s, t, hst⟩ := FiniteField.exists_root_sum_quadratic h1 h3
    (FiniteField.odd_card_of_char_ne_two hchar)
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, map_one, map_zero, eval_one,
    one_mul, add_zero] at hst
  exact ⟨s, t, by linear_combination hst⟩

private def quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) : ℍ[ZMod p,-1,-1,-1] ≃ Mat2 p where
  toFun q :=
    ((q.re - q.imI / 2 + s * q.imJ - (s + 3 * t) * q.imK / 2,
      -3 * q.imI / 2 + 3 * t * q.imJ + 3 * (s - t) * q.imK / 2),
     (q.imI / 2 + t * q.imJ + (s - t) * q.imK / 2,
      q.re - q.imI / 2 - s * q.imJ + (s + 3 * t) * q.imK / 2))
  invFun M :=
    let q1 := M.2.1 - M.1.2 / 3
    let u := M.1.1 - M.2.2
    let v := M.2.1 + M.1.2 / 3
    ⟨(M.1.1 + M.2.2 + q1) / 2, q1, -((s - t) * u + (s + 3 * t) * v) / 2, t * u - s * v⟩
  left_inv q := by
    have h2 := zmod_two_ne_zero hp2; have h3 := zmod_three_ne_zero hp3
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp
    · ring
    · ring
    · linear_combination -4 * q.imJ * hst
    · linear_combination -2 * q.imK * hst
  right_inv M := by
    have h2 := zmod_two_ne_zero hp2; have h3 := zmod_three_ne_zero hp3
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp <;> field_simp
    · linear_combination -3 * (M.1.1 - M.2.2) * hst
    · linear_combination -(3 * M.2.1 + M.1.2) * hst
    · linear_combination -(3 * M.2.1 + M.1.2) * hst
    · linear_combination 3 * (M.1.1 - M.2.2) * hst

private lemma quatToMat2_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) : quatToMat2 hp2 hp3 hst 0 = ((0, 0), (0, 0)) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [quatToMat2]

private lemma quatToMat2_add {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) (x y : ℍ[ZMod p,-1,-1,-1]) :
    quatToMat2 hp2 hp3 hst (x + y) =
      matAdd (quatToMat2 hp2 hp3 hst x) (quatToMat2 hp2 hp3 hst y) := by
  have h2 := zmod_two_ne_zero hp2
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp [quatToMat2, matAdd] <;>
    field_simp <;> ring

private lemma quatToMat2_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) (x y : ℍ[ZMod p,-1,-1,-1]) :
    quatToMat2 hp2 hp3 hst (x * y) =
      matMul (quatToMat2 hp2 hp3 hst x) (quatToMat2 hp2 hp3 hst y) := by
  have h2 := zmod_two_ne_zero hp2
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [quatToMat2, matMul, Equiv.coe_fn_mk, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    field_simp
  · linear_combination -((2 * x.imJ - x.imK) * (2 * y.imJ - y.imK) + 3 * x.imK * y.imK) * hst
  · linear_combination -3 * ((2 * x.imJ - x.imK) * y.imK - x.imK * (2 * y.imJ - y.imK)) * hst
  · linear_combination ((2 * x.imJ - x.imK) * y.imK - x.imK * (2 * y.imJ - y.imK)) * hst
  · linear_combination -((2 * x.imJ - x.imK) * (2 * y.imJ - y.imK) + 3 * x.imK * y.imK) * hst

private lemma quatToMat2_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) (x : ℍ[ZMod p,-1,-1,-1]) :
    quatToMat2 hp2 hp3 hst (star x) = matAdj (quatToMat2 hp2 hp3 hst x) := by
  have h2 := zmod_two_ne_zero hp2
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [quatToMat2, matAdj, Equiv.coe_fn_mk, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] <;>
    field_simp <;> ring

private lemma matDet_quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {s t : ZMod p}
    (hst : s ^ 2 + 3 * t ^ 2 = -1) (x : ℍ[ZMod p,-1,-1,-1]) :
    matDet (quatToMat2 hp2 hp3 hst x) = normSqZMod x := by
  have h2 := zmod_two_ne_zero hp2
  simp only [quatToMat2, matDet, normSqZMod, Equiv.coe_fn_mk]; field_simp
  linear_combination -((2 * x.imJ - x.imK) ^ 2 + 3 * x.imK ^ 2) * hst

/-- Star-algebra isomorphism data realizing `ℍ[ZMod p,-1,-1,-1]` as `Mat2 p`. -/
structure QuatMat2Equiv (p : ℕ) where
  /-- Underlying equivalence of types. -/
  equiv : ℍ[ZMod p,-1,-1,-1] ≃ Mat2 p
  /-- Preservation of zero. -/
  map_zero : equiv 0 = ((0, 0), (0, 0))
  /-- Preservation of addition. -/
  map_add : ∀ x y, equiv (x + y) = matAdd (equiv x) (equiv y)
  /-- Preservation of multiplication. -/
  map_mul : ∀ x y, equiv (x * y) = matMul (equiv x) (equiv y)
  /-- Preservation of quaternion conjugation as matrix adjugate. -/
  map_star : ∀ x, equiv (star x) = matAdj (equiv x)
  /-- Compatibility of reduced norm and matrix determinant. -/
  det_eq : ∀ x, matDet (equiv x) = normSqZMod x

/-- Every prime `p ≠ 2, 3` admits a split-matrix realization `QuatMat2Equiv p`. -/
theorem exists_quatMat2Equiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Nonempty (QuatMat2Equiv p) := by
  obtain ⟨s, t, hst⟩ := exists_sq_add_three_mul_sq_eq_neg_one (p := p) hp2 hp3
  exact ⟨⟨quatToMat2 hp2 hp3 hst, quatToMat2_zero hp2 hp3 hst, quatToMat2_add hp2 hp3 hst,
    quatToMat2_mul hp2 hp3 hst, quatToMat2_star hp2 hp3 hst, matDet_quatToMat2 hp2 hp3 hst⟩⟩

end Papers.arxiv_2110_12682
