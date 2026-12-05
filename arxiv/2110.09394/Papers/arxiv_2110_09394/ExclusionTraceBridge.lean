module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import Papers.arxiv_2110_09394.ExclusionClusterDet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Algebraic `[u^0]` Exclusion-Hamiltonian-to-Open-Matrix-Trace Correspondence

Formalization of the algebraic `[u^0]` trace bridge connecting general `g`-exclusion quantum torus
Hamiltonians `H = F(u)v + v^(1 - g) G(u)` (``, `OuvryPolychronakos.tex:555-568`)
to open banded transfer-matrix traces and cluster coefficients `clusterCoeffB`, following
Ouvry--Polychronakos (*Signed area enumeration for lattice walks*, `arXiv:2110.09394v3`):

* `laurentScaleQ`: `R`-algebra automorphism of `LaurentPolynomial R` scaling `T a ↦ Q^(m*a) T a`
  while preserving `.coeff 0`.
* `torusOfLaurent`: `R`-algebra embedding `LaurentPolynomial R →ₐ[R] QuantumTorus Q` mapping
  `T a ↦ x^a` and satisfying the Weyl commutation relation with `y^k`.
* `constTerm_quantumExclusionHamiltonian_pow_eq_trace_sub`: bijection between height-balanced
  `g`-exclusion words of length `g * n` and banded cycles hitting the top row `M + g - 1` of
  `openBandedMatrixN g f gfn (M + g)`, equating `QuantumTorus.constTerm Q (H ^ (g * n))` with
  the `[u^0]` coefficient of `Tr(M_{M+g}^{g*n}) - Tr(M_{M+g-1}^{g*n})`.
* `openBandedMatrixN_charpolyRev_eq_openExclusionMatrix`,
  `trace_openBandedMatrixN_pow_eq_clusterCoeffB`, and
  `constTerm_quantumExclusionHamiltonian_pow_eq_clusterCoeffB_sub`: identification with
  `clusterCoeffB g s (M + 1) n - clusterCoeffB g s M n` over any commutative `ℚ`-algebra `R`.
-/

public section

namespace Papers.arxiv_2110_09394

open Finset

private noncomputable def laurentScaleHom {R : Type*} [CommRing R] (Q : Rˣ) (m : ℤ) :
    Multiplicative ℤ →* LaurentPolynomial R where
  toFun a :=
    LaurentPolynomial.C ((Q ^ (m * Multiplicative.toAdd a) : Rˣ) : R) *
      LaurentPolynomial.T (Multiplicative.toAdd a)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, mul_add, zpow_add, Units.val_mul, map_mul, LaurentPolynomial.T_add]
    ring

private noncomputable def laurentScaleAlgHom {R : Type*} [CommRing R] (Q : Rˣ) (m : ℤ) :
    LaurentPolynomial R →ₐ[R] LaurentPolynomial R :=
  AddMonoidAlgebra.lift R (LaurentPolynomial R) ℤ (laurentScaleHom Q m)

private theorem laurentScaleAlgHom_C {R : Type*} [CommRing R] (Q : Rˣ) (m : ℤ) (r : R) :
    laurentScaleAlgHom Q m (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]

private theorem laurentScaleAlgHom_T {R : Type*} [CommRing R] (Q : Rˣ) (m a : ℤ) :
    laurentScaleAlgHom Q m (LaurentPolynomial.T a) =
      LaurentPolynomial.C ((Q ^ (m * a) : Rˣ) : R) * LaurentPolynomial.T a := by
  rw [LaurentPolynomial.T, laurentScaleAlgHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

private theorem laurentScaleAlgHom_comp {R : Type*} [CommRing R] (Q : Rˣ) (m₁ m₂ : ℤ) :
    (laurentScaleAlgHom Q m₁).comp (laurentScaleAlgHom Q m₂) =
      laurentScaleAlgHom Q (m₁ + m₂) := by
  apply AlgHom.ext
  intro P
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [AlgHom.comp_apply, map_add] at hp hq ⊢
    rw [hp, hq]
  | C_mul_T a r =>
    simp only [AlgHom.comp_apply, map_mul, laurentScaleAlgHom_C, laurentScaleAlgHom_T]
    rw [add_mul, zpow_add, Units.val_mul, map_mul]
    ring

private theorem laurentScaleAlgHom_zero {R : Type*} [CommRing R] (Q : Rˣ) :
    laurentScaleAlgHom Q 0 = AlgHom.id R (LaurentPolynomial R) := by
  apply AlgHom.ext
  intro P
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [AlgHom.id_apply, map_add] at hp hq ⊢
    rw [hp, hq]
  | C_mul_T a r =>
    simp [laurentScaleAlgHom_C, laurentScaleAlgHom_T]

/-- The `R`-algebra automorphism of `LaurentPolynomial R` scaling `T a ↦ Q^(m * a) * T a`. -/
noncomputable def laurentScaleQ {R : Type*} [CommRing R] (Q : Rˣ) (m : ℤ) :
    LaurentPolynomial R ≃ₐ[R] LaurentPolynomial R :=
  AlgEquiv.ofAlgHom (laurentScaleAlgHom Q m) (laurentScaleAlgHom Q (-m))
    (by rw [laurentScaleAlgHom_comp, add_neg_cancel, laurentScaleAlgHom_zero])
    (by rw [laurentScaleAlgHom_comp, neg_add_cancel, laurentScaleAlgHom_zero])

/-- Image of `LaurentPolynomial.T a` under `laurentScaleQ Q m`. -/
@[simp]
theorem laurentScaleQ_T {R : Type*} [CommRing R] (Q : Rˣ) (m a : ℤ) :
    laurentScaleQ Q m (LaurentPolynomial.T a) =
      LaurentPolynomial.C ((Q ^ (m * a) : Rˣ) : R) * LaurentPolynomial.T a :=
  laurentScaleAlgHom_T Q m a

/-- Image of `LaurentPolynomial.C r` under `laurentScaleQ Q m`. -/
theorem laurentScaleQ_C {R : Type*} [CommRing R] (Q : Rˣ) (m : ℤ) (r : R) :
    laurentScaleQ Q m (LaurentPolynomial.C r) = LaurentPolynomial.C r :=
  laurentScaleAlgHom_C Q m r

/-- Symmetry of `laurentScaleQ Q m`. -/
@[simp]
theorem laurentScaleQ_symm {R : Type*} [CommRing R] (Q : Rˣ) (m : ℤ) :
    (laurentScaleQ Q m).symm = laurentScaleQ Q (-m) := by
  ext P; rfl

/-- Composition law `laurentScaleQ Q m₁ (laurentScaleQ Q m₂ P) = laurentScaleQ Q (m₁ + m₂) P`. -/
theorem laurentScaleQ_add {R : Type*} [CommRing R] (Q : Rˣ) (m₁ m₂ : ℤ)
    (P : LaurentPolynomial R) :
    laurentScaleQ Q m₁ (laurentScaleQ Q m₂ P) = laurentScaleQ Q (m₁ + m₂) P :=
  DFunLike.congr_fun (laurentScaleAlgHom_comp Q m₁ m₂) P

/-- Zero scaling `laurentScaleQ Q 0 P = P`. -/
@[simp]
theorem laurentScaleQ_zero {R : Type*} [CommRing R] (Q : Rˣ) (P : LaurentPolynomial R) :
    laurentScaleQ Q 0 P = P :=
  DFunLike.congr_fun (laurentScaleAlgHom_zero Q) P

/-- Coefficient formula for `laurentScaleQ Q m P`. -/
@[simp]
theorem laurentScaleQ_coeff {R : Type*} [CommRing R] (Q : Rˣ) (m : ℤ)
    (P : LaurentPolynomial R) (d : ℤ) :
    (laurentScaleQ Q m P).coeff d = ((Q ^ (m * d) : Rˣ) : R) * P.coeff d := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    rw [hp, hq]
    ring
  | C_mul_T a r =>
    rw [map_mul, laurentScaleQ_C, laurentScaleQ_T, ← mul_assoc, ← map_mul,
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
    split_ifs with had
    · subst had; ring
    · simp

/-- `laurentScaleQ Q m` preserves the constant term `.coeff 0`. -/
theorem coeff_zero_laurentScaleQ {R : Type*} [CommRing R] (Q : Rˣ) (m : ℤ)
    (P : LaurentPolynomial R) :
    (laurentScaleQ Q m P).coeff 0 = P.coeff 0 := by
  simp

private noncomputable def torusOfLaurentHom {R : Type*} [CommRing R] (Q : Rˣ) :
    Multiplicative ℤ →* QuantumTorus Q where
  toFun a := ((QuantumTorus.xUnit Q ^ Multiplicative.toAdd a : (QuantumTorus Q)ˣ) :
    QuantumTorus Q)
  map_one' := by simp
  map_mul' a b := by simp only [toAdd_mul, zpow_add, Units.val_mul]

/-- The `R`-algebra embedding `LaurentPolynomial R →ₐ[R] QuantumTorus Q` mapping `T a ↦ x^a`. -/
noncomputable def torusOfLaurent {R : Type*} [CommRing R] (Q : Rˣ) :
    LaurentPolynomial R →ₐ[R] QuantumTorus Q :=
  AddMonoidAlgebra.lift R (QuantumTorus Q) ℤ (torusOfLaurentHom Q)

/-- `torusOfLaurent Q` maps `T a` to `QuantumTorus.basis a 0`. -/
@[simp]
theorem torusOfLaurent_T {R : Type*} [CommRing R] (Q : Rˣ) (a : ℤ) :
    torusOfLaurent Q (LaurentPolynomial.T a) = QuantumTorus.basis a 0 := by
  rw [LaurentPolynomial.T, torusOfLaurent, AddMonoidAlgebra.lift_single, one_smul]
  exact QuantumTorus.val_xUnit_zpow Q a

/-- `torusOfLaurent Q` maps `T 1` to `QuantumTorus.x Q`. -/
theorem torusOfLaurent_T_one {R : Type*} [CommRing R] (Q : Rˣ) :
    torusOfLaurent Q (LaurentPolynomial.T 1) = QuantumTorus.x Q := by
  rw [torusOfLaurent_T, QuantumTorus.x_def]

/-- `torusOfLaurent Q` maps `T (-1)` to `QuantumTorus.xInv Q`. -/
theorem torusOfLaurent_T_neg_one {R : Type*} [CommRing R] (Q : Rˣ) :
    torusOfLaurent Q (LaurentPolynomial.T (-1)) = QuantumTorus.xInv Q := by
  rw [torusOfLaurent_T, QuantumTorus.xInv_def]

/-- `torusOfLaurent Q` maps `C r` to `r • 1`. -/
theorem torusOfLaurent_C {R : Type*} [CommRing R] (Q : Rˣ) (r : R) :
    torusOfLaurent Q (LaurentPolynomial.C r) = r • 1 := by
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, QuantumTorus.algebraMap_eq_smul_one]

/-- The constant term of `torusOfLaurent Q P * y^h` is `P.coeff 0` when `h = 0` and `0`
otherwise. -/
theorem constTerm_torusOfLaurent_mul_yUnit_zpow {R : Type*} [CommRing R] (Q : Rˣ)
    (P : LaurentPolynomial R) (h : ℤ) :
    QuantumTorus.constTerm Q
        (torusOfLaurent Q P *
          ((QuantumTorus.yUnit Q ^ h : (QuantumTorus Q)ˣ) : QuantumTorus Q)) =
      if h = 0 then P.coeff 0 else 0 := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      hp, hq]
    split_ifs <;> simp
  | C_mul_T a r =>
    rw [map_mul (torusOfLaurent Q), torusOfLaurent_C, torusOfLaurent_T,
      QuantumTorus.val_yUnit_zpow, smul_mul_assoc, one_mul, smul_mul_assoc,
      QuantumTorus.basis_mul_basis, mul_zero, zpow_zero, Units.val_one, one_smul, add_zero,
      zero_add, map_smul, QuantumTorus.constTerm_basis, smul_eq_mul,
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
    by_cases ha : a = 0 <;> by_cases hh : h = 0
    · subst ha; subst hh; simp
    · subst ha; simp [hh]
    · subst hh; simp [ha]
    · simp [ha, hh]

/-- The constant term of `torusOfLaurent Q P` equals `P.coeff 0`. -/
theorem constTerm_torusOfLaurent {R : Type*} [CommRing R] (Q : Rˣ) (P : LaurentPolynomial R) :
    QuantumTorus.constTerm Q (torusOfLaurent Q P) = P.coeff 0 := by
  simpa using constTerm_torusOfLaurent_mul_yUnit_zpow Q P 0

/-- Weyl commutation law
`y^k * torusOfLaurent Q P = torusOfLaurent Q (laurentScaleQ Q k P) * y^k`. -/
theorem yUnit_zpow_mul_torusOfLaurent {R : Type*} [CommRing R] (Q : Rˣ) (k : ℤ)
    (P : LaurentPolynomial R) :
    ((QuantumTorus.yUnit Q ^ k : (QuantumTorus Q)ˣ) : QuantumTorus Q) * torusOfLaurent Q P =
      torusOfLaurent Q (laurentScaleQ Q k P) *
        ((QuantumTorus.yUnit Q ^ k : (QuantumTorus Q)ˣ) : QuantumTorus Q) := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | C_mul_T a r =>
    simp only [map_mul, torusOfLaurent_C, torusOfLaurent_T, laurentScaleQ_C, laurentScaleQ_T,
      QuantumTorus.val_yUnit_zpow, smul_mul_assoc, one_mul, mul_smul_comm]
    rw [QuantumTorus.basis_mul_basis, QuantumTorus.basis_mul_basis, mul_zero, zpow_zero,
      Units.val_one, one_smul, smul_smul, smul_smul, mul_comm r, add_zero, zero_add, zero_add,
      add_zero]

/-- `torusOfLaurent Q F * y Q + y^(1 - g) * torusOfLaurent Q G` matches
`quantumExclusionHamiltonian Q g (torusOfLaurent Q F) (torusOfLaurent Q G)`. -/
theorem exclusionHamiltonian_eq_torusOfLaurent {R : Type*} [CommRing R] (Q : Rˣ) (g : ℕ)
    (F G : LaurentPolynomial R) :
    torusOfLaurent Q F * QuantumTorus.y Q +
        ((QuantumTorus.yUnit Q ^ (1 - (g : ℤ)) : (QuantumTorus Q)ˣ) : QuantumTorus Q) *
          torusOfLaurent Q G =
      quantumExclusionHamiltonian Q g (torusOfLaurent Q F) (torusOfLaurent Q G) := by
  rw [quantumExclusionHamiltonian_def]

private def wordProd {S : Type*} [Monoid S] (T₀ T₁ : S) : ∀ {L : ℕ}, (Fin L → Bool) → S
  | 0, _ => 1
  | L + 1, s =>
      wordProd T₀ T₁ (fun i : Fin L ↦ s i.castSucc) * if s (Fin.last L) then T₀ else T₁

private def appendBoolEquiv (L : ℕ) : (Fin L → Bool) × Bool ≃ (Fin (L + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun s := (fun i ↦ s i.castSucc, s (Fin.last L))
  left_inv p := by ext <;> simp
  right_inv s := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp

private theorem add_pow_eq_sum_wordProd {S : Type*} [Semiring S] (T₀ T₁ : S) (L : ℕ) :
    (T₀ + T₁) ^ L = ∑ s : Fin L → Bool, wordProd T₀ T₁ s := by
  induction L with
  | zero =>
    have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
    have hsub : Subsingleton (Fin 0 → Bool) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    rw [pow_zero, Fintype.sum_eq_single Fin.elim0
      (fun s hs ↦ absurd (Subsingleton.elim s Fin.elim0) hs)]
    rfl
  | succ L ih =>
    have hsplit :
        (∑ s : Fin (L + 1) → Bool, wordProd T₀ T₁ s) =
          ∑ p : (Fin L → Bool) × Bool,
            wordProd T₀ T₁ p.1 * (if p.2 then T₀ else T₁) :=
      (Fintype.sum_equiv (appendBoolEquiv L).symm _ _ (fun _ ↦ rfl))
    rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul, hsplit,
      Fintype.sum_prod_type_right]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]

private def prefixHeight (g : ℕ) {L : ℕ} (s : Fin L → Bool) (t : Fin (L + 1)) : ℤ :=
  ∑ j : Fin L, if j.val < t.val then (if s j then (1 : ℤ) else 1 - g) else 0

private theorem prefixHeight_zero (g : ℕ) {L : ℕ} (s : Fin L → Bool) :
    prefixHeight g s 0 = 0 := by
  simp [prefixHeight]

private theorem prefixHeight_succ (g : ℕ) {L : ℕ} (s : Fin L → Bool) (i : Fin L) :
    prefixHeight g s i.succ =
      prefixHeight g s i.castSucc + if s i then (1 : ℤ) else 1 - g := by
  have hterm : ∀ j : Fin L,
      (if j.val < i.succ.val then (if s j then (1 : ℤ) else 1 - g) else 0) =
        (if j.val < i.castSucc.val then (if s j then (1 : ℤ) else 1 - g) else 0) +
          (if j = i then (if s j then (1 : ℤ) else 1 - g) else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [Fin.val_succ, Fin.val_castSucc]
    · have hne : j.val ≠ i.val := Fin.val_ne_of_ne hji
      have h1 : (j.val < i.succ.val) ↔ (j.val < i.castSucc.val) := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      by_cases hlt : j.val < i.castSucc.val
      · have hlt' : j.val < i.succ.val := h1.mpr hlt
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt').elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hji h).elim), add_zero]
      · have hlt' : ¬ j.val < i.succ.val := fun h ↦ hlt (h1.mp h)
        rw [ite_eq_right_iff.mpr (fun h ↦ (hlt' h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hji h).elim), add_zero]
  simp_rw [prefixHeight, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

private noncomputable def stepFactor {R : Type*} [CommRing R] (Q : Rˣ)
    (F G : LaurentPolynomial R) (g : ℕ) {L : ℕ} (s : Fin L → Bool) (i : Fin L) :
    LaurentPolynomial R :=
  if s i then laurentScaleQ Q (prefixHeight g s i.castSucc) F
  else laurentScaleQ Q (prefixHeight g s i.succ) G

private theorem wordProd_exclusion_eq {R : Type*} [CommRing R] (Q : Rˣ) (g : ℕ)
    (F G : LaurentPolynomial R) :
    ∀ {L : ℕ} (s : Fin L → Bool),
      wordProd (torusOfLaurent Q F * QuantumTorus.y Q)
          (((QuantumTorus.yUnit Q ^ (1 - (g : ℤ)) : (QuantumTorus Q)ˣ) : QuantumTorus Q) *
            torusOfLaurent Q G) s =
        torusOfLaurent Q (∏ i : Fin L, stepFactor Q F G g s i) *
          ((QuantumTorus.yUnit Q ^ prefixHeight g s (Fin.last L) : (QuantumTorus Q)ˣ) :
            QuantumTorus Q)
  | 0, s => by simp [wordProd, prefixHeight_zero]
  | L + 1, s => by
    let s' : Fin L → Bool := fun i ↦ s i.castSucc
    have ih := wordProd_exclusion_eq Q g F G s'
    have hpre : ∀ t : Fin (L + 1), prefixHeight g s t.castSucc = prefixHeight g s' t := by
      intro t
      rw [prefixHeight, Fin.sum_univ_castSucc]
      have hlast0 : ¬(Fin.last L).val < t.castSucc.val := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hlast0 h).elim), add_zero]
      rfl
    have hlast : prefixHeight g s (Fin.last L).castSucc = prefixHeight g s' (Fin.last L) :=
      hpre (Fin.last L)
    have hprod : ∏ i : Fin (L + 1), stepFactor Q F G g s i =
        (∏ i : Fin L, stepFactor Q F G g s' i) * stepFactor Q F G g s (Fin.last L) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsuc : i.castSucc.succ = i.succ.castSucc := Fin.succ_castSucc i
      dsimp only [stepFactor]
      rw [hpre i.castSucc, hsuc, hpre i.succ]
    rw [wordProd, ih, hprod, map_mul]
    set P := torusOfLaurent Q (∏ i : Fin L, stepFactor Q F G g s' i)
    have hsucc : prefixHeight g s (Fin.last (L + 1)) =
        prefixHeight g s' (Fin.last L) + if s (Fin.last L) then (1 : ℤ) else 1 - g := by
      rw [← Fin.succ_last, prefixHeight_succ, hlast]
    by_cases hs : s (Fin.last L) = true
    · simp only [hs, ite_true, stepFactor, hlast]
      rw [hsucc, ite_eq_left_iff.mpr (fun h ↦ (h hs).elim)]
      calc (P * ((QuantumTorus.yUnit Q ^ prefixHeight g s' (Fin.last L) : (QuantumTorus Q)ˣ) :
              QuantumTorus Q)) * (torusOfLaurent Q F * QuantumTorus.y Q)
          = P * (((QuantumTorus.yUnit Q ^ prefixHeight g s' (Fin.last L) : (QuantumTorus Q)ˣ) :
              QuantumTorus Q) * torusOfLaurent Q F) * QuantumTorus.y Q := by simp only [mul_assoc]
        _ = P * torusOfLaurent Q (laurentScaleQ Q (prefixHeight g s' (Fin.last L)) F) *
              (((QuantumTorus.yUnit Q ^ prefixHeight g s' (Fin.last L) : (QuantumTorus Q)ˣ) :
                QuantumTorus Q) * QuantumTorus.y Q) := by
              rw [yUnit_zpow_mul_torusOfLaurent]; simp only [mul_assoc]
        _ = _ := by
              rw [← QuantumTorus.val_yUnit Q, ← Units.val_mul, ← zpow_add_one]
    · simp only [hs, Bool.false_eq_true, ite_false, stepFactor]
      have hsucc' : prefixHeight g s (Fin.last L).succ =
          prefixHeight g s' (Fin.last L) + (1 - g) := by
        rw [Fin.succ_last, hsucc, ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]
      rw [← hlast, Fin.succ_last]
      calc (P * ((QuantumTorus.yUnit Q ^ prefixHeight g s (Fin.last L).castSucc :
              (QuantumTorus Q)ˣ) : QuantumTorus Q)) *
            (((QuantumTorus.yUnit Q ^ (1 - (g : ℤ)) : (QuantumTorus Q)ˣ) : QuantumTorus Q) *
              torusOfLaurent Q G)
          = P * ((((QuantumTorus.yUnit Q ^ prefixHeight g s (Fin.last L).castSucc :
                (QuantumTorus Q)ˣ) : QuantumTorus Q) *
              ((QuantumTorus.yUnit Q ^ (1 - (g : ℤ)) : (QuantumTorus Q)ˣ) : QuantumTorus Q)) *
              torusOfLaurent Q G) := by simp only [mul_assoc]
        _ = P * (((QuantumTorus.yUnit Q ^ (prefixHeight g s (Fin.last L).castSucc + (1 - g)) :
              (QuantumTorus Q)ˣ) : QuantumTorus Q) * torusOfLaurent Q G) := by
              rw [← Units.val_mul, ← zpow_add]
        _ = _ := by
              rw [yUnit_zpow_mul_torusOfLaurent, ← mul_assoc, hlast, ← hsucc', Fin.succ_last]

private theorem prefixHeight_diff_le {g n : ℕ} (hg : 2 ≤ g) {s : Fin (g * n) → Bool}
    (hs : prefixHeight g s (Fin.last (g * n)) = 0) (u t : Fin (g * n)) :
    prefixHeight g s u.castSucc - prefixHeight g s t.castSucc ≤ ((g - 1) * n : ℕ) := by
  have hcounts :
      (Finset.univ.filter fun j : Fin (g * n) ↦ s j = true).card = (g - 1) * n := by
    have hsum : ∑ j : Fin (g * n), (if s j then (1 : ℤ) else 1 - g) = 0 := by
      simpa [prefixHeight] using hs
    have hsplit : ∀ j : Fin (g * n),
        (if s j then (1 : ℤ) else 1 - g) =
          (if s j = true then (g : ℤ) else 0) + (1 - g) := by
      intro j
      cases s j
      · simp
      · simp
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hg0 : (g : ℤ) ≠ 0 := by omega
    have hmul : (g : ℤ) * ((Finset.univ.filter fun j : Fin (g * n) ↦ s j = true).card : ℤ) =
        (g : ℤ) * (((g - 1) * n : ℕ) : ℤ) := by
      push_cast [show 1 ≤ g by omega] at hsum ⊢
      linarith
    exact Int.ofNat.inj (mul_left_cancel₀ hg0 hmul)
  have hbound : ∀ (P : Fin (g * n) → Prop) [DecidablePred P],
      (∑ j : Fin (g * n), if P j then (if s j then (1 : ℤ) else 1 - g) else 0) ≤
        ((g - 1) * n : ℕ) := by
    intro P _
    calc (∑ j : Fin (g * n), if P j then (if s j then (1 : ℤ) else 1 - g) else 0)
        ≤ ∑ j : Fin (g * n), (if s j = true then (1 : ℤ) else 0) :=
          Finset.sum_le_sum fun j _ ↦ by cases s j <;> split_ifs <;> omega
      _ = ((Finset.univ.filter fun j : Fin (g * n) ↦ s j = true).card : ℤ) := by simp
      _ = ((g - 1) * n : ℕ) := by rw [hcounts]
  by_cases htu : t.val ≤ u.val
  · have hdiff : prefixHeight g s u.castSucc - prefixHeight g s t.castSucc =
        ∑ j : Fin (g * n),
          if t.val ≤ j.val ∧ j.val < u.val then (if s j then (1 : ℤ) else 1 - g) else 0 := by
      rw [prefixHeight, prefixHeight, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_castSucc]
      split_ifs <;> omega
    rw [hdiff]
    exact hbound _
  · have hsum0 : ∑ j : Fin (g * n), (if s j then (1 : ℤ) else 1 - g) = 0 := by
      simpa [prefixHeight] using hs
    have hdiff : prefixHeight g s u.castSucc - prefixHeight g s t.castSucc =
        ∑ j : Fin (g * n),
          if j.val < u.val ∨ t.val ≤ j.val then (if s j then (1 : ℤ) else 1 - g) else 0 := by
      have hut : u.val < t.val := Nat.lt_of_not_ge htu
      have hadd :
          (∑ j : Fin (g * n),
              if j.val < u.val ∨ t.val ≤ j.val then (if s j then (1 : ℤ) else 1 - g) else 0) +
            (prefixHeight g s t.castSucc - prefixHeight g s u.castSucc) =
          ∑ j : Fin (g * n), (if s j then (1 : ℤ) else 1 - g) := by
        rw [prefixHeight, prefixHeight, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_castSucc]
        split_ifs <;> omega
      linarith [hsum0]
    rw [hdiff]
    exact hbound _

private def IsValidBandedCycle (g N : ℕ) {L : ℕ} (w : Fin L → Fin (N + 1)) : Prop :=
  ∀ t : Fin L, (w t).val + 1 = (w (stepSucc t)).val ∨
    (w t).val = (w (stepSucc t)).val + (g - 1)

private instance instDecidablePredIsValidBandedCycle (g N L : ℕ) :
    DecidablePred (IsValidBandedCycle g N (L := L)) :=
  fun w ↦ decidable_of_iff
    (∀ t : Fin L, (w t).val + 1 = (w (stepSucc t)).val ∨
      (w t).val = (w (stepSucc t)).val + (g - 1))
    Iff.rfl

private theorem trace_sub_openBandedMatrixN_eq {R : Type*} [CommRing R] {g L N : ℕ}
    (hL : 1 ≤ L) (f gfn : ℕ → R) :
    (openBandedMatrixN g f gfn (N + 1) ^ L).trace -
        (openBandedMatrixN g f gfn N ^ L).trace =
      ∑ w ∈ Finset.univ.filter (fun w : Fin L → Fin (N + 1) ↦
          (∃ t : Fin L, (w t).val = N) ∧ IsValidBandedCycle g N w),
        ∏ t : Fin L, openBandedMatrixN g f gfn (N + 1) (w t) (w (stepSucc t)) := by
  classical
  rw [trace_pow_eq_sum_closed hL, trace_pow_eq_sum_closed hL]
  have hsub :
      (∑ w : Fin L → Fin N, ∏ t : Fin L, openBandedMatrixN g f gfn N (w t) (w (stepSucc t))) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin L → Fin (N + 1) ↦ ∀ t : Fin L, (w t).val < N),
          ∏ t : Fin L, openBandedMatrixN g f gfn (N + 1) (w t) (w (stepSucc t)) := by
    refine Finset.sum_bij (fun w _ t ↦ (w t).castSucc) ?_ ?_ ?_ ?_
    · intro w _; simp
    · intro w₁ _ w₂ _ heq; funext t; exact Fin.castSucc_injective N (congrFun heq t)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨fun t ↦ ⟨(w t).val, hw t⟩, Finset.mem_univ _, funext fun t ↦ Fin.ext rfl⟩
    · intro w _
      exact Finset.prod_congr rfl fun t _ ↦ by
        rw [openBandedMatrixN_apply, openBandedMatrixN_apply]; rfl
  rw [hsub]
  have hpart :
      (Finset.univ : Finset (Fin L → Fin (N + 1))) =
        Finset.univ.filter (fun w : Fin L → Fin (N + 1) ↦ ∀ t : Fin L, (w t).val < N) ∪
          Finset.univ.filter (fun w : Fin L → Fin (N + 1) ↦ ∃ t : Fin L, (w t).val = N) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    by_cases h : ∀ t : Fin L, (w t).val < N
    · exact Or.inl h
    · push Not at h
      obtain ⟨t, ht⟩ := h
      exact Or.inr ⟨t, by have := (w t).isLt; omega⟩
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun w : Fin L → Fin (N + 1) ↦ ∀ t : Fin L, (w t).val < N))
        (Finset.univ.filter (fun w : Fin L → Fin (N + 1) ↦ ∃ t : Fin L, (w t).val = N)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨t, ht⟩ := h2
    have := h1 t
    omega
  have hunion := Finset.sum_union hdisj (f := fun w : Fin L → Fin (N + 1) ↦
    ∏ t : Fin L, openBandedMatrixN g f gfn (N + 1) (w t) (w (stepSucc t)))
  rw [← hpart] at hunion
  rw [hunion, add_sub_cancel_left]
  symm
  refine Finset.sum_subset (fun w hw ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1) fun w hw hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hnot
  have hbad : ¬IsValidBandedCycle g N w := fun h ↦ hnot ⟨hw, h⟩
  simp only [IsValidBandedCycle, not_forall, not_or] at hbad
  obtain ⟨t₀, ht1, ht2⟩ := hbad
  refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
  rw [openBandedMatrixN_apply]
  simp [ht1, ht2]

private theorem prefixHeight_of_valid_cycle {g L N : ℕ} (hg : 2 ≤ g) (hL : 1 ≤ L)
    {w : Fin L → Fin (N + 1)} (hw : IsValidBandedCycle g N w) :
    ∀ k (hk : k ≤ L),
      let s : Fin L → Bool := fun t ↦ decide ((w (stepSucc t)).val = (w t).val + 1)
      prefixHeight g s ⟨k, Nat.lt_succ_of_le hk⟩ =
        (w ⟨k % L, Nat.mod_lt _ hL⟩).val - (w ⟨0, hL⟩).val := by
  intro k
  induction k with
  | zero => intro hk; simp [prefixHeight_zero]
  | succ k ih =>
    intro hk
    have hih := ih (Nat.le_of_succ_le hk)
    dsimp only at hih ⊢
    let t : Fin L := ⟨k, hk⟩
    have ht_cast : t.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
    have ht_succ : t.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    rw [← ht_succ, prefixHeight_succ, ht_cast, hih]
    have hsucc_mod : (⟨(k + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = stepSucc t := by
      ext; simp [stepSucc_val, t]
    have htw : (⟨k % L, Nat.mod_lt _ hL⟩ : Fin L) = t := by
      ext; simp [Nat.mod_eq_of_lt hk, t]
    rw [hsucc_mod, htw]
    rcases hw t with hup | hdn
    · have hdec : decide ((w (stepSucc t)).val = (w t).val + 1) = true := by simp [hup]
      rw [hdec]; simp only [ite_true]; omega
    · have hne : (w (stepSucc t)).val ≠ (w t).val + 1 := by omega
      have hdec : decide ((w (stepSucc t)).val = (w t).val + 1) = false := by simp [hne]
      rw [hdec]; simp only [Bool.false_eq_true, ite_false]; omega

/-- **Algebraic `[u^0]` exclusion-trace bridge**: for any commutative ring `R`, `Q : Rˣ`,
`g ≥ 2`, `n ≥ 1`, `M ≥ (g - 1) * n`, and Laurent polynomials `F G : LaurentPolynomial R`, the
constant term of `H ^ (g * n)` for `H = torusOfLaurent Q F * y + y^(1 - g) * torusOfLaurent Q G`
equals the `[u^0]` coefficient of the trace difference
`Tr(M_{M+g} ^ (g * n)) - Tr(M_{M+g-1} ^ (g * n))`,
where `M_N = openBandedMatrixN g f gfn N`, `f k = laurentScaleQ Q k F`, and
`gfn k = laurentScaleQ Q k G`. -/
theorem constTerm_quantumExclusionHamiltonian_pow_eq_trace_sub {R : Type*} [CommRing R]
    (Q : Rˣ) {g n M : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) (hM : (g - 1) * n ≤ M)
    (F G : LaurentPolynomial R) :
    let H := quantumExclusionHamiltonian Q g (torusOfLaurent Q F) (torusOfLaurent Q G)
    let f : ℕ → LaurentPolynomial R := fun k ↦ laurentScaleQ Q (k : ℤ) F
    let gfn : ℕ → LaurentPolynomial R := fun k ↦ laurentScaleQ Q (k : ℤ) G
    QuantumTorus.constTerm Q (H ^ (g * n)) =
      ((openBandedMatrixN g f gfn (M + g) ^ (g * n)).trace -
        (openBandedMatrixN g f gfn (M + g - 1) ^ (g * n)).trace).coeff 0 := by
  classical
  dsimp only
  let L := g * n
  let N₁ := M + g - 1
  have hL : 1 ≤ L := Nat.mul_pos (by omega) (by omega)
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hN₂ : M + g = N₁ + 1 := by dsimp [N₁]; omega
  rw [← exclusionHamiltonian_eq_torusOfLaurent, add_pow_eq_sum_wordProd, map_sum]
  simp_rw [wordProd_exclusion_eq, constTerm_torusOfLaurent_mul_yUnit_zpow]
  have hlhs :
      (∑ s : Fin L → Bool,
          if prefixHeight g s (Fin.last L) = 0 then
            (∏ i : Fin L, stepFactor Q F G g s i).coeff 0
          else 0) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin L → Bool ↦ prefixHeight g s (Fin.last L) = 0),
          (∏ i : Fin L, stepFactor Q F G g s i).coeff 0 := by
    rw [Finset.sum_filter]
  have hrhs :
      ((openBandedMatrixN g (fun k : ℕ ↦ (laurentScaleQ Q (k : ℤ)) F)
            (fun k : ℕ ↦ (laurentScaleQ Q (k : ℤ)) G) (N₁ + 1) ^ L).trace -
          (openBandedMatrixN g (fun k : ℕ ↦ (laurentScaleQ Q (k : ℤ)) F)
            (fun k : ℕ ↦ (laurentScaleQ Q (k : ℤ)) G) N₁ ^ L).trace).coeff 0 =
        ∑ w ∈ Finset.univ.filter (fun w : Fin L → Fin (N₁ + 1) ↦
            (∃ t : Fin L, (w t).val = N₁) ∧ IsValidBandedCycle g N₁ w),
          (∏ t : Fin L, openBandedMatrixN g (fun k : ℕ ↦ (laurentScaleQ Q (k : ℤ)) F)
            (fun k : ℕ ↦ (laurentScaleQ Q (k : ℤ)) G) (N₁ + 1) (w t) (w (stepSucc t))).coeff 0 := by
    rw [trace_sub_openBandedMatrixN_eq hL, AddMonoidAlgebra.coeff_sum]
    simp
  rw [hlhs, hN₂, show N₁ + 1 - 1 = N₁ by omega, hrhs]
  let maxH : (Fin L → Bool) → ℤ := fun s ↦
    Finset.univ.sup' Finset.univ_nonempty (fun u : Fin L ↦ prefixHeight g s u.castSucc)
  let A_walks := Finset.univ.filter (fun s : Fin L → Bool ↦ prefixHeight g s (Fin.last L) = 0)
  have hbounds : ∀ s ∈ A_walks, ∀ t : Fin L,
      0 ≤ (N₁ : ℤ) - maxH s + prefixHeight g s t.castSucc ∧
        (N₁ : ℤ) - maxH s + prefixHeight g s t.castSucc ≤ N₁ := by
    intro s hs t
    rw [Finset.mem_filter] at hs
    have hle : prefixHeight g s t.castSucc ≤ maxH s :=
      Finset.le_sup' (fun u : Fin L ↦ prefixHeight g s u.castSucc) (Finset.mem_univ t)
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun u : Fin L ↦ prefixHeight g s u.castSucc)
    have hdiff : maxH s - prefixHeight g s t.castSucc ≤ ((g - 1) * n : ℕ) := by
      change (Finset.univ.sup' Finset.univ_nonempty (fun u : Fin L ↦ prefixHeight g s u.castSucc)) -
        prefixHeight g s t.castSucc ≤ ((g - 1) * n : ℕ)
      rw [hu₀]
      exact prefixHeight_diff_le hg hs.2 u₀ t
    have hMN₁ : (g - 1) * n ≤ N₁ := by dsimp [N₁]; omega
    omega
  let toCycle : ∀ s, s ∈ A_walks → Fin L → Fin (N₁ + 1) := fun s hs t ↦
    ⟨((N₁ : ℤ) - maxH s + prefixHeight g s t.castSucc).toNat, by
      have hb := hbounds s hs t; omega⟩
  have htoCycle_val : ∀ s hs t,
      ((toCycle s hs t).val : ℤ) = (N₁ : ℤ) - maxH s + prefixHeight g s t.castSucc := by
    intro s hs t
    have hb := (hbounds s hs t).1
    dsimp [toCycle]; omega
  have hwrap : ∀ s ∈ A_walks, ∀ t : Fin L,
      prefixHeight g s (stepSucc t).castSucc = prefixHeight g s t.succ := by
    intro s hs t
    rw [Finset.mem_filter] at hs
    by_cases hlt : t.val + 1 < L
    · have hsucc : t.succ = (⟨t.val + 1, hlt⟩ : Fin L).castSucc := Fin.ext rfl
      have hst : stepSucc t = ⟨t.val + 1, hlt⟩ := by
        apply Fin.ext
        rw [stepSucc_val, Nat.mod_eq_of_lt hlt]
      rw [hst, hsucc]
    · have heq : t.val + 1 = L := by omega
      have hsucc : t.succ = Fin.last L := Fin.ext heq
      have hst : stepSucc t = ⟨0, hL⟩ := by
        apply Fin.ext
        rw [stepSucc_val, heq, Nat.mod_self]
      have h0cast : (⟨0, hL⟩ : Fin L).castSucc = 0 := Fin.ext rfl
      rw [hst, h0cast, prefixHeight_zero, hsucc, hs.2]
  refine Finset.sum_bij (fun s hs ↦ toCycle s hs) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun u : Fin L ↦ prefixHeight g s u.castSucc)
      refine ⟨u₀, ?_⟩
      have hv := htoCycle_val s hs u₀
      have hmax_u₀ : maxH s = prefixHeight g s u₀.castSucc := hu₀
      rw [hmax_u₀] at hv; omega
    · intro t
      have hv1 := htoCycle_val s hs t
      have hv2 := htoCycle_val s hs (stepSucc t)
      rw [hwrap s hs t, prefixHeight_succ] at hv2
      by_cases hst : s t = true
      · left; simp only [hst, ↓reduceIte] at hv2; omega
      · right; rw [ite_eq_right_iff.mpr (fun h ↦ (hst h).elim)] at hv2; omega
  · intro s₁ hs₁ s₂ hs₂ heq
    funext t
    have hv1 := htoCycle_val s₁ hs₁ t
    have hv2 := htoCycle_val s₂ hs₂ t
    have hw1 := htoCycle_val s₁ hs₁ (stepSucc t)
    have hw2 := htoCycle_val s₂ hs₂ (stepSucc t)
    rw [hwrap s₁ hs₁ t, prefixHeight_succ] at hw1
    rw [hwrap s₂ hs₂ t, prefixHeight_succ] at hw2
    have hveq : (toCycle s₁ hs₁ t).val = (toCycle s₂ hs₂ t).val :=
      congrArg Fin.val (congrFun heq t)
    have hweq : (toCycle s₁ hs₁ (stepSucc t)).val = (toCycle s₂ hs₂ (stepSucc t)).val :=
      congrArg Fin.val (congrFun heq (stepSucc t))
    cases h1 : s₁ t <;> cases h2 : s₂ t <;> simp_all <;> omega
  · intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw with ⟨_, ⟨t_max, ht_max⟩, hval⟩
    let s : Fin L → Bool := fun t ↦ decide ((w (stepSucc t)).val = (w t).val + 1)
    have hs_mem : s ∈ A_walks := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpref := prefixHeight_of_valid_cycle hg hL hval L le_rfl
      dsimp only at hpref
      change prefixHeight g s ⟨L, Nat.lt_succ_of_le le_rfl⟩ = 0
      have h0 : (⟨L % L, Nat.mod_lt L hL⟩ : Fin L) = ⟨0, hL⟩ := Fin.ext (Nat.mod_self L)
      rw [hpref, h0, sub_self]
    have hw_diff : ∀ t : Fin L,
        prefixHeight g s t.castSucc = ((w t).val : ℤ) - (w ⟨0, hL⟩).val := by
      intro t
      have hpref := prefixHeight_of_valid_cycle hg hL hval t.val t.isLt.le
      dsimp only at hpref
      have hteq : (⟨t.val % L, Nat.mod_lt _ hL⟩ : Fin L) = t := by
        ext; exact Nat.mod_eq_of_lt t.isLt
      rwa [hteq] at hpref
    have hmax_eq : maxH s = (N₁ : ℤ) - (w ⟨0, hL⟩).val := by
      apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
        rw [hw_diff u]; have := (w u).isLt; omega
      · have hle := Finset.le_sup' (fun u : Fin L ↦ prefixHeight g s u.castSucc)
          (Finset.mem_univ t_max)
        rwa [hw_diff t_max, ht_max] at hle
    refine ⟨s, hs_mem, ?_⟩
    funext t; apply Fin.ext
    have h1 := htoCycle_val s hs_mem t
    rw [hmax_eq, hw_diff t] at h1
    omega
  · intro s hs
    let c : ℤ := (N₁ : ℤ) - maxH s + 1
    have hterm : ∀ t : Fin L,
        openBandedMatrixN g (fun k ↦ laurentScaleQ Q (k : ℤ) F)
            (fun k ↦ laurentScaleQ Q (k : ℤ) G) (N₁ + 1)
            (toCycle s hs t) (toCycle s hs (stepSucc t)) =
          laurentScaleQ Q c (stepFactor Q F G g s t) := by
      intro t
      rw [openBandedMatrixN_apply]
      have hv1 := htoCycle_val s hs t
      have hv2 := htoCycle_val s hs (stepSucc t)
      rw [hwrap s hs t, prefixHeight_succ] at hv2
      by_cases hst : s t = true
      · simp only [hst, ↓reduceIte] at hv2
        have hup : (toCycle s hs t).val + 1 = (toCycle s hs (stepSucc t)).val := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hup).elim), stepFactor,
          ite_eq_left_iff.mpr (fun h ↦ (h hst).elim), laurentScaleQ_add]
        congr 2; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hst h).elim)] at hv2
        have hv2_orig := htoCycle_val s hs (stepSucc t)
        have hne : (toCycle s hs t).val + 1 ≠ (toCycle s hs (stepSucc t)).val := by omega
        have hdn : 2 ≤ g ∧ (toCycle s hs t).val = (toCycle s hs (stepSucc t)).val + (g - 1) :=
          ⟨hg, by omega⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hdn).elim), stepFactor,
          ite_eq_right_iff.mpr (fun h ↦ (hst h).elim), ← hwrap s hs t, laurentScaleQ_add]
        congr 2; dsimp [c]; omega
    simp_rw [hterm, ← map_prod, coeff_zero_laurentScaleQ]

/-- For `g ≥ 2`, `charpolyRev` of `openBandedMatrixN g f gfn (m + g - 1)` coincides with
`charpolyRev` of `openExclusionMatrix g s m` where `s k = gfn k * ∏ r < g - 1, f (k + r)`. -/
theorem openBandedMatrixN_charpolyRev_eq_openExclusionMatrix {R : Type*} [CommRing R]
    {g : ℕ} (hg : 2 ≤ g) (f gfn : ℕ → R) (m : ℕ) :
    (openBandedMatrixN g f gfn (m + g - 1)).charpolyRev =
      (openExclusionMatrix g
        (fun k ↦ gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)) m).charpolyRev := by
  rw [openBandedMatrixN_charpolyRev hg, openExclusionMatrix_charpolyRev hg]
  have hsub : m + g - 1 + 1 - g = m := by omega
  simp [hsub]

private theorem eq_of_neg_rat_inv_smul_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    {r : ℕ} (hr : r ≠ 0) {x y : A} (h : -((r : ℚ)⁻¹ • x) = -((r : ℚ)⁻¹ • y)) : x = y := by
  have h1 := congrArg (fun z : A ↦ -((r : ℚ) • z)) h
  have hmul : (r : ℚ) * (r : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr)
  simpa [smul_smul, hmul] using h1

/-- For `g ≥ 2` and `n ≥ 1`, over any commutative `ℚ`-algebra `A`, the trace of
`(openBandedMatrixN g f gfn (m + g - 1)) ^ (g * n)` equals
`(g * n) * clusterCoeffB g s m n` with
`s k = gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)`. -/
theorem trace_openBandedMatrixN_pow_eq_clusterCoeffB {A : Type*} [CommRing A] [Algebra ℚ A]
    {g : ℕ} (hg : 2 ≤ g) (f gfn : ℕ → A) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (openBandedMatrixN g f gfn (m + g - 1) ^ (g * n)).trace =
      ((g * n : ℕ) : A) *
        clusterCoeffB g (fun k ↦ gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)) m n := by
  let s : ℕ → A := fun k ↦ gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)
  have hlog :
      PowerSeries.logOf (openBandedMatrixN g f gfn (m + g - 1)).charpolyRev.toPowerSeries =
        PowerSeries.logOf (openExclusionMatrix g s m).charpolyRev.toPowerSeries := by
    rw [openBandedMatrixN_charpolyRev_eq_openExclusionMatrix hg f gfn m]
  rw [logOf_charpolyRev, logOf_charpolyRev] at hlog
  have hcoeff := congrArg (PowerSeries.coeff (g * n)) hlog
  have hgn0 : g * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp only [PowerSeries.coeff_mk, hgn0, ↓reduceIte] at hcoeff
  rw [eq_of_neg_rat_inv_smul_eq hgn0 hcoeff]
  exact trace_openExclusionMatrix_pow hg s m hn

/-- Combined `[u^0]` bridge expressing `QuantumTorus.constTerm Q (H ^ (g * n))` in terms of
the difference of cluster coefficients `clusterCoeffB g s (M + 1) n - clusterCoeffB g s M n`. -/
theorem constTerm_quantumExclusionHamiltonian_pow_eq_clusterCoeffB_sub {R : Type*} [CommRing R]
    [Algebra ℚ R] (Q : Rˣ) {g n M : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) (hM : (g - 1) * n ≤ M)
    (F G : LaurentPolynomial R) :
    let H := quantumExclusionHamiltonian Q g (torusOfLaurent Q F) (torusOfLaurent Q G)
    let s : ℕ → LaurentPolynomial R := fun k ↦
      laurentScaleQ Q (k : ℤ) G *
        ∏ r ∈ Finset.range (g - 1), laurentScaleQ Q ((k + r : ℕ) : ℤ) F
    QuantumTorus.constTerm Q (H ^ (g * n)) =
      ((g * n : ℕ) : R) * (clusterCoeffB g s (M + 1) n - clusterCoeffB g s M n).coeff 0 := by
  dsimp only
  let f : ℕ → LaurentPolynomial R := fun k ↦ laurentScaleQ Q (k : ℤ) F
  let gfn : ℕ → LaurentPolynomial R := fun k ↦ laurentScaleQ Q (k : ℤ) G
  let s : ℕ → LaurentPolynomial R := fun k ↦ gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)
  have htr := constTerm_quantumExclusionHamiltonian_pow_eq_trace_sub Q hg hn hM F G
  dsimp only at htr
  have h1 := trace_openBandedMatrixN_pow_eq_clusterCoeffB hg f gfn (M + 1) hn
  have h2 := trace_openBandedMatrixN_pow_eq_clusterCoeffB hg f gfn M hn
  rw [show (M + 1) + g - 1 = M + g by omega] at h1
  rw [htr, h1, h2, ← mul_sub]
  change ((((g * n : ℕ) : LaurentPolynomial R) *
      (clusterCoeffB g s (M + 1) n - clusterCoeffB g s M n))).coeff 0 = _
  have hnat : ((g * n : ℕ) : LaurentPolynomial R) = LaurentPolynomial.C ((g * n : ℕ) : R) := by
    rw [← map_natCast LaurentPolynomial.C]
  rw [hnat, LaurentPolynomial.coeff_C_mul]

end Papers.arxiv_2110_09394
