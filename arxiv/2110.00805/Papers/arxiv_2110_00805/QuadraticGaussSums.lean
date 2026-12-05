module

public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.NumberTheory.QuadraticForm.GaussSum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, Ferruh Ozbudak,
   "Complete b-symbol weight distribution of some irreducible cyclic codes", arXiv:2110.00805
   (v1), https://arxiv.org/abs/2110.00805. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Even-Degree Quadratic Gauss Sums and Unit Square/Non-Square Character Sums

This module evaluates the quadratic trace character sum over an even-degree extension
$E / \mathbb{F}_p$ of an odd prime field $\mathbb{F}_p$ via the nondegenerate symmetric trace Gram
matrix and Stickelberger's Frobenius determinant argument, and deduces the exact additive character
sums over squares and non-squares in $E^\times$ (`arXiv:2110.00805v1`, Section 4, equations
(10)–(11)).

## Main declarations

- `Papers.arxiv_2110_00805.sum_traceAddChar_sq`: evaluation of
  $\sum_{x \in E} \psi_0(x^2) = -\chi_p(-1)^k p^k$ for $[E : \mathbb{F}_p] = 2k$.
- `Papers.arxiv_2110_00805.squareUnits`, `Papers.arxiv_2110_00805.nonsquareUnits`,
  `Papers.arxiv_2110_00805.card_squareUnits`, `Papers.arxiv_2110_00805.card_nonsquareUnits`,
  `Papers.arxiv_2110_00805.disjoint_squareUnits_nonsquareUnits`,
  `Papers.arxiv_2110_00805.squareUnits_union_nonsquareUnits`: partition of $E^\times$ into
  squares and non-squares.
- `Papers.arxiv_2110_00805.sum_traceAddChar_sq_eq_one_add_two_mul`:
  $\sum_{x \in E} \psi_0(x^2) = 1 + 2 \sum_{u \in \mathrm{squareUnits}(E)} \psi_0(u)$.
- `Papers.arxiv_2110_00805.sum_squareUnits_traceAddChar_of_mod_four_eq_one`,
  `Papers.arxiv_2110_00805.sum_squareUnits_traceAddChar_of_mod_four_eq_three`,
  `Papers.arxiv_2110_00805.sum_nonsquareUnits_traceAddChar_of_mod_four_eq_one`,
  `Papers.arxiv_2110_00805.sum_nonsquareUnits_traceAddChar_of_mod_four_eq_three`:
  character sums over squares and non-squares in $E^\times$.

## Source correspondence

`main.tex` (Section 4, lines 442–466):
- Eq. (10):
  `sum_squareUnits_traceAddChar_of_mod_four_eq_one`,
  `sum_squareUnits_traceAddChar_of_mod_four_eq_three` (via `sum_traceAddChar_sq`).
- Eq. (11):
  `sum_nonsquareUnits_traceAddChar_of_mod_four_eq_one`,
  `sum_nonsquareUnits_traceAddChar_of_mod_four_eq_three`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2110_00805

attribute [local instance] ZMod.algebra

/-! ### 1. Even-degree finite-field quadratic Gauss sum and unit square/non-square sums -/

section QuadraticGaussSum

private lemma val_finRotate {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ((finRotate n j : Fin n) : ℕ) = ((j : ℕ) + 1) % n := by
  rcases n with _ | m
  · omega
  · rw [coe_finRotate]
    split_ifs with hlast
    · subst hlast
      simp
    · have hlt : (j : ℕ) < m := Fin.val_lt_last hlast
      simp [Nat.mod_eq_of_lt (by omega : (j : ℕ) + 1 < m + 1)]

/-- Over a finite field `E` of odd prime characteristic `p` and even degree `2 * k` (`k > 0`)
over `ZMod p`, the quadratic trace character sum equals
`-(quadraticChar (ZMod p) (-1) : ℂ) ^ k * (p : ℂ) ^ k`. -/
theorem sum_traceAddChar_sq {E : Type*} [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [CharP E p] (hp_odd : p ≠ 2) {k : ℕ} (hk_pos : 0 < k)
    (hfin : Module.finrank (ZMod p) E = 2 * k) :
    ∑ x : E, FiniteField.traceAddChar p E (x ^ 2) =
      -((quadraticChar (ZMod p) (-1) : ℂ) ^ k) * (p : ℂ) ^ k := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  let B : Module.Basis (Fin (2 * k)) (ZMod p) E := Module.finBasisOfFinrankEq (ZMod p) E hfin
  let A : Matrix (Fin (2 * k)) (Fin (2 * k)) (ZMod p) :=
    Matrix.of fun i j ↦ Algebra.trace (ZMod p) E (B i * B j)
  have hA_symm : A.IsSymm := by
    ext i j
    simp [A, mul_comm]
  have hA_det : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let a : E := ∑ j : Fin (2 * k), v j • B j
    have ha_ne : a ≠ 0 := by
      intro ha0
      apply hv_ne
      ext j
      exact Fintype.linearIndependent_iff.mp B.linearIndependent v ha0 j
    have htr_all : ∀ x : E, Algebra.trace (ZMod p) E (a * x) = 0 := by
      intro x
      have hx : x = ∑ i : Fin (2 * k), B.repr x i • B i := (B.sum_repr x).symm
      rw [hx, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Algebra.mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
      have hBi : Algebra.trace (ZMod p) E (a * B i) = 0 := by
        have hrow := congrFun hv_zero i
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at hrow
        calc
          Algebra.trace (ZMod p) E (a * B i) =
              Algebra.trace (ZMod p) E (∑ j : Fin (2 * k), v j • (B j * B i)) := by
            simp [a, Finset.sum_mul, Algebra.smul_mul_assoc]
          _ = ∑ j : Fin (2 * k), Algebra.trace (ZMod p) E (B i * B j) * v j := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [LinearMap.map_smul, smul_eq_mul, mul_comm (B j), mul_comm (v j)]
          _ = 0 := hrow
      rw [hBi, mul_zero]
    exact ha_ne (FiniteField.eq_zero_of_forall_trace_mul_eq_zero p htr_all)
  have hsum_quad :
      ∑ x : E, FiniteField.traceAddChar p E (x ^ 2) =
        ∑ v : Fin (2 * k) → ZMod p, ZMod.stdAddChar (v ⬝ᵥ (A *ᵥ v)) := by
    rw [← Fintype.sum_equiv B.equivFun.symm
      (fun v : Fin (2 * k) → ZMod p ↦ FiniteField.traceAddChar p E ((B.equivFun.symm v) ^ 2))
      (fun x : E ↦ FiniteField.traceAddChar p E (x ^ 2)) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [FiniteField.traceAddChar_apply]
    congr 1
    have hbv : B.equivFun.symm v = ∑ i : Fin (2 * k), v i • B i := by
      simp [Module.Basis.equivFun_symm_apply]
    rw [hbv, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      map_sum, LinearMap.map_smul, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hchar_zmod : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n p]
  have hgauss := hA_symm.sum_addChar_dotProduct_mulVec_of_card_eq_two_mul hchar_zmod hA_det
    (Fintype.card_fin (2 * k)) (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card p] at hgauss
  -- Stickelberger matrix `M_{i, j} = σ^j(B_i)` satisfies `A = M * Mᵀ` and `σ(det M) = -det M`.
  let σ : E ≃ₐ[ZMod p] E := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E
  let M : Matrix (Fin (2 * k)) (Fin (2 * k)) E :=
    Matrix.of fun i j ↦ (σ ^ (j : ℕ)) (B i)
  have hAM : A.map (algebraMap (ZMod p) E) = M * Mᵀ := by
    ext i l
    simp only [Matrix.map_apply, A, Matrix.of_apply, Matrix.mul_apply, M, Matrix.transpose_apply]
    rw [FiniteField.algebraMap_trace_zmod_eq_sum_pow p (B i * B l), hfin]
    refine (Finset.sum_bij (fun (j : Fin (2 * k)) _ ↦ (j : ℕ))
      (fun j _ ↦ Finset.mem_range.mpr j.2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)).symm
    rw [← map_mul, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      ZMod.card p]
  have hdet_sq : algebraMap (ZMod p) E A.det = M.det ^ 2 := by
    have hd := congrArg Matrix.det hAM
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hd, Matrix.det_mul, Matrix.det_transpose, ← sq]
  have hord_σ : orderOf σ = 2 * k :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) E).trans hfin
  have hM_sub : M.map σ = M.submatrix id (finRotate (2 * k)) := by
    ext i j
    simp only [Matrix.map_apply, M, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    have hpow_σ : σ ((σ ^ (j : ℕ)) (B i)) = (σ ^ ((j : ℕ) + 1)) (B i) := by
      change (σ * σ ^ (j : ℕ)) (B i) = (σ ^ ((j : ℕ) + 1)) (B i)
      rw [← pow_succ']
    have hmod_σ : (σ ^ ((j : ℕ) + 1)) (B i) = (σ ^ (((j : ℕ) + 1) % (2 * k))) (B i) :=
      congrArg (fun f : E ≃ₐ[ZMod p] E ↦ f (B i))
        ((pow_mod_orderOf σ ((j : ℕ) + 1)).symm.trans
          (congrArg (fun d : ℕ ↦ σ ^ (((j : ℕ) + 1) % d)) hord_σ))
    have hrot_val := val_finRotate (by omega : 0 < 2 * k) j
    exact hpow_σ.trans (hmod_σ.trans (congrArg (fun n : ℕ ↦ (σ ^ n) (B i)) hrot_val.symm))
  have hσ_det : σ M.det = -M.det := by
    have hd1 : σ M.det = (M.map σ).det := by
      simpa using σ.toRingHom.map_det M
    rw [hd1, hM_sub, Matrix.det_permute', sign_finRotate]
    have hodd_sub : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    rw [hodd_sub.neg_one_pow, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    have h1 : algebraMap (ZMod p) E A.det = 0 := by rw [hdet_sq, h0, zero_pow two_ne_zero]
    exact hA_det ((algebraMap (ZMod p) E).injective (h1.trans (map_zero _).symm))
  have hdet_nsq : ¬ IsSquare A.det := by
    rintro ⟨c, hc⟩
    have hsq_eq : M.det ^ 2 = (algebraMap (ZMod p) E c) ^ 2 := by
      rw [← hdet_sq, hc, sq, map_mul]
    have hmem : M.det ∈ Set.range (algebraMap (ZMod p) E) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
      · exact ⟨c, hpos.symm⟩
      · exact ⟨-c, by rw [map_neg, ← hneg]⟩
    obtain ⟨d, hd⟩ := hmem
    have hfix : σ M.det = M.det := by
      rw [← hd, AlgEquiv.commutes]
    have hneg : M.det = -M.det := hfix.symm.trans hσ_det
    have h2 : (2 : E) * M.det = 0 := by
      calc
        (2 : E) * M.det = M.det + M.det := two_mul M.det
        _ = M.det + (-M.det) := by conv_lhs => arg 2; rw [hneg]
        _ = 0 := add_neg_cancel M.det
    have h2_ne : (2 : E) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).mp h20
      exact hp_odd (Nat.le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp_prime.two_le)
    rcases mul_eq_zero.mp h2 with h20 | hm0
    · exact h2_ne h20
    · exact hM_det_ne hm0
  have hχ_det : quadraticChar (ZMod p) A.det = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr hdet_nsq
  rw [hsum_quad, hgauss, map_mul, map_pow, hχ_det]
  push_cast
  ring

/-- The finite set of units in `Eˣ` whose underlying field element is a square in `E`. -/
def squareUnits (E : Type*) [Field E] [Fintype E] [DecidableEq E] : Finset Eˣ :=
  Finset.univ.filter fun u : Eˣ ↦ IsSquare (u : E)

/-- The finite set of units in `Eˣ` whose underlying field element is not a square in `E`. -/
def nonsquareUnits (E : Type*) [Field E] [Fintype E] [DecidableEq E] : Finset Eˣ :=
  Finset.univ.filter fun u : Eˣ ↦ ¬ IsSquare (u : E)

/-- Definitional unfolding of `squareUnits`. -/
lemma squareUnits_def (E : Type*) [Field E] [Fintype E] [DecidableEq E] :
    squareUnits E = Finset.univ.filter fun u : Eˣ ↦ IsSquare (u : E) :=
  rfl

/-- Definitional unfolding of `nonsquareUnits`. -/
lemma nonsquareUnits_def (E : Type*) [Field E] [Fintype E] [DecidableEq E] :
    nonsquareUnits E = Finset.univ.filter fun u : Eˣ ↦ ¬ IsSquare (u : E) :=
  rfl

/-- A unit `u : Eˣ` belongs to `squareUnits E` iff `(u : E)` is a square in `E`. -/
@[simp, grind =]
lemma mem_squareUnits_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E] {u : Eˣ} :
    u ∈ squareUnits E ↔ IsSquare (u : E) := by
  simp [squareUnits]

/-- A unit `u : Eˣ` belongs to `nonsquareUnits E` iff `(u : E)` is not a square in `E`. -/
@[simp, grind =]
lemma mem_nonsquareUnits_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E] {u : Eˣ} :
    u ∈ nonsquareUnits E ↔ ¬ IsSquare (u : E) := by
  simp [nonsquareUnits]

/-- `squareUnits E` and `nonsquareUnits E` are disjoint subsets of `Eˣ`. -/
theorem disjoint_squareUnits_nonsquareUnits (E : Type*) [Field E] [Fintype E] [DecidableEq E] :
    Disjoint (squareUnits E) (nonsquareUnits E) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1

/-- `squareUnits E` and `nonsquareUnits E` partition `Finset.univ : Finset Eˣ`. -/
theorem squareUnits_union_nonsquareUnits (E : Type*) [Field E] [Fintype E] [DecidableEq E] :
    squareUnits E ∪ nonsquareUnits E = Finset.univ := by
  ext u
  simp [em]

/-- In a finite field `E` of odd characteristic, `squareUnits E` has cardinality
`(Fintype.card E - 1) / 2`. -/
theorem card_squareUnits {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (hE : ringChar E ≠ 2) :
    (squareUnits E).card = (Fintype.card E - 1) / 2 := by
  let sqHom : Eˣ →* Eˣ := powMonoidHom 2
  have hker_eq : (Finset.univ.filter fun u : Eˣ ↦ u ∈ sqHom.ker) = ({1, -1} : Finset Eˣ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker, sqHom,
      powMonoidHom_apply, Finset.mem_insert, Finset.mem_singleton, Units.ext_iff,
      Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg]
    exact sq_eq_one_iff
  have hneg_ne : (-1 : Eˣ) ≠ 1 := by
    intro h
    exact Ring.neg_one_ne_one_of_char_ne_two hE (congrArg Units.val h)
  have hker_card : Nat.card sqHom.ker = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hker_eq, Finset.card_pair hneg_ne.symm]
  have hrange_eq : (squareUnits E : Set Eˣ) = (sqHom.range : Set Eˣ) := by
    ext u
    simp only [mem_squareUnits_iff, SetLike.mem_coe, MonoidHom.mem_range, sqHom,
      powMonoidHom_apply]
    constructor
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx
      refine ⟨Units.mk0 x hx0, Units.ext ?_⟩
      simp [sq, hx]
    · rintro ⟨v, rfl⟩
      exact ⟨(v : E), by simp [sq]⟩
  have hprod : Nat.card sqHom.range * Nat.card sqHom.ker = Fintype.card E - 1 := by
    have hcp := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [hq, Nat.card_eq_fintype_card, Fintype.card_units] at hcp
    exact hcp.symm
  rw [hker_card] at hprod
  have hcard_sq : (squareUnits E).card = Nat.card sqHom.range := by
    rw [← SetLike.coe_sort_coe, ← hrange_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  omega

/-- In a finite field `E` of odd characteristic, `nonsquareUnits E` has cardinality
`(Fintype.card E - 1) / 2`. -/
theorem card_nonsquareUnits {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (hE : ringChar E ≠ 2) :
    (nonsquareUnits E).card = (Fintype.card E - 1) / 2 := by
  have hunion := congrArg Finset.card (squareUnits_union_nonsquareUnits E)
  rw [Finset.card_union_of_disjoint (disjoint_squareUnits_nonsquareUnits E),
    Finset.card_univ, Fintype.card_units, card_squareUnits hE] at hunion
  have hodd : Odd (Fintype.card E) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hE)
  rcases hodd with ⟨m, hm⟩
  omega

/-- Over a finite field `E` of odd prime characteristic `p`, the quadratic character sum
$\sum_{x \in E} \psi_0(x^2)$ equals $1 + 2 \sum_{u \in \mathrm{squareUnits}(E)} \psi_0(u)$. -/
theorem sum_traceAddChar_sq_eq_one_add_two_mul {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} [Fact p.Prime] [CharP E p] (hp_odd : p ≠ 2) :
    ∑ x : E, FiniteField.traceAddChar p E (x ^ 2) =
      1 + 2 * ∑ u ∈ squareUnits E, FiniteField.traceAddChar p E (u : E) := by
  have h0 := Finset.add_sum_erase (Finset.univ : Finset E)
    (fun x : E ↦ FiniteField.traceAddChar p E (x ^ 2)) (Finset.mem_univ (0 : E))
  rw [zero_pow two_ne_zero, AddChar.map_zero_eq_one] at h0
  rw [← h0]
  congr 1
  have herase :
      ∑ x ∈ (Finset.univ : Finset E).erase 0, FiniteField.traceAddChar p E (x ^ 2) =
        ∑ v : Eˣ, FiniteField.traceAddChar p E ((v : E) ^ 2) := by
    refine Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun v _ ↦ ⟨(v : E), Finset.mem_erase.mpr ⟨v.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [herase]
  have hfib :
      ∑ v : Eˣ, FiniteField.traceAddChar p E ((v : E) ^ 2) =
        ∑ u ∈ squareUnits E,
          ∑ v ∈ Finset.univ.filter (fun v : Eˣ ↦ v ^ 2 = u),
            FiniteField.traceAddChar p E ((v : E) ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := squareUnits E)
      (g := fun v : Eˣ ↦ v ^ 2)]
    intro v _
    rw [mem_squareUnits_iff, Units.val_pow_eq_pow_val]
    exact ⟨(v : E), by rw [sq]⟩
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hcongr :
      ∑ v ∈ Finset.univ.filter (fun v : Eˣ ↦ v ^ 2 = u),
        FiniteField.traceAddChar p E ((v : E) ^ 2) =
      ∑ _v ∈ Finset.univ.filter (fun v : Eˣ ↦ v ^ 2 = u),
        FiniteField.traceAddChar p E (u : E) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_eq : v ^ 2 = u := (Finset.mem_filter.mp hv).2
    rw [← Units.val_pow_eq_pow_val, hv_eq]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  obtain ⟨x, hx⟩ := mem_squareUnits_iff.mp hu
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  let v₀ : Eˣ := Units.mk0 x hx0
  have hv₀ : v₀ ^ 2 = u := Units.ext (by simp [v₀, sq, hx])
  have hneg_ne : -v₀ ≠ v₀ := by
    intro h
    have hv0_ne : (v₀ : E) ≠ 0 := v₀.ne_zero
    have h2 : (2 : E) * (v₀ : E) = 0 := by
      have hval := congrArg Units.val h
      rw [Units.val_neg] at hval
      linear_combination -hval
    have hp_prime : Nat.Prime p := Fact.out
    rcases mul_eq_zero.mp h2 with h20 | hv0
    · have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).mp h20
      exact hp_odd (Nat.le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp_prime.two_le)
    · exact hv0_ne hv0
  have hpair :
      (Finset.univ.filter fun v : Eˣ ↦ v ^ 2 = u) = ({v₀, -v₀} : Finset Eˣ) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, ← hv₀, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_neg]
    exact sq_eq_sq_iff_eq_or_eq_neg
  rw [hpair, Finset.card_pair hneg_ne.symm]
  norm_num

private lemma finrank_zmod_eq_mul_of_card_pow {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP E p] {e r : ℕ}
    (hcardF : Fintype.card F = p ^ e) (hfin : Module.finrank F E = r) :
    Module.finrank (ZMod p) E = e * r := by
  have hp_prime : Nat.Prime p := Fact.out
  have hcardE1 : Nat.card E = Fintype.card F ^ r := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hfin]
  have hcardE2 : Nat.card E = p ^ Module.finrank (ZMod p) E := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card p]
  have hpow : p ^ Module.finrank (ZMod p) E = p ^ (e * r) := by
    rw [← hcardE2, hcardE1, hcardF, ← pow_mul]
  exact Nat.pow_right_injective hp_prime.one_lt hpow

/-- Evaluation of the trace character sum over `squareUnits E` when `p % 4 = 1`. -/
theorem sum_squareUnits_traceAddChar_of_mod_four_eq_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP E p]
    (hp_mod : p % 4 = 1) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) :
    ∑ u ∈ squareUnits E, FiniteField.traceAddChar p E (u : E) =
      (-(Fintype.card F : ℂ) ^ (r / 2) - 1) / 2 := by
  have hp_odd : p ≠ 2 := by omega
  have he_pos : 0 < e := by
    have hgt : 1 < p ^ e := hcardF ▸ Fintype.one_lt_card
    by_contra! h0
    interval_cases e
    simp at hgt
  have hfin_p : Module.finrank (ZMod p) E = e * r := finrank_zmod_eq_mul_of_card_pow hcardF hfin
  rcases hr_even with ⟨m, rfl⟩
  have hm_pos : 0 < m := by omega
  have hfin_2k : Module.finrank (ZMod p) E = 2 * (e * m) := by
    rw [hfin_p]
    ring
  have hgauss := sum_traceAddChar_sq hp_odd (mul_pos he_pos hm_pos) hfin_2k
  have hχ : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n p]), ZMod.card p]
    exact ZMod.χ₄_nat_one_mod_four hp_mod
  rw [hχ, Int.cast_one, one_pow] at hgauss
  rw [sum_traceAddChar_sq_eq_one_add_two_mul hp_odd] at hgauss
  have hpow_q : (p : ℂ) ^ (e * m) = (Fintype.card F : ℂ) ^ ((m + m) / 2) := by
    rw [show (m + m) / 2 = m by omega, hcardF, Nat.cast_pow, ← pow_mul]
  rw [hpow_q] at hgauss
  linear_combination hgauss / 2

/-- Evaluation of the trace character sum over `squareUnits E` when `p % 4 = 3`. -/
theorem sum_squareUnits_traceAddChar_of_mod_four_eq_three {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP E p]
    (hp_mod : p % 4 = 3) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) :
    ∑ u ∈ squareUnits E, FiniteField.traceAddChar p E (u : E) =
      (-((-1 : ℂ) ^ (e * r / 2)) * (Fintype.card F : ℂ) ^ (r / 2) - 1) / 2 := by
  have hp_odd : p ≠ 2 := by omega
  have he_pos : 0 < e := by
    have hgt : 1 < p ^ e := hcardF ▸ Fintype.one_lt_card
    by_contra! h0
    interval_cases e
    simp at hgt
  have hfin_p : Module.finrank (ZMod p) E = e * r := finrank_zmod_eq_mul_of_card_pow hcardF hfin
  rcases hr_even with ⟨m, rfl⟩
  have hm_pos : 0 < m := by omega
  have hfin_2k : Module.finrank (ZMod p) E = 2 * (e * m) := by
    rw [hfin_p]
    ring
  have hgauss := sum_traceAddChar_sq hp_odd (mul_pos he_pos hm_pos) hfin_2k
  have hχ : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n p]), ZMod.card p]
    exact ZMod.χ₄_nat_three_mod_four hp_mod
  rw [hχ, Int.cast_neg, Int.cast_one] at hgauss
  rw [sum_traceAddChar_sq_eq_one_add_two_mul hp_odd] at hgauss
  have hpow_q : (p : ℂ) ^ (e * m) = (Fintype.card F : ℂ) ^ ((m + m) / 2) := by
    rw [show (m + m) / 2 = m by omega, hcardF, Nat.cast_pow, ← pow_mul]
  have hexp : e * (m + m) / 2 = e * m := by
    rw [show e * (m + m) = 2 * (e * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [hpow_q, ← hexp] at hgauss
  linear_combination hgauss / 2

/-- Evaluation of the trace character sum over `nonsquareUnits E` when `p % 4 = 1`. -/
theorem sum_nonsquareUnits_traceAddChar_of_mod_four_eq_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP E p]
    (hp_mod : p % 4 = 1) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) :
    ∑ u ∈ nonsquareUnits E, FiniteField.traceAddChar p E (u : E) =
      ((Fintype.card F : ℂ) ^ (r / 2) - 1) / 2 := by
  have hunion := Finset.sum_union (disjoint_squareUnits_nonsquareUnits E)
    (f := fun u : Eˣ ↦ FiniteField.traceAddChar p E (u : E))
  rw [squareUnits_union_nonsquareUnits E] at hunion
  have horth : ∑ u : Eˣ, FiniteField.traceAddChar p E (u : E) = -1 := by
    simpa using FiniteField.sum_units_traceAddChar_mul p (1 : E)
  rw [horth, sum_squareUnits_traceAddChar_of_mod_four_eq_one hp_mod hcardF hfin hr_even hr_pos]
    at hunion
  linear_combination -hunion

/-- Evaluation of the trace character sum over `nonsquareUnits E` when `p % 4 = 3`. -/
theorem sum_nonsquareUnits_traceAddChar_of_mod_four_eq_three {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP E p]
    (hp_mod : p % 4 = 3) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) :
    ∑ u ∈ nonsquareUnits E, FiniteField.traceAddChar p E (u : E) =
      (((-1 : ℂ) ^ (e * r / 2)) * (Fintype.card F : ℂ) ^ (r / 2) - 1) / 2 := by
  have hunion := Finset.sum_union (disjoint_squareUnits_nonsquareUnits E)
    (f := fun u : Eˣ ↦ FiniteField.traceAddChar p E (u : E))
  rw [squareUnits_union_nonsquareUnits E] at hunion
  have horth : ∑ u : Eˣ, FiniteField.traceAddChar p E (u : E) = -1 := by
    simpa using FiniteField.sum_units_traceAddChar_mul p (1 : E)
  rw [horth, sum_squareUnits_traceAddChar_of_mod_four_eq_three hp_mod hcardF hfin hr_even hr_pos]
    at hunion
  linear_combination -hunion

end QuadraticGaussSum

end Papers.arxiv_2110_00805
